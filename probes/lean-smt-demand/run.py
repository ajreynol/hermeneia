#!/usr/bin/env python3
"""Which theories do lean-smt's own test goals need? (docs/tactics-roadmap.md C9)

Runs every file of lean-smt's test suite with `set_option trace.smt true`, so
that each `smt` call logs the SMT-LIB query it sends to cvc5, and classifies
each query by the features it uses: sorts, operators, quantifiers, function
symbols. A query is *in the fragment* if every feature it uses is one the
Hermeneia tactics handle today; for the others, the missing features are
reported, so that the next theory can be chosen by how many queries it would
bring in.

The classification is syntactic, on lean-smt's translation of each goal, not
on the goal itself: it measures what lean-smt's users ask of an SMT solver,
which is the demand the next theory should serve.

    usage: run.py <lean-smt-project> <out-dir>

`<lean-smt-project>` is a Lake project depending on lean-smt with `Smt` and
`Smt.Real` built (bench/lean-smt). Writes into `<out-dir>`: one `.out` per
test file (Lean's output), the extracted queries, and `summary.json`; prints
the tables. Copies of the test files are written to
`<lean-smt-project>/Bench/Demand/` and removed afterwards.
"""

import collections
import json
import re
import subprocess
import sys
from pathlib import Path

SKIP_DIRS = {"Playground"}

# ---- features ---------------------------------------------------------------

CORE = {"and", "or", "not", "=>", "=", "distinct", "ite", "xor", "true", "false"}
ARITH = {"+", "-", "*", "<", "<=", ">", ">="}

# What the Hermeneia tactics handle today (C1–C8). `div`/`mod`/`/` count only
# with a numeral divisor, which the reader turns into proved facts.
COVERED = {
    "core", "Int", "Real", "Bool", "arith", "nonlinear", "to_real",
    "div-const", "mod-const", "abs", "qdiv-const", "uf",
}


def tokenize(s: str) -> list[str]:
    return re.findall(r'\(|\)|"(?:[^"]|"")*"|\|[^|]*\||[^\s()]+', s)


def parse(tokens: list[str]):
    stack, cur = [], []
    for t in tokens:
        if t == "(":
            stack.append(cur)
            cur = []
        elif t == ")":
            done, cur = cur, stack.pop()
            cur.append(done)
        else:
            cur.append(t)
    return cur


def is_num(x) -> bool:
    return isinstance(x, str) and re.fullmatch(r"\d+(\.\d+)?", x) is not None


def is_numeral_term(x) -> bool:
    """A closed numeric expression: numerals under `-`, `+`, `*`, `/`."""
    if is_num(x):
        return True
    return (isinstance(x, list) and len(x) >= 2 and x[0] in ("-", "+", "*", "/")
            and all(is_numeral_term(a) for a in x[1:]))


def sort_features(s) -> set[str]:
    if s == "Int":
        return {"Int"}
    if s == "Real":
        return {"Real"}
    if s == "Bool":
        return {"Bool"}
    if s == "String" or s == "RegLan":
        return {"strings"}
    if isinstance(s, list):
        if s[:2] == ["_", "BitVec"]:
            return {"bitvectors"}
        if s and s[0] == "Array":
            return {"arrays"} | set().union(*(sort_features(x) for x in s[1:]))
        if s and s[0] in ("Seq", "Set", "Bag"):
            return {"sets/seqs"}
        if s and s[0] == "->":
            return {"higher-order"}
        return {"parametric-sort"}
    return {"user-sort"}


def term_features(t, ctx: dict) -> set[str]:
    f: set[str] = set()
    if isinstance(t, str):
        if re.fullmatch(r"\d+\.\d+", t):
            f.add("Real")
        elif t.startswith("#b") or t.startswith("#x"):
            f.add("bitvectors")
        elif t.startswith('"'):
            f.add("strings")
        elif t in ctx["funs"]:
            f.add("uf")
        elif t in ctx["ctors"]:
            f.add("datatypes")
        return f
    if not t:
        return f
    h = t[0]
    args = t[1:]
    if isinstance(h, list):
        if h[:1] == ["_"]:
            name = h[1] if len(h) > 1 else ""
            if name.startswith("bv") or name in ("extract", "zero_extend", "sign_extend",
                                                  "rotate_left", "rotate_right", "repeat"):
                f.add("bitvectors")
            elif name.startswith("re.") or name.startswith("str."):
                f.add("strings")
            elif name == "is":
                f.add("datatypes")
            else:
                f.add("indexed:" + name)
        elif h[:1] == ["as"]:
            f.add("datatypes")
        else:
            f |= term_features(h, ctx)
            f.add("higher-order")
    elif h in ("forall", "exists"):
        f.add("quantifiers")
        for b in t[1]:
            if isinstance(b, list) and len(b) == 2:
                f |= sort_features(b[1])
        return f | term_features(t[2], ctx)
    elif h == "lambda":
        f.add("higher-order")
        return f | term_features(t[2], ctx)
    elif h in ("let",):
        for b in t[1]:
            f |= term_features(b[1], ctx)
        return f | term_features(t[2], ctx)
    elif h == "!":
        return term_features(t[1], ctx)
    elif h == "match":
        f.add("datatypes")
    elif h in CORE:
        f.add("core")
    elif h in ARITH:
        f.add("arith")
        if h == "*" and sum(not is_numeral_term(a) for a in args) > 1:
            f.add("nonlinear")
    elif h in ("div", "mod"):
        const = len(args) == 2 and is_numeral_term(args[1])
        f.add(f"{h}-const" if const else f"{h}-var")
    elif h == "/":
        f.add("qdiv-const" if len(args) == 2 and is_numeral_term(args[1]) else "qdiv-var")
    elif h == "abs":
        f.add("abs")
    elif h in ("to_real", "to_int", "is_int"):
        f.add(h)
    elif h.startswith("bv") or h in ("concat",):
        f.add("bitvectors")
    elif h.startswith("str.") or h.startswith("re."):
        f.add("strings")
    elif h in ("select", "store"):
        f.add("arrays")
    elif h in ctx["funs"]:
        f.add("uf")
    elif h in ctx["ctors"] or h in ctx["sels"] or h.startswith("is-"):
        f.add("datatypes")
    else:
        f.add("op:" + h)
    for a in args:
        f |= term_features(a, ctx)
    return f


def query_features(text: str) -> set[str]:
    cmds = parse(tokenize(text))
    ctx = {"funs": set(), "ctors": set(), "sels": set()}
    f: set[str] = set()
    for c in cmds:
        if not isinstance(c, list) or not c:
            continue
        k = c[0]
        if k == "declare-const":
            f |= sort_features(c[2])
        elif k == "declare-fun":
            if c[2]:
                ctx["funs"].add(c[1])
                f.add("uf")
                for s in c[2]:
                    f |= sort_features(s)
            f |= sort_features(c[3])
        elif k == "declare-sort":
            f.add("user-sort")
        elif k in ("declare-datatype", "declare-datatypes"):
            f.add("datatypes")
            for tok in re.findall(r"[^\s()]+", str(c)):
                pass
            def walk(x):
                if isinstance(x, list):
                    if x and isinstance(x[0], str) and not x[0].startswith("_"):
                        ctx["ctors"].add(x[0])
                        for y in x[1:]:
                            if isinstance(y, list) and y and isinstance(y[0], str):
                                ctx["sels"].add(y[0])
                    for y in x:
                        walk(y)
            walk(c[2:])
        elif k in ("define-fun", "define-fun-rec", "define-funs-rec"):
            f.add("define-fun")
            if k == "define-fun":
                ctx["funs"].add(c[1])
                f |= term_features(c[4], ctx)
            else:
                f.add("recursive-def")
        elif k == "assert":
            f |= term_features(c[1], ctx)
    f.discard("core")
    return f


# ---- running ------------------------------------------------------------------

def extract_queries(out: str) -> list[str]:
    qs = []
    lines = out.split("\n")
    i = 0
    while i < len(lines):
        if lines[i].strip() == "query:":
            buf = []
            i += 1
            while i < len(lines) and lines[i].strip() != "(check-sat)":
                buf.append(lines[i].strip())
                i += 1
            qs.append("\n".join(buf + ["(check-sat)"]))
        i += 1
    return qs


def main() -> None:
    proj = Path(sys.argv[1]).resolve()
    out = Path(sys.argv[2]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    tests = proj / ".lake/packages/Smt/Test"
    work = proj / "Bench/Demand"
    work.mkdir(parents=True, exist_ok=True)
    files = sorted(p for p in tests.rglob("*.lean")
                   if not SKIP_DIRS & set(p.relative_to(tests).parts))
    records = []
    for p in files:
        rel = p.relative_to(tests)
        tag = str(rel.with_suffix("")).replace("/", "_")
        lines = p.read_text().split("\n")
        imps = [i for i, l in enumerate(lines) if l.startswith("import ")]
        at = (imps[-1] + 1) if imps else 0
        lines.insert(at, "\nset_option trace.smt true\n")
        dst = work / f"D_{re.sub(r'[^A-Za-z0-9_]', '_', tag)}.lean"
        dst.write_text("\n".join(lines))
        try:
            r = subprocess.run(["lake", "lean", str(dst.relative_to(proj))], cwd=proj,
                               capture_output=True, text=True, timeout=600)
            text = r.stdout + r.stderr
        except subprocess.TimeoutExpired:
            text = "TIMEOUT"
        (out / f"{tag}.out").write_text(text)
        qs = extract_queries(text)
        for k, q in enumerate(qs):
            (out / f"{tag}.{k}.smt2").write_text(q + "\n")
            records.append({"file": str(rel), "k": k, "features": sorted(query_features(q))})
        print(f"{rel}: {len(qs)} queries", file=sys.stderr)
        dst.unlink()
    (out / "summary.json").write_text(json.dumps(records, indent=1))
    report(records)


def report(records) -> None:
    report1(records, "all of lean-smt's tests")
    report1([r for r in records if not r["file"].startswith("Unit/")],
            "lean-smt's tests without `Unit/` (its translation unit tests)")


def reclassify(out: Path) -> list:
    """Classify the queries saved by an earlier run again."""
    recs = []
    for q in sorted(out.glob("*.smt2")):
        tag, k = q.stem.rsplit(".", 1)
        old = json.loads((out / "summary.json").read_text())
        recs.append({"file": tag, "k": int(k), "features": sorted(query_features(q.read_text()))})
    files = {r["file"].replace("/", "_").removesuffix(".lean"): r["file"] for r in old}
    for r in recs:
        r["file"] = files.get(r["file"], r["file"])
    return recs


def report1(records, what: str) -> None:
    print(f"\n### {what}\n")
    n = len(records)
    inside = [r for r in records if set(r["features"]) <= COVERED]
    print(f"{n} queries from lean-smt's tests; {len(inside)} use only features "
          f"the Hermeneia tactics handle today.\n")
    use = collections.Counter(f for r in records for f in r["features"])
    print("| feature | queries using it | covered |\n| --- | ---: | :-: |")
    for f, c in use.most_common():
        print(f"| `{f}` | {c} | {'yes' if f in COVERED else ''} |")
    missing = collections.Counter(
        tuple(sorted(set(r["features"]) - COVERED)) for r in records
        if not set(r["features"]) <= COVERED)
    print("\n| missing features (exactly) | queries |\n| --- | ---: |")
    for m, c in missing.most_common():
        print(f"| {', '.join(f'`{x}`' for x in m)} | {c} |")
    alone = collections.Counter(m[0] for m in missing.elements() if len(m) == 1)
    print("\n| one feature added | queries it would bring in |\n| --- | ---: |")
    for f, c in alone.most_common():
        print(f"| `{f}` | {c} |")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--reclassify":
        recs = reclassify(Path(sys.argv[2]))
        (Path(sys.argv[2]) / "summary.json").write_text(json.dumps(recs, indent=1))
        report(recs)
    else:
        main()
