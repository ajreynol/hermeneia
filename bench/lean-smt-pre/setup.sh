#!/bin/sh
# lean-smt precompiled: the pins of bench/lean-smt, with lean-smt's `Smt` library
# built as a shared library and loaded as native code (Lake's `precompileLibrary`),
# as Telos and Kairos set for their own libraries. lean-smt's lakefile has no
# option for it, so this patches the checkout; nothing is proposed to lean-smt.
#
# The library needs only Lean, Qq, auto and cvc5 natively; auto and cvc5 are
# already precompiled by their own packages, so `Smt:shared` builds in seconds.
set -e
cd "$(dirname "$0")"
lake exe cache get
f=.lake/packages/Smt/lakefile.lean
grep -q "precompileLibrary := true" "$f" ||
  sed -i 's/^lean_lib Smt$/lean_lib Smt where\n  precompileLibrary := true/' "$f"
grep -q "precompileLibrary := true" "$f"
lake build Smt Smt.Real Smt:shared
