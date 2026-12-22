module

public import OddPerfectABC.Strategy.Proofs.PadicLog.Def
public import OddPerfectABC.Strategy.Proofs.PadicLog.Series
public import OddPerfectABC.Strategy.Proofs.PadicLog.Approximation
public import OddPerfectABC.Strategy.Proofs.PadicLog.Basic
public import OddPerfectABC.Strategy.Proofs.PadicLog.Disc
public import OddPerfectABC.Strategy.Proofs.PadicLog.Exp

/-!
# Standalone library of $p$-adic logarithms (`Padic.log`, `PadicComplex.log`, `expRadius`)

Single entry point re-exporting the 6 modules ported to Lean `v4.37.0` + Mathlib `v4.37.0`
from `OAI/NumberTheory/Transcendence/PadicLogarithms/Log/` (`openai/math`,
commit `d8a83e95f2784780115951f4e26343f0de305676`, under the **Apache License 2.0**).

Zero `sorry`, zero `axiom`, zero `native_decide`, zero conflicting global `instance` (`IMP-06`).
-/
