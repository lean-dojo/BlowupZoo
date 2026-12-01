/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.ResidualTraceData
public import NavierStokes.Nonuniqueness.Eigenvalue.AmplificationCheck
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Zero.ResidualGrams
public import CAS.Numerics.SandwichCheck

/-!
# The checks of the residual certificate of the frozen odd fields

Checked by `cega [fast]`: the midpoints `resA` are within `2^-50` of
`k 22³ gramCenter a b / 2^80` at both ends `k = ampKLo a b`, `ampKHi a b` of the range of the
products of the dual weights (`resAOk_eq`) and symmetric (`resA_symm`); the diagonal bounds
`ampKHi a a` of the squared dual weights sum to at most `26` (`resKSumOk_eq`); and the sandwich
certificate `g R - R Q R ⪰ 0` for the split matrix `R = 9 (A + 25 εA 1) + (9/8) β 1` at `2^-63`
(`εA = 2^-29 + 2^-50`, `β = resBetaNum / 2^60 ≈ 4 · 10^-6`) and `Q = ampQ + 25 ampEQ 1` at `2^-30`,
`g = resG / 2^40` (`res_sandwich_check`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Eigenvalue

open CAS.Numerics NavierStokes.Nonuniqueness.Determinant
open Shifted (gramCenter)
open Shifted.Zero (residualGrams)

/-- The numerator at `2^-60` of the bound `β ≈ 4 · 10^-6` of the summed energies of the dual
fields less the intermediate fields. -/
def resBetaNum : ℤ := 4611686018428

/-- The numerator at `2^-40` of the constant `g` of the sandwich certificate. -/
def resG : ℤ := 18583912

/-- The midpoints `resA` over the range of the products of the dual weights. -/
def resAOk : Bool :=
  (List.finRange 25).all fun a ↦ (List.finRange 25).all fun b ↦
    decide (|ampKLo a b *
          (22 ^ 3 * (gramCenter residualGrams (min (a : ℕ) b) (max (a : ℕ) b) : ℚ) / 2 ^ 80) -
        (resA a b : ℚ) / 2 ^ 60| ≤ 1 / 2 ^ 50 ∧
      |ampKHi a b *
          (22 ^ 3 * (gramCenter residualGrams (min (a : ℕ) b) (max (a : ℕ) b) : ℚ) / 2 ^ 80) -
        (resA a b : ℚ) / 2 ^ 60| ≤ 1 / 2 ^ 50)

/-- At both endpoints of each product-weight interval, the rescaled ball residual center
is within `2 ^ (-50)` of the stored matrix entry. -/
theorem resAOk_eq : resAOk = true := by
  cega [fast]

/-- The stored residual center matrix is symmetric. -/
theorem resA_symm : ∀ i j, resA i j = resA j i := by
  cega [fast]

/-- The diagonal bounds of the squared dual weights sum to at most `26`. -/
def resKSumOk : Bool := decide (∑ a : Fin 25, ampKHi a a ≤ 26)

/-- The certified upper bounds for the twenty-five squared dual weights sum to at most `26`. -/
theorem resKSumOk_eq : resKSumOk = true := by
  cega [fast]

/-- The numerators at `2^-63` of the split matrix `R = 9 (A + 25 εA 1) + (9/8) β 1`. -/
def resR : Fin 25 → Fin 25 → ℤ :=
  shiftDiagNumerator (fun i j ↦ 72 * resA i j) (225 * (2 ^ 34 + 2 ^ 13) + 9 * resBetaNum)

set_option maxHeartbeats 1000000 in
-- Dense 25 × 25 integer-matrix checks at about 400 bits exceed the default heartbeat limit.
/-- The residual certificate. -/
theorem res_sandwich_check : sandwichCheck (shiftDiagNumerator ampQ ((25 : ℕ) * ampEQ)) resR resRQ
    resL resD resG 30 63 40 0 = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Eigenvalue
