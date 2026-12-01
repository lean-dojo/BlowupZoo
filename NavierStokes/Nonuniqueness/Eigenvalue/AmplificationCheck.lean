/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.AmplificationData
public import NavierStokes.Nonuniqueness.Determinant.Certificate
public import NavierStokes.Nonuniqueness.Determinant.EnergyFrozen
public import NavierStokes.Nonuniqueness.Ball.QGram.GramEnclosures
public import NavierStokes.Nonuniqueness.Ball.OddCaptureCertificate
public import CAS.Numerics.Tactic
public import CAS.Numerics.VectorLookup
public import CAS.CEGA

/-!
# The checks of the amplification certificate of the frozen odd fields

The energy midpoints `ampE` are the stored energy centers of `frozenEnergy_enclosure` at `2^-30`
(radius `ampEE = 460 · 2^30`). Checked by `cega [fast]`: the symmetry of the midpoints, the
square-root bounds of the capture eigenvalues (`ampSqrtOk_eq`) and the enclosure of the dual Gram
midpoints over the ranges of the dual weights (`ampQOk_eq`); the sandwich certificate is in
`NavierStokes.Nonuniqueness.Eigenvalue.AmplificationSandwich`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Eigenvalue

open CAS.Numerics NavierStokes.Nonuniqueness.Determinant

/-- The energy midpoints at `2^-30`: the stored centers of `frozenEnergy_enclosure`. -/
def ampE (i j : Fin 25) : ℤ :=
  signedSlot 56 (pairIndex (min (i : ℕ) j) (max (i : ℕ) j)) energyCenterLit

/-- The numerator at `2^-30` of the radius `460` of the energy enclosure. -/
def ampEE : ℤ := 460 * 2 ^ 30

/-- The numerator at `2^-30` of the radius of the dual Gram enclosure. -/
def ampEQ : ℤ := 2246

/-- The numerator at `2^-30` of the constant `g` of the sandwich certificate. -/
def ampG : ℤ := 652370818518400

/-- The energy center matrix is symmetric because each entry uses the same unordered pair
of indices. -/
theorem ampE_symm : ∀ i j, ampE i j = ampE j i := by
  intro i j
  unfold ampE
  rw [min_comm, max_comm]

/-- The square-root bounds `sLo² ≤ 2^80 μ_j ≤ sHi²` of the capture eigenvalues. -/
def ampSqrtOk : Bool :=
  (List.finRange 25).all fun j ↦
    decide ((((ampSLo j : ℚ) / 2 ^ 40) ^ 2 ≤ Ball.oddCaptureEigenvalueRat j) ∧
      (Ball.oddCaptureEigenvalueRat j ≤ ((ampSHi j : ℚ) / 2 ^ 40) ^ 2) ∧ 0 < ampSLo j)

/-- The squares of the stored positive endpoints bracket all twenty-five capture eigenvalues. -/
theorem ampSqrtOk_eq : ampSqrtOk = true := by
  cega [fast]

/-- The range `[2^80 / (sHi_a sHi_b), 2^80 / (sLo_a sLo_b)]` of the products of dual weights. -/
def ampKLo (a b : Fin 25) : ℚ := 2 ^ 80 / ((ampSHi a : ℚ) * ampSHi b)

/-- See `ampKLo`. -/
def ampKHi (a b : Fin 25) : ℚ := 2 ^ 80 / ((ampSLo a : ℚ) * ampSLo b)

/-- The enclosure of the dual Gram midpoints at both ends of the range of the dual weights, with
the ball Gram centers `H_ab` within `10^-6 + 2^-58`. -/
def ampQOk : Bool :=
  (List.finRange 25).all fun a ↦ (List.finRange 25).all fun b ↦
    decide (|ampKLo a b * ((Ball.oddGramCenterNum a b : ℚ) / 2 ^ 60) - (ampQ a b : ℚ) / 2 ^ 30| +
        ampKHi a b * (1 / 10 ^ 6 + 1 / 2 ^ 58) ≤ (ampEQ : ℚ) / 2 ^ 30 ∧
      |ampKHi a b * ((Ball.oddGramCenterNum a b : ℚ) / 2 ^ 60) - (ampQ a b : ℚ) / 2 ^ 30| +
        ampKHi a b * (1 / 10 ^ 6 + 1 / 2 ^ 58) ≤ (ampEQ : ℚ) / 2 ^ 30)

/-- At both endpoints of every product-weight interval, the dual Gram center fits within
`ampEQ · 2 ^ (-30)`, including the error of the ball Gram enclosure. -/
theorem ampQOk_eq : ampQOk = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Eigenvalue
