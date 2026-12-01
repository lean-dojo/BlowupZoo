/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualSeriesBounds
public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeConstBounds

/-!
# The exact families of the residual kernel

The exact family rows of the residual kernel are the Laurent rows of the angular modes of the
scalar, polar, swirl and pressure parts of an odd field and of the profile
(`resFamExact_coe_zero` to `resFamExact_coe_seventeen`); the swirl field-only part splits into
its part without the angular Laplacian and that Laplacian (`fieldF_two_eq_add`). The angular rows
of the table `P` are `pThetaRow`, its stored coefficients `storedPCoeff`, and `fieldSeriesPar` is
the parity of the Laurent slots of a field series. The analytic field series of a family are
`NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualExactSeries`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis Finset FiniteRank FiniteRank.OddCoefficients NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.Eigenpair (angularEigenvalue)

/-- The angular rows of the components of the table `P` on the window `300`: `cos ((2l+1)θ)`,
`sin ((2l+1)θ)` and `sin ((2l+2)θ)`. -/
def pThetaRow (k : Fin 3) (l : Fin 150) : ℕ → ℝ :=
  match k with
  | 0 => pressureLaurent 150 l
  | 1 => profSwirlLaurent 150 l
  | 2 => swirlLaurent 150 l

/-- The stored coefficients of the subtracted table `P` of the field `a` in the kernel `K`. -/
def storedPCoeff (K : ResidualKernel) (a : ℕ) (k : Fin 3) (m : Fin 301) (l : Fin 150) : ℝ :=
  (oddPSlot K k m (150 * a + l) : ℝ) / 2 ^ 37

/-- The exact family `0` at the column `l` is the row `scalarLaurent 150 l`. -/
theorem resFamExact_coe_zero (l : Fin 150) :
    resFamExact 0 l = scalarLaurent 150 l := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `1` at the column `l` is `-(2 μ_l)⁻¹` times the row `polarLaurent 150 l`. -/
theorem resFamExact_coe_one (l : Fin 150) :
    resFamExact 1 l = fun t ↦ -(2 * angularMu l)⁻¹ * polarLaurent 150 l t := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `2` at the column `l` is `-(2 μ_l)⁻¹` times the row
`polarDerivLaurent 150 l`. -/
theorem resFamExact_coe_two (l : Fin 150) :
    resFamExact 2 l = fun t ↦ -(2 * angularMu l)⁻¹ * polarDerivLaurent 150 l t := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `3` at the column `l` is the row `swirlLaurent 150 l`. -/
theorem resFamExact_coe_three (l : Fin 150) :
    resFamExact 3 l = swirlLaurent 150 l := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `4` at the column `l` is the row `swirlLapLaurent 150 l`. -/
theorem resFamExact_coe_four (l : Fin 150) :
    resFamExact 4 l = swirlLapLaurent 150 l := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `5` at the column `l` is the row `swirlDerivLaurent 150 l`. -/
theorem resFamExact_coe_five (l : Fin 150) :
    resFamExact 5 l = swirlDerivLaurent 150 l := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `6` at the column `l` is the row `swirlDivLaurent 150 l`. -/
theorem resFamExact_coe_six (l : Fin 150) :
    resFamExact 6 l = swirlDivLaurent 150 l := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `7` at the column `l` is the row `pressureLaurent 150 l`. -/
theorem resFamExact_coe_seven (l : Fin 150) :
    resFamExact 7 l = pressureLaurent 150 l := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `8` at the column `l` is the row `pressureDerivLaurent 150 l`. -/
theorem resFamExact_coe_eight (l : Fin 150) :
    resFamExact 8 l = pressureDerivLaurent 150 l := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `9` at the column `l` is `μ_l` times the row `scalarLaurent 150 l`. -/
theorem resFamExact_coe_nine (l : Fin 150) :
    resFamExact 9 l = fun t ↦ angularMu l * scalarLaurent 150 l t := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `10` at the column `l` is `-1/2` times the row `polarLaurent 150 l`. -/
theorem resFamExact_coe_ten (l : Fin 150) :
    resFamExact 10 l = fun t ↦ -(1 / 2) * polarLaurent 150 l t := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `11` at the column `l` is the row `profScalarLaurent 150 l`. -/
theorem resFamExact_coe_eleven (l : Fin 150) :
    resFamExact 11 l = profScalarLaurent 150 l := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `12` at the column `l` is the row `profScalarDerivLaurent 150 l`. -/
theorem resFamExact_coe_twelve (l : Fin 150) :
    resFamExact 12 l = profScalarDerivLaurent 150 l := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `13` at the column `l` is `-(2 (2l+2)(2l+3))⁻¹` times the row
`profPolarLaurent 150 l`. -/
theorem resFamExact_coe_thirteen (l : Fin 150) :
    resFamExact 13 l = fun t ↦ -(2 * ((2 * (l : ℝ) + 2) * (2 * l + 3)))⁻¹ *
      profPolarLaurent 150 l t := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `14` at the column `l` is `-(2 (2l+2)(2l+3))⁻¹` times the row
`profPolarDerivLaurent 150 l`. -/
theorem resFamExact_coe_fourteen (l : Fin 150) :
    resFamExact 14 l = fun t ↦ -(2 * ((2 * (l : ℝ) + 2) * (2 * l + 3)))⁻¹ *
      profPolarDerivLaurent 150 l t := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `15` at the column `l` is the row `profSwirlLaurent 150 l`. -/
theorem resFamExact_coe_fifteen (l : Fin 150) :
    resFamExact 15 l = profSwirlLaurent 150 l := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `16` at the column `l` is the row `profSwirlDerivLaurent 150 l`. -/
theorem resFamExact_coe_sixteen (l : Fin 150) :
    resFamExact 16 l = profSwirlDerivLaurent 150 l := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-- The exact family `17` at the column `l` is the row `profSwirlQuotLaurent 150 l`. -/
theorem resFamExact_coe_seventeen (l : Fin 150) :
    resFamExact 17 l = profSwirlQuotLaurent 150 l := by
  rw [resFamExact, dite_eq_left l.isLt]
  rfl

/-! ### The analytic field series -/

/-- The swirl field-only part without its angular Laplacian. -/
def fieldSwirlOnly {M L : ℕ} (B : OddCoefficients M L) (β : ℝ) : ℕ → ℝ :=
  rowCombination (fun l ↦ coefU B.scale β * B.swirlRowOf cosMode l β +
    coefD1 B.scale β * B.swirlRowOf cosModeDeriv l β +
    coefD2 B.scale β * B.swirlRowOf cosModeDeriv2 l β) (swirlLaurent L)

/-- The angular Laplacian part of the swirl field-only part. -/
def fieldSwirlLap {M L : ℕ} (B : OddCoefficients M L) (β : ℝ) : ℕ → ℝ :=
  coefN B.scale β • rowCombination (B.swirlRowOf cosMode · β) (swirlLapLaurent L)

/-- The swirl field-only part is the sum of its part without the angular Laplacian and that
Laplacian. -/
theorem fieldF_two_eq_add {M L : ℕ} (B : OddCoefficients M L) (β : ℝ) :
    fieldF B 2 β = fieldSwirlOnly B β + fieldSwirlLap B β := rfl

/-- The parity of the Laurent slots of the field series `p`: even for the series `8` to `12`. -/
def fieldSeriesPar (p : ℕ) : ℕ := if 8 ≤ p ∧ p ≤ 12 then 0 else 1

end NavierStokes.Nonuniqueness.Determinant
