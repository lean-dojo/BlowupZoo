/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ProfileLaurent
public import NavierStokes.Nonuniqueness.Determinant.FieldLaurent
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.ResidualSplit

/-!
# The velocity residual of an odd field at a fixed `β` as a series in `θ`

At a node `β` with `sin β ≠ 0` each frame component of the velocity residual table of an odd
field `B` at a profile `A` (drift, the two transports, the radial and the angular Laplacian) is a
series on the window `2L + 2K + 1` (`eval_velocityResidualTrig_zero` to
`eval_velocityResidualTrig_two`). Its coefficients (`residualRow0`, `residualRow1`, `residualRow2`)
combine

* the field-only part `fieldF B k β` (drift and Laplacians, the angular Laplacian diagonal in the
  angular index through the spherical equation), a combination of first-stage rows with the
  angular rows of the field;
* the products of a field series (`fieldU`, `fieldW`, `fieldDθ`, `fieldQ`: the velocity tables,
  the weighted `β` derivatives `cos β ∂_β U - sin β U`, the `θ` derivatives and the swirl
  quotient) with a profile series (`profU`, `profW`, `profDθ`, `profQ` and the products with
  `cos θ`, `profCos`, `profCosQ`), each the convolution of their coefficients (`prodRow`),

with the node constants `sin β`, `cos β` and the scale `s` of the field.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset NavierStokes.SpectralProfile FiniteRank
  FiniteRank.OddCoefficients
open NavierStokes.SpectralProfile.Eigenpair (scalarAngularBasis polarAngularBasis
  angularEigenvalue)
open NavierStokes.SpectralProfile.CompactifiedTrig (drift convection radialLaplacian
  originAngularLaplacian swirlDivSinθ eval_drift eval_convection_zero eval_convection_one
  eval_convection_two eval_radialLaplacian eval_originAngularLaplacian_of_sin_ne_zero)

variable {M L N K : ℕ} (B : OddCoefficients M L) (A : CandidateCoefficients N K)

/-! ### Series of the field -/

/-- `cos θ` on the window `1`. -/
def cosRow : ℕ → ℝ := cosLaurent 1 1 1

/-- The velocity tables of the field at `β`. -/
def fieldU (k : ℕ) (β : ℝ) : ℕ → ℝ :=
  match k with
  | 0 => rowCombination (B.radialRowOf cosMode · β) (scalarLaurent L)
  | 1 => rowCombination (B.polarRowOf cosMode · β) (polarLaurent L)
  | _ => rowCombination (B.swirlRowOf cosMode · β) (swirlLaurent L)

/-- The weighted `β` derivatives `cos β ∂_β U_k - sin β U_k` at `β`. -/
def fieldW (k : ℕ) (β : ℝ) : ℕ → ℝ :=
  match k with
  | 0 => rowCombination (fun l ↦ Real.cos β * B.radialRowOf cosModeDeriv l β -
      Real.sin β * B.radialRowOf cosMode l β) (scalarLaurent L)
  | 1 => rowCombination (fun l ↦ Real.cos β * B.polarRowOf cosModeDeriv l β -
      Real.sin β * B.polarRowOf cosMode l β) (polarLaurent L)
  | _ => rowCombination (fun l ↦ Real.cos β * B.swirlRowOf cosModeDeriv l β -
      Real.sin β * B.swirlRowOf cosMode l β) (swirlLaurent L)

/-- The `θ` derivatives of the velocity tables at `β`. -/
def fieldDθ (k : ℕ) (β : ℝ) : ℕ → ℝ :=
  match k with
  | 0 => rowCombination (fun l ↦ -B.radialRowOf cosMode l β) (polarLaurent L)
  | 1 => rowCombination (B.polarRowOf cosMode · β) (polarDerivLaurent L)
  | _ => rowCombination (B.swirlRowOf cosMode · β) (swirlDerivLaurent L)

/-- The swirl quotient `U_2 / sin θ` at `β`. -/
def fieldQ (β : ℝ) : ℕ → ℝ := rowCombination (B.swirlRowOf cosMode · β) (swirlDivLaurent L)

/-- The node constant of the velocity table in the field-only part. -/
def coefU (s β : ℝ) : ℝ :=
  -(1 / 2) * (Real.sin β * Real.cos β) + 3 * Real.sin β * Real.cos β ^ 3 / s ^ 2

/-- The node constant of the `β` derivative. -/
def coefD1 (s β : ℝ) : ℝ :=
  -(1 / 2) * Real.sin β ^ 2 - (2 * Real.cos β ^ 4 - 2 * Real.sin β ^ 2 * Real.cos β ^ 2) / s ^ 2

/-- The node constant of the second `β` derivative. -/
def coefD2 (s β : ℝ) : ℝ := -(Real.sin β * Real.cos β ^ 3) / s ^ 2

/-- The node constant of the angular numerator. -/
def coefN (s β : ℝ) : ℝ := -(Real.cos β / (s ^ 2 * Real.sin β))

/-- The field-only part of the residual (drift and Laplacians) at `β`. -/
def fieldF (k : ℕ) (β : ℝ) : ℕ → ℝ :=
  match k with
  | 0 => rowCombination (fun l ↦ coefU B.scale β * B.radialRowOf cosMode l β +
      coefD1 B.scale β * B.radialRowOf cosModeDeriv l β +
      coefD2 B.scale β * B.radialRowOf cosModeDeriv2 l β +
      coefN B.scale β * -((angularEigenvalue l + 2) * B.radialRowOf cosMode l β +
        2 * angularEigenvalue l * B.polarRowOf cosMode l β)) (scalarLaurent L)
  | 1 => rowCombination (fun l ↦ coefU B.scale β * B.polarRowOf cosMode l β +
      coefD1 B.scale β * B.polarRowOf cosModeDeriv l β +
      coefD2 B.scale β * B.polarRowOf cosModeDeriv2 l β +
      coefN B.scale β * -(angularEigenvalue l * B.polarRowOf cosMode l β +
        2 * B.radialRowOf cosMode l β)) (polarLaurent L)
  | _ => rowCombination (fun l ↦ coefU B.scale β * B.swirlRowOf cosMode l β +
      coefD1 B.scale β * B.swirlRowOf cosModeDeriv l β +
      coefD2 B.scale β * B.swirlRowOf cosModeDeriv2 l β) (swirlLaurent L) +
    coefN B.scale β • rowCombination (B.swirlRowOf cosMode · β) (swirlLapLaurent L)

/-! ### Series of the profile -/

/-- The velocity tables of the profile at `β`. -/
def profU (k : ℕ) (β : ℝ) : ℕ → ℝ :=
  rowCombination (fun l ↦ profRow A k sinMode l β) (profVelocityLaurent K k)

/-- The weighted `β` derivatives of the profile at `β`. -/
def profW (k : ℕ) (β : ℝ) : ℕ → ℝ :=
  rowCombination (fun l ↦ Real.cos β * profRow A k sinModeDeriv l β -
    Real.sin β * profRow A k sinMode l β) (profVelocityLaurent K k)

/-- The `θ` derivatives of the profile tables at `β`. -/
def profDθ (k : ℕ) (β : ℝ) : ℕ → ℝ :=
  rowCombination (fun l ↦ profRow A k sinMode l β) (profDerivLaurent K k)

/-- The swirl quotient of the profile at `β`. -/
def profQ (β : ℝ) : ℕ → ℝ :=
  rowCombination (fun l ↦ profRow A 2 sinMode l β) (profSwirlQuotLaurent K)

/-- `cos θ` times a profile velocity table, on the window `2K + 1`. -/
def profCos (k : ℕ) (β : ℝ) : ℕ → ℝ := laurentConv (2 * K) 1 (profU A k β) cosRow

/-- `cos θ` times the profile swirl quotient, on the window `2K + 1`. -/
def profCosQ (β : ℝ) : ℕ → ℝ := laurentConv (2 * K) 1 (profQ A β) cosRow

/-- The product of a field series and a profile series on the window `2L + 2K + 1`. -/
def prodRow (L K : ℕ) (f p : ℕ → ℝ) : ℕ → ℝ :=
  laurentShift (2 * L + 2 * K) 1 (laurentConv (2 * L) (2 * K) f p)


/-! ### Unfolding by component -/

/-- The radial velocity coefficient row combines its radial coefficients with the scalar cosine
angular family at fixed β. -/
theorem fieldU_zero (β : ℝ) :
    fieldU B 0 β = rowCombination (B.radialRowOf cosMode · β) (scalarLaurent L) := rfl
/-- The polar velocity coefficient row combines its radial coefficients with the polar sine angular
family at fixed β. -/
theorem fieldU_one (β : ℝ) :
    fieldU B 1 β = rowCombination (B.polarRowOf cosMode · β) (polarLaurent L) := rfl
/-- The swirl velocity coefficient row combines its radial coefficients with the swirl sine angular
family at fixed β. -/
theorem fieldU_two (β : ℝ) :
    fieldU B 2 β = rowCombination (B.swirlRowOf cosMode · β) (swirlLaurent L) := rfl
/-- The radial weighted β derivative coefficient row combines its radial coefficients with the
scalar cosine angular family at fixed β. -/
theorem fieldW_zero (β : ℝ) :
    fieldW B 0 β = rowCombination (fun l ↦ Real.cos β * B.radialRowOf cosModeDeriv l β -
      Real.sin β * B.radialRowOf cosMode l β) (scalarLaurent L) := rfl
/-- The polar weighted β derivative coefficient row combines its radial coefficients with the polar
sine angular family at fixed β. -/
theorem fieldW_one (β : ℝ) :
    fieldW B 1 β = rowCombination (fun l ↦ Real.cos β * B.polarRowOf cosModeDeriv l β -
      Real.sin β * B.polarRowOf cosMode l β) (polarLaurent L) := rfl
/-- The swirl weighted β derivative coefficient row combines its radial coefficients with the swirl
sine angular family at fixed β. -/
theorem fieldW_two (β : ℝ) :
    fieldW B 2 β = rowCombination (fun l ↦ Real.cos β * B.swirlRowOf cosModeDeriv l β -
      Real.sin β * B.swirlRowOf cosMode l β) (swirlLaurent L) := rfl
/-- The radial angular derivative coefficient row combines its radial coefficients with the negative
polar sine angular family at fixed β. -/
theorem fieldDθ_zero (β : ℝ) :
    fieldDθ B 0 β = rowCombination (fun l ↦ -B.radialRowOf cosMode l β) (polarLaurent L) := rfl
/-- The polar angular derivative coefficient row combines its radial coefficients with the polar
derivative cosine angular family at fixed β. -/
theorem fieldDθ_one (β : ℝ) :
    fieldDθ B 1 β = rowCombination (B.polarRowOf cosMode · β) (polarDerivLaurent L) := rfl
/-- The swirl angular derivative coefficient row combines its radial coefficients with the swirl
derivative cosine angular family at fixed β. -/
theorem fieldDθ_two (β : ℝ) :
    fieldDθ B 2 β = rowCombination (B.swirlRowOf cosMode · β) (swirlDerivLaurent L) := rfl
/-- The radial field-only residual combines velocity, its first two β derivatives and the coupled
radial angular numerator against the scalar Legendre row. -/
theorem fieldF_zero (β : ℝ) :
    fieldF B 0 β = rowCombination (fun l ↦ coefU B.scale β * B.radialRowOf cosMode l β +
      coefD1 B.scale β * B.radialRowOf cosModeDeriv l β +
      coefD2 B.scale β * B.radialRowOf cosModeDeriv2 l β +
      coefN B.scale β * -((angularEigenvalue l + 2) * B.radialRowOf cosMode l β +
        2 * angularEigenvalue l * B.polarRowOf cosMode l β)) (scalarLaurent L) := rfl
/-- The polar field-only residual combines the corresponding polar radial rows and the radial/polar
angular coupling against the polar sine row. -/
theorem fieldF_one (β : ℝ) :
    fieldF B 1 β = rowCombination (fun l ↦ coefU B.scale β * B.polarRowOf cosMode l β +
      coefD1 B.scale β * B.polarRowOf cosModeDeriv l β +
      coefD2 B.scale β * B.polarRowOf cosModeDeriv2 l β +
      coefN B.scale β * -(angularEigenvalue l * B.polarRowOf cosMode l β +
        2 * B.radialRowOf cosMode l β)) (polarLaurent L) := rfl
/-- The azimuthal field-only residual combines the swirl row and its β derivatives, then adds the
separate swirl angular-Laplacian row. -/
theorem fieldF_two (β : ℝ) :
    fieldF B 2 β = rowCombination (fun l ↦ coefU B.scale β * B.swirlRowOf cosMode l β +
      coefD1 B.scale β * B.swirlRowOf cosModeDeriv l β +
      coefD2 B.scale β * B.swirlRowOf cosModeDeriv2 l β) (swirlLaurent L) +
    coefN B.scale β • rowCombination (B.swirlRowOf cosMode · β) (swirlLapLaurent L) := rfl

/-! ### Values of the series -/

/-- The one-frequency cosine row synthesizes exactly `cos θ`, providing the extra angular factor for
quotient products. -/
theorem laurentCos_cosRow (θ : ℝ) : laurentCos 1 cosRow θ = Real.cos θ := by
  rw [cosRow, laurentCos_cosLaurent le_rfl, one_mul, Nat.cast_one, one_mul]

/-- The coefficient row for `cos θ` is symmetric about center one, so convolution implements
multiplication by that cosine. -/
theorem isLaurentSymm_cosRow : IsLaurentSymm 1 cosRow := isLaurentSymm_cosLaurent _ _ _

/-- The radial velocity coefficient row synthesizes its exact trigonometric table at fixed β, with
the cosine convention of that component. -/
theorem laurentCos_fieldU_zero (β θ : ℝ) :
    laurentCos (2 * L) (fieldU B 0 β) θ = (B.velocityTrig 0).eval β θ := by
  rw [fieldU_zero B]
  rw [laurentCos_rowCombination, B.eval_velocityTrig_zero]
  exact sum_congr rfl fun l _ ↦ by rw [laurentCos_scalarLaurent]

/-- The polar velocity coefficient row synthesizes its exact trigonometric table at fixed β, with
the sine convention of that component. -/
theorem laurentSin_fieldU_one (β θ : ℝ) :
    laurentSin (2 * L) (fieldU B 1 β) θ = (B.velocityTrig 1).eval β θ := by
  rw [fieldU_one B]
  rw [laurentSin_rowCombination, B.eval_velocityTrig_one]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_polarLaurent]

/-- The azimuthal velocity coefficient row synthesizes its exact trigonometric table at fixed β,
with the sine convention of that component. -/
theorem laurentSin_fieldU_two (β θ : ℝ) :
    laurentSin (2 * L) (fieldU B 2 β) θ = (B.velocityTrig 2).eval β θ := by
  rw [fieldU_two B]
  rw [laurentSin_rowCombination, B.eval_velocityTrig_two]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_swirlLaurent]

/-- The radial weighted β derivative row synthesizes `cos β` times the β derivative minus `sin β`
times the velocity, keeping the compactification weight outside the angular synthesis. -/
theorem laurentCos_fieldW_zero (β θ : ℝ) :
    laurentCos (2 * L) (fieldW B 0 β) θ =
      Real.cos β * (B.velocityTrig 0).dβ.eval β θ - Real.sin β * (B.velocityTrig 0).eval β θ := by
  rw [fieldW_zero B]
  rw [laurentCos_rowCombination, B.eval_dβ_velocityTrig_zero, B.eval_velocityTrig_zero,
    mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by rw [laurentCos_scalarLaurent]; ring

/-- The polar weighted β derivative row synthesizes `cos β` times the β derivative minus `sin β`
times the velocity, keeping the compactification weight outside the angular synthesis. -/
theorem laurentSin_fieldW_one (β θ : ℝ) :
    laurentSin (2 * L) (fieldW B 1 β) θ =
      Real.cos β * (B.velocityTrig 1).dβ.eval β θ - Real.sin β * (B.velocityTrig 1).eval β θ := by
  rw [fieldW_one B]
  rw [laurentSin_rowCombination, B.eval_dβ_velocityTrig_one, B.eval_velocityTrig_one,
    mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_polarLaurent]; ring

/-- The azimuthal weighted β derivative row synthesizes `cos β` times the β derivative minus `sin β`
times the velocity, keeping the compactification weight outside the angular synthesis. -/
theorem laurentSin_fieldW_two (β θ : ℝ) :
    laurentSin (2 * L) (fieldW B 2 β) θ =
      Real.cos β * (B.velocityTrig 2).dβ.eval β θ - Real.sin β * (B.velocityTrig 2).eval β θ := by
  rw [fieldW_two B]
  rw [laurentSin_rowCombination, B.eval_dβ_velocityTrig_two, B.eval_velocityTrig_two,
    mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_swirlLaurent]; ring

/-- The radial angular derivative row synthesizes the θ derivative of its velocity table at fixed β.
-/
theorem laurentSin_fieldDθ_zero (β θ : ℝ) :
    laurentSin (2 * L) (fieldDθ B 0 β) θ = (B.velocityTrig 0).dθ.eval β θ := by
  rw [fieldDθ_zero B]
  rw [laurentSin_rowCombination, B.eval_dθ_velocityTrig_zero]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_polarLaurent]; ring

/-- The polar angular derivative row synthesizes the θ derivative of its velocity table at fixed β.
-/
theorem laurentCos_fieldDθ_one (β θ : ℝ) :
    laurentCos (2 * L) (fieldDθ B 1 β) θ = (B.velocityTrig 1).dθ.eval β θ := by
  rw [fieldDθ_one B]
  rw [laurentCos_rowCombination, B.eval_dθ_velocityTrig_one]

/-- The azimuthal angular derivative row synthesizes the θ derivative of its velocity table at fixed
β. -/
theorem laurentCos_fieldDθ_two (β θ : ℝ) :
    laurentCos (2 * L) (fieldDθ B 2 β) θ = (B.velocityTrig 2).dθ.eval β θ := by
  rw [fieldDθ_two B]
  rw [laurentCos_rowCombination, B.eval_dθ_velocityTrig_two]
  exact sum_congr rfl fun l _ ↦ by rw [laurentCos_swirlDerivLaurent]

/-- Cosine synthesis of the field quotient row recovers the regularized swirl quotient at every
angle, including its continuous values at the poles. -/
theorem laurentCos_fieldQ (β θ : ℝ) :
    laurentCos (2 * L) (fieldQ B β) θ = (swirlDivSinθ B.velocityTrig).eval β θ := by
  rw [fieldQ, laurentCos_rowCombination, eval_swirlQuotient B]
  exact sum_congr rfl fun l _ ↦ by rw [laurentCos_swirlDivLaurent]

/-- The radial field-only row synthesizes the velocity, its first two β derivatives and its
angular-Laplacian numerator with the node coefficients `coefU`, `coefD1`, `coefD2` and `coefN`. -/
theorem laurentCos_fieldF_zero (β θ : ℝ) :
    laurentCos (2 * L) (fieldF B 0 β) θ = coefU B.scale β * (B.velocityTrig 0).eval β θ +
      coefD1 B.scale β * (B.velocityTrig 0).dβ.eval β θ +
      coefD2 B.scale β * (B.velocityTrig 0).dβ.dβ.eval β θ +
      coefN B.scale β *
        (CompactifiedTrig.angularLaplacianNumerator B.velocityTrig 0).eval β θ := by
  rw [fieldF_zero B]
  rw [laurentCos_rowCombination, B.eval_velocityTrig_zero, B.eval_dβ_velocityTrig_zero,
    eval_dβ_dβ_velocityTrig_zero B, eval_numerator_zero B, mul_sum, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun l _ ↦ by rw [laurentCos_scalarLaurent]; ring

/-- The polar field-only row synthesizes the velocity, its first two β derivatives and its
angular-Laplacian numerator with the node coefficients `coefU`, `coefD1`, `coefD2` and `coefN`. -/
theorem laurentSin_fieldF_one (β θ : ℝ) :
    laurentSin (2 * L) (fieldF B 1 β) θ = coefU B.scale β * (B.velocityTrig 1).eval β θ +
      coefD1 B.scale β * (B.velocityTrig 1).dβ.eval β θ +
      coefD2 B.scale β * (B.velocityTrig 1).dβ.dβ.eval β θ +
      coefN B.scale β *
        (CompactifiedTrig.angularLaplacianNumerator B.velocityTrig 1).eval β θ := by
  rw [fieldF_one B]
  rw [laurentSin_rowCombination, B.eval_velocityTrig_one, B.eval_dβ_velocityTrig_one,
    eval_dβ_dβ_velocityTrig_one B, eval_numerator_one B, mul_sum, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_polarLaurent]; ring

/-- The azimuthal field-only row synthesizes the velocity, its first two β derivatives and its
angular-Laplacian numerator with the node coefficients `coefU`, `coefD1`, `coefD2` and `coefN`. -/
theorem laurentSin_fieldF_two (β θ : ℝ) :
    laurentSin (2 * L) (fieldF B 2 β) θ = coefU B.scale β * (B.velocityTrig 2).eval β θ +
      coefD1 B.scale β * (B.velocityTrig 2).dβ.eval β θ +
      coefD2 B.scale β * (B.velocityTrig 2).dβ.dβ.eval β θ +
      coefN B.scale β *
        (CompactifiedTrig.angularLaplacianNumerator B.velocityTrig 2).eval β θ := by
  rw [fieldF_two B, laurentSin_add, show coefN B.scale β • rowCombination
      (B.swirlRowOf cosMode · β) (swirlLapLaurent L) = fun i ↦ coefN B.scale β *
        rowCombination (B.swirlRowOf cosMode · β) (swirlLapLaurent L) i from rfl,
    laurentSin_smul, laurentSin_rowCombination, laurentSin_rowCombination,
    B.eval_velocityTrig_two, B.eval_dβ_velocityTrig_two, eval_dβ_dβ_velocityTrig_two B,
    eval_numerator_two B]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_swirlLaurent]; ring

/-! ### Values of the profile series -/

private theorem laurentCos_rowCombination_sub {T : ℕ} (a b : Fin K → ℝ) (row : Fin K → ℕ → ℝ)
    (c d θ : ℝ) :
    laurentCos T (rowCombination (fun l ↦ c * a l - d * b l) row) θ =
      c * laurentCos T (rowCombination a row) θ - d * laurentCos T (rowCombination b row) θ := by
  simp only [laurentCos_rowCombination, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by ring

private theorem laurentSin_rowCombination_sub {T : ℕ} (a b : Fin K → ℝ) (row : Fin K → ℕ → ℝ)
    (c d θ : ℝ) :
    laurentSin T (rowCombination (fun l ↦ c * a l - d * b l) row) θ =
      c * laurentSin T (rowCombination a row) θ - d * laurentSin T (rowCombination b row) θ := by
  simp only [laurentSin_rowCombination, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by ring

/-- The radial candidate velocity coefficient row synthesizes its exact trigonometric table at fixed
β, with the cosine convention of that component. -/
theorem laurentCos_profU_zero (β θ : ℝ) :
    laurentCos (2 * K) (profU A 0 β) θ = (A.velocityTrig 0).eval β θ :=
  (eval_profileVelocity_zero A β θ).symm

/-- The polar candidate velocity coefficient row synthesizes its exact trigonometric table at fixed
β, with the sine convention of that component. -/
theorem laurentSin_profU_one (β θ : ℝ) :
    laurentSin (2 * K) (profU A 1 β) θ = (A.velocityTrig 1).eval β θ :=
  (eval_profileVelocity_one A β θ).symm

/-- The azimuthal candidate velocity coefficient row synthesizes its exact trigonometric table at
fixed β, with the sine convention of that component. -/
theorem laurentSin_profU_two (β θ : ℝ) :
    laurentSin (2 * K) (profU A 2 β) θ = (A.velocityTrig 2).eval β θ :=
  (eval_profileVelocity_two A β θ).symm

/-- The radial candidate weighted β derivative row synthesizes `cos β` times the β derivative minus
`sin β` times the velocity, keeping the compactification weight outside the angular synthesis. -/
theorem laurentCos_profW_zero (β θ : ℝ) :
    laurentCos (2 * K) (profW A 0 β) θ =
      Real.cos β * (A.velocityTrig 0).dβ.eval β θ - Real.sin β * (A.velocityTrig 0).eval β θ := by
  rw [profW, laurentCos_rowCombination_sub, eval_dβ_profileVelocity_zero,
    eval_profileVelocity_zero]
  rfl

/-- The polar candidate weighted β derivative row synthesizes `cos β` times the β derivative minus
`sin β` times the velocity, keeping the compactification weight outside the angular synthesis. -/
theorem laurentSin_profW_one (β θ : ℝ) :
    laurentSin (2 * K) (profW A 1 β) θ =
      Real.cos β * (A.velocityTrig 1).dβ.eval β θ - Real.sin β * (A.velocityTrig 1).eval β θ := by
  rw [profW, laurentSin_rowCombination_sub, eval_dβ_profileVelocity_one,
    eval_profileVelocity_one]
  rfl

/-- The azimuthal candidate weighted β derivative row synthesizes `cos β` times the β derivative
minus `sin β` times the velocity, keeping the compactification weight outside the angular
synthesis. -/
theorem laurentSin_profW_two (β θ : ℝ) :
    laurentSin (2 * K) (profW A 2 β) θ =
      Real.cos β * (A.velocityTrig 2).dβ.eval β θ - Real.sin β * (A.velocityTrig 2).eval β θ := by
  rw [profW, laurentSin_rowCombination_sub, eval_dβ_profileVelocity_two,
    eval_profileVelocity_two]
  rfl

/-- The radial candidate angular derivative row synthesizes the θ derivative of its velocity table
at fixed β. -/
theorem laurentSin_profDθ_zero (β θ : ℝ) :
    laurentSin (2 * K) (profDθ A 0 β) θ = (A.velocityTrig 0).dθ.eval β θ :=
  (eval_dθ_profileVelocity_zero A β θ).symm

/-- The polar candidate angular derivative row synthesizes the θ derivative of its velocity table at
fixed β. -/
theorem laurentCos_profDθ_one (β θ : ℝ) :
    laurentCos (2 * K) (profDθ A 1 β) θ = (A.velocityTrig 1).dθ.eval β θ :=
  (eval_dθ_profileVelocity_one A β θ).symm

/-- The azimuthal candidate angular derivative row synthesizes the θ derivative of its velocity
table at fixed β. -/
theorem laurentCos_profDθ_two (β θ : ℝ) :
    laurentCos (2 * K) (profDθ A 2 β) θ = (A.velocityTrig 2).dθ.eval β θ :=
  (eval_dθ_profileVelocity_two A β θ).symm

/-- Cosine synthesis of the candidate quotient row recovers its regularized swirl quotient,
including the poles. -/
theorem laurentCos_profQ (β θ : ℝ) :
    laurentCos (2 * K) (profQ A β) θ = (swirlDivSinθ A.velocityTrig).eval β θ :=
  (eval_profileSwirlDivSinθ A β θ).symm

/-- Convolution with the one-frequency cosine row gives the candidate polar table multiplied by `cos
θ`, on the enlarged center `2*K+1`. -/
theorem laurentSin_profCos_one (β θ : ℝ) :
    laurentSin (2 * K + 1) (profCos A 1 β) θ = (A.velocityTrig 1).eval β θ * Real.cos θ := by
  rw [profCos, ← laurentSin_mul_laurentCos _ isLaurentSymm_cosRow, laurentSin_profU_one,
    laurentCos_cosRow]

/-- Convolution with the cosine row gives the candidate swirl table multiplied by `cos θ`, on the
enlarged angular window. -/
theorem laurentSin_profCos_two (β θ : ℝ) :
    laurentSin (2 * K + 1) (profCos A 2 β) θ = (A.velocityTrig 2).eval β θ * Real.cos θ := by
  rw [profCos, ← laurentSin_mul_laurentCos _ isLaurentSymm_cosRow, laurentSin_profU_two,
    laurentCos_cosRow]

/-- The widened cosine quotient row synthesizes the regularized candidate swirl quotient times `cos
θ`. -/
theorem laurentCos_profCosQ (β θ : ℝ) :
    laurentCos (2 * K + 1) (profCosQ A β) θ =
      (swirlDivSinθ A.velocityTrig).eval β θ * Real.cos θ := by
  rw [profCosQ, ← laurentCos_mul_laurentCos _ isLaurentSymm_cosRow, laurentCos_profQ,
    laurentCos_cosRow]

/-! ### Products -/

/-- With a symmetric candidate row, cosine synthesis of the shifted convolution is the product of
the two cosine syntheses. Only the candidate factor needs a symmetry hypothesis. -/
theorem laurentCos_prodRow_cos {f p : ℕ → ℝ} (hp : IsLaurentSymm (2 * K) p) (θ : ℝ) :
    laurentCos (2 * L + 2 * K + 1) (prodRow L K f p) θ =
      laurentCos (2 * L) f θ * laurentCos (2 * K) p θ := by
  rw [prodRow, ← laurentCos_widen, laurentCos_mul_laurentCos f hp]

/-- With an antisymmetric candidate row, cosine synthesis of the shifted convolution is the negative
product of the two sine syntheses, accounting for the sine-sine product sign. -/
theorem laurentCos_prodRow_sin {f p : ℕ → ℝ} (hp : IsLaurentAnti (2 * K) p) (θ : ℝ) :
    laurentCos (2 * L + 2 * K + 1) (prodRow L K f p) θ =
      -(laurentSin (2 * L) f θ * laurentSin (2 * K) p θ) := by
  rw [prodRow, ← laurentCos_widen, laurentSin_mul_laurentSin f hp, neg_neg]

/-- With an antisymmetric candidate row, sine synthesis of the shifted convolution multiplies the
field cosine synthesis by the candidate sine synthesis. -/
theorem laurentSin_prodRow_cos {f p : ℕ → ℝ} (hp : IsLaurentAnti (2 * K) p) (θ : ℝ) :
    laurentSin (2 * L + 2 * K + 1) (prodRow L K f p) θ =
      laurentCos (2 * L) f θ * laurentSin (2 * K) p θ := by
  rw [prodRow, ← laurentSin_widen, laurentCos_mul_laurentSin f hp]

/-- With a symmetric candidate row, sine synthesis of the shifted convolution multiplies the field
sine synthesis by the candidate cosine synthesis. -/
theorem laurentSin_prodRow_sin {f p : ℕ → ℝ} (hp : IsLaurentSymm (2 * K) p) (θ : ℝ) :
    laurentSin (2 * L + 2 * K + 1) (prodRow L K f p) θ =
      laurentSin (2 * L) f θ * laurentCos (2 * K) p θ := by
  rw [prodRow, ← laurentSin_widen, laurentSin_mul_laurentCos f hp]

/-- A field series on the window of the residual. -/
def widenRow (L K : ℕ) (f : ℕ → ℝ) : ℕ → ℝ := laurentShift (2 * L) (2 * K + 1) f

/-- Embedding a field row into the residual window by shifting its coefficients preserves its cosine
synthesis, since the frequency center shifts by the same amount. -/
theorem laurentCos_widenRow (f : ℕ → ℝ) (θ : ℝ) :
    laurentCos (2 * L + 2 * K + 1) (widenRow L K f) θ = laurentCos (2 * L) f θ := by
  rw [laurentCos_widen (2 * L) (2 * K + 1) f θ, widenRow, ← add_assoc]

/-- Embedding a field row into the residual window preserves its sine synthesis, with zero padding
on either side. -/
theorem laurentSin_widenRow (f : ℕ → ℝ) (θ : ℝ) :
    laurentSin (2 * L + 2 * K + 1) (widenRow L K f) θ = laurentSin (2 * L) f θ := by
  rw [laurentSin_widen (2 * L) (2 * K + 1) f θ, widenRow, ← add_assoc]

/-- The product of a field series with a `cos θ` profile series, on the window `2L + 2K + 1`. -/
def prodCosRow (L K : ℕ) (f p : ℕ → ℝ) : ℕ → ℝ := laurentConv (2 * L) (2 * K + 1) f p

/-- A field cosine row paired with an antisymmetric cosine-weighted candidate row synthesizes their
product on the full residual window. -/
theorem laurentSin_prodCosRow_cos {f p : ℕ → ℝ} (hp : IsLaurentAnti (2 * K + 1) p) (θ : ℝ) :
    laurentSin (2 * L + 2 * K + 1) (prodCosRow L K f p) θ =
      laurentCos (2 * L) f θ * laurentSin (2 * K + 1) p θ := by
  rw [laurentCos_mul_laurentSin f hp, prodCosRow, ← add_assoc]

/-- A field sine row paired with a symmetric cosine-weighted candidate row synthesizes their product
on the full residual window. -/
theorem laurentSin_prodCosRow_sin {f p : ℕ → ℝ} (hp : IsLaurentSymm (2 * K + 1) p) (θ : ℝ) :
    laurentSin (2 * L + 2 * K + 1) (prodCosRow L K f p) θ =
      laurentSin (2 * L) f θ * laurentCos (2 * K + 1) p θ := by
  rw [laurentSin_mul_laurentCos f hp, prodCosRow, ← add_assoc]

/-! ### Shapes of the profile series -/

/-- The radial candidate velocity row is symmetric about `2*K`, allowing it to serve as the second
factor in the corresponding trigonometric convolution identity. -/
theorem isLaurentSymm_profU_zero (β : ℝ) : IsLaurentSymm (2 * K) (profU A 0 β) :=
  IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_profScalarLaurent l) _

/-- The polar candidate velocity row is antisymmetric about `2*K`, allowing it to serve as the
second factor in the corresponding trigonometric convolution identity. -/
theorem isLaurentAnti_profU_one (β : ℝ) : IsLaurentAnti (2 * K) (profU A 1 β) :=
  IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_profPolarLaurent l) _

/-- The azimuthal candidate velocity row is antisymmetric about `2*K`, allowing it to serve as the
second factor in the corresponding trigonometric convolution identity. -/
theorem isLaurentAnti_profU_two (β : ℝ) : IsLaurentAnti (2 * K) (profU A 2 β) :=
  IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_profSwirlLaurent l) _

/-- The radial candidate weighted β-derivative row is symmetric about `2*K`, allowing it to serve as
the second factor in the corresponding trigonometric convolution identity. -/
theorem isLaurentSymm_profW_zero (β : ℝ) : IsLaurentSymm (2 * K) (profW A 0 β) :=
  IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_profScalarLaurent l) _

/-- The polar candidate weighted β-derivative row is antisymmetric about `2*K`, allowing it to serve
as the second factor in the corresponding trigonometric convolution identity. -/
theorem isLaurentAnti_profW_one (β : ℝ) : IsLaurentAnti (2 * K) (profW A 1 β) :=
  IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_profPolarLaurent l) _

/-- The azimuthal candidate weighted β-derivative row is antisymmetric about `2*K`, allowing it to
serve as the second factor in the corresponding trigonometric convolution identity. -/
theorem isLaurentAnti_profW_two (β : ℝ) : IsLaurentAnti (2 * K) (profW A 2 β) :=
  IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_profSwirlLaurent l) _

/-- The radial candidate angular-derivative row is antisymmetric about `2*K`, allowing it to serve
as the second factor in the corresponding trigonometric convolution identity. -/
theorem isLaurentAnti_profDθ_zero (β : ℝ) : IsLaurentAnti (2 * K) (profDθ A 0 β) :=
  IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_profScalarDerivLaurent l) _

/-- The polar candidate angular-derivative row is symmetric about `2*K`, allowing it to serve as the
second factor in the corresponding trigonometric convolution identity. -/
theorem isLaurentSymm_profDθ_one (β : ℝ) : IsLaurentSymm (2 * K) (profDθ A 1 β) :=
  IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_profPolarDerivLaurent l) _

/-- The azimuthal candidate angular-derivative row is symmetric about `2*K`, allowing it to serve as
the second factor in the corresponding trigonometric convolution identity. -/
theorem isLaurentSymm_profDθ_two (β : ℝ) : IsLaurentSymm (2 * K) (profDθ A 2 β) :=
  IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_profSwirlDerivLaurent l) _

/-- The regularized candidate swirl quotient is a cosine row symmetric about `2*K`. -/
theorem isLaurentSymm_profQ (β : ℝ) : IsLaurentSymm (2 * K) (profQ A β) :=
  IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_profSwirlQuotLaurent l) _

/-- Multiplication by `cos θ` preserves the antisymmetry of the candidate polar row on its enlarged
center `2*K+1`. -/
theorem isLaurentAnti_profCos_one (β : ℝ) : IsLaurentAnti (2 * K + 1) (profCos A 1 β) :=
  (isLaurentAnti_profU_one A β).conv_symm isLaurentSymm_cosRow

/-- Multiplication by `cos θ` preserves the antisymmetry of the candidate swirl row on its enlarged
angular window. -/
theorem isLaurentAnti_profCos_two (β : ℝ) : IsLaurentAnti (2 * K + 1) (profCos A 2 β) :=
  (isLaurentAnti_profU_two A β).conv_symm isLaurentSymm_cosRow

/-- Multiplication by `cos θ` preserves the symmetry of the candidate swirl quotient on its enlarged
angular window. -/
theorem isLaurentSymm_profCosQ (β : ℝ) : IsLaurentSymm (2 * K + 1) (profCosQ A β) :=
  (isLaurentSymm_profQ A β).conv isLaurentSymm_cosRow

/-! ### The residual rows -/

/-- Scalar multiplication of a coefficient function scales its cosine synthesis on the same centered
window. -/
theorem laurentCos_smul' (T : ℕ) (c : ℝ) (φ : ℕ → ℝ) (θ : ℝ) :
    laurentCos T (c • φ) θ = c * laurentCos T φ θ := laurentCos_smul T c φ θ

/-- Scalar multiplication of a coefficient function scales its sine synthesis on the same centered
window. -/
theorem laurentSin_smul' (T : ℕ) (c : ℝ) (φ : ℕ → ℝ) (θ : ℝ) :
    laurentSin T (c • φ) θ = c * laurentSin T φ θ := laurentSin_smul T c φ θ

/-- The coefficients of the radial velocity residual at `β`. -/
def residualRow0 (β : ℝ) : ℕ → ℝ :=
  widenRow L K (fieldF B 0 β) +
    (Real.sin β * Real.cos β / B.scale) • prodRow L K (fieldW B 0 β) (profU A 0 β) +
    (-(Real.cos β / B.scale)) • prodRow L K (fieldDθ B 0 β) (profU A 1 β) +
    (2 * Real.cos β / B.scale) • prodRow L K (fieldU B 1 β) (profU A 1 β) +
    (2 * Real.cos β / B.scale) • prodRow L K (fieldU B 2 β) (profU A 2 β) +
    (Real.sin β * Real.cos β / B.scale) • prodRow L K (fieldU B 0 β) (profW A 0 β) +
    (-(Real.cos β / B.scale)) • prodRow L K (fieldU B 1 β) (profDθ A 0 β)

/-- **The radial velocity residual at a node** with `sin β ≠ 0`. -/
theorem eval_velocityResidualTrig_zero {β : ℝ} (hβ : Real.sin β ≠ 0) (θ : ℝ) :
    (B.velocityResidualTrig A 0 : TrigPoly2 (2 * N + 1 + (2 * M + 3) + 3) (2 * K + 2 * L + 1)
      ℝ).eval β θ = laurentCos (2 * L + 2 * K + 1) (residualRow0 B A β) θ := by
  have hU := B.velocityTrig_originSupported
  rw [velocityResidualTrig, eval_sub, eval_add, eval_add, eval_add,
    eval_drift _ β θ (by omega) (by omega),
    eval_convection_zero _ A.velocityTrig B.velocityTrig β θ (by omega) (by omega),
    eval_convection_zero _ B.velocityTrig A.velocityTrig β θ (by omega) (by omega),
    eval_radialLaplacian _ _ β θ (by omega) (by omega),
    eval_originAngularLaplacian_of_sin_ne_zero hU _ hβ θ (by omega) (by omega)]
  simp only [residualRow0, laurentCos_add, laurentCos_smul', laurentCos_widenRow,
    laurentCos_prodRow_cos (isLaurentSymm_profU_zero A β),
    laurentCos_prodRow_sin (isLaurentAnti_profU_one A β),
    laurentCos_prodRow_sin (isLaurentAnti_profU_two A β),
    laurentCos_prodRow_cos (isLaurentSymm_profW_zero A β),
    laurentCos_prodRow_sin (isLaurentAnti_profDθ_zero A β),
    laurentCos_fieldF_zero, laurentCos_fieldW_zero, laurentSin_fieldDθ_zero,
    laurentSin_fieldU_one, laurentSin_fieldU_two, laurentCos_fieldU_zero, laurentCos_profU_zero,
    laurentSin_profU_one, laurentSin_profU_two, laurentCos_profW_zero, laurentSin_profDθ_zero]
  unfold coefU coefD1 coefD2 coefN
  field_simp
  ring

/-- The coefficients of the polar velocity residual at `β`. -/
def residualRow1 (β : ℝ) : ℕ → ℝ :=
  widenRow L K (fieldF B 1 β) +
    (Real.sin β * Real.cos β / B.scale) • prodRow L K (fieldW B 1 β) (profU A 0 β) +
    (Real.cos β / B.scale) • prodRow L K (fieldDθ B 1 β) (profU A 1 β) +
    (Real.cos β / B.scale) • prodRow L K (fieldU B 0 β) (profU A 1 β) +
    (-(Real.cos β / B.scale)) • prodCosRow L K (fieldQ B β) (profCos A 2 β) +
    (Real.sin β * Real.cos β / B.scale) • prodRow L K (fieldU B 0 β) (profW A 1 β) +
    (Real.cos β / B.scale) • prodRow L K (fieldU B 1 β) (profDθ A 1 β) +
    (Real.cos β / B.scale) • prodRow L K (fieldU B 1 β) (profU A 0 β) +
    (-(Real.cos β / B.scale)) • prodCosRow L K (fieldU B 2 β) (profCosQ A β)

/-- **The polar velocity residual at a node** with `sin β ≠ 0`. -/
theorem eval_velocityResidualTrig_one {β : ℝ} (hβ : Real.sin β ≠ 0) (θ : ℝ) :
    (B.velocityResidualTrig A 1 : TrigPoly2 (2 * N + 1 + (2 * M + 3) + 3) (2 * K + 2 * L + 1)
      ℝ).eval β θ = laurentSin (2 * L + 2 * K + 1) (residualRow1 B A β) θ := by
  have hU := B.velocityTrig_originSupported
  rw [velocityResidualTrig, eval_sub, eval_add, eval_add, eval_add,
    eval_drift _ β θ (by omega) (by omega),
    eval_convection_one _ A.velocityTrig B.velocityTrig β θ (by omega) (by omega),
    eval_convection_one _ B.velocityTrig A.velocityTrig β θ (by omega) (by omega),
    eval_radialLaplacian _ _ β θ (by omega) (by omega),
    eval_originAngularLaplacian_of_sin_ne_zero hU _ hβ θ (by omega) (by omega)]
  simp only [residualRow1, laurentSin_add, laurentSin_smul', laurentSin_widenRow,
    laurentSin_prodRow_sin (isLaurentSymm_profU_zero A β),
    laurentSin_prodRow_cos (isLaurentAnti_profU_one A β),
    laurentSin_prodCosRow_cos (isLaurentAnti_profCos_two A β),
    laurentSin_prodRow_cos (isLaurentAnti_profW_one A β),
    laurentSin_prodRow_sin (isLaurentSymm_profDθ_one A β),
    laurentSin_prodCosRow_sin (isLaurentSymm_profCosQ A β),
    laurentSin_fieldF_one, laurentSin_fieldW_one, laurentCos_fieldDθ_one, laurentCos_fieldU_zero,
    laurentCos_fieldQ, laurentSin_fieldU_one, laurentSin_fieldU_two, laurentCos_profU_zero,
    laurentSin_profU_one, laurentSin_profCos_two, laurentSin_profW_one, laurentCos_profDθ_one,
    laurentCos_profCosQ]
  unfold coefU coefD1 coefD2 coefN
  field_simp
  ring

/-- The coefficients of the azimuthal velocity residual at `β`. -/
def residualRow2 (β : ℝ) : ℕ → ℝ :=
  widenRow L K (fieldF B 2 β) +
    (Real.sin β * Real.cos β / B.scale) • prodRow L K (fieldW B 2 β) (profU A 0 β) +
    (Real.cos β / B.scale) • prodRow L K (fieldDθ B 2 β) (profU A 1 β) +
    (Real.cos β / B.scale) • prodRow L K (fieldU B 0 β) (profU A 2 β) +
    (Real.cos β / B.scale) • prodCosRow L K (fieldU B 1 β) (profCosQ A β) +
    (Real.sin β * Real.cos β / B.scale) • prodRow L K (fieldU B 0 β) (profW A 2 β) +
    (Real.cos β / B.scale) • prodRow L K (fieldU B 1 β) (profDθ A 2 β) +
    (Real.cos β / B.scale) • prodRow L K (fieldU B 2 β) (profU A 0 β) +
    (Real.cos β / B.scale) • prodCosRow L K (fieldQ B β) (profCos A 1 β)

/-- **The azimuthal velocity residual at a node** with `sin β ≠ 0`. -/
theorem eval_velocityResidualTrig_two {β : ℝ} (hβ : Real.sin β ≠ 0) (θ : ℝ) :
    (B.velocityResidualTrig A 2 : TrigPoly2 (2 * N + 1 + (2 * M + 3) + 3) (2 * K + 2 * L + 1)
      ℝ).eval β θ = laurentSin (2 * L + 2 * K + 1) (residualRow2 B A β) θ := by
  have hU := B.velocityTrig_originSupported
  rw [velocityResidualTrig, eval_sub, eval_add, eval_add, eval_add,
    eval_drift _ β θ (by omega) (by omega),
    eval_convection_two _ A.velocityTrig B.velocityTrig β θ (by omega) (by omega),
    eval_convection_two _ B.velocityTrig A.velocityTrig β θ (by omega) (by omega),
    eval_radialLaplacian _ _ β θ (by omega) (by omega),
    eval_originAngularLaplacian_of_sin_ne_zero hU _ hβ θ (by omega) (by omega)]
  simp only [residualRow2, laurentSin_add, laurentSin_smul', laurentSin_widenRow,
    laurentSin_prodRow_sin (isLaurentSymm_profU_zero A β),
    laurentSin_prodRow_cos (isLaurentAnti_profU_one A β),
    laurentSin_prodRow_cos (isLaurentAnti_profU_two A β),
    laurentSin_prodCosRow_sin (isLaurentSymm_profCosQ A β),
    laurentSin_prodRow_cos (isLaurentAnti_profW_two A β),
    laurentSin_prodRow_sin (isLaurentSymm_profDθ_two A β),
    laurentSin_prodCosRow_cos (isLaurentAnti_profCos_one A β),
    laurentSin_fieldF_two, laurentSin_fieldW_two, laurentCos_fieldDθ_two, laurentCos_fieldU_zero,
    laurentCos_fieldQ, laurentSin_fieldU_one, laurentSin_fieldU_two, laurentCos_profU_zero,
    laurentSin_profU_one, laurentSin_profU_two, laurentSin_profCos_one, laurentSin_profW_two,
    laurentCos_profDθ_two, laurentCos_profCosQ]
  unfold coefU coefD1 coefD2 coefN
  field_simp
  ring

end NavierStokes.Nonuniqueness.Determinant
