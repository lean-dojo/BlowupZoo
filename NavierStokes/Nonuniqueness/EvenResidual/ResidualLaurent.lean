/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.AngularNumerators
public import NavierStokes.Nonuniqueness.Determinant.ResidualLaurent
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.OperatorTrig

/-!
# The velocity tables of the operator of an even field at a fixed `β` as series in `θ`

At every `β` each frame component of the velocity tables `fieldOperatorTrig A B k` of an even
field `B` at a profile `A` (drift, the two transports, the radial and the angular Laplacian) is a
series on the window `2L + 2K + 1` (`eval_fieldOperatorTrig_zero_eq` and its companions), with the
coefficients `evResidualRow B A k β` of the same form as the residual rows of the odd fields
(`Determinant.residualRow0`): the field-only part `evFieldF B k β` (drift and Laplacians, the
angular Laplacian diagonal in the angular index on the quotient rows, with the coefficient
`-cos β / s²`, so that no division by `sin β` occurs) and the products of a field series
(`evFieldU`, `evFieldW`, `evFieldDθ`, `evFieldQ`) with a profile series of `Determinant`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients rowCombination
  laurentCos_rowCombination laurentSin_rowCombination)
open NavierStokes.Nonuniqueness.Determinant (profScalarLaurent profScalarDerivLaurent
  profPolarLaurent profPolarDerivLaurent profSwirlLaurent profSwirlDerivLaurent
  profSwirlQuotLaurent coefU coefD1 coefD2 profU profW profDθ profQ profCos profCosQ prodRow
  widenRow prodCosRow laurentCos_widenRow laurentSin_widenRow laurentCos_prodRow_cos
  laurentCos_prodRow_sin laurentSin_prodRow_cos laurentSin_prodRow_sin laurentSin_prodCosRow_cos
  laurentSin_prodCosRow_sin laurentCos_smul' laurentSin_smul' isLaurentSymm_profU_zero
  isLaurentAnti_profU_one isLaurentAnti_profU_two isLaurentSymm_profW_zero
  isLaurentAnti_profW_one isLaurentAnti_profW_two isLaurentAnti_profDθ_zero
  isLaurentSymm_profDθ_one isLaurentSymm_profDθ_two isLaurentSymm_profQ isLaurentAnti_profCos_one
  isLaurentAnti_profCos_two isLaurentSymm_profCosQ laurentCos_profU_zero laurentSin_profU_one
  laurentSin_profU_two laurentCos_profW_zero laurentSin_profW_one laurentSin_profW_two
  laurentSin_profDθ_zero laurentCos_profDθ_one laurentCos_profDθ_two laurentCos_profQ
  laurentSin_profCos_one laurentSin_profCos_two laurentCos_profCosQ)
open NavierStokes.SpectralProfile.CompactifiedTrig (swirlDivSinθ drift convection
  radialLaplacian angularLaplacian eval_drift eval_convection_zero eval_convection_one
  eval_convection_two eval_radialLaplacian)
open NavierStokes.SpectralProfile (CandidateCoefficients)

variable {M L N K : ℕ} (B : DecayingCoefficients M L) (A : CandidateCoefficients N K)

/-! ### Series of the field -/

/-- The velocity tables of the field at `β`. -/
def evFieldU (k : ℕ) (β : ℝ) : ℕ → ℝ :=
  match k with
  | 0 => rowCombination (fieldRow B 0 evenMode · β) (profScalarLaurent L)
  | 1 => rowCombination (fieldRow B 1 evenMode · β) (profPolarLaurent L)
  | _ => rowCombination (fieldRow B 2 evenMode · β) (profSwirlLaurent L)

/-- The weighted `β` derivatives `cos β ∂_β U_k - sin β U_k` at `β`. -/
def evFieldW (k : ℕ) (β : ℝ) : ℕ → ℝ :=
  match k with
  | 0 => rowCombination (fun l ↦ Real.cos β * fieldRow B 0 evenModeDeriv l β -
      Real.sin β * fieldRow B 0 evenMode l β) (profScalarLaurent L)
  | 1 => rowCombination (fun l ↦ Real.cos β * fieldRow B 1 evenModeDeriv l β -
      Real.sin β * fieldRow B 1 evenMode l β) (profPolarLaurent L)
  | _ => rowCombination (fun l ↦ Real.cos β * fieldRow B 2 evenModeDeriv l β -
      Real.sin β * fieldRow B 2 evenMode l β) (profSwirlLaurent L)

/-- The `θ` derivatives of the velocity tables at `β`. -/
def evFieldDθ (k : ℕ) (β : ℝ) : ℕ → ℝ :=
  match k with
  | 0 => rowCombination (fieldRow B 0 evenMode · β) (profScalarDerivLaurent L)
  | 1 => rowCombination (fieldRow B 1 evenMode · β) (profPolarDerivLaurent L)
  | _ => rowCombination (fieldRow B 2 evenMode · β) (profSwirlDerivLaurent L)

/-- The swirl quotient `U_2 / sin θ` at `β`. -/
def evFieldQ (β : ℝ) : ℕ → ℝ := rowCombination (fieldRow B 2 evenMode · β) (profSwirlQuotLaurent L)

/-- The coefficient of the angular Laplacian on the quotient rows. -/
def coefNq (s β : ℝ) : ℝ := -(Real.cos β / s ^ 2)

/-- The field-only part of the velocity tables (drift and Laplacians) at `β`. -/
def evFieldF (k : ℕ) (β : ℝ) : ℕ → ℝ :=
  match k with
  | 0 => rowCombination (fun l ↦ coefU B.scale β * fieldRow B 0 evenMode l β +
      coefD1 B.scale β * fieldRow B 0 evenModeDeriv l β +
      coefD2 B.scale β * fieldRow B 0 evenModeDeriv2 l β +
      coefNq B.scale β * -((evenAngularEigenvalue l + 2) * fieldRow B 0 evenModeQuot l β +
        2 * evenAngularEigenvalue l * fieldRow B 1 evenModeQuot l β)) (profScalarLaurent L)
  | 1 => rowCombination (fun l ↦ coefU B.scale β * fieldRow B 1 evenMode l β +
      coefD1 B.scale β * fieldRow B 1 evenModeDeriv l β +
      coefD2 B.scale β * fieldRow B 1 evenModeDeriv2 l β +
      coefNq B.scale β * -(evenAngularEigenvalue l * fieldRow B 1 evenModeQuot l β +
        2 * fieldRow B 0 evenModeQuot l β)) (profPolarLaurent L)
  | _ => rowCombination (fun l ↦ coefU B.scale β * fieldRow B 2 evenMode l β +
      coefD1 B.scale β * fieldRow B 2 evenModeDeriv l β +
      coefD2 B.scale β * fieldRow B 2 evenModeDeriv2 l β) (profSwirlLaurent L) +
    coefNq B.scale β • rowCombination (fieldRow B 2 evenModeQuot · β) (evenSwirlLapLaurent L)

/-! ### Unfolding by component -/

/-- The radial weighted derivative row combines `cos β` times the first radial derivative with `-sin
β` times the velocity, using its own angular family. -/
theorem evFieldW_zero (β : ℝ) :
    evFieldW B 0 β = rowCombination (fun l ↦ Real.cos β * fieldRow B 0 evenModeDeriv l β -
      Real.sin β * fieldRow B 0 evenMode l β) (profScalarLaurent L) := rfl
/-- The polar weighted derivative row combines `cos β` times the first radial derivative with `-sin
β` times the velocity, using its own angular family. -/
theorem evFieldW_one (β : ℝ) :
    evFieldW B 1 β = rowCombination (fun l ↦ Real.cos β * fieldRow B 1 evenModeDeriv l β -
      Real.sin β * fieldRow B 1 evenMode l β) (profPolarLaurent L) := rfl
/-- The swirl weighted derivative row combines `cos β` times the first radial derivative with `-sin
β` times the velocity, using its own angular family. -/
theorem evFieldW_two (β : ℝ) :
    evFieldW B 2 β = rowCombination (fun l ↦ Real.cos β * fieldRow B 2 evenModeDeriv l β -
      Real.sin β * fieldRow B 2 evenMode l β) (profSwirlLaurent L) := rfl
/-- The radial field-only row includes the coupled scalar angular numerator: the radial quotient has
weight `λ+2` and the polar quotient has weight `2*λ`, with the common coefficient `-cos β /
scale²`. -/
theorem evFieldF_zero (β : ℝ) :
    evFieldF B 0 β = rowCombination (fun l ↦ coefU B.scale β * fieldRow B 0 evenMode l β +
      coefD1 B.scale β * fieldRow B 0 evenModeDeriv l β +
      coefD2 B.scale β * fieldRow B 0 evenModeDeriv2 l β +
      coefNq B.scale β * -((evenAngularEigenvalue l + 2) * fieldRow B 0 evenModeQuot l β +
        2 * evenAngularEigenvalue l * fieldRow B 1 evenModeQuot l β)) (profScalarLaurent L) := rfl
/-- The polar field-only row combines its drift and radial derivatives with the angular coupling `λ`
times the polar quotient plus twice the radial quotient. -/
theorem evFieldF_one (β : ℝ) :
    evFieldF B 1 β = rowCombination (fun l ↦ coefU B.scale β * fieldRow B 1 evenMode l β +
      coefD1 B.scale β * fieldRow B 1 evenModeDeriv l β +
      coefD2 B.scale β * fieldRow B 1 evenModeDeriv2 l β +
      coefNq B.scale β * -(evenAngularEigenvalue l * fieldRow B 1 evenModeQuot l β +
        2 * fieldRow B 0 evenModeQuot l β)) (profPolarLaurent L) := rfl
/-- The swirl field-only row separates its usual swirl basis contribution from the quotient-row
angular-Laplacian correction, keeping both on center `2*L`. -/
theorem evFieldF_two (β : ℝ) :
    evFieldF B 2 β = rowCombination (fun l ↦ coefU B.scale β * fieldRow B 2 evenMode l β +
      coefD1 B.scale β * fieldRow B 2 evenModeDeriv l β +
      coefD2 B.scale β * fieldRow B 2 evenModeDeriv2 l β) (profSwirlLaurent L) +
    coefNq B.scale β • rowCombination (fieldRow B 2 evenModeQuot · β) (evenSwirlLapLaurent L) :=
  rfl

/-! ### Values of the field series -/

/-- The radial velocity row synthesizes the velocity table on the even-field angular window. -/
theorem laurentCos_evFieldU_zero (β θ : ℝ) :
    laurentCos (2 * L) (evFieldU B 0 β) θ = (B.velocityTrig 0).eval β θ :=
  (eval_velocityTrig_zero B β θ).symm

/-- The polar velocity row synthesizes the velocity table on the even-field angular window. -/
theorem laurentSin_evFieldU_one (β θ : ℝ) :
    laurentSin (2 * L) (evFieldU B 1 β) θ = (B.velocityTrig 1).eval β θ :=
  (eval_velocityTrig_one B β θ).symm

/-- The swirl velocity row synthesizes the velocity table on the even-field angular window. -/
theorem laurentSin_evFieldU_two (β θ : ℝ) :
    laurentSin (2 * L) (evFieldU B 2 β) θ = (B.velocityTrig 2).eval β θ :=
  (eval_velocityTrig_two B β θ).symm

/-- The radial weighted β derivative row synthesizes `cos β ∂β U - sin β U` on the even-field
angular window. -/
theorem laurentCos_evFieldW_zero (β θ : ℝ) :
    laurentCos (2 * L) (evFieldW B 0 β) θ =
      Real.cos β * (B.velocityTrig 0).dβ.eval β θ - Real.sin β * (B.velocityTrig 0).eval β θ := by
  rw [evFieldW_zero, laurentCos_rowCombination, eval_dβ_velocityTrig_zero,
    eval_velocityTrig_zero, laurentCos_rowCombination, laurentCos_rowCombination, mul_sum,
    mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by ring

/-- The polar weighted β derivative row synthesizes `cos β ∂β U - sin β U` on the even-field angular
window. -/
theorem laurentSin_evFieldW_one (β θ : ℝ) :
    laurentSin (2 * L) (evFieldW B 1 β) θ =
      Real.cos β * (B.velocityTrig 1).dβ.eval β θ - Real.sin β * (B.velocityTrig 1).eval β θ := by
  rw [evFieldW_one, laurentSin_rowCombination, eval_dβ_velocityTrig_one,
    eval_velocityTrig_one, laurentSin_rowCombination, laurentSin_rowCombination, mul_sum,
    mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by ring

/-- The swirl weighted β derivative row synthesizes `cos β ∂β U - sin β U` on the even-field angular
window. -/
theorem laurentSin_evFieldW_two (β θ : ℝ) :
    laurentSin (2 * L) (evFieldW B 2 β) θ =
      Real.cos β * (B.velocityTrig 2).dβ.eval β θ - Real.sin β * (B.velocityTrig 2).eval β θ := by
  rw [evFieldW_two, laurentSin_rowCombination, eval_dβ_velocityTrig_two,
    eval_velocityTrig_two, laurentSin_rowCombination, laurentSin_rowCombination, mul_sum,
    mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by ring

/-- The radial angular derivative row synthesizes the θ derivative of the velocity table on the
even-field angular window. -/
theorem laurentSin_evFieldDθ_zero (β θ : ℝ) :
    laurentSin (2 * L) (evFieldDθ B 0 β) θ = (B.velocityTrig 0).dθ.eval β θ :=
  (eval_dθ_velocityTrig_zero B β θ).symm

/-- The polar angular derivative row synthesizes the θ derivative of the velocity table on the
even-field angular window. -/
theorem laurentCos_evFieldDθ_one (β θ : ℝ) :
    laurentCos (2 * L) (evFieldDθ B 1 β) θ = (B.velocityTrig 1).dθ.eval β θ :=
  (eval_dθ_velocityTrig_one B β θ).symm

/-- The swirl angular derivative row synthesizes the θ derivative of the velocity table on the
even-field angular window. -/
theorem laurentCos_evFieldDθ_two (β θ : ℝ) :
    laurentCos (2 * L) (evFieldDθ B 2 β) θ = (B.velocityTrig 2).dθ.eval β θ :=
  (eval_dθ_velocityTrig_two B β θ).symm

/-- The cosine synthesis of the even-field quotient row is the regularized swirl quotient by `sin
θ`, valid at the poles as well. -/
theorem laurentCos_evFieldQ (β θ : ℝ) :
    laurentCos (2 * L) (evFieldQ B β) θ = (swirlDivSinθ B.velocityTrig).eval β θ :=
  (eval_swirlDivSinθ B β θ).symm

/-- When the ambient table accommodates radial degree `2*M+2` and angular degree `2*L`, the radial
field-only row synthesizes its drift/radial-derivative combination minus the angular Laplacian. -/
theorem laurentCos_evFieldF_zero {Nβ Nθ : ℕ} (h₁ : 2 * M + 2 + 1 ≤ Nβ) (h₂ : 2 * L + 1 ≤ Nθ)
    (β θ : ℝ) :
    laurentCos (2 * L) (evFieldF B 0 β) θ = coefU B.scale β * (B.velocityTrig 0).eval β θ +
      coefD1 B.scale β * (B.velocityTrig 0).dβ.eval β θ +
      coefD2 B.scale β * (B.velocityTrig 0).dβ.dβ.eval β θ -
      (angularLaplacian B.scale B.velocityTrig 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  rw [evFieldF_zero, laurentCos_rowCombination, eval_velocityTrig_zero,
    eval_dβ_velocityTrig_zero, eval_dβ_dβ_velocityTrig_zero,
    eval_angularLaplacian_zero_eq B h₁ h₂, laurentCos_rowCombination, laurentCos_rowCombination,
    laurentCos_rowCombination]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  unfold coefNq
  ring

/-- When the ambient table accommodates radial degree `2*M+2` and angular degree `2*L`, the polar
field-only row synthesizes its drift/radial-derivative combination minus the angular Laplacian. -/
theorem laurentSin_evFieldF_one {Nβ Nθ : ℕ} (h₁ : 2 * M + 2 + 1 ≤ Nβ) (h₂ : 2 * L + 1 ≤ Nθ)
    (β θ : ℝ) :
    laurentSin (2 * L) (evFieldF B 1 β) θ = coefU B.scale β * (B.velocityTrig 1).eval β θ +
      coefD1 B.scale β * (B.velocityTrig 1).dβ.eval β θ +
      coefD2 B.scale β * (B.velocityTrig 1).dβ.dβ.eval β θ -
      (angularLaplacian B.scale B.velocityTrig 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  rw [evFieldF_one, laurentSin_rowCombination, eval_velocityTrig_one,
    eval_dβ_velocityTrig_one, eval_dβ_dβ_velocityTrig_one,
    eval_angularLaplacian_one_eq B h₁ h₂, laurentSin_rowCombination, laurentSin_rowCombination,
    laurentSin_rowCombination]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  unfold coefNq
  ring

/-- When the ambient table accommodates radial degree `2*M+2` and angular degree `2*L`, the swirl
field-only row synthesizes its drift/radial-derivative combination minus the angular Laplacian. -/
theorem laurentSin_evFieldF_two {Nβ Nθ : ℕ} (h₁ : 2 * M + 2 + 1 ≤ Nβ) (h₂ : 2 * L + 1 ≤ Nθ)
    (β θ : ℝ) :
    laurentSin (2 * L) (evFieldF B 2 β) θ = coefU B.scale β * (B.velocityTrig 2).eval β θ +
      coefD1 B.scale β * (B.velocityTrig 2).dβ.eval β θ +
      coefD2 B.scale β * (B.velocityTrig 2).dβ.dβ.eval β θ -
      (angularLaplacian B.scale B.velocityTrig 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  rw [evFieldF_two, laurentSin_add, show coefNq B.scale β • rowCombination
      (fieldRow B 2 evenModeQuot · β) (evenSwirlLapLaurent L) = fun i ↦ coefNq B.scale β *
        rowCombination (fieldRow B 2 evenModeQuot · β) (evenSwirlLapLaurent L) i from rfl,
    laurentSin_smul, laurentSin_rowCombination, laurentSin_rowCombination,
    eval_velocityTrig_two, eval_dβ_velocityTrig_two, eval_dβ_dβ_velocityTrig_two,
    eval_angularLaplacian_two_eq B h₁ h₂, laurentSin_rowCombination, laurentSin_rowCombination,
    laurentSin_rowCombination]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  unfold coefNq
  ring

/-! ### The residual rows -/

/-- The coefficients of the radial velocity table at `β`. -/
def evResidualRow0 (β : ℝ) : ℕ → ℝ :=
  widenRow L K (evFieldF B 0 β) +
    (Real.sin β * Real.cos β / B.scale) • prodRow L K (evFieldW B 0 β) (profU A 0 β) +
    (-(Real.cos β / B.scale)) • prodRow L K (evFieldDθ B 0 β) (profU A 1 β) +
    (2 * Real.cos β / B.scale) • prodRow L K (evFieldU B 1 β) (profU A 1 β) +
    (2 * Real.cos β / B.scale) • prodRow L K (evFieldU B 2 β) (profU A 2 β) +
    (Real.sin β * Real.cos β / B.scale) • prodRow L K (evFieldU B 0 β) (profW A 0 β) +
    (-(Real.cos β / B.scale)) • prodRow L K (evFieldU B 1 β) (profDθ A 0 β)

/-- **The radial velocity table at every node.** -/
theorem eval_fieldOperatorTrig_zero_eq (hs : B.scale ≠ 0) (β θ : ℝ) :
    (FiniteRank.DecayingCoefficients.fieldOperatorTrig A B 0).eval β θ =
      laurentCos (2 * L + 2 * K + 1) (evResidualRow0 B A β) θ := by
  rw [FiniteRank.DecayingCoefficients.fieldOperatorTrig, eval_sub, eval_sub, eval_add, eval_add,
    eval_drift _ β θ (by omega) (by omega),
    eval_convection_zero _ A.velocityTrig B.velocityTrig β θ (by omega) (by omega),
    eval_convection_zero _ B.velocityTrig A.velocityTrig β θ (by omega) (by omega),
    eval_radialLaplacian _ _ β θ (by omega) (by omega)]
  simp only [evResidualRow0, laurentCos_add, laurentCos_smul', laurentCos_widenRow,
    laurentCos_prodRow_cos (isLaurentSymm_profU_zero A β),
    laurentCos_prodRow_sin (isLaurentAnti_profU_one A β),
    laurentCos_prodRow_sin (isLaurentAnti_profU_two A β),
    laurentCos_prodRow_cos (isLaurentSymm_profW_zero A β),
    laurentCos_prodRow_sin (isLaurentAnti_profDθ_zero A β),
    laurentCos_evFieldF_zero B (Nβ := 2 * N + 2 * M + 6) (Nθ := 2 * K + 2 * L + 1) (by omega)
      (by omega), laurentCos_evFieldW_zero, laurentSin_evFieldDθ_zero,
    laurentSin_evFieldU_one, laurentSin_evFieldU_two, laurentCos_evFieldU_zero,
    laurentCos_profU_zero, laurentSin_profU_one, laurentSin_profU_two, laurentCos_profW_zero,
    laurentSin_profDθ_zero]
  unfold coefU coefD1 coefD2
  field_simp
  ring

/-- The coefficients of the polar velocity table at `β`. -/
def evResidualRow1 (β : ℝ) : ℕ → ℝ :=
  widenRow L K (evFieldF B 1 β) +
    (Real.sin β * Real.cos β / B.scale) • prodRow L K (evFieldW B 1 β) (profU A 0 β) +
    (Real.cos β / B.scale) • prodRow L K (evFieldDθ B 1 β) (profU A 1 β) +
    (Real.cos β / B.scale) • prodRow L K (evFieldU B 0 β) (profU A 1 β) +
    (-(Real.cos β / B.scale)) • prodCosRow L K (evFieldQ B β) (profCos A 2 β) +
    (Real.sin β * Real.cos β / B.scale) • prodRow L K (evFieldU B 0 β) (profW A 1 β) +
    (Real.cos β / B.scale) • prodRow L K (evFieldU B 1 β) (profDθ A 1 β) +
    (Real.cos β / B.scale) • prodRow L K (evFieldU B 1 β) (profU A 0 β) +
    (-(Real.cos β / B.scale)) • prodCosRow L K (evFieldU B 2 β) (profCosQ A β)

/-- **The polar velocity table at every node.** -/
theorem eval_fieldOperatorTrig_one_eq (hs : B.scale ≠ 0) (β θ : ℝ) :
    (FiniteRank.DecayingCoefficients.fieldOperatorTrig A B 1).eval β θ =
      laurentSin (2 * L + 2 * K + 1) (evResidualRow1 B A β) θ := by
  rw [FiniteRank.DecayingCoefficients.fieldOperatorTrig, eval_sub, eval_sub, eval_add, eval_add,
    eval_drift _ β θ (by omega) (by omega),
    eval_convection_one _ A.velocityTrig B.velocityTrig β θ (by omega) (by omega),
    eval_convection_one _ B.velocityTrig A.velocityTrig β θ (by omega) (by omega),
    eval_radialLaplacian _ _ β θ (by omega) (by omega)]
  simp only [evResidualRow1, laurentSin_add, laurentSin_smul', laurentSin_widenRow,
    laurentSin_prodRow_sin (isLaurentSymm_profU_zero A β),
    laurentSin_prodRow_cos (isLaurentAnti_profU_one A β),
    laurentSin_prodCosRow_cos (isLaurentAnti_profCos_two A β),
    laurentSin_prodRow_cos (isLaurentAnti_profW_one A β),
    laurentSin_prodRow_sin (isLaurentSymm_profDθ_one A β),
    laurentSin_prodCosRow_sin (isLaurentSymm_profCosQ A β),
    laurentSin_evFieldF_one B (Nβ := 2 * N + 2 * M + 6) (Nθ := 2 * K + 2 * L + 1) (by omega)
      (by omega), laurentSin_evFieldW_one, laurentCos_evFieldDθ_one, laurentCos_evFieldU_zero,
    laurentCos_evFieldQ, laurentSin_evFieldU_one, laurentSin_evFieldU_two, laurentCos_profU_zero,
    laurentSin_profU_one, laurentSin_profCos_two, laurentSin_profW_one, laurentCos_profDθ_one,
    laurentCos_profCosQ]
  unfold coefU coefD1 coefD2
  field_simp
  ring

/-- The coefficients of the azimuthal velocity table at `β`. -/
def evResidualRow2 (β : ℝ) : ℕ → ℝ :=
  widenRow L K (evFieldF B 2 β) +
    (Real.sin β * Real.cos β / B.scale) • prodRow L K (evFieldW B 2 β) (profU A 0 β) +
    (Real.cos β / B.scale) • prodRow L K (evFieldDθ B 2 β) (profU A 1 β) +
    (Real.cos β / B.scale) • prodRow L K (evFieldU B 0 β) (profU A 2 β) +
    (Real.cos β / B.scale) • prodCosRow L K (evFieldU B 1 β) (profCosQ A β) +
    (Real.sin β * Real.cos β / B.scale) • prodRow L K (evFieldU B 0 β) (profW A 2 β) +
    (Real.cos β / B.scale) • prodRow L K (evFieldU B 1 β) (profDθ A 2 β) +
    (Real.cos β / B.scale) • prodRow L K (evFieldU B 2 β) (profU A 0 β) +
    (Real.cos β / B.scale) • prodCosRow L K (evFieldQ B β) (profCos A 1 β)

/-- **The azimuthal velocity table at every node.** -/
theorem eval_fieldOperatorTrig_two_eq (hs : B.scale ≠ 0) (β θ : ℝ) :
    (FiniteRank.DecayingCoefficients.fieldOperatorTrig A B 2).eval β θ =
      laurentSin (2 * L + 2 * K + 1) (evResidualRow2 B A β) θ := by
  rw [FiniteRank.DecayingCoefficients.fieldOperatorTrig, eval_sub, eval_sub, eval_add, eval_add,
    eval_drift _ β θ (by omega) (by omega),
    eval_convection_two _ A.velocityTrig B.velocityTrig β θ (by omega) (by omega),
    eval_convection_two _ B.velocityTrig A.velocityTrig β θ (by omega) (by omega),
    eval_radialLaplacian _ _ β θ (by omega) (by omega)]
  simp only [evResidualRow2, laurentSin_add, laurentSin_smul', laurentSin_widenRow,
    laurentSin_prodRow_sin (isLaurentSymm_profU_zero A β),
    laurentSin_prodRow_cos (isLaurentAnti_profU_one A β),
    laurentSin_prodRow_cos (isLaurentAnti_profU_two A β),
    laurentSin_prodCosRow_sin (isLaurentSymm_profCosQ A β),
    laurentSin_prodRow_cos (isLaurentAnti_profW_two A β),
    laurentSin_prodRow_sin (isLaurentSymm_profDθ_two A β),
    laurentSin_prodCosRow_cos (isLaurentAnti_profCos_one A β),
    laurentSin_evFieldF_two B (Nβ := 2 * N + 2 * M + 6) (Nθ := 2 * K + 2 * L + 1) (by omega)
      (by omega), laurentSin_evFieldW_two, laurentCos_evFieldDθ_two, laurentCos_evFieldU_zero,
    laurentCos_evFieldQ, laurentSin_evFieldU_one, laurentSin_evFieldU_two, laurentCos_profU_zero,
    laurentSin_profU_one, laurentSin_profU_two, laurentSin_profCos_one, laurentSin_profW_two,
    laurentCos_profDθ_two, laurentCos_profCosQ]
  unfold coefU coefD1 coefD2
  field_simp
  ring

end NavierStokes.Nonuniqueness.EvenResidual
