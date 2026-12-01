/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveField
public import NavierStokes.Unforced.Cert.CoercivePassageCommon
public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof
public import NavierStokes.Unforced.Cert.CoerciveRotation

/-!
# The modes and the multiplier field are linear in the perturbation

The modes of a field are averages, so the multiplier field is linear in the perturbation when it is
tested against periodic test fields. By
`Breakdown.Coercive.Internal.DensityPassageLinear.multiplier_difference_pairing`, if `M₁`, `M₂`,
`M₃` are multiplier fields of two perturbations and of their difference, then
`∫₀¹ ∫ ⟨M₁ - M₂ - M₃, ψ⟩ = 0` for every periodic test field `ψ`. This holds for admissible mode
weights and two perturbations with the same period, and `ModeSquareSumHolds` is a hypothesis.
`NavierStokes.Unforced.Cert.CoerciveDensityPassage` uses it to show that the multiplier fields of a
smooth approximation converge.

## Motivation

To pass to the limit along a smooth approximation one needs that the multiplier fields of the
approximants converge to the multiplier field of the limit, and the first step is linearity:
the multiplier field of a difference of two perturbations is the difference of their
multiplier fields, when tested against periodic test fields. This module proves it for mode
weights, for the coercive chain and the cell chain (question `unforced`).

## The idea

A mode of a field is an average over a period and over the rotations about the axis, so it is
linear on the fields for which the average exists; for the fields of a perturbation it exists
at almost every point. The defining identity of a multiplier field tests `M` against a
periodic test field `ψ` and equals a term with `-tr H` plus a sum over the modes of terms that
are linear in the modes of `v` and `G`. Hence the right sides for `v₁`, `v₂` and `v₁ - v₂` add
up, and `M₁ - M₂ - M₃` is orthogonal to every periodic test field.

## Main results

* **all** `Breakdown.Coercive.Internal.DensityPassageLinear.multiplier_difference_pairing`: for
  admissible mode weights, two perturbations with the same period, and multiplier fields `M₁`,
  `M₂`, `M₃` of the first, of the second and of their difference,
  `∫₀¹ ∫ ⟨M₁ - M₂ - M₃, ψ⟩ = 0` for every periodic test field `ψ`. The proposition
  `ModeSquareSumHolds` is a hypothesis.
* **all** `Breakdown.Coercive.Internal.DensityPassageLinear.ae_mode_sub`: for two perturbations
  this holds almost everywhere, for all modes at once.
* **all** `Breakdown.Coercive.Internal.DensityPassageLinear.fieldModeSum_sub`: the sum over the
  modes in the defining identity of the multiplier field is additive under differences.
* **all** `Breakdown.Coercive.Internal.DensityPassageLinear.secondDerivPart_sub`: the term with
  `-tr H` is additive under differences.

There are 6 further lemmas.

## Relations

The module uses `Breakdown.Coercive.Internal.Field.fieldModeSum` and the integrability of its
terms from `NavierStokes.Unforced.Cert.CoerciveField`, and the local integrability of the
fields of a perturbation from `NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof`.
`NavierStokes.Unforced.Cert.CoerciveDensityPassage` uses `multiplier_difference_pairing` to
show that the multiplier fields of a smooth approximation converge.
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageMultiplier` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceEps` use the lemmas on differences of modes.

The module uses the shared lemmas `Breakdown.Coercive.Internal.ModeRotation.modeVel_sub` and
`Breakdown.Coercive.Internal.ModeRotation.modeGrad_sub` of
`NavierStokes.Unforced.Cert.CoerciveFieldModes`.

## What stays open

Nothing beyond the hypothesis `ModeSquareSumHolds`, which another module proves.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.DensityPassageLinear

open Internal.ModeRotation

/-- For two perturbations with the same period, the modes of `v₁ - v₂` and of `G₁ - G₂` are the
differences of the modes. That is, `modeVel ι (v₁ - v₂) = modeVel ι v₁ - modeVel ι v₂` and
`modeGrad ι (G₁ - G₂) = modeGrad ι G₁ - modeGrad ι G₂` at almost every `(σ, y)`, for all modes `ι`
at once. -/
theorem ae_mode_sub {Γ₁ Γ₂ : Set Symmetry} {P : ℝ} {v₁ v₂ : ℝ → Space → Space}
    {G₁ G₂ : ℝ → Space → (Space →L[ℝ] Space)} {H₁ H₂ : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g₁ g₂ : ℝ → Space → Space} (h₁ : IsPerturbation Γ₁ P v₁ G₁ H₁ g₁) (h₂ : IsPerturbation Γ₂ P v₂ G₂ H₂ g₂) :
    ∀ᵐ z : ℝ × Space, ∀ ι : ℤ × ℤ,
      modeVel ι (fun σ y => v₁ σ y - v₂ σ y) z.1 z.2 = modeVel ι v₁ z.1 z.2 - modeVel ι v₂ z.1 z.2 ∧
      modeGrad ι (fun σ y => G₁ σ y - G₂ σ y) z.1 z.2 = modeGrad ι G₁ z.1 z.2 - modeGrad ι G₂ z.1 z.2 := by
  obtain ⟨lv₁, lG₁, -⟩ := perturbationLocalIntegrabilityHolds_proof Γ₁ P v₁ G₁ H₁ g₁ h₁
  obtain ⟨lv₂, lG₂, -⟩ := perturbationLocalIntegrabilityHolds_proof Γ₂ P v₂ G₂ H₂ g₂ h₂
  filter_upwards [ae_integrable_orbit axialRotationHolds_proof lv₁, ae_integrable_orbit axialRotationHolds_proof lv₂,
    ae_integrable_orbit axialRotationHolds_proof lG₁, ae_integrable_orbit axialRotationHolds_proof lG₂]
    with z a₁ a₂ b₁ b₂
  exact fun ι => ⟨ModeRotation.modeVel_sub a₁ a₂ ι, ModeRotation.modeGrad_sub b₁ b₂ ι⟩

theorem ae_period {p : ℝ × Space → Prop} (h : ∀ᵐ z : ℝ × Space, p z) :
    ∀ᵐ z ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)), p z := by
  rw [restrict_eq]
  exact ae_restrict_of_ae h

theorem modeTerm_sub {C : Type} (m : ModeWeights C) {Γ₁ Γ₂ : Set Symmetry} {P : ℝ} {v₁ v₂ : ℝ → Space → Space}
    {G₁ G₂ : ℝ → Space → (Space →L[ℝ] Space)} {H₁ H₂ : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g₁ g₂ : ℝ → Space → Space} (h₁ : IsPerturbation Γ₁ P v₁ G₁ H₁ g₁) (h₂ : IsPerturbation Γ₂ P v₂ G₂ H₂ g₂)
    (ψ : ℝ → Space → Space) :
    ∀ᵐ z : ℝ × Space, ∀ ι : ℤ × ℤ,
      Internal.Field.termEps m (fun σ y => G₁ σ y - G₂ σ y) ψ ι z.1 z.2
          + termMu m (fun σ y => v₁ σ y - v₂ σ y) ψ ι z.1 z.2 =
        (Internal.Field.termEps m G₁ ψ ι z.1 z.2 + termMu m v₁ ψ ι z.1 z.2)
          - (Internal.Field.termEps m G₂ ψ ι z.1 z.2 + termMu m v₂ ψ ι z.1 z.2) := by
  filter_upwards [ae_mode_sub h₁ h₂] with z hz
  intro ι
  obtain ⟨e1, e2⟩ := hz ι
  unfold Internal.Field.termEps termMu
  rw [e1, e2, curlOfGrad_sub, cdot_sub_left, cdot_sub_left, mul_sub, mul_sub, Complex.sub_re, Complex.sub_re]
  ring

theorem fieldModeSum_sub (hPars : ModeSquareSumHolds) {C : Type} {m : ModeWeights C} {P : ℝ} {b : FlowBounds C}
    {w : Space → ℝ} {w₀ epsSup epsGradSup ratio : ℝ} (hm : m.IsAdmissible P b w w₀ epsSup epsGradSup ratio)
    {Γ₁ Γ₂ : Set Symmetry} {v₁ v₂ : ℝ → Space → Space}
    {G₁ G₂ : ℝ → Space → (Space →L[ℝ] Space)} {H₁ H₂ : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g₁ g₂ : ℝ → Space → Space} (h₁ : IsPerturbation Γ₁ P v₁ G₁ H₁ g₁) (h₂ : IsPerturbation Γ₂ P v₂ G₂ H₂ g₂)
    {ψ : ℝ → Space → Space} (hψ : IsPeriodicTestField ψ) :
    Internal.Field.fieldModeSum m (fun σ y => v₁ σ y - v₂ σ y) (fun σ y => G₁ σ y - G₂ σ y) ψ =
      Internal.Field.fieldModeSum m v₁ G₁ ψ - Internal.Field.fieldModeSum m v₂ G₂ ψ := by
  have hL := perturbationLocalSquareIntegrabilityHolds_proof
  have hD := PassageCommon.isPerturbation_sub h₁ h₂
  have hae := ae_period (modeTerm_sub m h₁ h₂ ψ)
  rw [Internal.Field.fieldModeSum_eq, Internal.Field.fieldModeSum_eq, Internal.Field.fieldModeSum_eq]
  have key : ∀ ι, (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y,
      (Internal.Field.termEps m (fun σ y => G₁ σ y - G₂ σ y) ψ ι σ y
        + termMu m (fun σ y => v₁ σ y - v₂ σ y) ψ ι σ y)) =
      (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, (Internal.Field.termEps m G₁ ψ ι σ y + termMu m v₁ ψ ι σ y))
        - ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y,
          (Internal.Field.termEps m G₂ ψ ι σ y + termMu m v₂ ψ ι σ y) := by
    intro ι
    have i1 := Internal.Field.fieldModeTerm_integrable hPars hL hm h₁ hψ ι
    have i2 := Internal.Field.fieldModeTerm_integrable hPars hL hm h₂ hψ ι
    have i3 := Internal.Field.fieldModeTerm_integrable hPars hL hm hD hψ ι
    rw [← integral_prod _ i1, ← integral_prod _ i2, ← integral_prod _ i3, ← integral_sub i1 i2]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    exact hz ι
  simp_rw [key]
  exact (Internal.Field.fieldModeTerm_summable hPars hL hm h₁ hψ).tsum_sub
    (Internal.Field.fieldModeTerm_summable hPars hL hm h₂ hψ)

/-- For two perturbations with the same period and a periodic test field `ψ`, `∫₀¹ ∫ ⟨-tr (H₁ - H₂),
ψ⟩ = ∫₀¹ ∫ ⟨-tr H₁, ψ⟩ - ∫₀¹ ∫ ⟨-tr H₂, ψ⟩`. -/
theorem secondDerivPart_sub {Γ₁ Γ₂ : Set Symmetry} {P : ℝ} {v₁ v₂ : ℝ → Space → Space}
    {G₁ G₂ : ℝ → Space → (Space →L[ℝ] Space)} {H₁ H₂ : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g₁ g₂ : ℝ → Space → Space} (h₁ : IsPerturbation Γ₁ P v₁ G₁ H₁ g₁) (h₂ : IsPerturbation Γ₂ P v₂ G₂ H₂ g₂)
    {ψ : ℝ → Space → Space} (hψ : IsPeriodicTestField ψ) :
    (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (-secondDerivTrace (H₁ σ y - H₂ σ y)) (ψ σ y)) =
      (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (-secondDerivTrace (H₁ σ y)) (ψ σ y))
        - ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (-secondDerivTrace (H₂ σ y)) (ψ σ y) := by
  have hI : ∀ {Γ : Set Symmetry} {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
      {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space},
      IsPerturbation Γ P v G H g →
      Integrable (fun z : ℝ × Space => inner ℝ (-secondDerivTrace (H z.1 z.2)) (ψ z.1 z.2))
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) := by
    intro Γ v G H g hv
    have hF : AEStronglyMeasurable (fun z : ℝ × Space => -secondDerivTrace (H z.1 z.2)) volume :=
      (secondDerivTrace_continuous.comp_aestronglyMeasurable hv.measurable_secondDeriv).neg
    have hF2 : periodLIntegral (fun σ y => ‖-secondDerivTrace (H σ y)‖ ^ 2) < ⊤ := by
      simpa only [norm_neg] using hv.sumSecondPartials_finite
    exact integrable_inner_prod (A := fun σ y => -secondDerivTrace (H σ y)) (B := ψ) hF
      (Internal.Field.testField_aestronglyMeasurable hψ) hF2 (Internal.Field.testField_sq_lt_top hψ)
  have i1 := hI h₁
  have i2 := hI h₂
  have i3 := hI (PassageCommon.isPerturbation_sub h₁ h₂)
  rw [← integral_prod _ i1, ← integral_prod _ i2, ← integral_prod _ i3, ← integral_sub i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [secondDerivTrace_sub, neg_sub, inner_sub_left, inner_neg_left]
  ring

theorem multiplier_difference_pairing (hPars : ModeSquareSumHolds) {C : Type} {m : ModeWeights C} {P : ℝ}
    {b : FlowBounds C} {w : Space → ℝ} {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P b w w₀ epsSup epsGradSup ratio)
    {Γ₁ Γ₂ : Set Symmetry} {v₁ v₂ : ℝ → Space → Space}
    {G₁ G₂ : ℝ → Space → (Space →L[ℝ] Space)} {H₁ H₂ : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g₁ g₂ : ℝ → Space → Space} (h₁ : IsPerturbation Γ₁ P v₁ G₁ H₁ g₁) (h₂ : IsPerturbation Γ₂ P v₂ G₂ H₂ g₂)
    {M₁ M₂ M₃ : ℝ → Space → Space} (hM₁ : m.IsMultiplierField v₁ G₁ H₁ M₁) (hM₂ : m.IsMultiplierField v₂ G₂ H₂ M₂)
    (hM₃ : m.IsMultiplierField (fun σ y => v₁ σ y - v₂ σ y) (fun σ y => G₁ σ y - G₂ σ y)
      (fun σ y => H₁ σ y - H₂ σ y) M₃)
    {ψ : ℝ → Space → Space} (hψ : IsPeriodicTestField ψ) :
    ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (M₁ σ y - M₂ σ y - M₃ σ y) (ψ σ y) = 0 := by
  have hT := Internal.Field.testField_aestronglyMeasurable hψ
  have hT2 := Internal.Field.testField_sq_lt_top hψ
  have i1 := integrable_inner_prod hM₁.1 hT hM₁.2.2.1 hT2
  have i2 := integrable_inner_prod hM₂.1 hT hM₂.2.2.1 hT2
  have i3 := integrable_inner_prod hM₃.1 hT hM₃.2.2.1 hT2
  have e1 : (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (M₁ σ y) (ψ σ y)) =
      (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (-secondDerivTrace (H₁ σ y)) (ψ σ y))
        + Internal.Field.fieldModeSum m v₁ G₁ ψ := hM₁.2.2.2.2 ψ hψ
  have e2 : (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (M₂ σ y) (ψ σ y)) =
      (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (-secondDerivTrace (H₂ σ y)) (ψ σ y))
        + Internal.Field.fieldModeSum m v₂ G₂ ψ := hM₂.2.2.2.2 ψ hψ
  have e3 : (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (M₃ σ y) (ψ σ y)) =
      (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (-secondDerivTrace (H₁ σ y - H₂ σ y)) (ψ σ y))
        + Internal.Field.fieldModeSum m (fun σ y => v₁ σ y - v₂ σ y) (fun σ y => G₁ σ y - G₂ σ y) ψ :=
    hM₃.2.2.2.2 ψ hψ
  have hsplit : (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (M₁ σ y - M₂ σ y - M₃ σ y) (ψ σ y)) =
      (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (M₁ σ y) (ψ σ y))
        - (∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (M₂ σ y) (ψ σ y))
        - ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (M₃ σ y) (ψ σ y) := by
    have i123 : Integrable (fun z : ℝ × Space => inner ℝ (M₁ z.1 z.2 - M₂ z.1 z.2 - M₃ z.1 z.2) (ψ z.1 z.2))
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) := by
      refine ((i1.sub i2).sub i3).congr (Filter.Eventually.of_forall fun z => ?_)
      simp only [Pi.sub_apply, inner_sub_left]
    rw [← integral_prod _ i1, ← integral_prod _ i2, ← integral_prod _ i3, ← integral_prod _ i123]
    calc (∫ z, inner ℝ (M₁ z.1 z.2 - M₂ z.1 z.2 - M₃ z.1 z.2) (ψ z.1 z.2)
          ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)))
        = ∫ z, ((inner ℝ (M₁ z.1 z.2) (ψ z.1 z.2) - inner ℝ (M₂ z.1 z.2) (ψ z.1 z.2))
            - inner ℝ (M₃ z.1 z.2) (ψ z.1 z.2))
          ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          simp only [inner_sub_left]
      _ = (∫ z, (inner ℝ (M₁ z.1 z.2) (ψ z.1 z.2) - inner ℝ (M₂ z.1 z.2) (ψ z.1 z.2))
            ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)))
          - ∫ z, inner ℝ (M₃ z.1 z.2) (ψ z.1 z.2)
            ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure Space)) := integral_sub (i1.sub i2) i3
      _ = _ := by rw [integral_sub i1 i2]
  rw [hsplit, e1, e2, e3, secondDerivPart_sub h₁ h₂ hψ, fieldModeSum_sub hPars hm h₁ h₂ hψ]
  ring

end Internal.DensityPassageLinear

end Coercive

end Breakdown
