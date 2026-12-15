module

public import PDE.Fluid.Boussinesq.VorticityStream.DynamicRescaling.Clock

/-!
# Inverse dynamic rescaling on a real normed space

## Motivation

Does reconstructing a scalar field preserve its joint regularity in space and time?

## The idea

The inverse clock depends only on physical time. Compose the scalar with this clock and the
inverse spatial dilation, then multiply by the reciprocal amplitude. Positivity of the spatial
scale and nonvanishing of the amplitude justify the two reciprocals.

## Main results

* `differentiableAt_undo`: pointwise joint differentiability at an attained time (all fields).
* `contDiffOn_undo`: joint C¹ regularity on the physical image of any time set (all fields).

## Relations

Uses `DynamicRescalingData.ofRates` and the regularity of its clock. The vorticity and temperature
in `Boussinesq.BoundaryBlowup` use these results with different amplitudes.

## What stays open

No assertion is made about times outside the range of the physical clock.
-/

@[expose] public noncomputable section

namespace Boussinesq.DynamicRescalingData.InverseChart

open Set Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l₀ : ℝ} {cl cω : ℝ → ℝ}

/-- The undone scalar `A(t⁻¹(t))⁻¹ f(C_l(t⁻¹(t))⁻¹ y, t⁻¹(t))`. -/
def undo (l₀ : ℝ) (cl cω : ℝ → ℝ) (A : ℝ → ℝ) (f : E → ℝ → ℝ) (p : E × ℝ) : ℝ :=
  (A ((ofRates l₀ cl cω).rescaledTime p.2))⁻¹ *
    f (((ofRates l₀ cl cω).spatialScale ((ofRates l₀ cl cω).rescaledTime p.2))⁻¹ • p.1)
      ((ofRates l₀ cl cω).rescaledTime p.2)

/-- The point `(C_l(t⁻¹(t))⁻¹ y, t⁻¹(t))` of the rescaled variables. -/
def chart (l₀ : ℝ) (cl cω : ℝ → ℝ) (p : E × ℝ) : E × ℝ :=
  (((ofRates l₀ cl cω).spatialScale ((ofRates l₀ cl cω).rescaledTime p.2))⁻¹ • p.1,
    (ofRates l₀ cl cω).rescaledTime p.2)

/-- At a time in the image of the physical clock, the chart recovers the rescaled time. -/
theorem chart_physicalTime (hcω : Continuous cω) (y : E) (τ : ℝ) :
    chart l₀ cl cω (y, (ofRates l₀ cl cω).physicalTime τ) =
      (((ofRates l₀ cl cω).spatialScale τ)⁻¹ • y, τ) := by
  simp [chart, rescaledTime_ofRates_physicalTime cl hcω]

/-- The space-time chart is differentiable at every time in the range of the clock. -/
theorem differentiableAt_chart (hl₀ : 0 < l₀) (hcl : Continuous cl)
    (hcω : Continuous cω) (y : E) (τ : ℝ) :
    DifferentiableAt ℝ (chart l₀ cl cω) (y, (ofRates l₀ cl cω).physicalTime τ) := by
  have hσ : DifferentiableAt ℝ (fun p : E × ℝ ↦ (ofRates l₀ cl cω).rescaledTime p.2)
      (y, (ofRates l₀ cl cω).physicalTime τ) :=
    (rescaledTime_ofRates_hasStrictDerivAt cl hcω τ).hasDerivAt.differentiableAt.comp
      (y, (ofRates l₀ cl cω).physicalTime τ) differentiableAt_snd
  have hL : DifferentiableAt ℝ
      (fun p : E × ℝ ↦ (ofRates l₀ cl cω).spatialScale ((ofRates l₀ cl cω).rescaledTime p.2))
      (y, (ofRates l₀ cl cω).physicalTime τ) :=
    ((contDiff_spatialScale_ofRates cω hcl).differentiable (by norm_num) _).comp _ hσ
  have hLne : (ofRates l₀ cl cω).spatialScale
      ((ofRates l₀ cl cω).rescaledTime (y, (ofRates l₀ cl cω).physicalTime τ).2) ≠ 0 :=
    (spatialScale_ofRates_pos hl₀ cl cω _).ne'
  exact ((hL.inv hLne).smul differentiableAt_fst).prodMk hσ

/-- The chart is jointly C¹ on the range of the physical clock. -/
theorem contDiffOn_chart (hl₀ : 0 < l₀) (hcl : Continuous cl) (hcω : Continuous cω) :
    ContDiffOn ℝ 1 (chart (E := E) l₀ cl cω) (univ ×ˢ range (ofRates l₀ cl cω).physicalTime) := by
  have hσ : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ (ofRates l₀ cl cω).rescaledTime p.2)
      (univ ×ˢ range (ofRates l₀ cl cω).physicalTime) :=
    (contDiffOn_rescaledTime_ofRates cl hcω).comp contDiff_snd.contDiffOn
      fun p hp ↦ hp.2
  have hL : ContDiffOn ℝ 1
      (fun p : E × ℝ ↦ (ofRates l₀ cl cω).spatialScale ((ofRates l₀ cl cω).rescaledTime p.2))
      (univ ×ˢ range (ofRates l₀ cl cω).physicalTime) :=
    (contDiff_spatialScale_ofRates cω hcl).comp_contDiffOn hσ
  exact ((hL.inv fun p _ ↦ (spatialScale_ofRates_pos hl₀ cl cω _).ne').smul
    contDiff_fst.contDiffOn).prodMk hσ

/-- A jointly differentiable scalar remains differentiable after undoing both scalings. -/
theorem differentiableAt_undo (hl₀ : 0 < l₀) (hcl : Continuous cl) (hcω : Continuous cω)
    {A : ℝ → ℝ} (hA : ContDiff ℝ 1 A) (hA0 : ∀ τ, A τ ≠ 0) {f : E → ℝ → ℝ} {y : E}
    {τ : ℝ} (hf : DifferentiableAt ℝ (uncurry f) (((ofRates l₀ cl cω).spatialScale τ)⁻¹ • y, τ)) :
    DifferentiableAt ℝ (undo l₀ cl cω A f) (y, (ofRates l₀ cl cω).physicalTime τ) := by
  have hσ : DifferentiableAt ℝ (fun p : E × ℝ ↦ (ofRates l₀ cl cω).rescaledTime p.2)
      (y, (ofRates l₀ cl cω).physicalTime τ) :=
    (rescaledTime_ofRates_hasStrictDerivAt cl hcω τ).hasDerivAt.differentiableAt.comp
      (y, (ofRates l₀ cl cω).physicalTime τ) differentiableAt_snd
  have hAσ : DifferentiableAt ℝ (fun p : E × ℝ ↦ (A ((ofRates l₀ cl cω).rescaledTime p.2))⁻¹)
      (y, (ofRates l₀ cl cω).physicalTime τ) :=
    ((hA.differentiable (by norm_num) _).comp _ hσ).inv (hA0 _)
  have hfc : DifferentiableAt ℝ (fun p ↦ uncurry f (chart l₀ cl cω p))
      (y, (ofRates l₀ cl cω).physicalTime τ) :=
    (by rw [chart_physicalTime hcω]; exact hf :
      DifferentiableAt ℝ (uncurry f) (chart l₀ cl cω (y, (ofRates l₀ cl cω).physicalTime τ))).comp
      _ (differentiableAt_chart hl₀ hcl hcω y τ)
  exact hAσ.mul hfc

/-- Undoing a nonvanishing C¹ amplitude preserves joint C¹ regularity on the physical time image. -/
theorem contDiffOn_undo (hl₀ : 0 < l₀) (hcl : Continuous cl) (hcω : Continuous cω)
    {A : ℝ → ℝ} (hA : ContDiff ℝ 1 A) (hA0 : ∀ τ, A τ ≠ 0) {f : E → ℝ → ℝ} {U : Set ℝ}
    (hf : ContDiffOn ℝ 1 (uncurry f) (univ ×ˢ U)) :
    ContDiffOn ℝ 1 (undo l₀ cl cω A f) (univ ×ˢ ((ofRates l₀ cl cω).physicalTime '' U)) := by
  have hsub : univ ×ˢ ((ofRates l₀ cl cω).physicalTime '' U) ⊆
      univ ×ˢ range (ofRates l₀ cl cω).physicalTime :=
    prod_mono (subset_refl (univ : Set E)) (image_subset_range _ _)
  have hσ : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ (ofRates l₀ cl cω).rescaledTime p.2)
      (univ ×ˢ range (ofRates l₀ cl cω).physicalTime) :=
    (contDiffOn_rescaledTime_ofRates cl hcω).comp contDiff_snd.contDiffOn
      fun p hp ↦ hp.2
  have hAσ : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ (A ((ofRates l₀ cl cω).rescaledTime p.2))⁻¹)
      (univ ×ˢ range (ofRates l₀ cl cω).physicalTime) :=
    (hA.comp_contDiffOn hσ).inv fun _ _ ↦ hA0 _
  have hmaps : MapsTo (chart (E := E) l₀ cl cω) (univ ×ˢ ((ofRates l₀ cl cω).physicalTime '' U))
      (univ ×ˢ U) := by
    rintro ⟨y, _⟩ ⟨-, τ, hτ, rfl⟩
    rw [chart_physicalTime hcω]
    exact ⟨mem_univ _, hτ⟩
  exact (hAσ.mono hsub).mul (hf.comp ((contDiffOn_chart hl₀ hcl hcω).mono hsub) hmaps)

end Boussinesq.DynamicRescalingData.InverseChart
