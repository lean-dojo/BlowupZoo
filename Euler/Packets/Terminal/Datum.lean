/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Gevrey.PeriodicProfile
public import Euler.Analysis.Cutoffs.Spatial
public import Euler.Analysis.Cylinder.Translation.Compact
import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# The terminal datum

The primary endpoint datum of §3.5 of the Euler paper is `χ₁(y) f_δ(θ) ξ_T`: the even cutoff `χ₁` of
§3.1, the odd periodic profile `f_δ` of (3.4), and a constant vector `ξ_T`. The periodic variable
has period `2π`. The cutoff makes the datum compactly supported, so it lies in the cylinder `L²`
space and all its translates depend smoothly on the shift. The datum also has the two structural
properties that §3.4 uses: it is odd, and it has mean zero in `θ`.

## Main definitions

* `field`: the pointwise datum `χ₁(y) f_δ(θ) ξ`.
* `compactField`: the datum as a smooth compactly supported cylinder field.
* `terminal`: the datum as an element of the cylinder `L²` space.

## Main results

* `terminal_orbit_contDiff`: translating the datum is a smooth map into `L²`.
* `field_odd`: the datum is odd.
* `field_integral_zero`: the datum has mean zero in `θ`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1, 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.SpatialCutoffs Euler.PeriodicProfile Euler.CylinderCompact Euler.LpCylinderTranslation
open scoped ContDiff

/-- The period `2π` of the phase variable. -/
abbrev period : ℝ := 2 * Real.pi

/-- The period `2π` is positive. -/
instance period_pos : Fact (0 < period) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- The scalar datum `χ₁(y) f_δ(θ)` on the cylinder. -/
@[expose] def scalarField (δ : ℝ) (x : LiftDomain period) : ℝ :=
  innerCutoff x.1 * (profile_periodic δ).lift x.2

/-- The terminal datum `χ₁(y) f_δ(θ) ξ` with a constant vector `ξ`. -/
@[expose] def field {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (ξ : U) (x : LiftDomain period) : U := scalarField δ x • ξ

/-- The scalar datum at a lifted point `(y, θ)`. -/
@[simp] theorem scalarField_coe (δ : ℝ) (y : ℝ^3) (θ : ℝ) :
    scalarField δ (y, (θ : AddCircle period)) = innerCutoff y * profile δ θ := by rfl

/-- The terminal datum at a lifted point `(y, θ)`. -/
@[simp] theorem field_coe {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (ξ : U) (y : ℝ^3) (θ : ℝ) :
    field δ ξ (y, (θ : AddCircle period)) = (innerCutoff y * profile δ θ) • ξ := by rfl

/-- The local lift of the scalar datum around `(y, θ)` is `a ↦ χ₁(y + a₁)
f_δ(θ + a₂)`. -/
theorem local_scalarField (δ : ℝ) (y : ℝ^3) (θ : ℝ) :
    localFieldLift period (scalarField δ) (y, (θ : AddCircle period)) =
      fun a : LiftTangent ↦ innerCutoff (y+a.1) * profile δ (θ+a.2) := by rfl

/-- The scalar datum is smooth in local coordinates. -/
theorem scalarField_smooth (δ : ℝ) (hδ : 0 < δ) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (scalarField δ) x) := by
  rcases x with ⟨y, θ⟩
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective θ
  rw [← hs, local_scalarField]
  exact (innerCutoff_contDiff.comp (contDiff_const.add contDiff_fst)).mul
    ((profile_contDiff δ hδ).comp (contDiff_const.add contDiff_snd))

/-- The terminal datum is smooth in local coordinates. -/
theorem field_smooth {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) (x : LiftDomain period) :
    ContDiff ℝ ∞ (localFieldLift period (field δ ξ) x) :=
  (scalarField_smooth δ hδ x).smul contDiff_const

/-- The compact set `supp χ₁ × T` containing the support of the datum. -/
def supportSet : Set (LiftDomain period) := tsupport innerCutoff ×ˢ Set.univ

/-- The support set is compact. -/
theorem supportSet_compact : IsCompact supportSet :=
  innerCutoff_compactSupport.prod isCompact_univ

/-- The datum vanishes outside the support of the cutoff. -/
theorem field_zero_outside {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (ξ : U) (x : LiftDomain period) (hx : x.1 ∉ tsupport innerCutoff) :
    field δ ξ x = 0 := by
  simp only [field, scalarField, image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_smul]

/-- The support of the datum lies in the support set. -/
theorem field_support {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (ξ : U) : tsupport (field δ ξ) ⊆ supportSet := by
  apply closure_minimal _ supportSet_compact.isClosed
  intro x hx
  refine ⟨?_, Set.mem_univ _⟩
  by_contra hn
  exact hx (field_zero_outside δ ξ x hn)

/-- The terminal datum has compact support. -/
theorem field_compact {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (ξ : U) : HasCompactSupport (field δ ξ) :=
  supportSet_compact.of_isClosed_subset (isClosed_tsupport _) (field_support δ ξ)

/-- The terminal datum as a smooth compactly supported cylinder field. -/
@[expose] def compactField {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) : CompactField period U where
  field := field δ ξ
  compact := field_compact δ ξ
  smooth := field_smooth δ hδ ξ

/-- The terminal datum as an element of the cylinder `L²` space. -/
@[expose] def terminal {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) : CylinderL2 period U := (compactField δ hδ ξ).toLp

/-- The `L²` terminal datum agrees almost everywhere with the pointwise
datum. -/
theorem terminal_ae {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) : terminal δ hδ ξ =ᵐ[liftMeasure period] field δ ξ :=
  (compactField δ hδ ξ).toLp_ae

/-- Translating the terminal datum is a smooth map into `L²`. -/
theorem terminal_orbit_contDiff {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (hδ : 0 < δ) (ξ : U) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ translate period a (terminal δ hδ ξ)) :=
  (compactField δ hδ ξ).translation_contDiff

/-- The terminal datum is odd. -/
theorem field_odd {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (δ : ℝ) (ξ : U) (x : LiftDomain period) : field δ ξ (-x) = -field δ ξ x := by
  rcases x with ⟨y, θ⟩
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective θ
  rw [← hs]
  change field δ ξ (-y, -(s : AddCircle period)) = -field δ ξ (y, (s : AddCircle period))
  rw [← AddCircle.coe_neg, field_coe, field_coe, innerCutoff_even, profile_odd, mul_neg, neg_smul]

/-- The profile `f_δ` has mean zero over one period. -/
private theorem profile_integral_zero (δ : ℝ) :
    (∫ θ in (0 : ℝ)..period, profile δ θ) = 0 := by
  have h := (profile_periodic δ).intervalIntegral_add_eq 0 (-Real.pi)
  have he : -Real.pi + period = Real.pi := by ring
  simpa only [zero_add, he, profile_mean_zero] using h

/-- The terminal datum has mean zero in `θ` at every `y`. -/
theorem field_integral_zero {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (δ : ℝ) (ξ : U) (y : ℝ^3) :
    (∫ θ in (0 : ℝ)..period, field δ ξ (y, (θ : AddCircle period))) = 0 := by
  simp only [field_coe, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_const_mul, profile_integral_zero, mul_zero, zero_smul]

end Euler.PacketTerminalDatum
