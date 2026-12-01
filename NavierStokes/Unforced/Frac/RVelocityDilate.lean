/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StRealize
public import NavierStokes.Unforced.FreqTr.Realization
import PDE.Analysis.Complex.Definitions

/-!
# The velocity of a dilated element of `Freq.X` is the scaled velocity

## Motivation

The contradiction at the end of the chain on `ℝ³` compares the velocity of
`fracDilX α (1 - t) (u t)` with a rescaled copy of a continuous field. For that the abstract
dilation of `Freq.X` must act on velocities as the scaling
`scaleField α μ f = μ^{1-1/(2α)} f(μ^{1/(2α)} ·)`. This module proves it. It serves the
realization of the fractional equations, in the analogue with fractional dissipation
(question `unforced`).

## The idea

Both sides are continuous linear maps from `X` to `L⁶`: the velocity after the dilation, and
the scaling of functions in `L⁶` after the velocity. On the embedding of a test field `φ`
they agree: the dilation of `embedX φ` is `embedX (scaleField α μ φ)`, the scaled field is
again a test field, and the velocity of the embedding of a test field is the field. The span
of embedded test fields is dense in `X`, so the two maps are equal.

## Main results

* **all** `Breakdown.Freq.fracVelocityDilate`: `FracEmbedDilate α` implies
  `FracVelocityDilate α`: for `μ > 0` and `x` in `X`, `velocity (fracDilX α μ x)` equals
  `scaleField α μ (velocity x)` almost everywhere. The other three hypotheses of the theorem
  (`α > 0`, `FracDilationAlgebra α`, `DecayFieldScale α`) are not used.
* **general lemma** `Breakdown.Freq.FracInternal.VelocityScale.test_scale`: for `b ≠ 0` and a test
  field `φ`, `y ↦ a • φ (b • y)` is a test field.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StRealize`; the density of test
fields and the velocity come from `NavierStokes.Unforced.FreqTr.Realization`. The theorem is
closed in `NavierStokes.Unforced.Frac.RExports` as `Breakdown.Freq.fracVelocityDilate_holds`.

## What stays open

Nothing beyond `Breakdown.Freq.FracEmbedDilate`, which `Breakdown.Freq.fracEmbedDilate`
proves.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

namespace FracInternal.VelocityScale

theorem test_scale {a b : ℝ} (hb : b ≠ 0) {φ : Space → Space} (hφ : IsTestField φ) :
    IsTestField (fun y => a • φ (b • y)) := by
  obtain ⟨hs, hc, hd⟩ := hφ
  refine ⟨?_, ?_, fun y => ?_⟩
  · exact (hs.comp (contDiff_const_smul _)).const_smul _
  · exact (hc.comp_smul hb).comp_left (g := fun v : Space => a • v) (smul_zero _)
  · have hA : HasFDerivAt (fun y : Space => b • y)
        (b • ContinuousLinearMap.id ℝ Space) y := (hasFDerivAt_id (𝕜 := ℝ) y).const_smul b
    have hfd : HasFDerivAt (fun y => a • φ (b • y))
        (a • (fderiv ℝ φ (b • y)).comp (b • ContinuousLinearMap.id ℝ Space)) y :=
      (((hs.differentiable (by simp) _).hasFDerivAt.comp y hA).const_smul a)
    unfold divergenceAt
    rw [hfd.fderiv]
    have h0 := hd (b • y)
    unfold divergenceAt at h0
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, map_smul,
      PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, h0]
    ring

end FracInternal.VelocityScale

open Internal.VelocityRotate FracInternal.VelocityScale in
theorem fracVelocityDilate (α : ℝ) (_hα : 0 < α) (_h1 : FracDilationAlgebra α)
    (h2 : FracEmbedDilate α) (_h3 : DecayFieldScale α) : FracVelocityDilate α := by
  intro μ hμ x
  have hb : μ ^ (1 / (2 * α)) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
  have hD : MeasurePreserving (fun y : Space => μ ^ (1 / (2 * α)) • y) volume
      (ENNReal.ofReal |((μ ^ (1 / (2 * α))) ^ Module.finrank ℝ Space)⁻¹| • volume) :=
    ⟨(continuous_const_smul _).measurable, Measure.map_addHaar_smul volume hb⟩
  have key := eq_of_test testDense_holds.2 testSpan_holds (fracDilX α μ).continuous
    (compOp hD ENNReal.ofReal_ne_top (μ ^ (1 - 1 / (2 * α)) • ContinuousLinearMap.id ℝ Space))
    (fun φ hφ => by
      have ht : IsTestField (scaleField α μ φ) := test_scale hb hφ
      rw [h2 μ φ hμ (Breakdown.isDecayField_of_isTestField hφ), velocity_spec velocity_holds _ ht,
        velocity_spec velocity_holds _ hφ, compOp_toLp hD _ _ (memLp_test hφ)]
      rfl) x
  rw [key]
  exact compOp_ae hD _ _ (velocity x)

end Breakdown.Freq
