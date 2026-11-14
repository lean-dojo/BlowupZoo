/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.MeasureTheory.LpNorm

public import Euler.Mean.Harmonic.Energy.SmallBall
public import Euler.Analysis.Transport.Flow.Noncompact
public import Euler.Mean.Localization.ScalarMollification
import PDE.Analysis.Calculus.Laplacian.Dilation
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Mollifier limits for weak harmonicity

The Laplacian scales as `a²` under dilation, so the interior bound on `B_{1/2}` rescales to a
squared bound on `B_{1/4}` with constant `8 C_int²`. A fixed shrinking sequence of compact
mollifiers recovers every scalar L² function almost everywhere, so the uniform pointwise bound
for the mollified harmonic functions passes to the weakly harmonic function itself. The dilation
formula for the Laplacian is LeanPDE's `ContDiffAt.laplacian_comp_const_smul`.

## Main definitions

* `ScalarWeakHarmonicOn`: weak harmonicity tested against smooth compactly supported scalars.
* `interiorMollifier`: the shrinking sequence of interior mollifiers.

## Main results

* `scalarMollification_ae_tendsto`: mollifications converge almost everywhere.
* `ae_bound_of_scalarMollification_bound`: uniform bounds pass to the limit.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

section

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff

/-- The dilation `x ↦ f(x/2)`. -/
def halfScale (f : ℝ^3 → ℝ) : ℝ^3 → ℝ := fun x ↦ f ((1/2 : ℝ) • x)

/-- Dilation preserves smoothness. -/
private theorem halfScale_smooth (f : ℝ^3 → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (halfScale f) := by
  exact hf.comp (contDiff_id.const_smul (1/2 : ℝ))

/-- Dilation preserves L². -/
private theorem halfScale_memLp (f : ℝ^3 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hLp : MemLp f 2 volume) : MemLp (halfScale f) 2 volume := by
  apply (memLp_two_iff_integrable_sq (halfScale_smooth f hf).continuous.aestronglyMeasurable).2
  exact ((memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).1 hLp).comp_smul
    (R := (1/2 : ℝ)) (by norm_num)

/-- `‖f(·/2)‖₂² = 8 ‖f‖₂²` on ℝ³. -/
private theorem halfScale_energy (f : ℝ^3 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hLp : MemLp f 2 volume) :
    lpNorm (halfScale f) 2 volume ^ 2 = 8 * lpNorm f 2 volume ^ 2 := by
  rw [← (halfScale_memLp f hf hLp).integral_sq_eq_lpNorm_sq,
    ← hLp.integral_sq_eq_lpNorm_sq]
  change (∫ x, f ((1/2 : ℝ) • x) ^ 2) = _
  rw [Measure.integral_comp_smul volume (fun x ↦ f x ^ 2) (1/2 : ℝ)]
  norm_num [smul_eq_mul]

/-- A function harmonic on `B_{1/2}` dilates to one harmonic on `B_1`. -/
private theorem halfScale_harmonic (f : ℝ^3 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hharmonic : ∀ x ∈ Metric.ball 0 (1 / 2 : ℝ), Δ f x = 0) :
    ∀ x ∈ Metric.ball 0 (1 : ℝ), Δ (halfScale f) x = 0 := by
  intro x hx
  change Δ (fun y ↦ f ((1/2 : ℝ) • y)) x = 0
  rw [(hf.contDiffAt.of_le (by simp)).laplacian_comp_const_smul]
  have hx' : (1/2 : ℝ) • x ∈ Metric.ball (0 : ℝ^3) (1/2 : ℝ) := by
    simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1/2 : ℝ))]
    linarith
  rw [hharmonic _ hx', smul_zero]

/-- The quarter-ball constant `8 C_int²`. -/
def harmonicQuarterBallConstant : ℝ := 8 * harmonicInteriorConstant ^ 2

/-- The quarter-ball constant is nonnegative. -/
theorem harmonicQuarterBallConstant_nonneg : 0 ≤ harmonicQuarterBallConstant := by cas

/-- A smooth L² function harmonic on `B_{1/2}` satisfies `f² ≤ harmonicQuarterBallConstant · ‖f‖₂²`
on `B̄_{1/4}`. -/
theorem harmonic_pointwise_quarterBall_sq (f : ℝ^3 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hLp : MemLp f 2 volume) (hharmonic : ∀ x ∈ Metric.ball 0 (1 / 2 : ℝ), Δ f x = 0)
    (x : ℝ^3) (hx : x ∈ Metric.closedBall 0 (1 / 4 : ℝ)) :
    f x ^ 2 ≤ harmonicQuarterBallConstant * lpNorm f 2 volume ^ 2 := by
  have hx' : (2 : ℝ) • x ∈ Metric.closedBall (0 : ℝ^3) (1/2 : ℝ) := by
    simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    linarith
  have H := harmonic_pointwise_halfBall (halfScale f) (halfScale_smooth f hf)
    (halfScale_memLp f hf hLp) (halfScale_harmonic f hf hharmonic) ((2 : ℝ) • x) hx'
  have heval : halfScale f ((2 : ℝ) • x) = f x := by cas
  rw [heval] at H
  have H2 := pow_le_pow_left₀ (abs_nonneg (f x)) H 2
  rw [sq_abs, mul_pow, halfScale_energy f hf hLp] at H2
  unfold harmonicQuarterBallConstant
  nlinarith

end EulerMeanHarmonic

end

end

section

/-! ## A shrinking compact mollifier and distributional harmonicity -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian Euler.NoncompactTransport
open scoped ContDiff Convolution Topology

/-- Harmonicity tested against smooth compactly supported scalar functions. -/
@[expose] def ScalarWeakHarmonicOn (U : Set ℝ^3) (f : ℝ^3 → ℝ) : Prop :=
  ∀ φ : ℝ^3 → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ → tsupport φ ⊆ U →
    (∫ x, f x * Δ φ x) = 0

/-- The `n`th interior mollifier, a bump with radii `s_n/16` and `s_n/8` for a shrinking scale
`s_n`. -/
def interiorMollifier (n : ℕ) : ContDiffBump (0 : ℝ^3) where
  rIn := (1/16 : ℝ) * cutoffScale n
  rOut := (1/8 : ℝ) * cutoffScale n
  rIn_pos := mul_pos (by norm_num) (cutoffScale_pos n)
  rIn_lt_rOut := by
    have hc := cutoffScale_pos n
    nlinarith

/-- The interior mollifiers have outer radius at most `1/4`. -/
theorem interiorMollifier_rOut_le (n : ℕ) : (interiorMollifier n).rOut ≤ 1/4 := by
  change (1/8 : ℝ) * cutoffScale n ≤ 1/4
  have hc := cutoffScale_le_one n
  linarith

/-- The outer radii of the interior mollifiers tend to zero. -/
private theorem interiorMollifier_rOut_tendsto :
    Filter.Tendsto (fun n ↦ (interiorMollifier n).rOut) Filter.atTop (𝓝 (0 : ℝ)) := by
  simpa only [interiorMollifier, mul_zero] using cutoffScale_tendsto.const_mul (1/8 : ℝ)

/-- The interior mollifiers have bounded shape, `rOut ≤ 2 rIn`. -/
private theorem interiorMollifier_shape (n : ℕ) :
    (interiorMollifier n).rOut ≤ 2 * (interiorMollifier n).rIn := by
  change (1/8 : ℝ) * cutoffScale n ≤ 2 * ((1/16 : ℝ) * cutoffScale n)
  ring_nf
  exact le_rfl

/-- The mollifications of an L² function by the interior mollifiers converge to it almost
everywhere. -/
private theorem scalarMollification_ae_tendsto (f : ℝ^3 → ℝ) (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂volume, Filter.Tendsto (fun n ↦ scalarMollification (interiorMollifier n) f x)
      Filter.atTop (𝓝 (f x)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    interiorMollifier_rOut_tendsto (Filter.Eventually.of_forall interiorMollifier_shape)
    (hf.locallyIntegrable (by norm_num))

/-- A uniform bound `(φ_n ⋆ f)² ≤ C` on `U` for all interior mollifiers gives `f² ≤ C` almost
everywhere on `U`. -/
theorem ae_bound_of_scalarMollification_bound (f : ℝ^3 → ℝ) (hf : MemLp f 2 volume)
    (U : Set ℝ^3) (C : ℝ)
    (hbound : ∀ n x, x ∈ U → scalarMollification (interiorMollifier n) f x ^ 2 ≤ C) :
    ∀ᵐ x ∂volume, x ∈ U → f x ^ 2 ≤ C := by
  filter_upwards [scalarMollification_ae_tendsto f hf] with x hx
  intro hxU
  exact le_of_tendsto (hx.pow 2) (Filter.Eventually.of_forall fun n ↦ hbound n x hxU)

end EulerMeanHarmonic

end

end
