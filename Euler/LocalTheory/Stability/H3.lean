/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Energy.H3.Envelope

/-!
# Uniform H³ stability and no gradient escape

The reference size of an Euler evolution is the largest four-word tensor norm along its
interval, and it is a four-word bound at every time. With it, `h3_stability` controls the
`H³` distance to any evolution whose initial `H³` distance is at most `ε`, by
`640·ε·exp(3·stabilityConstant·T)` once this is at most `1/2`. For a sequence of evolutions
with initial distances tending to zero, the `H³` distances at arbitrary sampled times tend to
zero. The gradient of the reference is continuous in time at each point. This is the bootstrap
after (6.5) in §6.2, on a common horizon. `Euler.LocalTheory.Stability.VaryingHorizon` lets the
horizons of the comparison evolutions vary, and `Euler.Analysis.Sobolev.Limits.H3CurlConvergence`
uses the common-horizon form for the pointwise convergence of the curls.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 19.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev.Evolution

open Set Filter MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerMeanSobolevBoundedField Finset
open scoped ContDiff Topology BoundedContinuousFunction

variable {T : ℝ} {hT : 0 ≤ T}

/-- The four-word tensor norm of the reference velocity as a continuous path. -/
def referenceNormPath (U : Evolution T hT) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ tensorNorm 4 (U.velocity t), by
    apply continuous_finsetSum
    intro n _
    exact (U.velocity_continuous n).norm⟩

/-- The largest four-word tensor norm of the reference velocity on `[0,T]`. -/
def referenceSize (U : Evolution T hT) : ℝ := ‖U.referenceNormPath‖

/-- The reference size is nonnegative. -/
theorem referenceSize_nonneg (U : Evolution T hT) : 0 ≤ U.referenceSize := norm_nonneg _

/-- The reference size is a four-word bound at every time. -/
theorem referenceWordBound (U : Evolution T hT) (t : Icc (0 : ℝ) T) :
    WordBound 4 U.referenceSize (U.velocity t) := by
  have h := (U.referenceNormPath).norm_coe_le_norm t
  change ‖tensorNorm 4 (U.velocity t)‖ ≤ U.referenceSize at h
  rw [Real.norm_of_nonneg (tensorNorm_nonneg 4 (U.velocity t))] at h
  intro n hn w
  exact (wordBound_tensorNorm 4 (U.velocity t) n hn w).trans h

/-- The gradient of the velocity at a fixed point is continuous in time. -/
theorem gradient_continuous (U : Evolution T hT) (x : ℝ^3) :
    Continuous (fun t ↦ fderiv ℝ (U.velocity t).field x) := by
  have h := (BoundedContinuousFunction.evalCLM ℝ x :
      (ℝ^3 →ᵇ (ℝ^3 →L[ℝ] ℝ^3)) →L[ℝ] (ℝ^3 →L[ℝ] ℝ^3)).continuous.comp
    (continuous_finiteField (fun t ↦ (U.velocity t).derivative)
      (continuous_jetLp_derivative U.velocity U.velocity_continuous))
  have he : (fun t ↦ fderiv ℝ (U.velocity t).field x) =
      fun t ↦ (BoundedContinuousFunction.evalCLM ℝ x)
        (finiteField ((U.velocity t).derivative)) := by
    funext t
    exact (finiteField_apply ((U.velocity t).derivative) x).symm
  rw [he]
  exact h

/-- Eventually the `H³` distance is at most `640·ε n·exp(3·stabilityConstant·T)` on `[0,T]`. -/
private theorem eventually_h3_bound (U : Evolution T hT) (V : ℕ → Evolution T hT)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hinit : ∀ n, tensorNorm 3 (U.difference (V n) ⟨0, le_rfl, hT⟩) ≤ ε n) :
    ∀ᶠ n in atTop, ∀ t : Icc (0 : ℝ) T,
      tensorNorm 3 (U.difference (V n) t) ≤
        640 * ε n * Real.exp (3 * stabilityConstant U.referenceSize * T) := by
  have hb : Tendsto (fun n ↦ 640 * ε n * Real.exp (3 * stabilityConstant U.referenceSize * T))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hlim.const_mul 640).mul_const
      (Real.exp (3 * stabilityConstant U.referenceSize * T))
  have hs : ∀ᶠ n in atTop, 640 * ε n * Real.exp (3 * stabilityConstant U.referenceSize * T) ≤
      1 / 2 :=
    hb.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hs] with n hn t
  exact U.h3_stability (V n) U.referenceSize (ε n) U.referenceWordBound (hε n) (hinit n) hn t

/-- The `H³` distances at arbitrary sampled times tend to zero. -/
theorem sampled_h3_tendsto_zero (U : Evolution T hT) (V : ℕ → Evolution T hT)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hinit : ∀ n, tensorNorm 3 (U.difference (V n) ⟨0, le_rfl, hT⟩) ≤ ε n)
    (times : ℕ → Icc (0 : ℝ) T) :
    Tendsto (fun n ↦ tensorNorm 3 (U.difference (V n) (times n))) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n ↦ tensorNorm_nonneg 3 _))
    ((U.eventually_h3_bound V ε hε hlim hinit).mono (fun n hn ↦ hn (times n)))
  simpa only [mul_zero, zero_mul] using (hlim.const_mul 640).mul_const
    (Real.exp (3 * stabilityConstant U.referenceSize * T))

end EulerOrdinarySobolev.Evolution
