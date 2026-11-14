/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Transport.Flow.Noncompact

/-!
# Removing the square-root regularization

The Grönwall argument of §3.6 works with the regularized root `√(X + δ²)` to avoid
differentiating the square root at zero. Since `√(X + δ²) ≤ √X + δ`, an integral inequality
for the regularized roots passes to the limit `δ → 0` along the cutoff scales. What remains
is the inequality for `√X`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.MetricRootLimit

open MeasureTheory Set Real InnerProductSpace Euler.NoncompactTransport
open scoped Topology

/-- A regularized square root differs from the nonnegative root by at most the regularization. -/
theorem regularized_root_le (q δ : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ) :
    √(q + δ ^ 2) ≤ √q + δ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (sqrt_nonneg q) hδ, ?_⟩
  have hsq := sq_sqrt hq
  have hp := mul_nonneg (sqrt_nonneg q) hδ
  nlinarith

/-- The canonical positive regularization sequence converges at every quadratic energy value. -/
theorem regularized_root_tendsto (q : ℝ) :
    Filter.Tendsto (fun n ↦ √(q + cutoffScale n ^ 2)) Filter.atTop (𝓝 (√q)) := by
  have hq : Filter.Tendsto (fun n ↦ q + cutoffScale n ^ 2) Filter.atTop (𝓝 q) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using
      (tendsto_const_nhds.add (cutoffScale_tendsto.pow 2))
  exact (continuous_sqrt.tendsto q).comp hq

end Euler.MetricRootLimit
