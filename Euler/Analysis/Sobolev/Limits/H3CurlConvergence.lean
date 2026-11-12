/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Stability.H3

/-!
# Curl convergence from initial `H³` convergence

For ordinary Euler evolutions on a common interval, `H³` convergence of the initial differences
propagates by the `H³` stability estimate to `H³` convergence at every sampled time. The Sobolev
embedding `real_smooth_fderiv_le_H3` then bounds the first derivatives pointwise, so the curls
converge at every point and time. For the packet solutions the initial convergence is (6.3) of
§6.1. `Euler.Vorticity.Confinement.Canonical` uses the curl convergence to pass the common
vorticity support of the packet solutions to the maximal solution. This serves the Comparator
transfer and has no counterpart in the paper.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 18.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev.Evolution

open Set Filter MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field
  Euler.SmoothSobolev EulerMeanBoundary EulerMeanCutoffCurl
open scoped ContDiff Topology

variable {T : ℝ} {hT : 0 ≤ T}

/-- If the initial `H³` differences tend to zero, so do the `H³` differences at any sequence
of times. -/
theorem sampled_h3_tendsto_of_initial_h3 (U : Evolution T hT)
    (V : ℕ → Evolution T hT)
    (hinit : Tendsto
      (fun n ↦ tensorNorm 3 (U.difference (V n) ⟨0, le_rfl, hT⟩)) atTop (𝓝 0))
    (times : ℕ → Icc (0 : ℝ) T) :
    Tendsto (fun n ↦ tensorNorm 3 (U.difference (V n) (times n))) atTop (𝓝 0) := by
  let ε : ℕ → ℝ := fun n ↦
    tensorNorm 3 (U.difference (V n) ⟨0, le_rfl, hT⟩) + 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := by
    intro n
    exact add_pos_of_nonneg_of_pos (tensorNorm_nonneg 3 _) (by positivity)
  have hlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [add_zero] using
      hinit.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply U.sampled_h3_tendsto_zero V ε hε hlim _ times
  intro n
  exact le_add_of_nonneg_right (by positivity)

/-- If the initial `H³` differences tend to zero, the curls converge at every point and time. -/
theorem curl_tendsto_of_initial_h3 (U : Evolution T hT) (V : ℕ → Evolution T hT)
    (hinit : Tendsto
      (fun n ↦ tensorNorm 3 (U.difference (V n) ⟨0, le_rfl, hT⟩)) atTop (𝓝 0))
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    Tendsto (fun n ↦ vectorCurl ((V n).velocity t).field x) atTop
      (𝓝 (vectorCurl (U.velocity t).field x)) := by
  have h3 := U.sampled_h3_tendsto_of_initial_h3 V hinit (fun _ ↦ t)
  have hgrad : Tendsto (fun n ↦ fderiv ℝ ((V n).velocity t).field x) atTop
      (𝓝 (fderiv ℝ (U.velocity t).field x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (show Tendsto (fun n ↦ (3 * smoothEmbeddingConstant) *
        tensorNorm 3 (U.difference (V n) t)) atTop (𝓝 0) from by
          simpa only [mul_zero] using h3.const_mul (3 * smoothEmbeddingConstant))
    have hb := real_smooth_fderiv_le_H3 3 (U.difference (V n) t).field
      (U.difference (V n) t).smooth (fun j _ ↦ (U.difference (V n) t).integrable j) x
    have hf : (U.difference (V n) t).field =
        ((V n).velocity t).field - (U.velocity t).field :=
      funext (fieldSub_field _ _)
    rw [hf, fderiv_sub (((V n).velocity t).smooth.differentiable (by simp) x)
      ((U.velocity t).smooth.differentiable (by simp) x)] at hb
    rw [tensorNorm_eq, hf]
    exact hb
  have hcurl := (Core.SpatialCurl.curlLinear.continuous.tendsto
    (fderiv ℝ (U.velocity t).field x)).comp hgrad
  rw [vectorCurl_eq_matrix _ x ((U.velocity t).smooth.differentiable (by simp) x)]
  exact hcurl.congr (fun n ↦
    (vectorCurl_eq_matrix _ x (((V n).velocity t).smooth.differentiable (by simp) x)).symm)

end EulerOrdinarySobolev.Evolution
