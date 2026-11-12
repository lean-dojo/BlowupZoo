/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cutoffs.Spatial
public import Euler.Mean.Solenoidal.Space
public import Euler.Analysis.Lp.Smooth.Field.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch

/-!
# The compact base datum

The base datum of §5.1 is `u_{B,0} = curl(χ_B · (−a × L a)/3)` for a trace-free linear map `L`, with
`χ_B` the fixed outer cutoff (`= 1` on `‖x‖ < 1`, supported in `‖x‖ ≤ 2`). It is smooth, compactly
supported in the ball of radius two, divergence free, odd, and equal to `L x` near the origin, so
its gradient there is `L`. The family used in the proof is `linear β`, which maps `e₁` to
`e₀ + β e₂` and kills `e₀, e₂`: in the paper's frame `p = e₀`, `q = e₁`, `n = e₂` this is
`L_B q = p + β n` with `β = x₀⁻²`.

## Main definitions

* `potential`: the cutoff vector potential `χ_B(x) · (−x × L x / 3)_i`
* `velocity`: the base datum `curl` of the cutoff potential
* `field`: the base datum as a smooth `L²` field
* `linear`: the linear map `x ↦ x₁ (e₀ + β e₂)`, the paper's `L_B` with `p = e₀`, `q = e₁`, `n = e₂`

## Main results

* `velocity_smooth`: the base datum is smooth
* `velocity_support`: the base datum is supported in the closed ball of radius two
* `velocity_divergence`: the base datum is divergence free
* `velocity_odd`: the base datum is odd
* `velocity_fderiv_plateau`: for trace-free `L`, the gradient of the base datum is `L` on `‖x‖ < 1`
* `linear_trace`: `linear β` is trace free
* `linear_norm`: `‖linear β‖ ≤ 1 + |β|`
* `linear_q`: `linear β e₁ = e₀ + β e₂`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.BaseDatum

open Set Filter ContinuousLinearMap MeasureTheory EulerSmoothLimit EulerVectorCalculus
  Euler.SpatialCutoffs EulerLpTranslation
open scoped ContDiff Topology

/-- The cutoff vector potential `χ_B(x) · (−x × L x / 3)_i`. -/
@[expose] def potential (L : ℝ^3 →L[ℝ] ℝ^3) (i : Fin 3) (x : ℝ^3) : ℝ :=
  outerCutoff x*linearPotential L i x

/-- The cutoff potential is smooth. -/
theorem potential_smooth (L : ℝ^3 →L[ℝ] ℝ^3) (i : Fin 3) :
    ContDiff ℝ ∞ (potential L i) :=
  outerCutoff_contDiff.mul (contDiff_linearPotential L i)

/-- The cutoff potential is supported in the closed ball of radius two. -/
private theorem potential_support (L : ℝ^3 →L[ℝ] ℝ^3) (i : Fin 3) :
    tsupport (potential L i) ⊆ Metric.closedBall (0 : ℝ^3) 2 :=
  tsupport_mul_subset_left.trans outerCutoff_support

/-- The base datum `curl` of the cutoff potential. -/
@[expose] def velocity (L : ℝ^3 →L[ℝ] ℝ^3) : ℝ^3 → ℝ^3 := curl (potential L)

/-- The base datum is smooth. -/
theorem velocity_smooth (L : ℝ^3 →L[ℝ] ℝ^3) : ContDiff ℝ ∞ (velocity L) :=
  contDiff_curl (potential L) (potential_smooth L)

/-- The base datum is supported in the closed ball of radius two. -/
theorem velocity_support (L : ℝ^3 →L[ℝ] ℝ^3) :
    tsupport (velocity L) ⊆ Metric.closedBall (0 : ℝ^3) 2 :=
  tsupport_curl_subset (potential L) _ Metric.isClosed_closedBall (potential_support L)

/-- The base datum has compact support. -/
private theorem velocity_compact (L : ℝ^3 →L[ℝ] ℝ^3) : HasCompactSupport (velocity L) :=
  (isCompact_closedBall (0 : ℝ^3) 2).of_isClosed_subset
    (isClosed_tsupport _) (velocity_support L)

/-- The base datum is divergence free. -/
theorem velocity_divergence (L : ℝ^3 →L[ℝ] ℝ^3) (x : ℝ^3) :
    divergence (velocity L) x = 0 :=
  divergence_curl (potential L) (potential_smooth L) x

/-- The base datum is odd. -/
theorem velocity_odd (L : ℝ^3 →L[ℝ] ℝ^3) (x : ℝ^3) : velocity L (-x)= -velocity L x := by
  apply odd_curl_of_even (potential L) (fun i ↦ (potential_smooth L i).differentiable (by simp))
  intro i y
  simp only [potential,outerCutoff_even,linearPotential_even]

/-- For trace-free `L`, the base datum equals `L x` on `‖x‖ < 1`. -/
theorem velocity_plateau (L : ℝ^3 →L[ℝ] ℝ^3) (hL : LinearMap.trace ℝ ℝ^3 L.toLinearMap = 0)
    (x : ℝ^3) (hx : ‖x‖ < 1) : velocity L x=L x := by
  have he (i : Fin 3) : potential L i =ᶠ[𝓝 x] linearPotential L i := by
    have hx' : x ∈ Metric.ball (0 : ℝ^3) 1 := by
        simpa only [Metric.mem_ball,dist_zero_right] using hx
    filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
    have hy' : ‖y‖ ≤ 1 := (by simpa only [Metric.mem_ball,dist_zero_right] using hy : ‖y‖ < 1).le
    simp only [potential,outerCutoff_one y hy',one_mul]
  exact (curl_congr_nhds _ _ x he).trans (curl_linearPotential_of_trace_zero L hL x)

/-- For trace-free `L`, the gradient of the base datum is `L` on `‖x‖ < 1`. -/
theorem velocity_fderiv_plateau (L : ℝ^3 →L[ℝ] ℝ^3)
    (hL : LinearMap.trace ℝ ℝ^3 L.toLinearMap = 0) (x : ℝ^3) (hx : ‖x‖ < 1) :
    fderiv ℝ (velocity L) x=L := by
  have he : velocity L =ᶠ[𝓝 x] (L : ℝ^3 → ℝ^3) := by
    have hx' : x ∈ Metric.ball (0 : ℝ^3) 1 := by
        simpa only [Metric.mem_ball,dist_zero_right] using hx
    filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
    exact velocity_plateau L hL y (by simpa only [Metric.mem_ball,dist_zero_right] using hy)
  exact he.fderiv_eq.trans L.fderiv

/-- The base datum as a smooth `L²` field. -/
@[expose] def field (L : ℝ^3 →L[ℝ] ℝ^3) : SmoothL2Field ℝ^3 where
  field := velocity L
  smooth := velocity_smooth L
  integrable n := by
    exact ((velocity_smooth L).continuous_iteratedFDeriv (m := n)
      (by simp)).memLp_of_hasCompactSupport ((velocity_compact L).iteratedFDeriv n)

/-- The linear map `x ↦ x₁ (e₀ + β e₂)`, the paper's `L_B` with `p = e₀`, `q = e₁`, `n = e₂`. -/
@[expose] def linear (β : ℝ) : ℝ^3 →L[ℝ] ℝ^3 :=
  (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 0 1+β • EuclideanSpace.single 2 1)

/-- Evaluation of `linear β`. -/
@[simp] private theorem linear_apply (β : ℝ) (x : ℝ^3) :
    linear β x=x 1 • (EuclideanSpace.single 0 1+β • EuclideanSpace.single 2 1) := rfl

/-- `linear β` is trace free. -/
theorem linear_trace (β : ℝ) : LinearMap.trace ℝ ℝ^3 (linear β).toLinearMap=0 := by
  rw [← coordinateTrace_eq_linearTrace]
  simp [coordinateTrace,Fin.sum_univ_three,linear_apply,PiLp.smul_apply]

/-- `‖linear β‖ ≤ 1 + |β|`. -/
theorem linear_norm (β : ℝ) : ‖linear β‖ ≤ 1+|β| := by
  apply opNorm_le_bound _ (by positivity)
  intro x
  rw [linear_apply,norm_smul,Real.norm_eq_abs]
  have hv : ‖(EuclideanSpace.single 0 1 : ℝ^3)+β • EuclideanSpace.single 2 1‖ ≤ 1+|β| := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    simp
  exact (mul_le_mul (PiLp.norm_apply_le x 1) hv (norm_nonneg _) (norm_nonneg x)).trans_eq
      (mul_comm _ _)

/-- `linear β e₁ = e₀ + β e₂`. -/
theorem linear_q (β : ℝ) :
    linear β (EuclideanSpace.single 1 1)=EuclideanSpace.single 0 1+β •
      EuclideanSpace.single 2 1 := by norm_num

end Euler.BaseDatum
