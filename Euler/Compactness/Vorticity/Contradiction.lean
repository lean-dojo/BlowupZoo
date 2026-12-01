/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Euler.Comparator.Bridge.Classical
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Euler.Analysis.Curl.TimeDerivative
import Euler.LocalTheory.Continuation.BKM.Basic

/-!
# Compact vorticity against a finite lifespan

This is the last step of the exclusion of global solutions in `Euler.euler_breakdown_R3` and in
`Euler.exists_compact_smooth_euler_singularity`: no solution in the Clay-type class
`Euler.EulerExistenceAndSmoothnessR3` starts from the datum of Theorem 1.1. The exclusion is not
in the paper, whose Theorem 1.1 concerns the maximal solution. Joint smoothness bounds the
spatial derivatives of a solution `v` in the class, and so its vorticity, on `K × [0, T]` for
every compact `K` and finite `T`, including `t = 0`. Suppose that `v` equals the maximal
solution `u` of a datum with finite lifespan `T*` on `[0, T*)`, and that `curl u(t)` vanishes
outside `K` for all `t < T*`. Then
`‖curl u(t)‖_∞ ≤ M` on `[0, T*)`, and every partial integral `∫₀ᵗ ‖curl u‖_∞` is at most `M·T*`.
This contradicts `EulerOrdinarySobolev.FiniteLifespan.vorticityIntegral_unbounded`, the vorticity
criterion of §6.3 (Beale–Kato–Majda). The agreement comes from
`Euler.Comparator.Maximal.Identification` and the support bound from
`Euler.Vorticity.Confinement.Canonical`.

## Main results

* `Euler.EulerExistenceAndSmoothnessR3.vorticity_bounded_on_compact`
* `Euler.ComparatorBridge.finiteLifespan_contradiction_of_compact_vorticity`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3 and Theorem 1.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
* J. T. Beale, T. Kato and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler
  equations*, Comm. Math. Phys. 94 (1984), no. 1, 61–66,
  [doi:10.1007/BF01212349](https://doi.org/10.1007/BF01212349).
  The maximum norm of the vorticity controls the breakdown of smooth solutions: the continuation
  criterion stated in Section 1.1 of OpenAI's paper.
-/

noncomputable section

section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology

namespace Euler.EulerExistenceAndSmoothnessR3


variable {u₀ : ℝ^3 → ℝ^3} {v : ℝ^3 → ℝ → ℝ^3} {p : ℝ^3 → ℝ → ℝ}
  (h : EulerExistenceAndSmoothnessR3 u₀ v p)

include h

/-- For nonnegative times the spatial derivative is the restriction of the joint derivative
within the closed half-space. -/
private theorem spatial_fderiv_eq_within (x : ℝ^3) (t : ℝ) (ht : 0 ≤ t) :
    fderiv ℝ (v · t) x =
      (fderivWithin ℝ (Function.uncurry v) (univ ×ˢ Ici 0) (x, t)).comp
        (inl ℝ (ℝ^3) ℝ) := by
  have hd := (h.velocity_smooth.differentiableOn (by simp) (x, t)
    ⟨mem_univ x, ht⟩).hasFDerivWithinAt
  exact (hd.comp_hasFDerivAt (f := fun y : ℝ^3 ↦ (y, t)) x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
    (Eventually.of_forall (fun y ↦ ⟨mem_univ y, ht⟩))).fderiv

/-- The spatial derivative is jointly continuous for nonnegative times. -/
private theorem spatial_fderiv_continuousOn :
    ContinuousOn (fun z : ℝ^3 × ℝ ↦ fderiv ℝ (v · z.2) z.1)
      (univ ×ˢ Ici 0) := by
  have hc := h.velocity_smooth.continuousOn_fderivWithin
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)) (by simp)
  apply (hc.clm_comp (continuousOn_const (c := inl ℝ (ℝ^3) ℝ))).congr
  intro z hz
  exact h.spatial_fderiv_eq_within z.1 z.2 hz.2

/-- The spatial derivative is bounded on each compact set over each closed finite time interval. -/
private theorem spatial_fderiv_bounded_on_compact (K : Set (ℝ^3)) (hK : IsCompact K)
    (T : ℝ) : ∃ C : ℝ, ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) T,
      ‖fderiv ℝ (v · t) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
    (h.spatial_fderiv_continuousOn.mono
      (show K ×ˢ Icc (0 : ℝ) T ⊆ univ ×ˢ Ici 0 from
        fun _ hz ↦ ⟨mem_univ _, hz.2.1⟩))
  exact ⟨C, fun x hx t ht ↦ hC (x, t) ⟨hx, ht⟩⟩

end Euler.EulerExistenceAndSmoothnessR3

end

section

/-!
### Vorticity bounds

Joint smoothness bounds the spatial vorticity on every fixed
compact spatial set and every closed finite time interval.
-/

open Set EulerSmoothLimit EulerMeanBoundary EulerMeanCutoffCurl

namespace Euler.EulerExistenceAndSmoothnessR3

variable {u₀ : ℝ^3 → ℝ^3} {v : ℝ^3 → ℝ → ℝ^3} {p : ℝ^3 → ℝ → ℝ}
  (h : EulerExistenceAndSmoothnessR3 u₀ v p)

include h

/-- The vorticity is bounded on each compact set over each closed finite time interval. -/
private theorem vorticity_bounded_on_compact (K : Set ℝ^3) (hK : IsCompact K) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K,
      ‖vectorCurl (v · t) x‖ ≤ M := by
  obtain ⟨C, hC⟩ := h.spatial_fderiv_bounded_on_compact K hK T
  refine ⟨‖Core.SpatialCurl.curlLinear‖ * max C 0,
    mul_nonneg (norm_nonneg Core.SpatialCurl.curlLinear) (le_max_right _ _), ?_⟩
  intro t ht x hx
  rw [vectorCurl_eq_matrix _ x ((h.velocity_contDiff t ht.1).differentiable (by simp) x)]
  exact (Core.SpatialCurl.curlLinear.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((hC x hx t ht).trans (le_max_left _ _))
      (norm_nonneg Core.SpatialCurl.curlLinear))

end Euler.EulerExistenceAndSmoothnessR3

end

section

/-!
### The contradiction

A classical comparison field with uniformly confined vorticity cannot
agree with the maximal ordinary solution throughout a finite lifespan.
The contradiction uses the Beale-Kato-Majda integral criterion.
-/

open Set EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerOrdinarySobolev EulerVectorCalculus EulerMeanBoundary EulerMeanCutoffCurl

namespace Euler.ComparatorBridge

variable {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)
  {v : ℝ^3 → ℝ → ℝ^3} {p : ℝ^3 → ℝ → ℝ}

/-- A Comparator solution whose vorticity stays in a fixed compact set cannot agree with a
maximal solution of finite lifespan. The bounded vorticity would continue the maximal
solution by the BKM criterion. -/
theorem finiteLifespan_contradiction_of_compact_vorticity
    (h : EulerExistenceAndSmoothnessR3 A.field v p)
    (K : Set ℝ^3) (hK : IsCompact K)
    (hmatch : ∀ t : L.Time, L.maximalVelocity t = (v · (t : ℝ)))
    (hsupport : ∀ (t : L.Time) x, x ∉ K →
      vectorCurl (L.maximalVelocity t) x = 0) : False := by
  obtain ⟨M, hM, hbound⟩ := h.vorticity_bounded_on_compact K hK L.duration
  have hcurl : ∀ (t : L.Time) x, ‖vectorCurl (L.maximalVelocity t) x‖ ≤ M := by
    intro t x
    by_cases hx : x ∈ K
    · rw [hmatch t]
      exact hbound t ⟨t.property.1, t.property.2.le⟩ x hx
    · rw [hsupport t x hx, norm_zero]
      exact hM
  obtain ⟨S, hS, hSL, t, hlarge⟩ := L.vorticityIntegral_unbounded (M * L.duration)
  have hbound : ∀ s x, ‖vectorCurl ((L.evolution S hS hSL).velocity s).field x‖ ≤ M := by
    intro s x
    rw [← L.maximalVelocity_eq_evolution S hS hSL s]
    exact hcurl _ x
  have hupper := (L.evolution S hS hSL).vorticityIntegral_le_const M hbound t
  have ht : (t : ℝ) ≤ L.duration := t.property.2.trans hSL.le
  exact (not_lt_of_ge (hupper.trans (mul_le_mul_of_nonneg_left ht hM))) hlarge

end Euler.ComparatorBridge

end
