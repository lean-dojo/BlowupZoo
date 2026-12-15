/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.LowerOperatorHolder
public import EulerBlowup.Boundary.Stability.InnerComparisons
public import EulerBlowup.Boundary.Stability.RemainderTendency

/-!
# The lower order operator in the norms of `E_{4,m}` (Part I, (6.83))

## Motivation

In the cylinder the linearized operator has a lower order part that the half-plane does not
have: the wall factor `r⁻⁴ - 1` and the transport of the profile by the velocity remainder
`u_R`. Is this part small, with the factor `C_l (1 + S)`, in the norms of the Euler energy? (step
4 of the Euler outline, Part I, Section 6.4.4; questions `bb-steps` and `bb-euler`)

## The idea

For the lower order part `𝓛_R(ω, η)` of the Euler linear operator (`lowerOperator`, Part I
(6.77)) at the scale `C_l` around the truncated profile, with an `X₁` main source of norm `M`
and an `η` of norm `E` in `X₂` supported in `|x| < R`, `C_l (R + 1) ≤ 1/256` and `2ν < R`:
every component of `𝓛_R` is bounded by `K (M + E) C_l (1 + R)` in the norm `Xᵢ` of `E_{4,m}`,
including the modified weights `φ_{3,m}`, `φ_{g,3,m}` of `ξ`, and the vorticity component also
with the axis weight `|x₀|^{-1/2} ψ₁`. This is Part I (6.83) in the modified norms.

The proof follows Part I, Section 6.4.4, term by term:
* the Hölder seminorms through the corrected-Hessian products and the regular parts
  (`LowerOperatorHolder.lean`), the multiplier `(r^{-4} - 1) ψ₁/ψ₂` against `η ψ₂`, and the
  gluing with the support beyond `R`;
* the weighted sup norms away from the axis from the pointwise bounds of the components;
* near the axis, where the weights carry `|x₀|^{-1/2}`, the vanishing of the components on the
  axis: for `η` and `ξ` (the latter below `ν/2`, where `φ_{3,m}` is unmodified) through their
  Hölder bound at `(x, (0, x₁))`, for `ω` through the mean value theorem in `x₀` for `u_R·∇ω̄₀`.
  Beyond `ν/2` the modified weights of `ξ` carry no axis factor, and the unmodified weights `φ₃`,
  `φ_{g,3}` do not bound `ξ` there, since `θ̄₀(0, y) = m_ν χ(y/ν)²` varies on the cutoff annulus;
  the version of 9 December 2026 states the weighted sup bounds of the third component of (6.83)
  only on `|x| < ν/2` and does not use them beyond, and the bound here holds on the whole quadrant.

The field `lower` of `InnerComparisons` and the axis bound of its vorticity component follow at
every comparison time.

## Main results

* `exists_lowerComparisons`: the field `lower` of `InnerComparisons` and its axis bound. There
  are `K ≥ 0` and `ν₁ ≥ 1`, chosen before `ν`, `δ`, the history and the time, such that at every
  comparison time every component of `𝓛_R(ω₁, η₁)` is `K (δ + ν^{-γ})`-bounded in `Xᵢ`, and the
  vorticity component with the axis weight (all profiles with `P.Spec`, all data and budgets
  with the bundle, all exponents `γ`).
* `exists_isComponentBounded_lowerOperator`: Part I (6.83), the bound `K (M + E) C_l (1 + R)`
  for the data `IsLowerOperatorData` (all profiles with `P.Spec`, all truncation cutoffs, all
  such data).
* `IsLowerOperatorData` (a structure): the data of the lower order estimate.
* `exists_holder_lowerOperator_snd`, `exists_holder_eta`, `exists_holder_lowerOperator_fst`,
  `exists_sup_lowerOperator_snd`, `exists_sup_lowerOperator_fst`: the Hölder and the weighted
  sup bounds of the components.
* `axisPoint` (definition), `abs_le_mul_of_isPowerBoundOn`, `abs_le_of_isBoundedHolderOn_axis`:
  the foot of a point on the vertical axis and the two ways to gain the factor `|x₀|^{1/2}`.
* `lowerOperator_component_eq_zero`: `𝓛_R` vanishes beyond the support.

## Relations

The operator `lowerOperator` and the norms `IsComponentBounded` are in `InnerComparisons.lean`;
the bounds of the terms in `LowerOperatorHolder.lean`, `LowerOperatorSplit.lean` and
`LowerOperatorTerms.lean`; the main source at a comparison time is an `X₁` source by
`exists_isSource_mainSource` (`Velocity/MainTermsNorm.lean`), and the support and the weighted
class of `ω₁` come from `RemainderTendency.lean` and `FiniteRankVorticity.lean`.
`exists_innerComparisons` (`InnerInputs.lean`) uses `exists_lowerComparisons` for the field
`lower`, and `exists_couplingComparison` (`CouplingEstimate.lean`) uses it for the first term of
the coupling difference.

## What stays open

Nothing in this module beyond the hypotheses `P.Spec` and the bundle. The constants `K` and `ν₁`
are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.77), (6.83), Section 6.4.4.
-/

@[expose] public section

noncomputable section

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE.Analysis PDE.Common
open SobolevSpace.Approximation (radialCutoff)
open scoped Topology ENNReal

open PDE (partialDeriv_congr_nhds)

open PDE (partialDeriv_const)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-- **The data of the lower order estimate**: `ν ≥ 2`, a radius `R ≥ 1` with `2ν < R` and
`C_l (R + 1) ≤ 1/256`, a supported rescaled stream with an `X₁` main source of norm `M`, and a
state whose `η` component is bounded by `E` in `X₂` (the growing sup and the Hölder bound) and
vanishes on the quadrant beyond `R`. -/
structure IsLowerOperatorData (ν c S M R E : ℝ) (ω φ : ℝ^2 → ℝ) (W : PerturbationState) :
    Prop where
  /-- `ν ≥ 2`. -/
  two_le : 2 ≤ ν
  /-- The profile is supported inside the radius. -/
  lt_radius : 2 * ν < R
  /-- The radius is at least one. -/
  one_le_radius : 1 ≤ R
  /-- The disc lies well inside `B(0, R₄)`. -/
  scale_mul : c * (R + 1) ≤ 1 / 256
  /-- The rescaled stream. -/
  stream : IsSupportedRescaledStream c S ω φ
  /-- The main source. -/
  source : IsSource (mainSource c ω φ) M
  /-- The bound of `η` is nonnegative. -/
  nonneg : 0 ≤ E
  /-- The growing sup of `η`. -/
  eta_grow : ∀ x ∈ quadrant, |W.eta x| * growWeight 1 x ≤ E
  /-- The Hölder bound of `η ψ₂`. -/
  eta_holder : ∀ x ∈ quadrant, ∀ z ∈ quadrant,
    |W.eta x * holderWeight 1 x - W.eta z * holderWeight 1 z| ≤ E * ‖x - z‖ ^ (1 / 2 : ℝ)
  /-- The support of `η`. -/
  eta_support : ∀ x ∈ quadrant, R ≤ ‖x‖ → W.eta x = 0

/-! ### The axis point -/

/-- The point `(0, x₁)` of the axis below `x`. -/
def axisPoint (x : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 ![0, x 1]

/-- The first coordinate of the axis point is zero. -/
theorem axisPoint_zero (x : ℝ^2) : axisPoint x 0 = 0 := rfl

/-- The distance from `x` to its axis point is `|x₀|`. -/
theorem norm_sub_axisPoint (x : ℝ^2) : ‖x - axisPoint x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [axisPoint, Real.sqrt_sq_eq_abs]

/-- The axis point of `x` is not farther from the origin than `x`. -/
theorem norm_axisPoint_le (x : ℝ^2) : ‖axisPoint x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  refine Real.sqrt_le_sqrt ?_
  simp only [axisPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, abs_zero]
  nlinarith [sq_nonneg (|x 0|)]

/-- The axis point of a point of `quadrantDisc ρ` is in `quadrantDisc ρ`. -/
theorem axisPoint_mem_quadrantDisc {ρ : ℝ} {x : ℝ^2} (hx : x ∈ quadrantDisc ρ) :
    axisPoint x ∈ quadrantDisc ρ :=
  ⟨le_rfl, hx.2.1, (norm_axisPoint_le x).trans_lt hx.2.2⟩

/-- **The axis bound by the mean value theorem**: a function with the exponents `(3, q)` on
`quadrantDisc ρ`, `q ≥ 0`, vanishing on the axis, obeys `|f(x)| ≤ x₀ C m(x)² M(x)^q`. -/
theorem abs_le_mul_of_isPowerBoundOn {f : ℝ^2 → ℝ} {ρ q C : ℝ}
    (hf : IsPowerBoundOn (quadrantDisc ρ) f 3 q C) (hq : 0 ≤ q)
    (h0 : ∀ y ∈ quadrantDisc ρ, y 0 = 0 → f y = 0) {x : ℝ^2} (hx : x ∈ quadrantDisc ρ) :
    |f x| ≤ x 0 * (C * min ‖x‖ 1 ^ (2 : ℝ) * max ‖x‖ 1 ^ q) := by
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  have hC := hf.nonneg hs hx
  set t := quadrantDisc ρ ∩ closedBall 0 ‖x‖
  have ht : Convex ℝ t := (convex_quadrantDisc ρ).inter (convex_closedBall 0 ‖x‖)
  have hxt : x ∈ t := ⟨hx, mem_closedBall_zero_iff.2 le_rfl⟩
  have hx't : axisPoint x ∈ t :=
    ⟨axisPoint_mem_quadrantDisc hx, mem_closedBall_zero_iff.2 (norm_axisPoint_le x)⟩
  have hbound : ∀ y ∈ t, ‖fderiv ℝ f y‖ ≤ C * min ‖x‖ 1 ^ (2 : ℝ) * max ‖x‖ 1 ^ q := by
    intro y hy
    have hy0 := hs y hy.1
    have hyx : ‖y‖ ≤ ‖x‖ := mem_closedBall_zero_iff.1 hy.2
    refine ((hf y hy.1).norm_fderiv_le).trans ?_
    rw [show (3 : ℝ) - 1 = 2 by norm_num]
    have hm : min ‖y‖ 1 ^ (2 : ℝ) ≤ min ‖x‖ 1 ^ (2 : ℝ) :=
      Real.rpow_le_rpow (le_min (norm_nonneg _) zero_le_one) (min_le_min_right 1 hyx)
        (by norm_num)
    have hM : max ‖y‖ 1 ^ q ≤ max ‖x‖ 1 ^ q :=
      Real.rpow_le_rpow (by positivity) (max_le_max_right 1 hyx) hq
    have := Real.rpow_nonneg (le_min (norm_nonneg y) zero_le_one) (2 : ℝ)
    have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ max ‖y‖ 1) q
    calc C * min ‖y‖ 1 ^ (2 : ℝ) * max ‖y‖ 1 ^ q ≤ C * min ‖x‖ 1 ^ (2 : ℝ) * max ‖y‖ 1 ^ q := by
          gcongr
      _ ≤ C * min ‖x‖ 1 ^ (2 : ℝ) * max ‖x‖ 1 ^ q := by
          gcongr
  have hmv := ht.norm_image_sub_le_of_norm_fderiv_le
    (fun y hy ↦ (hf y (And.left hy)).differentiableAt) hbound hx't hxt
  rw [h0 _ (axisPoint_mem_quadrantDisc hx) (axisPoint_zero x), sub_zero, Real.norm_eq_abs,
    norm_sub_axisPoint, abs_of_nonneg hx.1] at hmv
  linarith

/-- **The axis bound by the Hölder bound**: `|g(x)| ≤ A x₀^{1/2}` if `g` is `A`-Hölder on the disc
and vanishes at `(0, x₁)`. -/
theorem abs_le_of_isBoundedHolderOn_axis {g : ℝ^2 → ℝ} {ρ A : ℝ}
    (hg : HolderSpace.IsBoundedHolderOn (1 / 2) (quadrantDisc ρ) g A) {x : ℝ^2}
    (hx : x ∈ quadrantDisc ρ) (h0 : g (axisPoint x) = 0) : |g x| ≤ A * x 0 ^ (1 / 2 : ℝ) := by
  have h := hg.abs_sub_le x hx (axisPoint x) (axisPoint_mem_quadrantDisc hx)
  rwa [h0, sub_zero, norm_sub_axisPoint, abs_of_nonneg hx.1] at h

/-! ### Beyond the radius -/

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν c S M R E : ℝ} {ω φ : ℝ^2 → ℝ}
  {W : PerturbationState}

/-- **The lower order operator vanishes on the quadrant beyond the radius.** -/
theorem lowerOperator_component_eq_zero (hχ : IsTruncationCutoff χ)
    (h : IsLowerOperatorData ν c S M R E ω φ W) {x : ℝ^2} (hx : x ∈ quadrant)
    (hxR : R ≤ ‖x‖) (i : Fin 3) :
    (lowerOperator c (truncatedProfile P χ ν) φ W).component i x = 0 := by
  have hν : 0 < ν := by linarith [h.two_le]
  have hx2 : 2 * ν < ‖x‖ := h.lt_radius.trans_le hxR
  obtain ⟨hQ1, hQ2⟩ := SplitHistory.truncatedProfile_eventuallyEq_zero (P := P) hχ hν hx2
  have hq : ∀ k : Fin 2, (∂[k] (truncatedProfile P χ ν).1) x = 0 ∧
      (∂[k] (truncatedProfile P χ ν).2) =ᶠ[𝓝 x] (fun _ ↦ 0) := fun k ↦
    ⟨(partialDeriv_eventuallyEq_zero hQ1 k).eq_of_nhds, partialDeriv_eventuallyEq_zero hQ2 k⟩
  have hV : PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).2
      =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [(hq 0).2, (hq 1).2] with y h0 h1
    rw [advectiveDerivative_velocityRemainder_eq]
    simp only [h0, h1, mul_zero, add_zero]
  have hdV : ∀ k : Fin 2, (∂[k] (PDE.advectiveDerivative (velocityRemainder c φ)
      (truncatedProfile P χ ν).2)) x = 0 := fun k ↦
    (partialDeriv_eventuallyEq_zero hV k).eq_of_nhds
  fin_cases i
  · change (1 / radius c x ^ 4 - 1) * W.eta x -
      PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).1 x = 0
    rw [h.eta_support x hx hxR, advectiveDerivative_velocityRemainder_eq]
    simp [(hq 0).1, (hq 1).1]
  · change -(∂[(0 : Fin 2)] (PDE.advectiveDerivative (velocityRemainder c φ)
      (truncatedProfile P χ ν).2)) x = 0
    rw [hdV 0, neg_zero]
  · change -(∂[(1 : Fin 2)] (PDE.advectiveDerivative (velocityRemainder c φ)
      (truncatedProfile P χ ν).2)) x = 0
    rw [hdV 1, neg_zero]

/-- The η and ξ components are `-∂ₖ(u_R·∇θ̄₀)`. -/
theorem lowerOperator_component_succ (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) (k : Fin 2) (x : ℝ^2) :
    (lowerOperator c Q φ W).component k.succ x =
      -(∂[k] (PDE.advectiveDerivative (velocityRemainder c φ) Q.2)) x := by
  fin_cases k <;> rfl

/-- The vorticity component. -/
theorem lowerOperator_component_zero (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) (x : ℝ^2) :
    (lowerOperator c Q φ W).component 0 x = (1 / radius c x ^ 4 - 1) * W.eta x -
      PDE.advectiveDerivative (velocityRemainder c φ) Q.1 x := rfl

/-- The part of the open quadrant inside the open disc of radius `ρ` is contained in `quadrantDisc
ρ`. -/
theorem quadrant_inter_ball_subset {ρ : ℝ} : quadrant ∩ ball 0 ρ ⊆ quadrantDisc ρ := fun _ hx ↦
  ⟨hx.1.1.le, hx.1.2, mem_ball_zero_iff.1 hx.2⟩

/-! ### The Hölder bounds on the quadrant -/

/-- **The η and ξ components in Hölder form on the quadrant**: `ψ₂ ∂ₖ(u_R·∇θ̄₀)` is bounded and
`1/2`-Hölder on the quadrant with the constant `K C_l M (1 + R)`. -/
theorem exists_holder_lowerOperator_snd (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃ν c S M R E : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄ ⦃W : PerturbationState⦄,
      IsLowerOperatorData ν c S M R E ω φ W → ∀ k : Fin 2,
        HolderSpace.IsBoundedHolderOn (1 / 2) quadrant
          (fun x ↦ holderWeight 1 x * (∂[k] (PDE.advectiveDerivative (velocityRemainder c φ)
            (truncatedProfile P χ ν).2)) x) (K * c * M * (1 + R)) := by
  obtain ⟨K, hK, hH⟩ := exists_holder_partialDeriv_advectiveDerivative hP hχ
  refine ⟨2 * K, by positivity, fun ν c S M R E ω φ W h k ↦ ?_⟩
  have hc := h.stream.scale_pos
  have hM := h.source.nonneg
  have hH' := (hH h.two_le h.stream h.source (by linarith [h.one_le_radius]) h.scale_mul k).mono_set
    (quadrant_inter_ball_subset (ρ := R + 1))
  have hz : ∀ x ∈ quadrant, R ≤ ‖x‖ → holderWeight 1 x * (∂[k] (PDE.advectiveDerivative
      (velocityRemainder c φ) (truncatedProfile P χ ν).2)) x = 0 := by
    intro x hx hxR
    have := lowerOperator_component_eq_zero (P := P) hχ h hx hxR (k.succ)
    rw [lowerOperator_component_succ, neg_eq_zero] at this
    rw [this, mul_zero]
  have hA : 0 ≤ K * c * M * (R + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hK hc.le) hM) (by linarith [h.one_le_radius])
  exact (hH'.of_eq_zero (by norm_num) hA hz).mono (le_of_eq (by ring))

/-- `η ψ₂` is bounded and `1/2`-Hölder on the quadrant. -/
theorem exists_holder_eta : ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃ν c S M R E : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄
    ⦃W : PerturbationState⦄, IsLowerOperatorData ν c S M R E ω φ W →
      HolderSpace.IsBoundedHolderOn (1 / 2) quadrant (fun x ↦ holderWeight 1 x * W.eta x)
        (K * E) := by
  obtain ⟨Kc, hKc, hcmp⟩ := exists_weight_comparisons
  refine ⟨1 + Kc, by positivity, fun ν c S M R E ω φ W h ↦ ⟨fun x hx ↦ ?_, fun x hx z hz ↦ ?_⟩⟩
  · have h1 := (hcmp x hx).2.2.1
    have h2 := h.eta_grow x hx
    have hψ : 0 ≤ holderWeight 1 x := by
      have := (holderWeight_bounds (x := x) (fun h0 ↦ by
        have := hx.2; simp [h0] at this)).2.2.1
      have := Real.rpow_nonneg (norm_nonneg x) (-(5 / 2) : ℝ)
      linarith
    rw [abs_mul, abs_of_nonneg hψ]
    calc holderWeight 1 x * |W.eta x| ≤ Kc * growWeight 1 x * |W.eta x| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = Kc * (|W.eta x| * growWeight 1 x) := by ring
      _ ≤ Kc * E := mul_le_mul_of_nonneg_left h2 hKc
      _ ≤ (1 + Kc) * E := by nlinarith [h.nonneg]
  · have := h.eta_holder x hx z hz
    rw [show holderWeight 1 x * W.eta x - holderWeight 1 z * W.eta z =
      W.eta x * holderWeight 1 x - W.eta z * holderWeight 1 z by ring]
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
    nlinarith [h.nonneg]

/-- **The vorticity component in Hölder form on the quadrant**: `ψ₁ 𝓛_{R,1}` is bounded and
`1/2`-Hölder on the quadrant with the constant `K (M + E) C_l (1 + R)`. -/
theorem exists_holder_lowerOperator_fst (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃ν c S M R E : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄ ⦃W : PerturbationState⦄,
      IsLowerOperatorData ν c S M R E ω φ W →
        HolderSpace.IsBoundedHolderOn (1 / 2) quadrant
          (fun x ↦ holderWeight 0 x * (lowerOperator c (truncatedProfile P χ ν) φ W).component 0 x)
          (K * (M + E) * c * (1 + R)) := by
  obtain ⟨KV, hKV, hV⟩ := exists_isPowerBoundOn_advectiveDerivative_fst hP hχ
  obtain ⟨Kf, hKf, hf⟩ := exists_isPowerBoundOn_wallFactor
  obtain ⟨Kw, hKw, hw⟩ := exists_isPowerBoundOn_holderWeight
  obtain ⟨Ke, hKe, he⟩ := exists_holder_eta
  refine ⟨2 * (4 * Kf * Ke + 12 * Kw * KV), by positivity,
    fun ν c S M R E ω φ W h ↦ ?_⟩
  have hc := h.stream.scale_pos
  have hM := h.source.nonneg
  have hE := h.nonneg
  set ρ := R + 1 with hρdef
  have hρ : 1 ≤ ρ := by linarith [h.one_le_radius]
  have hcρ : c * ρ ≤ 1 / 256 := h.scale_mul
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  have hsρ : ∀ x ∈ quadrantDisc ρ, ‖x‖ ≤ ρ := fun _ hx ↦ norm_le_of_mem_quadrantDisc hx
  have hU := quadrantDisc_subset_factorDomain hc hcρ
  obtain ⟨hψ₁, -, -, -⟩ := hw (quadrantDisc ρ) hs
  have hψV := ((hψ₁.mul (hV h.two_le h.stream h.source hρ hcρ) hs).mono hs
    (by norm_num : (1 / 2 : ℝ) ≤ -2 + 3) (by norm_num : (-(1 / 6) + 2 / 3 : ℝ) ≤ 1 / 2)
    le_rfl).isBoundedHolderOn (convex_quadrantDisc ρ) hs hρ hsρ (by norm_num)
  have hm := ((hf hc hρ hcρ).2.isBoundedHolderOn_of_one (convex_quadrantDisc ρ) hs hρ hsρ
    (by norm_num) (α := 1 / 2) (by norm_num) (by norm_num))
  have hprod := (hm.mono_set (quadrant_inter_ball_subset (ρ := ρ))).mul
    ((he h).mono_set (inter_subset_left (t := ball 0 ρ)))
  have hdiff := hprod.sub (hψV.mono_set (quadrant_inter_ball_subset (ρ := ρ)))
  have hEq : EqOn (fun x ↦ (inverseFactor c x ^ 8 - 1) * holderWeight 0 x *
      (holderWeight 1 x)⁻¹ * (holderWeight 1 x * W.eta x) - holderWeight 0 x *
        PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).1 x)
      (fun x ↦ holderWeight 0 x * (lowerOperator c (truncatedProfile P χ ν) φ W).component 0 x)
      (quadrant ∩ ball 0 ρ) := by
    intro x hx
    have hx' := quadrant_inter_ball_subset hx
    have hψ2 : holderWeight 1 x ≠ 0 := by
      have := (holderWeight_bounds (hs x hx')).2.2.1
      have := Real.rpow_pos_of_pos (norm_pos_iff.2 (hs x hx')) (-(5 / 2) : ℝ)
      exact (by linarith : (0 : ℝ) < holderWeight 1 x).ne'
    simp only [lowerOperator_component_zero, one_div_radius_pow_four (hU hx').2]
    field_simp
  have hz : ∀ x ∈ quadrant, R ≤ ‖x‖ →
      holderWeight 0 x * (lowerOperator c (truncatedProfile P χ ν) φ W).component 0 x = 0 :=
    fun x hx hxR ↦ by rw [lowerOperator_component_eq_zero hχ h hx hxR, mul_zero]
  have hρ23 : ρ ^ (2 / 3 : ℝ) ≤ ρ := by
    calc ρ ^ (2 / 3 : ℝ) ≤ ρ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hρ (by norm_num)
      _ = ρ := Real.rpow_one ρ
  have hρ1 : ρ ^ ((1 / 2 : ℝ) + 1 / 2) = ρ := by norm_num
  have hA0 : 0 ≤ 2 * (2 * (Kf * c * ρ ^ (2 / 3 : ℝ)) * (Ke * E)) +
      6 * (2 * Kw * (KV * c * M) * ρ ^ ((1 / 2 : ℝ) + 1 / 2)) := by positivity
  refine ((hdiff.congr hEq).of_eq_zero (by norm_num) hA0 hz).mono ?_
  rw [hρ1]
  have h1 : Kf * c * ρ ^ (2 / 3 : ℝ) ≤ Kf * c * ρ :=
    mul_le_mul_of_nonneg_left hρ23 (by positivity)
  have h2 : Kf * c * ρ * (Ke * E) ≤ Kf * Ke * ((M + E) * c * (1 + R)) := by
    rw [hρdef]; nlinarith [mul_nonneg (mul_nonneg hKf hKe) (mul_nonneg hc.le hM),
      mul_nonneg (mul_nonneg hKf hKe) hc.le, h.one_le_radius]
  have h3 : Kw * (KV * c * M) * ρ ≤ Kw * KV * ((M + E) * c * (1 + R)) := by
    rw [hρdef]; nlinarith [mul_nonneg (mul_nonneg hKw hKV) (mul_nonneg hc.le hE),
      mul_nonneg (mul_nonneg hKw hKV) hc.le, h.one_le_radius]
  have h4 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ Ke * E)
  nlinarith only [h2, h3, h4]

/-! ### Exponent arithmetic -/

section Exponents

variable {x : ℝ^2}

private theorem min_pos' (hx : x ≠ 0) : 0 < min ‖x‖ 1 := lt_min (norm_pos_iff.2 hx) one_pos

private theorem max_pos' (x : ℝ^2) : 0 < max ‖x‖ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)

/-- `m^a ≤ 1` for `a ≥ 0`. -/
private theorem min_norm_rpow_le_one (x : ℝ^2) {a : ℝ} (ha : 0 ≤ a) : min ‖x‖ 1 ^ a ≤ 1 :=
  Real.rpow_le_one (le_min (norm_nonneg _) zero_le_one) (min_le_right _ _) ha

/-- `M^a ≤ M^b` for `a ≤ b`. -/
private theorem max_rpow_le (x : ℝ^2) {a b : ℝ} (hab : a ≤ b) : max ‖x‖ 1 ^ a ≤ max ‖x‖ 1 ^ b :=
  Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hab

/-- `x₀^{1/2} ≤ m^{1/2} M^{1/2}` on the closed quadrant. -/
private theorem rpow_half_le (hx0 : 0 ≤ x 0) :
    x 0 ^ (1 / 2 : ℝ) ≤ min ‖x‖ 1 ^ (1 / 2 : ℝ) * max ‖x‖ 1 ^ (1 / 2 : ℝ) := by
  rw [← Real.mul_rpow (le_min (norm_nonneg _) zero_le_one) (max_pos' x).le, min_mul_max, mul_one]
  exact Real.rpow_le_rpow hx0 ((le_abs_self _).trans (by simpa using PiLp.norm_apply_le x 0))
    (by norm_num)

/-- `x₀^{-1/2} x₀^{1/2} = 1` for `x₀ > 0`. -/
private theorem rpow_neg_half_mul (hx0 : 0 < x 0) :
    |x 0| ^ (-(1 / 2) : ℝ) * x 0 ^ (1 / 2 : ℝ) = 1 := by
  rw [abs_of_pos hx0, ← Real.rpow_add hx0]; norm_num

/-- `x₀^{-1/2} x₀ = x₀^{1/2}` for `x₀ > 0`. -/
private theorem rpow_neg_half_mul_self (hx0 : 0 < x 0) :
    |x 0| ^ (-(1 / 2) : ℝ) * x 0 = x 0 ^ (1 / 2 : ℝ) := by
  rw [abs_of_pos hx0, ← Real.rpow_add_one hx0.ne']
  norm_num

end Exponents

/-! ### The weighted sup bounds -/

/-- **The η and ξ components with the weights of `E_{4,m}`**: on the quadrant, `|∂ₖ(u_R·∇θ̄₀)|`
times the growing weight `φ_{g,k+1}` (for `ξ` below `|x| = ν/2`) and times `(1 + |x|)^{1/2}` (which
bounds the far weights `φ_{3,m}`, `φ_{g,3,m}` beyond `ν/2`) is at most `K C_l M (1 + R)`. Near the
axis the bound comes from the Hölder bound of `ψ₂ ∂ₖ(u_R·∇θ̄₀)` at `(x, (0, x₁))` and the
vanishing on the axis. -/
theorem exists_sup_lowerOperator_snd (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃ν c S M R E : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄ ⦃W : PerturbationState⦄,
      IsLowerOperatorData ν c S M R E ω φ W → ∀ k : Fin 2, ∀ x ∈ quadrant,
        ((k = 1 → ‖x‖ < ν / 2) →
          |(∂[k] (PDE.advectiveDerivative (velocityRemainder c φ)
            (truncatedProfile P χ ν).2)) x| * growWeight k.succ x ≤ K * c * M * (1 + R)) ∧
        |(∂[k] (PDE.advectiveDerivative (velocityRemainder c φ)
            (truncatedProfile P χ ν).2)) x| * (1 + ‖x‖) ^ (1 / 2 : ℝ) ≤ K * c * M * (1 + R) := by
  obtain ⟨KH, hKH, hH⟩ := exists_holder_partialDeriv_advectiveDerivative hP hχ
  obtain ⟨Kd, hKd, hD⟩ := exists_abs_partialDeriv_advectiveDerivative_le hP hχ
  obtain ⟨Kg, hKg, hG⟩ := exists_growWeight_le_min_max
  obtain ⟨Kl, hKl, hL⟩ := exists_le_holderWeight
  refine ⟨Kg * (Kl * KH + Kd) + Kd, by positivity, fun ν c S M R E ω φ W h k x hx ↦ ?_⟩
  have hc := h.stream.scale_pos
  have hM := h.source.nonneg
  have hcM : 0 ≤ c * M := mul_nonneg hc.le hM
  set V := PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).2 with hVdef
  have hK0 : 0 ≤ Kg * (Kl * KH + Kd) + Kd := by positivity
  by_cases hxR : R ≤ ‖x‖
  · have hz := lowerOperator_component_eq_zero (P := P) hχ h hx hxR k.succ
    rw [lowerOperator_component_succ, neg_eq_zero] at hz
    have h0 : 0 ≤ (Kg * (Kl * KH + Kd) + Kd) * c * M * (1 + R) :=
      mul_nonneg (mul_nonneg (mul_nonneg hK0 hc.le) hM) (by linarith [h.one_le_radius])
    rw [← hVdef] at hz
    simp only [hz, abs_zero, zero_mul]
    exact ⟨fun _ ↦ h0, h0⟩
  push Not at hxR
  set ρx := ‖x‖ + 1 with hρx
  have hρx1 : 1 ≤ ρx := by linarith [norm_nonneg x]
  have hcρx : c * ρx ≤ 1 / 256 :=
    (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans h.scale_mul
  have hxd : x ∈ quadrantDisc ρx := ⟨hx.1.le, hx.2, by linarith⟩
  have hx0 : x ≠ 0 := quadrantDisc_ne_zero _ hxd
  have hm := min_pos' hx0
  have hMp := max_pos' x
  have hMρ : max ‖x‖ 1 ≤ ρx := max_le (by linarith) (by linarith [norm_nonneg x])
  have hRx : ρx ≤ 1 + R := by linarith
  have hval := hD h.two_le h.stream h.source hρx1 hcρx k x hxd
  refine ⟨fun hk ↦ ?_, ?_⟩
  · -- the inner weights
    have hHx := (hH h.two_le h.stream h.source hρx1 hcρx k)
    have hax : holderWeight 1 (axisPoint x) * (∂[k] V) (axisPoint x) = 0 := by
      have hxa : axisPoint x ∈ factorDomain c :=
        quadrantDisc_subset_factorDomain hc hcρx (axisPoint_mem_quadrantDisc hxd)
      obtain ⟨-, h0, h1⟩ := advectiveDerivative_velocityRemainder_axis (ν := ν) h.stream hP hχ
        (by linarith [h.two_le]) hxa (axisPoint_zero x)
      fin_cases k
      · simp only [Fin.zero_eta] at h0 ⊢
        rw [h0, mul_zero]
      · have hν : ‖axisPoint x‖ < ν := (norm_axisPoint_le x).trans_lt
          ((hk rfl).trans (by linarith [h.two_le]))
        simp only [Fin.mk_one] at h1 ⊢
        rw [h1 hν, mul_zero]
    have hg := abs_le_of_isBoundedHolderOn_axis hHx hxd hax
    have hψ := (hL x hx0).2
    have hgw := (hG x hx).2 k.succ (Fin.succ_ne_zero k)
    set A := |x 0| ^ (-(1 / 2) : ℝ) * min ‖x‖ 1 ^ (-(5 / 2) : ℝ) * max ‖x‖ 1 ^ (-(1 / 6) : ℝ)
      with hAdef
    set B := min ‖x‖ 1 ^ (-(1 / 4) : ℝ) * max ‖x‖ 1 ^ (growExponent : ℝ) with hBdef
    have hA0 : 0 ≤ A := by positivity
    have hB0 : 0 ≤ B := by positivity
    -- `A |∂V| ≤ K_l K_H C_l M ρx`
    have hAψ : A ≤ |x 0| ^ (-(1 / 2) : ℝ) * (Kl * holderWeight 1 x) := by
      have e : max ‖x‖ 1 ^ (-(1 / 6) : ℝ) =
          max ‖x‖ 1 ^ (1 / 6 : ℝ) * max ‖x‖ 1 ^ (-(1 / 3) : ℝ) := by
        rw [← Real.rpow_add hMp]; norm_num
      have h13 : max ‖x‖ 1 ^ (-(1 / 3) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (by norm_num)
      have hp := Real.rpow_nonneg (abs_nonneg (x 0)) (-(1 / 2) : ℝ)
      have hq : 0 ≤ min ‖x‖ 1 ^ (-(5 / 2) : ℝ) * max ‖x‖ 1 ^ (1 / 6 : ℝ) := by positivity
      calc A = |x 0| ^ (-(1 / 2) : ℝ) * (min ‖x‖ 1 ^ (-(5 / 2) : ℝ) * max ‖x‖ 1 ^ (1 / 6 : ℝ)) *
            max ‖x‖ 1 ^ (-(1 / 3) : ℝ) := by rw [hAdef, e]; ring
        _ ≤ |x 0| ^ (-(1 / 2) : ℝ) * (min ‖x‖ 1 ^ (-(5 / 2) : ℝ) * max ‖x‖ 1 ^ (1 / 6 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left h13 (mul_nonneg hp hq)
        _ ≤ |x 0| ^ (-(1 / 2) : ℝ) * (Kl * holderWeight 1 x) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hψ hp
    have hAV : A * |(∂[k] V) x| ≤ Kl * (KH * c * M * ρx) := by
      have hψ0 : 0 ≤ holderWeight 1 x := by
        have := (holderWeight_bounds hx0).2.2.1
        have := Real.rpow_nonneg (norm_nonneg x) (-(5 / 2) : ℝ)
        linarith
      rw [abs_mul, abs_of_nonneg hψ0] at hg
      calc A * |(∂[k] V) x| ≤ |x 0| ^ (-(1 / 2) : ℝ) * (Kl * holderWeight 1 x) * |(∂[k] V) x| :=
            mul_le_mul_of_nonneg_right hAψ (abs_nonneg _)
        _ = Kl * (|x 0| ^ (-(1 / 2) : ℝ) * (holderWeight 1 x * |(∂[k] V) x|)) := by ring
        _ ≤ Kl * (|x 0| ^ (-(1 / 2) : ℝ) * (KH * c * M * ρx * x 0 ^ (1 / 2 : ℝ))) := by
            gcongr
        _ = Kl * (KH * c * M * ρx) * (|x 0| ^ (-(1 / 2) : ℝ) * x 0 ^ (1 / 2 : ℝ)) := by ring
        _ = Kl * (KH * c * M * ρx) := by rw [rpow_neg_half_mul hx.1, mul_one]
    -- `B |∂V| ≤ K_d C_l M ρx`
    have hBV : B * |(∂[k] V) x| ≤ Kd * c * M * ρx := by
      have e1 : min ‖x‖ 1 ^ (-(1 / 4) : ℝ) * min ‖x‖ 1 ^ (3 : ℝ) = min ‖x‖ 1 ^ (11 / 4 : ℝ) := by
        rw [← Real.rpow_add hm]; norm_num
      have e2 : max ‖x‖ 1 ^ (growExponent : ℝ) * max ‖x‖ 1 ^ (1 / 2 : ℝ) ≤ max ‖x‖ 1 := by
        rw [← Real.rpow_add hMp]
        calc max ‖x‖ 1 ^ ((growExponent : ℝ) + 1 / 2) ≤ max ‖x‖ 1 ^ (1 : ℝ) :=
              max_rpow_le x (by norm_num [growExponent])
          _ = max ‖x‖ 1 := Real.rpow_one _
      have h114 := min_norm_rpow_le_one x (by norm_num : (0 : ℝ) ≤ 11 / 4)
      calc B * |(∂[k] V) x| ≤ B * (Kd * c * M * min ‖x‖ 1 ^ (3 : ℝ) * max ‖x‖ 1 ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hval hB0
        _ = Kd * c * M * (min ‖x‖ 1 ^ (-(1 / 4) : ℝ) * min ‖x‖ 1 ^ (3 : ℝ)) *
            (max ‖x‖ 1 ^ (growExponent : ℝ) * max ‖x‖ 1 ^ (1 / 2 : ℝ)) := by ring
        _ ≤ Kd * c * M * 1 * max ‖x‖ 1 := by
            rw [e1]; gcongr
        _ ≤ Kd * c * M * ρx := by rw [mul_one]; gcongr
    calc |(∂[k] V) x| * growWeight k.succ x ≤ |(∂[k] V) x| * (Kg * (A + B)) :=
          mul_le_mul_of_nonneg_left hgw (abs_nonneg _)
      _ = Kg * (A * |(∂[k] V) x| + B * |(∂[k] V) x|) := by ring
      _ ≤ Kg * (Kl * (KH * c * M * ρx) + Kd * c * M * ρx) := by gcongr
      _ ≤ (Kg * (Kl * KH + Kd) + Kd) * c * M * (1 + R) := by
          have := mul_le_mul_of_nonneg_left hRx (mul_nonneg (mul_nonneg hK0 hc.le) hM)
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hKd hc.le) hM)
            (by linarith : (0 : ℝ) ≤ 1 + R), mul_nonneg hcM (by linarith : (0 : ℝ) ≤ ρx)]
  · -- the far weights
    have hM1 : max ‖x‖ 1 ^ (1 / 2 : ℝ) ≤ (1 + ‖x‖) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hMp) (by linarith) (by norm_num)
    have hm3 := min_norm_rpow_le_one x (by norm_num : (0 : ℝ) ≤ 3)
    have h1x : (1 + ‖x‖) ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (1 / 2 : ℝ) = 1 + ‖x‖ := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    calc |(∂[k] V) x| * (1 + ‖x‖) ^ (1 / 2 : ℝ) ≤
          (Kd * c * M * min ‖x‖ 1 ^ (3 : ℝ) * max ‖x‖ 1 ^ (1 / 2 : ℝ)) *
            (1 + ‖x‖) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hval (by positivity)
      _ ≤ (Kd * c * M * 1 * (1 + ‖x‖) ^ (1 / 2 : ℝ)) * (1 + ‖x‖) ^ (1 / 2 : ℝ) := by gcongr
      _ = Kd * c * M * (1 + ‖x‖) := by rw [mul_one, mul_assoc, h1x]
      _ ≤ (Kg * (Kl * KH + Kd) + Kd) * c * M * (1 + R) := by
          have h1 : Kd ≤ Kg * (Kl * KH + Kd) + Kd := by
            have := mul_nonneg hKg (by positivity : (0 : ℝ) ≤ Kl * KH + Kd)
            linarith
          have h2 : 1 + ‖x‖ ≤ 1 + R := by linarith
          calc Kd * c * M * (1 + ‖x‖) ≤ (Kg * (Kl * KH + Kd) + Kd) * c * M * (1 + ‖x‖) := by
                gcongr
            _ ≤ (Kg * (Kl * KH + Kd) + Kd) * c * M * (1 + R) := by gcongr

/-- **The vorticity component with the weights of `E_{4,m}`**: on the quadrant,
`|𝓛_{R,1}| φ_{g,1} ≤ K (M + E) C_l (1 + R)` and `|x₀|^{-1/2} ψ₁ |𝓛_{R,1}| ≤ K (M + E) C_l (1 + R)`
(the axis term of (6.83)). The `η` term uses `|r^{-4} - 1| ≲ C_l |x|` and the comparisons
`φ_{g,1}, |x₀|^{-1/2} ψ₁ ≲ φ_{g,2}`; the transport term `u_R·∇ω̄₀`, odd in `x₀`, the mean
value theorem in `x₀`. -/
theorem exists_sup_lowerOperator_fst (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃ν c S M R E : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄ ⦃W : PerturbationState⦄,
      IsLowerOperatorData ν c S M R E ω φ W → ∀ x ∈ quadrant,
        |(lowerOperator c (truncatedProfile P χ ν) φ W).component 0 x| * growWeight 0 x ≤
            K * (M + E) * c * (1 + R) ∧
          |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x *
            |(lowerOperator c (truncatedProfile P χ ν) φ W).component 0 x| ≤
            K * (M + E) * c * (1 + R) := by
  obtain ⟨KV, hKV, hV⟩ := exists_isPowerBoundOn_advectiveDerivative_fst hP hχ
  obtain ⟨Kf, hKf, hf⟩ := exists_isPowerBoundOn_wallFactor
  obtain ⟨Kw, hKw, hw⟩ := exists_isPowerBoundOn_holderWeight
  obtain ⟨Kg, hKg, hG⟩ := exists_growWeight_le_min_max
  obtain ⟨Kc, hKc, hcmp⟩ := exists_weight_comparisons
  refine ⟨Kf * Kc + 2 * Kg * KV + Kw * KV, by positivity,
    fun ν c S M R E ω φ W h x hx ↦ ?_⟩
  have hc := h.stream.scale_pos
  have hM := h.source.nonneg
  have hE := h.nonneg
  have hK0 : 0 ≤ Kf * Kc + 2 * Kg * KV + Kw * KV := by positivity
  have hR0 : 0 ≤ 1 + R := by linarith [h.one_le_radius]
  have hrhs : 0 ≤ (Kf * Kc + 2 * Kg * KV + Kw * KV) * (M + E) * c * (1 + R) := by positivity
  by_cases hxR : R ≤ ‖x‖
  · rw [lowerOperator_component_eq_zero hχ h hx hxR, abs_zero, zero_mul, mul_zero]
    exact ⟨hrhs, hrhs⟩
  push Not at hxR
  set ρ := R + 1 with hρdef
  have hρ : 1 ≤ ρ := by linarith [h.one_le_radius]
  have hcρ : c * ρ ≤ 1 / 256 := h.scale_mul
  have hs := quadrantDisc_ne_zero (ρ := ρ)
  have hxd : x ∈ quadrantDisc ρ := ⟨hx.1.le, hx.2, by linarith⟩
  have hx0 := hs x hxd
  have hm := min_pos' hx0
  have hMp := max_pos' x
  have hMR : max ‖x‖ 1 ≤ 1 + R := max_le (by linarith) (by linarith [h.one_le_radius])
  have hU := quadrantDisc_subset_factorDomain hc hcρ
  -- the factors at `x`
  have hV₀ := hV h.two_le h.stream h.source hρ hcρ
  have hax : ∀ y ∈ quadrantDisc ρ, y 0 = 0 →
      PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).1 y = 0 :=
    fun y hy hy0 ↦ (advectiveDerivative_velocityRemainder_axis (ν := ν) h.stream hP hχ
      (by linarith [h.two_le]) (hU hy) hy0).1
  have hVax := abs_le_mul_of_isPowerBoundOn hV₀ (by norm_num) hax hxd
  have hfx := ((hf hc hρ hcρ).1 x hxd).abs_le
  rw [Real.rpow_one, Real.rpow_one, mul_assoc, min_mul_max, mul_one] at hfx
  have hfR : |inverseFactor c x ^ 8 - 1| ≤ Kf * c * (1 + R) := by
    refine hfx.trans ?_
    calc Kf * c * ‖x‖ ≤ Kf * c * (1 + R) := by gcongr; linarith
      _ = Kf * c * (1 + R) := rfl
  have hψ₁ := ((hw (quadrantDisc ρ) hs).1 x hxd).abs_le
  rw [abs_of_nonneg (holderWeight_zero_nonneg x)] at hψ₁
  obtain ⟨-, hc1, -, hc3⟩ := hcmp x hx
  have hgw0 : 0 ≤ growWeight 0 x := growWeight_zero_nonneg x
  have hgw1 : 0 ≤ growWeight 1 x :=
    (decayWeight_nonneg 1 x).trans (decayWeight_le_growWeight 1 x)
  have hη1 := h.eta_grow x hx
  have hL : (lowerOperator c (truncatedProfile P χ ν) φ W).component 0 x =
      (inverseFactor c x ^ 8 - 1) * W.eta x -
        PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).1 x := by
    rw [lowerOperator_component_zero, one_div_radius_pow_four (hU hxd).2]
  set V₀ := PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).1 x
    with hV₀def
  have htri : |(inverseFactor c x ^ 8 - 1) * W.eta x - V₀| ≤
      |inverseFactor c x ^ 8 - 1| * |W.eta x| + |V₀| := by
    rw [← abs_mul]; exact abs_sub _ _
  -- the exponent identities
  have e1 : min ‖x‖ 1 ^ (-(12 / 5) : ℝ) * min ‖x‖ 1 ^ (2 : ℝ) = min ‖x‖ 1 ^ (-(2 / 5) : ℝ) := by
    rw [← Real.rpow_add hm]; norm_num
  have e2 : max ‖x‖ 1 ^ (-(1 / 2) : ℝ) * max ‖x‖ 1 ^ (2 / 3 : ℝ) = max ‖x‖ 1 ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hMp]; norm_num
  have e3 : min ‖x‖ 1 ^ (1 / 2 : ℝ) * min ‖x‖ 1 ^ (-(2 / 5) : ℝ) = min ‖x‖ 1 ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hm]; norm_num
  have e4 : max ‖x‖ 1 ^ (1 / 2 : ℝ) * max ‖x‖ 1 ^ (1 / 6 : ℝ) = max ‖x‖ 1 ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hMp]; norm_num
  have e5 : min ‖x‖ 1 ^ (-(1 / 6) : ℝ) * min ‖x‖ 1 ^ (3 : ℝ) = min ‖x‖ 1 ^ (17 / 6 : ℝ) := by
    rw [← Real.rpow_add hm]; norm_num
  have e6 : max ‖x‖ 1 ^ (1 / 16 : ℝ) * max ‖x‖ 1 ^ (2 / 3 : ℝ) = max ‖x‖ 1 ^ (35 / 48 : ℝ) := by
    rw [← Real.rpow_add hMp]; norm_num
  have e7 : min ‖x‖ 1 ^ (-2 : ℝ) * min ‖x‖ 1 ^ (2 : ℝ) = 1 := by
    rw [← Real.rpow_add hm]; norm_num
  have e8 : max ‖x‖ 1 ^ (-(1 / 6) : ℝ) * max ‖x‖ 1 ^ (2 / 3 : ℝ) = max ‖x‖ 1 ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hMp]; norm_num
  have e9 : max ‖x‖ 1 ^ (1 / 2 : ℝ) * max ‖x‖ 1 ^ (1 / 2 : ℝ) = max ‖x‖ 1 := by
    rw [← Real.rpow_add hMp]; norm_num
  have hMle : ∀ a : ℝ, a ≤ 1 → max ‖x‖ 1 ^ a ≤ 1 + R := fun a ha ↦
    (max_rpow_le x ha).trans (by rw [Real.rpow_one]; exact hMR)
  have hsq := rpow_half_le hx.1.le
  have hxs := rpow_neg_half_mul_self hx.1
  have hcM : 0 ≤ c * M := mul_nonneg hc.le hM
  -- the transport term against `φ_{g,1}`
  have hVg : |V₀| * growWeight 0 x ≤ 2 * Kg * KV * c * M * (1 + R) := by
    have hg := (hG x hx).1
    set A := |x 0| ^ (-(1 / 2) : ℝ) * min ‖x‖ 1 ^ (-(12 / 5) : ℝ) * max ‖x‖ 1 ^ (-(1 / 2) : ℝ)
      with hAdef
    set B := min ‖x‖ 1 ^ (-(1 / 6) : ℝ) * max ‖x‖ 1 ^ (1 / 16 : ℝ) with hBdef
    have hA : A * |V₀| ≤ KV * c * M * (1 + R) := by
      calc A * |V₀| ≤ A * (x 0 * (KV * c * M * min ‖x‖ 1 ^ (2 : ℝ) * max ‖x‖ 1 ^ (2 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left hVax (by positivity)
        _ = KV * c * M * (|x 0| ^ (-(1 / 2) : ℝ) * x 0) *
            (min ‖x‖ 1 ^ (-(12 / 5) : ℝ) * min ‖x‖ 1 ^ (2 : ℝ)) *
            (max ‖x‖ 1 ^ (-(1 / 2) : ℝ) * max ‖x‖ 1 ^ (2 / 3 : ℝ)) := by rw [hAdef]; ring
        _ = KV * c * M * x 0 ^ (1 / 2 : ℝ) * min ‖x‖ 1 ^ (-(2 / 5) : ℝ) *
            max ‖x‖ 1 ^ (1 / 6 : ℝ) := by rw [hxs, e1, e2]
        _ ≤ KV * c * M * (min ‖x‖ 1 ^ (1 / 2 : ℝ) * max ‖x‖ 1 ^ (1 / 2 : ℝ)) *
            min ‖x‖ 1 ^ (-(2 / 5) : ℝ) * max ‖x‖ 1 ^ (1 / 6 : ℝ) := by gcongr
        _ = KV * c * M * (min ‖x‖ 1 ^ (1 / 2 : ℝ) * min ‖x‖ 1 ^ (-(2 / 5) : ℝ)) *
            (max ‖x‖ 1 ^ (1 / 2 : ℝ) * max ‖x‖ 1 ^ (1 / 6 : ℝ)) := by ring
        _ = KV * c * M * min ‖x‖ 1 ^ (1 / 10 : ℝ) * max ‖x‖ 1 ^ (2 / 3 : ℝ) := by rw [e3, e4]
        _ ≤ KV * c * M * 1 * (1 + R) := by
            gcongr
            · exact min_norm_rpow_le_one x (by norm_num)
            · exact hMle _ (by norm_num)
        _ = KV * c * M * (1 + R) := by ring
    have hB : B * |V₀| ≤ KV * c * M * (1 + R) := by
      have hval := (hV₀ x hxd).abs_le
      calc B * |V₀| ≤ B * (KV * c * M * min ‖x‖ 1 ^ (3 : ℝ) * max ‖x‖ 1 ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hval (by positivity)
        _ = KV * c * M * (min ‖x‖ 1 ^ (-(1 / 6) : ℝ) * min ‖x‖ 1 ^ (3 : ℝ)) *
            (max ‖x‖ 1 ^ (1 / 16 : ℝ) * max ‖x‖ 1 ^ (2 / 3 : ℝ)) := by rw [hBdef]; ring
        _ = KV * c * M * min ‖x‖ 1 ^ (17 / 6 : ℝ) * max ‖x‖ 1 ^ (35 / 48 : ℝ) := by
            rw [e5, e6]
        _ ≤ KV * c * M * 1 * (1 + R) := by
            gcongr
            · exact min_norm_rpow_le_one x (by norm_num)
            · exact hMle _ (by norm_num)
        _ = KV * c * M * (1 + R) := by ring
    calc |V₀| * growWeight 0 x ≤ |V₀| * (Kg * (A + B)) :=
          mul_le_mul_of_nonneg_left hg (abs_nonneg _)
      _ = Kg * (A * |V₀| + B * |V₀|) := by ring
      _ ≤ Kg * (KV * c * M * (1 + R) + KV * c * M * (1 + R)) := by gcongr
      _ = 2 * Kg * KV * c * M * (1 + R) := by ring
  -- the transport term against the axis weight
  have hVa : |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * |V₀| ≤ Kw * KV * c * M * (1 + R) := by
    calc |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * |V₀| ≤
          |x 0| ^ (-(1 / 2) : ℝ) * (Kw * min ‖x‖ 1 ^ (-2 : ℝ) * max ‖x‖ 1 ^ (-(1 / 6) : ℝ)) *
            (x 0 * (KV * c * M * min ‖x‖ 1 ^ (2 : ℝ) * max ‖x‖ 1 ^ (2 / 3 : ℝ))) := by
          gcongr
      _ = Kw * KV * c * M * (|x 0| ^ (-(1 / 2) : ℝ) * x 0) *
          (min ‖x‖ 1 ^ (-2 : ℝ) * min ‖x‖ 1 ^ (2 : ℝ)) *
          (max ‖x‖ 1 ^ (-(1 / 6) : ℝ) * max ‖x‖ 1 ^ (2 / 3 : ℝ)) := by ring
      _ = Kw * KV * c * M * x 0 ^ (1 / 2 : ℝ) * max ‖x‖ 1 ^ (1 / 2 : ℝ) := by
          rw [hxs, e7, e8]; ring
      _ ≤ Kw * KV * c * M * (min ‖x‖ 1 ^ (1 / 2 : ℝ) * max ‖x‖ 1 ^ (1 / 2 : ℝ)) *
          max ‖x‖ 1 ^ (1 / 2 : ℝ) := by gcongr
      _ = Kw * KV * c * M * min ‖x‖ 1 ^ (1 / 2 : ℝ) *
          (max ‖x‖ 1 ^ (1 / 2 : ℝ) * max ‖x‖ 1 ^ (1 / 2 : ℝ)) := by ring
      _ ≤ Kw * KV * c * M * 1 * (1 + R) := by
          rw [e9]
          gcongr
          exact min_norm_rpow_le_one x (by norm_num)
      _ = Kw * KV * c * M * (1 + R) := by ring
  -- the `η` term
  have hηg : |inverseFactor c x ^ 8 - 1| * |W.eta x| * growWeight 0 x ≤
      Kf * Kc * E * c * (1 + R) := by
    calc |inverseFactor c x ^ 8 - 1| * |W.eta x| * growWeight 0 x ≤
          (Kf * c * (1 + R)) * |W.eta x| * (Kc * growWeight 1 x) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hfR (abs_nonneg _)) hc1 hgw0
            (mul_nonneg (by positivity) (abs_nonneg _))
      _ = Kf * c * (1 + R) * Kc * (|W.eta x| * growWeight 1 x) := by ring
      _ ≤ Kf * c * (1 + R) * Kc * E := by gcongr
      _ = Kf * Kc * E * c * (1 + R) := by ring
  have hηa : |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * (|inverseFactor c x ^ 8 - 1| *
      |W.eta x|) ≤ Kf * Kc * E * c * (1 + R) := by
    have hd := decayWeight_le_growWeight 1 x
    calc |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * (|inverseFactor c x ^ 8 - 1| * |W.eta x|)
          ≤ Kc * growWeight 1 x * (Kf * c * (1 + R) * |W.eta x|) :=
          mul_le_mul (hc3.trans (mul_le_mul_of_nonneg_left hd hKc))
            (mul_le_mul_of_nonneg_right hfR (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hKc hgw1)
      _ = Kf * c * (1 + R) * Kc * (|W.eta x| * growWeight 1 x) := by ring
      _ ≤ Kf * c * (1 + R) * Kc * E := by gcongr
      _ = Kf * Kc * E * c * (1 + R) := by ring
  rw [hL]
  refine ⟨?_, ?_⟩
  · calc |(inverseFactor c x ^ 8 - 1) * W.eta x - V₀| * growWeight 0 x ≤
          (|inverseFactor c x ^ 8 - 1| * |W.eta x| + |V₀|) * growWeight 0 x :=
          mul_le_mul_of_nonneg_right htri hgw0
      _ = |inverseFactor c x ^ 8 - 1| * |W.eta x| * growWeight 0 x + |V₀| * growWeight 0 x := by
          ring
      _ ≤ Kf * Kc * E * c * (1 + R) + 2 * Kg * KV * c * M * (1 + R) := add_le_add hηg hVg
      _ ≤ (Kf * Kc + 2 * Kg * KV + Kw * KV) * (M + E) * c * (1 + R) := by
          have h1 : 0 ≤ Kf * Kc * M * c * (1 + R) := by positivity
          have h2 : 0 ≤ 2 * Kg * KV * E * c * (1 + R) := by positivity
          have h3 : 0 ≤ Kw * KV * (M + E) * c * (1 + R) := by positivity
          linear_combination h1 + h2 + h3
  · have hw0 : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (holderWeight_zero_nonneg x)
    calc |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x *
          |(inverseFactor c x ^ 8 - 1) * W.eta x - V₀| ≤
          |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x *
            (|inverseFactor c x ^ 8 - 1| * |W.eta x| + |V₀|) := mul_le_mul_of_nonneg_left htri hw0
      _ = |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x *
            (|inverseFactor c x ^ 8 - 1| * |W.eta x|) +
          |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x * |V₀| := by ring
      _ ≤ Kf * Kc * E * c * (1 + R) + Kw * KV * c * M * (1 + R) := add_le_add hηa hVa
      _ ≤ (Kf * Kc + 2 * Kg * KV + Kw * KV) * (M + E) * c * (1 + R) := by
          have h1 : 0 ≤ Kf * Kc * M * c * (1 + R) := by positivity
          have h2 : 0 ≤ 2 * Kg * KV * (M + E) * c * (1 + R) := by positivity
          have h3 : 0 ≤ Kw * KV * E * c * (1 + R) := by positivity
          linear_combination h1 + h2 + h3

/-! ### The bound in the norms of `E_{4,m}` -/

/-- **Part I (6.83)**: every component of `𝓛_R(ω, η)` is bounded by `K (M + E) C_l (1 + R)` in
the norm `Xᵢ` of `E_{4,m}`, and so is the vorticity component with the axis weight
`|x₀|^{-1/2} ψ₁`. It is the general form of the field `lower` of `InnerComparisons`. Proof: the
Hölder seminorms from the bounded Hölder forms of the components, the sup norms from their
pointwise bounds, and near the axis the vanishing of the components on the axis. -/
theorem exists_isComponentBounded_lowerOperator (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ⦃ν c S M R E : ℝ⦄ ⦃ω φ : ℝ^2 → ℝ⦄ ⦃W : PerturbationState⦄,
      IsLowerOperatorData ν c S M R E ω φ W →
        (∀ i, IsComponentBounded ν i
          ((lowerOperator c (truncatedProfile P χ ν) φ W).component i)
          (K * (M + E) * c * (1 + R))) ∧
        ∀ x ∈ quadrant, |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x *
          |(lowerOperator c (truncatedProfile P χ ν) φ W).component 0 x| ≤
            K * (M + E) * c * (1 + R) := by
  obtain ⟨K1, hK1, h1⟩ := exists_holder_lowerOperator_fst hP hχ
  obtain ⟨K2, hK2, h2⟩ := exists_holder_lowerOperator_snd hP hχ
  obtain ⟨K3, hK3, h3⟩ := exists_sup_lowerOperator_snd hP hχ
  obtain ⟨K4, hK4, h4⟩ := exists_sup_lowerOperator_fst hP hχ
  set G : ℝ := ∑ i : Fin 3, (1 + holderGap i (EuclideanSpace.single 1 1)) with hGdef
  have hG1 : ∀ i : Fin 3, 0 ≤ 1 + holderGap i (EuclideanSpace.single 1 1) := fun i ↦ by
    linarith [holderGap_nonneg i (EuclideanSpace.single 1 1)]
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun i _ ↦ hG1 i
  have hG : ∀ (i : Fin 3) (h : ℝ^2), holderGap i h * ‖h‖ ^ (1 / 2 : ℝ) ≤ G := fun i h ↦
    (holderGap_mul_rpow_le i h).trans
      (Finset.single_le_sum (f := fun i ↦ 1 + holderGap i (EuclideanSpace.single 1 1))
        (fun j _ ↦ hG1 j) (Finset.mem_univ i))
  set Ks := K1 + K2 + K3 + K4 with hKs
  refine ⟨Ks * (1 + G), by positivity, fun ν c S M R E ω φ W h ↦ ?_⟩
  have hc := h.stream.scale_pos
  have hM := h.source.nonneg
  have hE := h.nonneg
  have hR0 : 0 ≤ 1 + R := by linarith [h.one_le_radius]
  have hB : 0 ≤ (M + E) * c * (1 + R) := by positivity
  have hup : ∀ a : ℝ, a ≤ Ks → a * (M + E) * c * (1 + R) ≤ Ks * (1 + G) * (M + E) * c * (1 + R) ∧
      a * (M + E) * c * (1 + R) * G ≤ Ks * (1 + G) * (M + E) * c * (1 + R) := by
    intro a ha
    have e : Ks * (1 + G) * (M + E) * c * (1 + R) =
        Ks * ((M + E) * c * (1 + R)) + Ks * ((M + E) * c * (1 + R)) * G := by ring
    have hKs0 : 0 ≤ Ks := by positivity
    have h1' : a * ((M + E) * c * (1 + R)) ≤ Ks * ((M + E) * c * (1 + R)) :=
      mul_le_mul_of_nonneg_right ha hB
    have h2' : 0 ≤ Ks * ((M + E) * c * (1 + R)) * G := by positivity
    have h3' : a * ((M + E) * c * (1 + R)) * G ≤ Ks * ((M + E) * c * (1 + R)) * G :=
      mul_le_mul_of_nonneg_right h1' hG0
    have h4' : 0 ≤ Ks * ((M + E) * c * (1 + R)) := by positivity
    rw [e]
    constructor
    · linarith [show a * (M + E) * c * (1 + R) = a * ((M + E) * c * (1 + R)) by ring]
    · linarith [show a * (M + E) * c * (1 + R) * G = a * ((M + E) * c * (1 + R)) * G by ring]
  have hcM : ∀ a : ℝ, 0 ≤ a → a * c * M * (1 + R) ≤ a * (M + E) * c * (1 + R) := by
    intro a ha
    have : 0 ≤ a * E * c * (1 + R) := by positivity
    linarith [show a * (M + E) * c * (1 + R) = a * c * M * (1 + R) + a * E * c * (1 + R) by ring]
  -- the Hölder seminorms from the bounded Hölder forms
  have hgap : ∀ (i : Fin 3) (A : ℝ) (f g : ℝ^2 → ℝ) (x z : ℝ^2),
      |g x - g z| ≤ A * ‖x - z‖ ^ (1 / 2 : ℝ) → 0 ≤ A → (∀ y, f y = g y) →
        |f x - f z| * holderGap i (x - z) ≤ A * G := by
    intro i A f g x z hg hA hfg
    rw [hfg, hfg]
    calc |g x - g z| * holderGap i (x - z) ≤ A * ‖x - z‖ ^ (1 / 2 : ℝ) * holderGap i (x - z) :=
          mul_le_mul_of_nonneg_right hg (holderGap_nonneg i _)
      _ = A * (holderGap i (x - z) * ‖x - z‖ ^ (1 / 2 : ℝ)) := by ring
      _ ≤ A * G := mul_le_mul_of_nonneg_left (hG i _) hA
  have hdw : ∀ i x, 0 ≤ decayWeight i x := fun i x ↦ decayWeight_nonneg i x
  refine ⟨fun i ↦ ?_, fun x hx ↦ (h4 h x hx).2.trans (hup K4 (by linarith)).1⟩
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · -- the vorticity component
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx z hz _ ↦ ?_⟩
    · change _ * decayWeight 0 x ≤ _
      exact (mul_le_mul_of_nonneg_left (decayWeight_le_growWeight 0 x) (abs_nonneg _)).trans
        ((h4 h x hx).1.trans (hup K4 (by linarith)).1)
    · exact (h4 h x hx).1.trans (hup K4 (by linarith)).1
    · have hA : 0 ≤ K1 * (M + E) * c * (1 + R) := by positivity
      refine (hgap 0 _ _ _ x z ((h1 h).abs_sub_le x hx z hz) hA fun y ↦ mul_comm _ _).trans ?_
      exact (hup K1 (by linarith)).2
  · -- the `η` and `ξ` components
    set V := PDE.advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).2
      with hVdef
    have hcomp : ∀ x, (lowerOperator c (truncatedProfile P χ ν) φ W).component k.succ x =
        -(∂[k] V) x := fun x ↦ lowerOperator_component_succ _ k x
    have hψ : holderWeight k.succ = holderWeight 1 := by
      fin_cases k
      · rfl
      · exact holderWeight_one_eq_two.symm
    have hA : 0 ≤ K2 * c * M * (1 + R) := by positivity
    have hhold : ∀ x ∈ quadrant, ∀ z ∈ quadrant,
        |(lowerOperator c (truncatedProfile P χ ν) φ W).component k.succ x * holderWeight k.succ x -
          (lowerOperator c (truncatedProfile P χ ν) φ W).component k.succ z *
            holderWeight k.succ z| * holderGap k.succ (x - z) ≤
          Ks * (1 + G) * (M + E) * c * (1 + R) := by
      intro x hx z hz
      have hH : |(fun y ↦ -(holderWeight 1 y * (∂[k] V) y)) x -
          (fun y ↦ -(holderWeight 1 y * (∂[k] V) y)) z| ≤ K2 * c * M * (1 + R) *
            ‖x - z‖ ^ (1 / 2 : ℝ) := by
        simp only [neg_sub_neg]
        rw [abs_sub_comm]
        exact (h2 h k).abs_sub_le x hx z hz
      refine (hgap k.succ _ (fun y ↦ (lowerOperator c (truncatedProfile P χ ν) φ W).component
        k.succ y * holderWeight k.succ y) (fun y ↦ -(holderWeight 1 y * (∂[k] V) y)) x z hH hA
        fun y ↦ ?_).trans ?_
      · simp only [hcomp, hψ]; ring
      · calc K2 * c * M * (1 + R) * G ≤ K2 * (M + E) * c * (1 + R) * G :=
              mul_le_mul_of_nonneg_right (hcM K2 hK2) hG0
          _ ≤ _ := (hup K2 (by linarith)).2
    have hsup : ∀ x ∈ quadrant, ∀ ρ : ℝ, 0 ≤ ρ →
        (((k = 1 → ‖x‖ < ν / 2) ∧ ρ ≤ growWeight k.succ x) ∨ ρ ≤ (1 + ‖x‖) ^ (1 / 2 : ℝ)) →
        |(lowerOperator c (truncatedProfile P χ ν) φ W).component k.succ x| * ρ ≤
          Ks * (1 + G) * (M + E) * c * (1 + R) := by
      intro x hx ρ hρ hor
      rw [hcomp, abs_neg]
      refine le_trans ?_ ((hcM K3 hK3).trans (hup K3 (by linarith)).1)
      rcases hor with ⟨hk, hle⟩ | hle
      · exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans ((h3 h k x hx).1 hk)
      · exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans (h3 h k x hx).2
    fin_cases k
    · refine ⟨fun x hx ↦ hsup x hx _ (hdw 1 x) (Or.inl ⟨fun h ↦ absurd h (by decide),
          decayWeight_le_growWeight 1 x⟩), fun x hx ↦ hsup x hx _ ((hdw 1 x).trans
          (decayWeight_le_growWeight 1 x)) (Or.inl ⟨fun h ↦ absurd h (by decide), le_rfl⟩),
        fun x hx z hz _ ↦ hhold x hx z hz⟩
    · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx z hz _ ↦ hhold x hx z hz⟩
      · change _ * modifiedDecayWeight ν x ≤ _
        by_cases hx2 : ‖x‖ < ν / 2
        · rw [modifiedDecayWeight_of_lt hx2]
          exact hsup x hx _ (hdw 2 x) (Or.inl ⟨fun _ ↦ hx2, decayWeight_le_growWeight 2 x⟩)
        · rw [modifiedDecayWeight_of_le (not_lt.1 hx2)]
          exact hsup x hx _ (farWeight_nonneg 0 x) (Or.inr (farWeight_le_rpow 0 x))
      · change _ * modifiedGrowWeight ν x ≤ _
        by_cases hx2 : ‖x‖ < ν / 2
        · rw [modifiedGrowWeight_of_lt hx2]
          exact hsup x hx _ ((hdw 2 x).trans (decayWeight_le_growWeight 2 x))
            (Or.inl ⟨fun _ ↦ hx2, le_rfl⟩)
        · rw [modifiedGrowWeight_of_le (not_lt.1 hx2)]
          exact hsup x hx _ (farWeight_nonneg 1 x) (Or.inr (farWeight_le_rpow 1 x))

/-! ### The field `lower` of `InnerComparisons` -/

section Fields

variable {D : FiniteRankData} {B : Budgets D}

/-- **The field `lower` of `InnerComparisons` and its axis bound**, Part I, Section 6.4.4, (6.83)
with the modified weights of `ξ`: from `P.Spec` and the certificate bundle, at every comparison
time with `ν ≥ ν₁` and `δ ≤ ν₁⁻¹` every component of `𝓛_R(ω₁, η₁)` is `K (δ + ν^{-γ})`-bounded
in the norm `Xᵢ` of `E_{4,m}`, and so is the vorticity component with the axis weight
`|x₀|^{-1/2} ψ₁`. The data of
`exists_isComponentBounded_lowerOperator` are the even extension of `ω₁` with the rescaled stream
`φ₁` and the support radius `R = 2 S(t) + 2 L + 1` (`L` the box of the modes), its main source,
an `X₁` source by `exists_isSource_mainSource`, and `η₁`, bounded by the energy and supported in
`|x| < R`; then `C_l (1 + R) < 2 (1 + L) δ`. The bound holds for every exponent `γ`. The lower
order operator is the first of the four terms of the coupling difference
(`exists_couplingComparison`). -/
theorem exists_lowerComparisons (hP : P.Spec) (C : Certificates P D B) {ν₂ γ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧
      (∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
        S.IsComparisonTime P D χ ν ν₂ δ t → ∀ i,
          IsComponentBounded ν i
            ((lowerOperator (S.scale t) (truncatedProfile P χ ν) (S.remainderStream t)
              (S.remainder t)).component i)
            (K * (δ + ν ^ (-γ)))) ∧
      ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
        S.IsComparisonTime P D χ ν ν₂ δ t → ∀ x ∈ quadrant,
          |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x *
              |(lowerOperator (S.scale t) (truncatedProfile P χ ν) (S.remainderStream t)
                (S.remainder t)).component 0 x| ≤ K * (δ + ν ^ (-γ)) := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, 1, le_rfl, le_rfl, fun ν _ δ _ S t ht ↦ ?_, fun ν _ δ _ S t ht ↦ ?_⟩ <;>
    · obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
      exact absurd hA.cutoff hχ
  obtain ⟨K₀, hK₀, hL⟩ := exists_isComponentBounded_lowerOperator hP hχ
  obtain ⟨νs, Cs, hνs, -, hCs, hsrc⟩ := exists_isSource_mainSource
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  set K₁ := 1 + (EnergyComponent.grow 0).scale⁻¹ + (EnergyComponent.holder 0).scale⁻¹ with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have := inv_pos.2 (EnergyComponent.grow 0).scale_pos
    have := inv_pos.2 (EnergyComponent.holder 0).scale_pos
    rw [hK₁]; linarith
  set M₀ := E * K₁ + 5 / 3 * E with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  have hg1 : (0 : ℝ) < growScale 1 := by norm_num [growScale]
  have hh1 : (0 : ℝ) < holderScale 1 := by norm_num [holderScale]
  set Eη := E / growScale 1 + 2 * (E / holderScale 1) with hEη
  have hEη0 : 0 ≤ Eη := by positivity
  set L := max B.spaceTime.support 0 with hLdef
  have hL0 : 0 ≤ L := le_max_right _ _
  set K := K₀ * (Cs * M₀ + Eη) * (2 * (1 + L)) with hKdef
  have hK : 0 ≤ K := by positivity
  set ν₁ := max (512 * (1 + L)) (2 * (1 + L) / νs) with hν₁def
  have hν₁ : 512 * (1 + L) ≤ ν₁ := le_max_left _ _
  -- the bound at one comparison time
  have key : ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t →
        (∀ i, IsComponentBounded ν i
          ((lowerOperator (S.scale t) (truncatedProfile P χ ν) (S.remainderStream t)
            (S.remainder t)).component i)
          (K₀ * (Cs * M₀ + Eη) * S.scale t * (1 + (2 * S.support t + 2 * L + 1)))) ∧
        (∀ x ∈ quadrant, |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x *
          |(lowerOperator (S.scale t) (truncatedProfile P χ ν) (S.remainderStream t)
            (S.remainder t)).component 0 x| ≤
          K₀ * (Cs * M₀ + Eη) * S.scale t * (1 + (2 * S.support t + 2 * L + 1))) ∧
        0 < S.scale t ∧
        S.scale t * (1 + (2 * S.support t + 2 * L + 1)) < 2 * (1 + L) * δ := by
    intro ν hν δ hδ S t ht
    have hν512 : 512 * (1 + L) ≤ ν := hν₁.trans hν
    have hν0 : 0 < ν := by linarith
    have hS := ht.history.toIsSupportedHistory
    have hδs : 2 * (1 + L) * δ ≤ νs := by
      have h := hδ.trans (inv_anti₀ (by positivity) (le_max_right _ _))
      rw [inv_div, le_div_iff₀ (by positivity)] at h
      linarith
    have hδ256 : 2 * (1 + L) * δ ≤ 1 / 256 := by
      have h := hδ.trans (inv_anti₀ (by positivity) hν₁)
      have h1 : (512 * (1 + L))⁻¹ = 1 / (512 * (1 + L)) := (one_div _).symm
      rw [h1, le_div_iff₀ (by positivity)] at h
      linarith
    obtain ⟨-, -, hIS, hcS', hsn, -, hlin⟩ :=
      hS.remainder_omega_mem_weighted hP C hν0 ht.mem ht.energy_le
    have hΩ := (hsrc hIS (hcS'.trans_le hδs) hsn fun y hy ↦ (hlin y hy).trans
      (mul_le_mul_of_nonneg_right (by rw [← hEdef, ← hK₁]; nlinarith [mul_nonneg hE0 hK₁0])
        (norm_nonneg _))).1
    -- the energy bounds of `η₁`
    have hEm : innerEnergy ν (S.remainder t) (S.perturbation P χ ν t) ≤ ENNReal.ofReal E := by
      have h := ht.energy_le
      change modifiedEnergy₄ ν (S.remainder t) (S.perturbation P χ ν t) ≤ _ at h
      rw [modifiedEnergy₄_eq_max] at h
      exact (le_max_left _ _).trans h
    have hgrow : ∀ x ∈ quadrant, |(S.remainder t).eta x| * growWeight 1 x ≤ Eη := by
      intro x hx
      have h := (le_innerEnergy (W₁ := S.remainder t) (W := S.perturbation P χ ν t) (ν := ν)
        (.grow 1) (p := x) ⟨hx, fun h ↦ absurd h (by decide)⟩).trans hEm
      rw [ENNReal.ofReal_le_ofReal_iff hE0] at h
      simp only [EnergyComponent.scale, EnergyComponent.value, PerturbationState.component_one,
        abs_mul, abs_of_pos (growWeight_pos 1 hx)] at h
      have : |(S.remainder t).eta x| * growWeight 1 x ≤ E / growScale 1 := by
        rw [le_div_iff₀ hg1]; linarith
      have : 0 ≤ 2 * (E / holderScale 1) := by positivity
      linarith
    have hholder : ∀ x ∈ quadrant, ∀ z ∈ quadrant,
        |(S.remainder t).eta x * holderWeight 1 x - (S.remainder t).eta z * holderWeight 1 z| ≤
          Eη * ‖x - z‖ ^ (1 / 2 : ℝ) := by
      intro x hx z hz
      by_cases hxz : x = z
      · subst hxz
        simp only [sub_self, abs_zero]
        positivity
      have h := (le_innerEnergy (W₁ := S.remainder t) (W := S.perturbation P χ ν t) (ν := ν)
        (.holder 1) (p := (x, z)) ⟨hx, hz, hxz⟩).trans hEm
      rw [ENNReal.ofReal_le_ofReal_iff hE0] at h
      simp only [EnergyComponent.scale, EnergyComponent.value, PerturbationState.component_one,
        abs_mul, abs_of_nonneg (holderGap_nonneg 1 (x - z))] at h
      have h' : |(S.remainder t).eta x * holderWeight 1 x -
          (S.remainder t).eta z * holderWeight 1 z| * holderGap 1 (x - z) ≤
            E / holderScale 1 := by
        rw [le_div_iff₀ hh1]; linarith
      refine (abs_sub_le_of_mul_holderGap_le h' hxz).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
      have : 0 ≤ E / growScale 1 := by positivity
      linarith
    have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
    have hνS : ν ≤ S.support t := hS.support_ge.trans (SplitHistory.support_zero_le S t)
    have hb : 4 * B.spaceTime.support < ν := by
      have := le_max_left B.spaceTime.support 0
      linarith
    have hdata : IsLowerOperatorData ν (S.scale t) (2 * S.support t + 2 * L + 1) (Cs * M₀)
        (2 * S.support t + 2 * L + 1) Eη
        (PDE.Analysis.evenReflection (S.remainder t).omega) (S.remainderStream t)
        (S.remainder t) :=
      { two_le := by linarith
        lt_radius := by linarith
        one_le_radius := by linarith
        scale_mul := by linarith
        stream := hIS
        source := hΩ
        nonneg := hEη0
        eta_grow := hgrow
        eta_holder := hholder
        eta_support := fun x hx hxR ↦ by
          have h := hS.remainder_eq_zero C.spaceTime hb hν0 ht.mem hx.2 (by linarith) 1
          simpa only [PerturbationState.component_one] using h }
    obtain ⟨h1, h2⟩ := hL hdata
    exact ⟨h1, h2, hIS.scale_pos, hcS'⟩
  -- the bound `C_l (1 + R) < 2 (1 + L) δ`
  have hconv : ∀ ν δ : ℝ, 0 < ν → ∀ c R' : ℝ, 0 ≤ c → c * (1 + R') < 2 * (1 + L) * δ →
      K₀ * (Cs * M₀ + Eη) * c * (1 + R') ≤ K * (δ + ν ^ (-γ)) := by
    intro ν δ hν0 c R' hc hcR
    have hνγ : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
    have h2 : 2 * (1 + L) * δ ≤ 2 * (1 + L) * (δ + ν ^ (-γ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc K₀ * (Cs * M₀ + Eη) * c * (1 + R') = K₀ * (Cs * M₀ + Eη) * (c * (1 + R')) := by ring
      _ ≤ K₀ * (Cs * M₀ + Eη) * (2 * (1 + L) * (δ + ν ^ (-γ))) :=
          mul_le_mul_of_nonneg_left (hcR.le.trans h2) (by positivity)
      _ = K * (δ + ν ^ (-γ)) := by rw [hKdef]; ring
  have hν₁1 : 1 ≤ ν₁ := le_trans (by linarith) hν₁
  refine ⟨K, ν₁, hK, hν₁1, fun ν hν δ hδ S t ht i ↦ ?_, fun ν hν δ hδ S t ht x hx ↦ ?_⟩
  · obtain ⟨h1, -, hc, hcR⟩ := key ν hν δ hδ S t ht
    have hle := hconv ν δ (by linarith) _ _ hc.le hcR
    have h := h1 i
    exact ⟨fun x hx ↦ (h.decay x hx).trans hle, fun x hx ↦ (h.grow x hx).trans hle,
      fun x hx z hz hxz ↦ (h.holder x hx z hz hxz).trans hle⟩
  · obtain ⟨-, h2, hc, hcR⟩ := key ν hν δ hδ S t ht
    exact (h2 x hx).trans (hconv ν δ (by linarith) _ _ hc.le hcR)

end Fields

end Euler.BoundaryBlowup
