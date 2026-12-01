/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankNonlocal

/-!
# The bounds of the mode stream in the tails of the couplings

## Motivation

Beyond the truncation radius the nonlocal part of the operator difference on `Ŵ₂` keeps the
tails of the untruncated profile, transported by the planar velocity of the mode stream `ψ₂`.
Which bounds of `ψ₂` does the estimate of these tails need, and does `ψ₂` have them? (step 4 of
the Euler outline, the operators of `Ŵ₂` in Part I, Section 6.4.9; questions `bb-steps` and
`bb-euler`)

## The idea

The planar tail of the corrected nonlocal part is the coupling tail of the mode stream `ψ₂`
(`FiniteRankNonlocal.lean`), bounded by `exists_isComponentBounded_couplingTail_of_bounds` from
the bounds `TailStreamBounds` of the stream. For a half-plane stream whose second and third
derivatives are bounded by `N` on the open upper half-plane these bounds hold with the constant
`10 N`: `∂ₓψ` vanishes on the wall and `∂ᵧψ` on the axis, so the bounded Hessian gives
`|∂ₓψ| ≤ 2N x₁`, `|∂ᵧψ| ≤ 2N |x₀|`; the strain is the limit of `-∂ₓ∂ᵧψ` at the origin; and on
`|x| ≥ 1`, where `ψ₁ ≤ 2` is Lipschitz, the bounded third derivatives give the weighted
two-point bound. The mode vorticity is `C⁴` with uniform bounds and vanishes beyond a fixed
radius, so its stream has bounded second and third derivatives
(`IsHalfPlaneStream.exists_abs_partialDeriv_le`).

## Main results

* `IsHalfPlaneStream.tailStreamBounds_of_le`: `TailStreamBounds ψ ψ (-c_ω(ψ)) (10 N)` for a
  half-plane stream `ψ` of an odd vorticity that is `C³` on the closed upper half-plane with
  second and third derivatives bounded by `N` on the open one (all such streams).
* `SplitHistory.exists_tailStreamBounds_modeStream`: there are `A ≥ 0` and `ν₁ ≥ 1` such that
  the mode stream has the bounds `TailStreamBounds ψ₂ ψ₂ (-c_ω(ψ₂)) A` at the times of the
  bootstrap premise (all profiles with `P.Spec`, all data and budgets with the bundle, all
  cutoffs and histories; `A` and `ν₁` are chosen before `ν`, `δ`, the history and the time).
* `holderWeight_zero_of_one_le`: `0 < ψ₁ ≤ 2` and `|ψ₁(x) - ψ₁(z)| ≤ 3 |x - z|` for
  `|x|, |z| ≥ 1` (all such points).

## Relations

The structure `TailStreamBounds` is in `CouplingTailStream.lean`, and the bound of the tails
from it, `exists_isComponentBounded_couplingTail_of_bounds`, in `CouplingTail.lean`. The
derivatives of the finite-rank part are bounded by
`SplitHistory.exists_finiteRankPart_iteratedFDeriv_le` (`FiniteRankSpan.lean`), the streams are
those of `SplitHistory.IsSupportedHistory.finiteRankStreams` (`FiniteRankComparison.lean`), and
the bounds of the derivatives of a half-plane stream are
`IsHalfPlaneStream.exists_abs_partialDeriv_le`.

`SplitHistory.exists_isComponentBounded_correctedNonlocalDifference` (`FiniteRankEstimate.lean`)
uses `SplitHistory.exists_tailStreamBounds_modeStream` for the tails of the corrected nonlocal
part. `SplitHistory.exists_tailStreamBounds_modeStream` is
`IsHalfPlaneStream.tailStreamBounds_of_le` for the mode stream. No other module uses the results
of this module.

## What stays open

Nothing in this module beyond the hypotheses `P.Spec` and the bundle. The constants `A` and `ν₁`
are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.59)-(6.62), Section 6.4.9.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology

set_option linter.missingDocs true

/-! ### The weight `ψ₁` away from the origin -/

/-- `|r^{-a} - s^{-a}| ≤ a |r - s|` for `a > 0` and `r, s ≥ 1`. -/
private theorem abs_rpow_neg_sub_le {a r s : ℝ} (ha : 0 < a) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    |r ^ (-a) - s ^ (-a)| ≤ a * |r - s| := by
  have hd : ∀ t ∈ Ici (1 : ℝ), HasDerivAt (fun t : ℝ ↦ t ^ (-a)) (-a * t ^ (-a - 1)) t :=
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [show (1 : ℝ) ≤ t from ht]))
  have hb : ∀ t ∈ Ici (1 : ℝ), ‖-a * t ^ (-a - 1)‖ ≤ a := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := ht
    rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    have : t ^ (-a - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
    nlinarith
  have h := (convex_Ici (1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hd t ht).hasDerivWithinAt) hb (show s ∈ Ici (1 : ℝ) from hs)
    (show r ∈ Ici (1 : ℝ) from hr)
  simpa only [Real.norm_eq_abs] using h

/-- **The weight `ψ₁` away from the origin**: for `|x|, |z| ≥ 1`, `0 < ψ₁ ≤ 2` and
`|ψ₁(x) - ψ₁(z)| ≤ 3 |x - z|`. -/
theorem holderWeight_zero_of_one_le {x z : ℝ^2} (hx : 1 ≤ ‖x‖) (hz : 1 ≤ ‖z‖) :
    holderWeight 0 x ≤ 2 ∧ |holderWeight 0 x - holderWeight 0 z| ≤ 3 * ‖x - z‖ := by
  have e : ∀ y : ℝ^2, holderWeight 0 y = ‖y‖ ^ (-2 : ℝ) + 1 / 2 * ‖y‖ ^ (-1 : ℝ) +
      1 / 5 * ‖y‖ ^ (-(1 / 6) : ℝ) := fun y ↦ by
    simp only [holderWeight, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]
    norm_num
  have hle : ∀ y : ℝ^2, 1 ≤ ‖y‖ → ∀ a : ℝ, 0 ≤ a → ‖y‖ ^ (-a) ≤ 1 := fun y hy a ha ↦
    Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith)
  have hp : ∀ y : ℝ^2, ∀ a : ℝ, 0 ≤ ‖y‖ ^ (-a) := fun y a ↦ Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨?_, ?_⟩
  · rw [e]
    have h1 := hle x hx 2 (by norm_num)
    have h2 := hle x hx 1 (by norm_num)
    have h3 := hle x hx (1 / 6) (by norm_num)
    norm_num at h1 h2 h3 ⊢
    linarith
  · rw [e, e]
    have d1 := abs_rpow_neg_sub_le (a := 2) (by norm_num) hx hz
    have d2 := abs_rpow_neg_sub_le (a := 1) (by norm_num) hx hz
    have d3 := abs_rpow_neg_sub_le (a := 1 / 6) (by norm_num) hx hz
    have hn : |‖x‖ - ‖z‖| ≤ ‖x - z‖ := abs_norm_sub_norm_le x z
    have e' : ‖x‖ ^ (-2 : ℝ) + 1 / 2 * ‖x‖ ^ (-1 : ℝ) + 1 / 5 * ‖x‖ ^ (-(1 / 6) : ℝ) -
        (‖z‖ ^ (-2 : ℝ) + 1 / 2 * ‖z‖ ^ (-1 : ℝ) + 1 / 5 * ‖z‖ ^ (-(1 / 6) : ℝ)) =
        (‖x‖ ^ (-2 : ℝ) - ‖z‖ ^ (-2 : ℝ)) + 1 / 2 * (‖x‖ ^ (-1 : ℝ) - ‖z‖ ^ (-1 : ℝ)) +
          1 / 5 * (‖x‖ ^ (-(1 / 6) : ℝ) - ‖z‖ ^ (-(1 / 6) : ℝ)) := by ring
    rw [e']
    have t1 := abs_add_le ((‖x‖ ^ (-2 : ℝ) - ‖z‖ ^ (-2 : ℝ)) +
      1 / 2 * (‖x‖ ^ (-1 : ℝ) - ‖z‖ ^ (-1 : ℝ)))
      (1 / 5 * (‖x‖ ^ (-(1 / 6) : ℝ) - ‖z‖ ^ (-(1 / 6) : ℝ)))
    have t2 := abs_add_le (‖x‖ ^ (-2 : ℝ) - ‖z‖ ^ (-2 : ℝ))
      (1 / 2 * (‖x‖ ^ (-1 : ℝ) - ‖z‖ ^ (-1 : ℝ)))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at t1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at t2
    have := norm_nonneg (x - z)
    linarith


/-! ### The bounds of a half-plane stream with bounded second and third derivatives -/

/-- The points of the segment between two points of the open upper half-plane lie in it. -/
private theorem segment_subset_upperHalfPlane {x z : ℝ^2} (hx : 0 < x 1) (hz : 0 < z 1) :
    segment ℝ x z ⊆ upperHalfPlane := by
  rintro w ⟨a, b, ha, hb, hab, rfl⟩
  change 0 < (a • x + b • z) 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.lt_or_eq with ha' | ha'
  · nlinarith [mul_pos ha' hx, mul_nonneg hb hz.le]
  · subst ha'
    have : b = 1 := by linarith
    subst this; simpa using hz

/-- **A function vanishing at the wall with bounded gradient**: if `g` is differentiable on the
open upper half-plane with `‖Dg‖ ≤ B` there and tends to `0` at the point `(x₀, 0)` of the wall
from the half-plane, then `|g x| ≤ B x₁`. -/
private theorem abs_le_mul_of_tendsto_wall {g : ℝ^2 → ℝ} {B : ℝ}
    (hd : ∀ y ∈ upperHalfPlane, DifferentiableAt ℝ g y)
    (hD : ∀ y ∈ upperHalfPlane, ‖fderiv ℝ g y‖ ≤ B) {x : ℝ^2} (hx : 0 < x 1)
    (ht : Tendsto g (𝓝[upperHalfPlane] (x - x 1 • EuclideanSpace.single 1 1)) (𝓝 0)) :
    |g x| ≤ B * x 1 := by
  set e₁ : ℝ^2 := EuclideanSpace.single 1 1 with he₁
  set q : ℝ → ℝ^2 := fun t ↦ x - (x 1 - t) • e₁ with hq
  have hq1 : ∀ t, q t 1 = t := fun t ↦ by simp [hq, he₁]
  have hqx : ∀ t, ‖x - q t‖ = |x 1 - t| := fun t ↦ by
    simp only [hq, sub_sub_cancel, norm_smul, he₁, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs]
  have hqc : Continuous q := continuous_const.sub
    ((continuous_const.sub continuous_id).smul continuous_const)
  have hq0 : q 0 = x - x 1 • e₁ := by simp [hq]
  have hqt : Tendsto q (𝓝[>] 0) (𝓝[upperHalfPlane] (x - x 1 • e₁)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hq0]; exact (hqc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (htp : 0 < t)
      change 0 < q t 1; rw [hq1]; exact htp
  have hgq := ht.comp hqt
  have hB : ∀ t ∈ Ioo 0 (x 1), |g x - g (q t)| ≤ B * (x 1 - t) := by
    intro t ht'
    have hseg := segment_subset_upperHalfPlane (show 0 < (q t) 1 by rw [hq1]; exact ht'.1) hx
    have h := (convex_segment (q t) x).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ hd w (hseg hw)) (fun w hw ↦ hD w (hseg hw)) (left_mem_segment ℝ _ x)
      (right_mem_segment ℝ _ x)
    rw [Real.norm_eq_abs, hqx, abs_of_pos (show 0 < x 1 - t by linarith [ht'.2])] at h
    exact h
  have hlim1 : Tendsto (fun t ↦ |g x - g (q t)|) (𝓝[>] 0) (𝓝 |g x - 0|) :=
    (tendsto_const_nhds.sub hgq).abs
  have hlim2 : Tendsto (fun t : ℝ ↦ B * (x 1 - t)) (𝓝[>] 0) (𝓝 (B * (x 1 - 0))) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have h := le_of_tendsto_of_tendsto hlim1 hlim2
    (by filter_upwards [Ioo_mem_nhdsGT hx] with t ht' using hB t ht')
  simpa using h

/-- **The bounds of a half-plane stream with bounded second and third derivatives**: for a
half-plane stream `ψ` of an odd vorticity, `C³` on the closed upper half-plane with
`|D²ψ|, |D³ψ| ≤ N` on the open one, `TailStreamBounds ψ ψ (-c_ω(ψ)) (10 N)`. It is the general
form of the bounds of the mode stream. Proof: `∂ₓψ` vanishes on the wall and `∂ᵧψ` on the axis,
so the bounded Hessian bounds them by the distance to the wall and to the axis; the strain is a
limit of `-∂ₓ∂ᵧψ`; beyond the unit disc the bounded third derivatives and the Lipschitz weight
`ψ₁` give the weighted two-point bound. -/
theorem _root_.Boussinesq.BoundaryBlowup.IsHalfPlaneStream.tailStreamBounds_of_le {ω ψ : ℝ^2 → ℝ}
    {N : ℝ} (hψ : IsHalfPlaneStream ω ψ) (hω : IsTangentiallyOdd ω)
    (hψ3 : ContDiffOn ℝ 3 ψ {y | 0 ≤ y 1}) (hN : 0 ≤ N)
    (h2 : ∀ y : ℝ^2, 0 < y 1 → ∀ k l : Fin 2, |(∂[l] (∂[k] ψ)) y| ≤ N)
    (h3 : ∀ y : ℝ^2, 0 < y 1 → ∀ j k l : Fin 2, |(∂[j] (∂[l] (∂[k] ψ))) y| ≤ N) :
    TailStreamBounds ψ ψ (-streamStrain ψ) (10 * N) := by
  set H : Set (ℝ^2) := {y | 0 ≤ y 1} with hH
  have hU : UniqueDiffOn ℝ H := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have hsub : upperHalfPlane ⊆ H := fun y (hy : 0 < y 1) ↦ (le_of_lt hy : 0 ≤ y 1)
  have hn : ∀ y ∈ upperHalfPlane, H ∈ 𝓝 y := fun y hy ↦
    FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  have hc : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 2 ψ y := fun y hy ↦
    hψ.contDiffOn.contDiffAt (hn y hy)
  have d1 : ∀ y ∈ upperHalfPlane, ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] ψ) y := fun y hy k ↦
    ((hc y hy).partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD1 : ∀ y ∈ upperHalfPlane, ∀ k : Fin 2, ‖fderiv ℝ (∂[k] ψ) y‖ ≤ 2 * N := fun y hy k ↦
    (norm_fderiv_le_abs_add_abs _ y).trans (by linarith [h2 y hy k 0, h2 y hy k 1])
  -- the strain
  have hm : |mixedDerivAtOrigin ψ| ≤ N := by
    have := Boussinesq.neBot_upperHalfPlane
    have ht := PDE.tendsto_iteratedPartialDeriv isOpen_upperHalfPlane hsub hU [0, 1]
      (hψ.contDiffOn.of_le (by norm_num)) (p := 0) (by simp [hH])
    change Tendsto (∂[0] (∂[1] ψ)) _ _ at ht
    rw [mixedDerivAtOrigin, Boussinesq.BoundaryBlowup.originLimit_eq_of_tendsto ht]
    refine le_of_tendsto ht.abs ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact h2 y hy 1 0
  have hs : |streamStrain ψ| ≤ N := by rw [streamStrain, abs_neg]; exact hm
  refine
    { nonneg := by positivity
      eqOn := fun _ _ ↦ rfl
      contDiffOn := hψ.contDiffOn
      odd := hψ.odd
      streamStrain_eq := (neg_neg _).symm
      abs_coeff_le := by rw [abs_neg]; linarith
      abs_partialDeriv_zero_le := fun x hx ↦ ?_
      abs_partialDeriv_one_le := fun x hx ↦ ?_
      abs_hessian_le := fun x hx k l ↦ (h2 x hx k l).trans (by linarith)
      holder := fun k l x z hx hz hx1 hz1 ↦ ?_
      axis := fun p hp0 hp1 ↦ hψ.partialDeriv_zero_zero_eq_zero_of_axis hω hp0 hp1 }
  · -- `∂ₓψ` vanishes on the wall
    set p : ℝ^2 := x - x 1 • EuclideanSpace.single 1 1 with hp
    have hp1 : p 1 = 0 := by simp [hp]
    have hpH : p ∈ H := by change 0 ≤ p 1; rw [hp1]
    have hwall : ∀ y : ℝ^2, y 1 = 0 → ψ y = 0 := fun y hy ↦ by
      have : y = horizontalBoundaryPoint (y 0) := by
        ext i; fin_cases i
        · simp [horizontalBoundaryPoint_apply_zero]
        · simp [horizontalBoundaryPoint_apply_one, hy]
      rw [this]; exact hψ.boundary _
    have hz := PDE.partialDerivWithin_eq_zero_of_eqOn_hyperplane (c := (1 : Fin 2))
      (j := (0 : Fin 2)) (by decide) hwall hp1
      ((hψ.contDiffOn.differentiableOn (by norm_num)) p hpH)
    have ht := PDE.tendsto_iteratedPartialDeriv isOpen_upperHalfPlane hsub hU [0]
      (hψ.contDiffOn.of_le (by norm_num)) hpH
    change Tendsto (∂[0] ψ) _ (𝓝 (PDE.partialDerivWithin 0 ψ H p)) at ht
    rw [hz] at ht
    have h := abs_le_mul_of_tendsto_wall (fun y hy ↦ d1 y hy 0) (fun y hy ↦ hD1 y hy 0) hx ht
    have hx1 : 0 ≤ x 1 := le_of_lt hx
    nlinarith
  · -- `∂ᵧψ` vanishes on the axis
    set f : ℝ^2 := EuclideanSpace.single 1 (x 1) with hf
    have hf0 : f 0 = 0 := by simp [hf]
    have hf1 : f 1 = x 1 := by simp [hf]
    have hseg : segment ℝ f x ⊆ upperHalfPlane :=
      segment_subset_upperHalfPlane (by rw [hf1]; exact hx) hx
    have hfoot : (∂[1] ψ) f = 0 :=
      IsTangentiallyOdd.partialDeriv_one_eq_zero hψ.odd hf0 (by rw [hf1]; exact le_of_lt hx)
        ((hc f (hseg (left_mem_segment ℝ f x))).differentiableAt (by norm_num))
    have h := abs_le_mul_abs_of_foot (g := ∂[1] ψ) (x := x) (fun w hw ↦ d1 w (hseg hw) 1) hfoot
      (fun w hw ↦ hD1 w (hseg hw) 1)
    nlinarith [abs_nonneg (x 0)]
  · -- the weighted two-point bound away from the origin
    set m := -streamStrain ψ with hmdef
    have hm' : |m| ≤ N := by rw [hmdef, abs_neg]; exact hs
    set F : ℝ^2 → ℝ := fun y ↦ (∂[l] (∂[k] ψ)) y - m * (if k = l then 0 else 1) with hF
    have hFb : ∀ y ∈ upperHalfPlane, |F y| ≤ 2 * N := fun y hy ↦ by
      have hite : |m * (if k = l then 0 else 1)| ≤ N := by
        split_ifs <;> simp [hN, hm']
      exact (abs_sub _ _).trans (by linarith [h2 y hy k l])
    have hFl : |F x - F z| ≤ 2 * N * ‖x - z‖ := by
      have hseg := segment_subset_upperHalfPlane hz hx
      have hd2 : ∀ w ∈ segment ℝ z x, DifferentiableAt ℝ (∂[l] (∂[k] ψ)) w := fun w hw ↦
        (((hψ3.contDiffAt (hn w (hseg hw))).partialDeriv k (k := 2) (by norm_num)).partialDeriv
          l (k := 1) (by norm_num)).differentiableAt (by norm_num)
      have hdF : ∀ w ∈ segment ℝ z x, DifferentiableAt ℝ F w := fun w hw ↦
        (hd2 w hw).sub (differentiableAt_const _)
      have hDF : ∀ w ∈ segment ℝ z x, ‖fderiv ℝ F w‖ ≤ 2 * N := fun w hw ↦ by
        rw [hF, fderiv_sub_const]
        exact (norm_fderiv_le_abs_add_abs _ w).trans
          (by linarith [h3 w (hseg hw) 0 k l, h3 w (hseg hw) 1 k l])
      have h := (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le hdF hDF
        (left_mem_segment ℝ z x) (right_mem_segment ℝ z x)
      rwa [Real.norm_eq_abs] at h
    have hne : ∀ y : ℝ^2, 1 ≤ ‖y‖ → y ≠ 0 := fun y hy h0 ↦ by
      rw [h0, norm_zero] at hy; linarith
    obtain ⟨hwx, hwxz⟩ := holderWeight_zero_of_one_le hx1 hz1
    obtain ⟨hwz, -⟩ := holderWeight_zero_of_one_le hz1 hx1
    have hwx0 := (holderWeight_pos 0 (hne x hx1)).le
    have hwz0 := (holderWeight_pos 0 (hne z hz1)).le
    have hFx := hFb x hx
    have hFz := hFb z hz
    change |holderWeight 0 x * F x - holderWeight 0 z * F z| ≤ 10 * N * ‖x - z‖ ^ (1 / 2 : ℝ)
    have e : holderWeight 0 x * F x - holderWeight 0 z * F z =
        (holderWeight 0 x - holderWeight 0 z) * F x + holderWeight 0 z * (F x - F z) := by ring
    have hlin : |holderWeight 0 x * F x - holderWeight 0 z * F z| ≤ 10 * N * ‖x - z‖ := by
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hwz0]
      have h1 := mul_le_mul hwxz hFx (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul hwz hFl (abs_nonneg _) (by norm_num)
      nlinarith [norm_nonneg (x - z)]
    have hbd : |holderWeight 0 x * F x - holderWeight 0 z * F z| ≤ 8 * N := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hwx0, abs_of_nonneg hwz0]
      nlinarith [abs_nonneg (F x), abs_nonneg (F z)]
    rcases le_or_gt ‖x - z‖ 1 with h1 | h1
    · have := Real.self_le_rpow_of_le_one (norm_nonneg (x - z)) h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      nlinarith
    · have : 1 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
      nlinarith


/-! ### The mode stream -/

section ModeStream

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The bounds of the mode stream in the tails of the couplings** at the times of the bootstrap
premise: from `P.Spec` and the certificate bundle, uniformly,
`TailStreamBounds ψ₂ ψ₂ (-c_ω(ψ₂)) A`: the mode vorticity is `C⁴` with derivatives bounded on the
closed upper half-plane (`exists_finiteRankPart_iteratedFDeriv_le`), odd, and vanishes beyond the
radius `2L + 1` of the modes, so the second and third derivatives of `ψ₂` are bounded
(`IsHalfPlaneStream.exists_abs_partialDeriv_le`), and `ψ₂` is `C⁴` on the closed upper
half-plane (`IsJetStream`). With these bounds the tails of the corrected nonlocal part on `Ŵ₂`
are `K ν^{-1/32}`-bounded (`FiniteRankEstimate.lean`). -/
theorem SplitHistory.exists_tailStreamBounds_modeStream (hP : P.Spec) (C : Certificates P D B)
    {χ : ℝ → ℝ} {ν₂ : ℝ} :
    ∃ A ν₁, 0 ≤ A ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t →
        TailStreamBounds (S.modeStream t) (S.modeStream t) (-streamStrain (S.modeStream t)) A := by
  obtain ⟨K₄, ν₄, hK₄, hν₄, hreg⟩ := SplitHistory.exists_finiteRankPart_iteratedFDeriv_le
    (χ := χ) (ν₂ := ν₂) hP C (le_refl 1)
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  obtain ⟨CS, hCS, hSb⟩ := IsHalfPlaneStream.exists_abs_partialDeriv_le
    (R₀ := 2 * L + 1) (by positivity)
  refine ⟨10 * (CS * (2 * K₄)), ν₄, by positivity, (le_refl 1).trans hν₄,
    fun ν hν δ hδ S t ht ↦ ?_⟩
  have hS := ht.history.toIsSupportedHistory
  have hmode : ∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k := by
    intro s hs k
    refine (ht.nonlinear_lt s (Ico_subset_Icc_self hs) k).trans_le ?_
    have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
    have h := mul_le_mul_of_nonneg_right (C.scalar.nonlinearMode_le k) hE0
    simpa [nonlinearModeBound] using h
  obtain ⟨hC4, hbd4, -⟩ := hreg ν hν δ hδ S hS t ht.mem ht.energy_lt hmode 0
  obtain ⟨-, hψ, hψj⟩ := hS.finiteRankStreams C ht.mem
  set ω₂ := (S.finiteRankPart P D χ ν t).omega with hω₂
  have hodd : IsTangentiallyOdd ω₂ :=
    FiniteRankData.isTangentiallyOdd_duhamelSum_omega ht.mem.1 fun m τ hτ ↦
      (C.spaceTime.odd m τ hτ).1
  have hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → 2 * L + 1 < ‖x‖ → ω₂ x = 0 :=
    fun x hx hxL ↦ C.duhamelSum_component_eq_zero_of_lt_norm ht.mem.1 0 hx hxL
  have hb2 : ∀ k ≤ 2, ∀ x : ℝ^2, 0 ≤ x 1 → ‖iteratedFDeriv ℝ k ω₂ x‖ ≤ K₄ :=
    fun k hk x hx ↦ hbd4 k (by omega) x hx
  have hSch := hSb hψ (hC4.of_le (by norm_num)) hodd hsupp
    (fun z hz ↦ by
      have := hb2 0 (by norm_num) z hz
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      linarith)
    (fun z hz ↦ by
      have := hb2 1 (by norm_num) z hz
      rw [norm_iteratedFDeriv_one] at this
      linarith)
    (fun z w hz hw ↦ norm_fderiv_sub_le_of_iteratedFDeriv_le (hC4.of_le (by norm_num)) hb2 hz hw)
  exact hψ.tailStreamBounds_of_le hodd (hψj.contDiffOn.of_le (by norm_num)) (by positivity)
    (fun y hy ↦ (hSch y hy).1) (fun y hy ↦ (hSch y hy).2)

end ModeStream

end Euler.BoundaryBlowup
