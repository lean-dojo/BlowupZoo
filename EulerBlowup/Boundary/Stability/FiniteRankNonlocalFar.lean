/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankNonlocalNear
public import EulerBlowup.Boundary.Stability.FiniteRankLocalFar
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import EulerBlowup.Boundary.Stability.ResidualFar

/-!
# The transport of the truncated profile by a velocity difference away from the origin

## Motivation

The nonlocal part of the operator difference on `Ŵ₂` transports the truncated profile by the
difference of the 3D velocity and the planar velocity of `Ŵ₂`. This difference is small, but the
weights of the energy grow at infinity and are singular on the axis. Why is the transport small
in the norms of the energy away from the origin? (step 4 of the Euler outline, the operators of
`Ŵ₂` in Part I, Section 6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

For two velocity fields `u`, `w` that are `ε`-close on the quadrant inside `|x| ≤ 2ν + 1` in the
one-point and the two-point forms (`IsVelocityPairComparison`), a rate `d` and jets `jₖ` with
`|d|, |jₖ| ≤ ε`, the transport of the truncated profile `Q = (ω̄₀, θ̄₀)` by `v = u - w`
(`profileTransportDifference`)
`(-v·∇ω̄₀ + d ω̄₀ - j₀ F₀, -∂ₓ(v·∇θ̄₀) + 2d ∂ₓθ̄₀ - j₁ F₁, -∂ᵧ(v·∇θ̄₀) + 2d ∂ᵧθ̄₀ - j₂ F₂)` has far
part `(1 - ζ) Tᵢ`, `ζ = radialCutoff (1/2)`, bounded by `K ε` in every `Xᵢ`: the profile factors
decay and vanish beyond `2ν` (`exists_hasPointBounds_truncatedProfile`), and the far criteria
`isComponentBounded_far_smoothTerm` and `isComponentBounded_far_roughTerm` apply term by term.
Where a criterion needs a factor that vanishes on the vertical axis, it is a component of `v`,
or `∂ₓv₁`, which vanishes at the foot `(0, x₁)` and is Hölder, so that
`|∂ₓ(u - w)₁| ≤ 5 ε x₀^{1/2} ⟨x⟩^{1/6}`.

The corrected nonlocal part of the finite-rank comparison is of this form with `u = u(φ₂)`,
`w = ∇^⊥ψ₂`, the strain difference `d = s` and `jₖ = s D²ₖW̄(0)`, plus its planar tail.

## Main results

* `IsVelocityPairComparison ν ε u w` (a structure): the comparisons of two velocity fields on
  the quadrant inside `|x| ≤ 2ν + 1`, with `IsVelocityPairComparison.mono` in the error and the
  point bounds `IsVelocityPairComparison.hasPointBounds_velocity` of `u - w`.
* `IsVelocityPairComparison.abs_le_of_foot`: the axis bound of `∂ₓ(u - w)₁` (all pairs with the
  comparisons, all points of the quadrant inside `|x| ≤ 2ν + 1`).
* `profileTransportDifference` (definition): the transport of the truncated profile by a
  velocity difference, with a rate and jets.
* `exists_isComponentBounded_profileTransportFar`: there is `K ≥ 0`, depending only on the
  profile and the cutoff, such that for `ν ≥ 16`, every pair with the comparisons and
  `|d|, |jₖ| ≤ ε`, the far part of every component is `K ε`-bounded in `Xᵢ` (all profiles with
  `P.Spec`, all truncation cutoffs, all such fields); the three components are
  `exists_isComponentBounded_profileTransportFar_omega`, `..._eta` and `..._xi`.
* `SplitHistory.exists_isVelocityPairComparison_finiteRankPart`: at the times of the bootstrap
  premise the pair `u(φ₂)`, `∇^⊥ψ₂` has the comparisons with the error `K δ` (all profiles with
  `P.Spec`, all data and budgets with the bundle and the vorticity budgets of the modes; `K` and
  the threshold are chosen before `ν`, `δ`, the history and the time).

## Relations

The two far criteria and the far cutoff are in `ResidualFarCriteria.lean`; the point bounds of
the truncated profile and of the ranges of the nonlinear modes in `ResidualFarTerms.lean`; the
constant `farTermsConstant` in `FiniteRankLocalFar.lean`. The comparison of the two velocities
of `Ŵ₂` is `SplitHistory.exists_finiteRankVelocityComparison` (`FiniteRankNonlocalVelocity.lean`)
and the streams are those of `SplitHistory.IsSupportedHistory.finiteRankStreams`
(`FiniteRankComparison.lean`).

`SplitHistory.exists_isComponentBounded_correctedNonlocalDifference` (`FiniteRankEstimate.lean`)
uses `exists_isComponentBounded_profileTransportFar` and
`SplitHistory.exists_isVelocityPairComparison_finiteRankPart` for the far part of the corrected
nonlocal part. `FiniteRankNonlocal.lean` writes the corrected nonlocal part with
`profileTransportDifference`.

## What stays open

The comparisons of the two velocity fields are the hypothesis `IsVelocityPairComparison` of the
far bound; for the finite-rank part they are proved here from the vorticity budgets of the modes
(`ModeVorticityCertificates`), `P.Spec` and the bundle. The constants are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Sections 6.4.5 and 6.4.9.
-/

@[expose] public noncomputable section

open PDE (norm_fderiv_le_sum_norm_partialDeriv)

open PDE (partialDeriv_sub)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open SobolevSpace.Approximation (radialCutoff)
open scoped Topology

set_option linter.missingDocs true

/-! ### The comparisons of two velocity fields -/

/-- **The comparisons of two velocity fields** `u`, `w` with the error `ε` on the quadrant inside
`|x| ≤ 2ν + 1`: the components are `C¹` there, the one-point and the two-point comparisons of
`IsVelocityClose` and `IsVelocityHolderClose` hold, and `∂ₓ(u - w)₁` vanishes on the vertical
axis. -/
structure IsVelocityPairComparison (ν ε : ℝ) (u w : ℝ^2 → ℝ^2) : Prop where
  /-- The error is nonnegative. -/
  error_nonneg : 0 ≤ ε
  /-- The components are `C¹` on the open upper half-plane inside `|x| ≤ 2ν + 1`. -/
  regular : ∀ y ∈ upperHalfPlane, ‖y‖ ≤ 2 * ν + 1 → ∀ j : Fin 2,
    ContDiffAt ℝ 1 (fun z ↦ u z j) y ∧ ContDiffAt ℝ 1 (fun z ↦ w z j) y
  /-- The one-point comparison. -/
  close : ∀ x ∈ quadrant, ‖x‖ ≤ 2 * ν + 1 → IsVelocityClose u w ε x
  /-- The two-point comparisons. -/
  holder : ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 2 * ν + 1 → ‖z‖ ≤ 2 * ν + 1 →
    IsVelocityHolderClose u w ε x z
  /-- `∂ₓ(u - w)₁` vanishes on the vertical axis. -/
  axis : ∀ p : ℝ^2, p 0 = 0 → 0 < p 1 → ‖p‖ ≤ 2 * ν + 1 →
    (∂[0] fun z ↦ u z 1) p - (∂[0] fun z ↦ w z 1) p = 0

namespace IsVelocityPairComparison

variable {ν ε : ℝ} {u w : ℝ^2 → ℝ^2}

/-- The comparisons are monotone in the error. -/
theorem mono (h : IsVelocityPairComparison ν ε u w) {ε' : ℝ} (hε : ε ≤ ε') :
    IsVelocityPairComparison ν ε' u w :=
  ⟨h.error_nonneg.trans hε, h.regular,
    fun x hx hxR ↦ (h.close x hx hxR).mono hε hx.1.le hx.2.le,
    fun x hx z hz hxR hzR ↦ (h.holder x hx z hz hxR hzR).mono hε, h.axis⟩

/-- **Point bounds of the velocity difference** `u - w` on the quadrant inside `|x| ≤ 2ν + 1`:
`(2 ε ⟨x⟩, 2 ε)`, and `|uₖ - wₖ| ≤ ε xₖ`. -/
theorem hasPointBounds_velocity (h : IsVelocityPairComparison ν ε u w) {x : ℝ^2}
    (hx : x ∈ quadrant) (hxR : ‖x‖ ≤ 2 * ν + 1) (k : Fin 2) :
    PDE.HasPointBounds (fun y ↦ u y k - w y k) x
        (2 * ε * (1 + ‖x‖) ^ (1 : ℝ)) (2 * ε * (1 + ‖x‖) ^ ((1 : ℝ) - 1)) ∧
      |u x k - w x k| ≤ ε * x k := by
  have hcl := h.close x hx hxR
  have hε := h.error_nonneg
  obtain ⟨hu, hw⟩ := h.regular x hx.2 hxR k
  have hval : |u x k - w x k| ≤ ε * x k := by
    fin_cases k
    · exact hcl.horizontal
    · exact hcl.vertical
  have hxk : x k ≤ 1 + ‖x‖ := (le_abs_self _).trans ((abs_apply_le_norm x k).trans (by linarith))
  refine ⟨⟨(hu.differentiableAt one_ne_zero).sub (hw.differentiableAt one_ne_zero), ?_, ?_⟩,
    hval⟩
  · rw [Real.rpow_one]
    calc _ ≤ ε * x k := hval
      _ ≤ ε * (1 + ‖x‖) := mul_le_mul_of_nonneg_left hxk hε
      _ ≤ 2 * ε * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
  · rw [sub_self, Real.rpow_zero, mul_one]
    refine (norm_fderiv_le_sum_norm_partialDeriv _ x).trans ?_
    rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [partialDeriv_sub (hu.differentiableAt one_ne_zero) (hw.differentiableAt one_ne_zero),
      partialDeriv_sub (hu.differentiableAt one_ne_zero) (hw.differentiableAt one_ne_zero)]
    linarith [hcl.partialDeriv 0 k, hcl.partialDeriv 1 k]

/-- **The axis bound of `∂ₓ(u - w)₁`**: on the quadrant inside `|x| ≤ 2ν + 1`,
`|∂ₓ(u - w)₁(x)| ≤ 5 ε x₀^{1/2} ⟨x⟩^{1/6}`. It vanishes at the foot `(0, x₁)`; the near
two-point comparison (for `|x| ≤ 2`), the far one with `ψ₁ ≥ |x|^{-1/6}/5` (for `x₁ ≥ 1`) and the
pointwise one with `x₀ ≥ 1` (otherwise) give the bound, passing to the foot along `(s, x₁)`,
`s → 0⁺`. -/
theorem abs_le_of_foot (h : IsVelocityPairComparison ν ε u w) {x : ℝ^2} (hx : x ∈ quadrant)
    (hxR : ‖x‖ ≤ 2 * ν + 1) :
    |(∂[0] fun y ↦ u y 1) x - (∂[0] fun y ↦ w y 1) x| ≤
      5 * ε * x 0 ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (1 / 6 : ℝ) := by
  set D : ℝ^2 → ℝ := fun y ↦ (∂[0] fun z ↦ u z 1) y - (∂[0] fun z ↦ w z 1) y with hD
  change |D x| ≤ _
  have hε := h.error_nonneg
  have hx0 : 0 < x 0 := hx.1
  have hx1 : 0 < x 1 := hx.2
  have ht1 := (show (1 : ℝ) ≤ 1 + ‖x‖ by linarith [norm_nonneg x])
  have hs0 : 0 ≤ x 0 ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  have ht6 : 1 ≤ (1 + ‖x‖) ^ (1 / 6 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
  set p : ℝ^2 := EuclideanSpace.single 1 (x 1) with hpdef
  have hp0 : p 0 = 0 := by simp [hpdef]
  have hp1 : p 1 = x 1 := by simp [hpdef]
  have hpH : p ∈ upperHalfPlane := by change 0 < p 1; rw [hp1]; exact hx1
  have hpn : ‖p‖ ≤ ‖x‖ := by
    rw [hpdef, PiLp.norm_single, Real.norm_eq_abs]; exact abs_apply_le_norm x 1
  have hDcont : ContinuousAt D p := by
    obtain ⟨hu, hw⟩ := h.regular p hpH (hpn.trans hxR) 1
    exact (hu.partialDeriv (k := 0) 0 (by norm_num)).continuousAt.sub
      (hw.partialDeriv (k := 0) 0 (by norm_num)).continuousAt
  have hDp : D p = 0 := h.axis p hp0 hpH (hpn.trans hxR)
  -- the horizontal path to the foot
  set z : ℝ → ℝ^2 := fun s ↦ x - (x 0 - s) • EuclideanSpace.single 0 1 with hzdef
  have hz0 : ∀ s, z s 0 = s := fun s ↦ by simp [hzdef]
  have hz1 : ∀ s, z s 1 = x 1 := fun s ↦ by simp [hzdef]
  have hzp : z 0 = p := by
    ext i; fin_cases i <;> simp [hzdef, hpdef]
  have hzc : Continuous z := continuous_const.sub
    ((continuous_const.sub continuous_id).smul continuous_const)
  have hzt : Tendsto z (𝓝[>] 0) (𝓝 p) := by
    rw [← hzp]; exact (hzc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (x 0) := Ioo_mem_nhdsGT hx0
  have hzq : ∀ s ∈ Ioo 0 (x 0), z s ∈ quadrant := fun s hs ↦
    ⟨by rw [hz0]; exact hs.1, by rw [hz1]; exact hx1⟩
  have hzn : ∀ s ∈ Ioo 0 (x 0), ‖z s‖ ≤ ‖x‖ := by
    intro s hs
    have e1 := EuclideanSpace.norm_sq_fin_two (z s)
    have e2 := EuclideanSpace.norm_sq_fin_two x
    rw [hz0, hz1] at e1
    have : ‖z s‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [e1, e2]; nlinarith [hs.1, hs.2]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this
  have hzn1 : ∀ s, x 1 ≤ ‖z s‖ := fun s ↦ by
    rw [← hz1 s]; exact (le_abs_self _).trans (abs_apply_le_norm _ 1)
  have hdist : ∀ s ∈ Ioo 0 (x 0), ‖x - z s‖ = x 0 - s := by
    intro s hs
    have e : x - z s = (x 0 - s) • EuclideanSpace.single 0 (1 : ℝ) := by simp [hzdef]
    rw [e, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith [hs.2])]
  have hroot : Tendsto (fun s : ℝ ↦ (x 0 - s) ^ (1 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (x 0 ^ (1 / 2 : ℝ))) := by
    have hc : ContinuousAt (fun s : ℝ ↦ (x 0 - s) ^ (1 / 2 : ℝ)) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by norm_num))
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have hcl := h.close x hx hxR
  by_cases h2 : ‖x‖ ≤ 2
  · -- the near form
    have hlim : Tendsto (fun s ↦ |D x - D (z s)|) (𝓝[>] 0) (𝓝 |D x - D p|) :=
      (tendsto_const_nhds.sub ((hDcont.tendsto).comp hzt)).abs
    have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), |D x - D (z s)| ≤ ε * (x 0 - s) ^ (1 / 2 : ℝ) := by
      filter_upwards [hev] with s hs
      have hn := (h.holder x hx (z s) (hzq s hs) hxR ((hzn s hs).trans hxR)).near h2
        ((hzn s hs).trans h2) 0 1
      rw [hdist s hs] at hn
      exact hn
    have h3 := le_of_tendsto_of_tendsto hlim (hroot.const_mul ε) hle
    rw [hDp, sub_zero] at h3
    nlinarith [mul_nonneg (mul_nonneg hε hs0) (by linarith : (0 : ℝ) ≤ (1 + ‖x‖) ^ (1 / 6 : ℝ) - 1)]
  push Not at h2
  by_cases h1 : 1 ≤ x 1
  · -- the far form
    have hψc : ContinuousAt (holderWeight 0) p :=
      (holderWeight_bounds 0 (fun h0 ↦ by
        have := congrArg (fun v : ℝ^2 ↦ v 1) h0; simp [hp1] at this; linarith)).1.continuousAt
    have hlim : Tendsto (fun s ↦ |holderWeight 0 x * D x - holderWeight 0 (z s) * D (z s)|)
        (𝓝[>] 0) (𝓝 |holderWeight 0 x * D x - holderWeight 0 p * D p|) :=
      (tendsto_const_nhds.sub (((hψc.tendsto).comp hzt).mul ((hDcont.tendsto).comp hzt))).abs
    have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        |holderWeight 0 x * D x - holderWeight 0 (z s) * D (z s)| ≤
          ε * (x 0 - s) ^ (1 / 2 : ℝ) := by
      filter_upwards [hev] with s hs
      have hn := (h.holder x hx (z s) (hzq s hs) hxR ((hzn s hs).trans hxR)).far
        (by linarith) (h1.trans (hzn1 s)) 0 1
      rw [hdist s hs] at hn
      exact hn
    have h3 := le_of_tendsto_of_tendsto hlim (hroot.const_mul ε) hle
    rw [hDp, mul_zero, sub_zero, abs_mul] at h3
    have hne : x ≠ 0 := fun h0 ↦ by rw [h0] at hx0; simp at hx0
    have hψpos := holderWeight_pos 0 hne
    have hψlow := rpow_le_holderWeight_zero x
    have hr0 : 0 < ‖x‖ := norm_pos_iff.2 hne
    have hrr : ‖x‖ ^ (1 / 6 : ℝ) * ‖x‖ ^ (-(1 / 6) : ℝ) = 1 := by
      rw [← Real.rpow_add hr0]; norm_num
    have hrt : ‖x‖ ^ (1 / 6 : ℝ) ≤ (1 + ‖x‖) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num)
    rw [abs_of_pos hψpos] at h3
    have hkey : |D x| * (‖x‖ ^ (-(1 / 6) : ℝ) / 5) ≤ ε * x 0 ^ (1 / 2 : ℝ) := by
      calc |D x| * (‖x‖ ^ (-(1 / 6) : ℝ) / 5) ≤ |D x| * holderWeight 0 x :=
            mul_le_mul_of_nonneg_left hψlow (abs_nonneg _)
        _ = holderWeight 0 x * |D x| := mul_comm _ _
        _ ≤ ε * x 0 ^ (1 / 2 : ℝ) := h3
    have hpow : 0 ≤ ‖x‖ ^ (1 / 6 : ℝ) := Real.rpow_nonneg hr0.le _
    calc |D x| = |D x| * (‖x‖ ^ (-(1 / 6) : ℝ) / 5) * (5 * ‖x‖ ^ (1 / 6 : ℝ)) := by
          rw [show |D x| * (‖x‖ ^ (-(1 / 6) : ℝ) / 5) * (5 * ‖x‖ ^ (1 / 6 : ℝ)) =
            |D x| * (‖x‖ ^ (1 / 6 : ℝ) * ‖x‖ ^ (-(1 / 6) : ℝ)) by ring, hrr, mul_one]
      _ ≤ ε * x 0 ^ (1 / 2 : ℝ) * (5 * ‖x‖ ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_right hkey (by positivity)
      _ ≤ ε * x 0 ^ (1 / 2 : ℝ) * (5 * (1 + ‖x‖) ^ (1 / 6 : ℝ)) := by gcongr
      _ = 5 * ε * x 0 ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (1 / 6 : ℝ) := by ring
  · -- far from the axis: `x₀ ≥ 1`
    push Not at h1
    have hsq := EuclideanSpace.norm_sq_fin_two x
    have hx0' : 1 ≤ x 0 := by nlinarith
    have hs1 : 1 ≤ x 0 ^ (1 / 2 : ℝ) := Real.one_le_rpow hx0' (by norm_num)
    have hDx : |D x| ≤ ε := hcl.partialDeriv 0 1
    nlinarith [mul_le_mul hs1 ht6 zero_le_one hs0]

end IsVelocityPairComparison

/-! ### The transport of the truncated profile by a velocity difference -/

section Transport

variable (P : FrozenProfile) (χ : ℝ → ℝ) (ν : ℝ) (u w : ℝ^2 → ℝ^2) (d : ℝ) (j : Fin 3 → ℝ)

/-- **The transport of the truncated profile `Q = (ω̄₀, θ̄₀)` by a velocity difference** `v = u - w`
with the rate `d` and the jets `jₖ`, the derivatives of the products expanded:
`(-v·∇ω̄₀ + d ω̄₀ - j₀ F₀, -∂ₓ(v·∇θ̄₀) + 2d ∂ₓθ̄₀ - j₁ F₁, -∂ᵧ(v·∇θ̄₀) + 2d ∂ᵧθ̄₀ - j₂ F₂)`. -/
def profileTransportDifference : Fin 3 → ℝ^2 → ℝ :=
  ![fun x ↦ -((u x 0 - w x 0) * (∂[0] (truncatedProfile P χ ν).1) x +
        (u x 1 - w x 1) * (∂[1] (truncatedProfile P χ ν).1) x) +
      d * (truncatedProfile P χ ν).1 x - j 0 * (nonlinearRange 0).component 0 x,
    fun x ↦ -(((∂[0] fun y ↦ u y 0) x - (∂[0] fun y ↦ w y 0) x) *
          (∂[0] (truncatedProfile P χ ν).2) x +
        (u x 0 - w x 0) * (∂[0] (∂[0] (truncatedProfile P χ ν).2)) x +
        ((∂[0] fun y ↦ u y 1) x - (∂[0] fun y ↦ w y 1) x) * (∂[1] (truncatedProfile P χ ν).2) x +
        (u x 1 - w x 1) * (∂[0] (∂[1] (truncatedProfile P χ ν).2)) x) +
      2 * d * (∂[0] (truncatedProfile P χ ν).2) x - j 1 * (nonlinearRange 1).component 1 x,
    fun x ↦ -(((∂[1] fun y ↦ u y 0) x - (∂[1] fun y ↦ w y 0) x) *
          (∂[0] (truncatedProfile P χ ν).2) x +
        (u x 0 - w x 0) * (∂[1] (∂[0] (truncatedProfile P χ ν).2)) x +
        ((∂[1] fun y ↦ u y 1) x - (∂[1] fun y ↦ w y 1) x) * (∂[1] (truncatedProfile P χ ν).2) x +
        (u x 1 - w x 1) * (∂[1] (∂[1] (truncatedProfile P χ ν).2)) x) +
      2 * d * (∂[1] (truncatedProfile P χ ν).2) x - j 2 * (nonlinearRange 2).component 2 x]

end Transport

section TransportFar

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- The constants of the far part of the transport: the far cutoff `B`, the profile `C`, the
ranges `C_F` and the gap weights `Gm`. -/
private theorem exists_transportFarConstants (hP : P.Spec) (hχ : IsTruncationCutoff χ) :
    ∃ B C CF Gm : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ CF ∧ 0 ≤ Gm ∧
      (∀ x : ℝ^2, PDE.HasPointBounds (fun y ↦ 1 - radialCutoff (1 / 2) y) x 1
        (B * (1 + ‖x‖) ^ (-1 : ℝ))) ∧
      (∀ x : ℝ^2, ‖x‖ < 1 / 2 → (fun y ↦ 1 - radialCutoff (1 / 2) y) =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (∀ ν, 1 ≤ ν → ∀ x ∈ upperHalfPlane,
        PDE.HasPointBounds (truncatedProfile P χ ν).1 x (C * (1 + ‖x‖) ^ (-(1 / 3) : ℝ))
            (C * (1 + ‖x‖) ^ (-(4 / 3) : ℝ)) ∧
        (∀ i : Fin 2, PDE.HasPointBounds (∂[i] (truncatedProfile P χ ν).1) x
            (C * (1 + ‖x‖) ^ (-(4 / 3) : ℝ)) (C * (1 + ‖x‖) ^ (-(7 / 3) : ℝ))) ∧
        (∀ i : Fin 2, PDE.HasPointBounds (∂[i] (truncatedProfile P χ ν).2) x
            (C * (1 + ‖x‖) ^ (-(2 / 3) : ℝ)) (C * (1 + ‖x‖) ^ (-(5 / 3) : ℝ))) ∧
        ∀ i j : Fin 2, PDE.HasPointBounds (∂[j] (∂[i] (truncatedProfile P χ ν).2)) x
            (C * (1 + ‖x‖) ^ (-(5 / 3) : ℝ)) (C * (1 + ‖x‖) ^ (-(8 / 3) : ℝ))) ∧
      (∀ k : Fin 3,
        (∀ x : ℝ^2, PDE.HasPointBounds ((nonlinearRange k).component k) x
          (CF * (1 + ‖x‖) ^ (-(2 / 3) : ℝ)) (CF * (1 + ‖x‖) ^ (-(5 / 3) : ℝ))) ∧
        (∀ x : ℝ^2, 15 < ‖x‖ → (nonlinearRange k).component k =ᶠ[𝓝 x] fun _ ↦ 0) ∧
        ∀ p : ℝ^2, p 0 = 0 → (nonlinearRange k).component k p = 0) ∧
      ∀ i : Fin 3, holderGapBound i ≤ Gm := by
  obtain ⟨B, hB, hη, hη0⟩ := exists_hasPointBounds_one_sub_radialCutoff
  obtain ⟨C, hC, hQ⟩ := exists_hasPointBounds_truncatedProfile hP hχ
  obtain ⟨CF, hCF, hF⟩ := exists_hasPointBounds_nonlinearRange
  have hG := holderGapBound_nonneg
  refine ⟨B, C, CF, holderGapBound 0 + holderGapBound 1 + holderGapBound 2, hB, hC, hCF,
    by linarith [hG 0, hG 1, hG 2], hη, hη0, hQ, hF, fun i ↦ ?_⟩
  fin_cases i <;> simp <;> linarith [hG 0, hG 1, hG 2]

/-- **The vorticity component of the far part of the transport**: `K ε`-bounded in `X₁` for
`ν ≥ 16` under the comparisons `IsVelocityPairComparison ν ε u w`, `|d|, |j₀| ≤ ε`. -/
theorem exists_isComponentBounded_profileTransportFar_omega (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν ε d : ℝ⦄ ⦃u w : ℝ^2 → ℝ^2⦄ ⦃j : Fin 3 → ℝ⦄, 16 ≤ ν →
      IsVelocityPairComparison ν ε u w → |d| ≤ ε → (∀ k, |j k| ≤ ε) →
      IsComponentBounded ν 0 (fun x ↦ (1 - radialCutoff (1 / 2) x) *
        profileTransportDifference P χ ν u w d j 0 x) (K * ε) := by
  obtain ⟨B, C, CF, Gm, hB, hC, hCF, hGm, hη, hη0, hQ, hF, hGi⟩ :=
    exists_transportFarConstants hP hχ
  set T := farTermsConstant Gm B (C + CF) 0 with hT
  have hT0 : 0 ≤ T := by rw [hT]; unfold farTermsConstant; positivity
  refine ⟨4 * T, by positivity, fun ν ε d u w j hν h hd hj ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 ≤ ν := by linarith
  have hν2 : 2 ≤ ν := by linarith
  have hε := h.error_nonneg
  have hTε : 0 ≤ T * ε := mul_nonneg hT0 hε
  have hGp : 0 ≤ C + CF := by positivity
  have hQ' := hQ ν hν1
  have hsupp := truncatedProfile_derivatives_eq_zero (P := P) hχ hν0
  have hax := fun {x : ℝ^2} (hx : x ∈ quadrant) ↦
    truncatedProfile_axis hP hχ hν0 (foot_mem hx).1 (foot_mem hx).2.1
  have hpa : ∀ a : ℝ, a ≤ -(1 / 7) → a ≤ -envelopeExponent 0 := fun a ha ↦ by
    norm_num [envelopeExponent]; linarith
  have hεle : 2 * ε ≤ 256 * (1 + 0) * ε := by nlinarith
  -- the four terms
  have hA1 := isComponentBounded_far_smoothTerm (ν := ν) hν2 0 hB hη hη0
    (v := fun y ↦ u y 0 - w y 0) (g := ∂[0] (truncatedProfile P χ ν).1) (V₀ := 2 * ε) (G := C)
    (p := 1) (a := -(4 / 3)) (R := 2 * ν) (by positivity) hC (by norm_num) (by norm_num)
    (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hx hxR 0).1)
    (fun x hx ↦ ((hQ' x hx).2.1 0).mono le_rfl (by norm_num)) (fun x hx ↦ (hsupp x hx).2.1 0)
    (fun x hx _ _ hxR ↦ Or.inl (by
      have := (h.hasPointBounds_velocity hx (by linarith) 0).2
      rw [sub_self, Real.rpow_zero, mul_one]; nlinarith [hx.1]))
  have hA2 := isComponentBounded_far_smoothTerm (ν := ν) hν2 0 hB hη hη0
    (v := fun y ↦ u y 1 - w y 1) (g := ∂[1] (truncatedProfile P χ ν).1) (V₀ := 2 * ε) (G := C)
    (p := 1) (a := -(4 / 3)) (R := 2 * ν) (by positivity) hC (by norm_num) (by norm_num)
    (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hx hxR 1).1)
    (fun x hx ↦ ((hQ' x hx).2.1 1).mono le_rfl (by norm_num)) (fun x hx ↦ (hsupp x hx).2.1 1)
    (fun x hx _ _ _ ↦ Or.inr (hax hx).2.1)
  have hA3 := isComponentBounded_far_smoothTerm (ν := ν) hν2 0 hB hη hη0
    (v := fun _ ↦ 1) (g := (truncatedProfile P χ ν).1) (V₀ := 1) (G := C) (p := 0)
    (a := -(1 / 3)) (R := 2 * ν) zero_le_one hC le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x _ _ ↦ hasPointBounds_one x) (fun x hx ↦ (hQ' x hx).1.mono le_rfl (by norm_num))
    (fun x hx ↦ (hsupp x hx).1) (fun x hx _ _ _ ↦ Or.inr (hax hx).1)
  have hA4 := isComponentBounded_far_smoothTerm (ν := ν) hν2 0 hB hη hη0
    (v := fun _ ↦ 1) (g := (nonlinearRange 0).component 0) (V₀ := 1) (G := CF) (p := 0)
    (a := -(2 / 3)) (R := 2 * ν) zero_le_one hCF le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x _ _ ↦ hasPointBounds_one x) (fun x _ ↦ ((hF 0).1 x).mono le_rfl (by norm_num))
    (fun x hx ↦ (hF 0).2.1 x (by linarith))
    (fun x hx _ _ _ ↦ Or.inr ((hF 0).2.2 _ (foot_mem hx).1))
  -- the constants
  have hdε : |d| ≤ 256 * (1 + 0) * ε := hd.trans (by nlinarith)
  have hjε : |j 0| ≤ 256 * (1 + 0) * ε := (hj 0).trans (by nlinarith)
  have sm := fun {g V G : ℝ} ↦ smooth_le_farTermsConstant (Gm := Gm) (B := B) (Gp := C + CF)
    (M := 0) (g := g) (V := V) (G := G) (ε := ε) hB hGm le_rfl hε
  have k1 := hA1.mono (sm (hGi 0) (by positivity) hεle hC
    (by linarith))
  have k2 := hA2.mono (sm (hGi 0) (by positivity) hεle hC
    (by linarith))
  have k3 : IsComponentBounded ν 0 _ (T * ε) := (hA3.const_mul d).mono (by
    rw [show |d| * ((48 + 576 * holderGapBound 0) * (8 * (2 + B) * 1 * C)) =
      (48 + 576 * holderGapBound 0) * (8 * (2 + B) * |d| * C) by ring]
    exact sm (hGi 0) (abs_nonneg _) hdε hC (by linarith))
  have k4 : IsComponentBounded ν 0 _ (T * ε) := (hA4.const_mul (j 0)).mono (by
    rw [show |j 0| * ((48 + 576 * holderGapBound 0) * (8 * (2 + B) * 1 * CF)) =
      (48 + 576 * holderGapBound 0) * (8 * (2 + B) * |j 0| * CF) by ring]
    exact sm (hGi 0) (abs_nonneg _) hjε hCF
      (by linarith))
  have hsum := ((k1.add k2).neg.add k3).sub k4
  refine (hsum.congr fun x _ ↦ ?_).mono (by linarith)
  simp only [profileTransportDifference, Matrix.cons_val_zero]
  ring

/-- **The `η` component of the far part of the transport**: `K ε`-bounded in `X₂` for `ν ≥ 16`
under the comparisons `IsVelocityPairComparison ν ε u w`, `|d|, |j₁| ≤ ε`. -/
theorem exists_isComponentBounded_profileTransportFar_eta (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν ε d : ℝ⦄ ⦃u w : ℝ^2 → ℝ^2⦄ ⦃j : Fin 3 → ℝ⦄, 16 ≤ ν →
      IsVelocityPairComparison ν ε u w → |d| ≤ ε → (∀ k, |j k| ≤ ε) →
      IsComponentBounded ν 1 (fun x ↦ (1 - radialCutoff (1 / 2) x) *
        profileTransportDifference P χ ν u w d j 1 x) (K * ε) := by
  obtain ⟨B, C, CF, Gm, hB, hC, hCF, hGm, hη, hη0, hQ, hF, hGi⟩ :=
    exists_transportFarConstants hP hχ
  set T := farTermsConstant Gm B (C + CF) 0 with hT
  have hT0 : 0 ≤ T := by rw [hT]; unfold farTermsConstant; positivity
  refine ⟨10 * T, by positivity, fun ν ε d u w j hν h hd hj ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 ≤ ν := by linarith
  have hν2 : 2 ≤ ν := by linarith
  have hε := h.error_nonneg
  have hTε : 0 ≤ T * ε := mul_nonneg hT0 hε
  have hQ' := hQ ν hν1
  have hsupp := truncatedProfile_derivatives_eq_zero (P := P) hχ hν0
  have hax := fun {x : ℝ^2} (hx : x ∈ quadrant) ↦
    truncatedProfile_axis hP hχ hν0 (foot_mem hx).1 (foot_mem hx).2.1
  have hεle : 2 * ε ≤ 256 * (1 + 0) * ε := by nlinarith
  have h5 : ε ≤ 5 * ε := by linarith
  have sm := fun {g V G : ℝ} ↦ smooth_le_farTermsConstant (Gm := Gm) (B := B) (Gp := C + CF)
    (M := 0) (g := g) (V := V) (G := G) (ε := ε) hB hGm le_rfl hε
  have ro := fun {g G e : ℝ} (he : 0 ≤ e) ↦ rough_le_farTermsConstant (Gm := Gm) (B := B)
    (Gp := C + CF) (M := 0) (g := g) (G := G) (ε := e) hB hGm le_rfl he
  have hD : ∀ k l : Fin 2, ∀ x ∈ quadrant, ‖x‖ ≤ 2 * ν + 1 →
      |(∂[k] fun z ↦ u z l) x - (∂[k] fun z ↦ w z l) x| ≤ ε :=
    fun k l x hx hxR ↦ (h.close x hx hxR).partialDeriv k l
  have hfar : ∀ k l : Fin 2, ∀ x ∈ quadrant, ∀ z ∈ quadrant, 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
      ‖x‖ ≤ 2 * ν + 1 → ‖z‖ ≤ 2 * ν + 1 →
      |holderWeight 0 x * ((∂[k] fun y ↦ u y l) x - (∂[k] fun y ↦ w y l) x) -
        holderWeight 0 z * ((∂[k] fun y ↦ u y l) z - (∂[k] fun y ↦ w y l) z)| ≤
        ε * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    fun k l x hx z hz hx1 hz1 hxR hzR ↦ (h.holder x hx z hz hxR hzR).far hx1 hz1 k l
  have hnear : ∀ k l : Fin 2, ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 2 → ‖z‖ ≤ 2 →
      |((∂[k] fun y ↦ u y l) x - (∂[k] fun y ↦ w y l) x) -
        ((∂[k] fun y ↦ u y l) z - (∂[k] fun y ↦ w y l) z)| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    fun k l x hx z hz hx2 hz2 ↦ (h.holder x hx z hz (by linarith) (by linarith)).near hx2 hz2 k l
  have hpw : ∀ x z : ℝ^2, 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := fun x z ↦
    Real.rpow_nonneg (norm_nonneg _) _
  have hdε : |2 * d| ≤ 256 * (1 + 0) * ε := by rw [abs_mul, abs_two]; nlinarith
  have hpa : ∀ a : ℝ, a ≤ -(2 / 3) → a ≤ -envelopeExponent 1 := fun a ha ↦ by
    norm_num [envelopeExponent, growExponent]; linarith
  have hjε : |j 1| ≤ 256 * (1 + 0) * ε := (hj 1).trans (by nlinarith)
  -- the six terms
  have hB1 := isComponentBounded_far_roughTerm (ν := ν) hν2 1 hB hη hη0
    (D := fun y ↦ (∂[0] fun z ↦ u z 0) y - (∂[0] fun z ↦ w z 0) y)
    (g := ∂[0] (truncatedProfile P χ ν).2) (ε := ε) (G := C) (a := -(2 / 3)) (R := 2 * ν)
    hε hC (by norm_num) le_rfl (hD 0 0) (hfar 0 0) (hnear 0 0)
    (fun x hx ↦ ((hQ' x hx).2.2.1 0).mono le_rfl (by norm_num))
    (fun x hx ↦ ((hsupp x hx).2.2.1 0).self_of_nhds) (fun x hx _ _ _ ↦ Or.inr (hax hx).2.2.1)
  have hB2 := isComponentBounded_far_roughTerm (ν := ν) hν2 1 hB hη hη0
    (D := fun y ↦ (∂[0] fun z ↦ u z 1) y - (∂[0] fun z ↦ w z 1) y)
    (g := ∂[1] (truncatedProfile P χ ν).2) (ε := 5 * ε) (G := C) (a := -(2 / 3)) (R := 2 * ν)
    (by positivity) hC (by norm_num) le_rfl (fun x hx hxR ↦ (hD 0 1 x hx hxR).trans h5)
    (fun x hx z hz hx1 hz1 hxR hzR ↦ (hfar 0 1 x hx z hz hx1 hz1 hxR hzR).trans
      (mul_le_mul_of_nonneg_right h5 (hpw x z)))
    (fun x hx z hz hx2 hz2 ↦ (hnear 0 1 x hx z hz hx2 hz2).trans
      (mul_le_mul_of_nonneg_right h5 (hpw x z)))
    (fun x hx ↦ ((hQ' x hx).2.2.1 1).mono le_rfl (by norm_num))
    (fun x hx ↦ ((hsupp x hx).2.2.1 1).self_of_nhds)
    (fun x hx _ _ hxR ↦ Or.inl (h.abs_le_of_foot hx (by linarith)))
  have hB3 := isComponentBounded_far_smoothTerm (ν := ν) hν2 1 hB hη hη0
    (v := fun y ↦ u y 0 - w y 0) (g := ∂[0] (∂[0] (truncatedProfile P χ ν).2)) (V₀ := 2 * ε)
    (G := C) (p := 1) (a := -(5 / 3)) (R := 2 * ν) (by positivity) hC (by norm_num)
    (by norm_num) (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hx hxR 0).1)
    (fun x hx ↦ ((hQ' x hx).2.2.2 0 0).mono le_rfl (by norm_num))
    (fun x hx ↦ (hsupp x hx).2.2.2 0 0)
    (fun x hx _ _ hxR ↦ Or.inl (by
      have := (h.hasPointBounds_velocity hx (by linarith) 0).2
      rw [sub_self, Real.rpow_zero, mul_one]; nlinarith [hx.1]))
  have hB4 := isComponentBounded_far_smoothTerm (ν := ν) hν2 1 hB hη hη0
    (v := fun y ↦ u y 1 - w y 1) (g := ∂[0] (∂[1] (truncatedProfile P χ ν).2)) (V₀ := 2 * ε)
    (G := C) (p := 1) (a := -(5 / 3)) (R := 2 * ν) (by positivity) hC (by norm_num)
    (by norm_num) (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hx hxR 1).1)
    (fun x hx ↦ ((hQ' x hx).2.2.2 1 0).mono le_rfl (by norm_num))
    (fun x hx ↦ (hsupp x hx).2.2.2 1 0) (fun x hx _ _ _ ↦ Or.inr (hax hx).2.2.2.1)
  have hB5 := isComponentBounded_far_smoothTerm (ν := ν) hν2 1 hB hη hη0
    (v := fun _ ↦ 1) (g := ∂[0] (truncatedProfile P χ ν).2) (V₀ := 1) (G := C) (p := 0)
    (a := -(2 / 3)) (R := 2 * ν) zero_le_one hC le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x _ _ ↦ hasPointBounds_one x)
    (fun x hx ↦ ((hQ' x hx).2.2.1 0).mono le_rfl (by norm_num))
    (fun x hx ↦ (hsupp x hx).2.2.1 0) (fun x hx _ _ _ ↦ Or.inr (hax hx).2.2.1)
  have hB6 := isComponentBounded_far_smoothTerm (ν := ν) hν2 1 hB hη hη0
    (v := fun _ ↦ 1) (g := (nonlinearRange 1).component 1) (V₀ := 1) (G := CF) (p := 0)
    (a := -(2 / 3)) (R := 2 * ν) zero_le_one hCF le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x _ _ ↦ hasPointBounds_one x) (fun x _ ↦ ((hF 1).1 x).mono le_rfl (by norm_num))
    (fun x hx ↦ (hF 1).2.1 x (by linarith))
    (fun x hx _ _ _ ↦ Or.inr ((hF 1).2.2 _ (foot_mem hx).1))
  -- the constants
  have k1 := hB1.mono (ro hε (hGi 1) hC (by linarith))
  have k2 := hB2.mono (ro (by positivity : (0 : ℝ) ≤ 5 * ε) (hGi 1) hC (by linarith))
  have k3 := hB3.mono (sm (hGi 1) (by positivity) hεle hC (by linarith))
  have k4 := hB4.mono (sm (hGi 1) (by positivity) hεle hC (by linarith))
  have k5 : IsComponentBounded ν 1 _ (T * ε) := (hB5.const_mul (2 * d)).mono (by
    rw [show |2 * d| * ((48 + 576 * holderGapBound 1) * (8 * (2 + B) * 1 * C)) =
      (48 + 576 * holderGapBound 1) * (8 * (2 + B) * |2 * d| * C) by ring]
    exact sm (hGi 1) (abs_nonneg _) hdε hC (by linarith))
  have k6 : IsComponentBounded ν 1 _ (T * ε) := (hB6.const_mul (j 1)).mono (by
    rw [show |j 1| * ((48 + 576 * holderGapBound 1) * (8 * (2 + B) * 1 * CF)) =
      (48 + 576 * holderGapBound 1) * (8 * (2 + B) * |j 1| * CF) by ring]
    exact sm (hGi 1) (abs_nonneg _) hjε hCF (by linarith))
  have hsum := (((((k1.neg.sub k3).sub k2).sub k4).add k5).sub k6)
  refine (hsum.congr fun x _ ↦ ?_).mono (by linarith)
  simp only [profileTransportDifference, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- **The `ξ` component of the far part of the transport**: `K ε`-bounded in `X₃` for `ν ≥ 16`
under the comparisons `IsVelocityPairComparison ν ε u w`, `|d|, |j₂| ≤ ε`. The axis factor is
needed only on `|x| < ν/2`, where `∂ᵧθ̄₀` and `∂ᵧ²θ̄₀` vanish at the foot. -/
theorem exists_isComponentBounded_profileTransportFar_xi (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν ε d : ℝ⦄ ⦃u w : ℝ^2 → ℝ^2⦄ ⦃j : Fin 3 → ℝ⦄, 16 ≤ ν →
      IsVelocityPairComparison ν ε u w → |d| ≤ ε → (∀ k, |j k| ≤ ε) →
      IsComponentBounded ν 2 (fun x ↦ (1 - radialCutoff (1 / 2) x) *
        profileTransportDifference P χ ν u w d j 2 x) (K * ε) := by
  obtain ⟨B, C, CF, Gm, hB, hC, hCF, hGm, hη, hη0, hQ, hF, hGi⟩ :=
    exists_transportFarConstants hP hχ
  set T := farTermsConstant Gm B (C + CF) 0 with hT
  have hT0 : 0 ≤ T := by rw [hT]; unfold farTermsConstant; positivity
  refine ⟨10 * T, by positivity, fun ν ε d u w j hν h hd hj ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 ≤ ν := by linarith
  have hν2 : 2 ≤ ν := by linarith
  have hε := h.error_nonneg
  have hTε : 0 ≤ T * ε := mul_nonneg hT0 hε
  have hQ' := hQ ν hν1
  have hsupp := truncatedProfile_derivatives_eq_zero (P := P) hχ hν0
  have hax := fun {x : ℝ^2} (hx : x ∈ quadrant) ↦
    truncatedProfile_axis hP hχ hν0 (foot_mem hx).1 (foot_mem hx).2.1
  have hεle : 2 * ε ≤ 256 * (1 + 0) * ε := by nlinarith
  have h5 : ε ≤ 5 * ε := by linarith
  have sm := fun {g V G : ℝ} ↦ smooth_le_farTermsConstant (Gm := Gm) (B := B) (Gp := C + CF)
    (M := 0) (g := g) (V := V) (G := G) (ε := ε) hB hGm le_rfl hε
  have ro := fun {g G e : ℝ} (he : 0 ≤ e) ↦ rough_le_farTermsConstant (Gm := Gm) (B := B)
    (Gp := C + CF) (M := 0) (g := g) (G := G) (ε := e) hB hGm le_rfl he
  have hD : ∀ k l : Fin 2, ∀ x ∈ quadrant, ‖x‖ ≤ 2 * ν + 1 →
      |(∂[k] fun z ↦ u z l) x - (∂[k] fun z ↦ w z l) x| ≤ ε :=
    fun k l x hx hxR ↦ (h.close x hx hxR).partialDeriv k l
  have hfar : ∀ k l : Fin 2, ∀ x ∈ quadrant, ∀ z ∈ quadrant, 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
      ‖x‖ ≤ 2 * ν + 1 → ‖z‖ ≤ 2 * ν + 1 →
      |holderWeight 0 x * ((∂[k] fun y ↦ u y l) x - (∂[k] fun y ↦ w y l) x) -
        holderWeight 0 z * ((∂[k] fun y ↦ u y l) z - (∂[k] fun y ↦ w y l) z)| ≤
        ε * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    fun k l x hx z hz hx1 hz1 hxR hzR ↦ (h.holder x hx z hz hxR hzR).far hx1 hz1 k l
  have hnear : ∀ k l : Fin 2, ∀ x ∈ quadrant, ∀ z ∈ quadrant, ‖x‖ ≤ 2 → ‖z‖ ≤ 2 →
      |((∂[k] fun y ↦ u y l) x - (∂[k] fun y ↦ w y l) x) -
        ((∂[k] fun y ↦ u y l) z - (∂[k] fun y ↦ w y l) z)| ≤ ε * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    fun k l x hx z hz hx2 hz2 ↦ (h.holder x hx z hz (by linarith) (by linarith)).near hx2 hz2 k l
  have hpw : ∀ x z : ℝ^2, 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := fun x z ↦
    Real.rpow_nonneg (norm_nonneg _) _
  have hdε : |2 * d| ≤ 256 * (1 + 0) * ε := by rw [abs_mul, abs_two]; nlinarith
  have hpa : ∀ a : ℝ, a ≤ -(2 / 3) → a ≤ -envelopeExponent 2 := fun a ha ↦ by
    norm_num [envelopeExponent, growExponent]; linarith
  have hjε : |j 2| ≤ 256 * (1 + 0) * ε := (hj 2).trans (by nlinarith)
  have hin : ∀ x ∈ quadrant, ((2 : Fin 3) ≠ 2 ∨ ‖x‖ < ν / 2) →
      (EuclideanSpace.single 1 (x 1) : ℝ^2) 1 < ν := by
    intro x hx hi
    have hx2 := hi.resolve_left (by decide)
    rw [(foot_mem hx).2.2]
    have := (le_abs_self (x 1)).trans (abs_apply_le_norm x 1)
    linarith
  -- the six terms
  have hC1 := isComponentBounded_far_roughTerm (ν := ν) hν2 2 hB hη hη0
    (D := fun y ↦ (∂[1] fun z ↦ u z 0) y - (∂[1] fun z ↦ w z 0) y)
    (g := ∂[0] (truncatedProfile P χ ν).2) (ε := ε) (G := C) (a := -(2 / 3)) (R := 2 * ν)
    hε hC (by norm_num) le_rfl (hD 1 0) (hfar 1 0) (hnear 1 0)
    (fun x hx ↦ ((hQ' x hx).2.2.1 0).mono le_rfl (by norm_num))
    (fun x hx ↦ ((hsupp x hx).2.2.1 0).self_of_nhds) (fun x hx _ _ _ ↦ Or.inr (hax hx).2.2.1)
  have hC2 := isComponentBounded_far_roughTerm (ν := ν) hν2 2 hB hη hη0
    (D := fun y ↦ (∂[1] fun z ↦ u z 1) y - (∂[1] fun z ↦ w z 1) y)
    (g := ∂[1] (truncatedProfile P χ ν).2) (ε := ε) (G := C) (a := -(2 / 3)) (R := 2 * ν)
    hε hC (by norm_num) le_rfl (hD 1 1) (hfar 1 1) (hnear 1 1)
    (fun x hx ↦ ((hQ' x hx).2.2.1 1).mono le_rfl (by norm_num))
    (fun x hx ↦ ((hsupp x hx).2.2.1 1).self_of_nhds)
    (fun x hx hi _ _ ↦ Or.inr ((hax hx).2.2.2.2 (hin x hx hi)).1)
  have hC3 := isComponentBounded_far_smoothTerm (ν := ν) hν2 2 hB hη hη0
    (v := fun y ↦ u y 0 - w y 0) (g := ∂[1] (∂[0] (truncatedProfile P χ ν).2)) (V₀ := 2 * ε)
    (G := C) (p := 1) (a := -(5 / 3)) (R := 2 * ν) (by positivity) hC (by norm_num)
    (by norm_num) (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hx hxR 0).1)
    (fun x hx ↦ ((hQ' x hx).2.2.2 0 1).mono le_rfl (by norm_num))
    (fun x hx ↦ (hsupp x hx).2.2.2 0 1)
    (fun x hx _ _ hxR ↦ Or.inl (by
      have := (h.hasPointBounds_velocity hx (by linarith) 0).2
      rw [sub_self, Real.rpow_zero, mul_one]; nlinarith [hx.1]))
  have hC4 := isComponentBounded_far_smoothTerm (ν := ν) hν2 2 hB hη hη0
    (v := fun y ↦ u y 1 - w y 1) (g := ∂[1] (∂[1] (truncatedProfile P χ ν).2)) (V₀ := 2 * ε)
    (G := C) (p := 1) (a := -(5 / 3)) (R := 2 * ν) (by positivity) hC (by norm_num)
    (by norm_num) (hpa _ (by norm_num)) (fun x hx hxR ↦ (h.hasPointBounds_velocity hx hxR 1).1)
    (fun x hx ↦ ((hQ' x hx).2.2.2 1 1).mono le_rfl (by norm_num))
    (fun x hx ↦ (hsupp x hx).2.2.2 1 1)
    (fun x hx hi _ _ ↦ Or.inr ((hax hx).2.2.2.2 (hin x hx hi)).2)
  have hC5 := isComponentBounded_far_smoothTerm (ν := ν) hν2 2 hB hη hη0
    (v := fun _ ↦ 1) (g := ∂[1] (truncatedProfile P χ ν).2) (V₀ := 1) (G := C) (p := 0)
    (a := -(2 / 3)) (R := 2 * ν) zero_le_one hC le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x _ _ ↦ hasPointBounds_one x)
    (fun x hx ↦ ((hQ' x hx).2.2.1 1).mono le_rfl (by norm_num))
    (fun x hx ↦ (hsupp x hx).2.2.1 1)
    (fun x hx hi _ _ ↦ Or.inr ((hax hx).2.2.2.2 (hin x hx hi)).1)
  have hC6 := isComponentBounded_far_smoothTerm (ν := ν) hν2 2 hB hη hη0
    (v := fun _ ↦ 1) (g := (nonlinearRange 2).component 2) (V₀ := 1) (G := CF) (p := 0)
    (a := -(2 / 3)) (R := 2 * ν) zero_le_one hCF le_rfl (by norm_num) (hpa _ (by norm_num))
    (fun x _ _ ↦ hasPointBounds_one x) (fun x _ ↦ ((hF 2).1 x).mono le_rfl (by norm_num))
    (fun x hx ↦ (hF 2).2.1 x (by linarith))
    (fun x hx _ _ _ ↦ Or.inr ((hF 2).2.2 _ (foot_mem hx).1))
  -- the constants
  have k1 := hC1.mono (ro hε (hGi 2) hC (by linarith))
  have k2 := hC2.mono (ro hε (hGi 2) hC (by linarith))
  have k3 := hC3.mono (sm (hGi 2) (by positivity) hεle hC (by linarith))
  have k4 := hC4.mono (sm (hGi 2) (by positivity) hεle hC (by linarith))
  have k5 : IsComponentBounded ν 2 _ (T * ε) := (hC5.const_mul (2 * d)).mono (by
    rw [show |2 * d| * ((48 + 576 * holderGapBound 2) * (8 * (2 + B) * 1 * C)) =
      (48 + 576 * holderGapBound 2) * (8 * (2 + B) * |2 * d| * C) by ring]
    exact sm (hGi 2) (abs_nonneg _) hdε hC (by linarith))
  have k6 : IsComponentBounded ν 2 _ (T * ε) := (hC6.const_mul (j 2)).mono (by
    rw [show |j 2| * ((48 + 576 * holderGapBound 2) * (8 * (2 + B) * 1 * CF)) =
      (48 + 576 * holderGapBound 2) * (8 * (2 + B) * |j 2| * CF) by ring]
    exact sm (hGi 2) (abs_nonneg _) hjε hCF (by linarith))
  have hsum := (((((k1.neg.sub k3).sub k2).sub k4).add k5).sub k6)
  refine (hsum.congr fun x _ ↦ ?_).mono (by linarith)
  simp only [profileTransportDifference, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

/-- **The far part of the transport of the truncated profile**: for `ν ≥ 16`, the comparisons
`IsVelocityPairComparison ν ε u w` and `|d|, |jₖ| ≤ ε`, the far part `(1 - ζ) Tᵢ` of every
component of `profileTransportDifference` is `K ε`-bounded in `Xᵢ`, with `K` depending only on the
profile and the truncation. It bounds the far part of the corrected nonlocal part on `Ŵ₂`.
Proof: the three component theorems, each a sum of products of a small factor of `u - w`, `d` or
`jₖ` with a decaying factor of the profile or of a range, bounded by the two far criteria. -/
theorem exists_isComponentBounded_profileTransportFar (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) :
    ∃ K, 0 ≤ K ∧ ∀ ⦃ν ε d : ℝ⦄ ⦃u w : ℝ^2 → ℝ^2⦄ ⦃j : Fin 3 → ℝ⦄, 16 ≤ ν →
      IsVelocityPairComparison ν ε u w → |d| ≤ ε → (∀ k, |j k| ≤ ε) → ∀ i,
      IsComponentBounded ν i (fun x ↦ (1 - radialCutoff (1 / 2) x) *
        profileTransportDifference P χ ν u w d j i x) (K * ε) := by
  obtain ⟨K₀, hK₀, h₀⟩ := exists_isComponentBounded_profileTransportFar_omega hP hχ
  obtain ⟨K₁, hK₁, h₁⟩ := exists_isComponentBounded_profileTransportFar_eta hP hχ
  obtain ⟨K₂, hK₂, h₂⟩ := exists_isComponentBounded_profileTransportFar_xi hP hχ
  refine ⟨K₀ + K₁ + K₂, by positivity, fun ν ε d u w j hν h hd hj i ↦ ?_⟩
  have hε := h.error_nonneg
  fin_cases i
  · exact (h₀ hν h hd hj).mono (by nlinarith)
  · exact (h₁ hν h hd hj).mono (by nlinarith)
  · exact (h₂ hν h hd hj).mono (by nlinarith)

end TransportFar

/-! ### The comparisons for the finite-rank part -/

section FiniteRank

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D} {χ : ℝ → ℝ} {ν₂ : ℝ}

/-- **The comparisons of the velocity of the finite-rank part and its planar velocity** at the
times of the bootstrap premise: `IsVelocityPairComparison ν (K δ) (u(φ₂)) (∇^⊥ψ₂)`, from
`SplitHistory.exists_finiteRankVelocityComparison`, the regularity of the streams on the disc and
the axis vanishing of `∂ₓ²φ₂` and `∂ₓ²ψ₂` (both streams are odd). It supplies the hypothesis of
`exists_isComponentBounded_profileTransportFar` for the finite-rank part. -/
theorem SplitHistory.exists_isVelocityPairComparison_finiteRankPart (hP : P.Spec)
    (C : Certificates P D B) {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t →
        IsVelocityPairComparison ν (K * δ)
          (rescaledVelocity (S.scale t) fun y ↦ S.stream t y - S.remainderStream t y)
          (planarStreamVelocity (S.modeStream t)) := by
  obtain ⟨Kc, νc, hKc, hνc, hcmp⟩ :=
    SplitHistory.exists_finiteRankVelocityComparison (χ := χ) (ν₂ := ν₂) hP C hV
  refine ⟨Kc, max νc 1024, hKc, le_max_of_le_left hνc, fun ν hν δ hδ S t ht ↦ ?_⟩
  have hνc' : νc ≤ ν := (le_max_left _ _).trans hν
  have hν1024 : (1024 : ℝ) ≤ ν := (le_max_right _ _).trans hν
  have hδc : δ ≤ νc⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  obtain ⟨hφ, hψ, -⟩ := hS.finiteRankStreams C ht.mem
  obtain ⟨hcl, hhol⟩ := hcmp ν hνc' δ hδc S t ht
  set c := S.scale t with hcdef
  have hc0 : 0 < c := (ht.scale_lt hP (by linarith)).1
  have hcS : c * (1 + S.support t) < δ := (hS.support t ht.mem).trans_le (min_le_left _ _)
  have hνS : ν ≤ S.support t := hS.support_ge.trans (SplitHistory.support_zero_le S t)
  have hδ1 : δ ≤ 1 / 1024 := by
    have := hδ.trans (inv_anti₀ (by norm_num) (le_max_right _ _ : (1024 : ℝ) ≤ max νc 1024))
    simpa using this
  set φ₂ : ℝ^2 → ℝ := fun y ↦ S.stream t y - S.remainderStream t y with hφ₂
  set ψ := S.modeStream t with hψdef
  have hψ2 : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 2 ψ y := fun y hy ↦
    hψ.contDiffOn.contDiffAt (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)
  have eu : (fun z ↦ rescaledVelocity c φ₂ z 1) = ∂[0] φ₂ := by
    funext z; simp [rescaledVelocity]
  have ew : (fun z ↦ planarStreamVelocity ψ z 1) = ∂[0] ψ :=
    funext fun z ↦ planarStreamVelocity_apply_one _ z
  refine ⟨by positivity, fun y hy hyR j ↦ ?_, hcl, hhol, fun p hp0 hp1 hpR ↦ ?_⟩
  · have hcy : c * y 1 < 1 := by
      have h1 := (le_abs_self (y 1)).trans ((abs_apply_le_norm y 1).trans hyR)
      have : c * y 1 ≤ c * (1 + S.support t) * 2 := by nlinarith
      nlinarith
    have hU := contDiffAt_rescaledVelocity_of_mul_ne hφ.contDiff hcy.ne
    refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp y hU, ?_⟩
    fin_cases j
    · have e : (fun z ↦ planarStreamVelocity ψ z 0) = fun z ↦ -(∂[(1 : Fin 2)] ψ) z :=
        funext fun z ↦ planarStreamVelocity_apply_zero _ z
      simp only [Fin.zero_eta]
      rw [e]
      exact ((hψ2 y hy).partialDeriv 1 (k := 1) (by norm_num)).neg
    · simp only [Fin.mk_one]
      rw [ew]
      exact (hψ2 y hy).partialDeriv 0 (k := 1) (by norm_num)
  · have hpH : p ∈ upperHalfPlane := hp1
    rw [eu, ew,
      Boussinesq.BoundaryBlowup.IsTangentiallyOdd.partialDeriv_zero_zero_axis hφ.odd
        (fun y _ ↦ hφ.contDiff.contDiffAt) hpH hp0,
      Boussinesq.BoundaryBlowup.IsTangentiallyOdd.partialDeriv_zero_zero_axis hψ.odd hψ2 hpH hp0,
      sub_zero]

end FiniteRank

end Euler.BoundaryBlowup
