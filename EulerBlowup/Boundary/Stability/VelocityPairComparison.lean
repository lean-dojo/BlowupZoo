module

public import EulerBlowup.Boundary.Stability.ResidualFarCriteria
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# Velocity differences at the vertical axis

## Motivation

How does a two-point comparison in the open quadrant control a derivative that vanishes on its edge?

## The idea

Approach the foot of the point along a horizontal segment. Near the origin use the unweighted
comparison; far from the origin use the weighted comparison if the foot stays far, and the
one-point bound otherwise. This does not require either velocity to come from a stream function.

## Main results

* `IsVelocityPairComparison.hasPointBounds_velocity`: value and derivative bounds (all such pairs).
* `IsVelocityPairComparison.abs_le_of_foot`: the axis gain for the horizontal derivative of the
  vertical component (all such pairs).

## Relations

Uses `IsVelocityClose` and `IsVelocityHolderClose`. Both the frozen profile comparison and the
finite-rank transport use the same axis estimate.

## What stays open

The comparison bounds for particular velocities are inputs here.
-/

@[expose] public noncomputable section

open PDE (norm_fderiv_le_sum_norm_partialDeriv partialDeriv_sub)
open EuclideanSpace (abs_apply_le_norm)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology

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

end Euler.BoundaryBlowup
