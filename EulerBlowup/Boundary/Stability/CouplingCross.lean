/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.CouplingTerms
public import EulerBlowup.Boundary.Stability.ResidualFarTerms
public import EulerBlowup.Boundary.Stability.FarXiLinear
public import EulerBlowup.Boundary.Stability.OnePointBounds
public import BoussinesqBlowup.Boundary.Analysis.WeightPowerBounds
public import BoussinesqBlowup.Boundary.Stability.FarFieldRatios

/-!
# The profile velocity differences in the couplings of `η` and `ξ`

## Motivation

The equations of `η` and `ξ` are coupled through the gradient of the profile velocity. The
Euler operator has the 3D velocity of the truncated profile there, the Boussinesq operator the
planar velocity of the profile. How large is the difference of these couplings on `W₁`, in the
norms of the energy? (step 4 of the Euler outline, a part of the comparison of Part I,
Section 6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

The couplings `-v_x ξ` of the `η` equation and `-u_y η` of the `ξ` equation carry the 3D profile
velocity `u(Ψ̄)` in the Euler operator and the Boussinesq profile velocity `ū` in the planar one.
The planar term minus the Euler term is the cross term
`couplingCross P c Ψ̄ W₁ = (0, ∂ₓδũ₁ ξ₁, ∂ᵧδũ₀ η₁)`; the coupling difference contains it with a
minus sign. Here `δũ` is the velocity difference `u(Ψ̄) - ū` without its strain part
(`correctedVelocityDifference`), and the off-diagonal derivatives
`∂ₓδũ₁ = ∂ₓ(u(Ψ̄) - ū)₁` and `∂ᵧδũ₀ = ∂ᵧ(u(Ψ̄) - ū)₀` do not see the strain part. At the
comparison times the cross term is `K (δ + ν^{-γ})`-bounded in every `Xᵢ` for `γ ≤ 1/32`
(`exists_isComponentBounded_couplingCross`). Each component is a velocity factor times a
component of `W₁`:

* The velocity factor is `O(σ)`, `σ = δ + ν^{-γ}`, by the profile velocity comparison, Hölder in
  the two-point forms (unweighted for `|x|, |z| ≤ 2`, `ψ₁`-weighted for `|x|, |z| ≥ 1`), and
  `∂ₓδũ₁` gains `x₀^{1/2}` at the axis from its oddness.
* The component of `W₁` carries the weights: `η₁` and `ξ₁` are bounded by `E_{4,m}` in sup norms
  whose weights dominate those of the target (`φ₂ ≲ φ₃`, `φ₃ ≲ φ₂`, and beyond `|x| = ν/2`
  `φ₂ ≲ p₆₅ |x|^{1/7} + |x₀|^{-1/2} ψ₁`, whose second term is absorbed by the factor `x₀^{1/2}`
  of `∂ₓδũ₁`), and `W₁ⱼ ψ` is Hölder by `E_{4,m}` and decays like
  `|x|^{1/6 - α_{g,n}} ≤ |x|^{-1/6}` by the growing weights, which absorbs the growth
  `ψ₁^{-1} ~ |x|^{1/6}` of the weighted two-point form (`abs_mul_sub_mul_mul_holderGap_le`).
* `W₁` vanishes beyond `2 S(t)`, inside the disc `|x| ≤ 2 S(t) + 1` of the comparisons.

## Main results

* `exists_isComponentBounded_couplingCross`: for `γ ≤ 1/32` there are `K` and `ν₁`, chosen before
  `ν`, `δ`, the history and the time, such that at every comparison time with `ν ≥ ν₁` and
  `δ ≤ ν₁⁻¹` each component of the cross term of `W₁(t)` at the scale `C_l(t)` with the profile
  stream `Ψ̄(t)` is bounded in `Xᵢ` by `K (δ + ν^{-γ})` (all profiles with `P.Spec`, all data and
  budgets with the bundle, all bootstrap histories).
* `isComponentBounded_couplingCross_one`, `exists_isComponentBounded_couplingCross_two`: the `η`
  and the `ξ` component of the cross term are bounded in `X₂` and `X₃` by a constant times
  `E ε`, for a profile velocity comparison with error `ε` inside `|x| ≤ 2 ν_b + 1`
  (`IsProfileVelocityComparison`), a state with `E_{4,m} ≤ E`, and a component `ξ` or `η` that
  vanishes beyond a radius `R ≤ 2 ν_b + 1`, with `ν ≥ 2` for the `η` part (all profiles with
  `P.Spec`, all such comparisons and states; the constant of the `η` part is explicit, that of
  the `ξ` part is not computed).
* `abs_mul_sub_mul_mul_holderGap_le`: the Hölder seminorm of a product `a J`. If `|a| ≤ ε` inside
  `|x| ≤ R` with the two two-point bounds of the velocity comparison, and `J` vanishes beyond
  `R` with `|J| ≤ C_J`, `|J(y)| ≤ C_J |y|^{-1/6}` for `|y| ≥ 1` and
  `|J(y) - J(w)| gᵢ(y - w) ≤ E'`, then `|a(x) J(x) - a(z) J(z)| gᵢ(x - z) ≤ ε E' + 35 Gᵢ ε C_J` on
  the quadrant (all functions `a`, `J` and all components `i`; the constants are explicit).
* `partialDeriv_correctedVelocityDifference_one`, `partialDeriv_correctedVelocityDifference_zero`:
  `∂ₓδũ₁ = ∂ₓ(u(Ψ) - ū)₁` and `∂ᵧδũ₀ = ∂ᵧ(u(Ψ) - ū)₀` at the points of the open upper half-plane
  with `r ≠ 0` (all profiles with `P.Spec`, all `C²` streams `Ψ`).
* `abs_sub_mul_holderGap_le_of_modifiedEnergy₄`, `abs_xi_mul_modifiedWeight_le`: the Hölder
  seminorms of `W₁` and the modified sup norms of `ξ₁` in `E_{4,m}`, read at pairs and at points
  of the quadrant (all states with `E_{4,m}(W₁, W) ≤ E`).

## Relations

The cross term is `couplingCross` (`CouplingTerms.lean`) and `δũ` is
`correctedVelocityDifference` (`NearBounds.lean`). The hypotheses on the velocity are
`IsProfileVelocityComparison`, with the axis bound
`IsVelocityPairComparison.abs_le_of_foot` (`VelocityPairComparison.lean`). At the comparison times
they hold by `exists_profileVelocityComparison` (`InnerComparisons.lean`) and
`exists_profileVelocityHolderComparison` (`ProfileVelocityHolder.lean`), the theorems of the
fields `profileVelocity` and `profileVelocityHolder`. The bounds of `W₁` come from the energy:
`abs_mul_weight_le_of_modifiedEnergy₄` (`OnePointBounds.lean`), `abs_xi_mul_holderWeight_le` and
`abs_xi_mul_holderWeight_le_of_one_le` (`FarXiLinear.lean`), and
`SplitHistory.IsSupportedHistory.remainder_eq_zero` (`RemainderTendency.lean`) for the support.
The comparisons of the weights are `decayWeight_one_le`, `decayWeight_two_le`,
`growWeight_one_le` and `growWeight_two_le`
(`BoussinesqBlowup/Boundary/Stability/FarFieldRatios.lean`), `exists_weight_comparisons`
(`BoussinesqBlowup/Boundary/Analysis/WeightPowerBounds.lean`), `decayWeight_one_le_farWeight`
and `farWeight_ge` (`InnerComparisons.lean`), and `farWeight_le` (`ModifiedEnergy.lean`).

`exists_isComponentBounded_couplingCross` is the two component theorems for the comparison of
the profile velocities at a comparison time. It is one of the four terms of the coupling
difference in `exists_couplingComparison` (`CouplingEstimate.lean`), which proves the field
`coupling` of `InnerComparisons`. No other module uses the remaining results.

## What stays open

`P.Spec` and the bundle `Certificates P D B` are hypotheses of
`exists_isComponentBounded_couplingCross`. The comparison of the two profile velocities is not
proved in this module: in the component theorems it is the hypothesis
`IsProfileVelocityComparison`, which the two theorems named above provide. The constants `K` and
`ν₁` exist and are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Sections 6.4.8 and 6.4.9.
-/

@[expose] public noncomputable section

open PDE (partialDeriv_add partialDeriv_sub)

open PDE (partialDeriv_congr_nhds partialDeriv_const_smul partialDeriv_coord)

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology

set_option linter.missingDocs true

/-! ### The Hölder product of a velocity gradient and a component of `W₁` -/

/-- **The Hölder bound of the product of a velocity gradient and a component of `W₁`**: let `a`
be `ε`-bounded on the quadrant inside `|x| ≤ R`, with the two-point bounds of the velocity
comparison there (unweighted for `|y|, |w| ≤ 2`, `ψ₁`-weighted for `|y|, |w| ≥ 1`), and let `J`
vanish beyond `R`, with `|J| ≤ C_J`, `|J(y)| ≤ C_J |y|^{-1/6}` beyond the unit disc and the Hölder
bound `|J(y) - J(w)| gᵢ(y - w) ≤ E'`. Then `|a(x) J(x) - a(z) J(z)| gᵢ(x - z) ≤ ε E' + 35 Gᵢ ε C_J`
on the quadrant. It gives the Hölder seminorms of the two components of the cross term, where
`a` is a derivative of the profile velocity difference and `J` is `ξ₁ ψ₃` or `η₁ ψ₂`. Proof:
the increment is `a(x) δJ + J(z) δa`, the second by the separation `|x - z| ≥ 1`, the near
form, or the weighted form with `ψ₁ ≥ |y|^{-1/6}/5` and `‖Dψ₁‖ ≤ 6` beyond the unit disc. -/
theorem abs_mul_sub_mul_mul_holderGap_le (i : Fin 3) {a J : ℝ^2 → ℝ} {ε CJ E' R : ℝ}
    (hε : 0 ≤ ε) (hCJ : 0 ≤ CJ) (hE' : 0 ≤ E')
    (hJ0 : ∀ y ∈ quadrant, R < ‖y‖ → J y = 0)
    (ha : ∀ y ∈ quadrant, ‖y‖ ≤ R → |a y| ≤ ε)
    (hnear : ∀ y ∈ quadrant, ∀ w ∈ quadrant, ‖y‖ ≤ R → ‖w‖ ≤ R → ‖y‖ ≤ 2 → ‖w‖ ≤ 2 →
      |a y - a w| ≤ ε * ‖y - w‖ ^ (1 / 2 : ℝ))
    (hfar : ∀ y ∈ quadrant, ∀ w ∈ quadrant, ‖y‖ ≤ R → ‖w‖ ≤ R → 1 ≤ ‖y‖ → 1 ≤ ‖w‖ →
      |holderWeight 0 y * a y - holderWeight 0 w * a w| ≤ ε * ‖y - w‖ ^ (1 / 2 : ℝ))
    (hJ : ∀ y ∈ quadrant, |J y| ≤ CJ)
    (hJf : ∀ y ∈ quadrant, 1 ≤ ‖y‖ → |J y| ≤ CJ * ‖y‖ ^ (-(1 / 6) : ℝ))
    (hH : ∀ y ∈ quadrant, ∀ w ∈ quadrant, y ≠ w → |J y - J w| * holderGap i (y - w) ≤ E')
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x ≠ z) :
    |a x * J x - a z * J z| * holderGap i (x - z) ≤ ε * E' + 35 * holderGapBound i * ε * CJ := by
  set G := holderGapBound i with hG
  have hG0 : 0 ≤ G := holderGapBound_nonneg i
  have hg0 : 0 ≤ holderGap i (x - z) := holderGap_nonneg i _
  have hHxz := hH x hx z hz hxz
  have hpos : 0 ≤ 35 * G * ε * CJ := by positivity
  by_cases hzR : R < ‖z‖
  · -- `J z = 0`
    rw [hJ0 z hz hzR, mul_zero, sub_zero]
    by_cases hxR : R < ‖x‖
    · rw [hJ0 x hx hxR, mul_zero, abs_zero, zero_mul]; positivity
    · push Not at hxR
      have h1 : |J x - 0| * holderGap i (x - z) ≤ E' := by
        have := hJ0 z hz hzR; rw [← this]; exact hHxz
      rw [sub_zero] at h1
      calc |a x * J x| * holderGap i (x - z) = |a x| * (|J x| * holderGap i (x - z)) := by
            rw [abs_mul]; ring
        _ ≤ ε * E' := mul_le_mul (ha x hx hxR) h1 (by positivity) hε
        _ ≤ _ := by linarith
  push Not at hzR
  -- `J x = 0`: the same with `x` and `z` exchanged
  by_cases hxR : R < ‖x‖
  · rw [hJ0 x hx hxR, mul_zero, zero_sub, abs_neg]
    have h1 : |0 - J z| * holderGap i (x - z) ≤ E' := by
      have := hJ0 x hx hxR; rw [← this]; exact hHxz
    rw [zero_sub, abs_neg] at h1
    calc |a z * J z| * holderGap i (x - z) = |a z| * (|J z| * holderGap i (x - z)) := by
          rw [abs_mul]; ring
      _ ≤ ε * E' := mul_le_mul (ha z hz hzR) h1 (by positivity) hε
      _ ≤ _ := by linarith
  push Not at hxR
  -- both points inside: `a(x) δJ + J(z) δa`
  have hsplit : a x * J x - a z * J z = a x * (J x - J z) + J z * (a x - a z) := by ring
  have t1 : |a x * (J x - J z)| * holderGap i (x - z) ≤ ε * E' := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (ha x hx hxR) hHxz (by positivity) hε
  set h := ‖x - z‖ with hh
  have hh0 : 0 < h := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  have hgs : holderGap i (x - z) * h ^ (1 / 2 : ℝ) ≤ G := by
    rw [← Real.sqrt_eq_rpow]; exact holderGap_mul_sqrt_norm_le i (x - z)
  have t2 : |J z * (a x - a z)| * holderGap i (x - z) ≤ 35 * G * ε * CJ := by
    rw [abs_mul]
    rcases le_or_gt 1 h with h1 | h1
    · -- separated pairs
      have hg1 : holderGap i (x - z) ≤ G := by
        have := holderGap_le_mul_rpow_of_le_norm i one_pos h1
        rwa [Real.one_rpow, mul_one] at this
      have hδa : |a x - a z| ≤ 2 * ε :=
        (abs_sub _ _).trans (by linarith [ha x hx hxR, ha z hz hzR])
      calc |J z| * |a x - a z| * holderGap i (x - z) ≤ CJ * (2 * ε) * G :=
            mul_le_mul (mul_le_mul (hJ z hz) hδa (abs_nonneg _) hCJ) hg1 hg0 (by positivity)
        _ ≤ 35 * G * ε * CJ := by nlinarith [mul_nonneg (mul_nonneg hG0 hε) hCJ]
    by_cases h2 : ‖x‖ ≤ 2 ∧ ‖z‖ ≤ 2
    · -- the near form
      have hδa := hnear x hx z hz hxR hzR h2.1 h2.2
      calc |J z| * |a x - a z| * holderGap i (x - z) ≤
            CJ * (ε * h ^ (1 / 2 : ℝ)) * holderGap i (x - z) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hJ z hz) hδa (abs_nonneg _) hCJ) hg0
        _ = CJ * ε * (holderGap i (x - z) * h ^ (1 / 2 : ℝ)) := by ring
        _ ≤ CJ * ε * G := mul_le_mul_of_nonneg_left hgs (by positivity)
        _ ≤ 35 * G * ε * CJ := by nlinarith [mul_nonneg (mul_nonneg hG0 hε) hCJ]
    -- the weighted form: both points beyond the unit circle
    have hfarpt : 2 < ‖x‖ ∨ 2 < ‖z‖ := by
      by_contra hc; push Not at hc; exact h2 hc
    -- the segment from `z` to `x` stays beyond the unit circle, where `‖Dψ₁‖ ≤ 6`
    have hseg : ∀ w ∈ segment ℝ z x, 1 < ‖w‖ := by
      intro w hw
      have hwx : ‖x - w‖ ≤ h := by
        obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
        have e : x - (s • z + t • x) = s • (x - z) := by
          have ht' : t = 1 - s := by linarith
          rw [ht', sub_smul, one_smul, smul_sub]; abel
        rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have hwz : ‖w - z‖ ≤ h := by
        obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
        have e : s • z + t • x - z = t • (x - z) := by
          have hs' : s = 1 - t := by linarith
          rw [hs', sub_smul, one_smul, smul_sub]; abel
        rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      rcases hfarpt with hx2 | hz2
      · have := norm_sub_norm_le x w; linarith
      · have := norm_le_insert' w z
        rw [norm_sub_rev] at this
        have := norm_sub_norm_le z w
        rw [norm_sub_rev] at this
        linarith [norm_sub_norm_le z w, norm_le_insert' z w]
    have hx1 : 1 ≤ ‖x‖ := (hseg x (right_mem_segment ℝ z x)).le
    have hz1 : 1 ≤ ‖z‖ := (hseg z (left_mem_segment ℝ z x)).le
    have hψL : |holderWeight 0 x - holderWeight 0 z| ≤ 6 * h := by
      have hdiff : ∀ w ∈ segment ℝ z x, DifferentiableAt ℝ (holderWeight 0) w := fun w hw ↦
        (Euler.BoundaryBlowup.holderWeight_bounds 0
          (norm_pos_iff.1 (zero_lt_one.trans (hseg w hw)))).1
      have hbd : ∀ w ∈ segment ℝ z x, ‖fderiv ℝ (holderWeight 0) w‖ ≤ 6 := by
        intro w hw
        have hw1 := hseg w hw
        have hb := (Euler.BoundaryBlowup.holderWeight_bounds 0
          (norm_pos_iff.1 (zero_lt_one.trans hw1))).2.2
        have e1 : ‖w‖ ^ (-(7 / 2) : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hw1.le (by norm_num)
        have e2 : ‖w‖ ^ (-(5 / 6) : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hw1.le (by norm_num)
        linarith
      have hmv := (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
        (left_mem_segment ℝ z x) (right_mem_segment ℝ z x)
      rwa [Real.norm_eq_abs] at hmv
    have hψz : ‖z‖ ^ (-(1 / 6) : ℝ) / 5 ≤ holderWeight 0 z := rpow_le_holderWeight_zero z
    have hhs : h ≤ h ^ (1 / 2 : ℝ) := by
      calc h = h ^ (1 : ℝ) := (Real.rpow_one h).symm
        _ ≤ h ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh0 h1.le (by norm_num)
    -- `ψ₁(z) |δa| ≤ 7 ε h^{1/2}`
    have hδa : holderWeight 0 z * |a x - a z| ≤ 7 * ε * h ^ (1 / 2 : ℝ) := by
      have hfr := hfar x hx z hz hxR hzR hx1 hz1
      have e : holderWeight 0 z * (a x - a z) = (holderWeight 0 x * a x - holderWeight 0 z * a z) -
          a x * (holderWeight 0 x - holderWeight 0 z) := by ring
      have hψz0 : 0 ≤ holderWeight 0 z := (holderWeight_pos 0 (norm_pos_iff.1
        (zero_lt_one.trans_le hz1))).le
      rw [← abs_of_nonneg hψz0, ← abs_mul, e]
      calc |(holderWeight 0 x * a x - holderWeight 0 z * a z) -
            a x * (holderWeight 0 x - holderWeight 0 z)| ≤
            |holderWeight 0 x * a x - holderWeight 0 z * a z| +
              |a x| * |holderWeight 0 x - holderWeight 0 z| := by
            rw [← abs_mul]; exact abs_sub _ _
        _ ≤ ε * h ^ (1 / 2 : ℝ) + ε * (6 * h) :=
            add_le_add hfr (mul_le_mul (ha x hx hxR) hψL (abs_nonneg _) hε)
        _ ≤ 7 * ε * h ^ (1 / 2 : ℝ) := by nlinarith
    -- `|J z| ≤ 5 C_J ψ₁(z)`
    have hJz : |J z| ≤ 5 * CJ * holderWeight 0 z := by
      have := hJf z hz hz1; nlinarith
    calc |J z| * |a x - a z| * holderGap i (x - z) ≤
          5 * CJ * (holderWeight 0 z * |a x - a z|) * holderGap i (x - z) := by
          have : |J z| * |a x - a z| ≤ 5 * CJ * holderWeight 0 z * |a x - a z| :=
            mul_le_mul_of_nonneg_right hJz (abs_nonneg _)
          nlinarith
      _ ≤ 5 * CJ * (7 * ε * h ^ (1 / 2 : ℝ)) * holderGap i (x - z) := by gcongr
      _ = 35 * CJ * ε * (holderGap i (x - z) * h ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 35 * CJ * ε * G := mul_le_mul_of_nonneg_left hgs (by positivity)
      _ = 35 * G * ε * CJ := by ring
  rw [hsplit]
  calc |a x * (J x - J z) + J z * (a x - a z)| * holderGap i (x - z) ≤
        (|a x * (J x - J z)| + |J z * (a x - a z)|) * holderGap i (x - z) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hg0
    _ = |a x * (J x - J z)| * holderGap i (x - z) +
        |J z * (a x - a z)| * holderGap i (x - z) := by ring
    _ ≤ ε * E' + 35 * G * ε * CJ := add_le_add t1 t2

/-! ### The velocity factors -/

section Factors

variable {P : FrozenProfile} {c : ℝ} {Ψ : ℝ^2 → ℝ}

/-- `∂ₓδũ₁ = ∂ₓ(u(Ψ)₁ - ū₁)` on the open upper half-plane where `r ≠ 0`: the strain part
`d (x₀, -x₁)` has no `∂ₓ` in its second component. So the velocity factor of the `η` part of the
cross term is the difference of the gradients of the two profile velocities, which the profile
velocity comparison bounds. -/
theorem partialDeriv_correctedVelocityDifference_one (hP : P.Spec) (hΨ : ContDiff ℝ 2 Ψ)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) (hr : radius c x ≠ 0) :
    (∂[0] (correctedVelocityDifference P c Ψ 1)) x =
      (∂[0] fun y ↦ rescaledVelocity c Ψ y 1) x - (∂[0] fun y ↦ P.velocity y 1) x := by
  set d := rescaledStrain c Ψ - strainAtOrigin P.vorticity
  have e : correctedVelocityDifference P c Ψ 1 = fun y ↦
      (rescaledVelocity c Ψ y 1 - planarStreamVelocity P.streamFunction y 1) + d * y 1 := by
    funext y; simp [correctedVelocityDifference, d]
  have du := differentiableAt_rescaledVelocity_apply (c := c) hΨ hr 1
  have dv := (hP.contDiffAt_velocity_apply hx 1).differentiableAt (by norm_num)
  have dl : DifferentiableAt ℝ (fun y : ℝ^2 ↦ d * y 1) x :=
    (differentiableAt_const _).mul (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have hev : (fun y ↦ planarStreamVelocity P.streamFunction y 1) =ᶠ[𝓝 x]
      fun y ↦ P.velocity y 1 :=
    Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) fun y hy ↦ by
      rw [P.velocity_eqOn hy]
  have dw : DifferentiableAt ℝ (fun y ↦ rescaledVelocity c Ψ y 1 -
      planarStreamVelocity P.streamFunction y 1) x := du.sub dv
  rw [e, partialDeriv_add dw dl, partialDeriv_sub du dv,
    partialDeriv_congr_nhds 0 hev]
  have h0 : (∂[0] fun y : ℝ^2 ↦ d * y 1) x = 0 := by
    have := partialDeriv_const_smul d (f := fun y : ℝ^2 ↦ y 1) (i := 0) (x := x)
    simp only [smul_eq_mul] at this
    rw [this, partialDeriv_coord]; simp
  rw [h0, add_zero]

/-- `∂ᵧδũ₀ = ∂ᵧ(u(Ψ)₀ - ū₀)` on the open upper half-plane where `r ≠ 0`: the strain part
`d (x₀, -x₁)` has no `∂ᵧ` in its first component. This is the velocity factor of the `ξ` part of
the cross term. -/
theorem partialDeriv_correctedVelocityDifference_zero (hP : P.Spec) (hΨ : ContDiff ℝ 2 Ψ)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) (hr : radius c x ≠ 0) :
    (∂[1] (correctedVelocityDifference P c Ψ 0)) x =
      (∂[1] fun y ↦ rescaledVelocity c Ψ y 0) x - (∂[1] fun y ↦ P.velocity y 0) x := by
  set d := rescaledStrain c Ψ - strainAtOrigin P.vorticity
  have e : correctedVelocityDifference P c Ψ 0 = fun y ↦
      (rescaledVelocity c Ψ y 0 - planarStreamVelocity P.streamFunction y 0) - d * y 0 := by
    funext y; simp [correctedVelocityDifference, d]
  have du := differentiableAt_rescaledVelocity_apply (c := c) hΨ hr 0
  have dv := (hP.contDiffAt_velocity_apply hx 0).differentiableAt (by norm_num)
  have dl : DifferentiableAt ℝ (fun y : ℝ^2 ↦ d * y 0) x :=
    (differentiableAt_const _).mul (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have hev : (fun y ↦ planarStreamVelocity P.streamFunction y 0) =ᶠ[𝓝 x]
      fun y ↦ P.velocity y 0 :=
    Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) fun y hy ↦ by
      rw [P.velocity_eqOn hy]
  have dw : DifferentiableAt ℝ (fun y ↦ rescaledVelocity c Ψ y 0 -
      planarStreamVelocity P.streamFunction y 0) x := du.sub dv
  rw [e, partialDeriv_sub dw dl, partialDeriv_sub du dv,
    partialDeriv_congr_nhds 1 hev]
  have h0 : (∂[1] fun y : ℝ^2 ↦ d * y 0) x = 0 := by
    have := partialDeriv_const_smul d (f := fun y : ℝ^2 ↦ y 0) (i := 1) (x := x)
    simp only [smul_eq_mul] at this
    rw [this, partialDeriv_coord]; simp
  rw [h0, sub_zero]

end Factors

/-! ### The norms of `E_{4,m}` at points and pairs -/

section Energy

variable {ν E : ℝ} {W W' : PerturbationState}

/-- The Hölder seminorm of the component `j` of `E_{4,m}` at a pair of the quadrant: if
`E_{4,m}(W₁, W) ≤ E`, then `|W₁ⱼ ψⱼ (x) - W₁ⱼ ψⱼ (z)| gⱼ(x - z) ≤ E / μ_{h,j}`. This is the Hölder
bound of the factor `J` in the cross term. Proof: `μ_{h,j} [W₁ⱼ ψⱼ]_{gⱼ}` is one of the terms of
the maximum `E_{4,m}`. -/
theorem abs_sub_mul_holderGap_le_of_modifiedEnergy₄ (hE0 : 0 ≤ E)
    (hE : modifiedEnergy₄ ν W W' ≤ ENNReal.ofReal E) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) :
    |W.component j x * holderWeight j x - W.component j z * holderWeight j z| *
      holderGap j (x - z) ≤ E / holderScale j := by
  have hμ : (0 : ℝ) < holderScale j := by fin_cases j <;> norm_num [holderScale]
  have h := (holderScale_mul_weightedHolder_le_modifiedEnergy₄ ν W W' j).trans hE
  have h1 := HolderSpace.edist_mul_le_weightedSeminorm (g := holderGap j)
    (f := fun x ↦ W.component j x * holderWeight j x) hx hz
  have h2 := (mul_le_mul' (le_refl (ENNReal.ofReal (holderScale j))) h1).trans h
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_mul (abs_nonneg _),
    ← ENNReal.ofReal_mul hμ.le, ENNReal.ofReal_le_ofReal_iff hE0] at h2
  rw [le_div_iff₀ hμ]; linarith

/-- The modified sup norms of `ξ₁` in `E_{4,m}` at a point of the quadrant: if
`E_{4,m}(W₁, W) ≤ E`, then `|ξ₁| φ_{3,m} ≤ E` and `μ_{g,3} |ξ₁| φ_{g,3,m} ≤ E`. The `η` part of
the cross term uses it on both sides of `|x| = ν/2`. Proof: the two norms are terms of the
maximum `E_{4,m}`. -/
theorem abs_xi_mul_modifiedWeight_le (hE0 : 0 ≤ E)
    (hE : modifiedEnergy₄ ν W W' ≤ ENNReal.ofReal E) {x : ℝ^2} (hx : x ∈ quadrant) :
    |W.xi x| * modifiedDecayWeight ν x ≤ E ∧
      growScale 2 * (|W.xi x| * modifiedGrowWeight ν x) ≤ E := by
  have hd : weightedNorm W.xi (modifiedDecayWeight ν) ≤ modifiedEnergy₄ ν W W' :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  have hg : ENNReal.ofReal (growScale 2) * weightedNorm W.xi (modifiedGrowWeight ν) ≤
      modifiedEnergy₄ ν W W' :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans
      (le_max_right _ _)))
  have hμ : (0 : ℝ) < growScale 2 := by norm_num [growScale]
  have hw0 : 0 ≤ modifiedDecayWeight ν x := componentDecayWeight_nonneg ν 2 x
  have hg0 : 0 ≤ modifiedGrowWeight ν x := componentGrowWeight_nonneg ν 2 x
  refine ⟨?_, ?_⟩
  · have h := abs_mul_le_of_weightedNorm_le hE0 (hd.trans hE) hx
    rwa [abs_mul, abs_of_nonneg hw0] at h
  · have hpt := (mul_le_mul' le_rfl (enorm_le_weightedNorm (f := W.xi)
      (ρ := modifiedGrowWeight ν) hx)).trans (hg.trans hE)
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hμ.le,
      ENNReal.ofReal_le_ofReal_iff hE0, abs_mul, abs_of_nonneg hg0] at hpt
    exact hpt

end Energy

/-! ### The components -/

section Components

variable {P : FrozenProfile} {νb c ε : ℝ} {Ψ : ℝ^2 → ℝ}

/-- The velocity factor of `η` in the comparison disc: `∂ₓδũ₁ = ∂ₓ(u(Ψ) - ū)₁`. -/
private theorem velocityFactor_one_eq (hP : P.Spec) (h : IsProfileVelocityComparison P νb c ε Ψ)
    {x : ℝ^2} (hx : x ∈ quadrant) (hxR : ‖x‖ ≤ 2 * νb + 1) :
    (∂[0] (correctedVelocityDifference P c Ψ 1)) x =
      (∂[0] fun y ↦ rescaledVelocity c Ψ y 1) x - (∂[0] fun y ↦ P.velocity y 1) x :=
  partialDeriv_correctedVelocityDifference_one hP h.contDiff hx.2
    (by linarith [h.le_radius hxR])

/-- The velocity factor of `ξ` in the comparison disc: `∂ᵧδũ₀ = ∂ᵧ(u(Ψ) - ū)₀`. -/
private theorem velocityFactor_zero_eq (hP : P.Spec) (h : IsProfileVelocityComparison P νb c ε Ψ)
    {x : ℝ^2} (hx : x ∈ quadrant) (hxR : ‖x‖ ≤ 2 * νb + 1) :
    (∂[1] (correctedVelocityDifference P c Ψ 0)) x =
      (∂[1] fun y ↦ rescaledVelocity c Ψ y 0) x - (∂[1] fun y ↦ P.velocity y 0) x :=
  partialDeriv_correctedVelocityDifference_zero hP h.contDiff hx.2
    (by linarith [h.le_radius hxR])

/-- **The axis factor of `∂ₓδũ₁`** against the axis part `|x₀|^{-1/2} ψ₁` of the weights of `η`
beyond the unit circle: `|∂ₓδũ₁| |x₀|^{-1/2} ψ₁ ≤ 20 ε`. -/
private theorem abs_velocityFactor_one_mul_axis_le (hP : P.Spec)
    (h : IsProfileVelocityComparison P νb c ε Ψ) {x : ℝ^2} (hx : x ∈ quadrant)
    (hxR : ‖x‖ ≤ 2 * νb + 1) (h1 : 1 ≤ ‖x‖) :
    |(∂[0] (correctedVelocityDifference P c Ψ 1)) x| *
      (|x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x) ≤ 20 * ε := by
  have hε := h.error_nonneg
  have hx0 : 0 < x 0 := hx.1
  have hr : 0 < ‖x‖ := zero_lt_one.trans_le h1
  rw [velocityFactor_one_eq hP h hx hxR]
  have hf := (h.toVelocityPairComparison hP).abs_le_of_foot hx hxR
  have hψ : holderWeight 0 x ≤ 2 * ‖x‖ ^ (-(1 / 6) : ℝ) := by
    have hm := holderWeight_zero_mul_min_le (norm_pos_iff.1 hr)
    rw [min_rpow_eq_of_one_le h1] at hm
    have e : ‖x‖ ^ (1 / 6 : ℝ) * ‖x‖ ^ (-(1 / 6) : ℝ) = 1 := by
      rw [← Real.rpow_add hr]; norm_num
    have hp : 0 ≤ ‖x‖ ^ (-(1 / 6) : ℝ) := by positivity
    calc holderWeight 0 x = holderWeight 0 x * ‖x‖ ^ (1 / 6 : ℝ) * ‖x‖ ^ (-(1 / 6) : ℝ) := by
          rw [mul_assoc, e, mul_one]
      _ ≤ 2 * ‖x‖ ^ (-(1 / 6) : ℝ) := mul_le_mul_of_nonneg_right hm hp
  have hψ0 : 0 ≤ holderWeight 0 x := (holderWeight_pos 0 (norm_pos_iff.1 hr)).le
  have hs : x 0 ^ (1 / 2 : ℝ) * |x 0| ^ (-(1 / 2) : ℝ) = 1 := by
    rw [abs_of_pos hx0, ← Real.rpow_add hx0]; norm_num
  have hρ : (1 + ‖x‖) ^ (1 / 6 : ℝ) * ‖x‖ ^ (-(1 / 6) : ℝ) ≤ 2 := by
    have e1 : (1 + ‖x‖) ^ (1 / 6 : ℝ) ≤ (2 * ‖x‖) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have e2 : (2 * ‖x‖) ^ (1 / 6 : ℝ) * ‖x‖ ^ (-(1 / 6) : ℝ) = (2 : ℝ) ^ (1 / 6 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hr.le, mul_assoc, ← Real.rpow_add hr]; norm_num
    have e3 : (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc (1 + ‖x‖) ^ (1 / 6 : ℝ) * ‖x‖ ^ (-(1 / 6) : ℝ) ≤
          (2 * ‖x‖) ^ (1 / 6 : ℝ) * ‖x‖ ^ (-(1 / 6) : ℝ) :=
          mul_le_mul_of_nonneg_right e1 (by positivity)
      _ ≤ 2 := by rw [e2]; exact e3
  have hA0 : 0 ≤ |x 0| ^ (-(1 / 2) : ℝ) := by positivity
  calc _ ≤ (5 * ε * x 0 ^ (1 / 2 : ℝ) * (1 + ‖x‖) ^ (1 / 6 : ℝ)) *
        (|x 0| ^ (-(1 / 2) : ℝ) * (2 * ‖x‖ ^ (-(1 / 6) : ℝ))) := by gcongr
    _ = 10 * ε * (x 0 ^ (1 / 2 : ℝ) * |x 0| ^ (-(1 / 2) : ℝ)) *
        ((1 + ‖x‖) ^ (1 / 6 : ℝ) * ‖x‖ ^ (-(1 / 6) : ℝ)) := by ring
    _ ≤ 10 * ε * 1 * 2 := by rw [hs]; gcongr
    _ = 20 * ε := by ring

/-- **The sup bounds of the `η` part** `∂ₓδũ₁ ξ₁` with the weights `φ₂`, `φ_{g,2}` of `η`:
inside `|x| = ν/2` by `φ₂ ≲ φ₃`, beyond it by `φ₂ ≲ p₆₅ |x|^{1/7} + |x₀|^{-1/2} ψ₁` with the axis
factor of `∂ₓδũ₁`, with `p = p₉₂ ≤ p₆₅ |x|^{1/7}` and `μ = μ_{g,3}`. -/
private theorem abs_eta_mul_weight_le (hP : P.Spec) (h : IsProfileVelocityComparison P νb c ε Ψ)
    {ν E R : ℝ} {W W' : PerturbationState} (hν : 2 ≤ ν) (hE0 : 0 ≤ E)
    (hE : modifiedEnergy₄ ν W W' ≤ ENNReal.ofReal E) (hR : R ≤ 2 * νb + 1)
    (hW : ∀ x ∈ quadrant, R < ‖x‖ → W.xi x = 0) {x : ℝ^2} (hx : x ∈ quadrant) :
    |(∂[0] (correctedVelocityDifference P c Ψ 1)) x * W.xi x| * decayWeight 1 x ≤
        (4 + 80 / (growCoeff 2 1 : ℝ)) * (E * ε) ∧
      |(∂[0] (correctedVelocityDifference P c Ψ 1)) x * W.xi x| * growWeight 1 x ≤
        64 * (1 / (growScale 2 : ℝ) + 20 / (growCoeff 2 1 : ℝ)) * (E * ε) := by
  have hε := h.error_nonneg
  have hp : (0 : ℝ) < growCoeff 2 1 := by norm_num [growCoeff]
  have hμ : (0 : ℝ) < growScale 2 := by norm_num [growScale]
  have hφ := decayWeight_nonneg 1 x
  have hφg : 0 ≤ growWeight 1 x := (decayWeight_le_growWeight 1 x).trans' hφ
  have hEε : 0 ≤ E * ε := mul_nonneg hE0 hε
  by_cases hxR : R < ‖x‖
  · rw [hW x hx hxR, mul_zero, abs_zero, zero_mul, zero_mul]
    exact ⟨by positivity, by positivity⟩
  push Not at hxR
  have hxR' : ‖x‖ ≤ 2 * νb + 1 := hxR.trans hR
  set a := (∂[0] (correctedVelocityDifference P c Ψ 1)) x with hadef
  have ha : |a| ≤ ε := by
    rw [hadef, velocityFactor_one_eq hP h hx hxR']
    exact (h.close x hx hxR').partialDeriv 0 1
  obtain ⟨hξd, hξg⟩ := abs_xi_mul_modifiedWeight_le hE0 hE hx
  have hξ0 := abs_nonneg (W.xi x)
  rw [abs_mul]
  rcases lt_or_ge ‖x‖ (ν / 2) with hin | hout
  · rw [modifiedDecayWeight_of_lt hin] at hξd
    rw [modifiedGrowWeight_of_lt hin] at hξg
    have hd1 := decayWeight_one_le hx
    have hg1 := growWeight_one_le hx
    have hφ2 := decayWeight_nonneg 2 x
    have hξd' : |W.xi x| * decayWeight 1 x ≤ E := by nlinarith
    have hξg' : |W.xi x| * growWeight 1 x ≤ E / growScale 2 := by
      have hg2 : 0 ≤ growWeight 2 x := (decayWeight_le_growWeight 2 x).trans' hφ2
      have e1 := mul_le_mul_of_nonneg_left hg1 hξ0
      rw [le_div_iff₀ hμ]; nlinarith [mul_nonneg hξ0 hg2]
    constructor
    · calc |a| * |W.xi x| * decayWeight 1 x = |a| * (|W.xi x| * decayWeight 1 x) := by ring
        _ ≤ ε * E := mul_le_mul ha hξd' (by positivity) hε
        _ ≤ (4 + 80 / (growCoeff 2 1 : ℝ)) * (E * ε) := by
            have : 0 ≤ 80 / (growCoeff 2 1 : ℝ) * (E * ε) := by positivity
            nlinarith
    · calc |a| * |W.xi x| * growWeight 1 x = |a| * (|W.xi x| * growWeight 1 x) := by ring
        _ ≤ ε * (E / growScale 2) := mul_le_mul ha hξg' (by positivity) hε
        _ = 1 / (growScale 2 : ℝ) * (E * ε) := by ring
        _ ≤ 64 * (1 / (growScale 2 : ℝ) + 20 / (growCoeff 2 1 : ℝ)) * (E * ε) := by
            have : 0 ≤ 20 / (growCoeff 2 1 : ℝ) * (E * ε) := by positivity
            have : 0 ≤ 1 / (growScale 2 : ℝ) * (E * ε) := by positivity
            nlinarith
  · have h1 : 1 ≤ ‖x‖ := by linarith
    rw [modifiedDecayWeight_of_le hout] at hξd
    rw [modifiedGrowWeight_of_le hout] at hξg
    obtain ⟨hdw, hgw⟩ := decayWeight_one_le_farWeight h1
    set X := |x 0| ^ (-(1 / 2) : ℝ) * holderWeight 0 x with hX
    have hax : |a| * X ≤ 20 * ε := abs_velocityFactor_one_mul_axis_le hP h hx hxR' h1
    have hpF : (growCoeff 2 1 : ℝ) ≤ farWeight 0 x := by
      have hf := farWeight_ge h1 0
      have : (1 : ℝ) ≤ ‖x‖ ^ (1 / 7 : ℝ) := Real.one_le_rpow h1 (by norm_num)
      nlinarith
    have hξp : |W.xi x| ≤ E / growCoeff 2 1 := by
      rw [le_div_iff₀ hp]; nlinarith
    have hF1 : |W.xi x| * farWeight 1 x ≤ E / growScale 2 := by
      rw [le_div_iff₀ hμ]; linarith
    have ha0 := abs_nonneg a
    have hX0 : 0 ≤ X := by
      have := (holderWeight_pos 0 (norm_pos_iff.1 (zero_lt_one.trans_le h1))).le
      positivity
    have hax' : |a| * X * |W.xi x| ≤ 20 * ε * (E / growCoeff 2 1) :=
      mul_le_mul hax hξp hξ0 (by positivity)
    constructor
    · calc |a| * |W.xi x| * decayWeight 1 x ≤ |a| * |W.xi x| * (4 * (farWeight 0 x + X)) :=
            mul_le_mul_of_nonneg_left hdw (by positivity)
        _ = 4 * (|a| * (|W.xi x| * farWeight 0 x)) + 4 * (|a| * X * |W.xi x|) := by ring
        _ ≤ 4 * (ε * E) + 4 * (20 * ε * (E / growCoeff 2 1)) := by
            gcongr
            exact mul_nonneg hξ0 (farWeight_nonneg 0 x)
        _ = (4 + 80 / (growCoeff 2 1 : ℝ)) * (E * ε) := by ring
    · calc |a| * |W.xi x| * growWeight 1 x ≤ |a| * |W.xi x| * (64 * (farWeight 1 x + X)) :=
            mul_le_mul_of_nonneg_left hgw (by positivity)
        _ = 64 * (|a| * (|W.xi x| * farWeight 1 x)) + 64 * (|a| * X * |W.xi x|) := by ring
        _ ≤ 64 * (ε * (E / growScale 2)) + 64 * (20 * ε * (E / growCoeff 2 1)) := by
            gcongr
            exact mul_nonneg hξ0 (farWeight_nonneg 1 x)
        _ = 64 * (1 / (growScale 2 : ℝ) + 20 / (growCoeff 2 1 : ℝ)) * (E * ε) := by ring

/-- `p₈₂ |x|^{α_{g,n}} ≤ φ_{g,2}`. -/
private theorem rpow_le_growWeight_one (x : ℝ^2) :
    2 / 1000 * ‖x‖ ^ (growExponent : ℝ) ≤ growWeight 1 x := by
  have h0 := decayWeight_nonneg 1 x
  have h1 : 0 ≤ ‖x‖ ^ (1 / 4 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have e : growWeight 1 x = decayWeight 1 x + (7 / 100 * ‖x‖ ^ (1 / 4 : ℝ) +
      2 / 1000 * ‖x‖ ^ (growExponent : ℝ)) := by
    simp only [growWeight, Fin.sum_univ_two, growCoeff, growWeightExponent]
    norm_num
  rw [e]
  linarith

/-- **The sup bounds of the `ξ` part** `∂ᵧδũ₀ η₁` with the modified weights of `ξ`:
`φ_{3,m} ≤ 3.8 φ₂` and `φ_{g,3,m} ≤ 3.8 φ_{g,2}` everywhere. -/
private theorem abs_xi_mul_weight_le (hP : P.Spec) (h : IsProfileVelocityComparison P νb c ε Ψ)
    {ν E R : ℝ} {W W' : PerturbationState} (hE0 : 0 ≤ E)
    (hE : modifiedEnergy₄ ν W W' ≤ ENNReal.ofReal E) (hR : R ≤ 2 * νb + 1)
    (hW : ∀ x ∈ quadrant, R < ‖x‖ → W.eta x = 0) {x : ℝ^2} (hx : x ∈ quadrant) :
    |(∂[1] (correctedVelocityDifference P c Ψ 0)) x * W.eta x| * modifiedDecayWeight ν x ≤
        38 / 10 * (E * ε) ∧
      |(∂[1] (correctedVelocityDifference P c Ψ 0)) x * W.eta x| * modifiedGrowWeight ν x ≤
        38 / 10 / (growScale 1 : ℝ) * (E * ε) := by
  have hε := h.error_nonneg
  have hμ : (0 : ℝ) < growScale 1 := by norm_num [growScale]
  have hEε : 0 ≤ E * ε := mul_nonneg hE0 hε
  by_cases hxR : R < ‖x‖
  · rw [hW x hx hxR, mul_zero, abs_zero, zero_mul, zero_mul]
    exact ⟨by positivity, by positivity⟩
  push Not at hxR
  have hxR' : ‖x‖ ≤ 2 * νb + 1 := hxR.trans hR
  set b := (∂[1] (correctedVelocityDifference P c Ψ 0)) x with hbdef
  have hb : |b| ≤ ε := by
    rw [hbdef, velocityFactor_zero_eq hP h hx hxR']
    exact (h.close x hx hxR').partialDeriv 1 0
  obtain ⟨hηd, hηg⟩ := abs_mul_weight_le_of_modifiedEnergy₄ hE0 hE hx 1 (fun h ↦ absurd h
    (by decide))
  simp only [PerturbationState.component_one] at hηd hηg
  have hη0 := abs_nonneg (W.eta x)
  have hmd : modifiedDecayWeight ν x ≤ 38 / 10 * decayWeight 1 x := by
    rcases lt_or_ge ‖x‖ (ν / 2) with hin | hout
    · rw [modifiedDecayWeight_of_lt hin]; exact decayWeight_two_le hx
    · rw [modifiedDecayWeight_of_le hout]; exact (farWeight_le x).1.trans (decayWeight_two_le hx)
  have hmg : modifiedGrowWeight ν x ≤ 38 / 10 * growWeight 1 x := by
    rcases lt_or_ge ‖x‖ (ν / 2) with hin | hout
    · rw [modifiedGrowWeight_of_lt hin]; exact growWeight_two_le hx
    · rw [modifiedGrowWeight_of_le hout]; exact (farWeight_le x).2.trans (growWeight_two_le hx)
  have hηg' : |W.eta x| * growWeight 1 x ≤ E / growScale 1 := by
    rw [le_div_iff₀ hμ]; linarith
  rw [abs_mul]
  constructor
  · calc |b| * |W.eta x| * modifiedDecayWeight ν x ≤
          |b| * |W.eta x| * (38 / 10 * decayWeight 1 x) :=
          mul_le_mul_of_nonneg_left hmd (by positivity)
      _ = 38 / 10 * (|b| * (|W.eta x| * decayWeight 1 x)) := by ring
      _ ≤ 38 / 10 * (ε * E) := mul_le_mul_of_nonneg_left
          (mul_le_mul hb hηd (mul_nonneg hη0 (decayWeight_nonneg 1 x)) hε) (by norm_num)
      _ = 38 / 10 * (E * ε) := by ring
  · calc |b| * |W.eta x| * modifiedGrowWeight ν x ≤
          |b| * |W.eta x| * (38 / 10 * growWeight 1 x) :=
          mul_le_mul_of_nonneg_left hmg (by positivity)
      _ = 38 / 10 * (|b| * (|W.eta x| * growWeight 1 x)) := by ring
      _ ≤ 38 / 10 * (ε * (E / growScale 1)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hb hηg' (mul_nonneg hη0 ((decayWeight_le_growWeight 1 x).trans'
            (decayWeight_nonneg 1 x))) hε) (by norm_num)
      _ = 38 / 10 / (growScale 1 : ℝ) * (E * ε) := by ring

/-- **The `η` part of the cross term in `X₂`.** For `ν ≥ 2`, a profile velocity comparison with
error `ε` inside `|x| ≤ 2 ν_b + 1`, a state with `E_{4,m}(W, W') ≤ E` and `ξ = 0` on the quadrant
beyond `R ≤ 2 ν_b + 1`, the product `∂ₓδũ₁ ξ` is bounded in `X₂` by an explicit constant times
`E ε`. It is the second component in `exists_isComponentBounded_couplingCross`. Proof: the sup
norms by `φ₂ ≲ φ₃` inside `|x| = ν/2` and by `φ₂ ≲ p₆₅ |x|^{1/7} + |x₀|^{-1/2} ψ₁` beyond it,
where the axis factor of `∂ₓδũ₁` pays for the second term; the Hölder seminorm by
`abs_mul_sub_mul_mul_holderGap_le` with `J = ξ ψ₃`. -/
theorem isComponentBounded_couplingCross_one (hP : P.Spec)
    (h : IsProfileVelocityComparison P νb c ε Ψ) {ν E R : ℝ} {W W' : PerturbationState}
    (hν : 2 ≤ ν) (hE0 : 0 ≤ E) (hE : modifiedEnergy₄ ν W W' ≤ ENNReal.ofReal E)
    (hR : R ≤ 2 * νb + 1) (hW : ∀ x ∈ quadrant, R < ‖x‖ → W.xi x = 0) :
    IsComponentBounded ν 1 ((couplingCross P c Ψ W).component 1)
      ((4 + 80 / (growCoeff 2 1 : ℝ) + 64 * (1 / (growScale 2 : ℝ) + 20 / (growCoeff 2 1 : ℝ)) +
        (1 / (holderScale 2 : ℝ) + 35 * holderGapBound 1 * farXiBound)) * (E * ε)) := by
  have hε := h.error_nonneg
  have hp : (0 : ℝ) < growCoeff 2 1 := by norm_num [growCoeff]
  have hμ : (0 : ℝ) < growScale 2 := by norm_num [growScale]
  have hμh : (0 : ℝ) < holderScale 2 := by norm_num [holderScale]
  have hG := holderGapBound_nonneg 1
  have hB : 0 ≤ farXiBound := by unfold farXiBound; linarith [farXiConstant_pos]
  have hEε : 0 ≤ E * ε := mul_nonneg hE0 hε
  have c1 : 0 ≤ 4 + 80 / (growCoeff 2 1 : ℝ) := by positivity
  have c2 : 0 ≤ 64 * (1 / (growScale 2 : ℝ) + 20 / (growCoeff 2 1 : ℝ)) := by positivity
  have c3 : 0 ≤ 1 / (holderScale 2 : ℝ) + 35 * holderGapBound 1 * farXiBound := by positivity
  set a : ℝ^2 → ℝ := ∂[0] (correctedVelocityDifference P c Ψ 1) with hadef
  have hf : (couplingCross P c Ψ W).component 1 = fun x ↦ a x * W.xi x := rfl
  rw [hf]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx z hz hxz ↦ ?_⟩
  · have := (abs_eta_mul_weight_le hP h hν hE0 hE hR hW hx).1
    change |a x * W.xi x| * decayWeight 1 x ≤ _
    nlinarith [mul_nonneg c2 hEε, mul_nonneg c3 hEε]
  · have := (abs_eta_mul_weight_le hP h hν hE0 hE hR hW hx).2
    change |a x * W.xi x| * growWeight 1 x ≤ _
    nlinarith [mul_nonneg c1 hEε, mul_nonneg c3 hEε]
  · -- the Hölder part, with `J = ξ₁ ψ₂ = ξ₁ ψ₃`
    have hfar_bd : ∀ y ∈ quadrant, ‖y‖ ≤ R → |a y| ≤ ε := fun y hy hyR ↦ by
      rw [hadef, velocityFactor_one_eq hP h hy (hyR.trans hR)]
      exact (h.close y hy (hyR.trans hR)).partialDeriv 0 1
    have key := abs_mul_sub_mul_mul_holderGap_le 1 (a := a)
      (J := fun y ↦ W.xi y * holderWeight 1 y) (CJ := farXiBound * E) (E' := E / holderScale 2)
      (R := R) hε (by positivity) (by positivity)
      (fun y hy hyR ↦ by simp only [hW y hy hyR, zero_mul]) hfar_bd
      (fun y hy w hw hyR hwR hy2 hw2 ↦ by
        rw [hadef, velocityFactor_one_eq hP h hy (hyR.trans hR),
          velocityFactor_one_eq hP h hw (hwR.trans hR)]
        exact (h.holder y hy w hw (hyR.trans hR) (hwR.trans hR)).near hy2 hw2 0 1)
      (fun y hy w hw hyR hwR hy1 hw1 ↦ by
        rw [hadef, velocityFactor_one_eq hP h hy (hyR.trans hR),
          velocityFactor_one_eq hP h hw (hwR.trans hR)]
        exact (h.holder y hy w hw (hyR.trans hR) (hwR.trans hR)).far hy1 hw1 0 1)
      (fun y hy ↦ by
        rw [holderWeight_one_eq_two]; exact abs_xi_mul_holderWeight_le hν hE0 hE hy)
      (fun y hy hy1 ↦ by
        rw [holderWeight_one_eq_two]
        refine (abs_xi_mul_holderWeight_le_of_one_le hE0 hE hy hy1).trans ?_
        have e1 : ‖y‖ ^ ((1 / 6 : ℝ) - growExponent) ≤ ‖y‖ ^ (-(1 / 6) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num [growExponent])
        have e2 : farXiConstant ≤ farXiBound := by unfold farXiBound; linarith
        have e3 : 0 ≤ ‖y‖ ^ ((1 / 6 : ℝ) - growExponent) := by positivity
        calc farXiConstant * ‖y‖ ^ ((1 / 6 : ℝ) - growExponent) * E ≤
              farXiBound * ‖y‖ ^ (-(1 / 6) : ℝ) * E := by gcongr
          _ = farXiBound * E * ‖y‖ ^ (-(1 / 6) : ℝ) := by ring)
      (fun y hy w hw _ ↦ by
        have := abs_sub_mul_holderGap_le_of_modifiedEnergy₄ hE0 hE 2 hy hw
        rw [holderWeight_one_eq_two, holderGap_one_eq_two]
        simpa only [PerturbationState.component_two] using this)
      hx hz hxz
    have e : (fun x ↦ a x * W.xi x) x * holderWeight 1 x -
        (fun x ↦ a x * W.xi x) z * holderWeight 1 z =
        a x * (W.xi x * holderWeight 1 x) - a z * (W.xi z * holderWeight 1 z) := by ring
    rw [e]
    refine key.trans ?_
    have : ε * (E / holderScale 2) + 35 * holderGapBound 1 * ε * (farXiBound * E) =
        (1 / (holderScale 2 : ℝ) + 35 * holderGapBound 1 * farXiBound) * (E * ε) := by
      field_simp
    rw [this]
    nlinarith [mul_nonneg c1 hEε, mul_nonneg c2 hEε]

/-- **The `ξ` part of the cross term in `X₃`.** There is `C` such that for a profile velocity
comparison with error `ε` inside `|x| ≤ 2 ν_b + 1`, a state with `E_{4,m}(W, W') ≤ E` and `η = 0`
on the quadrant beyond `R ≤ 2 ν_b + 1`, the product `∂ᵧδũ₀ η` is bounded in `X₃` by `C E ε`. It
is the third component in `exists_isComponentBounded_couplingCross`. Proof: the sup norms by
`φ_{3,m} ≤ 3.8 φ₂` and `φ_{g,3,m} ≤ 3.8 φ_{g,2}`; the Hölder seminorm by
`abs_mul_sub_mul_mul_holderGap_le` with `J = η ψ₂`, which decays like `|y|^{-1/6}` beyond the
unit circle because `φ_{g,2} ≥ p₈₂ |y|^{α_{g,n}}`. -/
theorem exists_isComponentBounded_couplingCross_two (hP : P.Spec) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃νb c ε : ℝ⦄ ⦃Ψ : ℝ^2 → ℝ⦄, IsProfileVelocityComparison P νb c ε Ψ →
      ∀ ⦃ν E R : ℝ⦄ ⦃W W' : PerturbationState⦄, 0 ≤ E →
      modifiedEnergy₄ ν W W' ≤ ENNReal.ofReal E → R ≤ 2 * νb + 1 →
      (∀ x ∈ quadrant, R < ‖x‖ → W.eta x = 0) →
      IsComponentBounded ν 2 ((couplingCross P c Ψ W).component 2) (C * (E * ε)) := by
  obtain ⟨Kw, hKw, hcmp⟩ := exists_weight_comparisons
  have hμ : (0 : ℝ) < growScale 1 := by norm_num [growScale]
  have hμh : (0 : ℝ) < holderScale 1 := by norm_num [holderScale]
  have hG := holderGapBound_nonneg 2
  have c1 : 0 ≤ (38 / 10 : ℝ) := by norm_num
  have c2 : 0 ≤ 38 / 10 / (growScale 1 : ℝ) := by positivity
  have c3 : 0 ≤ 1 / (holderScale 1 : ℝ) + 35 * holderGapBound 2 * ((3000 + Kw) /
      (growScale 1 : ℝ)) := by positivity
  refine ⟨38 / 10 + 38 / 10 / (growScale 1 : ℝ) + (1 / (holderScale 1 : ℝ) +
    35 * holderGapBound 2 * ((3000 + Kw) / (growScale 1 : ℝ))), by positivity,
    fun νb c ε Ψ h ν E R W W' hE0 hE hR hW ↦ ?_⟩
  have hε := h.error_nonneg
  have hEε : 0 ≤ E * ε := mul_nonneg hE0 hε
  set b : ℝ^2 → ℝ := ∂[1] (correctedVelocityDifference P c Ψ 0) with hbdef
  have hf : (couplingCross P c Ψ W).component 2 = fun x ↦ b x * W.eta x := rfl
  rw [hf]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx z hz hxz ↦ ?_⟩
  · have := (abs_xi_mul_weight_le hP h hE0 hE hR hW hx).1
    change |b x * W.eta x| * modifiedDecayWeight ν x ≤ _
    nlinarith [mul_nonneg c2 hEε, mul_nonneg c3 hEε]
  · have := (abs_xi_mul_weight_le hP h hE0 hE hR hW hx).2
    change |b x * W.eta x| * modifiedGrowWeight ν x ≤ _
    nlinarith [mul_nonneg c1 hEε, mul_nonneg c3 hEε]
  · -- the Hölder part, with `J = η₁ ψ₂`
    have hηg : ∀ y ∈ quadrant, |W.eta y| * growWeight 1 y ≤ E / growScale 1 := fun y hy ↦ by
      obtain ⟨-, hg⟩ := abs_mul_weight_le_of_modifiedEnergy₄ hE0 hE hy 1 (fun h ↦ absurd h
        (by decide))
      simp only [PerturbationState.component_one] at hg
      rw [le_div_iff₀ hμ]; linarith
    have hfar_bd : ∀ y ∈ quadrant, ‖y‖ ≤ R → |b y| ≤ ε := fun y hy hyR ↦ by
      rw [hbdef, velocityFactor_zero_eq hP h hy (hyR.trans hR)]
      exact (h.close y hy (hyR.trans hR)).partialDeriv 1 0
    have hJ : ∀ y ∈ quadrant, 1 ≤ ‖y‖ →
        |W.eta y * holderWeight 1 y| ≤ 3000 * (E / growScale 1) * ‖y‖ ^ (-(1 / 6) : ℝ) := by
      intro y hy hy1
      have hr : 0 < ‖y‖ := zero_lt_one.trans_le hy1
      have hψ := (Euler.BoundaryBlowup.holderWeight_bounds 1 (norm_pos_iff.1 hr)).2.1
      have hψ0 := (holderWeight_pos 1 (norm_pos_iff.1 hr)).le
      have e1 : ‖y‖ ^ (-(5 / 2) : ℝ) ≤ ‖y‖ ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
      have hgw := rpow_le_growWeight_one y
      have hα : 0 < ‖y‖ ^ (growExponent : ℝ) := Real.rpow_pos_of_pos hr _
      have hsplit : ‖y‖ ^ (1 / 6 : ℝ) = ‖y‖ ^ (-(1 / 6) : ℝ) * ‖y‖ ^ (growExponent : ℝ) *
          ‖y‖ ^ ((1 / 3 : ℝ) - growExponent) := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf
      have hsm : ‖y‖ ^ ((1 / 3 : ℝ) - growExponent) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num [growExponent])
      have hη := hηg y hy
      have hη0 := abs_nonneg (W.eta y)
      rw [abs_mul, abs_of_nonneg hψ0]
      have hm : |W.eta y| * ‖y‖ ^ (growExponent : ℝ) ≤ 500 * (E / growScale 1) := by
        nlinarith [mul_le_mul_of_nonneg_left hgw hη0]
      have hp6 : 0 ≤ ‖y‖ ^ (-(1 / 6) : ℝ) := by positivity
      calc |W.eta y| * holderWeight 1 y ≤ |W.eta y| * (6 * ‖y‖ ^ (1 / 6 : ℝ)) := by
            gcongr; linarith
        _ = 6 * ‖y‖ ^ (-(1 / 6) : ℝ) * (|W.eta y| * ‖y‖ ^ (growExponent : ℝ)) *
            ‖y‖ ^ ((1 / 3 : ℝ) - growExponent) := by rw [hsplit]; ring
        _ ≤ 6 * ‖y‖ ^ (-(1 / 6) : ℝ) * (500 * (E / growScale 1)) * 1 := by
            gcongr
        _ = 3000 * (E / growScale 1) * ‖y‖ ^ (-(1 / 6) : ℝ) := by ring
    have key := abs_mul_sub_mul_mul_holderGap_le 2 (a := b)
      (J := fun y ↦ W.eta y * holderWeight 1 y) (CJ := (3000 + Kw) * (E / growScale 1))
      (E' := E / holderScale 1) (R := R) hε (by positivity) (by positivity)
      (fun y hy hyR ↦ by simp only [hW y hy hyR, zero_mul]) hfar_bd
      (fun y hy w hw hyR hwR hy2 hw2 ↦ by
        rw [hbdef, velocityFactor_zero_eq hP h hy (hyR.trans hR),
          velocityFactor_zero_eq hP h hw (hwR.trans hR)]
        exact (h.holder y hy w hw (hyR.trans hR) (hwR.trans hR)).near hy2 hw2 1 0)
      (fun y hy w hw hyR hwR hy1 hw1 ↦ by
        rw [hbdef, velocityFactor_zero_eq hP h hy (hyR.trans hR),
          velocityFactor_zero_eq hP h hw (hwR.trans hR)]
        exact (h.holder y hy w hw (hyR.trans hR) (hwR.trans hR)).far hy1 hw1 1 0)
      (fun y hy ↦ by
        have hy0 : y ≠ 0 := Boussinesq.BoundaryBlowup.ne_zero_of_mem_quadrant hy
        have hψ0 := (holderWeight_pos 1 hy0).le
        have hc := (hcmp y hy).2.2.1
        rw [abs_mul, abs_of_nonneg hψ0]
        have hη := hηg y hy
        have hη0 := abs_nonneg (W.eta y)
        have : |W.eta y| * holderWeight 1 y ≤ Kw * (|W.eta y| * growWeight 1 y) := by
          nlinarith [mul_le_mul_of_nonneg_left hc hη0]
        have hEμ : 0 ≤ E / growScale 1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hη hKw])
      (fun y hy hy1 ↦ (hJ y hy hy1).trans (by
        have hEμ : 0 ≤ E / growScale 1 := by positivity
        have : 0 ≤ ‖y‖ ^ (-(1 / 6) : ℝ) := by positivity
        nlinarith [mul_nonneg (mul_nonneg hKw hEμ) this]))
      (fun y hy w hw _ ↦ by
        have := abs_sub_mul_holderGap_le_of_modifiedEnergy₄ hE0 hE 1 hy hw
        rw [← holderGap_one_eq_two]
        simpa only [PerturbationState.component_one] using this)
      hx hz hxz
    have e : (fun x ↦ b x * W.eta x) x * holderWeight 2 x -
        (fun x ↦ b x * W.eta x) z * holderWeight 2 z =
        b x * (W.eta x * holderWeight 1 x) - b z * (W.eta z * holderWeight 1 z) := by
      rw [← holderWeight_one_eq_two]; ring
    rw [e]
    refine key.trans ?_
    have : ε * (E / holderScale 1) +
        35 * holderGapBound 2 * ε * ((3000 + Kw) * (E / growScale 1)) =
        (1 / (holderScale 1 : ℝ) + 35 * holderGapBound 2 * ((3000 + Kw) / (growScale 1 : ℝ))) *
          (E * ε) := by
      field_simp
    rw [this]
    nlinarith [mul_nonneg c1 hEε, mul_nonneg c2 hEε]

end Components

/-! ### The cross term at the comparison times -/

section Main

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- The `η` part of the cross term with an existential constant. -/
private theorem exists_isComponentBounded_couplingCross_one (hP : P.Spec) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃νb c ε : ℝ⦄ ⦃Ψ : ℝ^2 → ℝ⦄, IsProfileVelocityComparison P νb c ε Ψ →
      ∀ ⦃ν E R : ℝ⦄ ⦃W W' : PerturbationState⦄, 2 ≤ ν → 0 ≤ E →
      modifiedEnergy₄ ν W W' ≤ ENNReal.ofReal E → R ≤ 2 * νb + 1 →
      (∀ x ∈ quadrant, R < ‖x‖ → W.xi x = 0) →
      IsComponentBounded ν 1 ((couplingCross P c Ψ W).component 1) (C * (E * ε)) := by
  have hp : (0 : ℝ) < growCoeff 2 1 := by norm_num [growCoeff]
  have hμ : (0 : ℝ) < growScale 2 := by norm_num [growScale]
  have hμh : (0 : ℝ) < holderScale 2 := by norm_num [holderScale]
  have hG := holderGapBound_nonneg 1
  have hB : 0 ≤ farXiBound := by unfold farXiBound; linarith [farXiConstant_pos]
  exact ⟨_, by positivity, fun _ _ _ _ h _ _ _ _ _ hν hE0 hE hR hW ↦
    isComponentBounded_couplingCross_one hP h hν hE0 hE hR hW⟩

/-- **The profile velocity differences in the couplings of `η` and `ξ`** (Part I, Sections
6.4.8 and 6.4.9): from `P.Spec` and the certificate bundle, for `γ ≤ 1/32` there are `K` and `ν₁`
such that at every comparison time of a bootstrap history with `ν ≥ ν₁` and `δ ≤ ν₁⁻¹`, the cross
term `couplingCross P c Ψ̄ W₁ = (0, ∂ₓδũ₁ ξ₁, ∂ᵧδũ₀ η₁)` is `K (δ + ν^{-γ})`-bounded in every `Xᵢ`.
It is one of the four terms of the coupling difference in `exists_couplingComparison`. The
velocity comparisons are taken inside `|x| ≤ 2 S(t) + 1`, which contains the support of `W₁`
(`exists_profileVelocityComparison`, `exists_profileVelocityHolderComparison`), and the
components of `W₁` are bounded by `E_{4,m} ≤ E_*`. Proof: the two comparisons give
`IsProfileVelocityComparison` with an error `K_ε (δ + ν^{-γ})`; the two component theorems
apply with `E = E_*` and `R = 2 S(t)`; the vorticity component of the cross term is zero. -/
theorem exists_isComponentBounded_couplingCross (hP : P.Spec) (C : Certificates P D B)
    {χ : ℝ → ℝ} {ν₂ γ : ℝ} (hγ : γ ≤ 1 / 32) :
    ∃ K ν₁, 0 ≤ K ∧ 0 < ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t → ∀ i,
        IsComponentBounded ν i
          ((couplingCross P (S.scale t) (S.profileStream t) (S.remainder t)).component i)
          (K * (δ + ν ^ (-γ))) := by
  -- the two comparisons of the profile velocities and the two component bounds
  obtain ⟨Kv, νv, hKv, hνv, hvel⟩ := exists_profileVelocityComparison (D := D) hP (χ := χ)
    (ν₂ := ν₂) hγ
  obtain ⟨Kh, νh, hKh, hνh, hhol⟩ := exists_profileVelocityHolderComparison (D := D) (B := B)
    hP (χ := χ) (ν₂ := ν₂) (by linarith : γ ≤ 1 / 4)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_isComponentBounded_couplingCross_one hP
  obtain ⟨C₂, hC₂, h₂⟩ := exists_isComponentBounded_couplingCross_two hP
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = (energyThreshold : ℝ) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  obtain ⟨Kε, hKε⟩ : ∃ Kε : ℝ, Kε = Kv + Kh + 1 := ⟨_, rfl⟩
  have hKε1 : 1 ≤ Kε := by rw [hKε]; linarith
  -- one threshold for the comparisons, the smallness of the scale and the support of the modes
  obtain ⟨ν₁, hν₁⟩ : ∃ ν₁ : ℝ,
      ν₁ = max (max νv νh) (max 1024 (4 * max B.spaceTime.support 0 + 1)) := ⟨_, rfl⟩
  have hν₁k : (1024 : ℝ) ≤ ν₁ := by rw [hν₁]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hν₁v : νv ≤ ν₁ := by rw [hν₁]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hν₁h : νh ≤ ν₁ := by rw [hν₁]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hν₁L : 4 * max B.spaceTime.support 0 + 1 ≤ ν₁ := by
    rw [hν₁]; exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨(C₁ + C₂) * (E * Kε), ν₁, by positivity, by linarith,
    fun ν hν δ hδ S t ht i ↦ ?_⟩
  have hνL : 4 * B.spaceTime.support < ν := by
    linarith [le_max_left B.spaceTime.support 0]
  have hδv : δ ≤ νv⁻¹ := hδ.trans (inv_anti₀ (by linarith) hν₁v)
  have hδh : δ ≤ νh⁻¹ := hδ.trans (inv_anti₀ (by linarith) hν₁h)
  have hδ1024 : δ ≤ 1 / 1024 := by
    have := hδ.trans (inv_anti₀ (by norm_num) hν₁k)
    simpa using this
  have hν0 : 0 < ν := by linarith
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hIP := hS.isSupportedRescaledStream_profile hP (by linarith) ht.mem
  have hc : 0 < S.scale t := hIP.scale_pos
  have hcS : S.scale t * (1 + S.support t) < δ :=
    (hS.support t ht.mem).trans_le (min_le_left _ _)
  have hσ0 : 0 ≤ ν ^ (-γ) := Real.rpow_nonneg hν0.le _
  have hσδ : δ ≤ δ + ν ^ (-γ) := by linarith
  have hσε : δ + ν ^ (-γ) ≤ Kε * (δ + ν ^ (-γ)) :=
    le_mul_of_one_le_left (by linarith) hKε1
  have hKv' : Kv * (δ + ν ^ (-γ)) ≤ Kε * (δ + ν ^ (-γ)) :=
    mul_le_mul_of_nonneg_right (by rw [hKε]; linarith) (by linarith)
  have hKh' : Kh * (δ + ν ^ (-γ)) ≤ Kε * (δ + ν ^ (-γ)) :=
    mul_le_mul_of_nonneg_right (by rw [hKε]; linarith) (by linarith)
  have h512 : 512 * S.scale t * (S.support t + 1) ≤ 1 := by linarith
  -- the comparison of the profile velocities inside `|x| ≤ 2 S(t) + 1`, with the error `K_ε σ`
  have hcomp : IsProfileVelocityComparison P (S.support t) (S.scale t) (Kε * (δ + ν ^ (-γ)))
      (S.profileStream t) :=
    { scale_pos := hc
      scale_le := h512
      scale_le_error := by linarith
      contDiff := hIP.stream.contDiff
      odd := hIP.stream.odd
      close := fun x hx hxR ↦ by
        have hxc : ‖x‖ < cutoffRadius (S.scale t) 4 := by
          rw [cutoffRadius, show (4 : ℝ) ^ 4 * S.scale t = 256 * S.scale t by norm_num,
            inv_eq_one_div, lt_div_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right hxR (by positivity : (0 : ℝ) ≤ 256 * S.scale t)
          linarith
        exact ((hvel ν (hν₁v.trans hν) δ hδv S t ht).1 x hx hxc).mono hKv' hx.1.le hx.2.le
      rate := (hvel ν (hν₁v.trans hν) δ hδv S t ht).2.trans hKv'
      holder := fun x hx z hz hxR hzR ↦ by
        have hact : 2 * S.support t + 1 ≤ S.activeRadius B t := by
          unfold SplitHistory.activeRadius
          linarith [le_max_right B.spaceTime.support 0]
        exact IsVelocityHolderClose.mono (hhol ν (hν₁h.trans hν) δ hδh S t ht x hx z hz
          (hxR.trans hact) (hzR.trans hact)) hKh' }
  -- the energy bounds `W₁`, and `W₁` vanishes on the quadrant beyond `2 S(t)`
  have hE : modifiedEnergy₄ ν (S.remainder t) (S.perturbation P χ ν t) ≤ ENNReal.ofReal E := by
    have h := ht.energy_le
    rw [hEdef]
    exact h
  have hW : ∀ j, ∀ x ∈ quadrant, 2 * S.support t < ‖x‖ → (S.remainder t).component j x = 0 :=
    fun j x hx hxS ↦ hS.remainder_eq_zero C.spaceTime hνL hν0 ht.mem hx.2 hxS j
  have hR : 2 * S.support t ≤ 2 * S.support t + 1 := by linarith
  have hfin : ∀ C' : ℝ, 0 ≤ C' → C' ≤ C₁ + C₂ →
      C' * (E * (Kε * (δ + ν ^ (-γ)))) ≤ (C₁ + C₂) * (E * Kε) * (δ + ν ^ (-γ)) := by
    intro C' h0 h1
    have : 0 ≤ E * (Kε * (δ + ν ^ (-γ))) := by positivity
    calc C' * (E * (Kε * (δ + ν ^ (-γ)))) ≤ (C₁ + C₂) * (E * (Kε * (δ + ν ^ (-γ)))) :=
          mul_le_mul_of_nonneg_right h1 this
      _ = (C₁ + C₂) * (E * Kε) * (δ + ν ^ (-γ)) := by ring
  -- the three components: the vorticity component is zero, the other two are the two parts
  fin_cases i
  · exact IsComponentBounded.zero (by positivity)
  · exact (h₁ hcomp (by linarith) hE0 hE hR (fun x hx hxS ↦ hW 2 x hx hxS)).mono
      (hfin C₁ hC₁ (by linarith))
  · exact (h₂ hcomp hE0 hE hR (fun x hx hxS ↦ hW 1 x hx hxS)).mono (hfin C₂ hC₂ (by linarith))

end Main

end Euler.BoundaryBlowup
