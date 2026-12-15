/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.FarFieldWeights

/-!
# Ratios of the energy weights

## Motivation

How large are the ratios of the weights of the energy that the bounds of the forcing contain? This
module proves constants for them, on the quadrant or beyond the radius `2^{45}`; the far-field
form of the stability conditions needs them (step 4 of the outline, the bootstrap; question
`bb-steps`).

## The idea

The decaying-weight and growing-weight bounds (D.2)-(D.3), (D.5) and (D.7)-(D.9) of Chen and Hou,
Part I, Appendix D.1, contain the ratios `φᵢ/φⱼ`, `φ₄/φⱼ` and the transfer weights `W_{j,g,i}` of
(D.8). On the quadrant, or in the far field `|x| ≥ 2^{45}`, they are bounded by constants
(Supplement I (8.30), (8.56)), by comparing the weights term by term. Every weight is a sum of
terms `c |x₁|^a |x|^b` with nonnegative coefficients, and there are two cases.

* Two weights with the same exponents, such as `φ₂` and `φ₃`: if every coefficient of the first is
  at most `μ` times the coefficient of the second, the first weight is at most `μ` times the
  second at every point (`PDE.Analysis.axialPowerSum_le_mul_of_le`).
* Two weights with different exponents, such as `φ₁` and `φ₂`: each term of the first is matched
  with a term of the second whose power of `|x₁|` is not larger and whose degree is not smaller.
  Since `|x₁| ≤ |x|`, for `|x| ≥ R` the first term is at most a power of `R` with a nonpositive
  exponent times the second, and the sum of these factors bounds the ratio
  (`PDE.Analysis.axialPowerSum_le_mul_axialPowerSum`). With `R = 2^{45}` the powers of `R` are
  bounded by powers of two.

A transfer weight is at most a ratio of growing weights, `W_{j,g,i} ≤ φ_{g,i}/(μ_{g,j} φ_{g,j})`
(`growRatio_le_div`), which reduces the bounds of the transfer weights to the two cases.

The constants are upper bounds, not limits. Along a fixed ray off the axis `φ₃/φ₂ → 2.39`,
`φ₂/φ₃ → 1/2.39`, `μ_{g,2} W_{3,g,2} → 5/11` and `μ_{g,3} W_{2,g,3} → 2.2` (from above), the
ratios of the coefficients of the terms of largest degree. Near the axis and for large `|x|` the
ratio `φ₄/φ₂` approaches the ratio `0.2/(0.198 · 0.917)` of the coefficients of
`|x₁|^{-1/2} |x|^{-1/6}`. Near the axis other terms can dominate, so the limits along rays are not
uniform. These limits are not proved here; the theorems are bounds at every point of the region.

## Main results

The weights are those of Part I, Appendix C.1, and each bound holds at all points of its region.

* `decayWeight_one_le`, `decayWeight_two_le`: `φ₂ ≤ φ₃/1.71` and `φ₃ ≤ 3.8 φ₂` (all points of the
  quadrant).
* `growWeight_one_le`, `growWeight_two_le`: `φ_{g,2} ≤ φ_{g,3}/1.71` and `φ_{g,3} ≤ 3.8 φ_{g,2}`
  (all points of the quadrant).
* `decayWeight_zero_le_far`, `axisWeight_le_far`, `growWeight_zero_le_far`:
  `φ₁ ≤ 1.2 · 10⁻³ φ₂`, `φ₄ ≤ 1.1017 φ₂` and `φ_{g,1} ≤ 0.1223 φ_{g,2}` (all points of the
  quadrant with `|x| ≥ 2^{45}`).
* `growRatio_le_div`: `W_{j,g,i} ≤ φ_{g,i}/(μ_{g,j} φ_{g,j})` (all points of the quadrant).
* `growScale_mul_growRatio_two_one_le`, `growScale_mul_growRatio_one_two_le`:
  `μ_{g,2} W_{3,g,2} ≤ 1/1.71` and `μ_{g,3} W_{2,g,3} ≤ 3.8` (all points of the quadrant).
* `growScale_mul_growRatio_one_zero_le_far`: `μ_{g,1} W_{2,g,1} ≤ 0.008` (all points of the
  quadrant with `|x| ≥ 2^{45}`).

## Relations

The weights are sums of power terms by `decayWeight_eq_axialPowerSum` and
`growWeight_eq_axialPowerSum` (`Stability/WeightPowerSums.lean`) and
`axisWeight_eq_axialPowerSum` (`Stability/FarFieldWeights.lean`), with the coefficients and
exponents of `Interfaces/Parameters.lean`. The two comparisons are
`PDE.Analysis.axialPowerSum_le_mul_of_le` and `PDE.Analysis.axialPowerSum_le_mul_axialPowerSum` of
PDEAtlas, with `PDE.Analysis.rpow_le_inv_two_pow` for the powers of the radius. The transfer
weight `growRatio` is defined in `Interfaces/GrowingWeightLinks.lean`. The bound
`μ_{g,i} W_{i,g,i} ≤ 1` on the quadrant is `growScale_mul_growRatio_self_le_one`
(`Stability/GrowingWeights.lean`).

The constants are the entries of `decayRatioBound`, `axisRatioBound` and `growRatioBound`
(`Interfaces/FarFieldCertificates.lean`). `Stability/FarFieldInequalities.lean` uses
`decayWeight_zero_le_far`, `decayWeight_one_le`, `decayWeight_two_le`, `axisWeight_le_far` and the
three bounds of the transfer weights for the far-field values of the bounds (D.2), (D.3), (D.5),
(D.7) and (D.9). For 3D Euler, `decayWeight_le_four_mul` and
`growScale_mul_growWeight_le_four_mul`
(`EulerBlowup/Boundary/Stability/OnePointBounds.lean`) and
`EulerBlowup/Boundary/Stability/CouplingCross.lean` use `decayWeight_one_le`,
`decayWeight_two_le`, `growWeight_one_le` and `growWeight_two_le`. `growWeight_zero_le_far` and
`growRatio_le_div` are used only in this module, for the bounds of the transfer weights.

## What stays open

Nothing in this module. The regions matter: the three far-field constants are proved for
`|x| ≥ 2^{45}` only. Closer to the origin no constant for `φ₁/φ₂`, `φ₄/φ₂` and `φ_{g,1}/φ_{g,2}`
is proved; there the bounds of the forcing enter through tables, which are hypotheses
(`BoxCertificates`).

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Appendix C.1, (C.3)-(C.4),
  Appendix D.1, (D.8), and Supplementary material I, Sections 8.3.1 and 8.6.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE.Analysis

set_option linter.missingDocs true

/-- `φ₂ ≤ (1/1.71) φ₃` on the quadrant: the coefficients of `φ₃` are those of `φ₂` times
`(2.5, 2, 3.8, 1.71, 2.39)`, (C.3). It bounds the coupling factor `φ₂/φ₃` of (D.2) by a constant.
Proof: the two weights have the same exponents, and each coefficient of `φ₂` is at most `1/1.71`
times that of `φ₃` (`PDE.Analysis.axialPowerSum_le_mul_of_le`). -/
theorem decayWeight_one_le {x : ℝ^2} (hx : x ∈ quadrant) :
    decayWeight 1 x ≤ 100 / 171 * decayWeight 2 x := by
  rw [decayWeight_eq_axialPowerSum, decayWeight_eq_axialPowerSum]
  have he : (fun k ↦ (decayExponent 2 k : ℝ)) = fun k ↦ (decayExponent 1 k : ℝ) := by
    funext k; fin_cases k <;> rfl
  rw [he]
  refine axialPowerSum_le_mul_of_le (j := 0) _ _ _ (fun k ↦ ?_) hx.1.ne'
  fin_cases k <;> norm_num [decayCoeff]

/-- `φ₃ ≤ 3.8 φ₂` on the quadrant, (C.3). It bounds the coupling factor `φ₃/φ₂` of (D.2) by a
constant. Proof: as for `decayWeight_one_le`, with the largest ratio `3.8` of the coefficients. -/
theorem decayWeight_two_le {x : ℝ^2} (hx : x ∈ quadrant) :
    decayWeight 2 x ≤ 38 / 10 * decayWeight 1 x := by
  rw [decayWeight_eq_axialPowerSum, decayWeight_eq_axialPowerSum]
  have he : (fun k ↦ (decayExponent 2 k : ℝ)) = fun k ↦ (decayExponent 1 k : ℝ) := by
    funext k; fin_cases k <;> rfl
  rw [he]
  refine axialPowerSum_le_mul_of_le (j := 0) _ _ _ (fun k ↦ ?_) hx.1.ne'
  fin_cases k <;> norm_num [decayCoeff]

/-- **`φ₁/φ₂` in the far field**: for `|x| ≥ 2^45` in the quadrant, `φ₁ ≤ 1.2 · 10⁻³ φ₂`; the
terms of `φ₁` are matched with `p₅₃ |x₁|^{-1/2} |x|^{-1/6}` and `p₅₅ |x|^{1/7}`. It bounds the
coupling factor `φ₁/φ₂` of (D.2) in the far field. Proof: each term of `φ₁` is compared with its
matched term of `φ₂` (`PDE.Analysis.axialPowerSum_le_mul_axialPowerSum`); the quotient of two
matched terms is a coefficient ratio times a negative power of `|x|`, which is largest at
`|x| = 2^45`, and the sum of these values is below `1.2 · 10⁻³`. -/
theorem decayWeight_zero_le_far {x : ℝ^2} (hx : x ∈ quadrant) (hxR : 2 ^ 45 ≤ ‖x‖) :
    decayWeight 0 x ≤ 12 / 10000 * decayWeight 1 x := by
  have hR0 : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hxR
  have hw := decayWeight_pos 1 hx
  simp only [decayWeight_eq_axialPowerSum] at hw ⊢
  refine (axialPowerSum_le_mul_axialPowerSum (j := 0) ![2, 2, 2, 4, 4] ?_ ?_ ?_ ?_ ?_ hR0
    le_rfl hx.1.ne').trans (mul_le_mul_of_nonneg_right ?_ hw.le)
  · intro k; fin_cases k <;> norm_num [decayCoeff]
  · intro k; fin_cases k <;> norm_num [decayCoeff]
  · intro k; fin_cases k <;> norm_num [decayCoeff]
  · intro k; fin_cases k <;> norm_num [decayCoeff, decayAxialExponent]
  · intro k; fin_cases k <;> norm_num [decayCoeff, decayAxialExponent, decayExponent]
  · simp only [Fin.sum_univ_five]
    norm_num [decayCoeff, decayAxialExponent, decayExponent]
    have h₁ : ‖x‖ ^ (-(67 / 30) : ℝ) ≤ ((2 : ℝ) ^ 100)⁻¹ :=
      rpow_le_inv_two_pow hxR (by norm_num) (by norm_num)
    have h₂ : ‖x‖ ^ (-(1 / 3) : ℝ) ≤ ((2 : ℝ) ^ 15)⁻¹ :=
      rpow_le_inv_two_pow hxR (by norm_num) (by norm_num)
    have h₃ : ‖x‖ ^ (-(13 / 42) : ℝ) ≤ ((2 : ℝ) ^ 13)⁻¹ :=
      rpow_le_inv_two_pow hxR (by norm_num) (by norm_num)
    norm_num at h₁ h₂ h₃
    linarith

/-- **`φ₄/φ₂` in the far field**: for `|x| ≥ 2^45` in the quadrant, `φ₄ ≤ 1.1017 φ₂`; the terms
of `φ₄` are matched with `p₅₃ |x₁|^{-1/2} |x|^{-1/6}`, whose coefficient ratio
`0.2/(0.198 · 0.917) = 1.10153` is approached near the axis; the term `0.5 |x|^{-1/2}` of `ψ₁`
adds `(0.5/p₅₃) |x|^{-1/3} ≤ 8.5 · 10⁻⁵` at `|x| ≥ 2^45`. It bounds the coupling factor `φ₄/φ₂`
of (D.5) in the far field. Proof: as for `decayWeight_zero_le_far`: the last term of `φ₄` has
the exponents of its matched term, and the other terms are smaller by negative powers of `|x|`,
bounded at `|x| = 2^45`. -/
theorem axisWeight_le_far {x : ℝ^2} (hx : x ∈ quadrant) (hxR : 2 ^ 45 ≤ ‖x‖) :
    axisWeight x ≤ 11017 / 10000 * decayWeight 1 x := by
  have hR0 : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hxR
  have hw := decayWeight_pos 1 hx
  simp only [axisWeight_eq_axialPowerSum, decayWeight_eq_axialPowerSum] at hw ⊢
  refine (axialPowerSum_le_mul_axialPowerSum (j := 0) ![2, 2, 2, 2] ?_ ?_ ?_ ?_ ?_ hR0
    le_rfl hx.1.ne').trans (mul_le_mul_of_nonneg_right ?_ hw.le)
  · intro k; fin_cases k <;> norm_num [holderWeightCoeff]
  · intro k; fin_cases k <;> norm_num [decayCoeff]
  · intro k; fin_cases k <;> norm_num [holderWeightCoeff, decayCoeff]
  · intro k; fin_cases k <;> norm_num [holderWeightCoeff, decayAxialExponent]
  · intro k; fin_cases k <;>
      norm_num [holderWeightCoeff, holderWeightExponent, decayAxialExponent, decayExponent]
  · simp only [Fin.sum_univ_four]
    norm_num [holderWeightCoeff, holderWeightExponent, decayCoeff, decayAxialExponent,
      decayExponent]
    have h₁ : ‖x‖ ^ (-(11 / 6) : ℝ) ≤ ((2 : ℝ) ^ 82)⁻¹ :=
      rpow_le_inv_two_pow hxR (by norm_num) (by norm_num)
    have h₂ : ‖x‖ ^ (-(1 / 3) : ℝ) ≤ ((2 : ℝ) ^ 15)⁻¹ :=
      rpow_le_inv_two_pow hxR (by norm_num) (by norm_num)
    norm_num at h₁ h₂
    linarith

/-- The growing weights `φ_{g,2}` and `φ_{g,3}` have the same exponents. -/
private theorem growTermExponent_two : growTermExponent 2 = growTermExponent 1 := by
  funext k; rcases k with k | k <;> fin_cases k <;> rfl

/-- `φ_{g,2} ≤ (1/1.71) φ_{g,3}` on the quadrant: the coefficients of `φ_{g,3}` are those of
`φ_{g,2}` times `(2.5, 2, 3.8, 1.71, 2.39, 2.2, 2.2)`, (C.3)-(C.4). Proof: the two weights have
the same exponents, and each coefficient of `φ_{g,2}` is at most `1/1.71` times that of
`φ_{g,3}`. -/
theorem growWeight_one_le {x : ℝ^2} (hx : x ∈ quadrant) :
    growWeight 1 x ≤ 100 / 171 * growWeight 2 x := by
  rw [growWeight_eq_axialPowerSum, growWeight_eq_axialPowerSum, growTermExponent_two]
  refine axialPowerSum_le_mul_of_le (j := 0) _ _ _ (fun k ↦ ?_) hx.1.ne'
  rcases k with k | k <;> fin_cases k <;> norm_num [growTermCoeff, decayCoeff, growCoeff]

/-- `φ_{g,3} ≤ 3.8 φ_{g,2}` on the quadrant, (C.3)-(C.4). Proof: as for `growWeight_one_le`, with
the largest ratio `3.8` of the coefficients. -/
theorem growWeight_two_le {x : ℝ^2} (hx : x ∈ quadrant) :
    growWeight 2 x ≤ 38 / 10 * growWeight 1 x := by
  rw [growWeight_eq_axialPowerSum, growWeight_eq_axialPowerSum, growTermExponent_two]
  refine axialPowerSum_le_mul_of_le (j := 0) _ _ _ (fun k ↦ ?_) hx.1.ne'
  rcases k with k | k <;> fin_cases k <;> norm_num [growTermCoeff, decayCoeff, growCoeff]

/-- **`φ_{g,1}/φ_{g,2}` in the far field**: for `|x| ≥ 2^45` in the quadrant,
`φ_{g,1} ≤ 0.1223 φ_{g,2}`; the terms of `φ_{g,1}` are matched with `p₅₃ |x₁|^{-1/2} |x|^{-1/6}`
and `p₈₂ |x|^{α_{g,n}}`. The bound of the transfer weight `W_{2,g,1}` uses it. Proof: as for
`decayWeight_zero_le_far`, term by term, with the negative powers of `|x|` bounded at
`|x| = 2^45`. -/
theorem growWeight_zero_le_far {x : ℝ^2} (hx : x ∈ quadrant) (hxR : 2 ^ 45 ≤ ‖x‖) :
    growWeight 0 x ≤ 1223 / 10000 * growWeight 1 x := by
  have hR0 : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hxR
  have hw := growWeight_pos 1 hx
  simp only [growWeight_eq_axialPowerSum] at hw ⊢
  let σ : Fin 5 ⊕ Fin 2 → Fin 5 ⊕ Fin 2 :=
    Sum.elim ![Sum.inl 2, Sum.inl 2, Sum.inl 2, Sum.inr 1, Sum.inr 1] fun _ ↦ Sum.inr 1
  refine (axialPowerSum_le_mul_axialPowerSum (j := 0) σ (growTermCoeff_nonneg 0)
    (growTermCoeff_nonneg 1) ?_ ?_ ?_ hR0 le_rfl hx.1.ne').trans
    (mul_le_mul_of_nonneg_right ?_ hw.le)
  · intro k; rcases k with k | k <;> fin_cases k <;>
      norm_num [σ, growTermCoeff, decayCoeff, growCoeff]
  · intro k; rcases k with k | k <;> fin_cases k <;>
      norm_num [σ, growTermCoeff, growTermAxial, decayCoeff, growCoeff, decayAxialExponent]
  · intro k; rcases k with k | k <;> fin_cases k <;>
      norm_num [σ, growTermCoeff, growTermAxial, growTermExponent, decayCoeff, growCoeff,
        decayAxialExponent, decayExponent, growWeightExponent, growExponent]
  · simp only [Fintype.sum_sum_type, Fin.sum_univ_five, Fin.sum_univ_two]
    norm_num [σ, growTermCoeff, growTermAxial, growTermExponent, decayCoeff, growCoeff,
      decayAxialExponent, decayExponent, growWeightExponent, growExponent]
    have h₁ : ‖x‖ ^ (-(67 / 30) : ℝ) ≤ ((2 : ℝ) ^ 100)⁻¹ :=
      rpow_le_inv_two_pow hxR (by norm_num) (by norm_num)
    have h₂ : ‖x‖ ^ (-(1 / 3) : ℝ) ≤ ((2 : ℝ) ^ 15)⁻¹ :=
      rpow_le_inv_two_pow hxR (by norm_num) (by norm_num)
    have h₃ : ‖x‖ ^ (-(50000001 / 100000000) : ℝ) ≤ ((2 : ℝ) ^ 22)⁻¹ :=
      rpow_le_inv_two_pow hxR (by norm_num) (by norm_num)
    have h₄ : ‖x‖ ^ (-(81250003 / 300000000) : ℝ) ≤ ((2 : ℝ) ^ 12)⁻¹ :=
      rpow_le_inv_two_pow hxR (by norm_num) (by norm_num)
    norm_num at h₁ h₂ h₃ h₄
    linarith

/-- The transfer weights are bounded by the growing ratio: `W_{j,g,i} ≤ φ_{g,i}/(μ_{g,j} φ_{g,j})`
on the quadrant. Proof: the minimum in the definition (D.8) is at most its second entry. -/
theorem growRatio_le_div (j i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    growRatio j i x ≤ growWeight i x / (growScale j * growWeight j x) := by
  rw [growRatio, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (growWeight_pos i hx).le

/-- `μ_{g,1} W_{2,g,1} ≤ 0.008` in the far field `|x| ≥ 2^45`: the coupling of `η₁` into the
growing-weight estimate of `ω₁`, (D.7). Proof: `growRatio_le_div`, `growWeight_zero_le_far` and
`μ_{g,1}/μ_{g,2} = μ₄ = 0.065`. -/
theorem growScale_mul_growRatio_one_zero_le_far {x : ℝ^2} (hx : x ∈ quadrant)
    (hxR : 2 ^ 45 ≤ ‖x‖) : growScale 0 * growRatio 1 0 x ≤ 8 / 1000 := by
  have hμ := growScale_pos 1
  have hw := growWeight_pos 1 hx
  have h := growWeight_zero_le_far hx hxR
  calc growScale 0 * growRatio 1 0 x ≤ growScale 0 * (growWeight 0 x / (growScale 1 *
        growWeight 1 x)) := mul_le_mul_of_nonneg_left (growRatio_le_div 1 0 hx)
          (growScale_pos 0).le
    _ ≤ growScale 0 * (1223 / 10000 * growWeight 1 x / (growScale 1 * growWeight 1 x)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (mul_pos hμ hw).le)
          (growScale_pos 0).le
    _ = growScale 0 / growScale 1 * (1223 / 10000) := by field_simp
    _ ≤ 8 / 1000 := by norm_num [growScale]

/-- `μ_{g,2} W_{3,g,2} ≤ 1/1.71` on the quadrant: the coupling of `ξ₁` into the growing-weight
estimate of `η₁`, (D.7). (Its limit along fixed rays off the axis is `5/11`.) Proof:
`growRatio_le_div`, `growWeight_one_le` and `μ_{g,2} = μ_{g,3}`. -/
theorem growScale_mul_growRatio_two_one_le {x : ℝ^2} (hx : x ∈ quadrant) :
    growScale 1 * growRatio 2 1 x ≤ 100 / 171 := by
  have hw := growWeight_pos 2 hx
  calc growScale 1 * growRatio 2 1 x ≤ growScale 1 * (growWeight 1 x / (growScale 2 *
        growWeight 2 x)) := mul_le_mul_of_nonneg_left (growRatio_le_div 2 1 hx)
          (growScale_pos 1).le
    _ ≤ growScale 1 * (100 / 171 * growWeight 2 x / (growScale 2 * growWeight 2 x)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (growWeight_one_le hx)
          (mul_pos (growScale_pos 2) hw).le) (growScale_pos 1).le
    _ = growScale 1 / growScale 2 * (100 / 171) := by
        have := growScale_pos 2
        field_simp
    _ = 100 / 171 := by norm_num [growScale]

/-- `μ_{g,3} W_{2,g,3} ≤ 3.8` on the quadrant: the coupling of `η₁` into the growing-weight
estimate of `ξ₁`, (D.7). (Along fixed rays off the axis it tends to `2.2` from above.) Proof:
`growRatio_le_div`, `growWeight_two_le` and `μ_{g,2} = μ_{g,3}`. -/
theorem growScale_mul_growRatio_one_two_le {x : ℝ^2} (hx : x ∈ quadrant) :
    growScale 2 * growRatio 1 2 x ≤ 38 / 10 := by
  have hw := growWeight_pos 1 hx
  calc growScale 2 * growRatio 1 2 x ≤ growScale 2 * (growWeight 2 x / (growScale 1 *
        growWeight 1 x)) := mul_le_mul_of_nonneg_left (growRatio_le_div 1 2 hx)
          (growScale_pos 2).le
    _ ≤ growScale 2 * (38 / 10 * growWeight 1 x / (growScale 1 * growWeight 1 x)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (growWeight_two_le hx)
          (mul_pos (growScale_pos 1) hw).le) (growScale_pos 2).le
    _ = growScale 2 / growScale 1 * (38 / 10) := by
        have := growScale_pos 1
        field_simp
    _ = 38 / 10 := by norm_num [growScale]

end Boussinesq.BoundaryBlowup
