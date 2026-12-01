/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Weight.Endpoint
import CAS.ExactTactic

/-!
# Endpoint traces of the vorticity weight

A simple zero of the reference profile adds one power to the singularity of
the explicit kernel. The resulting weight has order four at the origin and
order two at the right endpoint. Dividing the profile by the endpoint
displacement identifies both leading coefficients.

Only a one-sided derivative is needed at the right endpoint: the compact
extension of the profile need not be differentiable there.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.2, the weight `φ` of (4.6), with `φ = O(x⁻⁴)` near `x = 0` and `φ = O((x - L)⁻²)` near
  `x = L` as noted after (4.8).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace DeGregorio.LinearStability

/-- Away from the support endpoints, differentiable profile factors and a
nonzero denominator give the classical derivative of the vorticity weight. -/
theorem differentiableAt_energyWeight
    {L e r x : ℝ} {chiOrigin chiRight f fX : ℝ → ℝ}
    (hx : x ∈ Ioo 0 L)
    (hchiOrigin : DifferentiableAt ℝ chiOrigin x)
    (hchiRight : DifferentiableAt ℝ chiRight x)
    (hf : DifferentiableAt ℝ f x) (hfX : DifferentiableAt ℝ fX x)
    (hden : profileCombination L chiOrigin chiRight f fX x ≠ 0) :
    DifferentiableAt ℝ (energyWeight L e r chiOrigin chiRight f fX) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0
  have hL : 0 < L := hx.1.trans hx.2
  have hk : L ^ 2 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have hprofile : DifferentiableAt ℝ (profileCombination L chiOrigin chiRight f fX) x := by
    unfold profileCombination originProfileFactor rightProfileFactor
    fun_prop
  unfold energyWeight
  apply DifferentiableAt.mul _ (hprofile.inv hden)
  unfold singularKernel
  simp only [zpow_neg, zpow_ofNat, pow_one]
  fun_prop

/-- The fourth-order origin trace depends only on the nonzero profile slope. -/
theorem tendsto_pow_four_mul_energyWeight_origin
    {L e r s : ℝ} {chiOrigin chiRight f fX : ℝ → ℝ}
    (hs : s ≠ 0) (hf0 : f 0 = 0) (hf : HasDerivAt f s 0)
    (hfX : Tendsto fX (𝓝[>] 0) (𝓝 s))
    (hchiOrigin : ∀ᶠ x in 𝓝[>] (0 : ℝ), chiOrigin x = 1)
    (hchiRight : ∀ᶠ x in 𝓝[>] (0 : ℝ), chiRight x = 0) :
    Tendsto (fun x ↦ x ^ 4 * energyWeight L e r chiOrigin chiRight f fX x)
      (𝓝[>] 0) (𝓝 (-5 / (4 * s))) := by
  have hfq : Tendsto (fun x ↦ f x / x) (𝓝[>] 0) (𝓝 s) :=
    tendsto_div_nhdsGT_zero_of_hasDerivAt hf hf0
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  -- The kernel term tends to zero for every `L`; for `L = 0` it is `-2 r x²`.
  have hkernel : Tendsto (fun x : ℝ ↦ 2 * r * x ^ 4 / (L ^ 2 - x ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    rcases eq_or_ne L 0 with rfl | hL
    · have h := (hid.pow 2).const_mul (-(2 * r))
      rw [zero_pow two_ne_zero, mul_zero] at h
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := ne_of_gt hx
      have hx2 : (0 : ℝ) ^ 2 - x ^ 2 ≠ 0 := by
        rw [zero_pow two_ne_zero, zero_sub, neg_ne_zero]
        exact pow_ne_zero 2 hx0
      rw [eq_div_iff hx2]
      ring
    · have h := ((hid.pow 4).const_mul (2 * r)).div ((hid.pow 2).const_sub (L ^ 2))
        (by simpa using pow_ne_zero 2 hL)
      rw [zero_pow (by norm_num : (4 : ℕ) ≠ 0), mul_zero, zero_div] at h
      exact h
  have hk := (((hid.pow 2).const_mul e).const_sub (-1)).sub hkernel
  have hd := hfq.sub (hfX.const_mul (1 / 5 : ℝ))
  have hdn : s - 1 / 5 * s ≠ 0 := by
    have : s - 1 / 5 * s = (4 / 5 : ℝ) * s := by cas
    rw [this]
    exact mul_ne_zero (by norm_num) hs
  have ht := hk.div hd hdn
  have hv : (-1 - e * (0 : ℝ) ^ 2 - 0) / (s - 1 / 5 * s) = -5 / (4 * s) := by cas
  rw [hv] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, hchiOrigin, hchiRight] with x hx hc₀ hcL
  have hx0 : x ≠ 0 := ne_of_gt hx
  unfold energyWeight profileCombination originProfileFactor rightProfileFactor singularKernel
  simp only [hc₀, hcL, one_mul, zero_mul, add_zero, zpow_neg, zpow_ofNat, pow_one,
    Pi.div_apply]
  by_cases hd : f x - 1 / 5 * x * fX x = 0
  · have hq : f x / x - 1 / 5 * fX x = 0 := by
      calc
        f x / x - 1 / 5 * fX x = (f x - 1 / 5 * x * fX x) / x := by cas
        _ = 0 := by rw [hd, zero_div]
    simp only [hd, hq, inv_zero, mul_zero, div_zero]
  · cas

/-- The right endpoint has a second-order pole. Its coefficient uses the left
profile slope and the endpoint-pole coefficient of the explicit kernel. -/
theorem tendsto_sq_mul_energyWeight_left
    {L e r s : ℝ} {chiOrigin chiRight f fX : ℝ → ℝ}
    (hL : 0 < L) (hs : s ≠ 0) (hfL : f L = 0)
    (hf : HasDerivWithinAt f s (Iio L) L)
    (hfX : Tendsto fX (𝓝[<] L) (𝓝 s))
    (hchiOrigin : ∀ᶠ x in 𝓝[<] L, chiOrigin x = 0)
    (hchiRight : ∀ᶠ x in 𝓝[<] L, chiRight x = 1) :
    Tendsto (fun x ↦ (L - x) ^ 2 * energyWeight L e r chiOrigin chiRight f fX x)
      (𝓝[<] L) (𝓝 (3 * r / (2 * s))) := by
  have hfq : Tendsto (fun x ↦ f x / (x - L)) (𝓝[<] L) (𝓝 s) := by
    have ht := (hasDerivWithinAt_iff_tendsto_slope'
      (by simp : L ∉ Iio L)).mp hf
    apply ht.congr'
    exact Eventually.of_forall fun x ↦ by rw [slope_def_field, hfL, sub_zero]
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] L) (𝓝 L) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hk := (((hid.sub_const L).neg.div (hid.pow 3) (pow_ne_zero 3 hL.ne')).sub
    (((hid.sub_const L).const_mul e).div hid hL.ne')).add
      ((hid.const_mul (2 * r)).div (hid.const_add L) (by linarith))
  have hd := hfq.sub (hfX.const_mul (1 / 3 : ℝ))
  have hdn : s - 1 / 3 * s ≠ 0 := by
    have : s - 1 / 3 * s = (2 / 3 : ℝ) * s := by cas
    rw [this]
    exact mul_ne_zero (by norm_num) hs
  have ht := hk.div hd hdn
  have hv : (-(L - L) / L ^ 3 - e * (L - L) / L + 2 * r * L / (L + L)) /
      (s - 1 / 3 * s) = 3 * r / (2 * s) := by cas
  rw [hv] at ht
  apply ht.congr'
  filter_upwards [(mem_nhdsLT_iff_exists_Ioo_subset).mpr
    ⟨0, hL, subset_rfl⟩, hchiOrigin, hchiRight] with x hx hc₀ hcL
  have hx0 : x ≠ 0 := hx.1.ne'
  have hxm : x - L ≠ 0 := sub_ne_zero.mpr hx.2.ne
  have hxp : L + x ≠ 0 := ne_of_gt (by linarith [hx.1])
  have hk : L ^ 2 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  unfold energyWeight profileCombination originProfileFactor rightProfileFactor singularKernel
  simp only [hc₀, hcL, one_mul, zero_mul, zero_add, zpow_neg, zpow_ofNat, pow_one,
    Pi.div_apply]
  by_cases hd : f x - 1 / 3 * (x - L) * fX x = 0
  · have hq : f x / (x - L) - 1 / 3 * fX x = 0 := by
      calc
        f x / (x - L) - 1 / 3 * fX x =
            (f x - 1 / 3 * (x - L) * fX x) / (x - L) := by cas
        _ = 0 := by rw [hd, zero_div]
    simp only [hd, hq, inv_zero, mul_zero, div_zero]
  · cas

end DeGregorio.LinearStability
