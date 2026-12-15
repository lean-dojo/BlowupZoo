module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Variation of a quotient of radial weights

## Motivation

When can a bounded ratio of two radial weights multiply a field vanishing at half order?

## The idea

If each weight decreases but increases after multiplication by the square radius, the change
of their ratio between two radii is bounded by a multiple of their relative separation.
Multiplication by the square root of the smaller radius gives a half-order increment.

## Main results

* `sqrt_mul_abs_div_sub_div_le_of_radial_weights` (all): the weighted increment of the ratio.
* `quadratic_rpow_monoOn` (all): the growth condition for an individual power.

* `tail_mean_sub_le_of_mass_defect` (all): one-sided perturbation of a weighted mean.

## Relations

Uses `Real.rpow_le_rpow`; `poissonHolder_of_binary_bound` applies the ratio estimate.

## What stays open

This is an additive increment estimate, not preservation of a local seminorm price.
-/

public section

namespace PDE.Analysis

/-- Two prices satisfying reciprocal square-radius comparisons have a controlled increment
after multiplication by the square root of the smaller radius. -/
theorem sqrt_mul_abs_sub_le_of_quadratic_comparison {small large left right bound : ℝ}
    (hs : 0 ≤ small) (hr : 0 < large) (hsr : small ≤ large)
    (hl : left ≤ bound) (hright : right ≤ bound) (hbound : 0 ≤ bound)
    (hforward : small ^ 2 * left ≤ large ^ 2 * right)
    (hback : small ^ 2 * right ≤ large ^ 2 * left) :
    Real.sqrt small * |right - left| ≤ (2 * bound) * Real.sqrt (large - small) := by
  have hdiff : 0 ≤ large - small := sub_nonneg.mpr hsr
  have hsquare : 0 ≤ large ^ 2 - small ^ 2 := by nlinarith [mul_nonneg hdiff (add_nonneg hr.le hs)]
  have hprice : large ^ 2 * |right - left| ≤ (large ^ 2 - small ^ 2) * bound := by
    rcases le_total left right with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hback, mul_le_mul_of_nonneg_left hright hsquare]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hforward, mul_le_mul_of_nonneg_left hl hsquare]
  have hlinear : large * |right - left| ≤ 2 * bound * (large - small) := by
    apply le_of_mul_le_mul_left (a := large) _ hr
    nlinarith only [hprice, mul_nonneg (sq_nonneg (large - small)) hbound]
  have hroot : Real.sqrt small * Real.sqrt (large - small) ≤ large := by
    calc _ ≤ Real.sqrt large * Real.sqrt large := by gcongr; linarith
         _ = _ := Real.mul_self_sqrt hr.le
  apply le_of_mul_le_mul_left (a := large) _ hr
  calc large * (Real.sqrt small * |right - left|) ≤
      (2 * bound) * (Real.sqrt small * Real.sqrt (large - small)) * Real.sqrt (large - small) := by
        rw [mul_assoc (2 * bound), mul_assoc (Real.sqrt small), Real.mul_self_sqrt hdiff]
        linarith only [mul_le_mul_of_nonneg_left hlinear (Real.sqrt_nonneg small)]
    _ ≤ large * ((2 * bound) * Real.sqrt (large - small)) := by
      linarith only [mul_le_mul_of_nonneg_right hroot
        (mul_nonneg (show 0 ≤ 2 * bound by positivity) (Real.sqrt_nonneg (large - small)))]

/-- Bound the increment of a ratio by comparing each weight at the same two radii, first
without a factor and then after multiplying by the square radius. -/
theorem sqrt_mul_abs_div_sub_div_le_of_radial_weights {numer denom : ℝ → ℝ} {bound : ℝ}
    (hbound : 0 ≤ bound) (hprice : ∀ r, 0 < r → numer r / denom r ≤ bound)
    (hn : ∀ r, 0 < r → 0 ≤ numer r) (hd : ∀ r, 0 < r → 0 < denom r)
    (hanti : AntitoneOn numer (Set.Ioi 0)) (hanti' : AntitoneOn denom (Set.Ioi 0))
    (hmono : MonotoneOn (fun r ↦ r ^ 2 * numer r) (Set.Ioi 0))
    (hmono' : MonotoneOn (fun r ↦ r ^ 2 * denom r) (Set.Ioi 0))
    {small large : ℝ} (hs : 0 < small) (hsr : small ≤ large) :
    Real.sqrt small * |numer large / denom large - numer small / denom small| ≤
      (2 * bound) * Real.sqrt (large - small) := by
  have hr := hs.trans_le hsr
  apply sqrt_mul_abs_sub_le_of_quadratic_comparison hs.le hr hsr (hprice _ hs) (hprice _ hr) hbound
  · rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div₀ (mul_nonneg (sq_nonneg _) (hn _ hr)) (hmono hs hr hsr)
      (hd _ hr) (hanti' hs hr hsr)
  · rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (hd _ hr) (hd _ hs)]
    have h := mul_le_mul (hanti hs hr hsr) (hmono' hs hr hsr)
      (mul_nonneg (sq_nonneg _) (hd _ hs).le) (hn _ hs)
    linarith only [h]

/-- Multiplication by the square radius makes any radial power of order at least −2 increasing. -/
theorem quadratic_rpow_monoOn {exp : ℝ} (hexp : -2 ≤ exp) :
    MonotoneOn (fun rad : ℝ ↦ rad ^ 2 * rad ^ exp) (Set.Ioi 0) := by
  intro small hs large hr hsr
  have hpow (rad : ℝ) (hrad : 0 < rad) : rad ^ 2 * rad ^ exp = rad ^ ((2 : ℝ) + exp) := by
    rw [Real.rpow_add hrad, Real.rpow_two]
  simpa only [hpow small hs, hpow large hr] using
    Real.rpow_le_rpow hs.le hsr (show 0 ≤ 2 + exp by linarith)

/-- Adding mass to a term above the previous mean and raising its exponent increases the mean. -/
theorem weighted_tail_mean_mono {mass moment left right exponent larger : ℝ}
    (hm : 0 < mass) (hl : 0 ≤ left) (hlr : left ≤ right) (he : exponent ≤ larger)
    (hq : moment ≤ exponent * mass) :
    (moment + exponent * left) / (mass + left) ≤
      (moment + larger * right) / (mass + right) := by
  have hr := hl.trans hlr
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hlr) (sub_nonneg.mpr hq),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr he) hr) (add_nonneg hm.le hl)]

/-- Multiplying by the unchanged common mass retains the cancellation in the difference
of two weighted means; the exponent perturbation is paid only on the changed tail. -/
theorem tail_mean_sub_le_of_mass_defect {mass common tail altered power other error span : ℝ}
    (hm : 0 < mass) (ht : 0 ≤ tail) (ha : 0 ≤ altered) (he : power ≤ other)
    (hc : 0 ≤ power * mass - common) (hcap : power * mass - common ≤ span * mass)
    (hp : 0 ≤ error)
    (loss : span * mass * (tail - altered) ≤ error * ((mass + tail) * (mass + altered))) :
    (common + power * tail) / (mass + tail) - (common + other * altered) / (mass + altered) ≤
      error := by
  have hs : 0 < mass + tail := by positivity
  have hu : 0 < mass + altered := by positivity
  have same : (common + power * tail) / (mass + tail) -
      (common + power * altered) / (mass + altered) =
      (power * mass - common) * (tail - altered) / ((mass + tail) * (mass + altered)) := by
    field_simp; ring
  have ordering := div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_right he ha) common) hu.le
  apply (sub_le_sub_left ordering _).trans
  rw [same, div_le_iff₀ (mul_pos hs hu)]
  rcases le_total tail altered with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr h)).trans (by positivity)
  calc _ ≤ (span * mass) * (tail - altered) := mul_le_mul_of_nonneg_right hcap (sub_nonneg.mpr h)
       _ ≤ _ := loss

end PDE.Analysis
