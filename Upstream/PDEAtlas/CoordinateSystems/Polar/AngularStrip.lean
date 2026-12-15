module

public import PDE.Analysis.Calculus.PiecewiseQuotients
import Mathlib.Tactic

/-!
# A uniform price for an angular increment on an axial leg

## Motivation
What replaces a missing cell bound for the variation of the squared polar sine?

## The idea
Factor the rational difference. The sum of the two abscissas times the shared height
is bounded by the product of the two radii, by the two-dimensional square identity.

## Main results
* `PDE.sq_polar_leg_le` (all): either endpoint supplies the radial half-weight.
* `PDE.sq_polar_leg_pos` (all): a positive transverse coordinate gives strict variation.
* `PDE.sq_polar_leg_refined` (all): a single product bounds both angle-powered alternatives.
* `PDE.signed_sq_sine_leg_le` (all): the signed angular term fits in an enlarged endpoint interval.

## Relations
Uses `PDE.Analysis.abs_sq_div_sub_mul_le` and `PDE.Analysis.add_mul_sqrt_sub_le` for the
two angle powers in the signed damping test. The ordinary price needs only the square identity.

## What stays open
Any new price must still fit the physical damping margin.
-/

public section

namespace PDE

/-- Weight the squared polar sine increment by either endpoint radius to the half power.
The factorization before taking square roots avoids a cell-size or near-axis loss. -/
theorem sq_polar_leg_le {a b y r R s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hy : 0 ≤ y)
    (hr : 0 < r) (hR : 0 < R) (hr₂ : r ^ 2 = a ^ 2 + y ^ 2) (hR₂ : R ^ 2 = b ^ 2 + y ^ 2)
    (hs : 0 ≤ s) (hsR : s ≤ R) :
    Real.sqrt s * |y ^ 2 / r ^ 2 - y ^ 2 / R ^ 2| ≤ Real.sqrt (b - a) := by
  have habs : 0 ≤ a + b := add_nonneg ha (ha.trans hab)
  have hyr : y ≤ r := (sq_le_sq₀ hy hr.le).mp (by rw [hr₂]; nlinarith only [sq_nonneg a])
  have hprod : y * (a + b) ≤ r * R := (sq_le_sq₀ (by positivity) (by positivity)).mp (by
    rw [mul_pow r, hr₂, hR₂]; nlinarith only [sq_nonneg (a * b - y ^ 2)])
  let delta := y ^ 2 / r ^ 2 - y ^ 2 / R ^ 2
  have hidentity : delta * (r ^ 2 * R ^ 2) = y ^ 2 * (b - a) * (a + b) := by
    dsimp [delta]; field_simp [hr.ne', hR.ne']; rw [hr₂, hR₂]; ring
  have hden : 0 < r ^ 2 * R ^ 2 := by positivity
  have hnonneg : 0 ≤ delta := by
    apply nonneg_of_mul_nonneg_left _ hden
    rw [hidentity]; exact mul_nonneg (mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hab)) habs
  have hone : delta ≤ 1 := by
    dsimp [delta]; have hfirst : y ^ 2 / r ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr
      ((sq_le_sq₀ hy hr.le).mpr hyr)
    linarith only [hfirst, div_nonneg (sq_nonneg y) (sq_nonneg R)]
  have hrate : R * delta ≤ b - a := by
    apply (mul_le_mul_iff_left₀ (show 0 < r ^ 2 * R by positivity)).mp
    calc
      R * delta * (r ^ 2 * R) = delta * (r ^ 2 * R ^ 2) := by ring
      _ = (b - a) * (y * (y * (a + b))) := by rw [hidentity]; ring
      _ ≤ (b - a) * (r * (r * R)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hyr hprod (mul_nonneg hy habs) hr.le) (sub_nonneg.mpr hab)
      _ = _ := by ring
  change Real.sqrt s * |delta| ≤ _
  rw [abs_of_nonneg hnonneg, ← Real.sqrt_sq hnonneg, ← Real.sqrt_mul hs]
  apply Real.sqrt_le_sqrt
  calc
    s * delta ^ 2 ≤ R * delta ^ 2 := mul_le_mul_of_nonneg_right hsR (sq_nonneg _)
    _ ≤ R * delta := by
      have hsq := mul_nonneg hnonneg (sub_nonneg.mpr hone)
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hsq]) hR.le
    _ ≤ _ := hrate

/-- A zero price is false even for two interior points of one strictly positive fine cell. -/
theorem sq_polar_leg_pos {a b y : ℝ} (ha : 0 ≤ a) (hab : a < b) (hy : 0 < y) :
    0 < y ^ 2 / (a ^ 2 + y ^ 2) - y ^ 2 / (b ^ 2 + y ^ 2) := by
  apply sub_pos.mpr
  exact div_lt_div_of_pos_left (sq_pos_of_pos hy) (by positivity)
    (add_lt_add_left ((sq_lt_sq₀ ha (ha.trans hab.le)).mpr hab) _)

/-- Combine the two Supplement I estimates before splitting into horizontal and vertical legs.
The two factors are the squared near-end transverse sine and the far-end longitudinal sine
to the power three halves; either other factor can be dropped since it is at most one. -/
theorem sq_polar_leg_refined {a b y s : ℝ} (ha : 0 ≤ a) (hab : a < b) (hy : 0 < y)
    (hs : s ≤ √(b ^ 2 + y ^ 2)) :
    |y ^ 2 / (a ^ 2 + y ^ 2) - y ^ 2 / (b ^ 2 + y ^ 2)| / √(b - a) * √s ≤
      √(32 / 27) * (y ^ 2 / (a ^ 2 + y ^ 2)) * (b / √(b ^ 2 + y ^ 2)) ^ (3 / 2 : ℝ) := by
  have hb := ha.trans_lt hab
  have hnorm : 0 ≤ b ^ 2 + y ^ 2 := by positivity
  have hpow : b ^ (3 / 2 : ℝ) = b * √b := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hrad : (b / √(b ^ 2 + y ^ 2)) ^ (3 / 2 : ℝ) =
      b * √b / (b ^ 2 + y ^ 2) ^ (3 / 4 : ℝ) := by
    rw [Real.div_rpow hb.le (Real.sqrt_nonneg _), hpow, Real.sqrt_eq_rpow (b ^ 2 + y ^ 2),
      ← Real.rpow_mul hnorm]; norm_num
  refine (Analysis.abs_sq_div_sub_mul_le ha hab hy hs).trans ?_
  rw [hrad]
  calc
    _ ≤ (√(32 / 27) * (b * √b)) / (b ^ 2 + y ^ 2) ^ (3 / 4 : ℝ) *
        (y ^ 2 / (a ^ 2 + y ^ 2)) := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Analysis.add_mul_sqrt_sub_le ha hab.le) (by positivity))
        (by positivity)
    _ = _ := by ring

/-- Pay the absolute angular difference from the signed range of the same coefficient on a
horizontal leg. The enlarged interval of squared sines stays in the unit interval; maximizing
over its endpoints needs only an upper coefficient, even if that coefficient is negative. -/
theorem signed_sq_sine_leg_le {left right height scale base coeff upper : ℝ}
    (hleft : 0 < left) (hleg : left < right) (hscale : 0 ≤ scale)
    (hwidth : scale * √(right - left) * (left + right) ≤ left ^ 2) :
    let near := height ^ 2 / (left ^ 2 + height ^ 2)
    let far := height ^ 2 / (right ^ 2 + height ^ 2)
    let charge := scale * (near - far) / √(right - left)
    let cap := max (upper * (far - charge)) (upper * (near + charge))
    far ≤ base → base ≤ near → coeff ≤ upper →
    coeff * base + |coeff| * charge ≤ cap ∧ cap ≤ max 0 upper := by
  intro near far charge cap hfar hnear hupper
  have hright := hleft.trans hleg
  have hroot := Real.sqrt_pos.mpr (sub_pos.mpr hleg)
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hleg.le)
  have lpos : 0 < left ^ 2 + height ^ 2 := by positivity
  have rpos : 0 < right ^ 2 + height ^ 2 := by positivity
  have low : 0 ≤ far := div_nonneg (sq_nonneg _) rpos.le
  have near_one : near ≤ 1 := (div_le_one lpos).2 (by linarith [sq_nonneg left])
  have nlow : 0 ≤ near := low.trans (hfar.trans hnear)
  have frac : scale * √(right - left) * (left + right) / left ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hleft)).2 hwidth
  have fact : scale * (near - far) / √(right - left) =
      (scale * √(right - left) * (left + right) / left ^ 2) * (far * (1 - near)) := by
    dsimp only [near, far]; field_simp [lpos.ne', rpos.ne', hleft.ne', hroot.ne']
    linear_combination -left ^ 2 * scale * height ^ 2 * (left + right) * hsq
  have prod := mul_nonneg low (sub_nonneg.mpr near_one)
  have le := mul_le_mul_of_nonneg_right frac prod
  rw [one_mul] at le
  have nearCharge : far * (1 - near) ≤ far := mul_le_of_le_one_right low (by linarith)
  have farCharge : far * (1 - near) ≤ 1 - near :=
    mul_le_of_le_one_left (sub_nonneg.mpr near_one) ((hfar.trans hnear).trans near_one)
  have ec : 0 ≤ charge := div_nonneg (mul_nonneg hscale (sub_nonneg.mpr (hfar.trans hnear)))
    hroot.le
  have bound : charge ≤ far * (1 - near) := fact.le.trans le
  have lower : 0 ≤ far - charge := sub_nonneg.mpr (bound.trans nearCharge)
  have higher : near + charge ≤ 1 := by linarith only [bound.trans farCharge]
  have inside {val : ℝ} (lo : far - charge ≤ val) (hi : val ≤ near + charge) :
      coeff * val ≤ cap := by
    refine (mul_le_mul_of_nonneg_right hupper (lower.trans lo)).trans ?_
    rcases le_total 0 upper with h | h
    · exact (mul_le_mul_of_nonneg_left hi h).trans (le_max_right ..)
    · exact (mul_le_mul_of_nonpos_left lo h).trans (le_max_left ..)
  constructor
  · rcases le_total 0 coeff with pos | neg
    · rw [abs_of_nonneg pos, ← mul_add]; apply inside <;> linarith
    · rw [abs_of_nonpos neg, neg_mul, ← sub_eq_add_neg, ← mul_sub]; apply inside <;> linarith
  · have whole {val : ℝ} (lo : 0 ≤ val) (hi : val ≤ 1) : upper * val ≤ max 0 upper := by
      rcases le_total 0 upper with pos | neg
      · exact (mul_le_of_le_one_right pos hi).trans (le_max_right ..)
      · exact (mul_nonpos_of_nonpos_of_nonneg neg lo).trans (le_max_left ..)
    exact max_le (whole lower (by linarith)) (whole (by linarith) higher)

end PDE
