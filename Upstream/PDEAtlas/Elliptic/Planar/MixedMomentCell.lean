module

public import PDE.Elliptic.PotentialTheory.FundamentalSolution.PlanarRectangleIntegrals
import Upstream.PDEAtlas.Analysis.Integration.PeakVariation

/-!
# Absolute active mixed moments across the diagonal

## Motivation
What is the mass of the active mixed moment on a rectangle that crosses its sign ray?

## The idea
The derivative of the mixed kernel times its first coordinate changes sign at the diagonal.
Clamp that coordinate to the slice interval, evaluate the variation at the two endpoints
and the peak, and integrate these values in the transverse coordinate.

## Main results
* `integral_abs_mixed_active_slice` (all): exact unsigned slice, including a sign change.
* `setIntegral_abs_mixed_active_rectangle` (all): first-quadrant rectangle avoiding the pole.
* `setIntegral_abs_mixed_active_rectangle_endpoints` (all): its rational and logarithmic price.

## Relations
Uses `integral_abs_eq_twice_peak_sub`, `hasDerivAt_hessianKernel_zero_one_left` and rectangle
Fubini.

## What stays open
The resulting exact logarithm and rational terms still need numerical enclosures.
-/

public noncomputable section

open MeasureTheory Set PDE PDE.Common

namespace PotentialTheory.Planar

/-- The active mixed moment on a positive transverse slice is the variation of
the product of the coordinate and the mixed Hessian, with peak at the clamped diagonal. -/
theorem integral_abs_mixed_active_slice {lo hi q : ℝ} (hlo : 0 ≤ lo) (ord : lo ≤ hi)
    (hq : 0 < q) :
    let K := fun p : ℝ ↦ hessianKernel 0 1 !₂[p, q]
    let m := min hi (max lo q)
    (∫ p in lo..hi, |K p + p * partialDeriv 0 (hessianKernel 0 1) !₂[p, q]|) =
      2 * (m * K m) - lo * K lo - hi * K hi := by
  intro K m
  let g := fun p : ℝ ↦ 2 * p * q * (q ^ 2 - p ^ 2) / (p ^ 2 + q ^ 2) ^ 3
  have hpos (p : ℝ) : 0 < p ^ 2 + q ^ 2 := by positivity
  have den (p : ℝ) : ‖(!₂[p, q] : ℝ^2)‖ ^ 6 = (p ^ 2 + q ^ 2) ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, norm_sq_vec]
  have row (p : ℝ) : K p + p * partialDeriv 0 (hessianKernel 0 1) !₂[p, q] = g p := by
    have hz : (!₂[p, q] : ℝ^2) ≠ 0 := by
      intro e
      exact hq.ne' (by simpa using congrArg (fun z : ℝ^2 ↦ z 1) e)
    dsimp only [K, g]
    rw [hessianKernel_zero_one_toLp, partialDeriv_zero_hessianKernel_zero_one hz, den]
    simp; field_simp [(hpos p).ne']; ring
  simp_rw [row]
  apply PDE.Analysis.integral_abs_eq_twice_peak_sub (f := fun p ↦ p * K p)
    (le_min ord (le_max_left ..)) (min_le_left ..)
  · apply Continuous.continuousOn
    dsimp [g]; fun_prop (disch := exact fun p ↦ pow_ne_zero 3 (hpos p).ne')
  · intro p _
    have hd := (hasDerivAt_id p).mul (hasDerivAt_hessianKernel_zero_one_left (hpos p).ne')
    apply hd.congr_deriv
    change 1 * K p + p * _ = g p
    dsimp only [g, K]; rw [hessianKernel_zero_one_toLp]; field_simp [(hpos p).ne']; ring
  · intro p hp
    have hlt := lt_of_lt_of_le hp.2 (min_le_right hi (max lo q))
    have hpq := (lt_max_iff.mp hlt).resolve_left (not_lt.mpr hp.1.le)
    have hp0 := hlo.trans hp.1.le
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ hp0 hpq.le 2)))
      (by positivity)
  · intro p hp
    have hgt := (min_lt_iff.mp hp.1).resolve_left (not_lt.mpr hp.2.le)
    have hqp := (le_max_right lo q).trans hgt.le
    have hp0 := hq.le.trans hqp
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (pow_le_pow_left₀ hq.le hqp 2)))
      (by positivity)

open PDE.Analysis in
/-- On a positive-quadrant rectangle avoiding the pole, the active mass is exactly
the integral of the three primitive values. The lower edge may lie on an axis. -/
theorem setIntegral_abs_mixed_active_rectangle {lo hi bot top : ℝ}
    (hlo : 0 ≤ lo) (ord : lo ≤ hi) (hb : 0 ≤ bot) (ht : bot ≤ top) (away : 0 < lo ∨ 0 < bot) :
    let K := hessianKernel 0 1
    let U := fun p q : ℝ ↦ p * K !₂[p, q]
    (∫ z in coordinateRectangle lo hi bot top, |K z + z 0 * partialDeriv 0 K z|) =
      ∫ q in bot..top, 2 * U (min hi (max lo q)) q - U lo q - U hi q := by
  intro K U
  let swap := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)
  let f := fun z : ℝ^2 ↦ |K z + z 0 * partialDeriv 0 K z|
  have hc : ContinuousOn (fun z ↦ f (swap z)) (coordinateRectangle bot top lo hi) := by
    intro z hz
    have hn : swap z ≠ 0 := by
      intro h
      have hzero := swap.injective (h.trans swap.map_zero.symm)
      subst z; rcases away with hl | hbot
      · exact (not_le_of_gt hl) (mem_coordinateRectangle.mp hz).2.1
      · exact (not_le_of_gt hbot) (mem_coordinateRectangle.mp hz).1.1
    have hK := contDiffAt_hessianKernel 0 1 hn (n := 1)
    have hd := (hK.partialDeriv (k := 0) 0 (by norm_num)).continuousAt
    have hcoord : ContinuousAt (fun v : ℝ^2 ↦ v 0) (swap z) := by fun_prop
    exact ((hK.continuousAt.add (hcoord.mul hd)).abs.comp
      swap.continuous.continuousAt).continuousWithinAt
  change (∫ z in coordinateRectangle lo hi bot top, f z) = _
  rw [← setIntegral_coordinateRectangle_swap f, setIntegral_coordinateRectangle ht ord hc]
  apply intervalIntegral.integral_congr_Ioo_of_le ht
  intro q hq
  have hs (p : ℝ) : swap !₂[q, p] = !₂[p, q] := by
    ext i; fin_cases i <;> simp [swap, LinearIsometryEquiv.piLpCongrLeft_apply]
  change (∫ p in lo..hi, f (swap !₂[q, p])) = _
  simp_rw [hs]; simpa [f, U, K] using integral_abs_mixed_active_slice hlo ord (hb.trans_lt hq.1)

open PDE.Analysis in
/-- Evaluate the unsigned active mixed moment by splitting its transverse integral at the
two clamped endpoints. The logarithmic interval is either empty or avoids zero. -/
theorem setIntegral_abs_mixed_active_rectangle_endpoints {lo hi bot top : ℝ}
    (hlo : 0 ≤ lo) (ord : lo ≤ hi) (hb : 0 ≤ bot) (ht : bot ≤ top) (away : 0 < lo ∨ 0 < bot) :
    let K := hessianKernel 0 1
    let A := fun p q : ℝ ↦ -p ^ 2 / (2 * (p ^ 2 + q ^ 2))
    let left := min top (max bot lo)
    let right := min top (max bot hi)
    (∫ z in coordinateRectangle lo hi bot top, |K z + z 0 * partialDeriv 0 K z|) =
      2 * ((A lo left - A lo bot) + (Real.log right - Real.log left) / 4 +
        (A hi top - A hi right)) - (A lo top - A lo bot) - (A hi top - A hi bot) := by
  intro K A left right
  rw [setIntegral_abs_mixed_active_rectangle hlo ord hb ht away]
  let U := fun p q : ℝ ↦ p * K !₂[p, q]
  let clip := fun q ↦ min hi (max lo q)
  let peak := fun q ↦ U (clip q) q
  have order₁ : bot ≤ left := le_min ht (le_max_left ..)
  have order₂ : left ≤ right := min_le_min_left _ (max_le_max_left _ ord)
  have order₃ : right ≤ top := min_le_left ..
  have hden {p q : ℝ} (hp : lo ≤ p) (hq : bot ≤ q) : p ^ 2 + q ^ 2 ≠ 0 := by
    rcases away with hl | hb'
    · have := hl.trans_le hp; positivity
    · have := hb'.trans_le hq; positivity
  have der {p q : ℝ} (hp : lo ≤ p) (hq : bot ≤ q) : HasDerivAt (A p) (U p q) q := by
    have hf := ((hasDerivAt_pow 2 q).const_add (p ^ 2)).const_mul 2
    have hd := (hasDerivAt_const q (-p ^ 2)).div hf (mul_ne_zero two_ne_zero (hden hp hq))
    apply hd.congr_deriv
    dsimp [U, K]; rw [hessianKernel_zero_one_toLp]; field_simp [hden hp hq]; ring
  have cU {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ q ∈ Icc bot top, lo ≤ f q) :
      ContinuousOn (fun q ↦ U (f q) q) (Icc bot top) := by
    simp only [U, K, hessianKernel_zero_one_toLp]
    apply hf.continuousOn.mul
    apply ContinuousOn.div (hf.mul continuous_id).continuousOn
      (((hf.pow 2).add (continuous_id.pow 2)).pow 2).continuousOn
    exact fun q hq ↦ pow_ne_zero 2 (hden (hp q hq) hq.1)
  have cpeak : ContinuousOn peak (Icc bot top) := cU (by dsimp [clip]; fun_prop)
    (fun q _ ↦ le_min ord (le_max_left ..))
  have fixed {p : ℝ} (hp : lo ≤ p) : ∫ q in bot..top, U p q = A p top - A p bot := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · exact fun q hq ↦ der hp ((uIcc_of_le ht) ▸ hq).1
    · exact (uIcc_of_le ht ▸ cU continuous_const (fun _ _ ↦ hp)).intervalIntegrable
  have piece {a b : ℝ} (hba : bot ≤ a) (hab : a ≤ b) (hbt : b ≤ top) {f : ℝ → ℝ}
      (hf : ContinuousOn f (Icc a b)) (hd : ∀ q ∈ Ioo a b, HasDerivAt f (peak q) q) :
      ∫ q in a..b, peak q = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf hd
      ((uIcc_of_le hab ▸ cpeak.mono (Icc_subset_Icc hba hbt)).intervalIntegrable)
  have first : ∫ q in bot..left, peak q = A lo left - A lo bot := by
    apply piece le_rfl order₁ (order₂.trans order₃)
    · exact fun _ hq ↦ (der le_rfl hq.1).continuousAt.continuousWithinAt
    · intro q hq
      have hql := (lt_max_iff.mp (hq.2.trans_le (min_le_right ..))).resolve_left
        (not_lt.mpr hq.1.le)
      simpa only [peak, clip, max_eq_left hql.le, min_eq_right ord] using der le_rfl hq.1.le
  have last : ∫ q in right..top, peak q = A hi top - A hi right := by
    apply piece (order₁.trans order₂) order₃ le_rfl
    · exact fun _ hq ↦ (der ord (order₁.trans (order₂.trans hq.1))).continuousAt.continuousWithinAt
    · intro q hq
      have hhq := (le_max_right bot hi).trans
        (((min_lt_iff.mp hq.1).resolve_left (not_lt.mpr hq.2.le)).le)
      simpa only [peak, clip, max_eq_right (ord.trans hhq), min_eq_left hhq] using
        der ord (order₁.trans (order₂.trans hq.1.le))
  have mid : ∫ q in left..right, peak q = (Real.log right - Real.log left) / 4 := by
    rcases eq_or_lt_of_le order₂ with heq | hlt
    · simp [heq]
    have htop : 0 < top := hb.trans_lt (order₁.trans_lt (hlt.trans_le order₃))
    have hpos : 0 < left := lt_min htop (lt_max_iff.mpr away.symm)
    rw [sub_div]
    apply piece order₁ order₂ order₃ (f := fun q ↦ Real.log q / 4)
    · exact fun q hq ↦
        ((Real.hasDerivAt_log (hpos.trans_le hq.1).ne').div_const 4).continuousAt.continuousWithinAt
    · intro q hq
      have hqt := hq.2.trans_le order₃
      have hlq := (le_max_right bot lo).trans
        (((min_lt_iff.mp hq.1).resolve_left (not_lt.mpr hqt.le)).le)
      have hqh := ((lt_max_iff.mp (hq.2.trans_le (min_le_right ..))).resolve_left
        (not_lt.mpr (order₁.trans hq.1.le))).le
      have hqpos := hpos.trans hq.1
      apply ((Real.hasDerivAt_log hqpos.ne').div_const 4).congr_deriv
      simp only [peak, U, K, clip, max_eq_right hlq, min_eq_right hqh, hessianKernel_zero_one_toLp]
      field_simp; ring
  have integr {a b : ℝ} (hab : a ≤ b) (ha : bot ≤ a) (hh : b ≤ top) :
      IntervalIntegrable peak volume a b :=
    (uIcc_of_le hab ▸ cpeak.mono (Icc_subset_Icc ha hh)).intervalIntegrable
  have mass : ∫ q in bot..top, peak q = _ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (integr (order₁.trans order₂) le_rfl order₃)
      (integr order₃ (order₁.trans order₂) le_rfl)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (integr order₁ le_rfl (order₂.trans order₃)) (integr order₂ order₁ order₃),
    first, mid, last] at mass
  have iu {p : ℝ} (hp : lo ≤ p) : IntervalIntegrable (U p) volume bot top :=
    (uIcc_of_le ht ▸ cU continuous_const (fun _ _ ↦ hp)).intervalIntegrable
  have ip := (integr ht le_rfl le_rfl).const_mul 2
  change (∫ q in bot..top, 2 * peak q - U lo q - U hi q) = _
  rw [intervalIntegral.integral_sub (ip.sub (iu le_rfl)) (iu ord),
    intervalIntegral.integral_sub ip (iu le_rfl), intervalIntegral.integral_const_mul,
    mass, fixed le_rfl, fixed ord]

end PotentialTheory.Planar
