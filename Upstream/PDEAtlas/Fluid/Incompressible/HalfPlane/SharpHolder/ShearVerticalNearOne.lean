/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.ShearVertical
public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.ShearCostTails
public import PDE.Fluid.Incompressible.HalfPlane.SharpHolder.ShearInnerRemainder
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# `C_{mid,1}(m)` of `u_y` near `m = 1`

## Motivation

The constant `C₄(τ)` of Part I, Lemma 3.5 of Chen and Hou (`shearVerticalConstant`) is a supremum
over `m > 1`. A bound of `C_{mid,1}(m)` (`shearVerticalMidCost`) by walks blows up as `m → 1`
(the singular point `(p, q) = (1, 0)` of `Δ`). This file bounds `C_{mid,1}(m)` for `m = 1 + δ`,
`0 < δ ≤ 1/2`, in closed form, by a bound that tends to `(π/2) √2` as `δ → 0`:
`C_{mid,1}(1 + δ) ≤ 2 √δ + √δ⁵/5 + √(2m) (π/2 + π δ/4 + 1/(1 - δ)² - 1)`.

## Main results

* `shearVerticalMidCost_le_of_near_one`: the bound above.

## Proof idea

`Δ(p, q) = K₂(p + 1, q) - K₂(p - 1, q)`, with `|K₂(p + 1, q)| ≤ 1/(2(4 + q²))` and closed
primitives of `K₂(s, ·)` and `K₂(·, q)`: `∫_0^x K₂(s, q) dq = x/(2(s² + x²))`. Write
`s = p - 1` and `k = (1 - δ)² δ`.
* The transported part: on a row, `h_c^+(q) < p` forces `q < p - 1` (as `h_c^+(q) ≥ 1 + q`) and
  `|p - T_y(p, q)| ≤ p - 1`. By Tonelli it is at most `4 ∫_1^m √s ∫_0^s |Δ| dq dp` with
  `∫_0^s K₂(s, q) dq = 1/(4s)`.
* The remainder: on a row, `p < shearMidEdge m q` forces `p ≤ 1 + q²/k` (by the radicand of
  `T_y(m, q)`, or `h_c^+(q) ≥ m` and `q ≥ (1 - δ) δ`). The row integral of `|K₂(p - 1, q)|` is at
  most `k/(2(k² + q²))` for `q ≤ k`, `1/(2q)` for `k < q ≤ δ` and `δ/(2(δ² + q²))` for `q > δ`;
  over `q` these give `π/8`, `log(1/(1 - δ)) ≤ (1/(1 - δ)² - 1)/2` and `π/8`.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace IncompressibleFlow.SharpHolder

/-! ### Primitives in one variable -/

/-- `d/dx [(x - d)/(2(c + (x - d)²))] = (c - (x - d)²)/(2(c + (x - d)²)²)` for `c > 0`. -/
theorem hasDerivAt_sub_div_two_add_sq {c : ℝ} (hc : 0 < c) (d x : ℝ) :
    HasDerivAt (fun x ↦ (x - d) / (2 * (c + (x - d) ^ 2)))
      ((c - (x - d) ^ 2) / (2 * (c + (x - d) ^ 2) ^ 2)) x := by
  have h0 : c + (x - d) ^ 2 ≠ 0 := by positivity
  have h := ((hasDerivAt_id' x).sub_const d).div
    ((((hasDerivAt_id' x).sub_const d).pow 2).const_add c |>.const_mul 2)
    (by positivity : 2 * (c + (x - d) ^ 2) ≠ 0)
  simp only [Pi.pow_apply] at h
  refine h.congr_deriv ?_
  field_simp
  ring

/-- `∫_{p ∈ (1, 1 + L]} |K₂(p - 1, q)| dp = L/(2(q² + L²))` for `0 ≤ L ≤ q`: there
`K₂(p - 1, q) ≤ 0`. -/
theorem lintegral_Ioc_shearDensity_sub_one_le {q L : ℝ} (hq : 0 < q) (hL : 0 ≤ L)
    (hLq : L ≤ q) :
    ∫⁻ p in Ioc 1 (1 + L), ‖shearDensity (p - 1) q‖ₑ ≤
      ENNReal.ofReal (L / (2 * (q ^ 2 + L ^ 2))) := by
  have hpos : ∀ p ∈ Ioc (1 : ℝ) (1 + L),
      0 ≤ (q ^ 2 - (p - 1) ^ 2) / (2 * (q ^ 2 + (p - 1) ^ 2) ^ 2) :=
    fun p hp ↦ div_nonneg (by nlinarith [hp.1, hp.2]) (by positivity)
  have e : ∀ p ∈ Ioc (1 : ℝ) (1 + L), ‖shearDensity (p - 1) q‖ₑ =
      ENNReal.ofReal ((q ^ 2 - (p - 1) ^ 2) / (2 * (q ^ 2 + (p - 1) ^ 2) ^ 2)) := by
    intro p hp
    rw [← ofReal_norm, Real.norm_eq_abs, shearDensity_eq, abs_of_nonpos, add_comm (q ^ 2)]
    · congr 1
      ring
    · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hp.1, hp.2]) (by positivity)
  rw [setLIntegral_congr_fun measurableSet_Ioc e, lintegral_Ioc_ofReal_deriv (by linarith)
    (g := fun x ↦ (x - 1) / (2 * (q ^ 2 + (x - 1) ^ 2)))
    (fun x _ ↦ (hasDerivAt_sub_div_two_add_sq (by positivity) 1 x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hasDerivAt_sub_div_two_add_sq (by positivity) 1 x) hpos]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp only [add_sub_cancel_left, sub_self]
  ring

/-- **A whole row**: `∫_{p > 1} |K₂(p - 1, q)| dp = 1/(2q)` for `q > 0`. -/
theorem lintegral_Ioi_shearDensity_sub_one_le {q : ℝ} (hq : 0 < q) :
    ∫⁻ p in Ioi 1, ‖shearDensity (p - 1) q‖ₑ ≤ ENNReal.ofReal (1 / (2 * q)) := by
  have hpos : ∀ p ∈ Ioi (1 + q), 0 ≤ ((p - 1) ^ 2 - q ^ 2) / (2 * (q ^ 2 + (p - 1) ^ 2) ^ 2) :=
    fun p hp ↦ div_nonneg (by nlinarith [mem_Ioi.1 hp]) (by positivity)
  have e : ∀ p ∈ Ioi (1 + q), ‖shearDensity (p - 1) q‖ₑ =
      ENNReal.ofReal (((p - 1) ^ 2 - q ^ 2) / (2 * (q ^ 2 + (p - 1) ^ 2) ^ 2)) := by
    intro p hp
    rw [← ofReal_norm, Real.norm_eq_abs, shearDensity_eq, abs_of_nonneg, add_comm (q ^ 2)]
    exact div_nonneg (by nlinarith [mem_Ioi.1 hp]) (by positivity)
  have hlim : Tendsto (fun x : ℝ ↦ -((x - 1) / (2 * (q ^ 2 + (x - 1) ^ 2)))) atTop (𝓝 0) := by
    have h := ((tendsto_div_add_sq (sq_nonneg q)).comp
      (tendsto_atTop_add_const_right _ (-1) tendsto_id)).div_const 2 |>.neg
    simp only [zero_div, neg_zero] at h
    refine h.congr fun x ↦ ?_
    simp only [Function.comp, id, ← sub_eq_add_neg, div_div, mul_comm (2 : ℝ)]
  have htop := lintegral_Ioi_ofReal_deriv (a := 1 + q) (l := 0)
    (g := fun x ↦ -((x - 1) / (2 * (q ^ 2 + (x - 1) ^ 2))))
    (fun x _ ↦ (hasDerivAt_sub_div_two_add_sq (by positivity) 1 x).neg.congr_deriv (by ring))
    hpos hlim
  rw [← Ioc_union_Ioi_eq_Ioi (by linarith : (1 : ℝ) ≤ 1 + q)]
  refine (lintegral_union_le _ _ _).trans ?_
  rw [setLIntegral_congr_fun measurableSet_Ioi e, htop]
  refine (add_le_add (lintegral_Ioc_shearDensity_sub_one_le hq hq.le le_rfl) le_rfl).trans
    (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity)
    (by simp only [add_sub_cancel_left, zero_sub, neg_neg]; positivity)]
  congr 1
  simp only [add_sub_cancel_left]
  field_simp
  ring

/-- `∫_0^s |K₂(s, q)| dq = 1/(4s)` for `s > 0`: there `K₂(s, q) ≥ 0`. -/
theorem lintegral_Ioo_shearDensity_le {s : ℝ} (hs : 0 < s) :
    ∫⁻ q in Ioo 0 s, ‖shearDensity s q‖ₑ ≤ ENNReal.ofReal (1 / (4 * s)) := by
  have hpos : ∀ q ∈ Ioc (0 : ℝ) s, 0 ≤ (s ^ 2 - (q - 0) ^ 2) / (2 * (s ^ 2 + (q - 0) ^ 2) ^ 2) :=
    fun q hq ↦ div_nonneg (by nlinarith [hq.1, hq.2]) (by positivity)
  have e : ∀ q ∈ Ioc (0 : ℝ) s, ‖shearDensity s q‖ₑ =
      ENNReal.ofReal ((s ^ 2 - (q - 0) ^ 2) / (2 * (s ^ 2 + (q - 0) ^ 2) ^ 2)) := by
    intro q hq
    rw [← ofReal_norm, Real.norm_eq_abs, shearDensity_eq, sub_zero,
      abs_of_nonneg (by simpa using hpos q hq)]
  refine (lintegral_mono_set Ioo_subset_Ioc_self).trans ?_
  rw [setLIntegral_congr_fun measurableSet_Ioc e, lintegral_Ioc_ofReal_deriv hs.le
    (g := fun x ↦ (x - 0) / (2 * (s ^ 2 + (x - 0) ^ 2)))
    (fun x _ ↦ (hasDerivAt_sub_div_two_add_sq (by positivity) 0 x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hasDerivAt_sub_div_two_add_sq (by positivity) 0 x) hpos]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp
  ring

/-! ### The rows of the remainder -/

/-- `h_c^+(q) < 1 + δ` for `q < (1 - δ) δ`, `0 < δ ≤ 1/2`: by `(q² + 1)^{1/2} ≤ 1 + q²/2`. -/
theorem upperShearThreshold_lt_of_sq_lt {δ q : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hq : 0 ≤ q)
    (h : q ^ 2 < (1 - δ) ^ 2 * δ ^ 2) : upperShearThreshold q < 1 + δ := by
  have hq' : q < (1 - δ) * δ :=
    lt_of_pow_lt_pow_left₀ 2 (by nlinarith) (by rw [mul_pow]; exact h)
  have hr : Real.sqrt (q ^ 2 + 1) ≤ 1 + q ^ 2 / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg q]⟩
  rw [upperShearThreshold, Real.sqrt_lt' (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hr hq]

/-- The edge `shearMidEdge m q` is at most `m`. -/
theorem shearMidEdge_le_left {m q : ℝ} (hq : 0 < q) : shearMidEdge m q ≤ m := by
  unfold shearMidEdge
  split_ifs with h
  · exact ((horizontalShearMap_lt_upperShearThreshold ⟨hq, h⟩).trans h).le
  · exact le_rfl

/-- **The edge near `m = 1`**: `shearMidEdge (1 + δ) q ≤ 1 + q²/k`, `k = (1 - δ)² δ`, for
`0 < δ ≤ 1/2`. For `q² < k δ`, `h_c^+(q) < 1 + δ` and the radicand of `T_y(1 + δ, q)` is at most
`(1 + q²/k)²`. -/
theorem shearMidEdge_le_of_near_one {δ q : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hq : 0 < q) :
    shearMidEdge (1 + δ) q ≤ 1 + q ^ 2 / ((1 - δ) ^ 2 * δ) := by
  set k := (1 - δ) ^ 2 * δ with hk
  have hk0 : 0 < k := mul_pos (pow_pos (by linarith) 2) hδ
  rcases le_or_gt (k * δ) (q ^ 2) with hX | hX
  · refine (shearMidEdge_le_left hq).trans ?_
    have : δ ≤ q ^ 2 / k := by rw [le_div_iff₀ hk0]; linarith
    linarith
  have hX' : q ^ 2 < (1 - δ) ^ 2 * δ ^ 2 := by rw [hk] at hX; nlinarith
  have hup := upperShearThreshold_lt_of_sq_lt hδ hδ2 hq.le hX'
  simp only [shearMidEdge, hup, ↓reduceIte]
  rw [horizontalShearMap, horizontalShearMap_radicand]
  set s := q ^ 2 / k with hs
  have hs0 : 0 ≤ s := by positivity
  have hsδ : s < δ := by rw [hs, div_lt_iff₀ hk0]; linarith
  have hqs : q ^ 2 = k * s := by rw [hs]; field_simp
  have hden : 0 < (1 + δ) ^ 2 - q ^ 2 - 1 := by nlinarith
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hden, hqs, hk]
  -- `(1 + s)² ((1 + δ)² - X - 1) - (1 + X)((1 + δ)² + 3X - 1) = s δ f` with `X = k s`
  have hc2 : (1 - δ) ^ 2 ≤ 1 - δ := by nlinarith
  have hc4 : (1 - δ) ^ 4 ≤ (1 - δ) ^ 2 := by nlinarith [sq_nonneg (1 - δ)]
  have hf : 0 ≤ (2 + δ) * (2 + s) - 3 * (1 - δ) ^ 4 * δ * s -
      (1 - δ) ^ 2 * (4 + 2 * δ + δ ^ 2 + 2 * s + s ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hc4 (by positivity : (0 : ℝ) ≤ 3 * δ * s)
    have h2 := mul_le_mul_of_nonneg_right hc2
      (by positivity : (0 : ℝ) ≤ 3 * δ * s + 4 + 2 * δ + δ ^ 2 + 2 * s + s ^ 2)
    nlinarith [mul_pos hδ hδ, mul_nonneg hs0 hδ.le]
  have e : (1 + s) ^ 2 * ((1 + δ) ^ 2 - (1 - δ) ^ 2 * δ * s - 1) -
      (1 + (1 - δ) ^ 2 * δ * s) * ((1 + δ) ^ 2 + 3 * ((1 - δ) ^ 2 * δ * s) - 1) =
      s * δ * ((2 + δ) * (2 + s) - 3 * (1 - δ) ^ 4 * δ * s -
        (1 - δ) ^ 2 * (4 + 2 * δ + δ ^ 2 + 2 * s + s ^ 2)) := by ring
  nlinarith [mul_nonneg (mul_nonneg hs0 hδ.le) hf]

/-- **The remainder of a row near `m = 1`**: for `m = 1 + δ`, `0 < δ ≤ 1/2`, `q > 0`,
`∫_1^{shearMidEdge m q} |Δ(p, q)| (2p)^{1/2} dp ≤ √(2m) (δ/(2(4 + q²)) +
∫_1^{min(m, 1 + q²/k)} |K₂(p - 1, q)| dp)`. -/
theorem lintegral_shearMidRemainder_le {δ q : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hq : 0 < q) :
    ∫⁻ p in Ioo 1 (shearMidEdge (1 + δ) q),
        ‖shearDifference p q‖ₑ * ENNReal.ofReal ((2 * p) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal (Real.sqrt (2 * (1 + δ))) * (ENNReal.ofReal (δ / (2 * (4 + q ^ 2))) +
        ∫⁻ p in Ioo 1 (min (1 + δ) (1 + q ^ 2 / ((1 - δ) ^ 2 * δ))),
          ‖shearDensity (p - 1) q‖ₑ) := by
  set E := min (1 + δ) (1 + q ^ 2 / ((1 - δ) ^ 2 * δ))
  have hE : shearMidEdge (1 + δ) q ≤ E :=
    le_min (shearMidEdge_le_left hq) (shearMidEdge_le_of_near_one hδ hδ2 hq)
  have hpt : ∀ p ∈ Ioo 1 E, ‖shearDifference p q‖ₑ * ENNReal.ofReal ((2 * p) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal (Real.sqrt (2 * (1 + δ))) *
        (ENNReal.ofReal (1 / (2 * (4 + q ^ 2))) + ‖shearDensity (p - 1) q‖ₑ) := by
    intro p hp
    have hpm : p ≤ 1 + δ := hp.2.le.trans (min_le_left _ _)
    rw [mul_comm]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
    · rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (by linarith [hp.1]) (by linarith) (by norm_num)
    · refine (eNorm_sub_le).trans (add_le_add ?_ le_rfl)
      rw [← ofReal_norm, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ((abs_shearDensity_le _ _).trans ?_)
      gcongr
      nlinarith [hp.1]
  have hvol : volume (Ioo (1 : ℝ) E) ≤ ENNReal.ofReal δ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_le_ofReal
      (by linarith [min_le_left (1 + δ) (1 + q ^ 2 / ((1 - δ) ^ 2 * δ))])
  calc ∫⁻ p in Ioo 1 (shearMidEdge (1 + δ) q),
        ‖shearDifference p q‖ₑ * ENNReal.ofReal ((2 * p) ^ (1 / 2 : ℝ))
      ≤ ∫⁻ p in Ioo 1 E, ‖shearDifference p q‖ₑ * ENNReal.ofReal ((2 * p) ^ (1 / 2 : ℝ)) :=
        lintegral_mono_set (Ioo_subset_Ioo_right hE)
    _ ≤ ∫⁻ p in Ioo 1 E, ENNReal.ofReal (Real.sqrt (2 * (1 + δ))) *
          (ENNReal.ofReal (1 / (2 * (4 + q ^ 2))) + ‖shearDensity (p - 1) q‖ₑ) :=
        setLIntegral_mono' measurableSet_Ioo hpt
    _ = ENNReal.ofReal (Real.sqrt (2 * (1 + δ))) *
          (ENNReal.ofReal (1 / (2 * (4 + q ^ 2))) * volume (Ioo (1 : ℝ) E) +
            ∫⁻ p in Ioo 1 E, ‖shearDensity (p - 1) q‖ₑ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left measurable_const, setLIntegral_const]
    _ ≤ _ := by
        have h : ENNReal.ofReal (1 / (2 * (4 + q ^ 2))) * volume (Ioo (1 : ℝ) E) ≤
            ENNReal.ofReal (δ / (2 * (4 + q ^ 2))) := by
          calc _ ≤ ENNReal.ofReal (1 / (2 * (4 + q ^ 2))) * ENNReal.ofReal δ := by gcongr
            _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
        gcongr

/-- The row integral of `|K₂(p - 1, q)|` up to `min(1 + δ, 1 + q²/k)`, `k = (1 - δ)² δ`, in
three ranges of `q`: `≤ k/(2(k² + q²))` for `q ≤ k`, `≤ 1/(2q)`, and `≤ δ/(2(δ² + q²))` for
`q ≥ δ`. -/
theorem lintegral_shearDensity_sub_one_min_le {δ q : ℝ} (hδ : 0 < δ) (hq : 0 < q) :
    let k := (1 - δ) ^ 2 * δ
    let J := ∫⁻ p in Ioo 1 (min (1 + δ) (1 + q ^ 2 / k)), ‖shearDensity (p - 1) q‖ₑ
    J ≤ ENNReal.ofReal (1 / (2 * q)) ∧ (q ≤ k → J ≤ ENNReal.ofReal (k / (2 * (k ^ 2 + q ^ 2)))) ∧
      (δ ≤ q → J ≤ ENNReal.ofReal (δ / (2 * (δ ^ 2 + q ^ 2)))) := by
  intro k J
  refine ⟨(lintegral_mono_set Ioo_subset_Ioi_self).trans
    (lintegral_Ioi_shearDensity_sub_one_le hq), fun hqk ↦ ?_, fun hδq ↦ ?_⟩
  · have hk0 : 0 < k := hq.trans_le hqk
    have hL : q ^ 2 / k ≤ q := by rw [div_le_iff₀ hk0]; nlinarith
    refine (lintegral_mono_set
      (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (min_le_right _ _)))).trans
      ((lintegral_Ioc_shearDensity_sub_one_le hq (by positivity) hL).trans (le_of_eq ?_))
    congr 1
    field_simp
  · refine (lintegral_mono_set
      (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (min_le_left _ _)))).trans
      ((lintegral_Ioc_shearDensity_sub_one_le hq hδ.le hδq).trans (le_of_eq ?_))
    congr 1
    ring

/-- `∫_0^k k/(2(k² + q²)) dq = π/8` for `k > 0`. -/
theorem lintegral_Ioc_div_two_sq_add_sq {k : ℝ} (hk : 0 < k) :
    ∫⁻ q in Ioc 0 k, ENNReal.ofReal (k / (2 * (k ^ 2 + q ^ 2))) = ENNReal.ofReal (Real.pi / 8) := by
  have hd : ∀ x, HasDerivAt (fun x ↦ Real.arctan (x / k) / 2) (k / (2 * (k ^ 2 + x ^ 2))) x :=
    fun x ↦ ((hasDerivAt_arctan_div_const x).div_const 2).congr_deriv (by rw [div_div, mul_comm])
  rw [lintegral_Ioc_ofReal_deriv hk.le (g := fun x ↦ Real.arctan (x / k) / 2)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
    (fun x _ ↦ by positivity)]
  congr 1
  rw [div_self hk.ne', Real.arctan_one, zero_div, Real.arctan_zero]
  ring

/-- `∫_δ^∞ δ/(2(δ² + q²)) dq = π/8` for `δ > 0`. -/
theorem lintegral_Ioi_div_two_sq_add_sq {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ q in Ioi δ, ENNReal.ofReal (δ / (2 * (δ ^ 2 + q ^ 2))) = ENNReal.ofReal (Real.pi / 8) := by
  have hlim : Tendsto (fun x : ℝ ↦ Real.arctan (x / δ) / 2) atTop (𝓝 (Real.pi / 2 / 2)) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const hδ)).div_const 2
  rw [lintegral_Ioi_ofReal_deriv (g := fun x ↦ Real.arctan (x / δ) / 2)
    (fun x _ ↦ ((hasDerivAt_arctan_div_const x).div_const 2).congr_deriv
      (by rw [div_div, mul_comm]))
    (fun x _ ↦ by positivity) hlim]
  congr 1
  rw [div_self hδ.ne', Real.arctan_one]
  ring

/-- `∫_k^δ 1/(2q) dq ≤ (1/(1 - δ)² - 1)/2` for `k = (1 - δ)² δ`, `0 < δ < 1`. -/
theorem lintegral_Ioc_inv_two_mul_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∫⁻ q in Ioc ((1 - δ) ^ 2 * δ) δ, ENNReal.ofReal (1 / (2 * q)) ≤
      ENNReal.ofReal ((1 / (1 - δ) ^ 2 - 1) / 2) := by
  have hc : 0 < (1 - δ) ^ 2 := by nlinarith
  have hk0 : 0 < (1 - δ) ^ 2 * δ := mul_pos hc hδ
  have hkδ : (1 - δ) ^ 2 * δ ≤ δ := mul_le_of_le_one_left hδ.le (by nlinarith)
  rw [lintegral_Ioc_ofReal_deriv hkδ (g := fun x ↦ Real.log x / 2)
    ((Real.continuousOn_log.mono fun x (hx : x ∈ Icc _ δ) ↦ (hk0.trans_le hx.1).ne').div_const 2)
    (fun x (hx : x ∈ Ioo _ δ) ↦ ((Real.hasDerivAt_log (hk0.trans hx.1).ne').div_const 2).congr_deriv
      (by field_simp)) (fun x (hx : x ∈ Ioc _ δ) ↦ by have := hk0.trans hx.1; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sub_div, ← Real.log_div hδ.ne' hk0.ne']
  have e : δ / ((1 - δ) ^ 2 * δ) = 1 / (1 - δ) ^ 2 := by field_simp
  rw [e]
  have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / (1 - δ) ^ 2)
  linarith

/-- **The remainders over all rows near `m = 1`**:
`∫_{q > 0} ∫_1^{min(m, 1 + q²/k)} |K₂(p - 1, q)| dp dq ≤ π/4 + (1/(1 - δ)² - 1)/2`. -/
theorem lintegral_lintegral_shearDensity_sub_one_min_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∫⁻ q in Ioi 0, ∫⁻ p in Ioo 1 (min (1 + δ) (1 + q ^ 2 / ((1 - δ) ^ 2 * δ))),
        ‖shearDensity (p - 1) q‖ₑ ≤
      ENNReal.ofReal (Real.pi / 4 + (1 / (1 - δ) ^ 2 - 1) / 2) := by
  set k := (1 - δ) ^ 2 * δ with hk
  have hc : 0 < (1 - δ) ^ 2 := by nlinarith
  have hk0 : 0 < k := mul_pos hc hδ
  have hkδ : k ≤ δ := mul_le_of_le_one_left hδ.le (by nlinarith)
  rw [← Ioc_union_Ioi_eq_Ioi hk0.le, ← Ioc_union_Ioi_eq_Ioi hkδ]
  refine (lintegral_union_le _ _ _).trans ((add_le_add le_rfl (lintegral_union_le _ _ _)).trans ?_)
  have h1 := setLIntegral_mono' (μ := volume) measurableSet_Ioc fun q (hq : q ∈ Ioc 0 k) ↦
    (lintegral_shearDensity_sub_one_min_le hδ hq.1).2.1 hq.2
  have h2 := setLIntegral_mono' (μ := volume) measurableSet_Ioc fun q (hq : q ∈ Ioc k δ) ↦
    (lintegral_shearDensity_sub_one_min_le hδ (hk0.trans hq.1)).1
  have h3 := setLIntegral_mono' (μ := volume) measurableSet_Ioi fun q (hq : q ∈ Ioi δ) ↦
    (lintegral_shearDensity_sub_one_min_le hδ (hδ.trans hq)).2.2 (le_of_lt hq)
  rw [lintegral_Ioc_div_two_sq_add_sq hk0] at h1
  rw [lintegral_Ioi_div_two_sq_add_sq hδ] at h3
  refine (add_le_add h1 (add_le_add (h2.trans (lintegral_Ioc_inv_two_mul_le hδ hδ1)) h3)).trans
    (le_of_eq ?_)
  have hlog : 0 ≤ (1 / (1 - δ) ^ 2 - 1) / 2 := by
    have : 1 ≤ 1 / (1 - δ) ^ 2 := by rw [le_div_iff₀ hc]; nlinarith
    linarith
  rw [← ENNReal.ofReal_add hlog (by positivity),
    ← ENNReal.ofReal_add (by positivity) (add_nonneg hlog (by positivity))]
  congr 1
  ring

/-! ### The transported part -/

/-- `h_c^+(q) ≥ 1 + q` for `q ≥ 0`. -/
theorem one_add_le_upperShearThreshold {q : ℝ} (hq : 0 ≤ q) : 1 + q ≤ upperShearThreshold q := by
  have h1 : 1 ≤ Real.sqrt (q ^ 2 + 1) := Real.one_le_sqrt.2 (by nlinarith)
  rw [upperShearThreshold, ← Real.sqrt_sq (by linarith : 0 ≤ 1 + q)]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- The column `p = 1 + s` of the transported part: `√s ∫_0^s |Δ(p, q)| dq ≤ 1/(4√s) + √s³/8`
for `s > 0`, by `|K₂(p + 1, q)| ≤ 1/8`. -/
theorem lintegral_Ioo_shearDifference_mul_le {p : ℝ} (hp : 1 < p) :
    (∫⁻ q in Ioo 0 (p - 1), ‖shearDifference p q‖ₑ) * ENNReal.ofReal (Real.sqrt (p - 1)) ≤
      ENNReal.ofReal (1 / (4 * Real.sqrt (p - 1)) + Real.sqrt (p - 1) ^ 3 / 8) := by
  have hs : 0 < p - 1 := by linarith
  have hpt : ∀ q ∈ Ioo 0 (p - 1),
      ‖shearDifference p q‖ₑ ≤ ENNReal.ofReal (1 / 8) + ‖shearDensity (p - 1) q‖ₑ := by
    intro q _
    refine (eNorm_sub_le).trans (add_le_add ?_ le_rfl)
    rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_shearDensity_le _ _).trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg q]
  calc (∫⁻ q in Ioo 0 (p - 1), ‖shearDifference p q‖ₑ) * ENNReal.ofReal (Real.sqrt (p - 1))
      ≤ (ENNReal.ofReal (1 / 8) * volume (Ioo (0 : ℝ) (p - 1)) +
          ∫⁻ q in Ioo 0 (p - 1), ‖shearDensity (p - 1) q‖ₑ) *
            ENNReal.ofReal (Real.sqrt (p - 1)) := by
        gcongr
        refine (setLIntegral_mono' measurableSet_Ioo hpt).trans (le_of_eq ?_)
        rw [lintegral_add_left measurable_const, setLIntegral_const]
    _ ≤ (ENNReal.ofReal ((p - 1) / 8) + ENNReal.ofReal (1 / (4 * (p - 1)))) *
          ENNReal.ofReal (Real.sqrt (p - 1)) := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num), sub_zero]
        gcongr
        · exact le_of_eq (by ring_nf)
        · exact lintegral_Ioo_shearDensity_le hs
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hr : 0 < Real.sqrt (p - 1) := Real.sqrt_pos.2 hs
        have e : p - 1 = Real.sqrt (p - 1) ^ 2 := (Real.sq_sqrt hs.le).symm
        set r := Real.sqrt (p - 1)
        rw [e]
        field_simp
        ring

/-- **The transported part near `m = 1`**: for `m = 1 + δ`, `δ > 0`,
`∫_{q > 0} ∫_{h_c^+(q)}^{m} |Δ(p, q)| |p - T_y(p, q)|^{1/2} dp dq ≤ √δ/2 + √δ⁵/20`. -/
theorem lintegral_shearMidTransport_le {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ q in Ioi 0, ∫⁻ p in Ioo (upperShearThreshold q) (1 + δ),
        ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal (Real.sqrt δ / 2 + Real.sqrt δ ^ 5 / 20) := by
  set S : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ x.1 < x.2 - 1 ∧ x.2 < 1 + δ} with hS
  set f : ℝ × ℝ → ℝ≥0∞ :=
    fun x ↦ ‖shearDifference x.2 x.1‖ₑ * ENNReal.ofReal (Real.sqrt (x.2 - 1)) with hf
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst (measurable_snd.sub_const 1)).inter
        (measurableSet_lt measurable_snd measurable_const))
  have hfm : Measurable f :=
    (measurable_shearDifference.comp (measurable_snd.prodMk measurable_fst)).eNorm.mul
      (measurable_snd.sub_const 1).sqrt.ennreal_ofReal
  -- the rows: `h_c^+(q) < p` gives `q < p - 1` and `|p - T_y(p, q)| ≤ p - 1`
  have hrow : ∀ q ∈ Ioi (0 : ℝ), ∫⁻ p in Ioo (upperShearThreshold q) (1 + δ),
      ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ)) ≤
        ∫⁻ p, S.indicator f (q, p) := by
    intro q hq
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun p ↦ ?_
    by_cases hp : p ∈ Ioo (upperShearThreshold q) (1 + δ)
    · have hD : (p, q) ∈ upperShearDomain := ⟨hq, hp.1⟩
      have h1 := one_add_le_upperShearThreshold (le_of_lt hq)
      have hT1 := one_lt_horizontalShearMap hD
      have hTh := horizontalShearMap_lt_upperShearThreshold hD
      have hqp : (q, p) ∈ S := ⟨hq, by linarith [hp.1], hp.2⟩
      rw [indicator_of_mem hp, indicator_of_mem hqp]
      simp only [hf]
      gcongr ‖_‖ₑ * ENNReal.ofReal ?_
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (abs_nonneg _)
        (abs_le.2 ⟨by linarith [hp.1], by linarith [hp.1]⟩) (by norm_num)
    · rw [indicator_of_notMem hp]
      positivity
  -- the columns: `q ∈ (0, p - 1)`
  have hcol : ∀ p, ∫⁻ q, S.indicator f (q, p) ≤ (Ioc 1 (1 + δ)).indicator
      (fun p ↦ ENNReal.ofReal (1 / (4 * Real.sqrt (p - 1)) + Real.sqrt (p - 1) ^ 3 / 8)) p := by
    intro p
    by_cases hp : p ∈ Ioc 1 (1 + δ)
    · rw [indicator_of_mem hp]
      refine le_trans ?_ (lintegral_Ioo_shearDifference_mul_le hp.1)
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun q ↦ ?_
      by_cases hqp : (q, p) ∈ S
      · have h' := hqp
        obtain ⟨hq0, hqs, _⟩ := h'
        rw [indicator_of_mem hqp, indicator_of_mem (show q ∈ Ioo 0 (p - 1) from ⟨hq0, hqs⟩)]
      · rw [indicator_of_notMem hqp]
        positivity
    · have h0 : ∀ q, S.indicator f (q, p) = 0 := fun q ↦ indicator_of_notMem
        (fun h ↦ by obtain ⟨h1, h2, h3⟩ := h; exact hp ⟨by linarith, h3.le⟩) _
      simp only [h0, lintegral_zero, zero_le]
  have hg : ∀ x ∈ Ioo (1 : ℝ) (1 + δ), HasDerivAt
      (fun x ↦ Real.sqrt (x - 1) / 2 + Real.sqrt (x - 1) ^ 5 / 20)
      (1 / (4 * Real.sqrt (x - 1)) + Real.sqrt (x - 1) ^ 3 / 8) x := by
    intro x hx
    have hs : x - 1 ≠ 0 := by linarith [hx.1]
    have hr : 0 < Real.sqrt (x - 1) := Real.sqrt_pos.2 (by linarith [hx.1])
    have h := ((hasDerivAt_id' x).sub_const 1).sqrt hs
    refine ((h.div_const 2).add ((h.pow 5).div_const 20)).congr_deriv ?_
    field_simp
    ring
  calc ∫⁻ q in Ioi 0, ∫⁻ p in Ioo (upperShearThreshold q) (1 + δ),
        ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ))
      ≤ ∫⁻ q in Ioi 0, ∫⁻ p, S.indicator f (q, p) := setLIntegral_mono' measurableSet_Ioi hrow
    _ ≤ ∫⁻ q, ∫⁻ p, S.indicator f (q, p) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ p, ∫⁻ q, S.indicator f (q, p) :=
        lintegral_lintegral_swap ((hfm.indicator hSm).comp_aemeasurable aemeasurable_id)
    _ ≤ ∫⁻ p, (Ioc 1 (1 + δ)).indicator
          (fun p ↦ ENNReal.ofReal (1 / (4 * Real.sqrt (p - 1)) + Real.sqrt (p - 1) ^ 3 / 8)) p :=
        lintegral_mono hcol
    _ = _ := by
        rw [lintegral_indicator measurableSet_Ioc, lintegral_Ioc_ofReal_deriv (by linarith)
          (g := fun x ↦ Real.sqrt (x - 1) / 2 + Real.sqrt (x - 1) ^ 5 / 20)
          (by fun_prop) hg (fun x _ ↦ by positivity)]
        simp only [add_sub_cancel_left, sub_self, Real.sqrt_zero]
        ring_nf

/-! ### The bound -/

/-- **`C_{mid,1}(m)` near `m = 1`**: for `m = 1 + δ`, `0 < δ ≤ 1/2`,
`C_{mid,1}(m) ≤ 2 √δ + √δ⁵/5 + √(2m) (π/2 + π δ/4 + 1/(1 - δ)² - 1)`. -/
theorem shearVerticalMidCost_le_of_near_one {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    shearVerticalMidCost (1 + δ) ≤ ENNReal.ofReal (2 * Real.sqrt δ + Real.sqrt δ ^ 5 / 5 +
      Real.sqrt (2 * (1 + δ)) * (Real.pi / 2 + Real.pi * δ / 4 + (1 / (1 - δ) ^ 2 - 1))) := by
  have hδ1 : δ < 1 := by linarith
  have hc : 0 < (1 - δ) ^ 2 := pow_pos (by linarith) 2
  have hL : 0 ≤ (1 / (1 - δ) ^ 2 - 1) / 2 := by
    have : 1 ≤ 1 / (1 - δ) ^ 2 := by rw [le_div_iff₀ hc]; nlinarith
    linarith
  set A : ℝ → ℝ≥0∞ := fun q ↦ ∫⁻ p in Ioo (upperShearThreshold q) (1 + δ),
    ‖shearDifference p q‖ₑ * ENNReal.ofReal (|p - horizontalShearMap p q| ^ (1 / 2 : ℝ)) with hA
  set c := Real.sqrt (2 * (1 + δ))
  set J : ℝ → ℝ≥0∞ := fun q ↦ ∫⁻ p in Ioo 1 (min (1 + δ) (1 + q ^ 2 / ((1 - δ) ^ 2 * δ))),
    ‖shearDensity (p - 1) q‖ₑ with hJ
  have hup : Measurable upperShearThreshold := by
    have : Measurable fun q : ℝ ↦ q ^ 2 + 1 + 2 * q * Real.sqrt (q ^ 2 + 1) := by fun_prop
    exact this.sqrt
  have hAm : Measurable A := measurable_setLIntegral_Ioo hup measurable_const
    (measurable_shearDifference.eNorm.mul
      ((continuous_abs.measurable.comp (measurable_fst.sub measurable_horizontalShearMap)).pow_const
        _).ennreal_ofReal)
  have hFm : Measurable fun q : ℝ ↦ ENNReal.ofReal (δ / (2 * (4 + q ^ 2))) :=
    (by fun_prop : Measurable fun q : ℝ ↦ δ / (2 * (4 + q ^ 2))).ennreal_ofReal
  have hrow : ∀ q ∈ Ioi (0 : ℝ), shearMidRowCost (1 + δ) q ≤
      2 * A q + ENNReal.ofReal c * (ENNReal.ofReal (δ / (2 * (4 + q ^ 2))) + J q) :=
    fun q hq ↦ add_le_add le_rfl (lintegral_shearMidRemainder_le hδ hδ2 hq)
  have hq4 : ∫⁻ q in Ioi 0, ENNReal.ofReal (δ / (2 * (4 + q ^ 2))) ≤
      ENNReal.ofReal (Real.pi * δ / 8) := by
    calc ∫⁻ q in Ioi 0, ENNReal.ofReal (δ / (2 * (4 + q ^ 2)))
        = ∫⁻ q in Ioi 0, ENNReal.ofReal δ * ENNReal.ofReal (1 / (2 * ((q - 0) ^ 2 + 2 ^ 2))) :=
          setLIntegral_congr_fun measurableSet_Ioi fun q _ ↦ by
            rw [← ENNReal.ofReal_mul hδ.le]
            congr 1
            ring
      _ = ENNReal.ofReal δ * ∫⁻ q in Ioi 0, ENNReal.ofReal (1 / (2 * ((q - 0) ^ 2 + 2 ^ 2))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal δ * ENNReal.ofReal (Real.pi / (4 * 2)) := by
          gcongr
          exact lintegral_Ioi_inv_sq_add_le le_rfl two_pos
      _ = _ := by
          rw [← ENNReal.ofReal_mul hδ.le]
          congr 1
          ring
  have key : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      2 * (2 * ENNReal.ofReal a + ENNReal.ofReal b * (ENNReal.ofReal c + ENNReal.ofReal d)) =
        ENNReal.ofReal (2 * (2 * a + b * (c + d))) := by
    intro a b c d ha hb hc hd
    rw [ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_add (mul_nonneg zero_le_two ha) (mul_nonneg hb (add_nonneg hc hd)),
      ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul hb,
      ENNReal.ofReal_add hc hd, ENNReal.ofReal_ofNat]
  calc shearVerticalMidCost (1 + δ) = 2 * ∫⁻ q in Ioi 0, shearMidRowCost (1 + δ) q := rfl
    _ ≤ 2 * ∫⁻ q in Ioi 0,
          (2 * A q + ENNReal.ofReal c * (ENNReal.ofReal (δ / (2 * (4 + q ^ 2))) + J q)) := by
        gcongr 2 * ?_
        exact setLIntegral_mono' measurableSet_Ioi hrow
    _ = 2 * ((2 * ∫⁻ q in Ioi 0, A q) + ENNReal.ofReal c *
          ((∫⁻ q in Ioi 0, ENNReal.ofReal (δ / (2 * (4 + q ^ 2)))) + ∫⁻ q in Ioi 0, J q)) := by
        rw [lintegral_add_left (hAm.const_mul 2), lintegral_const_mul 2 hAm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hFm]
    _ ≤ 2 * (2 * ENNReal.ofReal (Real.sqrt δ / 2 + Real.sqrt δ ^ 5 / 20) + ENNReal.ofReal c *
          (ENNReal.ofReal (Real.pi * δ / 8) +
            ENNReal.ofReal (Real.pi / 4 + (1 / (1 - δ) ^ 2 - 1) / 2))) := by
        gcongr
        · exact lintegral_shearMidTransport_le hδ
        · exact lintegral_lintegral_shearDensity_sub_one_min_le hδ hδ1
    _ = _ := by
        rw [key _ _ _ _ (by positivity) (by positivity) (by positivity)
          (add_nonneg (by positivity) hL)]
        congr 1
        ring

/-! ### The terms of `C₄(τ)` near `m = 1` -/

/-- The bound `2 √δ + √δ⁵/5 + √(2(1 + δ)) (π/2 + π δ/4 + 1/(1 - δ)² - 1)` of `C_{mid,1}(1 + δ)`
(`shearVerticalMidCost_le_of_near_one`). -/
noncomputable def shearMidNearOneBound (δ : ℝ) : ℝ :=
  2 * Real.sqrt δ + Real.sqrt δ ^ 5 / 5 +
    Real.sqrt (2 * (1 + δ)) * (Real.pi / 2 + Real.pi * δ / 4 + (1 / (1 - δ) ^ 2 - 1))

/-- The bound of `C_{mid,1}(1 + δ)` grows with `δ ∈ (0, 1)`. -/
theorem shearMidNearOneBound_mono {x δ : ℝ} (hx : 0 ≤ x) (hxδ : x ≤ δ) (hδ : δ < 1) :
    shearMidNearOneBound x ≤ shearMidNearOneBound δ := by
  have hb : 0 ≤ Real.pi / 2 + Real.pi * x / 4 + (1 / (1 - x) ^ 2 - 1) := by
    have : 1 ≤ 1 / (1 - x) ^ 2 := by
      rw [le_div_iff₀ (pow_pos (by linarith) 2)]
      nlinarith
    have := Real.pi_pos
    nlinarith
  have hinv : 1 / (1 - x) ^ 2 ≤ 1 / (1 - δ) ^ 2 :=
    one_div_le_one_div_of_le (pow_pos (by linarith) 2)
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have hs : Real.sqrt x ≤ Real.sqrt δ := Real.sqrt_le_sqrt hxδ
  have hπx : Real.pi * x / 4 ≤ Real.pi * δ / 4 := by gcongr
  unfold shearMidNearOneBound
  exact add_le_add (add_le_add (by gcongr) (by gcongr))
    (mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (by linarith) hb (Real.sqrt_nonneg _))

/-- `C_{mid,1}(m) ≤ shearMidNearOneBound δ` for `1 < m ≤ 1 + δ`, `δ ≤ 1/2`. -/
theorem shearVerticalMidCost_le_nearOneBound {m δ : ℝ} (hm : 1 < m) (hmδ : m ≤ 1 + δ)
    (hδ2 : δ ≤ 1 / 2) :
    shearVerticalMidCost m ≤ ENNReal.ofReal (shearMidNearOneBound δ) := by
  calc shearVerticalMidCost m = shearVerticalMidCost (1 + (m - 1)) := by rw [add_sub_cancel]
    _ ≤ ENNReal.ofReal (shearMidNearOneBound (m - 1)) :=
        shearVerticalMidCost_le_of_near_one (by linarith) (by linarith)
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        (shearMidNearOneBound_mono (by linarith) (by linarith) (by linarith))

/-- `C_{mid,1}` near `m = 1` exceeds its limit `(π/2) √2` by `shearMidNearOneBound δ - (π/2) √2`,
which is nonnegative. -/
theorem pi_div_two_mul_sqrt_two_le_shearMidNearOneBound {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    Real.pi / 2 * Real.sqrt 2 ≤ shearMidNearOneBound δ := by
  have h0 := shearMidNearOneBound_mono le_rfl hδ hδ1
  refine le_trans (le_of_eq ?_) h0
  simp [shearMidNearOneBound]
  ring

/-- The check in rationals of a term of `C₄(τ)` near `m = 1`: with `t ≥ τ`, `pl ≤ π`, `r ≥ √δ`,
`c ≥ √(2(1 + δ))` and `w ≤ √2`, `t ((2r + r⁵/5 + c (1/(1 - δ)² - 1))/pl + c (1/2 + δ/4) - w/2)
≤ (B - A) w`: the excess of `C_{mid,1}` over `(π/2) √2` costs at most `(B - A) π` in
`C₄(τ)/π`. -/
def shearNearOneCheck (δ t A B pl r c w : ℚ) : Bool :=
  decide (0 < δ ∧ δ ≤ 1 / 2 ∧ 0 ≤ r ∧ δ ≤ r ^ 2 ∧ 0 ≤ c ∧ 2 * (1 + δ) ≤ c ^ 2 ∧ 0 ≤ w ∧
    w ^ 2 ≤ 2 ∧ 0 < pl ∧ 0 ≤ t ∧ 0 ≤ A ∧ A ≤ B ∧
    t * ((2 * r + r ^ 5 / 5 + c * (1 / (1 - δ) ^ 2 - 1)) / pl + c * (1 / 2 + δ / 4) - w / 2) ≤
      (B - A) * w)

/-- What `shearNearOneCheck` gives in reals: `0 < δ ≤ 1/2`, `0 ≤ A` and
`τ (shearMidNearOneBound δ - (π/2) √2) ≤ (B - A) √2 π`. -/
theorem shearNearOneCheck_spec {τ : ℝ} {δ t A B pl r c w : ℚ}
    (h : shearNearOneCheck δ t A B pl r c w = true) (hτ0 : 0 ≤ τ) (hτ : τ ≤ t)
    (hpl : (pl : ℝ) ≤ Real.pi) :
    0 < (δ : ℝ) ∧ (δ : ℝ) ≤ 1 / 2 ∧ 0 ≤ (A : ℝ) ∧
      τ * (shearMidNearOneBound δ - Real.pi / 2 * Real.sqrt 2) ≤
        ((B : ℝ) - A) * Real.sqrt 2 * Real.pi := by
  simp only [shearNearOneCheck, decide_eq_true_eq] at h
  obtain ⟨hδ, hδ2, hr, hδr, hc, hcc, hw, hww, hpl0, ht, hA, hAB, hmain⟩ := h
  have hδ' : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hδ2' : (δ : ℝ) ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).2 hδ2
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  refine ⟨hδ', hδ2', by exact_mod_cast hA, ?_⟩
  have hr' : Real.sqrt δ ≤ r := Real.sqrt_le_iff.2 ⟨by exact_mod_cast hr, by exact_mod_cast hδr⟩
  have hc' : Real.sqrt (2 * (1 + δ)) ≤ c :=
    Real.sqrt_le_iff.2 ⟨by exact_mod_cast hc, by exact_mod_cast hcc⟩
  have hw' : (w : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hww)
  have hmain' : (t : ℝ) * ((2 * r + r ^ 5 / 5 + c * (1 / (1 - δ) ^ 2 - 1)) / pl +
      c * (1 / 2 + δ / 4) - w / 2) ≤ ((B : ℝ) - A) * w := by
    have h := (Rat.cast_le (K := ℝ)).2 hmain
    simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat] using h
  have hpl0' : (0 : ℝ) < pl := by exact_mod_cast hpl0
  have hc1 : 0 < 1 - (δ : ℝ) := by linarith
  have hL : 0 ≤ 1 / (1 - (δ : ℝ)) ^ 2 - 1 := by
    have : 1 ≤ 1 / (1 - (δ : ℝ)) ^ 2 := by rw [le_div_iff₀ (pow_pos hc1 2)]; nlinarith
    linarith
  -- `shearMidNearOneBound δ - (π/2) √2 = X + π Y`
  set X := 2 * Real.sqrt δ + Real.sqrt δ ^ 5 / 5 + Real.sqrt (2 * (1 + δ)) *
    (1 / (1 - (δ : ℝ)) ^ 2 - 1)
  set Y := Real.sqrt (2 * (1 + δ)) * (1 / 2 + (δ : ℝ) / 4) - Real.sqrt 2 / 2
  have hE : shearMidNearOneBound δ - Real.pi / 2 * Real.sqrt 2 = X + Real.pi * Y := by
    simp only [shearMidNearOneBound, X, Y]
    ring
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by
    have h2 : Real.sqrt 2 ≤ Real.sqrt (2 * (1 + δ)) := Real.sqrt_le_sqrt (by linarith)
    have := Real.sqrt_nonneg 2
    simp only [Y]
    nlinarith
  have hXr : X ≤ 2 * r + r ^ 5 / 5 + c * (1 / (1 - δ) ^ 2 - 1) := by
    simp only [X]
    gcongr
  have hYr : Y ≤ c * (1 / 2 + δ / 4) - w / 2 := by
    simp only [Y]
    gcongr
  have hπ := Real.pi_pos
  have ht' : (0 : ℝ) ≤ t := hτ0.trans hτ
  have hXp : X ≤ (2 * r + r ^ 5 / 5 + c * (1 / (1 - δ) ^ 2 - 1)) / pl * Real.pi := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpl0']
    exact mul_le_mul hXr hpl hpl0'.le (hX0.trans hXr)
  have hBA : (0 : ℝ) ≤ B - A := by
    have : (A : ℝ) ≤ B := by exact_mod_cast hAB
    linarith
  have hYp := mul_le_mul_of_nonneg_left hYr hπ.le
  rw [hE]
  calc τ * (X + Real.pi * Y) ≤ t * (X + Real.pi * Y) :=
        mul_le_mul_of_nonneg_right hτ (by positivity)
    _ ≤ t * (((2 * r + r ^ 5 / 5 + c * (1 / (1 - δ) ^ 2 - 1)) / pl +
          c * (1 / 2 + δ / 4) - w / 2) * Real.pi) := by
        refine mul_le_mul_of_nonneg_left ?_ ht'
        linarith
    _ ≤ ((B : ℝ) - A) * w * Real.pi := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hmain' hπ.le
    _ ≤ ((B : ℝ) - A) * Real.sqrt 2 * Real.pi := by gcongr

/-- **A term of `C₄(τ)` near `m = 1`**: for `1 < m ≤ 1 + δ`, the term
`(C_out(m) + τ (C_in + C_{mid,1}(m)))/√2` of `C₄(τ)` (`shearVerticalConstant`) is at most `B π`
when `C₃(τ) ≤ A π` and `shearNearOneCheck δ t A B pl r c w` holds, with `τ ≤ t` and `pl ≤ π`:
`C_out(m) ≤ C_{mid,2} = C_out(1)`, and `C_{mid,1}(m)` exceeds the term `(π/2) √2` of `C₃(τ)` by
at most `shearMidNearOneBound δ - (π/2) √2`. -/
theorem shearVerticalTerm_le_of_near_one {τ : ℝ} {δ t A B pl r c w : ℚ} (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ t) (hpl : (pl : ℝ) ≤ Real.pi)
    (hC₃ : shearVerticalResidualConstant τ / ENNReal.ofReal Real.pi ≤ ENNReal.ofReal A)
    (hcheck : shearNearOneCheck δ t A B pl r c w = true) {m : ℝ} (hm : 1 < m)
    (hmδ : m ≤ 1 + δ) :
    (shearVerticalOuterCost m + ENNReal.ofReal τ *
      (shearVerticalInnerCost + shearVerticalMidCost m)) / ENNReal.ofReal (Real.sqrt 2) /
        ENNReal.ofReal Real.pi ≤ ENNReal.ofReal B := by
  obtain ⟨hδ, hδ2, hA, hnum⟩ := shearNearOneCheck_spec hcheck hτ0 hτ hpl
  set E := shearMidNearOneBound δ - Real.pi / 2 * Real.sqrt 2
  have hE0 : 0 ≤ E := sub_nonneg.2 (pi_div_two_mul_sqrt_two_le_shearMidNearOneBound hδ.le
    (by linarith))
  have hO : shearVerticalOuterCost m ≤ shearVerticalOuterCost 1 := by
    unfold shearVerticalOuterCost
    gcongr 4 * ?_
    exact lintegral_mono_set (Ioi_subset_Ioi hm.le)
  have hM : shearVerticalMidCost m ≤
      ENNReal.ofReal (Real.pi / 2 * Real.sqrt 2) + ENNReal.ofReal E := by
    rw [← ENNReal.ofReal_add (by positivity) hE0, add_sub_cancel]
    exact shearVerticalMidCost_le_nearOneBound hm hmδ hδ2
  have hs : 0 < Real.sqrt 2 := by positivity
  calc (shearVerticalOuterCost m + ENNReal.ofReal τ *
        (shearVerticalInnerCost + shearVerticalMidCost m)) / ENNReal.ofReal (Real.sqrt 2) /
          ENNReal.ofReal Real.pi
      ≤ (shearVerticalOuterCost 1 + ENNReal.ofReal τ * (shearVerticalInnerCost +
          ENNReal.ofReal (Real.pi / 2 * Real.sqrt 2) + ENNReal.ofReal E)) /
            ENNReal.ofReal (Real.sqrt 2) / ENNReal.ofReal Real.pi := by
        rw [add_assoc shearVerticalInnerCost]
        gcongr
    _ = shearVerticalResidualConstant τ / ENNReal.ofReal Real.pi +
          ENNReal.ofReal (τ * E / Real.sqrt 2 / Real.pi) := by
        rw [mul_add, ← add_assoc, ENNReal.add_div, ENNReal.add_div, ENNReal.ofReal_div_of_pos
          Real.pi_pos, ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_mul hτ0]
        rfl
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal (τ * E / Real.sqrt 2 / Real.pi) := by gcongr
    _ ≤ ENNReal.ofReal B := by
        rw [← ENNReal.ofReal_add hA (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity), ← mul_assoc]
        exact hnum

end IncompressibleFlow.SharpHolder
