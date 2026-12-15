module

public import PDE.Analysis.Approximation.CellQuadrature
import Upstream.PDEAtlas.CoordinateSystems.Polar.SineOrder
import Mathlib.Tactic

/-!
# Four-corner quadrature for the quadrant strain kernel

## Motivation
How much can four corner samples miss on a strain cell away from the pole?

## The idea
Both pure second derivatives have the same magnitude. Bound their angular factors at
opposite corners, retain the difference of squares, and apply the absolute trapezoid rule.

## Main results
* `quadrantStrain_cell_trapezoid` (all): the four-corner upper mass on a non-origin cell.

## Relations
Uses `PDE.polarSine_le_iff_cross` and `setIntegral_abs_le_trapezoid`; the tagged square
coefficients use the mass before division by π.

## What stays open
This rule does not apply to the cell containing the origin or certify a stored value.
-/

public section

open Set MeasureTheory

namespace PDE.Analysis.Approximation

private theorem strain_line_jet (x y : ℝ) (sep : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ 4 * t * y / (t ^ 2 + y ^ 2) ^ 2)
      (4 * y * (y ^ 2 - 3 * x ^ 2) / (x ^ 2 + y ^ 2) ^ 3) x ∧
    HasDerivAt (fun t ↦ 4 * y * (y ^ 2 - 3 * t ^ 2) / (t ^ 2 + y ^ 2) ^ 3)
      (48 * x * y * (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 4) x := by
  have rad := (hasDerivAt_pow 2 x).add_const (y ^ 2)
  constructor
  · convert ((((hasDerivAt_id x).const_mul 4).mul_const y).div (rad.pow 2)
      (pow_ne_zero 2 sep)) using 1 <;> first | rfl | (dsimp; field_simp; ring)
  · convert ((((hasDerivAt_pow 2 x).const_mul 3).const_sub (y ^ 2)).const_mul (4 * y)
      |>.div (rad.pow 3) (pow_ne_zero 3 sep)) using 1
    dsimp; field_simp; ring

private theorem angular_corner {x y upper lower : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ lower)
    (xle : x ≤ upper) (yle : lower ≤ y) (hcorner : 0 < upper ^ 2 + lower ^ 2)
    (hrad : 0 < x ^ 2 + y ^ 2) : x / √(x ^ 2 + y ^ 2) ≤ upper / √(upper ^ 2 + lower ^ 2) := by
  rcases hy.eq_or_lt with rfl | hpos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hcorner ⊢
    have uPos : 0 < upper := lt_of_le_of_ne (hx.trans xle) (by rintro rfl; norm_num at hcorner)
    rw [Real.sqrt_sq uPos.le, div_self uPos.ne', div_le_one (Real.sqrt_pos.mpr hrad)]
    exact (Real.sqrt_sq hx).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y)))
  · have order := (PDE.polarSine_le_iff_cross (u := !₂[y, x]) (v := !₂[lower, upper])
        (by simpa using hpos.trans_le yle) (by simpa) (by simpa) (by simpa using hx.trans xle)).2
        (by simpa using mul_le_mul xle yle hy (hx.trans xle))
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, add_comm] using order

private theorem strain_curvature_le {l u b v x y : ℝ} (hl : 0 ≤ l) (hb : 0 ≤ b)
    (hu : l < u) (hv : b < v) (sep : 0 < l ^ 2 + b ^ 2) (hx : x ∈ Icc l u) (hy : y ∈ Icc b v) :
    |48 * x * y * (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 4| ≤
      48 * (u / √(u ^ 2 + b ^ 2)) * (v / √(l ^ 2 + v ^ 2)) *
        max (v ^ 2 - l ^ 2) (u ^ 2 - b ^ 2) / (l ^ 2 + b ^ 2) ^ 3 := by
  have xpos := hl.trans hx.1
  have ypos := hb.trans hy.1
  have uPos := hl.trans_lt hu
  have vPos := hb.trans_lt hv
  have rle := add_le_add (pow_le_pow_left₀ hl hx.1 2) (pow_le_pow_left₀ hb hy.1 2)
  have rpos := sep.trans_le rle
  have xprice := angular_corner xpos hb hx.2 hy.1 (by positivity) rpos
  have yprice := angular_corner ypos hl hy.2 hx.1 (by positivity) (by rwa [add_comm])
  rw [add_comm (y ^ 2), add_comm (v ^ 2)] at yprice
  have diff : |x ^ 2 - y ^ 2| ≤ max (v ^ 2 - l ^ 2) (u ^ 2 - b ^ 2) := by
    apply abs_le.mpr
    constructor
    · linarith only [le_max_left (v ^ 2 - l ^ 2) (u ^ 2 - b ^ 2), pow_le_pow_left₀ ypos hy.2 2,
        pow_le_pow_left₀ hl hx.1 2]
    · exact (sub_le_sub (pow_le_pow_left₀ xpos hx.2 2) (pow_le_pow_left₀ hb hy.1 2)).trans
        (le_max_right ..)
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 48 * x * y), abs_of_pos (pow_pos rpos 4)]
  calc
    _ = 48 * (x / √(x ^ 2 + y ^ 2)) * (y / √(x ^ 2 + y ^ 2)) * |x ^ 2 - y ^ 2| /
        (x ^ 2 + y ^ 2) ^ 3 := by
      field_simp [rpos.ne', (Real.sqrt_pos.mpr rpos).ne']
      rw [Real.sq_sqrt rpos.le]
    _ ≤ _ := by
      have := (abs_nonneg _).trans diff
      gcongr

/-- Four absolute corner values and the angle-dependent pure curvature bound control
the mass on a closed quadrant cell not meeting the pole. -/
theorem quadrantStrain_cell_trapezoid {l u b v : ℝ} (hl : 0 ≤ l) (hb : 0 ≤ b)
    (hu : l < u) (hv : b < v) (sep : 0 < l ^ 2 + b ^ 2) :
    let kernel := fun x y : ℝ ↦ 4 * x * y / (x ^ 2 + y ^ 2) ^ 2
    let cap := 48 * (u / √(u ^ 2 + b ^ 2)) * (v / √(l ^ 2 + v ^ 2)) *
      max (v ^ 2 - l ^ 2) (u ^ 2 - b ^ 2) / (l ^ 2 + b ^ 2) ^ 3
    ∫ p in Icc l u ×ˢ Icc b v, |kernel p.1 p.2| ≤
      (u - l) * (v - b) / 4 * (|kernel l b| + |kernel l v| + |kernel u b| + |kernel u v|) +
      (u - l) * (v - b) / 12 * (((u - l) ^ 2 + (v - b) ^ 2) * cap) := by
  intro kernel cap
  have nz {x y : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc b v) : x ^ 2 + y ^ 2 ≠ 0 :=
    (sep.trans_le (add_le_add (pow_le_pow_left₀ hl hx.1 2) (pow_le_pow_left₀ hb hy.1 2))).ne'
  have dx {x y : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc b v) := strain_line_jet x y (nz hx hy)
  have symmK (x y : ℝ) : kernel x y = kernel y x := by dsimp [kernel]; ring
  have swap (x : ℝ) : kernel x = fun t ↦ kernel t x := funext (symmK x)
  rw [add_mul]
  apply setIntegral_abs_le_trapezoid hu hv
  · intro p hp
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun p : ℝ × ℝ ↦ 4 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ 2) p
    fun_prop (disch := exact pow_ne_zero _ (nz hp.1 hp.2))
  · exact fun y hy x hx ↦ (dx hx hy).1.continuousAt.continuousWithinAt
  · exact fun y hy x hx ↦ (dx (Ioo_subset_Icc_self hx) hy).1
  · exact fun y hy x hx ↦ (dx (Ioo_subset_Icc_self hx) hy).2
  · exact fun y hy x hx ↦ strain_curvature_le hl hb hu hv sep (Ioo_subset_Icc_self hx) hy
  · intro x hx y hy
    rw [swap x]
    exact (strain_line_jet y x (by rw [add_comm]; exact nz hx hy)).1.continuousAt.continuousWithinAt
  · intro x hx y hy
    rw [swap x]
    exact (strain_line_jet y x (by rw [add_comm]; exact nz hx (Ioo_subset_Icc_self hy))).1
  · exact fun x hx y hy ↦
      (strain_line_jet y x (by rw [add_comm]; exact nz hx (Ioo_subset_Icc_self hy))).2
  · intro x hx y hy
    convert strain_curvature_le hl hb hu hv sep hx (Ioo_subset_Icc_self hy) using 1
    rw [← abs_neg]; congr 1; ring

end PDE.Analysis.Approximation
