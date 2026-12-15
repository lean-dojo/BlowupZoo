module

public import Upstream.PDEAtlas.Analysis.Scalar.ClippedIncrease
import Mathlib.Tactic

/-!
# Correcting the shorter leg of a two-path price

## Motivation
What can a shorter leg cost after minimizing over both paths and an independent bound?

## The idea
Increasing the leg length increases each affine price by its slope times the length change.
Both increases are bounded by the larger slope times that change. After scaling the result,
only the part below the independent cap can affect the price.

## Main results
* `le_clipped_two_path_price` (all): a physical observation fits the old price plus one debit.

## Relations
Uses `min_add_sub_min_eq`; the application to directional increments takes square roots of
the normalized separations as the two lengths.

## What stays open
The two full-length paths and the independent cap must actually bound the same observation.
-/

public section

namespace PDE.Analysis

/-- If an observation fits the full-length two-path price and the independent cap, the
short-length price needs at most the slope debit still visible below that cap. -/
theorem le_clipped_two_path_price {observed cap offset multiplier lower actual : ℝ}
    (base slope : Bool → ℝ) (nonneg : ∀ side, 0 ≤ slope side) (scale : 0 ≤ multiplier)
    (ordered : lower ≤ actual) (independent : observed ≤ cap) :
    let path := fun length ↦
      min (base true + slope true * length) (base false + slope false * length)
    let old := offset + multiplier * path lower
    let debit := multiplier * (max (slope true) (slope false) * (actual - lower))
    observed ≤ offset + multiplier * path actual →
      observed ≤ min cap old + min debit (max 0 (cap - old)) := by
  intro path old debit physical
  let rise := max (slope true) (slope false) * (actual - lower)
  have step (side : Bool) : base side + slope side * actual ≤
      base side + slope side * lower + rise := by
    have bound : slope side ≤ max (slope true) (slope false) := by cases side <;> simp
    calc _ = base side + slope side * lower + slope side * (actual - lower) := by ring
         _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr ordered)) _
  have paths : path actual ≤ path lower + rise := by
    simpa only [path, min_add_add_right] using min_le_min (step true) (step false)
  have price : observed ≤ old + debit := by
    calc observed ≤ offset + multiplier * path actual := physical
         _ ≤ offset + multiplier * (path lower + rise) := by gcongr
         _ = old + debit := by dsimp [old, debit, rise]; ring
  have debitNonneg : 0 ≤ debit := mul_nonneg scale
    (mul_nonneg ((nonneg true).trans (le_max_left ..)) (sub_nonneg.mpr ordered))
  have clipped := min_add_sub_min_eq (cap := cap) (price := old) debitNonneg
  linarith only [le_min independent price, clipped]

end PDE.Analysis
