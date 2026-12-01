/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Grid labels and an explicit finite coloring

Step 1 of the proof of Lemma 6.1 joins two labels `γ = (ℓ, a, σ)` of (6.8) when their enlarged
slow boxes meet and their bands differ by at most four, and Step 2 colors the resulting graph with
finitely many colors. A label here is a band `n`, an integer grid point in `ℤ³` and a sign. The
mesh in the chart coordinate with exponent `a` is `Q^a S*^{-3} = 2^{-na}/n⁶`, with `Q = 2^{-n}`
and `S* = n²` of (6.1), and a closed box of two mesh widths contains the one-mesh support of
Section 6.2 with a fixed enlargement. The coloring is explicit: the band mod 9, each grid
coordinate mod 5 and the sign, so `2250` colors. Adjacent labels
have the same band once their bands agree mod 9, and then grid coordinates at distance at
most 4, so the coloring is proper. The second half bounds the difference of the covering
indices `i(n) = ⌊log(Q^{-1-h}/n²)/log T_g⌋` of (6.5) for bands at distance at most four, the
integer bound `Δ_max` of (6.14).

## Main definitions

* `Label`: a band, a grid point and a sign.
* `physicalBox`: the enlarged box of a label.
* `Adj`: the interaction graph of Lemma 6.1, Step 1.
* `color`: the explicit coloring by `Fin 2250`.
* `nativeIndex`, `nativeGap`: the covering index `i(n)` and the bound `Δ_max`.

## Main results

* `color_proper`: the coloring is proper.
* `nativeIndex_gap`: covering indices of nearby bands differ by at most `Δ_max`.

## Implementation notes

We use the explicit coloring by residues in place of the paper's greedy coloring.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 6.1: the graph of Step 1, its coloring in Step 2, and equation (6.14).
-/

public section

noncomputable section

namespace NavierStokes.SlotColoring

open Set
open scoped BigOperators

/-- Integer grid points in `ℤ³`. -/
abbrev Grid := Fin 3 → ℤ
/-- Points of the slow chart `(R, Z, T)`, as functions `Fin 3 → ℝ`. -/
abbrev Position := Fin 3 → ℝ
/-- A label: band `n`, grid point, and sign. -/
abbrev Label := ℕ × (Grid × Bool)

/-- The band scale `Q = 2^{-n}` of (6.1). -/
@[expose] def dyadicQ (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℝ))

/-- The mesh `2^{-na}/n⁶` in a chart coordinate with exponent `a`. -/
def spacing (a : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℝ) * a) / (n : ℝ) ^ 6

/-- The mesh is `Q^a S*^{-3}` with `S* = n²`. -/
theorem spacing_eq_scaled_mesh (a : ℝ) (n : ℕ) :
    spacing a n = dyadicQ n ^ a * (1 / (((n : ℝ) ^ 2) ^ 3)) := by cas

/-- The exponents `(1/2, D, 1)` of `Q` in the chart `C_ℓ = (r/√Q, z/Q^D, (1-t)/Q)` of
Section 6.2. -/
@[expose] def axisExponent (D : ℝ) : Fin 3 → ℝ := ![1 / 2, D, 1]
/-- The physical mesh width in coordinate `j` at band `n`. -/
@[expose] def width (D : ℝ) (j : Fin 3) (n : ℕ) : ℝ := spacing (axisExponent D j) n

/-- Mesh widths are positive for `n ≥ 1`. -/
theorem width_pos (D : ℝ) (j : Fin 3) {n : ℕ} (hn : 1 ≤ n) : 0 < width D j n :=
  div_pos (Real.rpow_pos_of_pos (by norm_num) _) (pow_pos (by exact_mod_cast hn) _)

/-- The closed box of two mesh widths around the grid point of a label. -/
@[expose] def physicalBox (D : ℝ) (L : Label) : Set Position :=
  {x | ∀ j, |x j - width D j L.1 * (L.2.1 j : ℝ)| ≤ 2 * width D j L.1}

/-- The interaction graph of Lemma 6.1, Step 1: distinct labels of positive band, bands at
distance at most four, and overlapping enlarged boxes. -/
structure Adj (D : ℝ) (L M : Label) : Prop where
  /-- The first label has positive band index. -/
  left_positive : 1 ≤ L.1
  /-- The second label has positive band index. -/
  right_positive : 1 ≤ M.1
  /-- The labels are distinct. -/
  distinct : L ≠ M
  /-- The first band is at most four levels above the second. -/
  left_level_le : L.1 ≤ M.1 + 4
  /-- The second band is at most four levels above the first. -/
  right_level_le : M.1 ≤ L.1 + 4
  /-- The enlarged physical boxes of the labels have a common point. -/
  overlap : (physicalBox D L ∩ physicalBox D M).Nonempty

/-- An integer mod 5, as an element of `Fin 5`. -/
def intColor (z : ℤ) : Fin 5 :=
  ⟨(z % 5).toNat, by omega⟩

/-- The colors: band mod 9, grid coordinates mod 5, and the sign. -/
abbrev Palette := Fin 9 × ((Fin 3 → Fin 5) × Bool)

/-- The color of a label. -/
def colorData (L : Label) : Palette :=
  (⟨L.1 % 9, Nat.mod_lt _ (by norm_num)⟩, (fun j ↦ intColor (L.2.1 j), L.2.2))

/-- There are `9 · 5³ · 2 = 2250` colors. -/
theorem palette_card : Fintype.card Palette = 2250 := by norm_num

/-- Adjacent labels get different colors. -/
theorem colorData_proper (D : ℝ) {L M : Label} (h : Adj D L M) : colorData L ≠ colorData M := by
  intro hc
  have hlevel := congrArg (fun c : Palette ↦ c.1.val) hc
  change L.1 % 9 = M.1 % 9 at hlevel
  have hl : L.1 = M.1 := by
    have h1 := h.left_level_le
    have h2 := h.right_level_le
    omega
  have hg : L.2.1 = M.2.1 := by
    funext j
    obtain ⟨x, hx, hy⟩ := h.overlap
    have hw := width_pos D j h.left_positive
    have ht := abs_sub_le (width D j L.1 * (L.2.1 j : ℝ)) (x j) (width D j M.1 * (M.2.1 j : ℝ))
    rw [abs_sub_comm _ (x j), ← hl, ← mul_sub, abs_mul, abs_of_pos hw] at ht
    have hd : |L.2.1 j - M.2.1 j| ≤ (4 : ℤ) := by
      have : |(L.2.1 j : ℝ) - (M.2.1 j : ℝ)| ≤ 4 := by
        nlinarith [hx j, hy j, hl ▸ hy j]
      exact_mod_cast this
    have hv := congrArg (fun c : Palette ↦ (c.2.1 j).val) hc
    dsimp [colorData, intColor] at hv
    have hz0 := Int.emod_nonneg (L.2.1 j) (by norm_num : (5 : ℤ) ≠ 0)
    have hw0 := Int.emod_nonneg (M.2.1 j) (by norm_num : (5 : ℤ) ≠ 0)
    have hdiff := abs_le.mp hd
    omega
  have hs : L.2.2 = M.2.2 := congrArg (fun c : Palette ↦ c.2.2) hc
  exact h.distinct (Prod.ext hl (Prod.ext hg hs))

/-- The color of a label, as an element of `Fin 2250`. -/
def color (L : Label) : Fin (Fintype.card Palette) := (Fintype.equivFin Palette) (colorData L)

/-- Adjacent labels get different colors in `Fin 2250`. -/
theorem color_proper (D : ℝ) {L M : Label} (h : Adj D L M) : color L ≠ color M :=
  fun hc ↦ colorData_proper D h ((Fintype.equivFin Palette).injective hc)

/-- The expanding eigenvalue `T_g = 4 + √2` of the covering matrix `J_g` of (6.2). -/
@[expose] def coverGrowth : ℝ := 4 + Real.sqrt 2

/-- `log T_g > 0`. -/
private theorem log_coverGrowth_pos : 0 < Real.log coverGrowth := by cas

/-- The quantity `log(Q^{-1-h}/n²)/log T_g` whose floor is the covering index of (6.5). -/
@[expose] def nativeArgument (h : ℝ) (n : ℕ) : ℝ :=
  Real.log (dyadicQ n ^ (-1 - h) / (n : ℝ) ^ 2) / Real.log coverGrowth

/-- The covering index `i(n)` of (6.5). -/
@[expose] def nativeIndex (h : ℝ) (n : ℕ) : ℕ := ⌊nativeArgument h n⌋₊

/-- The real bound `(4(1+h) log 2 + 2 log 5)/log T_g` on the difference of covering index
arguments for bands at distance at most four. -/
def nativeGapBudget (h : ℝ) : ℝ :=
  (4 * (1 + h) * Real.log 2 + 2 * Real.log 5) / Real.log coverGrowth

/-- The integer bound `⌈nativeGapBudget h⌉ + 1` on covering index differences, the
`Δ_max` of (6.14). -/
def nativeGap (h : ℝ) : ℕ := ⌈nativeGapBudget h⌉₊ + 1

/-- Covering indices of bands at distance at most four differ by at most `nativeGap h`, the
bound `Δ_max` of (6.14). -/
theorem nativeIndex_gap (h : ℝ) (hh : 0 ≤ h) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n ≤ m + 4) (hmn : m ≤ n + 4) :
    nativeIndex h n ≤ nativeIndex h m + nativeGap h ∧
      nativeIndex h m ≤ nativeIndex h n + nativeGap h := by
  have hg : |nativeArgument h n - nativeArgument h m| ≤ nativeGapBudget h := by
    have hlog2 : 0 ≤ Real.log (2 : ℝ) := (Real.log_pos (by norm_num)).le
    have h1h : 0 ≤ 1 + h := by linarith
    have hdiff : |(n : ℝ) - (m : ℝ)| ≤ 4 := by
      have hn' : (n : ℝ) ≤ (m : ℝ) + 4 := by exact_mod_cast hnm
      have hm' : (m : ℝ) ≤ (n : ℝ) + 4 := by exact_mod_cast hmn
      rw [abs_le]
      constructor <;> linarith
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlogs : |Real.log (n : ℝ) - Real.log (m : ℝ)| ≤ Real.log 5 := by
      have h1 := Real.log_le_log hn' (show (n : ℝ) ≤ 5 * m by exact_mod_cast (by omega))
      have h2 := Real.log_le_log hm' (show (m : ℝ) ≤ 5 * n by exact_mod_cast (by omega))
      rw [Real.log_mul (by norm_num) hm'.ne'] at h1
      rw [Real.log_mul (by norm_num) hn'.ne'] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hexp {k : ℕ} (hk : (0 : ℝ) < k) : nativeArgument h k =
        ((k : ℝ) * (1 + h) * Real.log 2 - 2 * Real.log (k : ℝ)) / Real.log coverGrowth := by
      have hq : 0 < dyadicQ k := Real.rpow_pos_of_pos (by norm_num) _
      unfold nativeArgument
      rw [Real.log_div (Real.rpow_pos_of_pos hq _).ne' (pow_ne_zero 2 hk.ne'),
        Real.log_rpow hq, Real.log_pow]
      unfold dyadicQ
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      norm_num
      ring
    have hnum :
        |((n : ℝ) - (m : ℝ)) * (1 + h) * Real.log 2 -
          2 * (Real.log (n : ℝ) - Real.log (m : ℝ))| ≤
        4 * (1 + h) * Real.log 2 + 2 * Real.log 5 := by
      calc
        _ ≤ |((n : ℝ) - (m : ℝ)) * (1 + h) * Real.log 2| +
            |2 * (Real.log (n : ℝ) - Real.log (m : ℝ))| := abs_sub _ _
        _ = |(n : ℝ) - (m : ℝ)| * (1 + h) * Real.log 2 +
            2 * |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hlog2, abs_of_nonneg h1h,
                abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff h1h) hlog2)
          (mul_le_mul_of_nonneg_left hlogs (by norm_num))
    calc
      |nativeArgument h n - nativeArgument h m| =
          |(((n : ℝ) - (m : ℝ)) * (1 + h) * Real.log 2 -
            2 * (Real.log (n : ℝ) - Real.log (m : ℝ))) / Real.log coverGrowth| := by grind
      _ = |((n : ℝ) - (m : ℝ)) * (1 + h) * Real.log 2 -
          2 * (Real.log (n : ℝ) - Real.log (m : ℝ))| / Real.log coverGrowth := by
            rw [abs_div, abs_of_pos log_coverGrowth_pos]
      _ ≤ nativeGapBudget h := div_le_div_of_nonneg_right hnum log_coverGrowth_pos.le
  rw [abs_le] at hg
  -- `u - v ≤ C` gives `⌊u⌋ ≤ ⌊v⌋ + ⌈C⌉ + 1`.
  have hfloor (u v C : ℝ) (h : u - v ≤ C) : ⌊u⌋₊ ≤ ⌊v⌋₊ + (⌈C⌉₊ + 1) := by
    apply Nat.floor_le_of_le
    push_cast
    linarith [Nat.lt_floor_add_one v, Nat.le_ceil C]
  exact ⟨hfloor _ _ _ hg.2, hfloor _ _ _ (by linarith [hg.1])⟩

/-- For `h ≥ 0` and `n ≥ 4`, the covering index argument is nonnegative, since `n² ≤ 2ⁿ`. -/
theorem nativeArgument_nonneg (h : ℝ) (hh : 0 ≤ h) {n : ℕ} (hn : 4 ≤ n) :
    0 ≤ nativeArgument h n := by
  have hsquare : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by
    have : n ^ 2 ≤ 2 ^ n := by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
          have hmul := Nat.mul_le_mul_right n hn
          calc
            (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
            _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
    exact_mod_cast this
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : (n : ℝ) ^ 2 ≤ dyadicQ n ^ (-1 - h) := by
    unfold dyadicQ
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := hsquare
      _ = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) * (-1 - h)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hratio : 1 ≤ dyadicQ n ^ (-1 - h) / (n : ℝ) ^ 2 := by
    apply (le_div_iff₀ (pow_pos hn' 2)).mpr
    simpa using hq
  exact div_nonneg (Real.log_nonneg hratio) log_coverGrowth_pos.le

end NavierStokes.SlotColoring
