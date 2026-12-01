/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.WeightError
public import NavierStokes.Nonuniqueness.Ball.QTables.QBudget

/-!
# The radial combinations of any coefficient table at the nodes of level 8

## Motivation

An entry of the matrix (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) needs, at every
quadrature node `x` and for every angular mode `n` of an entry of `Q`, the radial sum
`∑ₘ qₘₙ ρₘ(π x / 64)` of the coefficients of `Q`. Level 8 has a kernel program for these sums
with the coefficients of its March matrix written into it. What does the same program compute
when it is given the coefficient rows of another matrix, and with what error?

## The idea

Level 8's program `gNodeRowWith` takes the coefficient rows as a list, so it runs on any table.
It multiplies each row by the weighted radial mode at the node, a number that level 8 has
tabulated and enclosed for the two radial families `cos((2m+1) t)` and `sin((2m+2) t)` at its
`768` nodes, adds the `300` products in one packed row and rounds to the grid `2⁻⁵⁴`. The only
facts about the coefficients that the proof uses are that every row fits its slots and that
every numerator is at most `2¹²⁸` in absolute value. So the three statements of level 8, the
exact combination, the rounded slot and the distance from the real sum, hold for every list of
rows, with level 8's proofs. The two budgets behind the remainder of the rule are sums of
absolute numerators and are computed from the rows in the same way.

## Main results

All for every list of `300` coefficient rows that satisfies `CoefficientRows`, both radial
families, every node (scope: all).

* `CoefficientRows`: the rows fit `150` slots of `222` bits and hold numerators of absolute
  value at most `2 ^ 128`.
* `slot_gNodeRowWith`: a row of the program with all slots below `2 ^ 64` holds, in slot `n`,
  `2 ^ 63` plus the rounded combination `∑ₘ ρ'ₘ q̂ₘₙ / 2 ^ 146`.
* `abs_gNodeRowWith_sub_le`: that slot is within `1/2 + 310000 ∑ₘ |q̂ₘₙ| / 2 ^ 146` of
  `2 ^ 54 h wᵢ x² ∑ₘ qₘₙ ρₘ(π x / 64)`, with `qₘₙ = q̂ₘₙ / 2 ^ 128`.
* `slopeWeight_le`, `remainderWeightAt_le`: the weighted budgets of order `1` and `64` from two
  natural-number checks on the rows, the second for every bound `r / 40000` of the base rate.

## Relations

`gNodeRowWith`, `rhoRow`, `rhoWeighted`, `abs_rhoWeighted_sub_le`, `roundSlotBiased_g` and
`absSlotSum` are level 8's (`NavierStokes/Nonuniqueness/Ball/QTables/`). Level 8's
`gNodeRowStored_slot`, `abs_gNode_sub_le`, `slopeWeight_le` and `remainderWeight_le` are these
statements for the rows `qRowsWide s` of the March matrix, the last one at the base rate
`201 / 16` only; they are not derived from the ones here because level 8 stores its numerators
in narrower rows. `Pairing/Weights.lean` uses the
statements here for the node weights of a block.

## What stays open

The two families `cos(2m t)` and `sin((2m+1) t)` have no table of weighted modes at the nodes,
so an expansion with such a radial family is not covered.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Ball.Pairing

open CAS.Numerics NavierStokes.SpectralProfile Finset Real
open NavierStokes.Nonuniqueness.Ball (rhoRow rhoType rhoType_lt rhoWeighted gNodeRowWith gHighMask
  gHighMask_eq roundSlotBiased_g signedSlot_rhoRow abs_rhoWeighted_lt abs_rhoWeighted_sub_le nodeW
  radialRule absSlotSum absSlotSum_eq)

/-- A list of `300` coefficient rows of one entry of a compensation matrix: row `m` has the
numerators `q̂ₘₙ` of the `150` coefficients of the radial mode `m` on the grid `2 ^ (-128)`, in
signed slots of `222` bits, each of absolute value at most `2 ^ 128`. -/
structure CoefficientRows (rows : List ℕ) : Prop where
  /-- Every row fits `150` slots of `222` bits. -/
  lt : ∀ m < 300, rows.getD m 0 < 2 ^ (222 * 150)
  /-- Every numerator is at most `2 ^ 128` in absolute value. -/
  abs_le : ∀ m < 300, ∀ n < 150, |signedSlot 222 n (rows.getD m 0)| ≤ 2 ^ 128

/-- The numerator `q̂ₘₙ` of a list of rows. -/
def numerator (rows : List ℕ) (m n : ℕ) : ℤ := signedSlot 222 n (rows.getD m 0)

/-- The exact combination `∑ₘ ρ'ₘ q̂ₘₙ` behind slot `n` of the radial combination row, for the
radial family of the stored entry `σ` of level 8. -/
def gCombination (rows : List ℕ) (σ : Fin 6) (p i n : ℕ) : ℤ :=
  ∑ m ∈ range 300, rhoWeighted (rhoType σ) m p i * numerator rows m n

/-- Every exact combination at a node is below `2 ^ 217` in absolute value. -/
theorem abs_gCombination_lt {rows : List ℕ} (h : CoefficientRows rows) (σ : Fin 6) {p i n : ℕ}
    (hp : p < 24) (hi : i < 32) (hn : n < 150) : |gCombination rows σ p i n| < 2 ^ 217 := by
  unfold gCombination
  calc |∑ m ∈ range 300, rhoWeighted (rhoType σ) m p i * numerator rows m n|
      ≤ ∑ m ∈ range 300, |rhoWeighted (rhoType σ) m p i * numerator rows m n| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ range 300, (2 ^ 80 * 2 ^ 128 : ℤ) := sum_le_sum fun m hm ↦ by
        rw [abs_mul]
        have h1 := abs_rhoWeighted_lt (t := rhoType σ) hp hi (mem_range.mp hm)
        exact mul_le_mul h1.le (h.abs_le m (mem_range.mp hm) n hn) (abs_nonneg _) (by positivity)
    _ < 2 ^ 217 := by simp

set_option exponentiation.threshold 30000 in
/-- **The slots of a radial combination row.** For any list of coefficient rows, a row of level
8's program with all slots below `2 ^ 64` holds in slot `n < 150` the number `2 ^ 63` plus the
rounded combination `∑ₘ ρ'ₘ q̂ₘₙ / 2 ^ 146`. This is level 8's `gNodeRowStored_slot` with the
rows as an argument. -/
theorem slot_gNodeRowWith {rows : List ℕ} (h : CoefficientRows rows) (σ : Fin 6) {p i n : ℕ}
    (hp : p < 24) (hi : i < 32) (hn : n < 150)
    (hhigh : Nat.land (gNodeRowWith rows σ p i) gHighMask = 0) :
    (slot 136 n (gNodeRowWith rows σ p i) : ℤ) =
      (gCombination rows σ p i n + 2 ^ 145) / 2 ^ 146 + 2 ^ 63 := by
  set raw := packedRowCombination 222 150 300 (slotBias 82)
    (fun m ↦ slot 82 m (rhoRow (rhoType σ) p i)) (fun m ↦ rows.getD m 0) with hraw
  -- the raw row holds the exact combinations
  have hterm (k : ℕ) (m : ℕ) (hm : m ∈ range 300) :
      ((slot 82 m (rhoRow (rhoType σ) p i) : ℤ) - slotBias 82) *
        signedSlot 222 k (rows.getD m 0) = rhoWeighted (rhoType σ) m p i * numerator rows m k := by
    rw [show ((slot 82 m (rhoRow (rhoType σ) p i) : ℤ) - slotBias 82) =
        signedSlot 82 m (rhoRow (rhoType σ) p i) from rfl,
      signedSlot_rhoRow (rhoType_lt σ) hp hi (mem_range.mp hm)]
    rfl
  have hsg : signedSlot 222 n raw = gCombination rows σ p i n := by
    rw [hraw, signedSlot_packedRowCombination h.lt (fun k hk ↦ ?_) hn]
    · rw [sum_congr rfl (hterm n)]
      rfl
    · rw [sum_congr rfl (hterm k)]
      refine fitsSlot_of_natAbs_le (m := 2 ^ 217) ?_ (by norm_num)
      have hc := (abs_gCombination_lt h σ (n := k) hp hi hk).le
      unfold gCombination at hc
      rw [← Int.natCast_natAbs] at hc
      exact_mod_cast hc
  -- the rounding pass and the subtraction of the bias
  set r : ℕ → ℕ := fun k ↦ roundSlotBiased 222 136 146 (slot 222 k raw) with hr
  have hrk (k : ℕ) := roundSlotBiased_g (slot_lt 222 k raw)
  obtain ⟨hRlt, hRslot⟩ := slot_roundRowByHalving (w := 222) (o := 136) (s := 146) 8 (x := raw)
    (fun k _ ↦ (hrk k).1)
  have hR : roundRowByHalving 222 136 146 8 raw = packSlots 136 (150 + 106) r := by
    rw [← packSlots_slot hRlt]
    exact packSlots_congr fun k hk ↦ hRslot k hk
  have hC : constSlots 136 150 (slotBias 136 - 2 ^ 63) =
      packSlots 136 150 fun _ ↦ 2 ^ 135 - 2 ^ 63 := by
    rw [constSlots_eq (by norm_num), show slotBias 136 = 2 ^ 135 by rw [slotBias_eq]; norm_num]
  have hstored : gNodeRowWith rows σ p i =
      (packSlots 136 (150 + 106) r - packSlots 136 150 fun _ ↦ 2 ^ 135 - 2 ^ 63) %
        2 ^ (136 * 150) := by
    unfold gNodeRowWith
    have hm (a b : ℕ) : Nat.mod a b = a % b := rfl
    rw [← hraw, hR, hC, hm, Nat.sub_eq, Nat.pow_eq]
  have hslotlt : ∀ k < 150, slot 136 k (gNodeRowWith rows σ p i) < 2 ^ 64 := fun k hk ↦ by
    rw [gHighMask_eq] at hhigh
    exact allSlots_lt_of_guardMask hhigh hk
  have hpos : 1 ≤ r 150 := by
    have := (hrk 150).2.1
    simp only [hr]
    omega
  obtain ⟨hle, heq⟩ := sub_constSlots_mod_eq (w := 136) (N := 150) (K := 106)
    (c := 2 ^ 135 - 2 ^ 63) (r := r) (fun k _ ↦ (hrk k).1)
    (by norm_num) hpos (fun k hk ↦ by
      rw [← hstored]
      exact lt_of_lt_of_le (hslotlt k hk) (by norm_num))
  rw [hstored, heq, slot_packed_eq (fun k _ ↦ lt_of_le_of_lt (Nat.sub_le _ _) (hrk k).1),
    ite_eq_left hn]
  have hn' := (hrk n).2.2
  have hsg' : ((slot 222 n raw : ℤ) - 2 ^ 221) = gCombination rows σ p i n := by
    rw [← hsg]
    unfold signedSlot
    rw [show slotBias 222 = 2 ^ 221 by rw [slotBias_eq]; norm_num]
    push_cast
    ring
  rw [hsg'] at hn'
  rw [Nat.cast_sub (hle n hn)]
  simp only [hr] at hn' ⊢
  rw [hn']
  push_cast
  ring

/-- **The distance of a radial combination from the real sum.** For any list of coefficient
rows and a row of the program with all slots below `2 ^ 64`, slot `n` minus `2 ^ 63` is within
`1/2 + 310000 ∑ₘ |q̂ₘₙ| / 2 ^ 146` of `2 ^ 54 h wᵢ x² ∑ₘ qₘₙ ρₘ(π x / 64)`, where
`qₘₙ = q̂ₘₙ / 2 ^ 128`, `x` is node `i` of panel `p` and `ρ` is the radial family of level 8's
entry `σ`. This is level 8's `abs_gNode_sub_le` with the rows as an argument. -/
theorem abs_gNodeRowWith_sub_le {rows : List ℕ} (h : CoefficientRows rows) (σ : Fin 6) {p n : ℕ}
    (hp : p < 24) (i : Fin 32) (hn : n < 150)
    (hhigh : Nat.land (gNodeRowWith rows σ p i) gHighMask = 0) :
    |((slot 136 n (gNodeRowWith rows σ p i) : ℝ) - 2 ^ 63) - 2 ^ 54 * nodeW p i *
        ∑ m ∈ range 300, (numerator rows m n : ℝ) / 2 ^ 128 *
          compensationRadialMode σ m (π * radialRule.panelNode 0 32 24 p i / 64)| ≤
      1 / 2 + 310000 * ∑ m ∈ range 300, |(numerator rows m n : ℝ)| / 2 ^ 146 := by
  have hs := slot_gNodeRowWith h σ hp i.isLt hn hhigh
  -- the row is kept as a variable: its definition must not be unfolded by the casts below
  generalize gNodeRowWith rows σ p i = x at hs ⊢
  set X := gCombination rows σ p i n with hX
  have hr : (slot 136 n x : ℤ) - 2 ^ 63 = roundShift 146 X := by
    rw [hs, roundShift]
    norm_num
  have hr' : ((slot 136 n x : ℝ) - 2 ^ 63) = (roundShift 146 X : ℝ) := by
    rw [← hr, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  have hround := abs_roundShift_sub_le 146 (by norm_num) X
  set ρ := fun m : ℕ ↦ compensationRadialMode σ m (π * radialRule.panelNode 0 32 24 p i / 64)
  have hdiff : (X : ℝ) / 2 ^ 146 - 2 ^ 54 * nodeW p i *
      ∑ m ∈ range 300, (numerator rows m n : ℝ) / 2 ^ 128 * ρ m =
      ∑ m ∈ range 300, ((rhoWeighted (rhoType σ) m p i : ℝ) - 2 ^ 72 * nodeW p i * ρ m) *
        (numerator rows m n : ℝ) / 2 ^ 146 := by
    rw [hX, gCombination]
    push_cast
    rw [sum_div, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    ring
  have hbound : |∑ m ∈ range 300, ((rhoWeighted (rhoType σ) m p i : ℝ) -
      2 ^ 72 * nodeW p i * ρ m) * (numerator rows m n : ℝ) / 2 ^ 146| ≤
      310000 * ∑ m ∈ range 300, |(numerator rows m n : ℝ)| / 2 ^ 146 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun m hm ↦ ?_
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 146), mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (abs_rhoWeighted_sub_le σ (mem_range.mp hm) hp i)
      (by positivity)
  rw [hr']
  calc |(roundShift 146 X : ℝ) - 2 ^ 54 * nodeW p i *
        ∑ m ∈ range 300, (numerator rows m n : ℝ) / 2 ^ 128 * ρ m|
      = |((roundShift 146 X : ℝ) - X / 2 ^ 146) + ((X : ℝ) / 2 ^ 146 - 2 ^ 54 * nodeW p i *
          ∑ m ∈ range 300, (numerator rows m n : ℝ) / 2 ^ 128 * ρ m)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hround (hdiff ▸ hbound))

/-! ### The coefficient budgets -/

/-- `∑ₙ |q̂ₘₙ|` for the radial mode `m` of a list of rows, in grid units `2 ^ (-128)`. -/
def rowAbsSum (rows : List ℕ) (m : ℕ) : ℕ := absSlotSum 222 150 (rows.getD m 0)

/-- The budget of a row is the sum of the absolute values of its `150` numerators. -/
theorem rowAbsSum_eq (rows : List ℕ) (m : ℕ) :
    (rowAbsSum rows m : ℝ) = ∑ n ∈ range 150, |(numerator rows m n : ℝ)| := by
  unfold rowAbsSum numerator
  rw [absSlotSum_eq]

/-- **The coefficient budget.** If the `300` row budgets add up to at most `B · 2 ^ 128`, then
`∑ₘ ∑ₙ |q̂ₘₙ| ≤ B · 2 ^ 128`. -/
theorem sum_abs_numerator_le {rows : List ℕ} {B : ℕ}
    (h : natSum 300 (rowAbsSum rows) ≤ B * 2 ^ 128) :
    ∑ m ∈ range 300, ∑ n ∈ range 150, |(numerator rows m n : ℝ)| ≤ (B : ℝ) * 2 ^ 128 := by
  rw [natSum_eq_sum] at h
  have h' : ((∑ m ∈ range 300, rowAbsSum rows m : ℕ) : ℝ) ≤ B * 2 ^ 128 := by exact_mod_cast h
  rw [Nat.cast_sum] at h'
  refine le_trans (le_of_eq ?_) h'
  exact sum_congr rfl fun m _ ↦ (rowAbsSum_eq rows m).symm

/-- **The weighted budget of order `1`.** If `∑ₘ ∑ₙ |q̂ₘₙ| ≤ 12 · 2 ^ 128`, then for a base rate
`ρ ≤ 201 / 16`, `∑ₘ (∑ₙ |qₘₙ|) (ρ + (2m + 2) π / 64) ≤ 516`. -/
theorem slopeWeight_le {rows : List ℕ} (h : natSum 300 (rowAbsSum rows) ≤ 12 * 2 ^ 128) {ρ : ℝ}
    (hρ : ρ ≤ 201 / 16) :
    ∑ m ∈ range 300, (∑ n ∈ range 150, |(numerator rows m n : ℝ)| / 2 ^ 128) *
      (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ 1 ≤ 516 := by
  have hQ := sum_abs_numerator_le h
  have hpi := Real.pi_lt_d4
  calc _ ≤ ∑ m ∈ range 300, (∑ n ∈ range 150, |(numerator rows m n : ℝ)| / 2 ^ 128) * 43 := by
        refine sum_le_sum fun m hm ↦ ?_
        rw [pow_one]
        refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun n _ ↦ by positivity)
        have hm' : (m : ℝ) ≤ 299 := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hm)
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h1 : (2 * (m : ℝ) + 2) * π ≤ 600 * 3.1416 := by
          have := mul_le_mul (by linarith : 2 * (m : ℝ) + 2 ≤ 600) hpi.le pi_pos.le (by norm_num)
          linarith
        norm_num at h1 ⊢
        linarith
    _ = 43 * ((∑ m ∈ range 300, ∑ n ∈ range 150, |(numerator rows m n : ℝ)|) / 2 ^ 128) := by
        rw [← sum_mul, sum_div]
        simp only [sum_div]
        ring
    _ ≤ 43 * ((12 * 2 ^ 128) / 2 ^ 128) := by
        have : (∑ m ∈ range 300, ∑ n ∈ range 150, |(numerator rows m n : ℝ)|) ≤ 12 * 2 ^ 128 := by
          exact_mod_cast hQ
        gcongr
    _ = 516 := by norm_num

/-- The weighted sum behind the remainder of the radial rule for base rates up to `r / 40000`,
in natural numbers. -/
def remainderWeightNatAt (r : ℕ) (rows : List ℕ) : ℕ :=
  natSum 300 fun m ↦ rowAbsSum rows m * (r + 3927 * (m + 1)) ^ 64

/-- **The weighted budget of order `64`.** If the natural-number sum `remainderWeightNatAt r` is
at most `B · 2 ^ 128 · 40000 ^ 64`, then for a base rate `0 ≤ ρ ≤ r / 40000`,
`∑ₘ (∑ₙ |qₘₙ|) (ρ + (2m + 2) π / 64) ^ 64 ≤ B`. The budget grows fast with the base rate, so a
smaller rate has a much smaller budget. -/
theorem remainderWeightAt_le {rows : List ℕ} {r B : ℕ}
    (h : remainderWeightNatAt r rows ≤ B * 2 ^ 128 * 40000 ^ 64) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ (r : ℝ) / 40000) :
    ∑ m ∈ range 300, (∑ n ∈ range 150, |(numerator rows m n : ℝ)| / 2 ^ 128) *
      (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ 64 ≤ (B : ℝ) := by
  unfold remainderWeightNatAt at h
  rw [natSum_eq_sum] at h
  have h' : ((∑ m ∈ range 300, rowAbsSum rows m * (r + 3927 * (m + 1)) ^ 64 : ℕ) : ℝ) ≤
      B * 2 ^ 128 * 40000 ^ 64 := by exact_mod_cast h
  rw [Nat.cast_sum] at h'
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h'
  have hpi := Real.pi_lt_d4
  have hterm (m : ℕ) :
      (∑ n ∈ range 150, |(numerator rows m n : ℝ)| / 2 ^ 128) *
          (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ 64 ≤
        (rowAbsSum rows m : ℝ) * ((r : ℝ) + 3927 * ((m : ℝ) + 1)) ^ 64 /
          (2 ^ 128 * 40000 ^ 64) := by
    rw [← sum_div, ← rowAbsSum_eq rows m]
    have hx0 : 0 ≤ ρ + (2 * (m : ℝ) + 2) * π / 64 := by positivity
    have hx : ρ + (2 * (m : ℝ) + 2) * π / 64 ≤ ((r : ℝ) + 3927 * ((m : ℝ) + 1)) / 40000 := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h1 : (2 * (m : ℝ) + 2) * π ≤ (2 * (m : ℝ) + 2) * (3927 / 1250) :=
        mul_le_mul_of_nonneg_left (by have := hpi; norm_num at this ⊢; linarith) (by positivity)
      calc ρ + (2 * (m : ℝ) + 2) * π / 64
          ≤ (r : ℝ) / 40000 + (2 * (m : ℝ) + 2) * (3927 / 1250) / 64 := by gcongr
        _ = ((r : ℝ) + 3927 * ((m : ℝ) + 1)) / 40000 := by ring
    have hp := pow_le_pow_left₀ hx0 hx 64
    rw [div_pow] at hp
    have hq : (0 : ℝ) ≤ rowAbsSum rows m := Nat.cast_nonneg _
    have hfin : (rowAbsSum rows m : ℝ) / 2 ^ 128 *
        (((r : ℝ) + 3927 * ((m : ℝ) + 1)) ^ 64 / 40000 ^ 64) =
        (rowAbsSum rows m : ℝ) * ((r : ℝ) + 3927 * ((m : ℝ) + 1)) ^ 64 /
          (2 ^ 128 * 40000 ^ 64) := by
      generalize ((r : ℝ) + 3927 * ((m : ℝ) + 1)) ^ 64 = X
      ring
    calc (rowAbsSum rows m : ℝ) / 2 ^ 128 * (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ 64
        ≤ (rowAbsSum rows m : ℝ) / 2 ^ 128 *
            (((r : ℝ) + 3927 * ((m : ℝ) + 1)) ^ 64 / 40000 ^ 64) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := hfin
  calc _ ≤ ∑ m ∈ range 300,
        (rowAbsSum rows m : ℝ) * ((r : ℝ) + 3927 * ((m : ℝ) + 1)) ^ 64 /
          (2 ^ 128 * 40000 ^ 64) :=
        sum_le_sum fun m _ ↦ hterm m
    _ = (∑ m ∈ range 300, (rowAbsSum rows m : ℝ) * ((r : ℝ) + 3927 * ((m : ℝ) + 1)) ^ 64) /
          (2 ^ 128 * 40000 ^ 64) := by rw [sum_div]
    _ ≤ B * 2 ^ 128 * 40000 ^ 64 / (2 ^ 128 * 40000 ^ 64) :=
        div_le_div_of_nonneg_right h' (by positivity)
    _ = B := by field_simp

end NavierStokes.Nonuniqueness.Exact.Ball.Pairing
