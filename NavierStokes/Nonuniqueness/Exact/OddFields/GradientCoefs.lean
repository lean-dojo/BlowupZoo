/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.StageCoefs
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientPrograms
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRows

/-!
# The numbers of the terms of the first stages of the gradient rows of a stored odd field

## Motivation

The first stage of a gradient row of a stored odd field
(`Exact/OddFields/GradientPrograms.lean`) multiplies the data row of the term `k` by the
natural number `gradientCoef`, for the gradient Gram matrix behind (4.82) of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, p. 43). Which real number does this number stand for, minus
its offset and over `2^62`, how far is it from that number, and how large are the two?

## The idea

The rows are those of the two triples of the program. A row of triple `1` other than the slope
row is a mass stage at a node, and its numbers are those of `StageCoefs.lean`.

A flow row (triple `0`) has the number `4 modeCoef + (8M+12) 2^52 - divergenceCoef`. The two
numbers are within `2 / 2^62` and `stageWeight M / 2^62` of a radial mode over `2^10` and of
four times its divergence over `2^11`, and the offsets cancel:
`4 · 2^53 + (8M+12) 2^52 = 2 (4M+10) 2^52`. So the flow number, minus `(4M+10) 2^52` and over
`2^62`, is within `(stageWeight M + 8) / 2^62` of four times the mode number minus the
divergence number. The subtraction of the program is one of natural numbers. It is exact for a
sound literal: the divergence number is at most `(6M+15) 2^52` plus a small number, and four
times the mode number is at least `2^54` minus `8`.

The slope row (triple `1`, component `1`) stands for `slopeMode`, the five words
`sixteenSlope` of `GradientRows.lean` over `2^22`. Its bound is stated here; the distance of
the program from it is proved in `GradientSlopeCoefs.lean`.

## Main results

* `gradientMode`, `gradientWeight` (definitions; all `N`, `M`, all nodes, all rows `(t, c)`, all
  terms): the real numbers of the terms and one bound for them.
* `gradientCoef_eq`, `gradientOffset_eq`, `flowCoef_eq` (all arguments): the programs with `if`.
* `abs_flowCoef_sub_le`, `natAbs_flowCoef_sub_le` (all `N > 0`, all sound literals, all `a`,
  all `m ≤ M`, both kinds of columns): the flow number is within `(stageWeight M + 8) / 2^62`
  of its mode, and within `(4M+10) 2^52` of its offset.
* `abs_gradientCoef_sub_le`, `natAbs_gradientCoef_sub_le` (all `N > 0`, all sound literals, all
  `a`, all rows `(t, c)` but the slope row, all terms `k < stageCount M c`): the number of a
  term is within `gradientWeight M / 2^62` of `gradientMode`, and within `(4M+10) 2^52` of its
  offset.
* `abs_gradientMode_le` (all `N`, `M`, `a`, all rows, the slope row too, all terms):
  `|gradientMode| ≤ gradientWeight M`.
* `abs_fiveTerm_le` (all functions bounded by one, all real `f ≥ 1`, all `β`),
  `sixteenSlope_true_eq`, `sixteenSlope_false_eq`, `abs_sixteenSlope_le` (all `m ≤ M`): the
  bounds of the five words.

## Relations

Uses `abs_modeCoef_sub_le` (`StageSlots.lean`), `abs_divergenceCoef_sub_le`,
`abs_fourDivergence_le`, `abs_stageCoef_sub_le`, `abs_stageMode_le`, `natAbs_stageCoef_sub_le`,
`two_le_stageWeight`, `stageOffset_true`, `stageOffset_node` (`StageCoefs.lean`), `stageCount_eq`
(`StageSlots.lean`), the five words `sixteenSlope`, `slopeMode` and the cases
`stageMode_false_sin`, `stageMode_false_cos`, `stageMode_false_one_lt`, `stageMode_false_one_ge`
of `stageMode` (`GradientRows.lean`), the programs `gradientCoef`, `gradientOffset`, `flowCoef`,
`slopeWeightMax` of `GradientPrograms.lean` and the numbers `stageMode`, `fourDivergence`,
`stageWeight` of `StageValues.lean`. The three joint statements are the twins of
`abs_stageCoef_sub_le`, `abs_stageMode_le` and `natAbs_stageCoef_sub_le`;
`GradientModeRows.lean` gives them to the rounding bound of `GradientSound.lean`.

## What stays open

Nothing for the numbers of the rows. The slope row is in another module: that `slopeCoef`,
minus `slopeWeightMax M * 2^41` and over `2^62`, is near `sixteenSlope / 2^22`, and within
`(4M+10) 2^52` of its offset, is `abs_gradientCoef_sub_le_slope` and
`natAbs_gradientCoef_sub_le_slope` (`GradientSlopeCoefs.lean`; the second for
`slopeWeightMax M ≤ (4M+10) 2^11`). The two joint statements on `gradientCoef` here leave the
row `t ≠ 0`, `c = 1` out. Unlike
`natAbs_stageCoef_sub_le`, the bound of the flow number by `(4M+10) 2^52` needs a sound
literal: for an arbitrary literal the natural subtraction can be cut off, and the number is
only within `(4M+18) 2^52` of its offset. (4.82) is a theorem with no hypothesis
(`OddMatrix.grad_amplification_le`, `ExactCert/OddMatrix/GradientTest.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)
open NavierStokes.SpectralProfile.Eigenpair (fourDivergence stageMode stageWeight sixteenSlope
  slopeMode evenSineMode oddCosineMode)

/-! ### The numbers that the first stages stand for -/

/-- The number that the term `k` of the first stage of the row `c` of the triple `t` stands for
at the node `a π/(2N)`, with the convention of `stageMode`: `gradientCoef` minus
`gradientOffset` is meant to be `2^62` times it. Triple `0`: four times the mode
number minus the divergence number, of the later kind for every `k` of the swirl (`c = 2`), and
for any other `c` of the later kind for `k < M` and of the first kind at `k - M` after that.
Triple `1` (any other `t`): `slopeMode`, the five words over `2^22`, for the slope row
(`c = 1`), and `stageMode` at a node for any other `c`. -/
def gradientMode (N M a t c k : ℕ) : ℝ :=
  if t = 0 then
    if c = 2 then
      4 * stageMode N M a false 2 k - fourDivergence false k (a * Real.pi / (2 * N)) / 2 ^ 11
    else 4 * stageMode N M a false 0 k - stageMode N M a false 1 k
  else if c = 1 then slopeMode M k (a * Real.pi / (2 * N))
  else stageMode N M a false c k

/-- One bound for the numbers `gradientMode` of a field with `M` radial modes, and for `2^62`
times the distance of the numbers of the program from them, where that distance is proved:
`stageWeight M + 8 + slopeWeightMax M / 2^22`. -/
def gradientWeight (M : ℕ) : ℝ := stageWeight M + 8 + (slopeWeightMax M : ℝ) / 2 ^ 22

/-! ### The programs with `if` -/

/-- The flow number is four times the mode number plus `(8M+12) 2^52` minus the divergence
number, a subtraction of natural numbers. The program in the usual notation. -/
theorem flowCoef_eq (N M lit a : ℕ) (first : Bool) (m : ℕ) :
    flowCoef N M lit a first m =
      4 * modeCoef N lit a first m + (8 * M + 12) * 2 ^ 52 -
        divergenceCoef N M lit a first m := rfl

/-- The number of the term `k` of the row `c` of the triple `t`: in triple `0` the flow number
of the later kind for the swirl, and else of the later kind for `k < M` and of the first kind at
`k - M` after that; in triple `1` the slope number with the same split for `c = 1`, and the
number of the mass stage at a node for any other `c`. The program with `if` in place of `cond`
on the natural numbers. -/
theorem gradientCoef_eq (N M lit a t c k : ℕ) :
    gradientCoef N M lit a t c k =
      if t = 0 then
        if c = 2 then flowCoef N M lit a false k
        else if k < M then flowCoef N M lit a false k else flowCoef N M lit a true (k - M)
      else if c = 1 then
        if k < M then slopeCoef N M lit a false k else slopeCoef N M lit a true (k - M)
      else stageCoef N M lit a false c k := by
  rw [gradientCoef, Nat.sub_eq]
  by_cases ht : t = 0
  · rw [ite_eq_left ht, Nat.beq_eq.mpr ht, Bool.cond_true]
    by_cases h2 : c = 2
    · rw [ite_eq_left h2, Nat.beq_eq.mpr h2, Bool.cond_true]
    · rw [ite_eq_right h2, Bool.eq_false_iff.mpr (fun h ↦ h2 (Nat.beq_eq.mp h)), Bool.cond_false]
      by_cases hk : k < M
      · rw [ite_eq_left hk, Nat.blt_eq.mpr hk, Bool.cond_true]
      · rw [ite_eq_right hk, Bool.eq_false_iff.mpr (fun h ↦ hk (Nat.blt_eq.mp h)),
          Bool.cond_false]
  · rw [ite_eq_right ht, Bool.eq_false_iff.mpr (fun h ↦ ht (Nat.beq_eq.mp h)), Bool.cond_false]
    by_cases h1 : c = 1
    · rw [ite_eq_left h1, Nat.beq_eq.mpr h1, Bool.cond_true]
      by_cases hk : k < M
      · rw [ite_eq_left hk, Nat.blt_eq.mpr hk, Bool.cond_true]
      · rw [ite_eq_right hk, Bool.eq_false_iff.mpr (fun h ↦ hk (Nat.blt_eq.mp h)),
          Bool.cond_false]
    · rw [ite_eq_right h1, Bool.eq_false_iff.mpr (fun h ↦ h1 (Nat.beq_eq.mp h)), Bool.cond_false]

/-- The offset of the row `c` of the triple `t`: `(4M+10) 2^52` in triple `0`, and in triple `1`
`slopeWeightMax M * 2^41` for the slope row and `2^53` for the other rows. The program with
`if`. -/
theorem gradientOffset_eq (M t c : ℕ) :
    gradientOffset M t c =
      if t = 0 then (4 * M + 10) * 2 ^ 52
      else if c = 1 then slopeWeightMax M * 2 ^ 41 else 2 ^ 53 := by
  rw [gradientOffset, stageOffset_true, stageOffset_node, Nat.mul_eq]
  by_cases ht : t = 0
  · rw [ite_eq_left ht, Nat.beq_eq.mpr ht, Bool.cond_true]
  · rw [ite_eq_right ht, Bool.eq_false_iff.mpr (fun h ↦ ht (Nat.beq_eq.mp h)), Bool.cond_false]
    by_cases h1 : c = 1
    · rw [ite_eq_left h1, Nat.beq_eq.mpr h1, Bool.cond_true]
    · rw [ite_eq_right h1, Bool.eq_false_iff.mpr (fun h ↦ h1 (Nat.beq_eq.mp h)), Bool.cond_false]

/-! ### The bound `gradientWeight` -/

/-- `stageWeight M` is at most `4M + 12`. A crude bound, enough for the fit of the flow
numbers. -/
theorem stageWeight_le (M : ℕ) : stageWeight M ≤ 4 * (M : ℝ) + 12 := by
  rw [stageWeight]
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h : (4 * (M : ℝ) + 10) / 2 ^ 11 ≤ 4 * (M : ℝ) + 10 :=
    div_le_self (by linarith) (by norm_num)
  linarith

/-- `gradientWeight M` is above the three distances of the rows: `stageWeight M` for the mass
rows, `stageWeight M + 8` for the flow rows, and `slopeWeightMax M / 2^22 + 1`. -/
theorem le_gradientWeight (M : ℕ) :
    stageWeight M ≤ gradientWeight M ∧ stageWeight M + 8 ≤ gradientWeight M ∧
      (slopeWeightMax M : ℝ) / 2 ^ 22 + 1 ≤ gradientWeight M := by
  have h2 := two_le_stageWeight M
  have h0 : (0 : ℝ) ≤ (slopeWeightMax M : ℝ) / 2 ^ 22 := by positivity
  rw [gradientWeight]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### The numbers of the flow rows -/

/-- The scalar bounds behind a flow number, in real numbers: if `x` minus `2^53`, over `2^62`,
is within `2 / 2^62` of `τ / 2^10` with `|τ| ≤ 1`, and `y` minus `(4M+10) 2^52`, over `2^62`, is
within `W / 2^62` of `φ / 2^11` with `|φ| ≤ 4m + 10` and `W ≤ 4M + 12`, then
`2^52 - 2 ≤ x ≤ 3 · 2^52 + 2` and `y` is within `(4m+10) 2^51 + 4M + 12` of `(4M+10) 2^52`. By
linear arithmetic. -/
theorem flow_bounds {x y τ φ M m W : ℝ} (hτ : |τ| ≤ 1) (hφ : |φ| ≤ 4 * m + 10)
    (hW : W ≤ 4 * M + 12)
    (h1 : |(x - 2 ^ 53) / 2 ^ 62 - τ / 2 ^ 10| ≤ 2 * (1 / 2 ^ 62))
    (h2 : |(y - (4 * M + 10) * 2 ^ 52) / 2 ^ 62 - φ / 2 ^ 11| ≤ W * (1 / 2 ^ 62)) :
    (2 ^ 52 ≤ x + 2 ∧ x ≤ 3 * 2 ^ 52 + 2) ∧
      y ≤ (4 * M + 10) * 2 ^ 52 + (4 * m + 10) * 2 ^ 51 + (4 * M + 12) ∧
      (4 * M + 10) * 2 ^ 52 ≤ y + (4 * m + 10) * 2 ^ 51 + (4 * M + 12) := by
  obtain ⟨lτ, uτ⟩ := abs_le.mp hτ
  obtain ⟨lφ, uφ⟩ := abs_le.mp hφ
  obtain ⟨l1, u1⟩ := abs_le.mp h1
  obtain ⟨l2, u2⟩ := abs_le.mp h2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The triangle inequality of a flow number: if `z = 4A - B` with `|A| ≤ 2ε` and `|B| ≤ Wε`,
then `|z| ≤ (W + 8) ε`. -/
theorem abs_le_of_eq_four_mul_sub {z A B W ε : ℝ} (hz : z = 4 * A - B) (hA : |A| ≤ 2 * ε)
    (hB : |B| ≤ W * ε) : |z| ≤ (W + 8) * ε := by
  obtain ⟨lA, uA⟩ := abs_le.mp hA
  obtain ⟨lB, uB⟩ := abs_le.mp hB
  rw [hz, abs_le]
  constructor <;> linarith

/-- **A flow number from its two numbers.** If the mode number `modeCoef`, minus `2^53` and over
`2^62`, is within `2 / 2^62` of `τ / 2^10` with `|τ| ≤ 1`, and the divergence number
`divergenceCoef`, minus `(4M+10) 2^52` and over `2^62`, is within `stageWeight M / 2^62` of
`φ / 2^11` with `|φ| ≤ 4m + 10`, then for `m ≤ M` the flow number is within `(4M+10) 2^52` of
`(4M+10) 2^52`, and minus `(4M+10) 2^52` and over `2^62` it is within
`(stageWeight M + 8) / 2^62` of `4 (τ / 2^10) - φ / 2^11`. The bounds of `flow_bounds` are cast
to the natural numbers, where they show that the subtraction of the program is exact; the
distance is `abs_le_of_eq_four_mul_sub`. -/
theorem flowCoef_spec {N M lit a m : ℕ} {first : Bool} {τ φ : ℝ} (hm : m ≤ M)
    (hτ : |τ| ≤ 1) (hφ : |φ| ≤ 4 * (m : ℝ) + 10)
    (h1 : |((modeCoef N lit a first m : ℤ) - 2 ^ 53 : ℝ) / 2 ^ 62 - τ / 2 ^ 10| ≤
      2 * (1 / 2 ^ 62))
    (h2 : |((divergenceCoef N M lit a first m : ℤ) - (((4 * M + 10) * 2 ^ 52 : ℕ) : ℤ) : ℝ) /
        2 ^ 62 - φ / 2 ^ 11| ≤ stageWeight M * (1 / 2 ^ 62)) :
    ((flowCoef N M lit a first m : ℤ) - (((4 * M + 10) * 2 ^ 52 : ℕ) : ℤ)).natAbs ≤
        (4 * M + 10) * 2 ^ 52 ∧
      |((flowCoef N M lit a first m : ℤ) - (((4 * M + 10) * 2 ^ 52 : ℕ) : ℤ) : ℝ) / 2 ^ 62 -
          (4 * (τ / 2 ^ 10) - φ / 2 ^ 11)| ≤ (stageWeight M + 8) * (1 / 2 ^ 62) := by
  have hK : (((4 * M + 10) * 2 ^ 52 : ℕ) : ℝ) = (4 * (M : ℝ) + 10) * 2 ^ 52 := by
    push_cast
    ring
  -- the two numbers as casts of natural numbers to the real numbers
  rw [Int.cast_natCast] at h1
  rw [Int.cast_natCast, Int.cast_natCast, hK] at h2
  obtain ⟨⟨hA, hA'⟩, hBu, hBl⟩ := flow_bounds hτ hφ (stageWeight_le M) h1 h2
  have nA : 2 ^ 52 ≤ modeCoef N lit a first m + 2 := by exact_mod_cast hA
  have nA' : modeCoef N lit a first m ≤ 3 * 2 ^ 52 + 2 := by exact_mod_cast hA'
  have nBu : divergenceCoef N M lit a first m ≤
      (4 * M + 10) * 2 ^ 52 + (4 * m + 10) * 2 ^ 51 + (4 * M + 12) := by exact_mod_cast hBu
  have nBl : (4 * M + 10) * 2 ^ 52 ≤
      divergenceCoef N M lit a first m + (4 * m + 10) * 2 ^ 51 + (4 * M + 12) := by
    exact_mod_cast hBl
  have hle : divergenceCoef N M lit a first m ≤
      4 * modeCoef N lit a first m + (8 * M + 12) * 2 ^ 52 := by omega
  refine ⟨?_, ?_⟩
  · rw [flowCoef_eq]
    omega
  · have hF : ((flowCoef N M lit a first m : ℕ) : ℝ) =
        4 * ((modeCoef N lit a first m : ℕ) : ℝ) + (8 * (M : ℝ) + 12) * 2 ^ 52 -
          ((divergenceCoef N M lit a first m : ℕ) : ℝ) := by
      rw [flowCoef_eq, Nat.cast_sub hle]
      push_cast
      ring
    rw [Int.cast_natCast, Int.cast_natCast, hK, hF]
    exact abs_le_of_eq_four_mul_sub (by ring) h1 h2

/-- **The flow number** minus its offset `(4M+10) 2^52`, over `2^62`, is within
`(stageWeight M + 8) / 2^62` of four times the mode over `2^10` minus four times the divergence
of the mode over `2^11`, at the node `a π/(2N)`: for the first column (cosine) and the later
columns (sine), for every `N > 0`, every sound literal and `m ≤ M`. By `flowCoef_spec` with
`abs_modeCoef_sub_le` and `abs_divergenceCoef_sub_le`. -/
theorem abs_flowCoef_sub_le {N M lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ)
    {m : ℕ} (hm : m ≤ M) :
    |((flowCoef N M lit a true m : ℤ) - (((4 * M + 10) * 2 ^ 52 : ℕ) : ℤ) : ℝ) / 2 ^ 62 -
        (4 * (Real.cos ((2 * (m : ℝ) + 1) * (a * Real.pi / (2 * N))) / 2 ^ 10) -
          fourDivergence true m (a * Real.pi / (2 * N)) / 2 ^ 11)| ≤
        (stageWeight M + 8) * (1 / 2 ^ 62) ∧
      |((flowCoef N M lit a false m : ℤ) - (((4 * M + 10) * 2 ^ 52 : ℕ) : ℤ) : ℝ) / 2 ^ 62 -
        (4 * (Real.sin ((2 * (m : ℝ) + 2) * (a * Real.pi / (2 * N))) / 2 ^ 10) -
          fourDivergence false m (a * Real.pi / (2 * N)) / 2 ^ 11)| ≤
        (stageWeight M + 8) * (1 / 2 ^ 62) :=
  ⟨(flowCoef_spec hm (Real.abs_cos_le_one _) (abs_fourDivergence_le true m _)
      (abs_modeCoef_sub_le hN hlit a m).1 (abs_divergenceCoef_sub_le hN hlit a hm).1).2,
    (flowCoef_spec hm (Real.abs_sin_le_one _) (abs_fourDivergence_le false m _)
      (abs_modeCoef_sub_le hN hlit a m).2 (abs_divergenceCoef_sub_le hN hlit a hm).2).2⟩

/-- The flow number is within `(4M+10) 2^52` of its offset `(4M+10) 2^52`, for every `N > 0`,
every sound literal, both kinds of columns and `m ≤ M`. By `flowCoef_spec`. The literal has to
be sound: the subtraction of the program is one of natural numbers. -/
theorem natAbs_flowCoef_sub_le {N M lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ)
    (first : Bool) {m : ℕ} (hm : m ≤ M) :
    ((flowCoef N M lit a first m : ℤ) - (((4 * M + 10) * 2 ^ 52 : ℕ) : ℤ)).natAbs ≤
      (4 * M + 10) * 2 ^ 52 := by
  cases first
  · exact (flowCoef_spec hm (Real.abs_sin_le_one _) (abs_fourDivergence_le false m _)
      (abs_modeCoef_sub_le hN hlit a m).2 (abs_divergenceCoef_sub_le hN hlit a hm).2).1
  · exact (flowCoef_spec hm (Real.abs_cos_le_one _) (abs_fourDivergence_le true m _)
      (abs_modeCoef_sub_le hN hlit a m).1 (abs_divergenceCoef_sub_le hN hlit a hm).1).1

/-- The scalar bound of the number of a flow row: for `|τ| ≤ 1`, `|φ| ≤ 4m + 10` and `m ≤ M`,
`|4 (τ / 2^10) - φ / 2^11| ≤ (4M+10) / 2^11 + 2`. -/
theorem abs_four_mul_div_sub_div_le {τ φ m M : ℝ} (hm : m ≤ M) (hτ : |τ| ≤ 1)
    (hφ : |φ| ≤ 4 * m + 10) : |4 * (τ / 2 ^ 10) - φ / 2 ^ 11| ≤ (4 * M + 10) / 2 ^ 11 + 2 := by
  obtain ⟨lτ, uτ⟩ := abs_le.mp hτ
  obtain ⟨lφ, uφ⟩ := abs_le.mp hφ
  rw [abs_le]
  constructor <;> linarith

/-- The number of a term of a flow row is at most `stageWeight M` in absolute value, for the
first column and the later columns, for `m ≤ M` and every `β`: a cosine or a sine is at most
`1` and four times the divergence of the mode at most `4m + 10`. -/
theorem abs_flowMode_le (M : ℕ) {m : ℕ} (hm : m ≤ M) (β : ℝ) :
    |4 * (Real.cos ((2 * (m : ℝ) + 1) * β) / 2 ^ 10) - fourDivergence true m β / 2 ^ 11| ≤
        stageWeight M ∧
      |4 * (Real.sin ((2 * (m : ℝ) + 2) * β) / 2 ^ 10) - fourDivergence false m β / 2 ^ 11| ≤
        stageWeight M := by
  have hmR : (m : ℝ) ≤ M := by exact_mod_cast hm
  rw [stageWeight]
  exact ⟨abs_four_mul_div_sub_div_le hmR (Real.abs_cos_le_one _) (abs_fourDivergence_le true m β),
    abs_four_mul_div_sub_div_le hmR (Real.abs_sin_le_one _) (abs_fourDivergence_le false m β)⟩

/-! ### The bound of the five words -/

/-- **A five-term combination is at most `4f² + 8f + 22`** in absolute value: for every
function `τ` bounded by one, every real frequency `f ≥ 1` and every `β`,
`|(f+1)(f+3) τ((f+4)β) + 4(f+1) τ((f+2)β) - (2f²+14) τ(fβ) - 4(f-1) τ((f-2)β)
+ (f-1)(f-3) τ((f-4)β)| ≤ 4f² + 8f + 22`. The first four weights are not negative and add up,
with the fifth, to `4f² + 8f + 20`; the fifth weight `(f-1)(f-3)` is `(f-2)² - 1`, so its
absolute value is at most itself plus `2`. -/
theorem abs_fiveTerm_le {τ : ℝ → ℝ} (hτ : ∀ x, |τ x| ≤ 1) {f : ℝ} (hf : 1 ≤ f) (β : ℝ) :
    |(f + 1) * (f + 3) * τ ((f + 4) * β) + 4 * (f + 1) * τ ((f + 2) * β) -
        (2 * f ^ 2 + 14) * τ (f * β) - 4 * (f - 1) * τ ((f - 2) * β) +
        (f - 1) * (f - 3) * τ ((f - 4) * β)| ≤ 4 * f ^ 2 + 8 * f + 22 := by
  obtain ⟨l₁, u₁⟩ := abs_le.mp (hτ ((f + 4) * β))
  obtain ⟨l₂, u₂⟩ := abs_le.mp (hτ ((f + 2) * β))
  obtain ⟨l₃, u₃⟩ := abs_le.mp (hτ (f * β))
  obtain ⟨l₄, u₄⟩ := abs_le.mp (hτ ((f - 2) * β))
  have hp₁ : (0 : ℝ) ≤ (f + 1) * (f + 3) := mul_nonneg (by linarith) (by linarith)
  have hp₂ : (0 : ℝ) ≤ 4 * (f + 1) := by linarith
  have hp₃ : (0 : ℝ) ≤ 2 * f ^ 2 + 14 := by positivity
  have hp₄ : (0 : ℝ) ≤ 4 * (f - 1) := by linarith
  have a1 := mul_le_mul_of_nonneg_left l₁ hp₁
  have a2 := mul_le_mul_of_nonneg_left u₁ hp₁
  have b1 := mul_le_mul_of_nonneg_left l₂ hp₂
  have b2 := mul_le_mul_of_nonneg_left u₂ hp₂
  have c1 := mul_le_mul_of_nonneg_left l₃ hp₃
  have c2 := mul_le_mul_of_nonneg_left u₃ hp₃
  have d1 := mul_le_mul_of_nonneg_left l₄ hp₄
  have d2 := mul_le_mul_of_nonneg_left u₄ hp₄
  have hv : |(f - 1) * (f - 3)| ≤ (f - 1) * (f - 3) + 2 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (f - 2)]
  have h5 : |(f - 1) * (f - 3) * τ ((f - 4) * β)| ≤ (f - 1) * (f - 3) + 2 := by
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left (hτ ((f - 4) * β)) (abs_nonneg ((f - 1) * (f - 3)))
    linarith
  obtain ⟨l₅, u₅⟩ := abs_le.mp h5
  rw [abs_le]
  constructor <;> linarith

/-- The five words of a radial mode of the first column are the five-term combination of the
cosines at the frequency `f = 2m+1`: `sixteenSlope true m β` with every weight and frequency
written through `f`. -/
theorem sixteenSlope_true_eq (m : ℕ) (β : ℝ) :
    sixteenSlope true m β =
      (2 * (m : ℝ) + 1 + 1) * (2 * (m : ℝ) + 1 + 3) * Real.cos ((2 * (m : ℝ) + 1 + 4) * β) +
          4 * (2 * (m : ℝ) + 1 + 1) * Real.cos ((2 * (m : ℝ) + 1 + 2) * β) -
          (2 * (2 * (m : ℝ) + 1) ^ 2 + 14) * Real.cos ((2 * (m : ℝ) + 1) * β) -
          4 * (2 * (m : ℝ) + 1 - 1) * Real.cos ((2 * (m : ℝ) + 1 - 2) * β) +
        (2 * (m : ℝ) + 1 - 1) * (2 * (m : ℝ) + 1 - 3) *
          Real.cos ((2 * (m : ℝ) + 1 - 4) * β) := by
  rw [sixteenSlope, ite_eq_left (rfl : true = true),
    show (2 * (m : ℝ) + 1 + 4) * β = (2 * (m : ℝ) + 5) * β by ring,
    show (2 * (m : ℝ) + 1 + 2) * β = (2 * (m : ℝ) + 3) * β by ring,
    show (2 * (m : ℝ) + 1 - 2) * β = (2 * (m : ℝ) - 1) * β by ring,
    show (2 * (m : ℝ) + 1 - 4) * β = (2 * (m : ℝ) - 3) * β by ring]
  ring

/-- The five words of a radial mode of the later columns are the five-term combination of the
sines at the frequency `f = 2m+2`: `sixteenSlope false m β` with every weight and frequency
written through `f`. -/
theorem sixteenSlope_false_eq (m : ℕ) (β : ℝ) :
    sixteenSlope false m β =
      (2 * (m : ℝ) + 2 + 1) * (2 * (m : ℝ) + 2 + 3) * Real.sin ((2 * (m : ℝ) + 2 + 4) * β) +
          4 * (2 * (m : ℝ) + 2 + 1) * Real.sin ((2 * (m : ℝ) + 2 + 2) * β) -
          (2 * (2 * (m : ℝ) + 2) ^ 2 + 14) * Real.sin ((2 * (m : ℝ) + 2) * β) -
          4 * (2 * (m : ℝ) + 2 - 1) * Real.sin ((2 * (m : ℝ) + 2 - 2) * β) +
        (2 * (m : ℝ) + 2 - 1) * (2 * (m : ℝ) + 2 - 3) *
          Real.sin ((2 * (m : ℝ) + 2 - 4) * β) := by
  rw [sixteenSlope, ite_eq_right (by decide : ¬false = true),
    show (2 * (m : ℝ) + 2 + 4) * β = (2 * (m : ℝ) + 6) * β by ring,
    show (2 * (m : ℝ) + 2 + 2) * β = (2 * (m : ℝ) + 4) * β by ring,
    show (2 * (m : ℝ) + 2 - 2) * β = 2 * (m : ℝ) * β by ring,
    show (2 * (m : ℝ) + 2 - 4) * β = (2 * (m : ℝ) - 2) * β by ring]
  ring

/-- The five words of a radial mode are at most `slopeWeightMax M + 2` in absolute value, for
the first column and the later columns, for `m ≤ M` and every `β`. By `abs_fiveTerm_le` at the
frequency `2m+1` or `2m+2`, which is at most `2M+2`. -/
theorem abs_sixteenSlope_le {M m : ℕ} (hm : m ≤ M) (β : ℝ) :
    |sixteenSlope true m β| ≤ (slopeWeightMax M : ℝ) + 2 ∧
      |sixteenSlope false m β| ≤ (slopeWeightMax M : ℝ) + 2 := by
  have hmR : (m : ℝ) ≤ M := by exact_mod_cast hm
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hK : ((slopeWeightMax M : ℕ) : ℝ) =
      4 * (2 * (M : ℝ) + 2) ^ 2 + 8 * (2 * (M : ℝ) + 2) + 20 := by
    rw [slopeWeightMax]
    push_cast
    ring
  rw [hK, sixteenSlope_true_eq, sixteenSlope_false_eq]
  constructor
  · refine (abs_fiveTerm_le Real.abs_cos_le_one (f := 2 * (m : ℝ) + 1) (by linarith) β).trans ?_
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (M : ℝ) + 2 - (2 * (m : ℝ) + 1))
      (by linarith : (0 : ℝ) ≤ 2 * (M : ℝ) + 2 + (2 * (m : ℝ) + 1))]
  · refine (abs_fiveTerm_le Real.abs_sin_le_one (f := 2 * (m : ℝ) + 2) (by linarith) β).trans ?_
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (M : ℝ) + 2 - (2 * (m : ℝ) + 2))
      (by linarith : (0 : ℝ) ≤ 2 * (M : ℝ) + 2 + (2 * (m : ℝ) + 2))]

/-- A number of absolute value at most `slopeWeightMax M + 2`, over `2^22`, is at most
`gradientWeight M` in absolute value. -/
theorem abs_div_pow_le_gradientWeight {M : ℕ} {x : ℝ}
    (hx : |x| ≤ (slopeWeightMax M : ℝ) + 2) : |x / 2 ^ 22| ≤ gradientWeight M := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 22), gradientWeight]
  have h1 : |x| / 2 ^ 22 ≤ ((slopeWeightMax M : ℝ) + 2) / 2 ^ 22 :=
    div_le_div_of_nonneg_right hx (by positivity)
  have h2 := two_le_stageWeight M
  have e : ((slopeWeightMax M : ℝ) + 2) / 2 ^ 22 =
      (slopeWeightMax M : ℝ) / 2 ^ 22 + 2 / 2 ^ 22 := by ring
  have h3 : (2 : ℝ) / 2 ^ 22 ≤ 1 := by norm_num
  linarith

/-! ### The joint statements -/

/-- **The number of a term of the first stage of a gradient row** is within
`gradientWeight M / 2^62` of `gradientMode`: for every `N > 0`, every sound literal, every node
`a`, every row `(t, c)` other than the slope row (`t = 0` or `c ≠ 1`) and every term
`k < stageCount M c`, the number `gradientCoef` minus `gradientOffset`, over `2^62`, is within
`gradientWeight M / 2^62` of `gradientMode`. By the cases of the program:
`abs_flowCoef_sub_le` for the three rows of triple `0`, and `abs_stageCoef_sub_le` at a node
for the rows `c ≠ 1` of triple `1`. The slope row is not covered. -/
theorem abs_gradientCoef_sub_le {N M lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ)
    {t c k : ℕ} (hrow : t = 0 ∨ c ≠ 1) (hk : k < stageCount M c) :
    |((gradientCoef N M lit a t c k : ℤ) - (gradientOffset M t c : ℤ) : ℝ) / 2 ^ 62 -
        gradientMode N M a t c k| ≤ gradientWeight M * (1 / 2 ^ 62) := by
  have hk₀ := hk
  rw [stageCount_eq] at hk
  obtain ⟨hWs, hWf, -⟩ := le_gradientWeight M
  have h62 : (0 : ℝ) ≤ 1 / 2 ^ 62 := by positivity
  rw [gradientCoef_eq, gradientOffset_eq, gradientMode]
  by_cases ht : t = 0
  · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht]
    by_cases h2 : c = 2
    · rw [ite_eq_left h2] at hk
      rw [ite_eq_left h2, ite_eq_left h2,
        stageMode_false_sin (by decide : (2 : ℕ) ≠ 1) (Or.inl rfl), evenSineMode]
      exact (abs_flowCoef_sub_le hN hlit a hk.le).2.trans (mul_le_mul_of_nonneg_right hWf h62)
    · rw [ite_eq_right h2] at hk
      rw [ite_eq_right h2, ite_eq_right h2]
      by_cases hkM : k < M
      · rw [ite_eq_left hkM, stageMode_false_sin (by decide : (0 : ℕ) ≠ 1) (Or.inr hkM),
          stageMode_false_one_lt hkM, evenSineMode]
        exact (abs_flowCoef_sub_le hN hlit a hkM.le).2.trans
          (mul_le_mul_of_nonneg_right hWf h62)
      · rw [ite_eq_right hkM,
          stageMode_false_cos (by decide : (0 : ℕ) ≠ 1) (by decide : (0 : ℕ) ≠ 2)
            (not_lt.mp hkM),
          stageMode_false_one_ge (not_lt.mp hkM), oddCosineMode]
        exact (abs_flowCoef_sub_le hN hlit a (by omega : k - M ≤ M)).1.trans
          (mul_le_mul_of_nonneg_right hWf h62)
  · have h1 : ¬c = 1 := hrow.resolve_left ht
    rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht, ite_eq_right h1, ite_eq_right h1,
      ite_eq_right h1]
    have h := abs_stageCoef_sub_le hN hlit a false hk₀
    rw [Bool.eq_false_iff.mpr (fun h' ↦ h1 (Nat.beq_eq.mp h')), stageOffset_node] at h
    exact h.trans (mul_le_mul_of_nonneg_right hWs h62)

/-- **The numbers `gradientMode` are at most `gradientWeight M`** in absolute value, for every
`N`, `M`, every node `a`, every row `(t, c)` and every term `k < stageCount M c`. By
`abs_flowMode_le` for triple `0`, `abs_sixteenSlope_le` for the slope row and
`abs_stageMode_le` for the other rows of triple `1`. -/
theorem abs_gradientMode_le (N M a t : ℕ) {c k : ℕ} (hk : k < stageCount M c) :
    |gradientMode N M a t c k| ≤ gradientWeight M := by
  have hk₀ := hk
  rw [stageCount_eq] at hk
  obtain ⟨hWs, -, -⟩ := le_gradientWeight M
  rw [gradientMode]
  by_cases ht : t = 0
  · rw [ite_eq_left ht]
    by_cases h2 : c = 2
    · rw [ite_eq_left h2] at hk
      rw [ite_eq_left h2, stageMode_false_sin (by decide : (2 : ℕ) ≠ 1) (Or.inl rfl),
        evenSineMode]
      exact (abs_flowMode_le M hk.le _).2.trans hWs
    · rw [ite_eq_right h2] at hk
      rw [ite_eq_right h2]
      by_cases hkM : k < M
      · rw [stageMode_false_sin (by decide : (0 : ℕ) ≠ 1) (Or.inr hkM),
          stageMode_false_one_lt hkM, evenSineMode]
        exact (abs_flowMode_le M hkM.le _).2.trans hWs
      · rw [stageMode_false_cos (by decide : (0 : ℕ) ≠ 1) (by decide : (0 : ℕ) ≠ 2)
            (not_lt.mp hkM),
          stageMode_false_one_ge (not_lt.mp hkM), oddCosineMode]
        exact (abs_flowMode_le M (by omega : k - M ≤ M) _).1.trans hWs
  · rw [ite_eq_right ht]
    by_cases h1 : c = 1
    · have h2 : ¬c = 2 := by omega
      rw [ite_eq_right h2] at hk
      rw [ite_eq_left h1, slopeMode]
      by_cases hkM : k < M
      · rw [ite_eq_left hkM]
        exact abs_div_pow_le_gradientWeight (abs_sixteenSlope_le hkM.le _).2
      · rw [ite_eq_right hkM]
        exact abs_div_pow_le_gradientWeight (abs_sixteenSlope_le (by omega : k - M ≤ M) _).1
    · rw [ite_eq_right h1]
      exact (abs_stageMode_le N M a false hk₀).trans hWs

/-- **One bound for the offset-free numbers**, for the fit of the first stage: for every
`N > 0`, every sound literal, every node `a`, every row `(t, c)` other than the slope row and
every term `k < stageCount M c`, the number `gradientCoef` minus `gradientOffset` is at most
`(4M+10) 2^52` in absolute value. By `natAbs_flowCoef_sub_le` and `natAbs_stageCoef_sub_le`.
The slope row is not covered. -/
theorem natAbs_gradientCoef_sub_le {N M lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (a : ℕ) {t c k : ℕ} (hrow : t = 0 ∨ c ≠ 1) (hk : k < stageCount M c) :
    ((gradientCoef N M lit a t c k : ℤ) - (gradientOffset M t c : ℤ)).natAbs ≤
      (4 * M + 10) * 2 ^ 52 := by
  have hk₀ := hk
  rw [stageCount_eq] at hk
  rw [gradientCoef_eq, gradientOffset_eq]
  by_cases ht : t = 0
  · rw [ite_eq_left ht, ite_eq_left ht]
    by_cases h2 : c = 2
    · rw [ite_eq_left h2] at hk
      rw [ite_eq_left h2]
      exact natAbs_flowCoef_sub_le hN hlit a false hk.le
    · rw [ite_eq_right h2] at hk
      rw [ite_eq_right h2]
      by_cases hkM : k < M
      · rw [ite_eq_left hkM]
        exact natAbs_flowCoef_sub_le hN hlit a false hkM.le
      · rw [ite_eq_right hkM]
        exact natAbs_flowCoef_sub_le hN hlit a true (by omega : k - M ≤ M)
  · have h1 : ¬c = 1 := hrow.resolve_left ht
    rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right h1, ite_eq_right h1]
    have h := natAbs_stageCoef_sub_le (N := N) (lit := lit) a false hk₀
    rw [Bool.eq_false_iff.mpr (fun h' ↦ h1 (Nat.beq_eq.mp h')), stageOffset_node] at h
    exact h

end NavierStokes.Nonuniqueness.Exact.OddFields
