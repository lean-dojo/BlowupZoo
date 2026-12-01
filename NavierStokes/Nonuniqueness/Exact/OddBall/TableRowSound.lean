/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddBall.TableRowPrograms
public import NavierStokes.Nonuniqueness.Exact.OddBall.NodeSound
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowExprSeries
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorVecSpec
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowPolar
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.RowPerturbation
public import NavierStokes.Nonuniqueness.Exact.Transport.RowSpec
public import NavierStokes.Nonuniqueness.Ball.QGram.TrigVectors
public import NavierStokes.Nonuniqueness.Ball.QGram.NodeSound
public import NavierStokes.Nonuniqueness.Ball.QGram.QRowsSound
public import Upstream.SymLean.Numerics.PackedRowWindow
public import CAS.Numerics.MatrixPositivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The table rows of three packed rows at a node of the ball rule: what the programs compute

## Motivation

`TableRowPrograms.lean` turns three packed rows of `2003` slots (the rows in `θ` of the three
frame components of a field at a node, on the scale `484 · 2^283`) into the six two-sided rows
of `799` slots that the node kernel of the ball takes as a table: `rowTable Ω Z`, with the test
`rowSumsOk Ω Z capH capT` of two sums. The node theorem of the kernel (`wideNodeOut_cs`) asks,
for the six rows of a table: that they are packed rows of integers that fit their slots and are
exactly symmetric or antisymmetric, that their field is within a known distance of a continuous
exact function, and that this function is bounded. Which coefficient functions are the six rows
of `rowTable Ω Z`, and how far is their field from minus the weighted series of the real rows
that the packed rows are near, for the real weight `w` that the integer `Ω` stands for?

## The idea

Everything is done on rows. The exact function of the component `k` is the series of a real
row `φ k` on the window `1001`: a cosine series for the radial component, a sine series for
the two others.

* The weight and the rounding. An entry `z` of the packed row times `Ω`, rounded from `2^323`
  to `1` and negated, is within half a unit of the product. Over `2^48` the product is `z / σ`
  times `484 Ω / 2^88` for the scale `σ = 484 · 2^283`, and `484 Ω / 2^88` is within
  `484 δ / 2^88` of `w`. So each slot is off by at most
  `2^-49 + w |z / σ - φ| + (484 δ / 2^88) |z / σ|`.
* The cut. Only the slots of the frequencies `0, …, 1001` are used, and the slots `0, …, 399`
  are kept. For the `602` slots above them the real row is at most the entry of the program
  plus the distance, and the sum of the absolute values of these entries is what the test
  `rowSumsOk` bounds by `capT`.
* The mirror. The two-sided row of `799` slots holds the kept entry of the frequency `f` at
  the slots `399 ± f`, with the sign of a sine row. It has the shape of the exact row exactly,
  so the distance of the two series is at most twice the distance of the upper halves of the
  two rows on the window `1001`. The integer side goes through the natural numbers: the Horner
  loops `packUp`, `packDown` pack the digits `entry + 2^127`, and the two packed rows less
  their bias rows are the row of the entries and the row in the opposite order.

## Main results

* `packUp_eq_packSlots`, `packDown_eq_packSlots` (scope: all biased rows); `narrowDigit_zPack`,
  `mirrorRow_zPack` (scope: all half rows whose entries fit `128` bits): `mirrorRow` of the
  packed row of `c` is the packed row of `mirrorCoef 399 sine c`.
* `ScaledRowNear`, `exists_scaledRowNear` (scope: all packed rows of `2003` integers with a
  bound `B` of the sum of their absolute values, a bound `s` of the sum of their sizes over
  `σ = 484 · 2^283` and a distance `ε` from a real row; all weights with `Ω B ≤ 2^402` and
  `Ω` within `δ` of `2^88 w / 484`, `w ≥ 0`): the scaled row is a packed row of entries at most
  `2^79`, within `1002 / 2^49 + w ε + (484 δ / 2^88) s` of `-(w φ)` on the `1002` slots of the
  frequencies `0, …, 1001`.
* `HalfRowNear`, `ScaledRowNear.halfRowNear`, `rowSumsOk_spec`: the kept half row, with the
  two sums of the test.
* `trigSum_eq_laurentEval`, `trigSum_zero`, `abs_laurentEval_sub_le_upper`,
  `laurentShape_mirrorCoef`, `abs_trigSum_mirrorCoef_add_le`, `abs_trigSum_mirrorCoef_le`
  (scope: all rows): level 8's `trigSum` is PDEAtlas's series; two series of one shape on two
  windows differ by at most twice the distance of the upper halves of their rows plus twice
  the part of the wider row above the smaller window.
* `rowPairCoef`, `halfRowSlot`, `rowTableCoef`, `rowTableErr`, `WideTableSound`,
  `rowTable_sound_of_entries` (scope: three rows given by their entries, real rows `φ k` of the
  shape of their series, `Ω B ≤ 2^402`, a passed test `rowSumsOk`, `capH ≤ 2^60`), and
  `rowTable_sound` (scope: three rows with `PackedRowNear 640 2003 σ (r k) cap (Z k) (φ k) ε`,
  any parities `r k`, `σ = 484 · 2^283`, `Ω cap ≤ 2^402`): the six rows of `rowTable Ω Z` are
  the packed rows of `rowTableCoef Ω Z`; these fit their slots, vanish from the slot `799`, are
  exactly symmetric or antisymmetric and at most `2^60`; their field is within

  `rowTableErr w δ ε s capT = 2 (1002 / 2^49 + w ε + (484 δ / 2^88) s + capT / 2^48)`

  of the continuous function `-(w · series of φ k)` at every `θ`, and this function is at most
  `2 capH / 2^48 + rowTableErr w δ ε s capT`; for `PackedRowNear` rows `s = cap / σ`.

## Relations

The programs are `scaledRow`, `halfRow`, `mirrorRow`, `rowTable`, `halfSum`, `tailSum`,
`rowSumsOk` (`TableRowPrograms.lean`). The fields of `WideTableSound` are the hypotheses
`htab`, `htfit`, `htsupp`, `htca` (with `Dt = 0`), `hta`, `hτa` and `htac` of `wideNodeOut_cs`
(`NodeSound.lean`), for all `θ`, and `wideTableTrig` is its field of a table. The table of a
residual column, `columnTable`, is `rowTable` at the rows `columnRow`; `columnTable_sound`
(`ColumnTableSound.lean`) is `rowTable_sound_of_entries` at these rows. `PackedRowNear`,
`PackedRowNear.exists_entries`, `natRec_shiftLeft_add`, `natRec_shiftLeft_add_sub`,
`slot_biased_add_sub_eq_toNat`, `mirrorCoef` with its lemmas, `zAbsSum_zRestrict_zPack`,
`sum_range_add_le_sum_range`, `sum_range_le_two_mul_sum_add` are staged for SymLean
(`Upstream/SymLean/Numerics/PackedRowNear.lean`, `PackedRowWindow.lean`). Used as they are:
`LaurentShape.shift`, `smul`, `laurentEval_smul` (`Exact/OddPrograms/RowExprSeries.lean`);
`laurentEval_laurentShift`, `abs_laurentEval_sub_le_sum`, `continuous_laurentEval`,
`zRound_zPack_of_abs`, `abs_add_half_lt` (`Exact/InverseResidual/`); `zSlot_zPack`
(`Exact/Transport/RowSpec.lean`); `abs_zShift_sub_le`, `abs_zShift_le_pow`, `trigSum`,
`abs_trigSum_le_sum_abs` (`Ball/QGram/`). Level 8's statements for its own table of `601`
slots are in `Profile/FiniteRank/IntermediateBallTable.lean` and, for any layout, in
`Exact/InverseResidual/TableRowSound.lean`. `trigSum_eq_laurentEval`,
`abs_laurentEval_sub_le_upper` and `laurentShape_mirrorCoef` do not mention the paper; they are
stated with level 8's `trigSum`, `laurentEval` and `LaurentShape` and are candidates for
PDEAtlas once these are there.

## What stays open

The hypotheses on the rows, the weight `Ω` within `δ` of `2^88 w / 484` (`TableWeight.lean`
gives `δ = 1` for `tableWeight` and `δ = 2` for its right shifts), the sizes and the test are
not discharged here. The scale is the one that the shifts `323`, `48` and `88` of the program
fix; a row on another scale is rescaled first. The shape of the real rows is a hypothesis: the
program reads the frequencies `0, …, 1001` only.
-/

@[expose] public noncomputable section

open CAS.Numerics Finset
open PDE.Analysis (laurentShift laurentCos laurentSin IsLaurentSymm IsLaurentAnti)
open NavierStokes.Nonuniqueness.Ball (TableRows trigSum trigFun trigArg abs_trigSum_le_sum_abs
  abs_zShift_sub_le abs_zShift_le_pow)
open NavierStokes.Nonuniqueness.FiniteRank (LaurentShape laurentEval_smul)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (zSlot_zPack)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (zRound_zPack_of_abs abs_add_half_lt
  abs_laurentEval_sub_le_sum laurentEval_laurentShift continuous_laurentEval)

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-! ### The mirror step: from the half row to the two-sided row -/

-- The unifier walks the `400` steps of the loop when it compares the two packed numbers.
set_option maxRecDepth 8192 in
/-- The Horner loop `packDown` packs the digits in the opposite order: the digit of the slot
`f` is at the place `399 - f`. For every biased row. -/
theorem packDown_eq_packSlots (Xb : ℕ) :
    packDown Xb = packSlots 128 400 fun k ↦ narrowDigit Xb (399 - k) := by
  unfold packDown
  exact natRec_shiftLeft_add 128 (narrowDigit Xb) 400

-- The unifier walks the `400` steps of the loop when it compares the two packed numbers.
set_option maxRecDepth 8192 in
/-- The Horner loop `packUp` packs the digits in their order: the digit of the slot `f` is at
the place `f`. For every biased row. -/
theorem packUp_eq_packSlots (Xb : ℕ) :
    packUp Xb = packSlots 128 400 fun k ↦ narrowDigit Xb k := by
  have hk : ∀ k < 400, narrowDigit Xb (399 - (400 - 1 - k)) = narrowDigit Xb k := by
    intro k hk
    rw [show 399 - (400 - 1 - k) = k by omega]
  unfold packUp
  exact (natRec_shiftLeft_add_sub 128 (narrowDigit Xb) 399 400).trans (packSlots_congr hk)

-- The theorem below unfolds `narrowDigit`, whose definition has the power `2 ^ 639`; it is
-- above 256, the default limit up to which a power is evaluated.
set_option exponentiation.threshold 1024 in
/-- **The digits of a half row whose entries fit `128` bits.** For the packed row of entries
`c f`, `f < 400`, in slots of width `640`, with `-2^127 ≤ c f < 2^127`: the digit of the slot
`f` of its biased form is the natural number `c f + 2^127`. -/
theorem narrowDigit_zPack {c : ℕ → ℤ} (hc : ZFits 128 400 c) {f : ℕ} (hf : f < 400) :
    narrowDigit (Int.toNat (Int.add (zPack 640 400 c) (zBias 640 400))) f =
      (c f + 2 ^ (128 - 1)).toNat :=
  slot_biased_add_sub_eq_toNat (W := 640) (w := 128) (by norm_num) (by norm_num) hc hf

/-- **The two-sided row of a half row whose entries fit `128` bits.** For the packed row of
entries `c f`, `f < 400`, in slots of width `640`, with `-2^127 ≤ c f < 2^127`: `mirrorRow` is
the packed row, in `799` slots of width `128`, of the two-sided row `mirrorCoef 399 sine c`,
which holds `c f` at the slot `399 + f` and `± c f` at the slot `399 - f`. -/
theorem mirrorRow_zPack {c : ℕ → ℤ} (hc : ZFits 128 400 c) (sine : Bool) :
    mirrorRow sine (zPack 640 400 c) = zPack 128 799 (mirrorCoef 399 sine c) := by
  have h128 : 0 < 128 := by norm_num
  have h640 : ZFits 640 400 c := zFits_of_le (by norm_num) hc
  have hc' : ZFits 128 400 fun k ↦ c (399 - k) := fun k _ ↦ hc (399 - k) (by omega)
  have hup : packUp (Int.toNat (Int.add (zPack 640 400 c) (zBias 640 400))) =
      packSlots 128 400 fun k ↦ (c k + 2 ^ (128 - 1)).toNat :=
    (packUp_eq_packSlots _).trans (packSlots_congr fun k hk ↦ narrowDigit_zPack hc hk)
  have hdown : packDown (Int.toNat (Int.add (zPack 640 400 c) (zBias 640 400))) =
      packSlots 128 400 fun k ↦ (c (399 - k) + 2 ^ (128 - 1)).toNat :=
    (packDown_eq_packSlots _).trans
      (packSlots_congr fun k _ ↦ narrowDigit_zPack hc (show 399 - k < 400 by omega))
  have hU : Int.sub
      (Int.ofNat (packUp (Int.toNat (Int.add (zPack 640 400 c) (zBias 640 400)))))
      (zBias 128 400) = zPack 128 400 c := by
    change ((packUp (Int.toNat (Int.add (zPack 640 400 c) (zBias 640 400))) : ℕ) : ℤ) -
      zBias 128 400 = zPack 128 400 c
    rw [hup]
    exact sub_eq_of_eq_add (zPack_add_zBias h128 hc).symm
  have hD : Int.sub
      (Int.ofNat (packDown (Int.toNat (Int.add (zPack 640 400 c) (zBias 640 400)))))
      (zBias 128 400) = zPack 128 400 fun k ↦ c (399 - k) := by
    change ((packDown (Int.toNat (Int.add (zPack 640 400 c) (zBias 640 400))) : ℕ) : ℤ) -
      zBias 128 400 = zPack 128 400 fun k ↦ c (399 - k)
    rw [hdown]
    exact sub_eq_of_eq_add (zPack_add_zBias h128 hc').symm
  have h0 : zSlot 640 400 0 (zPack 640 400 c) = c 0 :=
    zSlot_zPack (by norm_num) h640 (by norm_num)
  cases sine
  · rw [mirrorRow, mirrorOf, Bool.cond_false, hU, hD, h0]
    exact zUp_zPack_add_zPack_reverse_sub 128 399 c
  · rw [mirrorRow, mirrorOf, Bool.cond_true, hU, hD]
    exact zUp_zPack_sub_zPack_reverse 128 399 c

/-! ### The scaled row: the weight and the rounding -/

/-- The product of an entry and the weight over the rounding shift `S` and the grid `G` of the
table is the entry over its scale `484 B` times `484 Ω / C`, when `S G = B C`. For real
numbers; the powers of two enter as `S`, `G`, `B`, `C`. -/
private theorem scaled_entry_eq {z Ω S G B C : ℝ} (hS : S ≠ 0) (hG : G ≠ 0) (hB : B ≠ 0)
    (hC : C ≠ 0) (hP : S * G = B * C) :
    Ω * z / S / G = z / (484 * B) * (484 * Ω / C) := by
  have h484 : (484 : ℝ) ≠ 0 := by norm_num
  rw [div_div, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hS hG) (mul_ne_zero (mul_ne_zero h484 hB) hC), hP]
  ring

/-- **A rounded and negated product against a weighted row entry.** Let `r` be within `1/2`
of `x / S`, let `x / S / G = a κ`, and let `κ` be within `ω` of `w ≥ 0`. Then `-r / G + w Φ`
is at most `1 / (2G) + w |a - Φ| + ω |a|` in absolute value, for every `Φ`. Here `r` is a
rounded integer, `a` an entry over its scale, `κ` the computed and `w` the exact weight. -/
private theorem abs_neg_div_add_le {r x a κ Φ w ω G S : ℝ} (hG : 0 < G) (hw : 0 ≤ w)
    (hround : |r - x / S| ≤ 1 / 2) (hid : x / S / G = a * κ) (hκ : |κ - w| ≤ ω) :
    |-r / G + w * Φ| ≤ 1 / (2 * G) + w * |a - Φ| + ω * |a| := by
  have h1 : |r / G - a * κ| ≤ 1 / (2 * G) := by
    rw [← hid, ← sub_div, abs_div, abs_of_pos hG, ← div_div]
    exact div_le_div_of_nonneg_right hround hG.le
  have e : -r / G + w * Φ = -(r / G - a * κ) - w * (a - Φ) - (κ - w) * a := by ring
  rw [e]
  calc |-(r / G - a * κ) - w * (a - Φ) - (κ - w) * a|
      ≤ |-(r / G - a * κ) - w * (a - Φ)| + |(κ - w) * a| := abs_sub _ _
    _ ≤ |-(r / G - a * κ)| + |w * (a - Φ)| + |(κ - w) * a| := add_le_add (abs_sub _ _) le_rfl
    _ = |r / G - a * κ| + w * |a - Φ| + |κ - w| * |a| := by
        rw [abs_neg, abs_mul, abs_of_nonneg hw, abs_mul]
    _ ≤ 1 / (2 * G) + w * |a - Φ| + ω * |a| :=
        add_le_add (add_le_add h1 le_rfl) (mul_le_mul_of_nonneg_right hκ (abs_nonneg a))

/-- **What the scaled row of a packed row is.** The integer `P` is the packed row of `2003`
integers `e x` of absolute value at most `2^79`, in slots of width `640`, and on the `1002`
slots of the frequencies `0, …, 1001` the numbers `e x / 2^48` are within `ε` of `-(w Φ x)` in
the sum of absolute values. -/
structure ScaledRowNear (P : ℤ) (Φ : ℕ → ℝ) (w ε : ℝ) (e : ℕ → ℤ) : Prop where
  /-- The row is the packed row of the entries `e`. -/
  pack : P = zPack 640 2003 e
  /-- Every entry is at most `2^79` in absolute value. -/
  abs_le : ∀ x < 2003, |e x| ≤ 2 ^ 79
  /-- The entries of the frequencies `0, …, 1001` over `2^48` are near `-(w Φ)`. -/
  near : ∑ f ∈ range 1002, |(e (1001 + f) : ℝ) / 2 ^ 48 + w * Φ (1001 + f)| ≤ ε

-- The elaborator walks the `2003` slots of the row in this proof.
set_option maxRecDepth 16384 in
/-- **The scaled row of a packed row is a packed row near minus the weighted real row.** Let
`Z` be the packed row of `2003` integers `z x` whose absolute values add up to at most `B`,
whose sizes `|z x / σ|` add up to at most `s` and which over the scale `σ = 484 · 2^283` are
within `ε` of the real row `φ` in the sum of absolute values. Let `Ω B ≤ 2^402`, and let the
weight `Ω` be within `δ` of `2^88 w / 484` with `w ≥ 0`. Then `scaledRow Ω Z` has
`ScaledRowNear` for the row `φ`, the weight `w` and the distance
`1002 / 2^49 + w ε + (484 δ / 2^88) s`: half a unit of the grid `2^-48` for every slot, `w`
times the distance of the row, and the error of the weight times the size of the row. -/
theorem exists_scaledRowNear {Ω : ℕ} {Z B : ℤ} {z : ℕ → ℤ} {φ : ℕ → ℝ} {σ w δ ε s : ℝ}
    (hZ : Z = zPack 640 2003 z) (hB : ∑ x ∈ range 2003, |z x| ≤ B)
    (hs : ∑ x ∈ range 2003, |(z x : ℝ) / σ| ≤ s)
    (hε : ∑ x ∈ range 2003, |(z x : ℝ) / σ - φ x| ≤ ε)
    (hσ : σ = 484 * 2 ^ 283) (hsize : (Ω : ℤ) * B ≤ 2 ^ 402)
    (hΩ : |(Ω : ℝ) - 2 ^ 88 * w / 484| ≤ δ) (hw : 0 ≤ w) :
    ∃ e : ℕ → ℤ, ScaledRowNear (scaledRow Ω Z) φ w
      (1002 / 2 ^ 49 + w * ε + 484 * δ / 2 ^ 88 * s) e := by
  subst hσ hZ
  -- the sizes of the products of the entries with the weight
  have hΩ0 : (0 : ℤ) ≤ (Ω : ℤ) := Nat.cast_nonneg Ω
  have hprod : ∀ x < 2003, |(Ω : ℤ) * z x| ≤ 2 ^ (79 + 323) := fun x hx ↦ by
    have h1 : |z x| ≤ B :=
      (single_le_sum (fun i _ ↦ abs_nonneg (z i)) (mem_range.mpr hx)).trans hB
    rw [abs_mul, abs_of_nonneg hΩ0]
    exact (mul_le_mul_of_nonneg_left h1 hΩ0).trans hsize
  have hpow : (2 : ℤ) ^ (79 + 323) = 2 ^ 323 * 2 ^ 79 := by rw [pow_add, mul_comm]
  have hfit : ∀ x < 2003, |(Ω : ℤ) * z x| + 2 ^ (323 - 1) < 2 ^ (640 - 1) := fun x hx ↦
    abs_add_half_lt (w := 640) (b := 79) (g := 323) (s := 323)
      ((hprod x hx).trans hpow.le) (by norm_num) (by norm_num)
  -- the scaled row as a packed row
  have hP : scaledRow Ω (zPack 640 2003 z) =
      zPack 640 2003 fun x ↦ -(((Ω : ℤ) * z x + 2 ^ (323 - 1)) / 2 ^ 323) := by
    rw [scaledRow]
    change -zRound 640 2003 323 (zPack 640 2003 z * (Ω : ℤ)) = _
    rw [mul_comm (zPack 640 2003 z) (Ω : ℤ), zPack_smul,
      zRound_zPack_of_abs (W := 640) (n := 2003) (s := 323) (by norm_num) hfit, zPack_neg]
  have habs : ∀ x < 2003, |-(((Ω : ℤ) * z x + 2 ^ (323 - 1)) / 2 ^ 323)| ≤ 2 ^ 79 := by
    intro x hx
    have h := abs_zShift_le_pow (g := 323) (k := 79) (by norm_num) (hprod x hx)
    rw [zShift_eq] at h
    rw [abs_neg]
    exact h
  -- the weight
  have hκ : |484 * (Ω : ℝ) / 2 ^ 88 - w| ≤ 484 * δ / 2 ^ 88 := by
    have e : 484 * (Ω : ℝ) / 2 ^ 88 - w = 484 / 2 ^ 88 * ((Ω : ℝ) - 2 ^ 88 * w / 484) := by
      ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 484 / 2 ^ 88)]
    calc 484 / 2 ^ 88 * |(Ω : ℝ) - 2 ^ 88 * w / 484| ≤ 484 / 2 ^ 88 * δ :=
          mul_le_mul_of_nonneg_left hΩ (by positivity)
      _ = 484 * δ / 2 ^ 88 := by ring
  have hδ : 0 ≤ 484 * δ / 2 ^ 88 := (abs_nonneg _).trans hκ
  have hpowers : (2 : ℝ) ^ 323 * 2 ^ 48 = 2 ^ 283 * 2 ^ 88 := by
    have h1 : (2 : ℝ) ^ 323 * 2 ^ 48 = 2 ^ (323 + 48) := (pow_add (2 : ℝ) 323 48).symm
    have h2 : (2 : ℝ) ^ (283 + 88) = 2 ^ 283 * 2 ^ 88 := pow_add (2 : ℝ) 283 88
    exact h1.trans h2
  -- one slot
  have hslot : ∀ x, |((-(((Ω : ℤ) * z x + 2 ^ (323 - 1)) / 2 ^ 323) : ℤ) : ℝ) / 2 ^ 48 +
        w * φ x| ≤
      1 / (2 * 2 ^ 48) + w * |(z x : ℝ) / (484 * 2 ^ 283) - φ x| +
        484 * δ / 2 ^ 88 * |(z x : ℝ) / (484 * 2 ^ 283)| := by
    intro x
    have hround := abs_zShift_sub_le 323 (by norm_num) ((Ω : ℤ) * z x)
    rw [zShift_eq, Int.cast_mul, Int.cast_natCast] at hround
    have hid : (Ω : ℝ) * (z x : ℝ) / 2 ^ 323 / 2 ^ 48 =
        (z x : ℝ) / (484 * 2 ^ 283) * (484 * (Ω : ℝ) / 2 ^ 88) :=
      scaled_entry_eq (by positivity) (by positivity) (by positivity) (by positivity) hpowers
    rw [Int.cast_neg]
    exact abs_neg_div_add_le (by positivity) hw hround hid hκ
  -- the sums over the slots of the frequencies `0, …, 1001`
  have hD : ∑ f ∈ range 1002, |(z (1001 + f) : ℝ) / (484 * 2 ^ 283) - φ (1001 + f)| ≤ ε :=
    (sum_range_add_le_sum_range (F := fun x ↦ |(z x : ℝ) / (484 * 2 ^ 283) - φ x|)
      (fun x ↦ abs_nonneg _) (a := 1001) (L := 1002) (n := 2003) (by norm_num)).trans hε
  have hS : ∑ f ∈ range 1002, |(z (1001 + f) : ℝ) / (484 * 2 ^ 283)| ≤ s :=
    (sum_range_add_le_sum_range (F := fun x ↦ |(z x : ℝ) / (484 * 2 ^ 283)|)
      (fun x ↦ abs_nonneg _) (a := 1001) (L := 1002) (n := 2003) (by norm_num)).trans hs
  refine ⟨fun x ↦ -(((Ω : ℤ) * z x + 2 ^ (323 - 1)) / 2 ^ 323), hP, habs, ?_⟩
  calc ∑ f ∈ range 1002,
        |((-(((Ω : ℤ) * z (1001 + f) + 2 ^ (323 - 1)) / 2 ^ 323) : ℤ) : ℝ) / 2 ^ 48 +
          w * φ (1001 + f)|
      ≤ ∑ f ∈ range 1002, (1 / (2 * 2 ^ 48) +
          w * |(z (1001 + f) : ℝ) / (484 * 2 ^ 283) - φ (1001 + f)| +
          484 * δ / 2 ^ 88 * |(z (1001 + f) : ℝ) / (484 * 2 ^ 283)|) :=
        sum_le_sum fun f _ ↦ hslot (1001 + f)
    _ = 1002 * (1 / (2 * 2 ^ 48)) +
          w * ∑ f ∈ range 1002, |(z (1001 + f) : ℝ) / (484 * 2 ^ 283) - φ (1001 + f)| +
          484 * δ / 2 ^ 88 * ∑ f ∈ range 1002, |(z (1001 + f) : ℝ) / (484 * 2 ^ 283)| := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
          ← mul_sum, Nat.cast_ofNat]
    _ ≤ 1002 / 2 ^ 49 + w * ε + 484 * δ / 2 ^ 88 * s := by
        rw [show (1002 : ℝ) * (1 / (2 * 2 ^ 48)) = 1002 / 2 ^ 49 by norm_num]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD hw))
          (mul_le_mul_of_nonneg_left hS hδ)

/-! ### The half row and the two sums of the test -/

/-- **What the half row of a scaled row is**, with the sums that the test bounds. The integer
`H` is the packed row of `400` integers `h f`, in slots of width `640`, whose absolute values
add up to at most `capH`; the numbers `h f / 2^48` and the part of the row `Φ` on the window
`1001` above the frequency `399` satisfy

`∑_{f < 400} |h f / 2^48 + w Φ (1001 + f)| + ∑_{f < 602} |w Φ (1401 + f)| ≤ ε`. -/
structure HalfRowNear (H : ℤ) (Φ : ℕ → ℝ) (w ε : ℝ) (capH : ℕ) (h : ℕ → ℤ) : Prop where
  /-- The half row is the packed row of the entries `h`. -/
  pack : H = zPack 640 400 h
  /-- The absolute values of the entries add up to at most `capH`. -/
  sum_le : ∑ f ∈ range 400, |h f| ≤ (capH : ℤ)
  /-- The kept entries are near `-(w Φ)`, and the part of `w Φ` above them is small. -/
  near : ∑ f ∈ range 400, |(h f : ℝ) / 2 ^ 48 + w * Φ (1001 + f)| +
      ∑ f ∈ range 602, |w * Φ (1001 + (400 + f))| ≤ ε

-- The theorem below compares sums of `400` and `602` entries with `2 ^ 640 - 1`; the power is
-- above 256, the default limit up to which a power is evaluated. The elaborator also walks the
-- `2003` slots of the row.
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 16384 in
/-- **The half row of a scaled row, with the two sums.** If the scaled row `P` has
`ScaledRowNear` with the distance `ε`, the sum `halfSum P` of its kept half is at most `capH`
and the sum `tailSum P` of the `602` slots above the frequency `399` is at most `capT`, then
`halfRow P` has `HalfRowNear` with the entries `e (1001 + f)` and the distance
`ε + capT / 2^48`: the dropped slots of the exact row are at most the dropped entries plus
their distance. -/
theorem ScaledRowNear.halfRowNear {P : ℤ} {Φ : ℕ → ℝ} {w ε : ℝ} {e : ℕ → ℤ}
    (hP : ScaledRowNear P Φ w ε e) {capH capT : ℕ} (hH : halfSum P ≤ capH)
    (hT : tailSum P ≤ capT) :
    HalfRowNear (halfRow P) Φ w (ε + capT / 2 ^ 48) capH fun f ↦ e (1001 + f) := by
  obtain ⟨rfl, habs, hnear⟩ := hP
  have hfit : ZFits 640 2003 e := zFits_of_abs_le (by norm_num) habs
  have h400 : 400 * 2 ^ 79 < 2 ^ 640 - 1 := by norm_num
  have h602 : 602 * 2 ^ 79 < 2 ^ 640 - 1 := by norm_num
  have hhalf : halfRow (zPack 640 2003 e) = zPack 640 400 fun f ↦ e (1001 + f) := by
    rw [halfRow]
    exact zRestrict_zPack (by norm_num) hfit (by norm_num)
  have hsumH : ∑ f ∈ range 400, |e (1001 + f)| ≤ (capH : ℤ) := by
    rw [← zAbsSum_zRestrict_zPack (W := 640) (n := 2003) (a := 1001) (L := 400) (g := 79)
      (by norm_num) habs (by norm_num) h400]
    exact Int.ofNat_le.mpr hH
  have hsumT : ∑ f ∈ range 602, |e (1401 + f)| ≤ (capT : ℤ) := by
    rw [← zAbsSum_zRestrict_zPack (W := 640) (n := 2003) (a := 1401) (L := 602) (g := 79)
      (by norm_num) habs (by norm_num) h602]
    exact Int.ofNat_le.mpr hT
  have hTreal : ∑ f ∈ range 602, |(e (1001 + (400 + f)) : ℝ)| ≤ capT := by
    have h : ∑ f ∈ range 602, |(e (1401 + f) : ℝ)| ≤ capT := by exact_mod_cast hsumT
    exact le_of_eq_of_le
      (sum_congr rfl fun f _ ↦ by rw [show 1001 + (400 + f) = 1401 + f by omega]) h
  have hsplit : ∑ f ∈ range 1002, |(e (1001 + f) : ℝ) / 2 ^ 48 + w * Φ (1001 + f)| =
      ∑ f ∈ range 400, |(e (1001 + f) : ℝ) / 2 ^ 48 + w * Φ (1001 + f)| +
        ∑ f ∈ range 602, |(e (1001 + (400 + f)) : ℝ) / 2 ^ 48 +
          w * Φ (1001 + (400 + f))| :=
    sum_range_add (fun f ↦ |(e (1001 + f) : ℝ) / 2 ^ 48 + w * Φ (1001 + f)|) 400 602
  have htail : ∀ f, |w * Φ (1001 + (400 + f))| ≤
      |(e (1001 + (400 + f)) : ℝ) / 2 ^ 48 + w * Φ (1001 + (400 + f))| +
        |(e (1001 + (400 + f)) : ℝ)| / 2 ^ 48 := by
    intro f
    have h := abs_sub ((e (1001 + (400 + f)) : ℝ) / 2 ^ 48 + w * Φ (1001 + (400 + f)))
      ((e (1001 + (400 + f)) : ℝ) / 2 ^ 48)
    rw [add_sub_cancel_left, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)] at h
    exact h
  have hfinal : ∑ f ∈ range 400, |(e (1001 + f) : ℝ) / 2 ^ 48 + w * Φ (1001 + f)| +
      ∑ f ∈ range 602, |w * Φ (1001 + (400 + f))| ≤ ε + capT / 2 ^ 48 := by
    calc ∑ f ∈ range 400, |(e (1001 + f) : ℝ) / 2 ^ 48 + w * Φ (1001 + f)| +
          ∑ f ∈ range 602, |w * Φ (1001 + (400 + f))|
        ≤ ∑ f ∈ range 400, |(e (1001 + f) : ℝ) / 2 ^ 48 + w * Φ (1001 + f)| +
            ∑ f ∈ range 602, (|(e (1001 + (400 + f)) : ℝ) / 2 ^ 48 +
              w * Φ (1001 + (400 + f))| + |(e (1001 + (400 + f)) : ℝ)| / 2 ^ 48) :=
          add_le_add le_rfl (sum_le_sum fun f _ ↦ htail f)
      _ = ∑ f ∈ range 1002, |(e (1001 + f) : ℝ) / 2 ^ 48 + w * Φ (1001 + f)| +
            (∑ f ∈ range 602, |(e (1001 + (400 + f)) : ℝ)|) / 2 ^ 48 := by
          rw [hsplit, sum_add_distrib, sum_div, add_assoc]
      _ ≤ ε + capT / 2 ^ 48 :=
          add_le_add hnear (div_le_div_of_nonneg_right hTreal (by positivity))
  exact ⟨hhalf, hsumH, hfinal⟩

/-- What a passed test of the sums says: for every component `k < 3` the sum of the kept half
of the scaled row is at most `capH` and the sum of the dropped tail at most `capT`. -/
theorem rowSumsOk_spec {Ω : ℕ} {Z : ℕ → ℤ} {capH capT : ℕ}
    (h : rowSumsOk Ω Z capH capT = true) {k : ℕ} (hk : k < 3) :
    halfSum (scaledRow Ω (Z k)) ≤ capH ∧ tailSum (scaledRow Ω (Z k)) ≤ capT := by
  unfold rowSumsOk at h
  have h' := Bool.and_eq_true_iff.mp (CAS.Numerics.natAll_spec h hk)
  exact ⟨Nat.le_of_ble_eq_true h'.1, Nat.le_of_ble_eq_true h'.2⟩

namespace HalfRowNear

variable {H : ℤ} {Φ : ℕ → ℝ} {w ε : ℝ} {capH : ℕ} {h : ℕ → ℤ}

/-- Every entry of the half row is at most `capH` in absolute value. -/
theorem abs_le (hH : HalfRowNear H Φ w ε capH h) {f : ℕ} (hf : f < 400) :
    |h f| ≤ (capH : ℤ) :=
  (single_le_sum (fun i _ ↦ abs_nonneg (h i)) (mem_range.mpr hf)).trans hH.sum_le

/-- For a cap `capH ≤ 2^60` the entries of the half row fit slots of width `128`. -/
theorem zFits (hH : HalfRowNear H Φ w ε capH h) (hcap : capH ≤ 2 ^ 60) : ZFits 128 400 h := by
  have hcap' : (capH : ℤ) ≤ 2 ^ 60 := by exact_mod_cast hcap
  exact zFits_of_abs_le (g := 60) (by norm_num) fun f hf ↦ (hH.abs_le hf).trans hcap'

/-- For a cap `capH ≤ 2^60` the slot `f < 400` of the half row is its entry `h f`. -/
theorem zSlot_eq (hH : HalfRowNear H Φ w ε capH h) (hcap : capH ≤ 2 ^ 60) {f : ℕ}
    (hf : f < 400) : zSlot 640 400 f H = h f := by
  rw [hH.pack]
  exact zSlot_zPack (by norm_num) (zFits_of_le (by norm_num) (hH.zFits hcap)) hf

/-- For a cap `capH ≤ 2^60`, `mirrorRow` of the half row is the packed row of the two-sided
row of its entries. -/
theorem mirrorRow_eq (hH : HalfRowNear H Φ w ε capH h) (hcap : capH ≤ 2 ^ 60) (sine : Bool) :
    mirrorRow sine H = zPack 128 799 (mirrorCoef 399 sine h) := by
  rw [hH.pack]
  exact mirrorRow_zPack (hH.zFits hcap) sine

end HalfRowNear

/-! ### Series: level 8's sums, and two series of one shape on two windows -/

/-- **Level 8's two-sided sum is PDEAtlas's series**: the cosine sum is `laurentCos` and the
sine sum `laurentSin` of the same row on the same window, term by term (all rows). -/
theorem trigSum_eq_laurentEval (K : ℕ) (v : ℕ → ℝ) (s : Bool) (θ : ℝ) :
    trigSum K v s θ = laurentEval (!s) K v θ := by
  cases s
  · rw [trigSum, laurentEval, Bool.not_false, Bool.cond_true, laurentCos]
    exact sum_congr rfl fun q _ ↦ by
      rw [trigFun, ite_eq_right Bool.false_ne_true, trigArg]
  · rw [trigSum, laurentEval, Bool.not_true, Bool.cond_false, laurentSin]
    exact sum_congr rfl fun q _ ↦ by
      rw [trigFun, ite_eq_left (rfl : true = true), trigArg]

/-- The two-sided sum of the zero row is zero. -/
theorem trigSum_zero (K : ℕ) (s : Bool) (θ : ℝ) : trigSum K (fun _ ↦ 0) s θ = 0 := by
  rw [trigSum]
  exact sum_eq_zero fun q _ ↦ zero_mul _

/-- **Two series of one shape on two windows.** Let `t` have the shape of a series of the kind
`c` on the window `K` and `Ψ` the same shape on the window `T = K + d`. Then at every `θ` the
two series differ by at most twice the distance of the upper halves of the two rows on the
frequencies `0, …, K` plus twice the sum of the absolute values of `Ψ` on the `d` frequencies
above `K`:

`|series_K t - series_T Ψ| ≤ 2 (∑_{f ≤ K} |t (K + f) - Ψ (T + f)| + ∑_{f < d} |Ψ (T + K + 1 + f)|)`.

The lower halves are the mirror images of the upper ones. -/
theorem abs_laurentEval_sub_le_upper (c : Bool) {K d T : ℕ} (hT : K + d = T) {t Ψ : ℕ → ℝ}
    (ht : LaurentShape c K t) (hΨ : LaurentShape c T Ψ) (θ : ℝ) :
    |laurentEval c K t θ - laurentEval c T Ψ θ| ≤
      2 * (∑ f ∈ range (K + 1), |t (K + f) - Ψ (T + f)| +
        ∑ f ∈ range d, |Ψ (T + (K + 1 + f))|) := by
  subst hT
  have hV : LaurentShape c (K + d) (laurentShift K d t) := ht.shift d
  have hwiden : laurentEval c K t θ = laurentEval c (K + d) (laurentShift K d t) θ :=
    (laurentEval_laurentShift c K d t θ).symm
  have hsymm : ∀ x ≤ 2 * (K + d),
      |laurentShift K d t (2 * (K + d) - x) - Ψ (2 * (K + d) - x)| =
        |laurentShift K d t x - Ψ x| := by
    intro x hx
    have hx' : x < 2 * (K + d) + 1 := by omega
    cases c
    · have hV' : IsLaurentAnti (K + d) (laurentShift K d t) := hV
      have hΨ' : IsLaurentAnti (K + d) Ψ := hΨ
      rw [hV' x hx', hΨ' x hx', neg_sub_neg, abs_sub_comm]
    · have hV' : IsLaurentSymm (K + d) (laurentShift K d t) := hV
      have hΨ' : IsLaurentSymm (K + d) Ψ := hΨ
      rw [hV' x hx', hΨ' x hx']
  have hfold : ∑ i ∈ range (2 * (K + d) + 1), |laurentShift K d t i - Ψ i| ≤
      2 * ∑ f ∈ range (K + d + 1), |laurentShift K d t (K + d + f) - Ψ (K + d + f)| :=
    sum_range_le_two_mul_sum_add (F := fun x ↦ |laurentShift K d t x - Ψ x|) hsymm
      fun x ↦ abs_nonneg _
  have hupper : ∑ f ∈ range (K + d + 1), |laurentShift K d t (K + d + f) - Ψ (K + d + f)| =
      ∑ f ∈ range (K + 1), |t (K + f) - Ψ (K + d + f)| +
        ∑ f ∈ range d, |Ψ (K + d + (K + 1 + f))| := by
    rw [show K + d + 1 = K + 1 + d by omega, sum_range_add]
    congr 1
    · exact sum_congr rfl fun f hf ↦ by
        have hf' := mem_range.mp hf
        have hc : d ≤ K + d + f ∧ K + d + f - d < 2 * K + 1 := ⟨by omega, by omega⟩
        rw [laurentShift, ite_eq_left hc, show K + d + f - d = K + f by omega]
    · exact sum_congr rfl fun f _ ↦ by
        have hc : ¬(d ≤ K + d + (K + 1 + f) ∧ K + d + (K + 1 + f) - d < 2 * K + 1) :=
          fun hc ↦ by
            have := hc.2
            omega
        rw [laurentShift, ite_eq_right hc, zero_sub, abs_neg]
  rw [hwiden]
  calc |laurentEval c (K + d) (laurentShift K d t) θ - laurentEval c (K + d) Ψ θ|
      ≤ ∑ i ∈ range (2 * (K + d) + 1), |laurentShift K d t i - Ψ i| :=
        abs_laurentEval_sub_le_sum c (K + d) (laurentShift K d t) Ψ θ
    _ ≤ 2 * ∑ f ∈ range (K + d + 1), |laurentShift K d t (K + d + f) - Ψ (K + d + f)| := hfold
    _ = 2 * (∑ f ∈ range (K + 1), |t (K + f) - Ψ (K + d + f)| +
          ∑ f ∈ range d, |Ψ (K + d + (K + 1 + f))|) := by rw [hupper]

/-- The two-sided row of a half row, over any number `s`, has the shape of its series:
symmetric for a cosine row, antisymmetric for a sine row (all half rows, all windows). -/
theorem laurentShape_mirrorCoef (K : ℕ) (sine : Bool) (h : ℕ → ℤ) (s : ℝ) :
    LaurentShape (!sine) K fun x ↦ (mirrorCoef K sine h x : ℝ) / s := by
  cases sine
  · have key : ∀ i < 2 * K + 1, ((mirrorCoef K false h (2 * K - i) : ℤ) : ℝ) / s =
        ((mirrorCoef K false h i : ℤ) : ℝ) / s := by
      intro i hi
      have hr := mirrorCoef_reflect K false h (show i ≤ 2 * K by omega)
      rw [Bool.cond_false] at hr
      rw [hr]
    exact key
  · have key : ∀ i < 2 * K + 1, ((mirrorCoef K true h (2 * K - i) : ℤ) : ℝ) / s =
        -(((mirrorCoef K true h i : ℤ) : ℝ) / s) := by
      intro i hi
      have hr := mirrorCoef_reflect K true h (show i ≤ 2 * K by omega)
      rw [Bool.cond_true] at hr
      rw [hr, Int.cast_neg, neg_div]
    exact key

/-- **The series of a two-sided row against the weighted series of a row of the same shape on
the window `1001`.** For a half row `h` of `400` integers on the grid `2^-48` and a row `Φ`
with the shape of the series of `mirrorCoef 399 sine h`, at every `θ`:

`|trigSum (mirrorCoef 399 sine h / 2^48) + w · series Φ| ≤
  2 (∑_{f < 400} |h f / 2^48 + w Φ (1001 + f)| + ∑_{f < 602} |w Φ (1401 + f)|)`. -/
theorem abs_trigSum_mirrorCoef_add_le (sine : Bool) (h : ℕ → ℤ) {Φ : ℕ → ℝ}
    (hΦ : LaurentShape (!sine) 1001 Φ) (w θ : ℝ) :
    |trigSum 399 (fun x ↦ (mirrorCoef 399 sine h x : ℝ) / 2 ^ 48) sine θ +
        w * laurentEval (!sine) 1001 Φ θ| ≤
      2 * (∑ f ∈ range 400, |(h f : ℝ) / 2 ^ 48 + w * Φ (1001 + f)| +
        ∑ f ∈ range 602, |w * Φ (1001 + (400 + f))|) := by
  have hL : |laurentEval (!sine) 399 (fun x ↦ (mirrorCoef 399 sine h x : ℝ) / 2 ^ 48) θ -
        laurentEval (!sine) 1001 (fun x ↦ -w * Φ x) θ| ≤
      2 * (∑ f ∈ range 400, |(mirrorCoef 399 sine h (399 + f) : ℝ) / 2 ^ 48 -
          -w * Φ (1001 + f)| + ∑ f ∈ range 602, |-w * Φ (1001 + (400 + f))|) :=
    abs_laurentEval_sub_le_upper (!sine) (by norm_num : 399 + 602 = 1001)
      (laurentShape_mirrorCoef 399 sine h (2 ^ 48)) (hΦ.smul (-w)) θ
  have e1 : trigSum 399 (fun x ↦ (mirrorCoef 399 sine h x : ℝ) / 2 ^ 48) sine θ =
      laurentEval (!sine) 399 (fun x ↦ (mirrorCoef 399 sine h x : ℝ) / 2 ^ 48) θ :=
    trigSum_eq_laurentEval 399 _ sine θ
  have e2 : laurentEval (!sine) 1001 (fun x ↦ -w * Φ x) θ =
      -w * laurentEval (!sine) 1001 Φ θ := laurentEval_smul (!sine) 1001 (-w) Φ θ
  have e3 : trigSum 399 (fun x ↦ (mirrorCoef 399 sine h x : ℝ) / 2 ^ 48) sine θ +
        w * laurentEval (!sine) 1001 Φ θ =
      laurentEval (!sine) 399 (fun x ↦ (mirrorCoef 399 sine h x : ℝ) / 2 ^ 48) θ -
        laurentEval (!sine) 1001 (fun x ↦ -w * Φ x) θ := by
    rw [e1, e2]
    ring
  have h1 : ∑ f ∈ range 400,
      |(mirrorCoef 399 sine h (399 + f) : ℝ) / 2 ^ 48 - -w * Φ (1001 + f)| ≤
        ∑ f ∈ range 400, |(h f : ℝ) / 2 ^ 48 + w * Φ (1001 + f)| := by
    refine sum_le_sum fun f hf ↦ ?_
    have hf' := mem_range.mp hf
    rcases Nat.eq_zero_or_pos f with hf0 | hfpos
    · rw [hf0, Nat.add_zero, Nat.add_zero, mirrorCoef_self]
      cases sine
      · exact le_of_eq (by rw [Bool.cond_false, neg_mul, sub_neg_eq_add])
      · have hanti : IsLaurentAnti 1001 Φ := hΦ
        have hΦ0 : Φ 1001 = -Φ 1001 := hanti 1001 (by norm_num)
        have hΦ0' : Φ 1001 = 0 := by linarith
        rw [Bool.cond_true, hΦ0', Int.cast_zero, zero_div, mul_zero, sub_zero, abs_zero]
        exact abs_nonneg _
    · have hlt : 399 < 399 + f := by omega
      have hle : 399 + f ≤ 2 * 399 := by omega
      exact le_of_eq (by
        rw [mirrorCoef_of_gt hlt hle, Nat.add_sub_cancel_left, neg_mul, sub_neg_eq_add])
  have h2 : ∑ f ∈ range 602, |-w * Φ (1001 + (400 + f))| =
      ∑ f ∈ range 602, |w * Φ (1001 + (400 + f))| :=
    sum_congr rfl fun f _ ↦ by rw [neg_mul, abs_neg]
  rw [e3]
  exact hL.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2.le) (by norm_num))

/-- **The size of the series of a two-sided row.** For a half row `h` of `400` integers on the
grid `2^-48`, at every `θ`: the trigonometric sum of `mirrorCoef 399 sine h` is at most twice
the sum of the absolute values of the `h f` over `2^48`. -/
theorem abs_trigSum_mirrorCoef_le (sine : Bool) (h : ℕ → ℤ) (θ : ℝ) :
    |trigSum 399 (fun x ↦ (mirrorCoef 399 sine h x : ℝ) / 2 ^ 48) sine θ| ≤
      2 * (∑ f ∈ range 400, |(h f : ℝ)|) / 2 ^ 48 := by
  have h48 : (0 : ℝ) < 2 ^ 48 := by positivity
  have h1 : |trigSum 399 (fun x ↦ (mirrorCoef 399 sine h x : ℝ) / 2 ^ 48) sine θ| ≤
      ∑ q ∈ range (2 * 399 + 1), |(mirrorCoef 399 sine h q : ℝ) / 2 ^ 48| :=
    abs_trigSum_le_sum_abs 399 (fun x ↦ (mirrorCoef 399 sine h x : ℝ) / 2 ^ 48) sine θ
  have h2 : ∑ q ∈ range (2 * 399 + 1), |(mirrorCoef 399 sine h q : ℝ) / 2 ^ 48| =
      (∑ q ∈ range (2 * 399 + 1), |(mirrorCoef 399 sine h q : ℝ)|) / 2 ^ 48 := by
    rw [sum_div]
    exact sum_congr rfl fun q _ ↦ by rw [abs_div, abs_of_pos h48]
  have h3 : ∑ q ∈ range (2 * 399 + 1), |(mirrorCoef 399 sine h q : ℝ)| ≤
      2 * ∑ f ∈ range 400, |(h f : ℝ)| := sum_abs_mirrorCoef_le 399 sine h
  exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right h3 h48.le))

/-! ### The six rows of the table of three packed rows -/

/-- **The two rows of a component of a table from its half row.** For the half row `s` of the
frequencies `0, …, 399` and the kind `σ` of the series of the component (`false` cosine, `true`
sine): the row of the kind `σ` is the two-sided row `mirrorCoef 399 σ s`, and the row of the
other kind is zero. -/
def rowPairCoef (σ : Bool) (s : ℕ → ℤ) (τ : Bool) (x : ℕ) : ℤ :=
  if τ = σ then mirrorCoef 399 τ s x else 0

/-- The entries of the half row of the scaled row of `Z k`, read slot by slot from the integer
of the program. -/
def halfRowSlot (Ω : ℕ) (Z : ℕ → ℤ) (k f : ℕ) : ℤ :=
  zSlot 640 400 f (halfRow (scaledRow Ω (Z k)))

/-- **The coefficient functions of the six rows of `rowTable Ω Z`**: for the component `i`, the
cosine row (`i = 0`) or the sine row (`i = 1, 2`) is the two-sided row of the slots of the half
row of the component, and the other row is zero. -/
def rowTableCoef (Ω : ℕ) (Z : ℕ → ℤ) (i : Fin 3) : Bool → ℕ → ℤ :=
  rowPairCoef (!decide (i = 0)) (halfRowSlot Ω Z i)

/-- A row of a pair vanishes from the slot `799`. -/
theorem rowPairCoef_eq_zero_of_le (σ : Bool) (s : ℕ → ℤ) (τ : Bool) {x : ℕ} (hx : 799 ≤ x) :
    rowPairCoef σ s τ x = 0 := by
  by_cases hτ : τ = σ
  · rw [rowPairCoef, ite_eq_left hτ]
    exact mirrorCoef_eq_zero (show 2 * 399 < x by omega)
  · rw [rowPairCoef, ite_eq_right hτ]

/-- **The rows of a pair are exactly symmetric (cosine row) or antisymmetric (sine row) about
the slot `399`**, for every half row: the reflection hypothesis of the node kernel with the
defect `0`. -/
theorem abs_rowPairCoef_sub_reflect_le (σ : Bool) (s : ℕ → ℤ) (τ : Bool) {x : ℕ}
    (hx : x < 799) :
    |(rowPairCoef σ s τ x : ℝ) - (if τ then -(rowPairCoef σ s τ (798 - x) : ℝ)
      else (rowPairCoef σ s τ (798 - x) : ℝ))| ≤ 0 := by
  by_cases hτ : τ = σ
  · have e1 : rowPairCoef σ s τ x = mirrorCoef 399 τ s x := by
      rw [rowPairCoef, ite_eq_left hτ]
    have e2 : rowPairCoef σ s τ (798 - x) = mirrorCoef 399 τ s (798 - x) := by
      rw [rowPairCoef, ite_eq_left hτ]
    have hr : mirrorCoef 399 τ s (798 - x) =
        cond τ (-mirrorCoef 399 τ s x) (mirrorCoef 399 τ s x) :=
      mirrorCoef_reflect 399 τ s (show x ≤ 2 * 399 by omega)
    rw [e1, e2, hr]
    cases τ
    · exact le_of_eq (by
        rw [Bool.cond_false, ite_eq_right Bool.false_ne_true, sub_self, abs_zero])
    · exact le_of_eq (by
        rw [Bool.cond_true, ite_eq_left (rfl : true = true), Int.cast_neg, neg_neg, sub_self,
          abs_zero])
  · have e1 : rowPairCoef σ s τ x = 0 := by rw [rowPairCoef, ite_eq_right hτ]
    have e2 : rowPairCoef σ s τ (798 - x) = 0 := by rw [rowPairCoef, ite_eq_right hτ]
    exact le_of_eq (by rw [e1, e2, Int.cast_zero, neg_zero, ite_self, sub_self, abs_zero])

/-- Every entry of the rows of a pair is at most a bound of the entries `s f`, `f ≤ 399`, of
the half row. -/
theorem abs_rowPairCoef_le {σ : Bool} {s : ℕ → ℤ} {B : ℤ} (hB : ∀ f ≤ 399, |s f| ≤ B)
    (τ : Bool) (x : ℕ) : |rowPairCoef σ s τ x| ≤ B := by
  by_cases hτ : τ = σ
  · rw [rowPairCoef, ite_eq_left hτ]
    exact abs_mirrorCoef_le hB x
  · rw [rowPairCoef, ite_eq_right hτ, abs_zero]
    exact (abs_nonneg _).trans (hB 0 (Nat.zero_le 399))

/-- Half rows that agree at the frequencies `0, …, 399` have the same pair of rows. -/
theorem rowPairCoef_congr (σ : Bool) {s h : ℕ → ℤ} (hs : ∀ f < 400, s f = h f) (τ : Bool)
    (x : ℕ) : rowPairCoef σ s τ x = rowPairCoef σ h τ x := by
  have hc : mirrorCoef 399 τ s x = mirrorCoef 399 τ h x :=
    mirrorCoef_congr (K := 399) (fun f hf ↦ hs f (by omega)) x
  rw [rowPairCoef, rowPairCoef, hc]

/-- The trigonometric sums of the two rows of a pair add up to the sum of the row of the kind
of the component: the other row is zero. -/
theorem trigSum_rowPairCoef (σ : Bool) (h : ℕ → ℤ) (θ : ℝ) :
    trigSum 399 (fun x ↦ (rowPairCoef σ h false x : ℝ) / 2 ^ 48) false θ +
        trigSum 399 (fun x ↦ (rowPairCoef σ h true x : ℝ) / 2 ^ 48) true θ =
      trigSum 399 (fun x ↦ (mirrorCoef 399 σ h x : ℝ) / 2 ^ 48) σ θ := by
  cases σ
  · have e1 : (fun x ↦ (rowPairCoef false h false x : ℝ) / 2 ^ 48) =
        fun x ↦ (mirrorCoef 399 false h x : ℝ) / 2 ^ 48 :=
      funext fun x ↦ by rw [rowPairCoef, ite_eq_left (rfl : false = false)]
    have e2 : (fun x ↦ (rowPairCoef false h true x : ℝ) / 2 ^ 48) = fun _ ↦ 0 :=
      funext fun x ↦ by
        rw [rowPairCoef, ite_eq_right (by decide : ¬(true = false)), Int.cast_zero, zero_div]
    rw [e1, e2, trigSum_zero, add_zero]
  · have e1 : (fun x ↦ (rowPairCoef true h false x : ℝ) / 2 ^ 48) = fun _ ↦ 0 :=
      funext fun x ↦ by
        rw [rowPairCoef, ite_eq_right (by decide : ¬(false = true)), Int.cast_zero, zero_div]
    have e2 : (fun x ↦ (rowPairCoef true h true x : ℝ) / 2 ^ 48) =
        fun x ↦ (mirrorCoef 399 true h x : ℝ) / 2 ^ 48 :=
      funext fun x ↦ by rw [rowPairCoef, ite_eq_left (rfl : true = true)]
    rw [e1, e2, trigSum_zero, zero_add]

/-- The rows of `rowTable Ω Z` as conditionals: the row of the kind of the component is
`mirrorRow` of its half row, and the row of the other kind is `0`. -/
theorem rowTable_get_eq_ite (Ω : ℕ) (Z : ℕ → ℤ) (i : Fin 3) (τ : Bool) :
    (rowTable Ω Z).get i τ =
      if τ = !decide (i = 0) then mirrorRow τ (halfRow (scaledRow Ω (Z i))) else 0 := by
  rw [rowTable]
  fin_cases i <;> cases τ <;> simp [TableRows.get]

/-- **The distance of the field of the six rows from minus the weighted series**, at every
`θ`: twice the sum of half a unit of the grid `2^-48` for each of the `1002` slots, `w` times
the distance `ε` of the row, the error `484 δ / 2^88` of the weight times the size `s` of the
row, and the dropped tail `capT` in units of `2^-48`. -/
def rowTableErr (w δ ε s : ℝ) (capT : ℕ) : ℝ :=
  2 * (1002 / 2 ^ 49 + w * ε + 484 * δ / 2 ^ 88 * s + capT / 2 ^ 48)

/-- **What the node kernel of the ball asks of a table.** The six rows of `t` are the packed
rows of the coefficient functions `tc i τ'` in `799` slots of width `128`; these fit their
slots, vanish from the slot `799`, are exactly symmetric (cosine rows) or antisymmetric (sine
rows) about the slot `399` and are at most `2^60`; at every `θ` the field `wideTableTrig tc i θ`
of the rows of the component `i` is within `εt` of `ta i θ`, and `ta i` is continuous and at
most `τ` in absolute value. -/
structure WideTableSound (t : TableRows) (tc : Fin 3 → Bool → ℕ → ℤ) (ta : Fin 3 → ℝ → ℝ)
    (εt τ : ℝ) : Prop where
  /-- The six rows are the packed rows of the coefficient functions. -/
  get : ∀ i τ', t.get i τ' = zPack 128 799 (tc i τ')
  /-- The coefficients fit slots of width `128`. -/
  fits : ∀ i τ', ZFits 128 799 (tc i τ')
  /-- The coefficients vanish from the slot `799`. -/
  support : ∀ i τ' x, 799 ≤ x → tc i τ' x = 0
  /-- The rows are exactly symmetric or antisymmetric about the slot `399`. -/
  reflect : ∀ i τ', ∀ x < 799, |(tc i τ' x : ℝ) -
    (if τ' then -(tc i τ' (798 - x) : ℝ) else (tc i τ' (798 - x) : ℝ))| ≤ 0
  /-- The coefficients are at most `2^60` in absolute value. -/
  abs_le : ∀ i τ' x, |tc i τ' x| ≤ 2 ^ 60
  /-- The field of the rows is within `εt` of the exact function. -/
  near : ∀ i θ, |wideTableTrig tc i θ - ta i θ| ≤ εt
  /-- The exact function is at most `τ` in absolute value. -/
  bound : ∀ i θ, |ta i θ| ≤ τ
  /-- The exact function is continuous. -/
  continuous : ∀ i, Continuous (ta i)

/-- **The six table rows of three packed rows are sound, from their entries.** For each
component `k` let `Z k` be the packed row of `2003` integers whose absolute values add up to at
most `B`, whose sizes over the scale `σ = 484 · 2^283` add up to at most `s` and which over `σ`
are within `ε` of a real row `φ k` with the shape of its series on the window `1001`
(symmetric for `k = 0`, antisymmetric for `k = 1, 2`). Let `Ω B ≤ 2^402`, let the weight `Ω` be
within `δ` of `2^88 w / 484` with `w ≥ 0`, and let the test `rowSumsOk` pass with the caps
`capH ≤ 2^60` and `capT`. Then `rowTable Ω Z` has `WideTableSound` with the coefficient
functions `rowTableCoef Ω Z`, the exact function `-(w · series of φ i)` (a cosine series for
`i = 0`, a sine series for `i = 1, 2`), the distance `rowTableErr w δ ε s capT` and the bound
`2 capH / 2^48 + rowTableErr w δ ε s capT`. -/
theorem rowTable_sound_of_entries {Ω capH capT : ℕ} {Z : ℕ → ℤ} {B : ℤ} {φ : Fin 3 → ℕ → ℝ}
    {σ w δ ε s : ℝ}
    (hZ : ∀ k : Fin 3, ∃ z : ℕ → ℤ, Z k = zPack 640 2003 z ∧
      ∑ x ∈ range 2003, |z x| ≤ B ∧ ∑ x ∈ range 2003, |(z x : ℝ) / σ| ≤ s ∧
      ∑ x ∈ range 2003, |(z x : ℝ) / σ - φ k x| ≤ ε)
    (hφ : ∀ k : Fin 3, LaurentShape (decide (k = 0)) 1001 (φ k))
    (hσ : σ = 484 * 2 ^ 283) (hsize : (Ω : ℤ) * B ≤ 2 ^ 402)
    (hΩ : |(Ω : ℝ) - 2 ^ 88 * w / 484| ≤ δ) (hw : 0 ≤ w)
    (hsums : rowSumsOk Ω Z capH capT = true) (hcapH : capH ≤ 2 ^ 60) :
    WideTableSound (rowTable Ω Z) (rowTableCoef Ω Z)
      (fun i θ ↦ -(w * laurentEval (decide (i = 0)) 1001 (φ i) θ))
      (rowTableErr w δ ε s capT) (2 * capH / 2 ^ 48 + rowTableErr w δ ε s capT) := by
  have hcap' : (capH : ℤ) ≤ 2 ^ 60 := by exact_mod_cast hcapH
  -- the half row of every component, and the slots of the program
  have hhalf : ∀ k : Fin 3, ∃ h : ℕ → ℤ, HalfRowNear (halfRow (scaledRow Ω (Z k))) (φ k) w
      (1002 / 2 ^ 49 + w * ε + 484 * δ / 2 ^ 88 * s + capT / 2 ^ 48) capH h := by
    intro k
    obtain ⟨z, hz, hB, hs, hε⟩ := hZ k
    obtain ⟨e, he⟩ := exists_scaledRowNear hz hB hs hε hσ hsize hΩ hw
    obtain ⟨hH, hT⟩ := rowSumsOk_spec hsums k.isLt
    exact ⟨_, he.halfRowNear hH hT⟩
  have hslot : ∀ (k : Fin 3) (h : ℕ → ℤ) (η : ℝ),
      HalfRowNear (halfRow (scaledRow Ω (Z k))) (φ k) w η capH h →
      ∀ τ x, rowTableCoef Ω Z k τ x = rowPairCoef (!decide (k = 0)) h τ x :=
    fun k h _ hh τ x ↦
      rowPairCoef_congr (!decide (k = 0)) (fun f hf ↦ hh.zSlot_eq hcapH hf) τ x
  have habs : ∀ (i : Fin 3) (τ : Bool) (x : ℕ), |rowTableCoef Ω Z i τ x| ≤ 2 ^ 60 := by
    intro i τ x
    obtain ⟨h, hh⟩ := hhalf i
    rw [hslot i h _ hh τ x]
    exact abs_rowPairCoef_le (fun f hf ↦ (hh.abs_le (show f < 400 by omega)).trans hcap') τ x
  -- the two real statements for one component
  have hreal : ∀ (i : Fin 3) (θ : ℝ),
      |wideTableTrig (rowTableCoef Ω Z) i θ -
          -(w * laurentEval (decide (i = 0)) 1001 (φ i) θ)| ≤ rowTableErr w δ ε s capT ∧
        |wideTableTrig (rowTableCoef Ω Z) i θ| ≤ 2 * capH / 2 ^ 48 := by
    intro i θ
    obtain ⟨h, hh⟩ := hhalf i
    have hfun : ∀ τ : Bool, (fun q ↦ (rowTableCoef Ω Z i τ q : ℝ) / 2 ^ 48) =
        fun q ↦ (rowPairCoef (!decide (i = 0)) h τ q : ℝ) / 2 ^ 48 :=
      fun τ ↦ funext fun q ↦ by rw [hslot i h _ hh τ q]
    have hΦ : LaurentShape (!!decide (i = 0)) 1001 (φ i) := by
      rw [Bool.not_not]
      exact hφ i
    have hadd := abs_trigSum_mirrorCoef_add_le (!decide (i = 0)) h hΦ w θ
    rw [Bool.not_not] at hadd
    have hsumR : ∑ f ∈ range 400, |(h f : ℝ)| ≤ capH := by exact_mod_cast hh.sum_le
    rw [sub_neg_eq_add, wideTableTrig, hfun false, hfun true, trigSum_rowPairCoef, rowTableErr]
    constructor
    · exact hadd.trans (mul_le_mul_of_nonneg_left hh.near (by norm_num))
    · exact (abs_trigSum_mirrorCoef_le (!decide (i = 0)) h θ).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsumR (by norm_num))
          (by positivity))
  refine ⟨fun i τ ↦ ?_, fun i τ ↦ ?_, fun i τ x hx ↦ ?_, fun i τ x hx ↦ ?_, habs,
    fun i θ ↦ (hreal i θ).1, fun i θ ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨h, hh⟩ := hhalf i
    rw [rowTable_get_eq_ite]
    by_cases hτ : τ = !decide (i = 0)
    · rw [ite_eq_left hτ, hh.mirrorRow_eq hcapH τ]
      exact zPack_congr fun x _ ↦ by
        rw [hslot i h _ hh τ x, rowPairCoef, ite_eq_left hτ]
    · rw [ite_eq_right hτ]
      exact (zPack_zero 128 799).symm.trans (zPack_congr fun x _ ↦ by
        rw [hslot i h _ hh τ x, rowPairCoef, ite_eq_right hτ])
  · exact zFits_of_abs_le (g := 60) (by norm_num) fun x _ ↦ habs i τ x
  · exact rowPairCoef_eq_zero_of_le (!decide (i = 0)) (halfRowSlot Ω Z i) τ hx
  · exact abs_rowPairCoef_sub_reflect_le (!decide (i = 0)) (halfRowSlot Ω Z i) τ hx
  · have h1 := abs_le.mp (hreal i θ).1
    have h2 := abs_le.mp (hreal i θ).2
    have h3 : |-(w * laurentEval (decide (i = 0)) 1001 (φ i) θ)| ≤
        2 * capH / 2 ^ 48 + rowTableErr w δ ε s capT :=
      abs_le.mpr ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
    exact h3
  · have hc : Continuous fun θ ↦ -(w * laurentEval (decide (i = 0)) 1001 (φ i) θ) :=
      (continuous_const.mul (continuous_laurentEval (decide (i = 0)) 1001 (φ i))).neg
    exact hc

/-- **The six table rows of three packed rows near real rows are sound.** For each component
`k` let `Z k` be a packed row of `2003` slots of width `640` near a real row `φ k` over the
scale `σ = 484 · 2^283`, with the cap `cap` and the distance `ε` (any parities of the occupied
slots), and let `φ k` have the shape of its series on the window `1001`. Let `Ω cap ≤ 2^402`,
let the weight `Ω` be within `δ` of `2^88 w / 484` with `w ≥ 0`, and let the test `rowSumsOk`
pass with the caps `capH ≤ 2^60` and `capT`. Then `rowTable Ω Z` has `WideTableSound` with the
coefficient functions `rowTableCoef Ω Z`, the exact function `-(w · series of φ i)`, the
distance `rowTableErr w δ ε (cap / σ) capT` and the bound
`2 capH / 2^48 + rowTableErr w δ ε (cap / σ) capT`. -/
theorem rowTable_sound {Ω cap capH capT : ℕ} {Z : ℕ → ℤ} {r : Fin 3 → ℕ} {φ : Fin 3 → ℕ → ℝ}
    {σ w δ ε : ℝ}
    (hZ : ∀ k : Fin 3, PackedRowNear 640 2003 σ (r k) cap (Z k) (φ k) ε)
    (hφ : ∀ k : Fin 3, LaurentShape (decide (k = 0)) 1001 (φ k))
    (hσ : σ = 484 * 2 ^ 283) (hsize : (Ω : ℤ) * cap ≤ 2 ^ 402)
    (hΩ : |(Ω : ℝ) - 2 ^ 88 * w / 484| ≤ δ) (hw : 0 ≤ w)
    (hsums : rowSumsOk Ω Z capH capT = true) (hcapH : capH ≤ 2 ^ 60) :
    WideTableSound (rowTable Ω Z) (rowTableCoef Ω Z)
      (fun i θ ↦ -(w * laurentEval (decide (i = 0)) 1001 (φ i) θ))
      (rowTableErr w δ ε (cap / σ) capT)
      (2 * capH / 2 ^ 48 + rowTableErr w δ ε (cap / σ) capT) := by
  have hσ0 : 0 < σ := by
    rw [hσ]
    positivity
  exact rowTable_sound_of_entries (fun k ↦ (hZ k).exists_entries hσ0) hφ hσ hsize hΩ hw hsums
    hcapH

end NavierStokes.Nonuniqueness.Exact.OddBall
