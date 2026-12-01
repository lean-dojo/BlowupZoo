/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.StageValues
public import CAS.Numerics.TrigFixedPoint

/-!
# The integers of the first stage of the mass rows of a stored odd field

## Motivation

The first stage of the kernel program of the mass rows of a stored odd field
(`Exact/OddFields/StagePrograms.lean`) contracts data rows with natural numbers, for the mass
Gram matrix behind (4.81) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 43-44).
Which signed slots do the data rows `laterRow`, `firstRow`, `stageData` hold, and how far are
the numbers of the terms from the real numbers they stand for?

## The idea

A data row is a natural number of slots of `w` bits. Written as `v + y * 2 ^ w` with
`v < 2 ^ w`, its slot `0` is `v` and its slot `l + 1` is the slot `l` of `y` (`slot_low_add`).
`laterRow w x` is this form with `v` the bias and `y = x / 2 ^ w`, so it is `x` with the signed
slot `0` set to zero. `firstRow w q x` is this form with `v` the slot `0` of `x` and `y` a row
of biases, so it keeps the signed slot `0` of `x` and has zero in the other slots. `stageData`
selects one of the two, or a swirl row.

A word `W` of the literal is `2^63 + s` with `s` within one unit of `2^62` times a cosine or a
sine at the node (`WordsSound`). The number of a radial mode is a word divided by `2^10`. A
division of natural numbers loses at most one unit (`abs_natDiv_sub_le`), and the offset `2^63`
is a multiple of the divisor. So the number minus its offset `2^53`, over `2^62`, is within
`(1 / 2^10 + 1) / 2^62` of the mode over `2^10` (`abs_scaledQuotient_sub_le` with `e = 1`,
`d = 2^10`). The same scalar step, with `e` the sum of the weights and `d = 2^11`, is the one
for the combinations of three words of the polar component.

## Main results

* `slot_low_add` (all `w`, all `v < 2 ^ w`, all `y`, `l`): the slots of `v + y * 2 ^ w`.
* `signedSlot_laterRow` (all `w`, `x`, `l`), `laterRow_lt` (all `w`, all `q > 0`).
* `signedSlot_firstRow` (all `w`, `x`, all `l < q`), `firstRow_lt` (all `w`, `x`, all `q > 0`).
* `stageData_lt`, `signedSlot_stageData`, `natAbs_signedSlot_stageData_le` (all `w`, `M`, all
  rows `rad`, `sw`, all components `c`, all terms): the data row of a term of the first stage
  has 150 slots, its signed slots are those of the rows with the slot `0` or the other slots
  set to zero, and they obey the bound of the rows.
* `abs_natDiv_sub_le` (all natural `x`, `d`): a natural quotient is within one of the real
  quotient. `abs_scaledQuotient_sub_le` (all real numbers): the scalar step of a scaled
  quotient.
* `abs_nodeWord_sub_le` (all `N > 0`, all sound literals, all `a`, `k`): a word minus `2^63` is
  within one unit of `2^62` times the cosine or the sine.
* `natAbs_modeCoef_sub_le` (all literals), `abs_modeCoef_sub_le` (all `N > 0`, all sound
  literals, all `a`, `m`): the number of a radial mode is within `2 / 2^62` of the mode over
  `2^10`.

## Relations

Uses SymLean's slot calculus `slot_add_mul_pow`, `slot_div_two_pow`, `slot_of_lt`,
`slot_packed_eq`, `packSlots_succ_low`, `packSlots_lt`, `slotBias_lt`, `slotBias_succ`
(`CAS/Numerics/PackedSlots.lean`), `biasRow_eq_packSlots`
(`CAS/Numerics/PackedLinearAlgebra.lean`), `natCast_div_mem` (`CAS/Numerics/TrigFixedPoint.lean`)
and level 8's `WordsSound`, `wordModes`, `abs_wordModes_sub_le`
(`Profile/FiniteRank/FactorNodes.lean`). The programs are in
`Exact/OddFields/StagePrograms.lean`. The statements are for `StageCoefs.lean` and
`StageSound.lean` of this folder; `StageSound.lean` reads the slots of the first stage with
`signedSlot_packedRowCombination`. `slot_low_add` and the slots of `laterRow`, `firstRow` are
general facts on packed rows and are candidates for SymLean.

## What stays open

The numbers `lastCoef` (exact at `β = π/2`) and `divergenceCoef` (three words, divided by
`2^11`) are in `StageCoefs.lean`, with the joint statements for `stageCoef` against `stageMode`
and `stageWeight` (`abs_stageCoef_sub_le`, `abs_stageMode_le`, `natAbs_stageCoef_sub_le`). This
module has the interior radial and swirl numbers only (`abs_modeCoef_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound wordModes abs_wordModes_sub_le)

/-! ### A row with a low slot -/

/-- The slots of `v + y * 2 ^ w` for `v < 2 ^ w`: the slot `0` is `v`, and the slot `l + 1` is
the slot `l` of `y`. This is `slot_add_mul_pow` for one low slot, with the low slot read. -/
theorem slot_low_add {w v : ℕ} (hv : v < 2 ^ w) (y l : ℕ) :
    slot w l (v + y * 2 ^ w) = if l = 0 then v else slot w (l - 1) y := by
  have h := slot_add_mul_pow (w := w) (m := 1) (lo := v) (by rwa [Nat.mul_one]) y l
  rw [Nat.mul_one] at h
  rw [h, slot_of_lt hv]
  split_ifs <;> first | rfl | omega

/-! ### The row of the later columns -/

/-- `laterRow w x` is the bias in the slot `0` under the row `x / 2 ^ w`: the lowest `w` bits
of `x` are replaced by the bias. By the division with remainder of `x` by `2 ^ w`. -/
theorem laterRow_eq (w x : ℕ) : laterRow w x = slotBias w + x / 2 ^ w * 2 ^ w := by
  have h := Nat.div_add_mod' x (2 ^ w)
  change x - x % 2 ^ w + slotBias w = _
  omega

/-- The slot `0` of `laterRow w x` is the bias and the other slots are those of `x`, for every
`x` and every slot. By `slot_low_add` and the slots of a quotient by `2 ^ w`. -/
theorem slot_laterRow (w x l : ℕ) :
    slot w l (laterRow w x) = if l = 0 then slotBias w else slot w l x := by
  rw [laterRow_eq, slot_low_add (slotBias_lt w)]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · have h := slot_div_two_pow (w := w) (m := 1) (l - 1) x
    rw [Nat.mul_one, Nat.sub_add_cancel (by omega : 1 ≤ l)] at h
    rw [h]

/-- The slot `0` is cleared and the others stay: the signed slot `0` of `laterRow w x` is zero
and every other signed slot is that of `x`. No bound on `x` or on the slot is needed. By
`slot_laterRow`. -/
theorem signedSlot_laterRow (w x l : ℕ) :
    signedSlot w l (laterRow w x) = if l = 0 then 0 else signedSlot w l x := by
  rw [signedSlot, slot_laterRow]
  split_ifs
  · exact sub_self _
  · rfl

/-- `laterRow w x` has `q` slots if `x` has, for `q > 0`. The quotient `x / 2 ^ w` has `q - 1`
slots and the bias is below `2 ^ w`. -/
theorem laterRow_lt {w q x : ℕ} (hq : 0 < q) (hx : x < 2 ^ (w * q)) :
    laterRow w x < 2 ^ (w * q) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  rw [Nat.mul_succ, pow_add] at hx ⊢
  have hd : x / 2 ^ w + 1 ≤ 2 ^ (w * n) := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr hx
  have hm := Nat.mul_le_mul_right (2 ^ w) hd
  have hb := slotBias_lt w
  rw [laterRow_eq]
  linarith

/-! ### The row of the first column -/

/-- `firstRow w (n + 1) x` is the lowest `w` bits of `x` under `n` slots that hold the bias.
The bias row splits off its lowest slot (`packSlots_succ_low`). -/
theorem firstRow_succ (w n x : ℕ) :
    firstRow w (n + 1) x = x % 2 ^ w + packSlots w n (fun _ ↦ slotBias w) * 2 ^ w := by
  have h : biasRow w (n + 1) = slotBias w + packSlots w n (fun _ ↦ slotBias w) * 2 ^ w := by
    rw [biasRow_eq_packSlots, packSlots_succ_low]
  change x % 2 ^ w + (biasRow w (n + 1) - slotBias w) = _
  rw [h]
  omega

/-- The slot `0` of `firstRow w q x` is that of `x` and the other slots `l < q` hold the bias.
By `slot_low_add` and the slots of a packed row. -/
theorem slot_firstRow {w q x l : ℕ} (hl : l < q) :
    slot w l (firstRow w q x) = if l = 0 then slot w 0 x else slotBias w := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  have hx : slot w 0 x = x % 2 ^ w := by
    rw [slot_eq, Nat.mul_zero, pow_zero, Nat.div_one]
  rw [firstRow_succ, slot_low_add (Nat.mod_lt x (Nat.two_pow_pos w)),
    slot_packed_eq (fun _ _ ↦ slotBias_lt w), hx]
  split_ifs <;> first | rfl | omega

/-- Only the slot `0` stays: the signed slot `0` of `firstRow w q x` is that of `x` and every
other signed slot `l < q` is zero. No bound on `x` is needed. By `slot_firstRow`. -/
theorem signedSlot_firstRow {w q x l : ℕ} (hl : l < q) :
    signedSlot w l (firstRow w q x) = if l = 0 then signedSlot w 0 x else 0 := by
  rw [signedSlot, slot_firstRow hl]
  split_ifs
  · rfl
  · exact sub_self _

/-- `firstRow w q x` has `q` slots, for `q > 0` and every `x`. The lowest `w` bits of `x` are
below `2 ^ w` and the biases above them fill `q - 1` slots. -/
theorem firstRow_lt {w q x : ℕ} (hq : 0 < q) : firstRow w q x < 2 ^ (w * q) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  have hp : packSlots w n (fun _ ↦ slotBias w) + 1 ≤ 2 ^ (w * n) :=
    packSlots_lt fun _ _ ↦ slotBias_lt w
  have hm := Nat.mul_le_mul_right (2 ^ w) hp
  have hb := Nat.mod_lt x (Nat.two_pow_pos w)
  rw [firstRow_succ, Nat.mul_succ, pow_add]
  linarith

/-! ### The data row of a term -/

/-- The number of terms of the first stage: `M` for the swirl, `2 * M` for the radial and the
polar component. The program with `if` in place of `cond`. -/
theorem stageCount_eq (M c : ℕ) : stageCount M c = if c = 2 then M else 2 * M := by
  rw [stageCount, Nat.mul_eq]
  by_cases hc : c = 2
  · rw [ite_eq_left hc, Nat.beq_eq.mpr hc, Bool.cond_true]
  · rw [ite_eq_right hc, Bool.eq_false_iff.mpr (fun h ↦ hc (Nat.beq_eq.mp h)), Bool.cond_false]

/-- The data row of the term `k`: the swirl row for `c = 2`, else `laterRow` of the radial row
`k` for `k < M` and `firstRow` of the radial row `k - M` after that. The program with `if` in
place of `cond`. -/
theorem stageData_eq (w M : ℕ) (rad sw : ℕ → ℕ) (c k : ℕ) :
    stageData w M rad sw c k =
      if c = 2 then sw k
      else if k < M then laterRow w (rad k) else firstRow w 150 (rad (k - M)) := by
  rw [stageData, Nat.sub_eq]
  by_cases hc : c = 2
  · rw [ite_eq_left hc, Nat.beq_eq.mpr hc, Bool.cond_true]
  · rw [ite_eq_right hc, Bool.eq_false_iff.mpr (fun h ↦ hc (Nat.beq_eq.mp h)), Bool.cond_false]
    by_cases hk : k < M
    · rw [ite_eq_left hk, Nat.blt_eq.mpr hk, Bool.cond_true]
    · rw [ite_eq_right hk, Bool.eq_false_iff.mpr (fun h ↦ hk (Nat.blt_eq.mp h)),
        Bool.cond_false]

/-- The data row of a term of the first stage has 150 slots of width `w`, if the radial and
the swirl rows have. By `laterRow_lt` and `firstRow_lt`. -/
theorem stageData_lt {w M : ℕ} {rad sw : ℕ → ℕ}
    (hrad : ∀ m < M, rad m < 2 ^ (w * 150)) (hsw : ∀ m < M, sw m < 2 ^ (w * 150)) {c k : ℕ}
    (hk : k < stageCount M c) : stageData w M rad sw c k < 2 ^ (w * 150) := by
  rw [stageCount_eq] at hk
  rw [stageData_eq]
  by_cases hc : c = 2
  · rw [ite_eq_left hc] at hk ⊢
    exact hsw k hk
  · rw [ite_eq_right hc]
    by_cases hkM : k < M
    · rw [ite_eq_left hkM]
      exact laterRow_lt (by norm_num) (hrad k hkM)
    · rw [ite_eq_right hkM]
      exact firstRow_lt (by norm_num)

/-- **The slots of the data row of the term `k`** of the first stage, for every slot `l < 150`:
the swirl row for `c = 2`; else the radial row `k` with the slot `0` set to zero for `k < M`,
and the slot `0` of the radial row `k - M` with zero in the other slots after that. No bound on
the rows or on `k` is needed. By `signedSlot_laterRow` and `signedSlot_firstRow`. -/
theorem signedSlot_stageData {w M : ℕ} {rad sw : ℕ → ℕ} {c k l : ℕ} (hl : l < 150) :
    signedSlot w l (stageData w M rad sw c k) =
      if c = 2 then signedSlot w l (sw k)
      else if k < M then (if l = 0 then 0 else signedSlot w l (rad k))
      else (if l = 0 then signedSlot w 0 (rad (k - M)) else 0) := by
  rw [stageData_eq]
  by_cases hc : c = 2
  · rw [ite_eq_left hc, ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right hc]
    by_cases hkM : k < M
    · rw [ite_eq_left hkM, ite_eq_left hkM, signedSlot_laterRow]
    · rw [ite_eq_right hkM, ite_eq_right hkM, signedSlot_firstRow hl]

/-- The signed slots of the data row of a term of the first stage are at most `d` in absolute
value, if those of the radial and the swirl rows are. By `signedSlot_stageData`. -/
theorem natAbs_signedSlot_stageData_le {w M d : ℕ} {rad sw : ℕ → ℕ}
    (hradb : ∀ m < M, ∀ l < 150, (signedSlot w l (rad m)).natAbs ≤ d)
    (hswb : ∀ m < M, ∀ l < 150, (signedSlot w l (sw m)).natAbs ≤ d) {c k l : ℕ}
    (hk : k < stageCount M c) (hl : l < 150) :
    (signedSlot w l (stageData w M rad sw c k)).natAbs ≤ d := by
  rw [stageCount_eq] at hk
  rw [signedSlot_stageData hl]
  by_cases hc : c = 2
  · rw [ite_eq_left hc] at hk ⊢
    exact hswb k hk l hl
  · rw [ite_eq_right hc] at hk ⊢
    by_cases hkM : k < M
    · rw [ite_eq_left hkM]
      split_ifs
      · simp
      · exact hradb k hkM l hl
    · rw [ite_eq_right hkM]
      split_ifs
      · exact hradb (k - M) (by omega) 0 (by norm_num)
      · simp

/-! ### Quotients of natural numbers -/

/-- A quotient of natural numbers is within one of the quotient of the real numbers, for all
`x`, `d`: SymLean's `natCast_div_mem` in the absolute form. -/
theorem abs_natDiv_sub_le (x d : ℕ) : |((x / d : ℕ) : ℝ) - (x : ℝ) / d| ≤ 1 := by
  have h := natCast_div_mem x d
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The scalar step behind every number of the first stage: if `X` is within `e` of `O + T`
and `q` is within one of `X / d`, then `(q - O / d) / P` is within `(e / d + 1) / P` of
`T / P / d`. By the triangle inequality. -/
theorem abs_scaledQuotient_sub_le {X O P T e d q : ℝ} (hP : 0 < P) (hd : 0 < d)
    (hX : |X - O - T| ≤ e) (hq : |q - X / d| ≤ 1) :
    |(q - O / d) / P - T / P / d| ≤ (e / d + 1) * (1 / P) := by
  have h : (q - O / d) / P - T / P / d = (q - X / d + (X - O - T) / d) / P := by ring
  have h3 : |(X - O - T) / d| ≤ e / d := by
    rw [abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right hX hd.le
  rw [h, abs_div, abs_of_pos hP, ← div_eq_mul_one_div]
  refine div_le_div_of_nonneg_right ?_ hP.le
  calc |q - X / d + (X - O - T) / d| ≤ |q - X / d| + |(X - O - T) / d| := abs_add_le _ _
    _ ≤ e / d + 1 := by linarith

/-! ### The words -/

/-- A word is below `2^64`: it is a slot of width `64`. -/
theorem nodeWord_lt (N lit a s k : ℕ) : nodeWord N lit a s k < 2 ^ 64 :=
  slot_lt 64 _ lit

/-- A word minus its offset `2^63` is the signed slot of the literal at the reduced index
`k a mod 4N`. By the definition of a signed slot of width `64`, whose bias is `2^63`. -/
theorem nodeWord_sub (N lit a s k : ℕ) :
    ((nodeWord N lit a s k : ℤ) - 2 ^ 63 : ℝ) =
      (signedSlot 64 (2 * (k * a % (4 * N)) + s) lit : ℝ) := by
  rw [signedSlot, slotBias_succ 63, nodeWord]
  push_cast
  ring

/-- A word is within one unit of `2^62` times the mode: the word of the cosine (`s = 0`) and
of the sine (`s = 1`) of `k a π/(2N)`, minus `2^63`, for every `N > 0`, every sound literal and
all `a`, `k`. It is level 8's `abs_wordModes_sub_le` times `2^62`: the word minus `2^63` is
`2^62` times the word mode. -/
theorem abs_nodeWord_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a k : ℕ) :
    |((nodeWord N lit a 0 k : ℤ) - 2 ^ 63 : ℝ) -
        2 ^ 62 * Real.cos ((k : ℝ) * (a * Real.pi / (2 * N)))| ≤ 1 ∧
      |((nodeWord N lit a 1 k : ℤ) - 2 ^ 63 : ℝ) -
        2 ^ 62 * Real.sin ((k : ℝ) * (a * Real.pi / (2 * N)))| ≤ 1 := by
  have key : ∀ i : Fin 2, |((nodeWord N lit a i k : ℤ) - 2 ^ 63 : ℝ) -
      2 ^ 62 * PDE.Analysis.trigMode i ((k : ℝ) * (a * Real.pi / (2 * N)))| ≤ 1 := fun i ↦ by
    have h := abs_wordModes_sub_le hN hlit a i k
    have h62 : (0 : ℝ) < 2 ^ 62 := by positivity
    rw [wordModes, ← nodeWord_sub] at h
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ((nodeWord N lit a i k : ℤ) - 2 ^ 63 : ℝ) := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = PDE.Analysis.trigMode i ((k : ℝ) * (a * Real.pi / (2 * N))) :=
      ⟨_, rfl⟩
    rw [← hW, ← ht] at h ⊢
    have e : W - 2 ^ 62 * t = -(2 ^ 62 * (t - W / 2 ^ 62)) := by
      rw [mul_sub, mul_div_cancel₀ W h62.ne']
      ring
    rw [e, abs_neg, abs_mul, abs_of_pos h62]
    calc (2 : ℝ) ^ 62 * |t - W / 2 ^ 62| ≤ 2 ^ 62 * (1 / 2 ^ 62) :=
          mul_le_mul_of_nonneg_left h h62.le
      _ = 1 := mul_one_div_cancel h62.ne'
  have h0 := key 0
  have h1 := key 1
  simp only [Fin.val_zero, PDE.Analysis.trigMode_zero] at h0
  simp only [Fin.val_one, PDE.Analysis.trigMode_one] at h1
  exact ⟨h0, h1⟩

/-- A word `W` divided by `2^10`: if `W - 2^63` is within one unit of `2^62 t`, then the
quotient minus `2^53`, over `2^62`, is within `2 / 2^62` of `t / 2^10`. By
`abs_scaledQuotient_sub_le` with `e = 1` and `d = 2^10`, and `abs_natDiv_sub_le`. -/
private theorem abs_wordDiv_sub_le {W : ℕ} {t : ℝ} (hW : |(W : ℝ) - 2 ^ 63 - 2 ^ 62 * t| ≤ 1) :
    |(((W / 2 ^ 10 : ℕ) : ℤ) - 2 ^ 53 : ℝ) / 2 ^ 62 - t / 2 ^ 10| ≤ 2 * (1 / 2 ^ 62) := by
  have hq := abs_natDiv_sub_le W (2 ^ 10)
  -- The divisor `((2 ^ 10 : ℕ) : ℝ)` becomes `2 ^ 10`; `simp only` keeps the power unevaluated.
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hq
  have h := abs_scaledQuotient_sub_le (P := 2 ^ 62) (by positivity) (by positivity) hW hq
  rw [mul_div_cancel_left₀ t (by positivity)] at h
  have e : (2 : ℝ) ^ 63 / 2 ^ 10 = 2 ^ 53 := by norm_num
  rw [e] at h
  rw [Int.cast_natCast]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  norm_num

/-! ### The numbers of the radial modes -/

/-- The number of a radial mode is the word of its cosine (first column) or sine (later
columns), divided by `2^10`. The program with the two words under one name. -/
theorem modeCoef_eq (N lit a : ℕ) (first : Bool) (m : ℕ) :
    modeCoef N lit a first m =
      nodeWord N lit a (cond first 0 1) (cond first (2 * m + 1) (2 * m + 2)) / 2 ^ 10 := by
  cases first <;> rfl

/-- The number of a radial mode is within `2^53` of its offset `2^53`, for every literal: a
word is below `2^64`. -/
theorem natAbs_modeCoef_sub_le (N lit a : ℕ) (first : Bool) (m : ℕ) :
    ((modeCoef N lit a first m : ℤ) - ((2 ^ 53 : ℕ) : ℤ)).natAbs ≤ 2 ^ 53 := by
  have h := nodeWord_lt N lit a (cond first 0 1) (cond first (2 * m + 1) (2 * m + 2))
  rw [modeCoef_eq]
  omega

/-- **The number of a radial mode** minus its offset `2^53`, over `2^62`, is within `2 / 2^62`
of the mode over `2^10` at the node `a π/(2N)`: `cos((2m+1)β)` for the first column and
`sin((2m+2)β)` for the later ones, for every `N > 0`, every sound literal and all `a`, `m`.
By `abs_nodeWord_sub_le` and `abs_wordDiv_sub_le`. -/
theorem abs_modeCoef_sub_le {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a m : ℕ) :
    |((modeCoef N lit a true m : ℤ) - 2 ^ 53 : ℝ) / 2 ^ 62 -
        Real.cos ((2 * (m : ℝ) + 1) * (a * Real.pi / (2 * N))) / 2 ^ 10| ≤ 2 * (1 / 2 ^ 62) ∧
      |((modeCoef N lit a false m : ℤ) - 2 ^ 53 : ℝ) / 2 ^ 62 -
        Real.sin ((2 * (m : ℝ) + 2) * (a * Real.pi / (2 * N))) / 2 ^ 10| ≤ 2 * (1 / 2 ^ 62) := by
  have h1 := (abs_nodeWord_sub_le hN hlit a (2 * m + 1)).1
  have h2 := (abs_nodeWord_sub_le hN hlit a (2 * m + 2)).2
  simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    at h1 h2
  exact ⟨abs_wordDiv_sub_le h1, abs_wordDiv_sub_le h2⟩

end NavierStokes.Nonuniqueness.Exact.OddFields
