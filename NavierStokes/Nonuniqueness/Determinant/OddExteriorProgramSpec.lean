/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram
public import NavierStokes.Nonuniqueness.Determinant.OddBallTablesSpec
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorChecks

/-!
# The value of the odd exterior program

* The odd literals pass `oddJCheckOf` (`oddJCheck_eq`) and their moments `Ĵ_n`, `1 ≤ n ≤ 601`, are
  within `1` of `2^56 J_n` (`abs_oddJHat_sub_le`, by the integer test of
  `FiniteRank.jRoundTests` along the recursion of `ballTrig`).
* The stored coefficients of `P` are at most `24 · 2^37` (`natAbs_oddPSlot_le`), so every
  combination of the program fits its slots, and the program value is the integer quadratic
  form of the coefficients with the rounded moments (`oddExtValue_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open Shifted (resStageS)
open Shifted.Zero (residualStages)
open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.FiniteRank (exteriorLiterals exteriorLiterals_check ballMoment
  ballTrig jRoundTest jRoundTests jRoundTests_spec ballMoment_of_pos)

/-! ### The odd literals -/

/-- The checks of two rows `P`, `N` of `602` slots of width `66`: `N + P = 2^65` slot by slot and
`P` within `2^56` of `2^64`. -/
def oddJCheckOf (P N : ℕ) : Bool :=
  Nat.blt P (2 ^ (66 * 602)) && Nat.blt N (2 ^ (66 * 602)) &&
  (List.range 602).all fun n ↦
    Nat.beq (slot 66 n N + slot 66 n P) (2 ^ 65) &&
    Nat.ble (2 ^ 64 - 2 ^ 56) (slot 66 n P) && Nat.ble (slot 66 n P) (2 ^ 64 + 2 ^ 56)

/-- A passing odd-moment row check gives complementary slots summing to `2^65` and confines each
positive-row slot to `2^64±2^56`, for all 602 indices. -/
theorem oddJCheckOf_spec {P N : ℕ} (h : oddJCheckOf P N = true) {n : ℕ} (hn : n < 602) :
    slot 66 n N + slot 66 n P = 2 ^ 65 ∧ 2 ^ 64 - 2 ^ 56 ≤ slot 66 n P ∧
      slot 66 n P ≤ 2 ^ 64 + 2 ^ 56 := by
  simp only [oddJCheckOf, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq,
    Nat.ble_eq] at h
  obtain ⟨-, h3⟩ := h
  exact ⟨(h3 n hn).1.1, (h3 n hn).1.2, (h3 n hn).2⟩

/-- The stored positive and negative odd radial-moment rows pass the 602-slot complement, width and
centered-magnitude checks. -/
theorem oddJCheck_eq : oddJCheckOf oddJLiterals.jPos oddJNeg = true := by
  decide +kernel

/-- Every stored odd radial-moment slot has its complementary negative encoding and lies within
`2^56` of bias `2^64`. -/
theorem oddJCheck_spec {n : ℕ} (hn : n < 602) :
    slot 66 n oddJNeg + slot 66 n oddJLiterals.jPos = 2 ^ 65 ∧
      2 ^ 64 - 2 ^ 56 ≤ slot 66 n oddJLiterals.jPos ∧
      slot 66 n oddJLiterals.jPos ≤ 2 ^ 64 + 2 ^ 56 :=
  oddJCheckOf_spec oddJCheck_eq hn

/-- Each of the 602 signed odd radial-moment integers has magnitude at most `2^56`, as decoded from
its checked biased slot. -/
theorem natAbs_oddJHat_le {n : ℕ} (hn : n < 602) : (oddJLiterals.jHat n).natAbs ≤ 2 ^ 56 := by
  obtain ⟨-, h1, h2⟩ := oddJCheck_spec hn
  rw [FiniteRank.ExteriorLiterals.jHat]
  omega

/-- The 601 positive-index odd radial moments pass the exact rounding tests driven by the
doubled-angle recurrence with rational rotation coefficients `-135`, `352` and denominator 377. -/
theorem oddJRoundTests_true : jRoundTests oddJLiterals 601 1 (-135) 352 377 = true := by
  decide +kernel

/-- **The odd moments**: `Ĵ_n` is within `1` of `2^56 J_n` for `1 ≤ n ≤ 601`. -/
theorem abs_oddJHat_sub_le {n : ℕ} (hn : 0 < n) (hn' : n < 602) :
    |(oddJLiterals.jHat n : ℝ) - 2 ^ 56 * ballMoment n| ≤ 1 := by
  have h := jRoundTests_spec oddJLiterals 601 1 (by simpa [ballTrig] using oddJRoundTests_true)
    n hn (by omega)
  simp only [jRoundTest, Nat.ble_eq] at h
  set B := (ballTrig n).2
  set J := oddJLiterals.jHat n
  have hd : (0 : ℝ) < 2 * n * 377 ^ n := by positivity
  have h1 : (J * ((2 * n * 377 ^ n : ℕ) : ℤ) + ((2 ^ 56 : ℕ) : ℤ) * B).natAbs ≤
      2 * n * 377 ^ n := h
  have h' : |(J : ℝ) * (2 * n * 377 ^ n) + 2 ^ 56 * B| ≤ (2 * n * 377 ^ n : ℝ) := by
    have h0 : (((J * ((2 * n * 377 ^ n : ℕ) : ℤ) + ((2 ^ 56 : ℕ) : ℤ) * B).natAbs : ℕ) : ℝ) ≤
        ((2 * n * 377 ^ n : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_natAbs, Int.cast_abs] at h0
    push_cast at h0
    norm_num
    exact h0
  rw [ballMoment_of_pos hn]
  rw [show (J : ℝ) - 2 ^ 56 * (-(B : ℝ) / (2 * n * 377 ^ n)) =
      ((J : ℝ) * (2 * n * 377 ^ n) + 2 ^ 56 * B) / (2 * n * 377 ^ n) by field_simp; ring,
    abs_div, abs_of_pos hd, div_le_one hd]
  exact h'

/-! ### Slots of the rows -/

/-- For radial indices at most 300, each 66-bit radial-matrix slot is exactly the rounded difference
`Ĵ_|m-m′| - Ĵ_(m+m′+1)`, including the extended odd moment range through 601. -/
theorem signedSlot_oddBetaRow {m m' : ℕ} (hm : m ≤ 300) (hm' : m' < 301) :
    signedSlot 66 m' (oddBetaRow m) = oddBetaMatrix m m' := by
  obtain ⟨h1, h2, -, -, -⟩ := exteriorLiterals.check_spec exteriorLiterals_check
  have hs : ∀ i < 301, slot 66 i (slotWindow 66 (300 - m) 301 exteriorLiterals.jSym) =
      slot 66 (Nat.dist m i) exteriorLiterals.jPos := fun i hi ↦ by
    rw [slot_slotWindow hi, h1 _ (by omega),
      show Nat.dist (i + (300 - m)) 300 = Nat.dist m i by simp only [Nat.dist]; omega]
  have hp : ∀ i < 301, slot 66 i (slotWindow 66 (m + 1) 301 oddJNeg) =
      slot 66 (m + i + 1) oddJNeg := fun i hi ↦ by
    rw [slot_slotWindow hi, show i + (m + 1) = m + i + 1 by omega]
  have hd : ∀ i < 301, Nat.dist m i < 601 := fun i hi ↦ by simp only [Nat.dist]; omega
  obtain ⟨hslot, -⟩ := slot_add_of_lt (slotWindow_lt_pow 66 (300 - m) 301 exteriorLiterals.jSym)
    (slotWindow_lt_pow 66 (m + 1) 301 oddJNeg) fun i hi ↦ by
      rw [hs i hi, hp i hi]
      have a := (h2 _ (hd i hi)).2
      have b := (oddJCheck_spec (n := m + i + 1) (by omega)).1
      have : (2 : ℕ) ^ 64 + 2 ^ 56 + 2 ^ 65 < 2 ^ 66 := by norm_num
      omega
  have hc := (oddJCheck_spec (n := m + m' + 1) (by omega)).1
  have e : (slot 66 (m + m' + 1) oddJNeg : ℤ) =
      2 ^ 65 - slot 66 (m + m' + 1) oddJLiterals.jPos := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hc
  rw [signedSlot, oddBetaRow, hslot m' hm', hs m' hm', hp m' hm', oddBetaMatrix,
    FiniteRank.ExteriorLiterals.jHat, FiniteRank.ExteriorLiterals.jHat]
  have : slotBias 66 = 2 ^ 65 := rfl
  rw [this]
  push_cast
  rw [e]
  ring

/-- Every radial moment-matrix coefficient on the 301-mode window has magnitude at most `2^57`, the
sum of two scale-`2^56` moment bounds. -/
theorem natAbs_oddBetaMatrix_le {m m' : ℕ} (hm : m ≤ 300) (hm' : m' < 301) :
    (oddBetaMatrix m m').natAbs ≤ 2 ^ 57 := by
  have a := exteriorLiterals.natAbs_jHat_le exteriorLiterals_check (n := Nat.dist m m')
    (by simp only [Nat.dist]; omega)
  have b := natAbs_oddJHat_le (n := m + m' + 1) (by omega)
  rw [oddBetaMatrix]
  omega

/-- The angular sum-frequency shift is at most two: one for radial/polar components and two for
swirl. -/
theorem oddShiftNat_le (k : ℕ) : oddShiftNat k ≤ 2 := by
  unfold oddShiftNat
  cases Nat.beq k 2 <;> simp

private theorem oddThetaRow_slots (k : ℕ) {l : ℕ} (hl : l < 150) :
    oddThetaRow k l = packSlots 92 150 (fun i ↦ slot 92 (Nat.dist l i) exteriorLiterals.muPos +
      slot 92 (l + i + oddShiftNat k)
        (cond (Nat.beq k 0) exteriorLiterals.muPos exteriorLiterals.muNeg)) ∧
    ∀ i < 150, slot 92 (Nat.dist l i) exteriorLiterals.muPos +
      slot 92 (l + i + oddShiftNat k)
        (cond (Nat.beq k 0) exteriorLiterals.muPos exteriorLiterals.muNeg) < 2 ^ 92 := by
  obtain ⟨-, -, h3, h4, h5⟩ := exteriorLiterals.check_spec exteriorLiterals_check
  have hs : ∀ i < 150, slot 92 i (slotWindow 92 (149 - l) 150 exteriorLiterals.muSym) =
      slot 92 (Nat.dist l i) exteriorLiterals.muPos := fun i hi ↦ by
    rw [slot_slotWindow hi, h3 _ (by omega),
      show Nat.dist (i + (149 - l)) 149 = Nat.dist l i by simp only [Nat.dist]; omega]
  have hδ := oddShiftNat_le k
  have hp : ∀ i < 150, slot 92 i (slotWindow 92 (l + oddShiftNat k) 150
      (cond (Nat.beq k 0) exteriorLiterals.muPos exteriorLiterals.muNeg)) =
      slot 92 (l + i + oddShiftNat k)
        (cond (Nat.beq k 0) exteriorLiterals.muPos exteriorLiterals.muNeg) :=
    fun i hi ↦ by
      rw [slot_slotWindow hi, show i + (l + oddShiftNat k) = l + i + oddShiftNat k by omega]
  have hd : ∀ i < 150, Nat.dist l i < 301 := fun i hi ↦ by simp only [Nat.dist]; omega
  have hb : ∀ e < 301, slot 92 e
      (cond (Nat.beq k 0) exteriorLiterals.muPos exteriorLiterals.muNeg) ≤ 2 ^ 90 + 2 ^ 56 :=
    fun e he ↦ by
      cases Nat.beq k 0
      · have := h4 e he
        have := (h5 e he).1
        simp only [Bool.cond_false]
        omega
      · exact (h5 e he).2
  have hlt : ∀ i < 150, slot 92 (Nat.dist l i) exteriorLiterals.muPos +
      slot 92 (l + i + oddShiftNat k)
        (cond (Nat.beq k 0) exteriorLiterals.muPos exteriorLiterals.muNeg) < 2 ^ 92 :=
    fun i hi ↦ by
      have a := (h5 _ (hd i hi)).2
      have b := hb (l + i + oddShiftNat k) (by omega)
      have : (2 : ℕ) ^ 90 + 2 ^ 56 + (2 ^ 90 + 2 ^ 56) < 2 ^ 92 := by norm_num
      omega
  have he : oddThetaRow k l = packSlots 92 150 (fun i ↦
      slot 92 i (slotWindow 92 (149 - l) 150 exteriorLiterals.muSym) +
      slot 92 i (slotWindow 92 (l + oddShiftNat k) 150
        (cond (Nat.beq k 0) exteriorLiterals.muPos exteriorLiterals.muNeg))) := by
    rw [oddThetaRow, ← packSlots_add, packSlots_slot (slotWindow_lt_pow _ _ _ _),
      packSlots_slot (slotWindow_lt_pow _ _ _ _)]
  refine ⟨?_, hlt⟩
  rw [he]
  exact packSlots_congr fun i hi ↦ by rw [hs i hi, hp i hi]

/-- Each valid angular moment-matrix row fits in 150 slots of width 92, with the component sign and
sum-frequency shift already included. -/
theorem oddThetaRow_lt (k : ℕ) {l : ℕ} (hl : l < 150) : oddThetaRow k l < 2 ^ (92 * 150) := by
  obtain ⟨he, hlt⟩ := oddThetaRow_slots k hl
  rw [he]
  exact packSlots_lt hlt

/-- The 92-bit signed angular row decodes exactly to `μ̂_|l-l′|` plus the component-signed moment at
`l+l′+shift`, for both angular indices below 150. -/
theorem signedSlot_oddThetaRow (k : ℕ) {l l' : ℕ} (hl : l < 150) (hl' : l' < 150) :
    signedSlot 92 l' (oddThetaRow k l) = oddThetaMatrix k l l' := by
  obtain ⟨-, -, -, h4, -⟩ := exteriorLiterals.check_spec exteriorLiterals_check
  obtain ⟨he, hlt⟩ := oddThetaRow_slots k hl
  have hδ := oddShiftNat_le k
  rw [signedSlot, he, slot_packed_eq hlt, ite_eq_left hl', oddThetaMatrix,
    FiniteRank.ExteriorLiterals.muHat, FiniteRank.ExteriorLiterals.muHat]
  have e91 : slotBias 92 = 2 ^ 91 := rfl
  rw [e91]
  push_cast
  unfold oddSignInt
  cases hk : Nat.beq k 0
  · simp only [Bool.cond_false]
    have := h4 (l + l' + oddShiftNat k) (by omega)
    have e : (slot 92 (l + l' + oddShiftNat k) exteriorLiterals.muNeg : ℤ) =
        2 ^ 91 - slot 92 (l + l' + oddShiftNat k) exteriorLiterals.muPos := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast this
    rw [e]
    ring
  · simp only [Bool.cond_true]
    ring

/-- Every angular moment-matrix coefficient on the 150-column window has magnitude at most `2^57`,
independently of the component selector. -/
theorem natAbs_oddThetaMatrix_le (k : ℕ) {l l' : ℕ} (hl : l < 150) (hl' : l' < 150) :
    (oddThetaMatrix k l l').natAbs ≤ 2 ^ 57 := by
  have hδ := oddShiftNat_le k
  have a := exteriorLiterals.natAbs_muHat_le exteriorLiterals_check (e := Nat.dist l l')
    (by simp only [Nat.dist]; omega)
  have b := exteriorLiterals.natAbs_muHat_le exteriorLiterals_check
    (e := l + l' + oddShiftNat k) (by omega)
  have hs : (oddSignInt k).natAbs = 1 := by
    unfold oddSignInt
    cases Nat.beq k 0 <;> rfl
  rw [oddThetaMatrix]
  have := Int.natAbs_add_le (exteriorLiterals.muHat (Nat.dist l l'))
    (oddSignInt k * exteriorLiterals.muHat (l + l' + oddShiftNat k))
  rw [Int.natAbs_mul, hs, one_mul] at this
  omega

private theorem oddThetaRowW_slots (k : ℕ) {l : ℕ} (hl : l < 150) :
    oddThetaRowW k l =
      packSlots 128 150 (fun i ↦ slot 92 i (oddThetaRow k l) + (2 ^ 127 - 2 ^ 91)) ∧
    ∀ i < 150, slot 92 i (oddThetaRow k l) + (2 ^ 127 - 2 ^ 91) < 2 ^ 128 := by
  set T := oddThetaRow k l
  have hT : T < 2 ^ (92 * 150) := oddThetaRow_lt k hl
  have hT' : T < 2 ^ (92 * 2 ^ 8) := hT.trans_le (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hz : ∀ i, 150 ≤ i → i < 2 ^ 8 → slot 92 i T = 0 := fun i hi _ ↦ slot_eq_zero_of_lt hT hi
  have hsp : spread 92 128 8 T = packSlots 128 150 (fun i ↦ slot 92 i T) := by
    conv_lhs => rw [← packSlots_slot hT']
    rw [spread_packSlots (by norm_num) fun i ↦ slot_lt 92 i T,
      packSlots_of_zero (by norm_num) hz]
  have hlt : ∀ i < 150, slot 92 i T + (2 ^ 127 - 2 ^ 91) < 2 ^ 128 := fun i _ ↦ by
    have := slot_lt 92 i T
    have : (2 : ℕ) ^ 92 + (2 ^ 127 - 2 ^ 91) < 2 ^ 128 := by norm_num
    omega
  refine ⟨?_, hlt⟩
  rw [oddThetaRowW, hsp, constSlots_eq (by norm_num), packSlots_add]

/-- Spreading an angular moment row and changing its bias from `2^91` to `2^127` yields a row
fitting in 150 slots of width 128. -/
theorem oddThetaRowW_lt (k : ℕ) {l : ℕ} (hl : l < 150) : oddThetaRowW k l < 2 ^ (128 * 150) := by
  obtain ⟨he, hlt⟩ := oddThetaRowW_slots k hl
  rw [he]
  exact packSlots_lt hlt

/-- The widened 128-bit angular row has exactly the same signed moment-matrix coefficients as its
92-bit source; the added constant row only adjusts the bias. -/
theorem signedSlot_oddThetaRowW (k : ℕ) {l l' : ℕ} (hl : l < 150) (hl' : l' < 150) :
    signedSlot 128 l' (oddThetaRowW k l) = oddThetaMatrix k l l' := by
  obtain ⟨he, hlt⟩ := oddThetaRowW_slots k hl
  rw [← signedSlot_oddThetaRow k hl hl', signedSlot, signedSlot, he, slot_packed_eq hlt,
    ite_eq_left hl']
  have e127 : slotBias 128 = 2 ^ 127 := rfl
  have e91 : slotBias 92 = 2 ^ 91 := rfl
  rw [e127, e91]
  push_cast [show (2 : ℕ) ^ 91 ≤ 2 ^ 127 by norm_num]
  ring

/-! ### The coefficients -/

/-- The field window of a table-source row contains exactly its 150 signed coefficients, with the
original reverse radial storage converted to index `m`. -/
theorem signedSlot_oddCoeffWindow (a : ℕ) {k : ℕ} (hk : k < 3) (m : ℕ) {l : ℕ} (hl : l < 150) :
    signedSlot 128 l (oddCoeffWindow a k m) = oddPSlot residualKernel k m (150 * a + l) := by
  obtain ⟨e1, -⟩ := oddPData_eq hk
  have hn : residualKernel.nrows (4 + k) = 301 := by interval_cases k <;> rfl
  rw [oddCoeffWindow, signedSlot_slotWindow hl, oddPSlot, ResidualKernel.dataRow, hn, ← e1,
    show 301 - 1 - m = 300 - m by omega, Nat.add_comm l]

/-- Every extracted table coefficient window fits in 150 slots of width 128, independently of the
field, component and radial selectors. -/
theorem oddCoeffWindow_lt (a k m : ℕ) : oddCoeffWindow a k m < 2 ^ (128 * 150) :=
  slotWindow_lt_pow _ _ _ _

/-- The stored coefficients of `P` are at most `24 · 2^37`. -/
theorem natAbs_oddPSlot_le {a k m l : ℕ} (ha : a < 25) (hk : k < 3) (hm : m < 301)
    (hl : l < 150) : (oddPSlot residualKernel k m (150 * a + l)).natAbs ≤ 24 * 2 ^ 37 := by
  have hw := sum_abs_oddPSlot_wt ha hk hl
  have hs := sum_resStageS_le ha hk
  have h1 : |(oddPSlot residualKernel k m (150 * a + l) : ℝ)| ≤
      |(oddPSlot residualKernel k m (150 * a + l) : ℝ)| * (2 * m + 1) :=
    le_mul_of_one_le_right (abs_nonneg _) (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)
  have h2 : |(oddPSlot residualKernel k m (150 * a + l) : ℝ)| * (2 * m + 1) ≤
      ∑ m ∈ range 301, |(oddPSlot residualKernel k m (150 * a + l) : ℝ)| * (2 * m + 1) :=
    single_le_sum (f := fun m : ℕ ↦ |(oddPSlot residualKernel k m (150 * a + l) : ℝ)| * (2 * m + 1))
      (fun i _ ↦ mul_nonneg (abs_nonneg _) (by positivity)) (mem_range.mpr hm)
  have h3 : (resStageS residualStages (4 + k) 1 a l : ℝ) ≤
      ∑ l ∈ range 150, (resStageS residualStages (4 + k) 1 a l : ℝ) :=
    single_le_sum (f := fun l : ℕ ↦ (resStageS residualStages (4 + k) 1 a l : ℝ))
      (fun i _ ↦ by positivity) (mem_range.mpr hl)
  have h : |(oddPSlot residualKernel k m (150 * a + l) : ℝ)| ≤ 24 * 2 ^ 37 := by linarith
  have h' : ((oddPSlot residualKernel k m (150 * a + l)).natAbs : ℝ) ≤ ((24 * 2 ^ 37 : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact h
  exact_mod_cast h'

/-! ### The rows of the program -/

/-- For a stored field and valid component/radial index, the left program row is exactly the angular
contraction `C*M̂`; the coefficient bounds guarantee signed 128-bit fit. -/
theorem signedSlot_oddLeftRow {a k : ℕ} (ha : a < 25) (hk : k < 3) {m : ℕ} (hm : m < 301)
    {l' : ℕ} (hl' : l' < 150) :
    signedSlot 128 l' (oddLeftRow a k m) =
      ∑ l ∈ range 150, oddPSlot residualKernel k m (150 * a + l) * oddThetaMatrix k l l' := by
  have hfit : ∀ i < 150, FitsSlot 128 (∑ l ∈ range 150,
      signedSlot 128 l (oddCoeffWindow a k m) * signedSlot 128 i (oddThetaRowW k l)) := by
    intro i hi
    refine fitsSlot_sum_mul (a := 24 * 2 ^ 37) (b := 2 ^ 57) (fun l hl ↦ ?_) (fun l hl ↦ ?_)
      (by norm_num)
    · rw [signedSlot_oddCoeffWindow a hk m hl]
      exact natAbs_oddPSlot_le ha hk hm hl
    · rw [signedSlot_oddThetaRowW k hl hi]
      exact natAbs_oddThetaMatrix_le k hl hi
  rw [oddLeftRow, signedSlot_packedRowCombination_slots (fun l hl ↦ oddThetaRowW_lt k hl) hfit hl']
  exact sum_congr rfl fun l hl ↦ by
    rw [signedSlot_oddCoeffWindow a hk m (mem_range.mp hl),
      signedSlot_oddThetaRowW k (mem_range.mp hl) hl']

/-- For a stored field and radial index at most 300, the right program row is exactly the radial
contraction `Ĵ*C`, with all 301 radial modes included. -/
theorem signedSlot_oddRightRow {a k : ℕ} (ha : a < 25) (hk : k < 3) {m : ℕ} (hm : m ≤ 300)
    {l : ℕ} (hl : l < 150) :
    signedSlot 128 l (oddRightRow a k m) =
      ∑ m' ∈ range 301, oddBetaMatrix m m' * oddPSlot residualKernel k m' (150 * a + l) := by
  have hfit : ∀ i < 150, FitsSlot 128 (∑ m' ∈ range 301,
      signedSlot 66 m' (oddBetaRow m) * signedSlot 128 i (oddCoeffWindow a k m')) := by
    intro i hi
    refine fitsSlot_sum_mul (a := 2 ^ 57) (b := 24 * 2 ^ 37) (fun m' hm' ↦ ?_) (fun m' hm' ↦ ?_)
      (by norm_num)
    · rw [signedSlot_oddBetaRow hm hm']
      exact natAbs_oddBetaMatrix_le hm hm'
    · rw [signedSlot_oddCoeffWindow a hk m' hi]
      exact natAbs_oddPSlot_le ha hk hm' hi
  rw [oddRightRow, signedSlot_packedRowCombination_slots (fun m' _ ↦ oddCoeffWindow_lt a k m')
    hfit hl]
  exact sum_congr rfl fun m' hm' ↦ by
    rw [signedSlot_oddBetaRow hm (mem_range.mp hm'), signedSlot_oddCoeffWindow a hk m' hl]

/-- The natural-number row-dot program cancels both `2^127` biases exactly, giving the ordinary
signed dot product of 150 decoded coefficient pairs. -/
theorem oddRowDot_eq (x y : ℕ) :
    oddRowDot x y = ∑ l ∈ range 150, signedSlot 128 l x * signedSlot 128 l y := by
  have h127 : slotBias 128 = 2 ^ 127 := rfl
  have e : oddRowDot x y = ((∑ l ∈ range 150, slot 128 l x * slot 128 l y : ℕ) : ℤ) +
      150 * 2 ^ 254 - 2 ^ 127 * (((∑ l ∈ range 150, slot 128 l x : ℕ) : ℤ) +
        ((∑ l ∈ range 150, slot 128 l y : ℕ) : ℤ)) := by
    rw [oddRowDot, ← natSum_eq_sum, ← natSum_eq_sum, ← natSum_eq_sum]
    rfl
  rw [e]
  simp only [signedSlot, h127]
  push_cast
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_range,
    nsmul_eq_mul]
  push_cast
  ring

/-- **The value of the odd exterior program**: with `C_{m l}` the stored coefficients of the
field `a` and the component `k` of `P`, the sum `∑_m ∑_{l'} (C M̂)_{m l'} (Ĵ C)_{m l'}`. -/
theorem oddExtValue_eq {a k : ℕ} (ha : a < 25) (hk : k < 3) :
    oddExtValue a k = ∑ m ∈ range 301, ∑ l' ∈ range 150,
      (∑ l ∈ range 150, oddPSlot residualKernel k m (150 * a + l) * oddThetaMatrix k l l') *
      (∑ m' ∈ range 301, oddBetaMatrix m m' * oddPSlot residualKernel k m' (150 * a + l')) := by
  rw [oddExtValue, FiniteRank.intSum_eq]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [oddRowDot_eq]
  refine sum_congr rfl fun l' hl' ↦ ?_
  rw [signedSlot_oddLeftRow ha hk (mem_range.mp hm) (mem_range.mp hl'),
    signedSlot_oddRightRow ha hk (by have := mem_range.mp hm; omega) (mem_range.mp hl')]

end NavierStokes.Nonuniqueness.Determinant
