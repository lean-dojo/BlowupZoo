/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateTableData
public import CAS.Numerics.PackedLinearAlgebra
public import CAS.Numerics.PackedSpreadSteps
public import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# The exterior energy of the intermediate table as a natural-number program

For the field `j` and the component `k` with integer coefficients `C_{m l}` (`m ≤ 300`, `l < 150`)
the program computes

`∑_m ∑_{l'} (∑_l C_{m l} M̂(l, l')) (∑_{m'} Ĵ(m, m') C_{m' l'})`

with `M̂(l, l') = μ̂_{|l - l'|} ± μ̂_{l + l' + δ}` and `Ĵ(m, m') = Ĵ_{|m - m'|} + Ĵ_{m + m'}` read
from five packed literals (`ExteriorLiterals`): the rows of `M̂` and `Ĵ` are sums of two windows of
the literals, the rows `C M̂` and `Ĵ C` are packed row combinations, and the row products are
natural sums (`extValue`). `extValue_eq` gives the value as the integer sum, when the literals
pass `ExteriorLiterals.check`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics Finset

/-! ### Windows of packed numbers -/

/-- The `q` slots of width `w` of `x` from the slot `o` on. -/
def slotWindow (w q o x : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul w o)) (slotMask (w * q))

/-- A bitwise slot window equals division by its starting power of two followed by reduction to its
width. -/
theorem slotWindow_eq (w q o x : ℕ) : slotWindow w q o x = x / 2 ^ (w * o) % 2 ^ (w * q) := by
  change (x >>> (w * o)) &&& slotMask (w * q) = _
  rw [slotMask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

/-- A window of `q` slots fits below the corresponding row base. -/
theorem slotWindow_lt (w q o x : ℕ) : slotWindow w q o x < 2 ^ (w * q) := by
  rw [slotWindow_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- An in-range window slot is the slot at the translated index in the original packed row. -/
theorem slot_slotWindow {w q o i : ℕ} (hi : i < q) (x : ℕ) :
    slot w i (slotWindow w q o x) = slot w (i + o) x := by
  rw [slotWindow_eq, slot_mod_two_pow hi, slot_div_two_pow]

/-! ### The literals -/

/-- The five packed literals of the program: `jSym` and `jPos` with slots `Ĵ_{|d - 300|} + 2^64`
and `Ĵ_n + 2^64` of width `66`, `muSym`, `muPos`, `muNeg` with slots `μ̂_{|d - 149|} + 2^90`,
`μ̂_e + 2^90` and `2^90 - μ̂_e` of width `92`. -/
structure ExteriorLiterals where
  /-- The slots `Ĵ_{|d - 300|} + 2^64` of width `66`. -/
  jSym : ℕ
  /-- The slots `Ĵ_n + 2^64` of width `66`. -/
  jPos : ℕ
  /-- The slots `μ̂_{|d - 149|} + 2^90` of width `92`. -/
  muSym : ℕ
  /-- The slots `μ̂_e + 2^90` of width `92`. -/
  muPos : ℕ
  /-- The slots `2^90 - μ̂_e` of width `92`. -/
  muNeg : ℕ

namespace ExteriorLiterals

variable (L : ExteriorLiterals)

/-- `Ĵ_n`. -/
def jHat (n : ℕ) : ℤ := (slot 66 n L.jPos : ℤ) - 2 ^ 64

/-- `μ̂_e`. -/
def muHat (e : ℕ) : ℤ := (slot 92 e L.muPos : ℤ) - 2 ^ 90

/-- The checks of the literals, by natural arithmetic. -/
def check : Bool :=
  Nat.blt L.jSym (2 ^ (66 * 601)) && Nat.blt L.jPos (2 ^ (66 * 601)) &&
  Nat.blt L.muSym (2 ^ (92 * 299)) && Nat.blt L.muPos (2 ^ (92 * 301)) &&
  Nat.blt L.muNeg (2 ^ (92 * 301)) &&
  (List.range 601).all (fun d ↦
    Nat.beq (slot 66 d L.jSym) (slot 66 (Nat.dist d 300) L.jPos) &&
    Nat.ble (2 ^ 64 - 2 ^ 56) (slot 66 d L.jPos) && Nat.ble (slot 66 d L.jPos) (2 ^ 64 + 2 ^ 56)) &&
  (List.range 299).all (fun d ↦ Nat.beq (slot 92 d L.muSym) (slot 92 (Nat.dist d 149) L.muPos)) &&
  (List.range 301).all (fun e ↦
    Nat.beq (slot 92 e L.muNeg + slot 92 e L.muPos) (2 ^ 91) &&
    Nat.ble (2 ^ 90 - 2 ^ 56) (slot 92 e L.muPos) && Nat.ble (slot 92 e L.muPos) (2 ^ 90 + 2 ^ 56))

/-- Passing the exterior literal check gives all β/θ symmetry identities, complementary θ encodings
and the stated bias-centered magnitude bounds. -/
theorem check_spec (h : L.check = true) :
    (∀ d < 601, slot 66 d L.jSym = slot 66 (Nat.dist d 300) L.jPos) ∧
    (∀ n < 601, 2 ^ 64 - 2 ^ 56 ≤ slot 66 n L.jPos ∧ slot 66 n L.jPos ≤ 2 ^ 64 + 2 ^ 56) ∧
    (∀ d < 299, slot 92 d L.muSym = slot 92 (Nat.dist d 149) L.muPos) ∧
    (∀ e < 301, slot 92 e L.muNeg + slot 92 e L.muPos = 2 ^ 91) ∧
    (∀ e < 301, 2 ^ 90 - 2 ^ 56 ≤ slot 92 e L.muPos ∧ slot 92 e L.muPos ≤ 2 ^ 90 + 2 ^ 56) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.beq_eq,
    Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hj⟩, hm⟩, hn⟩ := h
  exact ⟨fun d hd ↦ (hj d hd).1.1, fun n hn' ↦ ⟨(hj n hn').1.2, (hj n hn').2⟩,
    fun d hd ↦ hm d hd, fun e he ↦ (hn e he).1.1, fun e he ↦ ⟨(hn e he).1.2, (hn e he).2⟩⟩

/-- A passing exterior literal check bounds every stored β moment numerator by `2^56` in
magnitude. -/
theorem natAbs_jHat_le (h : L.check = true) {n : ℕ} (hn : n < 601) :
    (L.jHat n).natAbs ≤ 2 ^ 56 := by
  obtain ⟨h1, h2⟩ := (L.check_spec h).2.1 n hn
  rw [jHat]
  omega

/-- A passing exterior literal check bounds every stored θ moment numerator by `2^56` in
magnitude. -/
theorem natAbs_muHat_le (h : L.check = true) {e : ℕ} (he : e < 301) :
    (L.muHat e).natAbs ≤ 2 ^ 56 := by
  obtain ⟨h1, h2⟩ := (L.check_spec h).2.2.2.2 e he
  rw [muHat]
  omega

end ExteriorLiterals

/-! ### The program -/

/-- The window of the field `j` in the row `m` of the component `k`: `150` slots of width `25`. -/
def coeffWindow (j : Fin 19) (k : Fin 3) (m : ℕ) : ℕ :=
  slotWindow 25 150 (150 * j.val) (intermediateTableRow k m)

/-- The sign `±1` of the sum term of the `θ` moments of the component `k`. -/
def thetaSignInt (k : Fin 3) : ℤ := cond (Nat.beq k.val 0) 1 (-1)

/-- The shift `δ` of the sum term of the `θ` moments of the component `k`. -/
def thetaShiftNat (k : Fin 3) : ℕ := cond (Nat.beq k.val 2) 1 0

/-- The `θ` matrix `M̂(l, l') = μ̂_{|l - l'|} ± μ̂_{l + l' + δ}` of the component `k`. -/
def thetaMatrix (L : ExteriorLiterals) (k : Fin 3) (l l' : ℕ) : ℤ :=
  L.muHat (Nat.dist l l') + thetaSignInt k * L.muHat (l + l' + thetaShiftNat k)

/-- The `β` matrix `Ĵ(m, m') = Ĵ_{|m - m'|} + Ĵ_{m + m'}`. -/
def betaMatrix (L : ExteriorLiterals) (m m' : ℕ) : ℤ :=
  L.jHat (Nat.dist m m') + L.jHat (m + m')

namespace ExteriorLiterals

variable (L : ExteriorLiterals)

/-- The row `Ĵ(m, ·)` with the slots `Ĵ(m, m') + 2^65` of width `66`. -/
def betaRow (m : ℕ) : ℕ := slotWindow 66 301 (300 - m) L.jSym + slotWindow 66 301 m L.jPos

/-- The row `M̂(l, ·)` of the component `k` with the slots `M̂(l, l') + 2^91` of width `92`. -/
def thetaRow (k : Fin 3) (l : ℕ) : ℕ :=
  slotWindow 92 150 (149 - l) L.muSym +
    slotWindow 92 150 (l + thetaShiftNat k) (cond (Nat.beq k.val 0) L.muPos L.muNeg)

/-- The row `m` of the coefficients in the slots of width `95`, biased by `2^94`. -/
def coeffRow (j : Fin 19) (k : Fin 3) (m : ℕ) : ℕ :=
  spread 25 95 8 (coeffWindow j k m) + constSlots 95 150 (2 ^ 94 - 2 ^ 24)

/-- The row `m` of `C M̂`. -/
def leftRow (j : Fin 19) (k : Fin 3) (m : ℕ) : ℕ :=
  packedRowCombination 92 150 150 (slotBias 25) (fun l ↦ slot 25 l (coeffWindow j k m))
    (L.thetaRow k)

/-- The row `m` of `Ĵ C`. -/
def rightRow (j : Fin 19) (k : Fin 3) (m : ℕ) : ℕ :=
  packedRowCombination 95 150 301 (slotBias 66) (fun m' ↦ slot 66 m' (L.betaRow m))
    (coeffRow j k)

end ExteriorLiterals

/-! ### The value of the program -/

/-- The sum of two windows is packed slot by slot when no slot sum overflows. -/
private theorem slot_add_of_lt {w q x y : ℕ} (hx : x < 2 ^ (w * q)) (hy : y < 2 ^ (w * q))
    (h : ∀ i < q, slot w i x + slot w i y < 2 ^ w) :
    x + y = packSlots w q (fun i ↦ slot w i x + slot w i y) ∧
      ∀ i < q, slot w i (x + y) = slot w i x + slot w i y := by
  have e : x + y = packSlots w q (fun i ↦ slot w i x + slot w i y) := by
    rw [← packSlots_add, packSlots_slot hx, packSlots_slot hy]
  refine ⟨e, fun i hi ↦ ?_⟩
  rw [e, slot_packed_eq h, ite_eq_left hi]

namespace ExteriorLiterals

variable (L : ExteriorLiterals)

/-- The field coefficient window decodes to the corresponding 25-bit slot of the 19-field
intermediate table. -/
theorem signedSlot_coeffWindow (j : Fin 19) (k : Fin 3) (m : ℕ) {l : ℕ} (hl : l < 150) :
    signedSlot 25 l (coeffWindow j k m) =
      signedSlot 25 (150 * j.val + l) (intermediateTableRow k m) := by
  rw [signedSlot, signedSlot, coeffWindow, slot_slotWindow hl, Nat.add_comm]

/-- A checked packed β row decodes exactly to the exterior β moment matrix on its 301 active
columns. -/
theorem signedSlot_betaRow (h : L.check = true) {m m' : ℕ} (hm : m ≤ 300) (hm' : m' < 301) :
    signedSlot 66 m' (L.betaRow m) = betaMatrix L m m' := by
  obtain ⟨h1, h2, -, -, -⟩ := L.check_spec h
  have hs : ∀ i < 301, slot 66 i (slotWindow 66 301 (300 - m) L.jSym) =
      slot 66 (Nat.dist m i) L.jPos := fun i hi ↦ by
    rw [slot_slotWindow hi, h1 _ (by omega),
      show Nat.dist (i + (300 - m)) 300 = Nat.dist m i by simp only [Nat.dist]; omega]
  have hp : ∀ i < 301, slot 66 i (slotWindow 66 301 m L.jPos) = slot 66 (m + i) L.jPos :=
    fun i hi ↦ by rw [slot_slotWindow hi, Nat.add_comm]
  have hd : ∀ i < 301, Nat.dist m i < 601 := fun i hi ↦ by simp only [Nat.dist]; omega
  obtain ⟨-, hslot⟩ := slot_add_of_lt (slotWindow_lt 66 301 (300 - m) L.jSym)
    (slotWindow_lt 66 301 m L.jPos) fun i hi ↦ by
      rw [hs i hi, hp i hi]
      have a := (h2 _ (hd i hi)).2
      have b := (h2 (m + i) (by omega)).2
      have : (2 : ℕ) ^ 64 + 2 ^ 56 + (2 ^ 64 + 2 ^ 56) < 2 ^ 66 := by norm_num
      omega
  rw [signedSlot, betaRow, hslot m' hm', hs m' hm', hp m' hm', betaMatrix, jHat, jHat]
  have : slotBias 66 = 2 ^ 65 := rfl
  rw [this]
  push_cast
  ring

/-- Every exterior β moment matrix entry has magnitude at most `2^57` when the literals pass their
check. -/
theorem natAbs_betaMatrix_le (h : L.check = true) {m m' : ℕ} (hm : m ≤ 300) (hm' : m' < 301) :
    (betaMatrix L m m').natAbs ≤ 2 ^ 57 := by
  have a := L.natAbs_jHat_le h (n := Nat.dist m m') (by simp only [Nat.dist]; omega)
  have b := L.natAbs_jHat_le h (n := m + m') (by omega)
  rw [betaMatrix]
  omega

private theorem thetaRow_slots (h : L.check = true) (k : Fin 3) {l : ℕ} (hl : l < 150) :
    L.thetaRow k l = packSlots 92 150 (fun i ↦ slot 92 (Nat.dist l i) L.muPos +
      slot 92 (l + i + thetaShiftNat k) (cond (Nat.beq k.val 0) L.muPos L.muNeg)) ∧
    ∀ i < 150, slot 92 (Nat.dist l i) L.muPos +
      slot 92 (l + i + thetaShiftNat k) (cond (Nat.beq k.val 0) L.muPos L.muNeg) < 2 ^ 92 := by
  obtain ⟨-, -, h3, h4, h5⟩ := L.check_spec h
  have hs : ∀ i < 150, slot 92 i (slotWindow 92 150 (149 - l) L.muSym) =
      slot 92 (Nat.dist l i) L.muPos := fun i hi ↦ by
    rw [slot_slotWindow hi, h3 _ (by omega),
      show Nat.dist (i + (149 - l)) 149 = Nat.dist l i by simp only [Nat.dist]; omega]
  have hδ : thetaShiftNat k ≤ 1 := by
    unfold thetaShiftNat
    cases Nat.beq k.val 2 <;> simp
  have hp : ∀ i < 150, slot 92 i (slotWindow 92 150 (l + thetaShiftNat k)
      (cond (Nat.beq k.val 0) L.muPos L.muNeg)) =
      slot 92 (l + i + thetaShiftNat k) (cond (Nat.beq k.val 0) L.muPos L.muNeg) :=
    fun i hi ↦ by
      rw [slot_slotWindow hi, show i + (l + thetaShiftNat k) = l + i + thetaShiftNat k by omega]
  have hd : ∀ i < 150, Nat.dist l i < 301 := fun i hi ↦ by simp only [Nat.dist]; omega
  have hb : ∀ e < 301, slot 92 e (cond (Nat.beq k.val 0) L.muPos L.muNeg) ≤ 2 ^ 90 + 2 ^ 56 :=
    fun e he ↦ by
      cases Nat.beq k.val 0
      · have := h4 e he
        have := (h5 e he).1
        simp only [Bool.cond_false]
        omega
      · exact (h5 e he).2
  have hlt : ∀ i < 150, slot 92 (Nat.dist l i) L.muPos +
      slot 92 (l + i + thetaShiftNat k) (cond (Nat.beq k.val 0) L.muPos L.muNeg) < 2 ^ 92 :=
    fun i hi ↦ by
      have a := (h5 _ (hd i hi)).2
      have b := hb (l + i + thetaShiftNat k) (by omega)
      have : (2 : ℕ) ^ 90 + 2 ^ 56 + (2 ^ 90 + 2 ^ 56) < 2 ^ 92 := by norm_num
      omega
  obtain ⟨he, -⟩ := slot_add_of_lt (slotWindow_lt 92 150 (149 - l) L.muSym)
    (slotWindow_lt 92 150 (l + thetaShiftNat k) _) fun i hi ↦ by
      rw [hs i hi, hp i hi]
      exact hlt i hi
  refine ⟨?_, hlt⟩
  rw [thetaRow, he]
  exact packSlots_congr fun i hi ↦ by rw [hs i hi, hp i hi]

/-- Every checked θ moment row fits 150 slots of width 92. -/
theorem thetaRow_lt (h : L.check = true) (k : Fin 3) {l : ℕ} (hl : l < 150) :
    L.thetaRow k l < 2 ^ (92 * 150) := by
  obtain ⟨he, hlt⟩ := L.thetaRow_slots h k hl
  rw [he]
  exact packSlots_lt hlt

/-- Each checked θ row decodes exactly to the component-specific exterior θ moment matrix. -/
theorem signedSlot_thetaRow (h : L.check = true) (k : Fin 3) {l l' : ℕ} (hl : l < 150)
    (hl' : l' < 150) : signedSlot 92 l' (L.thetaRow k l) = thetaMatrix L k l l' := by
  obtain ⟨-, -, -, h4, -⟩ := L.check_spec h
  obtain ⟨he, hlt⟩ := L.thetaRow_slots h k hl
  have hδ : thetaShiftNat k ≤ 1 := by
    unfold thetaShiftNat
    cases Nat.beq k.val 2 <;> simp
  rw [signedSlot, he, slot_packed_eq hlt, ite_eq_left hl', thetaMatrix, muHat, muHat]
  have e91 : slotBias 92 = 2 ^ 91 := rfl
  rw [e91]
  push_cast
  unfold thetaSignInt
  cases hk : Nat.beq k.val 0
  · simp only [Bool.cond_false]
    have := h4 (l + l' + thetaShiftNat k) (by omega)
    have e : (slot 92 (l + l' + thetaShiftNat k) L.muNeg : ℤ) =
        2 ^ 91 - slot 92 (l + l' + thetaShiftNat k) L.muPos := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast this
    rw [e]
    ring
  · simp only [Bool.cond_true]
    ring

/-- Every component-specific exterior θ moment matrix entry has magnitude at most `2^57`. -/
theorem natAbs_thetaMatrix_le (h : L.check = true) (k : Fin 3) {l l' : ℕ} (hl : l < 150)
    (hl' : l' < 150) : (thetaMatrix L k l l').natAbs ≤ 2 ^ 57 := by
  have hδ : thetaShiftNat k ≤ 1 := by
    unfold thetaShiftNat
    cases Nat.beq k.val 2 <;> simp
  have a := L.natAbs_muHat_le h (e := Nat.dist l l') (by simp only [Nat.dist]; omega)
  have b := L.natAbs_muHat_le h (e := l + l' + thetaShiftNat k) (by omega)
  have hs : (thetaSignInt k).natAbs = 1 := by
    unfold thetaSignInt
    cases Nat.beq k.val 0 <;> rfl
  rw [thetaMatrix]
  have := Int.natAbs_add_le (L.muHat (Nat.dist l l'))
    (thetaSignInt k * L.muHat (l + l' + thetaShiftNat k))
  rw [Int.natAbs_mul, hs, one_mul] at this
  omega

end ExteriorLiterals

/-- A sum of integers by recursion with `Int.add`. -/
def intSum : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => Int.add (intSum n f) (f n)

/-- The recursive integer sum equals the finite sum over its initial interval. -/
theorem intSum_eq (n : ℕ) (f : ℕ → ℤ) : intSum n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

/-- `∑_l (a_l - 2^91)(b_l - 2^94)` over the slots of two rows, by natural sums. -/
def rowDot (a b : ℕ) : ℤ :=
  Int.sub (Int.ofNat (Nat.add (natSum 150 fun l ↦ Nat.mul (slot 92 l a) (slot 95 l b))
      (Nat.mul 150 (2 ^ 185))))
    (Int.ofNat (Nat.add (Nat.mul (2 ^ 94) (natSum 150 fun l ↦ slot 92 l a))
      (Nat.mul (2 ^ 91) (natSum 150 fun l ↦ slot 95 l b))))

/-- The row dot-product program pairs 150 signed slots of widths 92 and 95. -/
theorem rowDot_eq (a b : ℕ) :
    rowDot a b = ∑ l ∈ range 150, signedSlot 92 l a * signedSlot 95 l b := by
  have h91 : slotBias 92 = 2 ^ 91 := rfl
  have h94 : slotBias 95 = 2 ^ 94 := rfl
  have e : rowDot a b = ((∑ l ∈ range 150, slot 92 l a * slot 95 l b : ℕ) : ℤ) +
      150 * 2 ^ 185 - (2 ^ 94 * ((∑ l ∈ range 150, slot 92 l a : ℕ) : ℤ) +
        2 ^ 91 * ((∑ l ∈ range 150, slot 95 l b : ℕ) : ℤ)) := by
    rw [rowDot, ← natSum_eq_sum, ← natSum_eq_sum, ← natSum_eq_sum]
    rfl
  rw [e]
  simp only [signedSlot, h91, h94]
  push_cast
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_range,
    nsmul_eq_mul]
  push_cast
  ring

/-- **The exterior program** of the field `j` and the component `k`. -/
def extValue (L : ExteriorLiterals) (j : Fin 19) (k : Fin 3) : ℤ :=
  intSum 301 fun m ↦ rowDot (L.leftRow j k m) (L.rightRow j k m)

namespace ExteriorLiterals

variable (L : ExteriorLiterals)

private theorem coeffRow_slots (j : Fin 19) (k : Fin 3) (m : ℕ) :
    coeffRow j k m =
      packSlots 95 150 (fun i ↦ slot 25 i (coeffWindow j k m) + (2 ^ 94 - 2 ^ 24)) ∧
    ∀ i < 150, slot 25 i (coeffWindow j k m) + (2 ^ 94 - 2 ^ 24) < 2 ^ 95 := by
  set W := coeffWindow j k m
  have hW : W < 2 ^ (25 * 150) := slotWindow_lt 25 150 _ _
  have hW' : W < 2 ^ (25 * 2 ^ 8) := hW.trans_le (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hz : ∀ i, 150 ≤ i → i < 2 ^ 8 → slot 25 i W = 0 := fun i hi _ ↦ slot_eq_zero_of_lt hW hi
  have hsp : spread 25 95 8 W = packSlots 95 150 (fun i ↦ slot 25 i W) := by
    conv_lhs => rw [← packSlots_slot hW']
    rw [spread_packSlots (by norm_num) fun i ↦ slot_lt 25 i W,
      packSlots_of_zero (by norm_num) hz]
  have hlt : ∀ i < 150, slot 25 i W + (2 ^ 94 - 2 ^ 24) < 2 ^ 95 := fun i _ ↦ by
    have := slot_lt 25 i W
    have : (2 : ℕ) ^ 25 + (2 ^ 94 - 2 ^ 24) < 2 ^ 95 := by norm_num
    omega
  refine ⟨?_, hlt⟩
  rw [coeffRow, hsp, constSlots_eq (by norm_num), packSlots_add]

/-- The widened intermediate coefficient row fits 150 slots of width 95. -/
theorem coeffRow_lt (j : Fin 19) (k : Fin 3) (m : ℕ) : coeffRow j k m < 2 ^ (95 * 150) := by
  obtain ⟨he, hlt⟩ := coeffRow_slots j k m
  rw [he]
  exact packSlots_lt hlt

/-- Widening the intermediate coefficient row from 25 to 95 bits preserves its 150 signed
coefficients. -/
theorem signedSlot_coeffRow (j : Fin 19) (k : Fin 3) (m : ℕ) {l : ℕ} (hl : l < 150) :
    signedSlot 95 l (coeffRow j k m) = signedSlot 25 l (coeffWindow j k m) := by
  obtain ⟨he, hlt⟩ := coeffRow_slots j k m
  rw [signedSlot, signedSlot, he, slot_packed_eq hlt, ite_eq_left hl]
  have e94 : slotBias 95 = 2 ^ 94 := rfl
  have e24 : slotBias 25 = 2 ^ 24 := rfl
  rw [e94, e24]
  push_cast [show (2 : ℕ) ^ 24 ≤ 2 ^ 94 by norm_num]
  ring

/-- The checked left row decodes to the product of a coefficient row with the exterior θ moment
matrix. -/
theorem signedSlot_leftRow (h : L.check = true) (j : Fin 19) (k : Fin 3) (m : ℕ) {l' : ℕ}
    (hl' : l' < 150) :
    signedSlot 92 l' (L.leftRow j k m) =
      ∑ l ∈ range 150, signedSlot 25 l (coeffWindow j k m) * thetaMatrix L k l l' := by
  have hfit : ∀ i < 150, FitsSlot 92 (∑ l ∈ range 150,
      signedSlot 25 l (coeffWindow j k m) * signedSlot 92 i (L.thetaRow k l)) := by
    intro i hi
    refine fitsSlot_sum_mul (a := 2 ^ 24) (b := 2 ^ 57) (fun l _ ↦ ?_) (fun l hl ↦ ?_)
      (by norm_num)
    · exact natAbs_signedSlot_le_slotBias 25 l _
    · rw [L.signedSlot_thetaRow h k hl hi]
      exact L.natAbs_thetaMatrix_le h k hl hi
  rw [leftRow, signedSlot_packedRowCombination_slots (fun l hl ↦ L.thetaRow_lt h k hl) hfit hl']
  exact sum_congr rfl fun l hl ↦ by rw [L.signedSlot_thetaRow h k (mem_range.mp hl) hl']

/-- The checked right row decodes to the product of the exterior β moment matrix with the
coefficient columns. -/
theorem signedSlot_rightRow (h : L.check = true) (j : Fin 19) (k : Fin 3) {m : ℕ}
    (hm : m ≤ 300) {l : ℕ} (hl : l < 150) :
    signedSlot 95 l (L.rightRow j k m) =
      ∑ m' ∈ range 301, betaMatrix L m m' * signedSlot 25 l (coeffWindow j k m') := by
  have hfit : ∀ i < 150, FitsSlot 95 (∑ m' ∈ range 301,
      signedSlot 66 m' (L.betaRow m) * signedSlot 95 i (coeffRow j k m')) := by
    intro i hi
    refine fitsSlot_sum_mul (a := 2 ^ 57) (b := 2 ^ 24) (fun m' hm' ↦ ?_) (fun m' _ ↦ ?_)
      (by norm_num)
    · rw [L.signedSlot_betaRow h hm hm']
      exact L.natAbs_betaMatrix_le h hm hm'
    · rw [signedSlot_coeffRow j k m' hi]
      exact natAbs_signedSlot_le_slotBias 25 i _
  rw [rightRow, signedSlot_packedRowCombination_slots (fun m' _ ↦ coeffRow_lt j k m') hfit hl]
  exact sum_congr rfl fun m' hm' ↦ by
    rw [L.signedSlot_betaRow h hm (mem_range.mp hm'), signedSlot_coeffRow j k m' hl]

end ExteriorLiterals

/-- **The value of the exterior program**: with `C_{m l}` the coefficients of the field `j` and
the component `k`, the sum `∑_m ∑_{l'} (C M̂)_{m l'} (Ĵ C)_{m l'}`. -/
theorem extValue_eq (L : ExteriorLiterals) (h : L.check = true) (j : Fin 19) (k : Fin 3) :
    extValue L j k = ∑ m ∈ range 301, ∑ l' ∈ range 150,
      (∑ l ∈ range 150, signedSlot 25 (150 * j.val + l) (intermediateTableRow k m) *
        thetaMatrix L k l l') *
      (∑ m' ∈ range 301, betaMatrix L m m' *
        signedSlot 25 (150 * j.val + l') (intermediateTableRow k m')) := by
  rw [extValue, intSum_eq]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [rowDot_eq]
  refine sum_congr rfl fun l' hl' ↦ ?_
  rw [L.signedSlot_leftRow h j k m (mem_range.mp hl'),
    L.signedSlot_rightRow h j k (by have := mem_range.mp hm; omega) (mem_range.mp hl')]
  exact congrArg₂ (· * ·) (sum_congr rfl fun l hl ↦ by
      rw [ExteriorLiterals.signedSlot_coeffWindow j k m (mem_range.mp hl)])
    (sum_congr rfl fun m' _ ↦ by
      rw [ExteriorLiterals.signedSlot_coeffWindow j k m' (mem_range.mp hl')])

/-- `∑_{m ≤ 300} ∑_{l < 150} |C_{m l}|` of the field `j` and the component `k`, by natural sums. -/
def coeffAbsSumNat (j : Fin 19) (k : Fin 3) : ℕ :=
  natSum 301 fun m ↦ natSum 150 fun l ↦ Nat.dist (slot 25 l (coeffWindow j k m)) (2 ^ 24)

/-- The integer coefficient-sum program adds the absolute values of all 301 by 150 coefficients of
the selected intermediate component. -/
theorem coeffAbsSumNat_eq (j : Fin 19) (k : Fin 3) :
    coeffAbsSumNat j k = ∑ m ∈ range 301, ∑ l ∈ range 150,
      (signedSlot 25 (150 * j.val + l) (intermediateTableRow k m)).natAbs := by
  rw [coeffAbsSumNat, natSum_eq_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [natSum_eq_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [← ExteriorLiterals.signedSlot_coeffWindow j k m (mem_range.mp hl), signedSlot]
  have : slotBias 25 = 2 ^ 24 := rfl
  rw [this]
  simp only [Nat.dist]
  omega

end NavierStokes.Nonuniqueness.FiniteRank
