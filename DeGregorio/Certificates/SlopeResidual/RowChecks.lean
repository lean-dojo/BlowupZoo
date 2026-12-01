/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.SlopeResidual.Checks
public import CAS.Numerics.MatrixPositivity

/-!
# Natural-number checks of the slope rows

`rowCheck i` checks node `i` of the final replay window with natural-number operations only: the
final word and the slope word decode to the proposed numerators over `2 ^ 66` (`decodesTo`, read
from the fields of the words), the value numerator lies in `[-4, 0]` and is negative inside, the
integer residual row is evaluated on biased slots and stays within its budget, and the original
input word is finite. `rowCheck_sound` turns a successful check into the coverage of the node and
its `NodeCheck`. `blockRowsCheck b` runs the same checks on the 128 nodes of block `b`, reading
the literals of the block, of its two neighbours and of its final window once
(`rowCheck_of_block`).
-/

@[expose] public section

namespace DeGregorio.Profiles.GlobalReplay

open FloatLib.Floats.Formats.BinaryInterchange CAS.Numerics
  CAS.Numerics.Binary64Word ReplayTables

/-- The binary64 word `w` denotes `(v - 2 ^ 71) / 2 ^ 66` for the biased 72-bit slot `v`: the
signed numerator is the significand shifted by the exponent field. -/
def decodesTo (w v : ℕ) : Bool :=
  !Nat.beq (binary64ExponentField w) 2047 &&
    bif Nat.beq (significand w) 0 then Nat.beq v 2361183241434822606848
    else Nat.ble 1 (binary64ExponentField w) &&
      bif Nat.ble 1009 (binary64ExponentField w) then
        bif signField w then
          Nat.beq
            (Nat.add v (Nat.shiftLeft (significand w) (Nat.sub (binary64ExponentField w) 1009)))
            2361183241434822606848
        else Nat.beq v (Nat.add 2361183241434822606848
          (Nat.shiftLeft (significand w) (Nat.sub (binary64ExponentField w) 1009)))
      else
        bif signField w then
          Nat.ble v 2361183241434822606848 &&
            Nat.beq (Nat.shiftLeft (Nat.sub 2361183241434822606848 v)
              (Nat.sub 1009 (binary64ExponentField w))) (significand w)
        else
          Nat.ble 2361183241434822606848 v &&
            Nat.beq (Nat.shiftLeft (Nat.sub v 2361183241434822606848)
              (Nat.sub 1009 (binary64ExponentField w))) (significand w)

private theorem two_zpow_of_le {e : ℕ} (he : 1009 ≤ e) :
    (2 : ℚ) ^ ((e : ℤ) - 1023 - 52) = 2 ^ (e - 1009) / 2 ^ 66 := by
  rw [show (e : ℤ) - 1023 - 52 = ((e - 1009 : ℕ) : ℤ) - 66 by omega, zpow_sub₀ two_ne_zero,
    zpow_natCast]
  norm_num

private theorem two_zpow_of_lt {e : ℕ} (he : e < 1009) :
    (2 : ℚ) ^ ((e : ℤ) - 1023 - 52) = 1 / (2 ^ (1009 - e) * 2 ^ 66) := by
  rw [show (e : ℤ) - 1023 - 52 = -(((1009 - e : ℕ) : ℤ) + 66) by omega, zpow_neg,
    zpow_add₀ two_ne_zero, zpow_natCast]
  norm_num

/-- A successful decoding check gives the exact rational value of the word. -/
private theorem toRat_of_decodesTo {w v : ℕ} (h : decodesTo w v = true) :
    Model.toRat? (Model.ofNatBits (fmt := FloatFormat.binary64) w) =
      some ((((v : ℤ) - 2 ^ 71 : ℤ) : ℚ) / ((2 ^ 66 : ℕ) : ℚ)) := by
  unfold decodesTo at h
  simp only [beq_eq_decide, ble_eq_decide, Bool.cond_decide, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Nat.add_eq, Nat.sub_eq, Nat.shiftLeft_eq',
    Nat.shiftLeft_eq] at h
  obtain ⟨hfin, h⟩ := h
  unfold Model.toRat?
  rw [toDyadic_ofNatBits w hfin, Option.map_some, Option.some.injEq]
  unfold Model.FiniteKernel.Components.toDyadic FloatLib.Numerics.Dyadic.toRat
    FloatLib.Numerics.Dyadic.signedSignificand
  simp only [Rat.ofInt_eq_cast]
  by_cases hm : significand w = 0
  · rw [ite_eq_left hm, decide_eq_true_eq] at h
    simp [hm, h]
  · rw [ite_eq_right hm, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨he1, h⟩ := h
    simp only [beq_iff_eq, hm, ↓reduceIte, Model.FiniteKernel.dyadicExponent,
      show binary64ExponentField w ≠ 0 by omega,
      show FloatFormat.binary64.exponentBias = 1023 from rfl,
      show FloatFormat.binary64.fracWidth = 52 from rfl, Int.ofNat_eq_natCast, Nat.cast_ofNat]
    by_cases he : 1009 ≤ binary64ExponentField w
    · rw [ite_eq_left he] at h
      rw [two_zpow_of_le he]
      cases hs : signField w
      · rw [hs, Bool.cond_false, decide_eq_true_eq] at h
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h]
        push_cast
        ring
      · rw [hs, Bool.cond_true, decide_eq_true_eq] at h
        simp only [↓reduceIte]
        have hv : (v : ℤ) - 2 ^ 71 =
            -((significand w * 2 ^ (binary64ExponentField w - 1009) : ℕ) : ℤ) := by
          omega
        rw [hv]
        push_cast
        ring
    · rw [ite_eq_right he] at h
      rw [two_zpow_of_lt (by omega)]
      cases hs : signField w
      · rw [hs, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hle, hv⟩ := h
        rw [← hv]
        have : ((v : ℤ) - 2 ^ 71) = ((v - 2 ^ 71 : ℕ) : ℤ) := by omega
        rw [this]
        push_cast
        generalize ((v - 2361183241434822606848 : ℕ) : ℚ) = X
        have hP : (2 : ℚ) ^ (1009 - binary64ExponentField w) ≠ 0 := by positivity
        generalize (2 : ℚ) ^ (1009 - binary64ExponentField w) = P at hP ⊢
        field_simp
        norm_num
      · rw [hs, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
        simp only [↓reduceIte]
        obtain ⟨hle, hv⟩ := h
        rw [← hv]
        have : ((v : ℤ) - 2 ^ 71) = -((2 ^ 71 - v : ℕ) : ℤ) := by omega
        rw [this]
        push_cast
        generalize ((2361183241434822606848 - v : ℕ) : ℚ) = X
        have hP : (2 : ℚ) ^ (1009 - binary64ExponentField w) ≠ 0 := by positivity
        generalize (2 : ℚ) ^ (1009 - binary64ExponentField w) = P at hP ⊢
        field_simp
        norm_num

/-- The biased value slot of node `k`. -/
def valueSlot (k : ℕ) : ℕ := blockSlot 72 128 valueBlocks k

/-- The biased slope slot of node `k`. -/
def slopeSlot (k : ℕ) : ℕ := blockSlot 72 128 slopeBlocks k

/-- `|p - n| ≤ c`, by two natural comparisons. -/
def withinPair (p n c : ℕ) : Bool := Nat.ble p (Nat.add n c) && Nat.ble n (Nat.add p c)

/-- The integer residual row of node `i`, evaluated on biased slots as a difference of two
natural numbers, lies within its budget. -/
def residualCheck (i : ℕ) : Bool :=
  bif Nat.beq i 0 then
    withinPair (Nat.add (Nat.add (Nat.mul 2 (slopeSlot 0)) (slopeSlot 1))
      (Nat.mul 2400 (valueSlot 0)))
      (Nat.add 7083549724304467820544 (Nat.mul 2400 (valueSlot 1))) 10240
  else bif Nat.beq i 8000 then
    withinPair (Nat.add (Nat.mul 2 (slopeSlot 8000)) (Nat.mul 3200 (valueSlot 7999)))
      (Nat.add (Nat.add 4722366482869645213696 (Nat.mul 2400 (valueSlot 8000)))
        (Nat.mul 800 (valueSlot 7998))) 20480
  else
    withinPair (Nat.add (Nat.add (Nat.add (slopeSlot (Nat.sub i 1)) (Nat.mul 4 (slopeSlot i)))
        (slopeSlot (Nat.add i 1))) (Nat.mul 2400 (valueSlot (Nat.sub i 1))))
      (Nat.add 14167099448608935641088 (Nat.mul 2400 (valueSlot (Nat.add i 1)))) 20480

/-- The value numerator of a node is its biased slot minus the bias. -/
private theorem valueInteger_eq {k : ℕ} (hk : k < 8001) :
    valueInteger k = (valueSlot k : ℤ) - 2 ^ 71 := by
  simp only [valueInteger, hk, ite_true, blockSignedSlot_eq, valueSlot]
  rfl

/-- The slope numerator of a node is its biased slot minus the bias. -/
private theorem slopeInteger_eq {k : ℕ} (hk : k < 8001) :
    slopeInteger k = (slopeSlot k : ℤ) - 2 ^ 71 := by
  simp only [slopeInteger, hk, ite_true, blockSignedSlot_eq, slopeSlot]
  rfl

private theorem abs_le_of_withinPair {p n c : ℕ} (h : withinPair p n c = true) :
    |(p : ℤ) - n| ≤ c := by
  simp only [withinPair, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [abs_le]
  constructor <;> omega

/-- A successful residual check bounds the integer residual row of node `i`. -/
private theorem residual_of_residualCheck {i : ℕ} (hi : i < 8001) (h : residualCheck i = true) :
    |integerResidual valueInteger slopeInteger i| ≤ integerMargin i * residualBudget := by
  have hp : meshStepNumerator = 1 := rfl
  have hq : meshStepDenominator = 800 := rfl
  have hb : residualBudget = 10240 := rfl
  unfold residualCheck at h
  simp only [beq_eq_decide, Bool.cond_decide] at h
  simp only [integerResidual, integerMargin, CAS.Splines.HermiteSlopeSystem.uniformIntegerResidual,
    CAS.Splines.HermiteSlopeSystem.uniformIntegerMargin, hp, hq, hb]
  by_cases h0 : i = 0
  · subst h0
    rw [ite_eq_left rfl] at h
    have := abs_le.mp (abs_le_of_withinPair h)
    simp only [↓reduceIte]
    rw [valueInteger_eq (by norm_num), valueInteger_eq (by norm_num),
      slopeInteger_eq (by norm_num), slopeInteger_eq (by norm_num), abs_le]
    simp only [Nat.add_eq, Nat.mul_eq] at this
    push_cast at this ⊢
    constructor <;> linarith [this.1, this.2]
  · rw [ite_eq_right h0] at h
    by_cases h8 : i = 8000
    · subst h8
      rw [ite_eq_left rfl] at h
      have := abs_le.mp (abs_le_of_withinPair h)
      simp only [Nat.reduceAdd, ↓reduceIte, OfNat.ofNat_ne_zero]
      rw [valueInteger_eq (by norm_num), valueInteger_eq (by norm_num),
        valueInteger_eq (by norm_num), slopeInteger_eq (by norm_num), abs_le]
      simp only [Nat.add_eq, Nat.mul_eq] at this
      push_cast at this ⊢
      constructor <;> linarith [this.1, this.2]
    · rw [ite_eq_right h8] at h
      have := abs_le.mp (abs_le_of_withinPair h)
      simp only [Nat.reduceAdd, h0, h8, ↓reduceIte]
      rw [valueInteger_eq (by omega), valueInteger_eq (by omega), slopeInteger_eq (by omega),
        slopeInteger_eq (by omega), slopeInteger_eq (by omega), abs_le]
      simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at this
      push_cast [Nat.cast_sub (show 1 ≤ i by omega)] at this ⊢
      constructor <;> linarith [this.1, this.2]

/-- The final window holding node `i`. -/
def rowWindow (i : ℕ) : ℕ := Nat.add (Nat.mul 31 (Nat.div i 128)) 30

/-- The checks of the slope row of node `i` from the words and slots they read: the first node
`ws` and length `wl` of its final window, its final word `x`, its value and slope slots `v` and
`m`, its slope word `y`, the neighbouring value and slope slots `vm`, `vp`, `mm`, `mp` (read only
for the rows `0 < i < 8000`), and its original word `r`. -/
def rowCheckWith (i ws wl x v m y vm vp mm mp r : ℕ) : Bool :=
  Nat.blt i 8001 && Nat.ble ws i && Nat.blt i (Nat.add ws wl) &&
    decodesTo x v && decodesTo y m &&
    Nat.ble 2361183241434822606848 (Nat.add v 295147905179352825856) &&
    Nat.ble v 2361183241434822606848 &&
    (Nat.beq i 0 || Nat.beq i 8000 || Nat.blt v 2361183241434822606848) &&
    (bif Nat.beq i 0 || Nat.beq i 8000 then residualCheck i
      else withinPair (Nat.add (Nat.add (Nat.add mm (Nat.mul 4 m)) mp) (Nat.mul 2400 vm))
        (Nat.add 14167099448608935641088 (Nat.mul 2400 vp)) 20480) &&
    (Nat.beq i 8000 || !Nat.beq (binary64ExponentField r) 2047)

/-- Node `i` of the final replay window passes every natural-number check of its slope row. -/
def rowCheck (i : ℕ) : Bool :=
  rowCheckWith i (windowStart (rowWindow i)) (windowLength (rowWindow i))
    (windowWord (rowWindow i) (Nat.sub i (windowStart (rowWindow i)))) (valueSlot i)
    (slopeSlot i) (blockSlot 64 128 wordBlocks i) (valueSlot (Nat.sub i 1))
    (valueSlot (Nat.add i 1)) (slopeSlot (Nat.sub i 1)) (slopeSlot (Nat.add i 1)) (rawWord i)

/-- For an interior node the residual check compares the interior row. -/
private theorem residualCheck_interior {i : ℕ} (h0 : i ≠ 0) (h8 : i ≠ 8000) :
    residualCheck i = withinPair (Nat.add (Nat.add (Nat.add (slopeSlot (Nat.sub i 1))
      (Nat.mul 4 (slopeSlot i))) (slopeSlot (Nat.add i 1)))
        (Nat.mul 2400 (valueSlot (Nat.sub i 1))))
      (Nat.add 14167099448608935641088 (Nat.mul 2400 (valueSlot (Nat.add i 1)))) 20480 := by
  unfold residualCheck
  rw [beq_eq_false_of_ne h0, beq_eq_false_of_ne h8, Bool.cond_false, Bool.cond_false]

/-- A successful row check covers node `i` by the final window of its block and proves its
numerical checks. -/
theorem rowCheck_sound {b : Fin 63} {i : ℕ} (hb : i / 128 = b.val) (h : rowCheck i = true) :
    (stage b 30).Covers i ∧ NodeCheck ((stage b 30).value i) i := by
  have hres : residualCheck i = true := by
    unfold rowCheck rowCheckWith at h
    simp only [Bool.and_eq_true] at h
    have hr := h.1.2
    by_cases hi : i = 0 ∨ i = 8000
    · rw [show (Nat.beq i 0 || Nat.beq i 8000) = true by
        rcases hi with hi | hi <;> simp [hi, beq_eq_decide], Bool.cond_true] at hr
      exact hr
    · rw [show (Nat.beq i 0 || Nat.beq i 8000) = false by
        simp only [beq_eq_decide, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
        Bool.cond_false] at hr
      rw [residualCheck_interior (by omega) (by omega)]
      exact hr
  simp only [rowCheck, rowCheckWith, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, Nat.add_eq, Nat.sub_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hlo⟩, hhi⟩, hval⟩, hslope⟩, hlower⟩, hupper⟩, hneg⟩, -⟩, hraw⟩ := h
  have hw : rowWindow i = 31 * b.val + 30 := by rw [← hb]; rfl
  rw [hw] at hlo hhi hval
  have hcov : (stage b 30).Covers i := by
    rw [stage_eq]
    exact tableWindow_covers.2 ⟨hlo, hhi⟩
  refine ⟨hcov, ?_⟩
  have hD : (denominator : ℕ) = 2 ^ 66 := rfl
  have hV := valueInteger_eq hi
  constructor
  · rw [stage_eq, tableWindow_value (by rwa [stage_eq] at hcov), toRat_of_decodesTo hval, hV, hD]
  · rw [candidateFloat, ite_eq_left hi, toRat_of_decodesTo hslope, slopeInteger_eq hi, hD]
  · rw [hV, hD]
    push_cast
    omega
  · rw [hV]
    push_cast
    omega
  · intro hint
    rw [hV]
    rcases hneg with (h0 | h8) | hlt
    · omega
    · omega
    · push_cast
      omega
  · exact residual_of_residualCheck hi hres
  · unfold SmoothingWindow.normalizedValue
    by_cases h8 : i = 8000
    · rw [ite_eq_left h8]
      decide
    · rw [ite_eq_right h8, rawProfileWords_getD hi]
      rcases hraw with h8' | hfin
      · exact absurd h8' h8
      · exact (isFinite_ofNatBits _).2 (Nat.ne_of_beq_eq_false hfin)

/-! ### Rows of one block -/

/-- Slot `j - 1` of the block `cur`, or the last slot of the block `prev` when `j = 0`. -/
def previousSlot (j cur prev : ℕ) : ℕ :=
  bif Nat.beq j 0 then slot 72 127 prev else slot 72 (Nat.sub j 1) cur

/-- Slot `j + 1` of the block `cur`, or the first slot of the block `next` when `j = 127`. -/
def nextSlot (j cur next : ℕ) : ℕ :=
  bif Nat.beq j 127 then slot 72 0 next else slot 72 (Nat.add j 1) cur

/-- All rows of block `b`, reading the literals of the block, of its neighbours and of its final
window once. -/
def blockRowsCheck (b : ℕ) : Bool :=
  natAll (Nat.sub 128 (Nat.sub 128 (Nat.sub 8001 (Nat.mul b 128)))) fun j ↦
    rowCheckWith (Nat.add (Nat.mul b 128) j) (windowStart (Nat.add (Nat.mul 31 b) 30))
      (windowLength (Nat.add (Nat.mul 31 b) 30))
      (slot 64 (Nat.sub (Nat.add (Nat.mul b 128) j) (windowStart (Nat.add (Nat.mul 31 b) 30)))
        (windowBlocks (Nat.add (Nat.mul 31 b) 30)))
      (slot 72 j (valueBlocks b)) (slot 72 j (slopeBlocks b)) (slot 64 j (wordBlocks b))
      (previousSlot j (valueBlocks b) (valueBlocks (Nat.sub b 1)))
      (nextSlot j (valueBlocks b) (valueBlocks (Nat.add b 1)))
      (previousSlot j (slopeBlocks b) (slopeBlocks (Nat.sub b 1)))
      (nextSlot j (slopeBlocks b) (slopeBlocks (Nat.add b 1))) (rawWord (Nat.add (Nat.mul b 128) j))

private theorem blockSlot_eq {w : ℕ} {blocks : ℕ → ℕ} {b j : ℕ} (hj : j < 128) :
    blockSlot w 128 blocks (b * 128 + j) = slot w j (blocks b) := by
  unfold blockSlot
  rw [show Nat.mod (b * 128 + j) 128 = j by
      change (b * 128 + j) % 128 = j; omega,
    show Nat.div (b * 128 + j) 128 = b by change (b * 128 + j) / 128 = b; omega]

private theorem previousSlot_eq {blocks : ℕ → ℕ} {b j : ℕ} (hj : j < 128) (hi : 1 ≤ b * 128 + j) :
    previousSlot j (blocks b) (blocks (b - 1)) = blockSlot 72 128 blocks (b * 128 + j - 1) := by
  unfold previousSlot
  by_cases h0 : j = 0
  · subst h0
    rw [beq_eq_decide, decide_eq_true rfl, Bool.cond_true,
      show b * 128 + 0 - 1 = (b - 1) * 128 + 127 by omega, blockSlot_eq (by norm_num)]
  · rw [beq_eq_false_of_ne h0, Bool.cond_false,
      show b * 128 + j - 1 = b * 128 + (j - 1) by omega, blockSlot_eq (by omega)]
    rfl

private theorem nextSlot_eq {blocks : ℕ → ℕ} {b j : ℕ} (hj : j < 128) :
    nextSlot j (blocks b) (blocks (b + 1)) = blockSlot 72 128 blocks (b * 128 + j + 1) := by
  unfold nextSlot
  by_cases h0 : j = 127
  · subst h0
    rw [beq_eq_decide, decide_eq_true rfl, Bool.cond_true,
      show b * 128 + 127 + 1 = (b + 1) * 128 + 0 by omega, blockSlot_eq (by norm_num)]
  · rw [beq_eq_false_of_ne h0, Bool.cond_false,
      show b * 128 + j + 1 = b * 128 + (j + 1) by omega, blockSlot_eq (by omega)]

/-- A successful block check gives the row check of every node of the block. -/
theorem rowCheck_of_block {b j : ℕ} (h : blockRowsCheck b = true)
    (hj : j < min 128 (8001 - b * 128)) : rowCheck (b * 128 + j) = true := by
  have hc := natAll_spec h (j := j) (by simp only [Nat.sub_eq, Nat.mul_eq]; omega)
  have hj' : j < 128 := by omega
  have hw : rowWindow (b * 128 + j) = 31 * b + 30 := by
    change 31 * ((b * 128 + j) / 128) + 30 = 31 * b + 30
    rw [show (b * 128 + j) / 128 = b by omega]
  unfold rowCheck
  rw [hw]
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hc ⊢
  by_cases hi : b * 128 + j = 0 ∨ b * 128 + j = 8000
  · -- the neighbouring slots are not read
    unfold rowCheckWith at hc ⊢
    have hc0 : (Nat.beq (b * 128 + j) 0 || Nat.beq (b * 128 + j) 8000) = true := by
      rcases hi with hi | hi <;> simp [hi, beq_eq_decide]
    rw [hc0, Bool.cond_true] at hc ⊢
    rw [show slot 72 j (valueBlocks b) = valueSlot (b * 128 + j) from (blockSlot_eq hj').symm,
      show slot 72 j (slopeBlocks b) = slopeSlot (b * 128 + j) from (blockSlot_eq hj').symm,
      show slot 64 j (wordBlocks b) = blockSlot 64 128 wordBlocks (b * 128 + j) from
        (blockSlot_eq hj').symm] at hc
    rw [show b * 128 = 128 * b by ring] at hc ⊢
    exact hc
  · have hb1 : 1 ≤ b * 128 + j := by omega
    rw [show slot 72 j (valueBlocks b) = valueSlot (b * 128 + j) from (blockSlot_eq hj').symm,
      show slot 72 j (slopeBlocks b) = slopeSlot (b * 128 + j) from (blockSlot_eq hj').symm,
      show slot 64 j (wordBlocks b) = blockSlot 64 128 wordBlocks (b * 128 + j) from
        (blockSlot_eq hj').symm,
      previousSlot_eq hj' hb1, nextSlot_eq hj', previousSlot_eq hj' hb1, nextSlot_eq hj'] at hc
    exact hc

end DeGregorio.Profiles.GlobalReplay
