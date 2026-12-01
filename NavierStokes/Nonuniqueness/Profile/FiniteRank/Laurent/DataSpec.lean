/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.RowProgram
public import NavierStokes.Nonuniqueness.Profile.ThetaForms
public import NavierStokes.Nonuniqueness.Profile.Certificates.AngularConversionRows
public import NavierStokes.Nonuniqueness.Profile.Certificates.ThetaConversionRows

/-!
# The coefficient rows from the stored conversion rows

The coefficient rows of a program with 150 angular modes are the rounded Laurent coefficients
read from the stored conversion rows (`lamRowSpec`, `laurentCoeffOf_eq`). A coefficient row
that equals `lamRowSpec` and passes `lamBoundOk` holds the rounded coefficients in its signed
slots (`lamVal_of_lamRowSpec`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open NavierStokes.SpectralProfile CAS.Numerics Finset

/-- The coefficient row `l` of the group `g` from the conversion rows `cr`, `qr` of `l`. -/
def lamRowOf (cr qr g l : ℕ) : ℕ :=
  packSlots 160 (601 * groupSize g) fun i ↦
    laurentSlotOf cr qr 160 300 56 (LaurentKernel.groupKind g (i / 601)) l (i % 601)

/-- The coefficient row `l` of the group `g`: the rounded Laurent coefficients of its kinds. -/
def lamRowSpec (g l : ℕ) : ℕ := lamRowOf (thetaConvRow l) (quotientConversionRow150 l) g l

/-- Every coefficient of the row from the conversion rows `cr`, `qr` is below `2 ^ 64`. -/
def lamBoundOf (cr qr g l : ℕ) : Bool :=
  natAll (601 * groupSize g) fun i ↦
    Nat.blt (laurentCoeffOf cr qr 300 56 (LaurentKernel.groupKind g (i / 601)) l (i % 601))
      (2 ^ 64)

/-- Every coefficient of the row `l` of the group `g` is below `2 ^ 64`. -/
def lamBoundOk (g l : ℕ) : Bool := lamBoundOf (thetaConvRow l) (quotientConversionRow150 l) g l

private theorem nat_beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  rw [h]; exact Nat.beq_refl b

private theorem sub_bias_eq {w s : ℕ} {n : ℕ} (h : (s : ℤ) - (slotBias w : ℕ) = n) :
    s - slotBias w = n := by omega

/-- The precomputed conversion rows give the specified cosine numerator for all 150 modes and
frequencies through 300. -/
theorem cosNumerOf_eq {l : ℕ} (hl : l < 150) (κ : ℕ) {f : ℕ} (hf : f ≤ 300) :
    cosNumerOf (thetaConvRow l) (quotientConversionRow150 l) κ l f = cosNumer 150 κ l f := by
  have hc : ∀ j : ℕ, j ≤ 150 →
      slot 840 j (thetaConvRow l) - slotBias 840 = conversionNumerator 150 l j := by
    intro j hj
    have h := signedSlot_conversionLiteral150 ⟨l, hl⟩ ⟨j, by omega⟩
    unfold signedSlot at h
    exact sub_bias_eq h
  have hq : ∀ s : ℕ, s < 150 →
      slot 856 s (quotientConversionRow150 l) - slotBias 856 =
        quotientConversionNumerator 150 l s := by
    intro s hs
    have h := (signedSlot_quotientConversionRow150 ⟨l, hl⟩ hs).1
    unfold signedSlot at h
    exact sub_bias_eq h
  have h0 : ∀ f : ℕ, f ≤ 300 → (cond (Nat.beq (f % 2) 0)
      (Nat.sub (slot 840 (f / 2) (thetaConvRow l)) (slotBias 840)) 0) =
      if f % 2 = 0 then conversionNumerator 150 l (f / 2) else 0 := by
    intro f hf
    by_cases h : f % 2 = 0
    · rw [nat_beq_true h, Bool.cond_true, ite_eq_left h, Nat.sub_eq, hc _ (by omega)]
    · rw [show Nat.beq _ _ = false from beq_false_of_ne h, Bool.cond_false, ite_eq_right h]
  have h1 : ∀ f : ℕ, f ≤ 300 → (cond (Nat.beq (f % 2) 1)
      (Nat.sub (slot 856 (f / 2) (quotientConversionRow150 l)) (slotBias 856)) 0) =
      if f % 2 = 1 then quotientConversionNumerator 150 l (f / 2) else 0 := by
    intro f hf
    by_cases h : f % 2 = 1
    · rw [nat_beq_true h, Bool.cond_true, ite_eq_left h, Nat.sub_eq, hq _ (by omega)]
    · rw [show Nat.beq _ _ = false from beq_false_of_ne h, Bool.cond_false, ite_eq_right h]
  match κ with
  | 0 => exact h0 f hf
  | 1 => exact h1 f hf
  | 2 => exact h1 f hf
  | 3 =>
    change (cond (Nat.beq (f % 2) 0) (Nat.mul (Nat.mul f f)
      (Nat.sub (slot 840 (f / 2) (thetaConvRow l)) (slotBias 840))) 0) =
      if f % 2 = 0 then f ^ 2 * conversionNumerator 150 l (f / 2) else 0
    by_cases h : f % 2 = 0
    · rw [nat_beq_true h, Bool.cond_true, ite_eq_left h, Nat.sub_eq, hc _ (by omega)]
      simp only [Nat.mul_eq, sq]
    · rw [show Nat.beq _ _ = false from beq_false_of_ne h, Bool.cond_false, ite_eq_right h]
  | 4 =>
    change (cond (Nat.beq f (2 * l + 1)) (2 * l + 1) 0) = if f = 2 * l + 1 then 2 * l + 1 else 0
    by_cases h : f = 2 * l + 1
    · rw [nat_beq_true h, Bool.cond_true, ite_eq_left h]
    · rw [show Nat.beq _ _ = false from beq_false_of_ne h, Bool.cond_false, ite_eq_right h]
  | κ + 5 =>
    change (cond (Nat.beq (f % 2) 0) (swirlQuotientWeight l (f / 2)) 0) =
      if f % 2 = 0 then swirlQuotientWeight l (f / 2) else 0
    by_cases h : f % 2 = 0
    · rw [nat_beq_true h, Bool.cond_true, ite_eq_left h]
    · rw [show Nat.beq _ _ = false from beq_false_of_ne h, Bool.cond_false, ite_eq_right h]

/-- The precomputed conversion rows give the specified rounded Laurent coefficient in every slot of
the 601-slot window. -/
theorem laurentCoeffOf_eq {l : ℕ} (hl : l < 150) (q κ : ℕ) {i : ℕ} (hi : i < 601) :
    laurentCoeffOf (thetaConvRow l) (quotientConversionRow150 l) 300 q κ l i =
      laurentCoeffNat 150 300 q κ l i := by
  have hf : freqOf 300 i ≤ 300 := freqOf_le (T := 300) hi
  unfold laurentCoeffOf laurentCoeffNat roundNat
  rw [cosNumerOf_eq hl κ hf, show Nat.shiftLeft (cosNumer 150 κ l (freqOf 300 i)) q =
    cosNumer 150 κ l (freqOf 300 i) * 2 ^ q from Nat.shiftLeft_eq _ _]
  have hm : (cond (Nat.beq (freqOf 300 i) 0) 2 1 : ℕ) = if freqOf 300 i = 0 then 2 else 1 := by
    by_cases h : freqOf 300 i = 0
    · rw [nat_beq_true h, ite_eq_left h]; rfl
    · rw [show Nat.beq (freqOf 300 i) 0 = false from beq_false_of_ne h,
        ite_eq_right h]; rfl
  simp only [show ∀ x y : ℕ, Nat.div x y = x / y from fun _ _ ↦ rfl, Nat.add_eq, Nat.mul_eq, hm]
  congr 1
  ring

private theorem lamRowOf_slot_lt {g l : ℕ} (hb : lamBoundOk g l = true) {k : ℕ}
    (hk : k < 601 * groupSize g) :
    laurentSlotOf (thetaConvRow l) (quotientConversionRow150 l) 160 300 56
      (LaurentKernel.groupKind g (k / 601)) l (k % 601) < 2 ^ 160 := by
  have hb159 : slotBias 160 = 2 ^ 159 := slotBias_succ 159
  have h1 := Nat.blt_eq.mp (natAll_spec hb hk)
  have h64 : (2 : ℕ) ^ 64 ≤ 2 ^ 159 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h160 : (2 : ℕ) ^ 160 = 2 ^ 159 + 2 ^ 159 := by rw [pow_succ, mul_two]
  unfold laurentSlotOf
  cases Nat.beq (LaurentKernel.groupKind g (k / 601)) 1
  · rw [Bool.cond_false, Nat.add_eq, hb159, h160]
    exact Nat.add_lt_add_left (lt_of_lt_of_le h1 h64) _
  · rw [Bool.cond_true, hb159, h160]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (by omega)

/-- A passing coefficient bound makes each grouped Laurent row fit its prescribed number of signed
160-bit slots. -/
theorem lamRowSpec_lt {g l : ℕ} (hb : lamBoundOk g l = true) :
    lamRowSpec g l < 2 ^ (160 * (601 * groupSize g)) :=
  packSlots_lt fun _ hk ↦ lamRowOf_slot_lt hb hk

namespace LaurentKernel

variable {K : LaurentKernel}

/-- **The coefficient rows.** -/
theorem lamVal_of_lamRowSpec (hW : K.W = 160) {g l : ℕ} (hl : l < 150)
    (hrow : K.lam g l = lamRowSpec g l) (hb : lamBoundOk g l = true) {t : ℕ}
    (ht : t < groupSize g) {i : ℕ} (hi : i < 601) :
    K.lamVal g l (601 * t + i) = laurentCoeffInt 150 300 56 (groupKind g t) l i := by
  have hti : 601 * t + i < 601 * groupSize g := by nlinarith
  have hcoef := Nat.blt_eq.mp (natAll_spec hb hti)
  rw [show (601 * t + i) / 601 = t by omega, show (601 * t + i) % 601 = i by omega,
    laurentCoeffOf_eq hl _ _ hi] at hcoef
  have hb159 : slotBias 160 = 2 ^ 159 := slotBias_succ 159
  have hfit : ∀ k < 601 * groupSize g, laurentSlotOf (thetaConvRow l)
      (quotientConversionRow150 l) 160 300 56 (groupKind g (k / 601)) l (k % 601) < 2 ^ 160 :=
    fun k hk ↦ lamRowOf_slot_lt hb hk
  unfold lamVal signedSlot
  rw [hW, hrow, lamRowSpec, lamRowOf, slot_packed_eq hfit, ite_eq_left hti,
    show (601 * t + i) / 601 = t by omega, show (601 * t + i) % 601 = i by omega]
  unfold laurentSlotOf
  rw [laurentCoeffOf_eq hl _ _ hi, hb159]
  unfold laurentCoeffInt cosSign
  have h64 : (2 : ℕ) ^ 64 ≤ 2 ^ 159 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  by_cases h1 : groupKind g t = 1
  · rw [h1, ite_eq_left rfl]
    rw [h1] at hcoef
    rw [nat_beq_true rfl, Bool.cond_true, Nat.sub_eq,
      Nat.cast_sub (show laurentCoeffNat 150 300 56 1 l i ≤ 2 ^ 159 by omega)]
    push_cast
    ring
  · rw [ite_eq_right h1, show Nat.beq _ _ = false from beq_false_of_ne h1, Bool.cond_false,
      Nat.add_eq]
    push_cast
    ring

/-- A checked 160-bit Laurent row has decoded coefficients of magnitude at most `2^64` throughout
its active group window. -/
theorem natAbs_lamVal_le (hW : K.W = 160) {g l : ℕ} (hl : l < 150)
    (hrow : K.lam g l = lamRowSpec g l) (hb : lamBoundOk g l = true) {i : ℕ}
    (hi : i < 601 * groupSize g) : (K.lamVal g l i).natAbs ≤ 2 ^ 64 := by
  have ht : i / 601 < groupSize g := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; linarith
  have h := lamVal_of_lamRowSpec hW hl hrow hb ht (Nat.mod_lt i (by norm_num))
  rw [Nat.div_add_mod] at h
  have hc := Nat.blt_eq.mp (natAll_spec hb hi)
  rw [laurentCoeffOf_eq hl _ _ (Nat.mod_lt i (by norm_num))] at hc
  rw [h]
  unfold laurentCoeffInt cosSign
  split_ifs <;> simp <;> omega

end LaurentKernel

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
