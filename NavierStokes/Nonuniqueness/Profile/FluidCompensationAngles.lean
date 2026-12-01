/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FluidCompensationTheta

/-!
# The stored angle tables of the gradient certificate

* angles (`Certificates.FluidThetaRows`): the stored cosines and sines of `k π / 4096` are the
  rounded powers, so they are within `2 ^ (-33)` of their values at the angular nodes for the
  frequencies up to `304`;
* trigonometric rows (`Certificates.FluidTrigRows*`): the stored rows are their definitions, so
  slot `κ` of row `k` is the stored cosine or sine of index `k (κ - 1)` modulo `8192`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-! ### Angles -/

/-- The stored cosines and sines are the rounded powers of the rotation by `π / 4096`. -/
def fluidThetaCheck : Bool :=
  Nat.beq fluidThetaCos
      (rotationRowsStrict 48 (2 ^ 50) fluidThetaBase.1 fluidThetaBase.2 52 8192).1 &&
    Nat.beq fluidThetaSin
      (rotationRowsStrict 48 (2 ^ 50) fluidThetaBase.1 fluidThetaBase.2 52 8192).2

private theorem fluidThetaBase_eq : fluidThetaBase =
    (2 ^ 50 + (trigPi 2048 48 1).1.toNat, 2 ^ 50 + (trigPi 2048 48 1).2.toNat) := rfl

/-- The base of the rotation is within `1` of `2 ^ 48 (cos (π / 4096), sin (π / 4096))`,
biased by `2 ^ 50`. -/
private theorem fluidThetaBase_approx :
    |(fluidThetaBase.1 : ℝ) - 2 ^ 50 - 2 ^ 48 * Real.cos (Real.pi / 4096)| ≤ 1 ∧
      |(fluidThetaBase.2 : ℝ) - 2 ^ 50 - 2 ^ 48 * Real.sin (Real.pi / 4096)| ≤ 1 := by
  have h := trigPi_sound 2048 48 (by norm_num) 1
  have e : ((1 : ℕ) : ℝ) * Real.pi / (2 * ((2048 : ℕ) : ℝ)) = Real.pi / 4096 := by
    push_cast
    ring
  rw [e] at h
  rw [fluidThetaBase_eq]
  generalize trigPi 2048 48 1 = v at h ⊢
  obtain ⟨hc, hs⟩ := h
  have hpi := Real.pi_pos
  have hcos : 0 < 2 ^ 48 * Real.cos (Real.pi / 4096) :=
    mul_pos (by positivity) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hsin : 0 < 2 ^ 48 * Real.sin (Real.pi / 4096) :=
    mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith))
  rw [abs_le] at hc hs
  have hc0 : 0 ≤ v.1 := by
    have : (-1 : ℝ) < v.1 := by linarith
    have : (-1 : ℤ) < v.1 := by exact_mod_cast this
    omega
  have hs0 : 0 ≤ v.2 := by
    have : (-1 : ℝ) < v.2 := by linarith
    have : (-1 : ℤ) < v.2 := by exact_mod_cast this
    omega
  have e1 : ((v.1.toNat : ℕ) : ℝ) = (v.1 : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hc0]
  have e2 : ((v.2.toNat : ℕ) : ℝ) = (v.2 : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hs0]
  rw [abs_le, abs_le, Nat.cast_add, Nat.cast_add, e1, e2]
  push_cast
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The angle of the stored index `m = k (κ + 8191) mod 8192` is `k (κ - 1) π / 4096` up to a
multiple of `2 π`. -/
private theorem fluidTheta_angle {k κ m q : ℕ} (h : m + 8192 * q = k * (κ + 8191)) :
    (m : ℝ) * (Real.pi / 4096) =
      k * (((κ : ℝ) - 1) * Real.pi / 4096) + (((k : ℤ) - q : ℤ) : ℝ) * (2 * Real.pi) := by
  have h' : (m : ℝ) + 8192 * q = k * (κ + 8191) := by exact_mod_cast h
  push_cast
  linear_combination (Real.pi / 4096) * h'

/-- An error of `4 m ≤ 4 · 8191` units at scale `2 ^ 48` is at most `2 ^ (-33)`. -/
private theorem abs_unbias_sub_le {S c m : ℝ} (hm : m ≤ 8191)
    (h : |S - 2 ^ 50 - 2 ^ 48 * c| ≤ 4 * m) : |(S - 2 ^ 50) / 2 ^ 48 - c| ≤ 1 / 2 ^ 33 := by
  have e : (S - 2 ^ 50) / 2 ^ 48 - c = (S - 2 ^ 50 - 2 ^ 48 * c) / 2 ^ 48 := by ring
  have e' : (1 : ℝ) / 2 ^ 33 * 2 ^ 48 = 32768 := by norm_num
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48), div_le_iff₀ (by positivity), e']
  linarith

/-- After removing the bias `2 ^ 50`, the stored cosine differs from its exact value at
scale `2 ^ 48` by at most `4 k`. The stored word is below `2 ^ 51`. -/
theorem fluidThetaCos_approx (hθ : fluidThetaCheck = true) {k : ℕ} (hk : k < 8192) :
    |((slot 52 k fluidThetaCos : ℕ) : ℝ) - 2 ^ 50 - 2 ^ 48 * Real.cos (k * (Real.pi / 4096))| ≤
      4 * (k : ℝ) ∧ slot 52 k fluidThetaCos < 2 ^ 51 := by
  obtain ⟨hU, hV⟩ := fluidThetaBase_approx
  have hb : (2 : ℕ) ^ 50 = 2 ^ (48 + 2) := rfl
  have hbr : (((2 : ℕ) ^ 50 : ℕ) : ℝ) = 2 ^ 50 := by norm_num
  rw [← hbr] at hU hV
  have h48 : (2 : ℕ) ^ 48 = 281474976710656 := by norm_num
  have happ : ∀ j : ℕ, j < 8192 → _ := fun j hj ↦
    rotationIterate_approx hb hU hV (k := j) (by omega)
  have hfit : ∀ j < 8192, (rotationIterate 48 (2 ^ 50) fluidThetaBase.1 fluidThetaBase.2 j).1 <
      2 ^ 52 ∧ (rotationIterate 48 (2 ^ 50) fluidThetaBase.1 fluidThetaBase.2 j).2 < 2 ^ 52 :=
    fun j hj ↦ ⟨(happ j hj).2.2.1.trans (by norm_num), (happ j hj).2.2.2.trans (by norm_num)⟩
  rw [fluidThetaCheck, Bool.and_eq_true, rotationRowsStrict_eq] at hθ
  rw [Nat.eq_of_beq_eq_true hθ.1, slot_rotationRows_fst hfit hk]
  obtain ⟨h1, -, h3, -⟩ := happ k hk
  rw [hbr] at h1
  exact ⟨h1, h3.trans_eq (by norm_num)⟩

/-- After removing the bias `2 ^ 50`, the stored sine differs from its exact value at
scale `2 ^ 48` by at most `4 k`. The stored word is below `2 ^ 51`. -/
theorem fluidThetaSin_approx (hθ : fluidThetaCheck = true) {k : ℕ} (hk : k < 8192) :
    |((slot 52 k fluidThetaSin : ℕ) : ℝ) - 2 ^ 50 - 2 ^ 48 * Real.sin (k * (Real.pi / 4096))| ≤
      4 * (k : ℝ) ∧ slot 52 k fluidThetaSin < 2 ^ 51 := by
  obtain ⟨hU, hV⟩ := fluidThetaBase_approx
  have hb : (2 : ℕ) ^ 50 = 2 ^ (48 + 2) := rfl
  have hbr : (((2 : ℕ) ^ 50 : ℕ) : ℝ) = 2 ^ 50 := by norm_num
  rw [← hbr] at hU hV
  have h48 : (2 : ℕ) ^ 48 = 281474976710656 := by norm_num
  have happ : ∀ j : ℕ, j < 8192 → _ := fun j hj ↦
    rotationIterate_approx hb hU hV (k := j) (by omega)
  have hfit : ∀ j < 8192, (rotationIterate 48 (2 ^ 50) fluidThetaBase.1 fluidThetaBase.2 j).1 <
      2 ^ 52 ∧ (rotationIterate 48 (2 ^ 50) fluidThetaBase.1 fluidThetaBase.2 j).2 < 2 ^ 52 :=
    fun j hj ↦ ⟨(happ j hj).2.2.1.trans (by norm_num), (happ j hj).2.2.2.trans (by norm_num)⟩
  rw [fluidThetaCheck, Bool.and_eq_true, rotationRowsStrict_eq] at hθ
  rw [Nat.eq_of_beq_eq_true hθ.2, slot_rotationRows_snd hfit hk]
  obtain ⟨-, h2, -, h4⟩ := happ k hk
  rw [hbr] at h2
  exact ⟨h2, h4.trans_eq (by norm_num)⟩

/-- At the angular node `θ = (κ - 1) π / 4096` the stored cosine of index `k (κ - 1)` modulo
`8192` is within `2 ^ (-33)` of `cos (k θ)` for every frequency `k`. -/
theorem fluidThetaCos_node (hθ : fluidThetaCheck = true) {κ k : ℕ} :
    |(((slot 52 ((k * (κ + 8191)) % 8192) fluidThetaCos : ℕ) : ℝ) - 2 ^ 50) / 2 ^ 48 -
      Real.cos (k * (((κ : ℝ) - 1) * Real.pi / 4096))| ≤ 1 / 2 ^ 33 := by
  have hm : (k * (κ + 8191)) % 8192 < 8192 := Nat.mod_lt _ (by norm_num)
  obtain ⟨h, -⟩ := fluidThetaCos_approx hθ hm
  rw [fluidTheta_angle (Nat.mod_add_div _ _), Real.cos_add_int_mul_two_pi] at h
  exact abs_unbias_sub_le (by exact_mod_cast (by omega : (k * (κ + 8191)) % 8192 ≤ 8191)) h

/-- At `θ = (κ - 1) π / 4096`, the stored sine indexed modulo `8192` is within
`2 ^ (-33)` of `sin (k θ)` for every frequency `k`. -/
theorem fluidThetaSin_node (hθ : fluidThetaCheck = true) {κ k : ℕ} :
    |(((slot 52 ((k * (κ + 8191)) % 8192) fluidThetaSin : ℕ) : ℝ) - 2 ^ 50) / 2 ^ 48 -
      Real.sin (k * (((κ : ℝ) - 1) * Real.pi / 4096))| ≤ 1 / 2 ^ 33 := by
  have hm : (k * (κ + 8191)) % 8192 < 8192 := Nat.mod_lt _ (by norm_num)
  obtain ⟨h, -⟩ := fluidThetaSin_approx hθ hm
  rw [fluidTheta_angle (Nat.mod_add_div _ _), Real.sin_add_int_mul_two_pi] at h
  exact abs_unbias_sub_le (by exact_mod_cast (by omega : (k * (κ + 8191)) % 8192 ≤ 8191)) h

/-! ### Trigonometric rows -/

/-- The stored trigonometric rows are their definitions. -/
def fluidTrigRowsCheck (k : ℕ) : Bool :=
  Nat.beq (fluidTrigCosRowAt k) (fluidTrigCosRow k) &&
    (Nat.ble 302 k || Nat.beq (fluidTrigSinRowAt k) (fluidTrigSinRow k))

/-- Slot `κ` of a rebiased row of the table `t`, unbiased, is the stored entry of index
`k (κ - 1)` modulo `8192`. -/
private theorem signedSlot_rebiasedRow (t : ℕ) {k κ : ℕ} (hκ : κ < 2051) :
    signedSlot 128 κ (packSlots 128 2051 fun κ ↦
        Nat.sub (Nat.add (slot 52 (Nat.mod (Nat.mul k (Nat.add κ 8191)) 8192) t) (2 ^ 127))
          (2 ^ 50)) =
      (slot 52 ((k * (κ + 8191)) % 8192) t : ℤ) - 2 ^ 50 ∧
      packSlots 128 2051 (fun κ ↦
        Nat.sub (Nat.add (slot 52 (Nat.mod (Nat.mul k (Nat.add κ 8191)) 8192) t) (2 ^ 127))
          (2 ^ 50)) < 2 ^ (128 * 2051) := by
  have hsub : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ ↦ rfl
  have hadd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ ↦ rfl
  have hmul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ ↦ rfl
  have hmod : ∀ a b : ℕ, Nat.mod a b = a % b := fun _ _ ↦ rfl
  have h50 : (2 : ℕ) ^ 50 ≤ 2 ^ 127 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h52 : (2 : ℕ) ^ 52 ≤ 2 ^ 127 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h128 : (2 : ℕ) ^ 128 = 2 ^ 127 + 2 ^ 127 := by norm_num
  have hf : ∀ j < 2051,
      Nat.sub (Nat.add (slot 52 (Nat.mod (Nat.mul k (Nat.add j 8191)) 8192) t) (2 ^ 127))
        (2 ^ 50) < 2 ^ 128 := fun j _ ↦ by
    have := slot_lt 52 (Nat.mod (Nat.mul k (Nat.add j 8191)) 8192) t
    rw [hsub, hadd]
    omega
  refine ⟨?_, packSlots_lt hf⟩
  rw [signedSlot, slot_packed_eq hf, ite_eq_left hκ,
    show slotBias 128 = 2 ^ 127 from slotBias_succ 127, hsub, hadd, hadd, hmul, hmod]
  have hs := slot_lt 52 ((k * (κ + 8191)) % 8192) t
  have hle : 2 ^ 50 ≤ slot 52 ((k * (κ + 8191)) % 8192) t + 2 ^ 127 := by omega
  rw [Nat.cast_sub hle]
  push_cast
  ring

/-- Decoding a checked cosine row gives its stored angle-table entry, and the packed row
fits in `2051` slots of `128` bits. -/
theorem signedSlot_fluidTrigCosRowAt
    (hrows : ∀ k < 303, fluidTrigRowsCheck k = true) {k κ : ℕ} (hk : k < 303) (hκ : κ < 2051) :
    signedSlot 128 κ (fluidTrigCosRowAt k) =
      (slot 52 ((k * (κ + 8191)) % 8192) fluidThetaCos : ℤ) - 2 ^ 50 ∧
      fluidTrigCosRowAt k < 2 ^ (128 * 2051) := by
  have h := hrows k hk
  rw [fluidTrigRowsCheck, Bool.and_eq_true] at h
  rw [Nat.eq_of_beq_eq_true h.1, fluidTrigCosRow]
  exact signedSlot_rebiasedRow fluidThetaCos hκ

/-- Decoding a checked sine row gives its stored angle-table entry, and the packed row
fits in `2051` slots of `128` bits. -/
theorem signedSlot_fluidTrigSinRowAt
    (hrows : ∀ k < 303, fluidTrigRowsCheck k = true) {k κ : ℕ} (hk : k < 302) (hκ : κ < 2051) :
    signedSlot 128 κ (fluidTrigSinRowAt k) =
      (slot 52 ((k * (κ + 8191)) % 8192) fluidThetaSin : ℤ) - 2 ^ 50 ∧
      fluidTrigSinRowAt k < 2 ^ (128 * 2051) := by
  have h := hrows k (by omega)
  rw [fluidTrigRowsCheck, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
  rw [Nat.eq_of_beq_eq_true (h.2.resolve_left (by omega)), fluidTrigSinRow]
  exact signedSlot_rebiasedRow fluidThetaSin hκ

end NavierStokes.SpectralProfile
