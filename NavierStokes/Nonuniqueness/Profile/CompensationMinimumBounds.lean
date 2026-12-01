/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumCheck
public import NavierStokes.Nonuniqueness.Profile.CompensationMinimumCoefficientBounds
public import NavierStokes.Nonuniqueness.Profile.CompensationVertexBounds
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumTrig0
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumTrig1
public import
  NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumAngularRows0
public import
  NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumAngularRows1
public import
  NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumAngularRows2
public import CAS.Numerics.SeparableEvaluation

/-!
# Values of the compensation matrix on the fine grid

At the node `(t, θ) = ((ι - 2) π / 4096, (κ - 1) π / 4096)` the packed value of an entry, divided
by `2 ^ 96`, is within `35 / 2 ^ 28` of the entry `publishedCompensation.normalizedEntry`
(`compensationMinimumValues_approx`): the table gives the radial and angular basis values within
`1` of `2 ^ 28` times their values, the coefficients are within `1` of `2 ^ 40` times the
published ones, the two packed row combinations are exact once every entry fits its slot, and
`abs_separable_sub_le` bounds the error of the integer sums. Every packed value has absolute value
below `2 ^ 112` (`natAbs_signedSlot_compensationMinimumValues_le`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics Finset

/-! ### The cosine table -/

/-- The stored table approximates `2 ^ 28 cos (k π / 4096)` at every index, read modulo `8192`. -/
theorem compensationMinimumCos_approx (k : ℕ) :
    |(signedSlot 32 (k % 8192) compensationMinimumCosTable : ℝ) -
      2 ^ 28 * Real.cos (k * Real.pi / 4096)| ≤ 1 := by
  have heq : signedSlot 32 (k % 8192) compensationMinimumCosTable =
      (trigPi 2048 28 (k % 8192)).1 := by
    rcases lt_or_ge (k % 8192) 4096 with h | h
    · simpa using compensationMinimumCosTable_eq0 ⟨k % 8192, h⟩
    · have := compensationMinimumCosTable_eq1 ⟨k % 8192 - 4096, by omega⟩
      simpa [show 4096 + (k % 8192 - 4096) = k % 8192 by omega] using this
  rw [heq, show 8192 = 4 * 2048 by norm_num, trigPi_mod]
  have hs := (trigPi_sound 2048 28 (by norm_num) k).1
  rwa [show (k : ℝ) * Real.pi / (2 * ((2048 : ℕ) : ℝ)) = k * Real.pi / 4096 by push_cast; ring]
    at hs

/-- The signed value of a word of the table. -/
def compensationMinimumTrigValue (sine k : ℕ) : ℤ :=
  (compensationMinimumTrigWord sine k : ℤ) - slotBias 32

/-- The scale-`2^28` minimum-check cosine word approximates its phase within one unit, allowing any
specified whole-period offset. -/
theorem compensationMinimumTrigValue_cos (k a : ℕ) {φ : ℝ}
    (hφ : (k : ℝ) * Real.pi / 4096 = φ + a * (2 * Real.pi)) :
    |(compensationMinimumTrigValue 0 k : ℝ) - 2 ^ 28 * Real.cos φ| ≤ 1 := by
  have h := compensationMinimumCos_approx k
  rw [hφ, Real.cos_add_nat_mul_two_pi] at h
  have e : compensationMinimumTrigValue 0 k =
      signedSlot 32 (k % 8192) compensationMinimumCosTable := by
    simp [compensationMinimumTrigValue, compensationMinimumTrigWord, signedSlot]
    rfl
  rw [e]
  exact h

/-- The scale-`2^28` minimum-check sine word approximates its phase within one unit, allowing any
specified whole-period offset. -/
theorem compensationMinimumTrigValue_sin (k a : ℕ) {φ : ℝ}
    (hφ : (k : ℝ) * Real.pi / 4096 = φ + a * (2 * Real.pi)) :
    |(compensationMinimumTrigValue 1 k : ℝ) - 2 ^ 28 * Real.sin φ| ≤ 1 := by
  have h := compensationMinimumCos_approx (k + 6144)
  have hc : Real.cos (((k + 6144 : ℕ) : ℝ) * Real.pi / 4096) = Real.sin φ := by
    rw [show (((k + 6144 : ℕ) : ℝ) * Real.pi / 4096) =
        (φ + Real.pi / 2 + Real.pi) + a * (2 * Real.pi) by push_cast; linarith,
      Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_add_pi_div_two]
    ring
  rw [hc] at h
  have e : compensationMinimumTrigValue 1 k =
      signedSlot 32 ((k + 6144) % 8192) compensationMinimumCosTable := by
    simp [compensationMinimumTrigValue, compensationMinimumTrigWord, signedSlot]
    rfl
  rw [e]
  exact h

/-! ### Radial and angular basis values -/

/-- The radial node `t = (ι - 2) π / 4096`. -/
noncomputable def compensationMinimumRadialNode (ι : ℕ) : ℝ := ((ι : ℝ) - 2) * Real.pi / 4096

/-- The angular node `θ = (κ - 1) π / 4096`. -/
noncomputable def compensationMinimumAngularNode (κ : ℕ) : ℝ := ((κ : ℝ) - 1) * Real.pi / 4096

/-- The signed radial value of an entry at the radial node `ι`. -/
def compensationMinimumRadialValue (slot : Fin 6) (ι m : ℕ) : ℤ :=
  compensationMinimumTrigValue (compensationMinimumRadialSine slot)
    ((2 * m + 1 + compensationMinimumRadialSine slot) * (ι + 8190))

/-- Each minimum-check radial word approximates its exact compensation mode within one unit at scale
`2^28`. -/
theorem compensationMinimumRadialValue_approx (slot : Fin 6) (ι m : ℕ) :
    |(compensationMinimumRadialValue slot ι m : ℝ) -
      2 ^ 28 * compensationRadialMode slot m (compensationMinimumRadialNode ι)| ≤ 1 := by
  fin_cases slot <;>
    simp only [compensationMinimumRadialValue, compensationMinimumRadialSine, Fin.zero_eta,
      Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, add_zero, compensationRadialMode, compensationMinimumRadialNode]
  · exact compensationMinimumTrigValue_cos _ (2 * m + 1) (by push_cast; ring)
  · exact compensationMinimumTrigValue_cos _ (2 * m + 1) (by push_cast; ring)
  · exact compensationMinimumTrigValue_sin _ (2 * m + 1 + 1) (by push_cast; ring)
  · exact compensationMinimumTrigValue_cos _ (2 * m + 1) (by push_cast; ring)
  · exact compensationMinimumTrigValue_sin _ (2 * m + 1 + 1) (by push_cast; ring)
  · exact compensationMinimumTrigValue_sin _ (2 * m + 1 + 1) (by push_cast; ring)

/-- The signed angular value of an entry at the angular node `κ`. -/
def compensationMinimumAngularValue (slot : Fin 6) (l κ : ℕ) : ℤ :=
  compensationMinimumTrigValue (compensationMinimumAngularSine slot)
    (compensationAngularFrequencyNat slot l * (κ + 8191))

/-- Each minimum-check angular word approximates its exact compensation mode within one unit at
scale `2^28`. -/
theorem compensationMinimumAngularValue_approx (slot : Fin 6) (l κ : ℕ) :
    |(compensationMinimumAngularValue slot l κ : ℝ) -
      2 ^ 28 * compensationAngularMode slot l (compensationMinimumAngularNode κ)| ≤ 1 := by
  fin_cases slot <;>
    simp only [compensationMinimumAngularValue, compensationMinimumAngularSine,
      compensationAngularFrequencyNat, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, compensationAngularMode,
      compensationMinimumAngularNode]
  · exact compensationMinimumTrigValue_cos _ (2 * l) (by push_cast; ring)
  · exact compensationMinimumTrigValue_sin _ (2 * l + 2) (by push_cast; ring)
  · exact compensationMinimumTrigValue_sin _ (2 * l + 1) (by push_cast; ring)
  · exact compensationMinimumTrigValue_cos _ (2 * l) (by push_cast; ring)
  · exact compensationMinimumTrigValue_sin _ (2 * l + 2) (by push_cast; ring)
  · exact compensationMinimumTrigValue_cos _ (2 * l) (by push_cast; ring)

/-- Every minimum-check radial word has magnitude at most `2^28 + 1`. -/
theorem natAbs_compensationMinimumRadialValue_le (slot : Fin 6) (ι m : ℕ) :
    (compensationMinimumRadialValue slot ι m).natAbs ≤ 2 ^ 28 + 1 := by
  refine natAbs_le_of_abs_sub_le (compensationMinimumRadialValue_approx slot ι m) ?_
  exact abs_compensationRadialMode_le_one slot m _

/-- Every minimum-check angular word has magnitude at most `2^28 + 1`. -/
theorem natAbs_compensationMinimumAngularValue_le (slot : Fin 6) (l κ : ℕ) :
    (compensationMinimumAngularValue slot l κ).natAbs ≤ 2 ^ 28 + 1 := by
  refine natAbs_le_of_abs_sub_le (compensationMinimumAngularValue_approx slot l κ) ?_
  exact abs_compensationAngularMode_le_one slot l _

/-- The stored angular rows hold the signed angular values. -/
theorem compensationMinimumAngularRowAt_slot (slot : Fin 6) {l κ : ℕ} (hl : l < 150)
    (hκ : κ < 2051) :
    signedSlot 116 κ (compensationMinimumAngularRowAt (compensationMinimumAngularType slot) l) =
      compensationMinimumAngularValue slot l κ := by
  have hrow : ∃ r : Fin 6, compensationMinimumAngularRowAt (compensationMinimumAngularType slot) l =
      compensationMinimumAngularRow r l ∧
      compensationMinimumAngularSine r = compensationMinimumAngularSine slot ∧
      compensationAngularFrequencyNat r l = compensationAngularFrequencyNat slot l := by
    fin_cases slot
    · exact ⟨0, compensationMinimumAngularRows_eq0 ⟨l, hl⟩, rfl, rfl⟩
    · exact ⟨1, compensationMinimumAngularRows_eq1 ⟨l, hl⟩, rfl, rfl⟩
    · exact ⟨2, compensationMinimumAngularRows_eq2 ⟨l, hl⟩, rfl, rfl⟩
    · exact ⟨0, compensationMinimumAngularRows_eq0 ⟨l, hl⟩, rfl, rfl⟩
    · exact ⟨1, compensationMinimumAngularRows_eq1 ⟨l, hl⟩, rfl, rfl⟩
    · exact ⟨0, compensationMinimumAngularRows_eq0 ⟨l, hl⟩, rfl, rfl⟩
  obtain ⟨r, hr, hs, hf⟩ := hrow
  rw [hr]
  have h98 : slotBias 116 = 2 ^ 115 := slotBias_succ 115
  have h32 : slotBias 32 = 2 ^ 31 := slotBias_succ 31
  have hg : ∀ k < 2051, Nat.add
      (compensationMinimumTrigWord (compensationMinimumAngularSine r)
        (Nat.mul (compensationAngularFrequencyNat r l) (Nat.add k 8191)))
      (Nat.sub (slotBias 116) (slotBias 32)) < 2 ^ 116 := by
    intro k _
    have := slot_lt 32 (Nat.mod (Nat.add (Nat.mul (compensationAngularFrequencyNat r l)
      (Nat.add k 8191)) (Nat.mul 6144 (compensationMinimumAngularSine r))) 8192)
      compensationMinimumCosTable
    change compensationMinimumTrigWord _ _ + (slotBias 116 - slotBias 32) < _
    unfold compensationMinimumTrigWord
    rw [h98, h32]
    have h2 : (2 : ℕ) ^ 32 + 2 ^ 115 ≤ 2 ^ 116 + 2 ^ 31 := by norm_num
    have h3 : (2 : ℕ) ^ 31 ≤ 2 ^ 115 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  unfold compensationMinimumAngularRow
  rw [signedSlot, slot_packed_eq hg]
  simp only [hκ, ↓reduceIte]
  change ((compensationMinimumTrigWord _ _ + (slotBias 116 - slotBias 32) : ℕ) : ℤ) -
    slotBias 116 = _
  rw [compensationMinimumAngularValue, compensationMinimumTrigValue, h98, h32,
    Nat.cast_add, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by norm_num)), hs, hf]
  change ((compensationMinimumTrigWord _ (compensationAngularFrequencyNat slot l * (κ + 8191)) :
    ℕ) : ℤ) + _ - _ = _
  push_cast
  ring

/-! ### The two packed combinations -/

/-- The angular coefficients of an entry at a radial node. -/
def compensationMinimumRadialRow (slot : Fin 6) (ι : ℕ) : ℕ :=
  compensationMinimumRadialRowOf (compensationMinimumRadialSine slot) slot.val ι

/-- The angular coefficients at a radial node are the exact sums `∑ m, r m c m l`. -/
theorem compensationMinimumRadialRow_slot (slot : Fin 6) (ι : ℕ) {l : ℕ} (hl : l < 150) :
    signedSlot 80 l (compensationMinimumRadialRow slot ι) =
      ∑ m ∈ range 300, compensationMinimumRadialValue slot ι m *
        signedSlot 80 l (compensationMinimumCoefficientRowAt slot.val m) := by
  have h := signedSlot_packedRowCombination (w := 80) (q := 150) (n := 300) (α := slotBias 32)
    (s := compensationMinimumRadialWord (compensationMinimumRadialSine slot) ι)
    (rows := compensationMinimumCoefficientRowAt slot.val)
    (fun m _ ↦ slot_lt _ _ _) (fun k hk ↦ ?_) hl
  · exact h
  · refine fitsSlot_sum_mul (a := 2 ^ 28 + 1) (b := 2 ^ 40) (fun m _ ↦ ?_) (fun m hm ↦ ?_)
      (by norm_num)
    · exact natAbs_compensationMinimumRadialValue_le slot ι m
    · exact (compensationMinimumCoefficient_approx slot ⟨m, hm⟩ ⟨k, hk⟩).2

/-- Each of the 150 signed 80-bit minimum-check radial-row slots satisfies the 300-term bound with
coefficient scale `2^40`. -/
theorem natAbs_signedSlot_compensationMinimumRadialRow_le (slot : Fin 6) (ι : ℕ) {l : ℕ}
    (hl : l < 150) :
    (signedSlot 80 l (compensationMinimumRadialRow slot ι)).natAbs ≤
      300 * ((2 ^ 28 + 1) * 2 ^ 40) := by
  rw [compensationMinimumRadialRow_slot slot ι hl]
  have h : |∑ m ∈ range 300, compensationMinimumRadialValue slot ι m *
      signedSlot 80 l (compensationMinimumCoefficientRowAt slot.val m)| ≤
        ((300 * ((2 ^ 28 + 1) * 2 ^ 40) : ℕ) : ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ m ∈ range 300, |compensationMinimumRadialValue slot ι m *
        signedSlot 80 l (compensationMinimumCoefficientRowAt slot.val m)| ≤
          (((2 ^ 28 + 1) * 2 ^ 40 : ℕ) : ℤ) := by
      intro m hm
      have h1 := natAbs_compensationMinimumRadialValue_le slot ι m
      have h2 := (compensationMinimumCoefficient_approx slot ⟨m, mem_range.mp hm⟩ ⟨l, hl⟩).2
      have h1' : |compensationMinimumRadialValue slot ι m| ≤ 2 ^ 28 + 1 := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast h1
      have h2' : |signedSlot 80 l (compensationMinimumCoefficientRowAt slot.val m)| ≤ 2 ^ 40 := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast h2
      rw [abs_mul]
      calc _ ≤ (2 ^ 28 + 1) * 2 ^ 40 := mul_le_mul h1' h2' (abs_nonneg _) (by positivity)
        _ = (((2 ^ 28 + 1) * 2 ^ 40 : ℕ) : ℤ) := by push_cast
    refine (sum_le_sum hterm).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- The values of a radial node are the exact sums `∑ l, (∑ m, r m c m l) a l`. -/
theorem compensationMinimumValues_slot (slot : Fin 6) (ι : ℕ) {κ : ℕ} (hκ : κ < 2051) :
    signedSlot 116 κ (compensationMinimumValues slot ι) =
      ∑ l ∈ range 150, signedSlot 80 l (compensationMinimumRadialRow slot ι) *
        compensationMinimumAngularValue slot l κ := by
  have h := signedSlot_packedRowCombination_slots (wc := 80) (w := 116) (q := 2051) (n := 150)
    (coefficients := compensationMinimumRadialRow slot ι)
    (rows := compensationMinimumAngularRowAt (compensationMinimumAngularType slot))
    (fun l _ ↦ slot_lt _ _ _) (fun k hk ↦ ?_) hκ
  · rw [show compensationMinimumValues slot ι = packedRowCombination 116 2051 150 (slotBias 80)
        (fun l ↦ CAS.Numerics.slot 80 l (compensationMinimumRadialRow slot ι))
        (compensationMinimumAngularRowAt (compensationMinimumAngularType slot)) from rfl, h]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [compensationMinimumAngularRowAt_slot slot (mem_range.mp hl) hκ]
  · refine fitsSlot_sum_mul (a := 300 * ((2 ^ 28 + 1) * 2 ^ 40)) (b := 2 ^ 28 + 1)
      (fun l hl ↦ ?_) (fun l hl ↦ ?_) (by norm_num)
    · exact natAbs_signedSlot_compensationMinimumRadialRow_le slot ι hl
    · rw [compensationMinimumAngularRowAt_slot slot hl hk]
      exact natAbs_compensationMinimumAngularValue_le slot l k

/-- Every packed value has absolute value at most `150 · 300 (2 ^ 28 + 1) ^ 2 2 ^ 40 < 2 ^ 112`. -/
theorem natAbs_signedSlot_compensationMinimumValues_le (slot : Fin 6) (ι : ℕ) {κ : ℕ}
    (hκ : κ < 2051) :
    (signedSlot 116 κ (compensationMinimumValues slot ι)).natAbs ≤ 2 ^ 112 := by
  rw [compensationMinimumValues_slot slot ι hκ]
  have h : |∑ l ∈ range 150, signedSlot 80 l (compensationMinimumRadialRow slot ι) *
      compensationMinimumAngularValue slot l κ| ≤ ((2 ^ 112 : ℕ) : ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ l ∈ range 150, |signedSlot 80 l (compensationMinimumRadialRow slot ι) *
        compensationMinimumAngularValue slot l κ| ≤
          ((300 * ((2 ^ 28 + 1) * 2 ^ 40) * (2 ^ 28 + 1) : ℕ) : ℤ) := by
      intro l hl
      have h1 := natAbs_signedSlot_compensationMinimumRadialRow_le slot ι (mem_range.mp hl)
      have h2 := natAbs_compensationMinimumAngularValue_le slot l κ
      have h1' : |signedSlot 80 l (compensationMinimumRadialRow slot ι)| ≤
          ((300 * ((2 ^ 28 + 1) * 2 ^ 40) : ℕ) : ℤ) := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast h1
      have h2' : |compensationMinimumAngularValue slot l κ| ≤ ((2 ^ 28 + 1 : ℕ) : ℤ) := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast h2
      rw [abs_mul]
      calc _ ≤ ((300 * ((2 ^ 28 + 1) * 2 ^ 40) : ℕ) : ℤ) * ((2 ^ 28 + 1 : ℕ) : ℤ) :=
            mul_le_mul h1' h2' (abs_nonneg _) (by positivity)
        _ = _ := by push_cast
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    norm_num
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-! ### Values -/

/-- The bound `35 / 2 ^ 28` of the value error. -/
theorem compensationMinimum_separable_budget :
    (300 : ℕ) * (150 : ℕ) * ((1 + 1 / 2 ^ 28) * (1 + 1 / 2 ^ 28) / 2 ^ 40 : ℝ) +
      12 * ((1 + 1 / 2 ^ 28) / 2 ^ 28 + 1 / 2 ^ 28) ≤ 35 / 2 ^ 28 := by
  norm_num

/-- **Values.** The packed value of an entry at the node `(ι, κ)`, divided by `2 ^ 96`, is within
`35 / 2 ^ 28` of the entry at `(t, θ) = ((ι - 2) π / 4096, (κ - 1) π / 4096)`. -/
theorem compensationMinimumValues_approx (slot : Fin 6) (ι : ℕ) {κ : ℕ} (hκ : κ < 2051) :
    |(signedSlot 116 κ (compensationMinimumValues slot ι) : ℝ) / 2 ^ 96 -
      publishedCompensation.normalizedEntry slot (compensationMinimumRadialNode ι)
        (compensationMinimumAngularNode κ)| ≤ 35 / 2 ^ 28 := by
  set t := compensationMinimumRadialNode ι
  set θ := compensationMinimumAngularNode κ
  have hV : signedSlot 116 κ (compensationMinimumValues slot ι) =
      ∑ l : Fin 150, (∑ m : Fin 300, compensationMinimumRadialValue slot ι m.val *
        signedSlot 80 l.val (compensationMinimumCoefficientRowAt slot.val m.val)) *
          compensationMinimumAngularValue slot l.val κ := by
    rw [compensationMinimumValues_slot slot ι hκ, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [compensationMinimumRadialRow_slot slot ι l.isLt, ← Fin.sum_univ_eq_sum_range]
  have h := abs_separable_sub_le (publishedCompensation.coefficient slot)
    (fun m ↦ compensationRadialMode slot m t) (fun l ↦ compensationAngularMode slot l θ)
    (fun m l ↦ signedSlot 80 l.val (compensationMinimumCoefficientRowAt slot.val m.val))
    (fun m ↦ compensationMinimumRadialValue slot ι m.val)
    (fun l ↦ compensationMinimumAngularValue slot l.val κ) 40 28 28
    (publishedCompensation_entryBudget_le slot)
    (fun m ↦ abs_compensationRadialMode_le_one slot m t)
    (fun l ↦ abs_compensationAngularMode_le_one slot l θ)
    (fun m l ↦ (compensationMinimumCoefficient_approx slot m l).1)
    (fun m ↦ compensationMinimumRadialValue_approx slot ι m.val)
    (fun l ↦ compensationMinimumAngularValue_approx slot l.val κ)
  rw [show (2 : ℝ) ^ (40 + 28 + 28) = 2 ^ 96 by norm_num] at h
  rw [hV]
  refine (le_of_eq_of_le ?_ h).trans compensationMinimum_separable_budget
  rfl

end NavierStokes.SpectralProfile
