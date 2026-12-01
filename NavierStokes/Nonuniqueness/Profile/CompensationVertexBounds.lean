/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompensationVertexCheck
public import NavierStokes.Nonuniqueness.Profile.CompensationVertexCoefficientBounds
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexTrig
public import
  NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexAngularRows0
public import
  NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexAngularRows1
public import
  NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexAngularRows2
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationRadialBounds
public import NavierStokes.Nonuniqueness.Profile.CompensationDerivativeBounds
public import CAS.Numerics.SeparableEvaluation

/-!
# Vertex values of the compensation matrix

At the vertex `(ρ, θ) = (i / 512, (π / 2) (j / 1024))` the packed value of an entry, divided by
`2 ^ 80`, is within `1 / 80000` of the entry `publishedCompensation.normalizedEntry` at the
spectral point `(π / 2 · i / 512, π / 2 · j / 1024)` (`compensationVertexValues_approx`):

* the stored table gives the radial and angular basis values within `1` of `2 ^ 24` times
  their values (`trigPi_sound`), and the stored coefficients are within `1` of `2 ^ 32` times
  the published ones (`compensationVertexCoefficient_approx`);
* the two packed row combinations are the exact integer sums once every entry fits its slot
  (`signedSlot_packedRowCombination`), which the a priori bounds `2 ^ 24 + 1` and `2 ^ 32` on the
  factors ensure;
* `abs_separable_sub_le` bounds the error of the integer sums.

A passing vertex test therefore gives the quadratic-form bound `287 / 64 + 3 / 80000` for the
compensation matrix at every vertex of a checked radial node (`compensationVertex_quadForm_le`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics Finset

/-! ### Basis values from the stored table -/

/-- The stored table approximates `2 ^ 24` times cosine and sine at every phase `n π / 2048`. -/
theorem compensationVertexTrig_approx (n : ℕ) :
    TrigApprox 24 (signedSlot 32 (2 * (n % 4096)) compensationVertexTrigTable,
      signedSlot 32 (2 * (n % 4096) + 1) compensationVertexTrigTable) (n * Real.pi / 2048) := by
  have h := compensationVertexTrigTable_eq ⟨n % 4096, Nat.mod_lt _ (by norm_num)⟩
  rw [h.1, h.2]
  have hmod : trigPi 1024 24 (n % 4096) = trigPi 1024 24 n := trigPi_mod 1024 24 n
  rw [hmod]
  have hs := trigPi_sound 1024 24 (by norm_num) n
  rw [show (n : ℝ) * Real.pi / (2 * (1024 : ℕ)) = n * Real.pi / 2048 by push_cast; ring] at hs
  exact hs

/-- The vertex cosine word uses signed 32-bit slots at scale `2^24` and has error at most one unit
on the `π/2048` mesh. -/
theorem compensationVertexTrig_cos {n : ℕ} {φ : ℝ} (hφ : (n : ℝ) * Real.pi / 2048 = φ) :
    |(signedSlot 32 (2 * (n % 4096)) compensationVertexTrigTable : ℝ) - 2 ^ 24 * Real.cos φ| ≤
      1 := by
  rw [← hφ]
  exact (compensationVertexTrig_approx n).1

/-- The vertex sine word uses signed 32-bit slots at scale `2^24` and has error at most one unit on
the `π/2048` mesh. -/
theorem compensationVertexTrig_sin {n : ℕ} {φ : ℝ} (hφ : (n : ℝ) * Real.pi / 2048 = φ) :
    |(signedSlot 32 (2 * (n % 4096) + 1) compensationVertexTrigTable : ℝ) -
      2 ^ 24 * Real.sin φ| ≤ 1 := by
  rw [← hφ]
  exact (compensationVertexTrig_approx n).2

/-- The signed radial value of an entry at the radial node `i`: `2 ^ 24` times its radial basis
function, within `1`. -/
def compensationVertexRadialValue (slot : Fin 6) (i m : ℕ) : ℤ :=
  signedSlot 32
    (2 * ((2 * m + 1 + compensationVertexRadialSine slot) * (2 * i) % 4096) +
      compensationVertexRadialSine slot) compensationVertexTrigTable

/-- Each radial vertex word approximates its compensation mode on the 512-panel quadrant mesh within
one unit at scale `2^24`. -/
theorem compensationVertexRadialValue_approx (slot : Fin 6) (i m : ℕ) :
    |(compensationVertexRadialValue slot i m : ℝ) -
      2 ^ 24 * compensationRadialMode slot m (Real.pi / 2 * ((i : ℝ) / 512))| ≤ 1 := by
  fin_cases slot <;>
    simp only [compensationVertexRadialValue, compensationVertexRadialSine, Fin.zero_eta,
      Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, add_zero, compensationRadialMode, Nat.succ_eq_add_one, Nat.reduceAdd]
  · exact compensationVertexTrig_cos (by push_cast; ring)
  · exact compensationVertexTrig_cos (by push_cast; ring)
  · exact compensationVertexTrig_sin (by push_cast; ring)
  · exact compensationVertexTrig_cos (by push_cast; ring)
  · exact compensationVertexTrig_sin (by push_cast; ring)
  · exact compensationVertexTrig_sin (by push_cast; ring)

/-- The signed angular value of an entry at the angular node `j`: `2 ^ 24` times its angular
basis function, within `1`. -/
def compensationVertexAngularValue (slot : Fin 6) (l j : ℕ) : ℤ :=
  signedSlot 32
    (2 * (compensationAngularFrequencyNat slot l * j % 4096) +
      compensationVertexAngularSine slot) compensationVertexTrigTable

/-- Each angular vertex word approximates its compensation mode on the 1024-panel quadrant mesh
within one unit at scale `2^24`. -/
theorem compensationVertexAngularValue_approx (slot : Fin 6) (l j : ℕ) :
    |(compensationVertexAngularValue slot l j : ℝ) -
      2 ^ 24 * compensationAngularMode slot l (Real.pi / 2 * ((j : ℝ) / 1024))| ≤ 1 := by
  fin_cases slot <;>
    simp only [compensationVertexAngularValue, compensationAngularFrequencyNat,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, compensationVertexAngularSine,
      add_zero, compensationAngularMode]
  · exact compensationVertexTrig_cos (by push_cast; ring)
  · exact compensationVertexTrig_sin (by push_cast; ring)
  · exact compensationVertexTrig_sin (by push_cast; ring)
  · exact compensationVertexTrig_cos (by push_cast; ring)
  · exact compensationVertexTrig_sin (by push_cast; ring)
  · exact compensationVertexTrig_cos (by push_cast; ring)

/-- The stored angular rows hold the signed angular values. -/
theorem compensationVertexAngularRowAt_slot (slot : Fin 6) {l j : ℕ} (hl : l < 150)
    (hj : j < 1025) :
    signedSlot 98 j (compensationVertexAngularRowAt (compensationVertexAngularType slot) l) =
      compensationVertexAngularValue slot l j := by
  have hrow : compensationVertexAngularRowAt (compensationVertexAngularType slot) l =
      compensationVertexAngularRow slot l := by
    fin_cases slot
    · exact compensationVertexAngularRows_eq0 ⟨l, hl⟩
    · exact compensationVertexAngularRows_eq1 ⟨l, hl⟩
    · exact compensationVertexAngularRows_eq2 ⟨l, hl⟩
    · exact compensationVertexAngularRows_eq0 ⟨l, hl⟩
    · exact compensationVertexAngularRows_eq1 ⟨l, hl⟩
    · exact compensationVertexAngularRows_eq0 ⟨l, hl⟩
  rw [hrow]
  have hg : ∀ k < 1025, Nat.add
      (CAS.Numerics.slot 32
        (2 * (compensationAngularFrequencyNat slot l * k % 4096) +
          compensationVertexAngularSine slot) compensationVertexTrigTable)
      (Nat.sub (slotBias 98) (slotBias 32)) < 2 ^ 98 := by
    intro k _
    have := slot_lt 32
      (2 * (compensationAngularFrequencyNat slot l * k % 4096) +
        compensationVertexAngularSine slot) compensationVertexTrigTable
    change _ + (slotBias 98 - slotBias 32) < _
    rw [show slotBias 98 = 2 ^ 97 from slotBias_succ 97,
      show slotBias 32 = 2 ^ 31 from slotBias_succ 31]
    have h1 : (2 : ℕ) ^ 31 ≤ 2 ^ 97 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have h2 : (2 : ℕ) ^ 32 + 2 ^ 97 ≤ 2 ^ 98 + 2 ^ 31 := by norm_num
    omega
  unfold compensationVertexAngularRow
  rw [signedSlot, slot_packed_eq hg]
  simp only [hj, ↓reduceIte]
  change ((CAS.Numerics.slot 32 _ compensationVertexTrigTable +
    (slotBias 98 - slotBias 32) : ℕ) : ℤ) - slotBias 98 = _
  rw [compensationVertexAngularValue, signedSlot, show slotBias 98 = 2 ^ 97 from slotBias_succ 97,
    show slotBias 32 = 2 ^ 31 from slotBias_succ 31,
    Nat.cast_add, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (by norm_num))]
  push_cast
  ring

/-! ### The two packed combinations -/

/-- Every radial vertex word has magnitude at most `2^24 + 1`. -/
theorem natAbs_compensationVertexRadialValue_le (slot : Fin 6) (i m : ℕ) :
    (compensationVertexRadialValue slot i m).natAbs ≤ 2 ^ 24 + 1 := by
  refine natAbs_le_of_abs_sub_le (compensationVertexRadialValue_approx slot i m) ?_
  unfold compensationRadialMode
  fin_cases slot <;> simp [Real.abs_cos_le_one, Real.abs_sin_le_one]

/-- Every angular vertex word has magnitude at most `2^24 + 1`. -/
theorem natAbs_compensationVertexAngularValue_le (slot : Fin 6) (l j : ℕ) :
    (compensationVertexAngularValue slot l j).natAbs ≤ 2 ^ 24 + 1 := by
  refine natAbs_le_of_abs_sub_le (compensationVertexAngularValue_approx slot l j) ?_
  exact abs_compensationAngularMode_le_one slot l _

/-- The angular coefficients at a radial node are the exact sums `∑ m, r m c m l`. -/
theorem compensationVertexRadialRow_slot (slot : Fin 6) (i : ℕ) {l : ℕ} (hl : l < 150) :
    signedSlot 66 l (compensationVertexRadialRow slot i) =
      ∑ m ∈ range 300, compensationVertexRadialValue slot i m *
        signedSlot 66 l (compensationVertexCoefficientRowAt slot.val m) := by
  have h := signedSlot_packedRowCombination (w := 66) (q := 150) (n := 300) (α := slotBias 32)
    (s := compensationVertexRadialWord (compensationVertexRadialSine slot) i)
    (rows := compensationVertexCoefficientRowAt slot.val)
    (fun m _ ↦ slot_lt _ _ _) (fun k hk ↦ ?_) hl
  · exact h
  · refine fitsSlot_sum_mul (a := 2 ^ 24 + 1) (b := 2 ^ 32) (fun m _ ↦ ?_) (fun m hm ↦ ?_)
      (by norm_num)
    · exact natAbs_compensationVertexRadialValue_le slot i m
    · exact (compensationVertexCoefficient_approx slot ⟨m, hm⟩ ⟨k, hk⟩).2

/-- Each of the 150 signed 66-bit vertex radial-row slots satisfies the 300-term bound with
coefficient scale `2^32`. -/
theorem natAbs_signedSlot_compensationVertexRadialRow_le (slot : Fin 6) (i : ℕ) {l : ℕ}
    (hl : l < 150) :
    (signedSlot 66 l (compensationVertexRadialRow slot i)).natAbs ≤
      300 * ((2 ^ 24 + 1) * 2 ^ 32) := by
  rw [compensationVertexRadialRow_slot slot i hl]
  have h : |∑ m ∈ range 300, compensationVertexRadialValue slot i m *
      signedSlot 66 l (compensationVertexCoefficientRowAt slot.val m)| ≤
        ((300 * ((2 ^ 24 + 1) * 2 ^ 32) : ℕ) : ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ m ∈ range 300, |compensationVertexRadialValue slot i m *
        signedSlot 66 l (compensationVertexCoefficientRowAt slot.val m)| ≤
          (((2 ^ 24 + 1) * 2 ^ 32 : ℕ) : ℤ) := by
      intro m hm
      have h1 := natAbs_compensationVertexRadialValue_le slot i m
      have h2 := (compensationVertexCoefficient_approx slot ⟨m, mem_range.mp hm⟩ ⟨l, hl⟩).2
      have h1' : |compensationVertexRadialValue slot i m| ≤ 2 ^ 24 + 1 := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast h1
      have h2' : |signedSlot 66 l (compensationVertexCoefficientRowAt slot.val m)| ≤ 2 ^ 32 := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast h2
      rw [abs_mul]
      calc _ ≤ (2 ^ 24 + 1) * 2 ^ 32 := mul_le_mul h1' h2' (abs_nonneg _) (by positivity)
        _ = (((2 ^ 24 + 1) * 2 ^ 32 : ℕ) : ℤ) := by push_cast
    refine (sum_le_sum hterm).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- The vertex values of a radial node are the exact sums `∑ l, (∑ m, r m c m l) a l`. -/
theorem compensationVertexValues_slot (slot : Fin 6) (i : ℕ) {j : ℕ} (hj : j < 1025) :
    signedSlot 98 j (compensationVertexValues slot i) =
      ∑ l ∈ range 150, signedSlot 66 l (compensationVertexRadialRow slot i) *
        compensationVertexAngularValue slot l j := by
  have h := signedSlot_packedRowCombination_slots (wc := 66) (w := 98) (q := 1025) (n := 150)
    (coefficients := compensationVertexRadialRow slot i)
    (rows := compensationVertexAngularRowAt (compensationVertexAngularType slot))
    (fun l _ ↦ slot_lt _ _ _) (fun k hk ↦ ?_) hj
  · rw [show compensationVertexValues slot i = packedRowCombination 98 1025 150 (slotBias 66)
        (fun l ↦ CAS.Numerics.slot 66 l (compensationVertexRadialRow slot i))
        (compensationVertexAngularRowAt (compensationVertexAngularType slot)) from rfl, h]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [compensationVertexAngularRowAt_slot slot (mem_range.mp hl) hj]
  · refine fitsSlot_sum_mul (a := 300 * ((2 ^ 24 + 1) * 2 ^ 32)) (b := 2 ^ 24 + 1)
      (fun l hl ↦ ?_) (fun l hl ↦ ?_) (by norm_num)
    · exact natAbs_signedSlot_compensationVertexRadialRow_le slot i hl
    · rw [compensationVertexAngularRowAt_slot slot hl hk]
      exact natAbs_compensationVertexAngularValue_le slot l k

/-! ### Vertex values and the vertex bound -/

/-- Every entry of the published compensation has absolute coefficient sum below `12`. -/
theorem publishedCompensation_entryBudget_le (slot : Fin 6) :
    ∑ m : Fin 300, ∑ l : Fin 150, |publishedCompensation.coefficient slot m l| ≤ 12 := by
  have h := publishedCompensation_radialDerivativeBudget_eq_moment 0 slot
  simp only [Fin.val_zero, CompensationCoefficients.radialDerivativeBudget, pow_zero,
    mul_one] at h
  rw [h]
  fin_cases slot <;>
    simp [publishedCompensationRadialMoment, publishedCompensationRadialMomentsA11,
      publishedCompensationRadialMomentsA12, publishedCompensationRadialMomentsA13,
      publishedCompensationRadialMomentsA22, publishedCompensationRadialMomentsA23,
      publishedCompensationRadialMomentsA33] <;> norm_num

/-- **Vertex values.** The packed value of an entry at the vertex `(i, j)`, divided by `2 ^ 80`,
is within `1 / 80000` of the entry at the spectral point `(π / 2 · i / 512, π / 2 · j / 1024)`. -/
theorem compensationVertexValues_approx (slot : Fin 6) (i : ℕ) {j : ℕ} (hj : j < 1025) :
    |(signedSlot 98 j (compensationVertexValues slot i) : ℝ) / 2 ^ 80 -
      publishedCompensation.normalizedEntry slot (Real.pi / 2 * ((i : ℝ) / 512))
        (Real.pi / 2 * ((j : ℝ) / 1024))| ≤ 1 / 80000 := by
  set t := Real.pi / 2 * ((i : ℝ) / 512)
  set θ := Real.pi / 2 * ((j : ℝ) / 1024)
  have hV : signedSlot 98 j (compensationVertexValues slot i) =
      ∑ l : Fin 150, (∑ m : Fin 300, compensationVertexRadialValue slot i m.val *
        signedSlot 66 l.val (compensationVertexCoefficientRowAt slot.val m.val)) *
          compensationVertexAngularValue slot l.val j := by
    rw [compensationVertexValues_slot slot i hj, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [compensationVertexRadialRow_slot slot i l.isLt, ← Fin.sum_univ_eq_sum_range]
  have h := abs_separable_sub_le (publishedCompensation.coefficient slot)
    (fun m ↦ compensationRadialMode slot m t) (fun l ↦ compensationAngularMode slot l θ)
    (fun m l ↦ signedSlot 66 l.val (compensationVertexCoefficientRowAt slot.val m.val))
    (fun m ↦ compensationVertexRadialValue slot i m.val)
    (fun l ↦ compensationVertexAngularValue slot l.val j) 32 24 24
    (publishedCompensation_entryBudget_le slot)
    (fun m ↦ abs_compensationRadialMode_le_one slot m t)
    (fun l ↦ abs_compensationAngularMode_le_one slot l θ)
    (fun m l ↦ (compensationVertexCoefficient_approx slot m l).1)
    (fun m ↦ compensationVertexRadialValue_approx slot i m.val)
    (fun l ↦ compensationVertexAngularValue_approx slot l.val j)
  rw [show (2 : ℝ) ^ (32 + 24 + 24) = 2 ^ 80 by norm_num] at h
  rw [hV]
  refine (le_of_eq_of_le ?_ h).trans (by norm_num)
  rfl

/-- The vertex test at a vertex of a checked radial node bounds the quadratic form of the packed
values by `287 / 64 · 2 ^ 80`. -/
theorem compensationVertex_values_quadForm_le {i : ℕ} (hnode : compensationVertexNodeCheck i = true)
    {j : ℕ} (hj : j < 1025) (v : Fin 3 → ℝ) :
    ∑ a, ∑ b, symmetricMatrixFromSix
        (fun s ↦ (signedSlot 98 j (compensationVertexValues s i) : ℝ)) a b * v a * v b ≤
      (287 * 2 ^ 74) * ∑ a, v a ^ 2 := by
  have hc := natAll_spec hnode (j := j / 32) (by omega)
  have hk := natAll_spec hc (j := j % 32) (Nat.mod_lt j (by norm_num))
  simp only [slot_slot_mul (Nat.mod_lt j (by norm_num : 0 < 32)), Nat.div_add_mod,
    compensationVertexCheck] at hk
  have hpsd := quadForm_nonneg_of_sylvester3SlotCheck hk v
  have hβ : slotBias 98 = 2 ^ 97 := slotBias_succ 97
  have hT : compensationVertexThreshold = 287 * 2 ^ 74 := Nat.shiftLeft_eq 287 74
  have hdiag : ∀ s : Fin 6, ((Nat.sub (Nat.add (Nat.add (slotBias 98) (slotBias 98))
      compensationVertexThreshold)
        (CAS.Numerics.slot 98 j (compensationVertexValues s i)) : ℕ) : ℝ) -
        ((slotBias 98 : ℕ) : ℝ) =
      287 * 2 ^ 74 - (signedSlot 98 j (compensationVertexValues s i) : ℝ) := by
    intro s
    have h1 := slot_lt 98 j (compensationVertexValues s i)
    rw [Nat.sub_eq, Nat.add_eq, Nat.add_eq, hβ, hT, Nat.cast_sub (by omega), signedSlot, hβ]
    push_cast
    ring
  have hoff : ∀ s : Fin 6, ((Nat.sub (Nat.add (slotBias 98) (slotBias 98))
        (CAS.Numerics.slot 98 j (compensationVertexValues s i)) : ℕ) : ℝ) -
        ((slotBias 98 : ℕ) : ℝ) = -(signedSlot 98 j (compensationVertexValues s i) : ℝ) := by
    intro s
    have h1 := slot_lt 98 j (compensationVertexValues s i)
    rw [Nat.sub_eq, Nat.add_eq, hβ, Nat.cast_sub (by omega), signedSlot, hβ]
    push_cast
    ring
  rw [hdiag 0, hdiag 3, hdiag 5, hoff 1, hoff 2, hoff 4] at hpsd
  rw [quadForm_symmetricMatrixFromSix_eq_sum]
  simp only [symmetricSixWeight, Fin.isValue, Fin.sum_univ_six, Matrix.cons_val,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const] at hpsd ⊢
  linarith

/-- **Vertex bound.** At every vertex of a checked radial node the quadratic form of the
compensation matrix is at most `287 / 64 + 3 / 80000` times `|v| ^ 2`. -/
theorem compensationVertex_quadForm_le {i : ℕ} (hnode : compensationVertexNodeCheck i = true)
    {j : ℕ} (hj : j < 1025) (v : Fin 3 → ℝ) :
    ∑ a, ∑ b, symmetricMatrixFromSix (fun s ↦ publishedCompensation.normalizedEntry s
        (Real.pi / 2 * ((i : ℝ) / 512)) (Real.pi / 2 * ((j : ℝ) / 1024))) a b * v a * v b ≤
      (287 / 64 + 3 / 80000) * ∑ a, v a ^ 2 := by
  set t := Real.pi / 2 * ((i : ℝ) / 512)
  set θ := Real.pi / 2 * ((j : ℝ) / 1024)
  set Y : Fin 6 → ℝ := fun s ↦ (signedSlot 98 j (compensationVertexValues s i) : ℝ)
  have h1 := compensationVertex_values_quadForm_le hnode hj v
  have he : ∀ s : Fin 6, |publishedCompensation.normalizedEntry s t θ - Y s / 2 ^ 80| ≤
      1 / 80000 := fun s ↦ by
    rw [abs_sub_comm]
    exact compensationVertexValues_approx s i hj
  have hE := CAS.Analysis.Matrix.abs_quadForm_le_of_abs_le (ε := 1 / 80000)
    (R := symmetricMatrixFromSix fun s ↦ publishedCompensation.normalizedEntry s t θ - Y s / 2 ^ 80)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> exact he _) v
  rw [quadForm_symmetricMatrixFromSix_eq_sum] at h1 hE ⊢
  rw [abs_le] at hE
  simp only [symmetricSixWeight, Fin.isValue, Fin.sum_univ_six, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fintype.card_fin, Fin.sum_univ_three] at h1 hE ⊢
  nlinarith [hE.2, h1]

end NavierStokes.SpectralProfile
