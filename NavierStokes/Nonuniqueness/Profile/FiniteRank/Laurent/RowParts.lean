/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.RowSpec
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Bridge

/-!
# Symmetry, parity and bounds of the cosine parts

The rounded Laurent coefficients depend on the index only through the frequency, so they are
symmetric, and they vanish off the parity of their kind (`laurentCoeffInt_symm`,
`laurentCoeffInt_parity`). When the coefficient rows of the program are these coefficients, every
cosine part is symmetric and of the parity of its kind (`cosPartVal_symm`, `cosPartVal_parity`),
and passing guard checks bound the parts (`rowParts_of_guards`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open CAS.Numerics Finset

/-- The parity of the frequencies of the kind `κ`. -/
def kindParity (κ : ℕ) : ℕ :=
  match κ with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 0
  | 4 => 1
  | _ => 0

/-- Reflecting a Laurent slot across the window center preserves its absolute frequency. -/
theorem freqOf_symm {T i : ℕ} (hi : i ≤ 2 * T) : freqOf T (2 * T - i) = freqOf T i := by
  unfold freqOf; split_ifs <;> omega

/-- The rounded integer Laurent coefficients are symmetric about the window center. -/
theorem laurentCoeffInt_symm (L T q κ l : ℕ) {i : ℕ} (hi : i ≤ 2 * T) :
    laurentCoeffInt L T q κ l (2 * T - i) = laurentCoeffInt L T q κ l i := by
  unfold laurentCoeffInt laurentCoeffNat
  rw [freqOf_symm hi]

/-- A nonzero cosine numerator has the frequency parity specified by its angular kind. -/
theorem cosNumer_parity {L κ l f : ℕ} (h : cosNumer L κ l f ≠ 0) : f % 2 = kindParity κ := by
  unfold cosNumer at h
  rcases κ with _ | _ | _ | _ | _ | κ <;> simp only [kindParity] <;> split_ifs at h with hf <;>
    first | omega | exact absurd rfl h

/-- A nonzero rounded Laurent coefficient has absolute-frequency parity specified by its angular
kind. -/
theorem laurentCoeffInt_parity {L T q κ l i : ℕ} (h : laurentCoeffInt L T q κ l i ≠ 0) :
    freqOf T i % 2 = kindParity κ := by
  refine cosNumer_parity (L := L) (l := l) fun h0 ↦ h ?_
  unfold laurentCoeffInt laurentCoeffNat roundNat
  rw [h0]
  have hd : 0 < 2 * cosDenom L κ * kindScale κ l :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (cosDenom_pos L κ)) (kindScale_pos κ l)
  simp only [mul_zero, zero_mul, Nat.zero_add]
  rw [Nat.div_eq_of_lt (by omega)]
  simp

namespace LaurentKernel

variable {K : LaurentKernel} {Dmax Lmax : ℕ}

/-- The parity of the indices of the cosine part `v`. -/
def partParity (v : ℕ) : ℕ := kindParity (groupKind (partGroup v).1 (partGroup v).2)

/-- The coefficient rows of the program are the rounded Laurent coefficients. -/
def LamRows (K : LaurentKernel) (qΛ : ℕ) : Prop :=
  ∀ g < 6, ∀ t < groupSize g, ∀ l < K.L, ∀ i < K.q,
    K.lamVal g l (K.q * t + i) = laurentCoeffInt K.L K.T qΛ (groupKind g t) l i

/-- Specified Laurent coefficient rows make each decoded cosine part symmetric about its window
center. -/
theorem cosPartVal_symm {qΛ : ℕ} (hlam : K.LamRows qΛ) (a v j : ℕ) {i : ℕ} (hi : i < K.q) :
    K.cosPartVal a v j (2 * K.T - i) = K.cosPartVal a v j i := by
  have hq : K.q = 2 * K.T + 1 := rfl
  obtain ⟨hg, ht⟩ := partGroup_lt v
  rw [cosPartVal_eq, cosPartVal_eq]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hlam _ hg _ ht l l.isLt _ (by omega), hlam _ hg _ ht l l.isLt i hi,
    laurentCoeffInt_symm _ _ _ _ _ (by omega)]

/-- With an even cosine window, every nonzero cosine-part slot has the parity specified by its
factor. -/
theorem cosPartVal_parity {qΛ : ℕ} (hlam : K.LamRows qΛ) (hT : K.T % 2 = 0) (a v j : ℕ)
    {i : ℕ} (hi : i < K.q) (h : K.cosPartVal a v j i ≠ 0) : i % 2 = partParity v := by
  obtain ⟨hg, ht⟩ := partGroup_lt v
  rw [cosPartVal_eq] at h
  have hs : ∑ l : Fin K.L, K.stageOneVal a (groupArray (partGroup v).1)
      (groupBeta (partGroup v).1) (K.L * j + l) / 2 ^ K.r₁ *
        K.lamVal (partGroup v).1 l (K.q * (partGroup v).2 + i) ≠ 0 := by
    intro h0
    rw [h0, Int.zero_ediv] at h
    exact h rfl
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [hlam _ hg _ ht l l.isLt i hi] at hl
  have hp := laurentCoeffInt_parity (right_ne_zero_of_mul hl)
  unfold partParity
  rw [← hp]
  have hq : K.q = 2 * K.T + 1 := rfl
  unfold freqOf
  split_ifs <;> omega

/-- The guard bound of the part `v`; the swirl `2` shares the part `9`. -/
def guardBound (g : ℕ → ℕ) (v : ℕ) : ℕ := slotBias (g (if v = 2 then 9 else v))

/-- **The parts of a row** from the coefficient rows and passing guard checks. -/
theorem rowParts_of_guards (hK : K.Valid Dmax Lmax) {qΛ : ℕ} (hlam : K.LamRows qΛ)
    (hT : K.T % 2 = 0) {g : ℕ → ℕ} (hgW : ∀ v < 10, g v < K.W) {a : ℕ}
    (hguard : ∀ v < 10, v ≠ 2 → ∀ j < K.F,
      signedGuardCheck K.W (g v) K.q (K.cosPart a v j) = true) :
    RowParts K a (guardBound g) partParity := by
  refine ⟨fun v hv j hj i hi ↦ ?_, fun v _ j _ i hi ↦ cosPartVal_symm hlam a v j hi,
    fun v _ j _ i hi h ↦ cosPartVal_parity hlam hT a v j hi h⟩
  have key : ∀ w < 10, w ≠ 2 → |K.cosPartVal a w j i| ≤ slotBias (g w) := by
    intro w hw hw2
    rw [← signedSlot_cosPart hK a w hj hi, Int.abs_eq_natAbs]
    exact_mod_cast natAbs_signedSlot_le_of_signedGuardCheck (hgW w hw) (hguard w hw hw2 j hj) hi
  unfold guardBound
  by_cases h2 : v = 2
  · subst h2
    rw [ite_eq_left rfl]
    exact key 9 (by norm_num) (by norm_num)
  · rw [ite_eq_right h2]
    exact key v hv h2

end LaurentKernel

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
