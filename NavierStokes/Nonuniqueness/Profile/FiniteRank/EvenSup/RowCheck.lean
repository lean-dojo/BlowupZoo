/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.CombinedFieldRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.ThetaWide
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionCertificate
public import CAS.Numerics.SuffixSlots
public import CAS.Numerics.MatrixPositivity

/-!
# The vertex checks of the pointwise map norm

At the `β` node `a π / 1212` the factor rows of the three velocity tables of the 19 combined
fields carry their values at the `θ` nodes `b π / 1224` (`supFactorRow`, slots of width `300`
over `2^220`). `supRowCheck a st T` checks that the sum of the 57 squared slots is at most `T`
at every node `b ≤ 612` with `st ∣ b` (`sum_sq_signedSlot_le_of_supRowCheck`), and
`sum_sq_velocityTrig_le_of_supRowCheck` turns this into a bound of the sum of the squared values
of the velocity tables of the combined fields at the vertex.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

open Finset CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction NavierStokes.SpectralProfile

/-- The factor row of the velocity table `v < 3` of the combined field `k` at the `β` node `a`. -/
def supFactorRow (a k v : ℕ) : ℕ :=
  interactionFactorRow 606 300 150 trigTableLiteral606 a 175 300 612 (supRad k) (supPol k)
    (supSw k) thetaWideStored v

/-- The window of the slots `32 c` to `32 c + 31` of a factor row. -/
def supChunk (a k v c : ℕ) : ℕ := slotWindow 300 (32 * c) 32 (supFactorRow a k v)

/-- The square of slot `o` of a window. -/
def supSq (a k v c o : ℕ) : ℕ :=
  Nat.mul (biasedAbs (2 ^ 299) (slot 300 o (supChunk a k v c)))
    (biasedAbs (2 ^ 299) (slot 300 o (supChunk a k v c)))

/-- The sum of the 57 squared slots at the node `32 c + o`. -/
def supNodeSum (a c o : ℕ) : ℕ :=
  natSum 19 fun k ↦ Nat.add (supSq a k 0 c o) (Nat.add (supSq a k 1 c o) (supSq a k 2 c o))

/-- The check of the nodes `b ≤ 612` with `st ∣ b` of the `β` row `a` against `T`. -/
def supRowCheck (a st T : ℕ) : Bool :=
  natAll 20 fun c ↦ natAll 32 fun o ↦
    Nat.blt 612 (32 * c + o) || !Nat.beq ((32 * c + o) % st) 0 || Nat.ble (supNodeSum a c o) T

/-- Squaring the biased magnitude of a slot in a 32-slot window equals the square of the signed
300-bit slot in the full factor row. -/
theorem supSq_eq (a k v c o : ℕ) (ho : o < 32) :
    (supSq a k v c o : ℤ) = signedSlot 300 (32 * c + o) (supFactorRow a k v) ^ 2 := by
  have hb : slotBias 300 = 2 ^ 299 := slotBias_succ 299
  have h := cast_biasedAbs (2 ^ 299) (slot 300 o (supChunk a k v c))
  unfold supSq
  rw [Nat.mul_eq, Nat.cast_mul, h, ← sq, sq_abs, supChunk, slot_slotWindow ho, signedSlot, hb,
    add_comm, Nat.cast_pow, Nat.cast_ofNat]

/-- **The row check.** -/
theorem sum_sq_signedSlot_le_of_supRowCheck {a st T : ℕ} (h : supRowCheck a st T = true)
    {b : ℕ} (hb : b ≤ 612) (hst : b % st = 0) :
    ∑ k ∈ range 19, ∑ v ∈ range 3, signedSlot 300 b (supFactorRow a k v) ^ 2 ≤ T := by
  have hc : b / 32 < 20 := by omega
  have ho : b % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have h' := natAll_spec (natAll_spec h hc) ho
  rw [show 32 * (b / 32) + b % 32 = b by omega] at h'
  have hle : supNodeSum a (b / 32) (b % 32) ≤ T := by
    simp only [Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true', hst] at h'
    rcases h' with (h₁ | h₁) | h₁
    · omega
    · simp at h₁
    · exact Nat.ble_eq.mp h₁
  have hsum : (supNodeSum a (b / 32) (b % 32) : ℤ) =
      ∑ k ∈ range 19, ∑ v ∈ range 3, signedSlot 300 b (supFactorRow a k v) ^ 2 := by
    unfold supNodeSum
    rw [natSum_eq_sum]
    push_cast
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.add_eq]
    push_cast
    rw [supSq_eq _ _ _ _ _ ho, supSq_eq _ _ _ _ _ ho, supSq_eq _ _ _ _ _ ho,
      show 32 * (b / 32) + b % 32 = b by omega]
    ring
  exact_mod_cast hsum ▸ (Int.ofNat_le.mpr hle)

/-- The angular error of the wide angular rows. -/
def supAngularError (κ : ℕ) : ℝ :=
  (angularT κ : ℝ) / 2 ^ 62 + 2 * ((4 * (2 * 150) * (2 * 150 + 1) : ℕ) : ℝ) / 2 ^ 82 +
    2 * (150 + 1) * (2 ^ angularShift 400 κ - 1) / 2 ^ angularDenExp 150 κ

private theorem sq_le_add_sq {x y η : ℝ} (hη : 0 < η) :
    x ^ 2 ≤ (1 + η) * y ^ 2 + (1 + 1 / η) * (x - y) ^ 2 := by
  have h : 0 ≤ (η * y - (x - y)) ^ 2 / η := by positivity
  have e : (η * y - (x - y)) ^ 2 / η = η * y ^ 2 - 2 * y * (x - y) + (x - y) ^ 2 / η := by
    field_simp
    ring
  have : x ^ 2 = y ^ 2 + 2 * y * (x - y) + (x - y) ^ 2 := by ring
  rw [this]
  have : (1 + 1 / η) * (x - y) ^ 2 = (x - y) ^ 2 + (x - y) ^ 2 / η := by field_simp
  nlinarith [h, e]

set_option exponentiation.threshold 500 in
/-- **The vertex bound.** A passing row check bounds the sum of the squared values of the
velocity tables of the combined fields at every checked vertex `(a π / 1212, b π / 1224)`. -/
theorem sum_sq_velocityTrig_le_of_supRowCheck {a st T : ℕ} (h : supRowCheck a st T = true)
    {b : ℕ} (hb : b ≤ 612) (hst : b % st = 0) {E η : ℝ} (hη : 0 < η)
    (hE : ∀ k < 19, ∀ v < 3, factorError (combinedEvenField k) (fun κ ↦ (angularT κ : ℝ))
      supAngularError v ≤ E) :
    ∑ k ∈ range 19, ∑ v : Fin 3, ((combinedEvenField k).velocityTrig v).eval
        ((a : ℝ) * Real.pi / (2 * 606)) ((b : ℝ) * Real.pi / (2 * 612)) ^ 2 ≤
      (1 + η) * ((T : ℝ) / 2 ^ 440) + (1 + 1 / η) * (57 * E ^ 2) := by
  have hcb := fun k hk ↦ NavierStokes.SpectralProfile.centralBinomLiteral_check ⟨k, hk⟩
  have hval : ∀ k < 19, ∀ v : Fin 3, |((combinedEvenField k).velocityTrig v).eval
      ((a : ℝ) * Real.pi / (2 * 606)) ((b : ℝ) * Real.pi / (2 * 612)) -
        (signedSlot 300 b (supFactorRow a k v) : ℝ) / 2 ^ 220| ≤ E := by
    intro k hk v
    have h1 := abs_transportedValue_sub_factorRow_le (fieldRows_combinedEvenField hk)
      evenAngularRowsSoundWide (N := 606) (by norm_num) wordsSound_trigTableLiteral606 a
      (by norm_num) (by norm_num) ⟨v, by omega⟩ hb
    have h2 := hE k hk v v.isLt
    -- The table entry is read for an arbitrary field: with the combined field in place, the
    -- unfolding makes the kernel evaluate it, which does not end when the bodies of Mathlib's
    -- definitions are visible.
    have key : ∀ {M L : ℕ} (B : DecayingCoefficients M L) (x y : ℝ) (w : Fin 3),
        transportedValues B x y ⟨w, by omega⟩ = (B.velocityTrig w).eval x y := by
      intro M L B x y w
      fin_cases w <;> rfl
    have e : transportedValues (combinedEvenField k) ((a : ℝ) * Real.pi / (2 * (606 : ℕ)))
        ((b : ℝ) * Real.pi / (2 * (612 : ℕ))) ⟨v, by omega⟩ =
        ((combinedEvenField k).velocityTrig v).eval ((a : ℝ) * Real.pi / (2 * 606))
          ((b : ℝ) * Real.pi / (2 * 612)) := by
      rw [key, Nat.cast_ofNat, Nat.cast_ofNat]
    rw [e] at h1
    exact h1.trans h2
  have hT := sum_sq_signedSlot_le_of_supRowCheck h hb hst
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hval 0 (by norm_num) 0)
  calc ∑ k ∈ range 19, ∑ v : Fin 3, ((combinedEvenField k).velocityTrig v).eval
        ((a : ℝ) * Real.pi / (2 * 606)) ((b : ℝ) * Real.pi / (2 * 612)) ^ 2
      ≤ ∑ k ∈ range 19, ∑ v : Fin 3, ((1 + η) * ((signedSlot 300 b (supFactorRow a k v) : ℝ) /
          2 ^ 220) ^ 2 + (1 + 1 / η) * E ^ 2) := by
        refine sum_le_sum fun k hk ↦ sum_le_sum fun v _ ↦ ?_
        refine (sq_le_add_sq hη).trans (add_le_add le_rfl ?_)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := hval k (mem_range.mp hk) v
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
    _ = (1 + η) * ((∑ k ∈ range 19, ∑ v ∈ range 3,
          (signedSlot 300 b (supFactorRow a k v) : ℝ) ^ 2) / 2 ^ 440) +
          (1 + 1 / η) * (57 * E ^ 2) := by
        have e1 : ∀ k, ∑ v : Fin 3, ((1 + η) * ((signedSlot 300 b (supFactorRow a k v) : ℝ) /
            2 ^ 220) ^ 2 + (1 + 1 / η) * E ^ 2) = (1 + η) / 2 ^ 440 * ∑ v ∈ range 3,
              (signedSlot 300 b (supFactorRow a k v) : ℝ) ^ 2 + 3 * ((1 + 1 / η) * E ^ 2) := by
          intro k
          rw [Fin.sum_univ_eq_sum_range (fun v ↦ (1 + η) * ((signedSlot 300 b
            (supFactorRow a k v) : ℝ) / 2 ^ 220) ^ 2 + (1 + 1 / η) * E ^ 2) 3,
            Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul, Finset.mul_sum]
          congr 1
          refine sum_congr rfl fun v _ ↦ ?_
          rw [div_pow, ← pow_mul]
          ring
        rw [sum_congr rfl fun k _ ↦ e1 k, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ (1 + η) * ((T : ℝ) / 2 ^ 440) + (1 + 1 / η) * (57 * E ^ 2) := by
        gcongr
        exact_mod_cast hT

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
