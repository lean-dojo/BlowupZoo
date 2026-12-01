/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.AngularMomentRows

/-!
# The `π` parts of the angular integrals for all angular modes

The `π` part of a pair moment is nonzero only at the frequencies `± 1`, so for a run with
frequencies `2 k + c` and the angular mode of frequency `B` at most two weights of the run
contribute to each of `∑ₖ wₖ sinPiInt (2 k + c ± B)` (`sum_mul_sinPiInt_eq`). `angularMomentPiFast`
reads these weights from the packed product of the angular coefficient rows and agrees with
`angularMomentPi` when the slots hold the weights (`angularMomentPiFast_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open Finset PDE.Analysis PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball
open CAS.Numerics

/-- The weight `wt (D / 2)` when `D` is even and `0 ≤ D / 2 < N`, else `0`. -/
def pickWeight (N : ℕ) (wt : ℕ → ℕ) (D : ℤ) : ℤ :=
  if 0 ≤ D ∧ D % 2 = 0 ∧ D / 2 < N then (wt (D / 2).toNat : ℤ) else 0

/-- Picking a target frequency from a step-two weighted sum gives `pickWeight`, including its range
and parity exclusions. -/
theorem sum_mul_ite_eq (N : ℕ) (wt : ℕ → ℕ) (d F : ℤ) :
    ∑ k ∈ range N, (wt k : ℤ) * (if 2 * (k : ℤ) + d = F then 1 else 0) =
      pickWeight N wt (F - d) := by
  unfold pickWeight
  by_cases h : 0 ≤ F - d ∧ (F - d) % 2 = 0 ∧ (F - d) / 2 < N
  · simp only [h, and_self, ↓reduceIte]
    obtain ⟨h0, h2, hN⟩ := h
    set k₀ := ((F - d) / 2).toNat with hk₀
    have hk₀' : (k₀ : ℤ) = (F - d) / 2 := Int.toNat_of_nonneg (by omega)
    rw [sum_eq_single k₀]
    · simp only [show 2 * (k₀ : ℤ) + d = F by omega, ↓reduceIte, mul_one]
    · intro k _ hk
      simp only [show ¬ (2 * (k : ℤ) + d = F) by omega, ↓reduceIte, mul_zero]
    · intro hk
      rw [mem_range] at hk
      omega
  · simp only [h, ↓reduceIte]
    refine sum_eq_zero fun k hk ↦ ?_
    rw [mem_range] at hk
    simp only [show ¬ (2 * (k : ℤ) + d = F) by omega, ↓reduceIte, mul_zero]

/-- `∑ₖ wₖ sinPiInt (2 k + d)`, from at most two weights. -/
def sinPiSum (N : ℕ) (wt : ℕ → ℕ) (d : ℤ) : ℤ := pickWeight N wt (1 - d) - pickWeight N wt (-1 - d)

/-- The weighted sum of the integer sine-π moments equals the sparse parity-based sum program. -/
theorem sum_mul_sinPiInt_eq (N : ℕ) (wt : ℕ → ℕ) (d : ℤ) :
    ∑ k ∈ range N, (wt k : ℤ) * sinPiInt (2 * k + d) = sinPiSum N wt d := by
  unfold sinPiSum
  rw [← sum_mul_ite_eq, ← sum_mul_ite_eq, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  unfold sinPiInt
  split_ifs <;> omega

/-- `scaledPiInt` of a run with frequencies `2 k + c` against the angular mode of `slot`. -/
def scaledPiSparse (N : ℕ) (wt : ℕ → ℕ) (c : ℤ) (s : Bool) (slot : Fin 6) (n : ℕ) : ℤ :=
  match s, modeIsSin slot with
  | false, true => sinPiSum N wt (c + (2 * n + modeOffset slot)) -
      sinPiSum N wt (c - (2 * n + modeOffset slot))
  | true, false => sinPiSum N wt (c + (2 * n + modeOffset slot)) +
      sinPiSum N wt (c - (2 * n + modeOffset slot))
  | _, _ => 0

/-- For frequencies of step two, the sparse π-coefficient program agrees with the termwise program
for each compensation mode. -/
theorem scaledPiSparse_eq {N : ℕ} {wt : ℕ → ℕ} {f : ℕ → ℤ} (hf : ∀ k, f k = 2 * k + f 0)
    (s : Bool) (slot : Fin 6) (n : ℕ) :
    scaledPiSparse N wt (f 0) s slot n = scaledPiInt N wt f s (compensationModeTerm slot n) := by
  rw [compensationModeTerm_eq, scaledPiInt]
  generalize f 0 = c at hf ⊢
  unfold scaledPiSparse
  dsimp only
  generalize modeIsSin slot = s'
  cases s <;> cases s' <;>
    simp only [pairPiInt, hf, add_assoc, add_sub_assoc, mul_add, mul_sub, sum_add_distrib,
      sum_sub_distrib, mul_zero, sum_const_zero, sum_mul_sinPiInt_eq]

/-- The weight row `packedConvolution J J' u v` read from the product of the packed factors. -/
def weightSlot (Wd J J' : ℕ) (u v : ℕ → ℕ) (k : ℕ) : ℕ :=
  slot Wd k (packSlots Wd J u * packSlots Wd J' v)

/-- An in-range slot of the packed product equals the coefficient convolution when every convolution
digit fits. -/
theorem weightSlot_eq {Wd J J' : ℕ} {u v : ℕ → ℕ}
    (hW : ∀ q < J + J', packedConvolution J J' u v q < 2 ^ Wd) {k : ℕ} (hk : k < J + J') :
    weightSlot Wd J J' u v k = packedConvolution J J' u v k :=
  slot_packSlots_mul hW hk

/-- `pickWeight` of the convolution weights, read from slots: it only reads indices below the
run length. -/
theorem pickWeight_weightSlot {Wd J J' : ℕ} {u v : ℕ → ℕ}
    (hW : ∀ q < J + J', packedConvolution J J' u v q < 2 ^ Wd) (D : ℤ) :
    pickWeight (J + J') (weightSlot Wd J J' u v) D =
      pickWeight (J + J') (packedConvolution J J' u v) D := by
  unfold pickWeight
  split_ifs with h
  · rw [weightSlot_eq hW (by omega)]
  · rfl

/-- `angularMomentPi` from the packed angular coefficient rows. -/
def angularMomentPiFast (Wd : ℕ) (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) (n : ℕ) : ℤ :=
  collectedAngularSum Neg.neg
    (fun J J' u v f s ↦ scaledPiSparse (J + J') (weightSlot Wd J J' u v) (f 0) s
      (compensationSlot i j) n) k l k' l' i j

/-- The fast angular π-coefficient program equals the specified coefficient when the angular weight
fits the chosen width. -/
theorem angularMomentPiFast_eq {Wd : ℕ} (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) (hW : angularMomentWeight k l k' l' i j < 2 ^ Wd) (n : ℕ) :
    angularMomentPiFast Wd k l k' l' i j n = angularMomentPi k l k' l' i j n := by
  have hrun {J J' : ℕ} {u v : ℕ → ℕ} (h : scaledWeight (J + J') (packedConvolution J J' u v) <
      2 ^ Wd) : ∀ q < J + J', packedConvolution J J' u v q < 2 ^ Wd := fun q hq ↦
    lt_of_le_of_lt (single_le_sum (f := fun q ↦ packedConvolution J J' u v q)
      (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hq)) h
  have hw₁ {x y : ℕ} (h : x + y < 2 ^ Wd) : x < 2 ^ Wd := lt_of_le_of_lt (Nat.le_add_right _ _) h
  have hw₂ {x y : ℕ} (h : x + y < 2 ^ Wd) : y < 2 ^ Wd := lt_of_le_of_lt (Nat.le_add_left _ _) h
  have key {J J' : ℕ} {u v : ℕ → ℕ} {f : ℕ → ℤ} (hf : ∀ k, f k = 2 * k + f 0) (s : Bool)
      (h : scaledWeight (J + J') (packedConvolution J J' u v) < 2 ^ Wd) :
      scaledPiSparse (J + J') (weightSlot Wd J J' u v) (f 0) s (compensationSlot i j) n =
        scaledPiInt (J + J') (packedConvolution J J' u v) f s
          (compensationModeTerm (compensationSlot i j) n) := by
    rw [← scaledPiSparse_eq hf]
    unfold scaledPiSparse sinPiSum
    simp only [pickWeight_weightSlot (hrun h)]
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [angularMomentWeight, collectedAngularSum, h₁, h₂, id] at hW <;>
    simp only [angularMomentPiFast, angularMomentPi, collectedAngularSum, h₁, h₂] <;>
    first
    | rw [key (plusFreq_spec _ _) _ (hw₁ hW), key (minusFreq_spec _ _ _) _ (hw₂ hW)]
    | rw [key (minusFreq_spec _ _ _) _ (hw₁ hW), key (plusFreq_spec _ _) _ (hw₂ hW)]

end NavierStokes.Nonuniqueness.Ball
