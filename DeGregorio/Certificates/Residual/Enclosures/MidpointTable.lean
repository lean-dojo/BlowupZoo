/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.Velocity

/-!
# Shared logarithms for every midpoint of the uniform mesh

All reflected source-panel endpoint distances from all 8000 target midpoints
are odd multiples of `1/1600`. Only 16000 positive arguments are needed.
A single finite table of certified logarithms therefore serves every panel,
target, and derivative order. The table interface accepts either array lookup
or a balanced lookup function, without forcing a particular kernel data layout.
The arithmetic uses the existing translated cubic representation and outward
dyadic rounding.

The table theorem certifies the complete nonlocal sum at every midpoint.
It does not supply a continuum quadrature remainder, or assert that any global
residual budget has passed a numerical replay.
-/

@[expose] public section

open PDE.Analysis CAS.Splines CAS.Continuum RationalInterval
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- The target midpoint, on the exact paper mesh. -/
def referenceMidpointQ (j : Fin 8000) : ℚ := (2 * j.val + 1) / 1600

/-- Positive endpoint distances shared by all reflected midpoint evaluations. -/
def midpointLogArgument (i : Fin 16000) : ℚ := (2 * i.val + 1) / 1600

/-- An endpoint-distance address in the common logarithm table. -/
def midpointLogIndex (reflected : Bool) (k : Fin 8001) (j : Fin 8000) : Fin 16000 :=
  ⟨if reflected then k.val + j.val
    else if k.val ≤ j.val then j.val - k.val else k.val - j.val - 1, by
    split
    · omega
    · split <;> omega⟩

/-- The address records the absolute endpoint distance, including both reflections. -/
theorem midpointLogArgument_index (reflected : Bool) (k : Fin 8001) (j : Fin 8000) :
    midpointLogArgument (midpointLogIndex reflected k j) =
      |(k.val : ℚ) / 800 - (if reflected then -referenceMidpointQ j else
        referenceMidpointQ j)| := by
  cases reflected
  · by_cases h : k.val ≤ j.val
    · simp only [midpointLogArgument, midpointLogIndex, Bool.false_eq_true, ↓reduceIte,
        h, Nat.cast_sub h, referenceMidpointQ]
      have hle : (k.val : ℚ) ≤ j.val := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      cas
    · have hkj : j.val ≤ k.val := by omega
      have hsub : 1 ≤ k.val - j.val := by omega
      simp only [midpointLogArgument, midpointLogIndex, Bool.false_eq_true, ↓reduceIte,
        h, Nat.cast_sub hsub, Nat.cast_sub hkj, Nat.cast_one, referenceMidpointQ]
      have hlt : (j.val : ℚ) + 1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt (by omega)
      rw [abs_of_nonneg (by linarith)]
      cas
  · simp only [midpointLogArgument, midpointLogIndex, ↓reduceIte, Nat.cast_add, referenceMidpointQ]
    rw [abs_of_nonneg (by
      have hk : (0 : ℚ) ≤ k.val := Nat.cast_nonneg _
      have hj : (0 : ℚ) ≤ j.val := Nat.cast_nonneg _
      linarith)]
    cas

/-- Reflected midpoints never coincide with source mesh knots. -/
theorem referenceMidpoint_ne_knot (reflected : Bool) (j : Fin 8000) (r : Fin 8001) :
    (if reflected then -(referenceMidpointQ j : ℝ) else referenceMidpointQ j) ≠
      referenceMesh.knot r := by
  have hp : 0 < midpointLogArgument (midpointLogIndex reflected r j) := by
    unfold midpointLogArgument
    positivity
  rw [midpointLogArgument_index] at hp
  have hp' :
      (0 : ℝ) < ((|(r.val : ℚ) / 800 -
        (if reflected then -referenceMidpointQ j else referenceMidpointQ j)| : ℚ) : ℝ) := by
    exact_mod_cast hp
  rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at hp'
  intro h
  have hr : referenceMesh.knot r = (r.val : ℝ) / 800 := rfl
  cases reflected <;> simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_neg] at h hp'
  · rw [← hr, h, sub_self, abs_zero] at hp'
    exact lt_irrefl _ hp'
  · rw [← hr, h, sub_self, abs_zero] at hp'
    exact lt_irrefl _ hp'

/-- The support slope jump uses two more entries of the same shared table. -/
def candidateMidpointSlopeJump (table : Fin 16000 → RationalInterval)
    (j : Fin 8000) : RationalInterval :=
  (const (candidateSlopeQ (Fin.last 8000))).mul
    ((table (midpointLogIndex true (Fin.last 8000) j)).sub
      (table (midpointLogIndex false (Fin.last 8000) j)))

/-- Soundness of the endpoint term, with the absolute logarithm convention. -/
theorem candidateMidpointSlopeJump_sound (table : Fin 16000 → RationalInterval)
    (htable : ∀ r : Fin 16000, (table r).MemReal (Real.log (midpointLogArgument r)))
    (j : Fin 8000) :
    (candidateMidpointSlopeJump table j).MemReal
      (GlobalReplay.candidateSlopes (Fin.last 8000) *
        (Real.log ((referenceMidpointQ j : ℝ) + 10) -
          Real.log ((referenceMidpointQ j : ℝ) - 10))) := by
  have hl := htable (midpointLogIndex true (Fin.last 8000) j)
  have hr := htable (midpointLogIndex false (Fin.last 8000) j)
  rw [midpointLogArgument_index] at hl hr
  norm_num only [↓reduceIte, Bool.false_eq_true, Fin.val_last, Rat.cast_abs,
    Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg, Real.log_abs,
    sub_neg_eq_add] at hl hr
  have h := mul_sound (memReal_const (candidateSlopeQ (Fin.last 8000))) (sub_sound hl hr)
  simpa only [candidateMidpointSlopeJump, candidateSlopeQ_cast, Rat.cast_add,
    Rat.cast_ofNat, add_comm,
    show 10 - (referenceMidpointQ j : ℝ) = -((referenceMidpointQ j : ℝ) - 10) by cas,
    Real.log_neg_eq_log] using h

end DeGregorio.Certificates.Residual
