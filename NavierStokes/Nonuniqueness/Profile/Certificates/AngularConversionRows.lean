/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.AngularConversionRows
public import CAS.Numerics.MatrixPositivity
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import CAS.Numerics.MatrixPositivity -- shake: keep
meta import NavierStokes.Nonuniqueness.Profile.AngularConversionRows -- shake: keep

/-!
# The stored angular conversion numerators

The kernel compares the stored central binomial coefficients with the recurrence
(`centralBinomLiteral_check`) and every stored row of conversion numerators with its definition,
checking that each numerator is below `2 ^ 839` (`conversionLiteral150_check`). Every signed slot
of the stored rows is then the conversion numerator over `2 ^ 600`
(`signedSlot_conversionLiteral150`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics PDE.Analysis

/-- All `303` stored `640`-bit slots equal the central-binomial recurrence values
`C(2n,n)`, for `n ≤ 302`, used to construct the angular conversion numerators. -/
theorem centralBinomLiteral_check (n : Fin 303) :
    slot 640 n centralBinomLiteral = centralBinomRec n := by
  revert n
  cega [fast, batch := 32]

/-- For every `l < 150`, the stored row equals its definition in `151` biased `840`-bit
slots, and all fast conversion numerators are strictly below `2^839`.
The numerators represent the even Legendre cosine coefficients over the common denominator
`2^600`; their equality with the exact coefficients also uses the central-binomial check. -/
theorem conversionLiteral150_check (l : Fin 150) :
    slot (840 * 151) l conversionLiteral150 = conversionRow150 l ∧
      natAll 151 (fun j ↦ Nat.blt (conversionNumeratorFast 150 l j) (2 ^ 839)) = true := by
  revert l
  cega [fast, batch := 10]

/-- Every stored conversion numerator is the numerator of the angular conversion over
`2 ^ 600`. -/
theorem signedSlot_conversionLiteral150 (l : Fin 150) (j : Fin 151) :
    signedSlot 840 j (slot (840 * 151) l conversionLiteral150) = conversionNumerator 150 l j := by
  obtain ⟨hrow, hall⟩ := conversionLiteral150_check l
  have hj := Nat.blt_eq.mp (natAll_spec hall j.isLt)
  have hcb : ∀ n < 303, slot 640 n centralBinomLiteral = centralBinomRec n :=
    fun n hn ↦ centralBinomLiteral_check ⟨n, hn⟩
  have hfast : conversionNumeratorFast 150 l j = conversionNumerator 150 l j :=
    conversionNumeratorFast_eq hcb (by omega)
  have hb : slotBias 840 = 2 ^ 839 := slotBias_succ 839
  have hf : ∀ k < 151, Nat.add (conversionNumeratorFast 150 l k) (slotBias 840) < 2 ^ 840 := by
    intro k hk
    have h1 := Nat.blt_eq.mp (natAll_spec hall hk)
    have h2 : (2 : ℕ) ^ 840 = 2 ^ 839 + 2 ^ 839 := by rw [pow_succ, mul_two]
    rw [hb, Nat.add_eq]
    exact lt_of_lt_of_eq (Nat.add_lt_add_right h1 _) h2.symm
  rw [hrow, conversionRow150, signedSlot, slot_packed_eq hf j, ite_eq_left j.isLt]
  simp only [Nat.add_eq]
  push_cast
  rw [hfast]
  ring

end NavierStokes.SpectralProfile
