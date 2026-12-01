/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ThetaConversionRows
public import NavierStokes.Nonuniqueness.Profile.Certificates.AngularConversionRows
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.ThetaConversionRows -- shake: keep

/-!
# The stored conversion rows of the angular quotient families

The kernel checks the suffix recurrence of every stored quotient row
(`quotientConversionRows_check`) and compares the stored swirl and identity rows with their
definitions (`swirlQuotientLiteral150_check`, `identityLiteral150_check`). Every signed slot of
the stored rows is then its defining numerator (`signedSlot_quotientConversionRow150`,
`signedSlot_swirlQuotientRow150`, `signedSlot_identityRow150`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics PDE.Analysis

/-- Every row `l < 150` satisfies the backward quotient recurrence
`q_s = q_(s+1) + 4(s+1) conversionNumeratorFast 150 l (s+1)`, with terminal `q_150=0`.
The biased `856`-bit slots stay below their bias plus `2^618`; quotient numerators use
common denominator `2^600`. -/
theorem quotientConversionRows_check (l : Fin 150) : quotientConversionRowCheck l = true := by
  revert l
  cega [fast, batch := 10]

/-- Stored swirl-quotient row `l < 150` is exactly the packing of `150` weights in biased
`240`-bit slots: weight `1` at frequency `0`, `2` at `2t` for `1 ≤ t ≤ l`, and `0` thereafter.
These are the coefficients of `sin((2l+1)θ) / sin θ`. -/
theorem swirlQuotientLiteral150_check (l : Fin 150) :
    slot (240 * 150) l swirlQuotientLiteral150 =
      packSlots 240 150 (fun t ↦ Nat.add (swirlQuotientWeight l t) (slotBias 240)) := by
  revert l
  cega [fast, batch := 30]

/-- Every stored identity row `l < 150` packs `150` biased `240`-bit slots, with signed
value `1` at column `l` and `0` elsewhere. This conversion preserves a single angular mode. -/
theorem identityLiteral150_check (l : Fin 150) :
    slot (240 * 150) l identityLiteral150 =
      packSlots 240 150 (fun t ↦ Nat.add (cond (Nat.beq t l) 1 0) (slotBias 240)) := by
  revert l
  cega [fast, batch := 30]

/-- Every slot of a stored quotient row is the quotient numerator, below `2 ^ 618`. -/
theorem signedSlot_quotientConversionRow150 (l : Fin 150) {s : ℕ} (hs : s < 150) :
    signedSlot 856 s (quotientConversionRow150 l) = quotientConversionNumerator 150 l s ∧
      quotientConversionNumerator 150 l s < quotientConversionBound :=
  signedSlot_of_quotientConversionRowCheck (fun n hn ↦ centralBinomLiteral_check ⟨n, hn⟩)
    l.isLt (quotientConversionRows_check l) hs

private theorem small_add_bias_lt {x : ℕ} (hx : x ≤ 2) : Nat.add x (slotBias 240) < 2 ^ 240 := by
  have hb : slotBias 240 = 2 ^ 239 := slotBias_succ 239
  have h4 : (2 : ℕ) ^ 240 = 2 ^ 239 + 2 ^ 239 := by rw [pow_succ, mul_two]
  have h5 : (2 : ℕ) ^ 2 ≤ 2 ^ 239 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [hb, h4, Nat.add_eq]
  generalize (2 : ℕ) ^ 239 = P at h5 ⊢
  norm_num at h5
  omega

/-- Every slot of a stored swirl row is the swirl weight. -/
theorem signedSlot_swirlQuotientRow150 (l : Fin 150) {t : ℕ} (ht : t < 150) :
    signedSlot 240 t (slot (240 * 150) l swirlQuotientLiteral150) = swirlQuotientWeight l t := by
  rw [swirlQuotientLiteral150_check, signedSlot,
    slot_packed_eq (fun k _ ↦ small_add_bias_lt (by unfold swirlQuotientWeight; split_ifs <;>
      norm_num)) t, ite_eq_left_iff.mpr (fun h ↦ absurd ht h), Nat.add_eq]
  push_cast
  ring

/-- Every slot of a stored identity row is `1` on the diagonal and `0` elsewhere. -/
theorem signedSlot_identityRow150 (l : Fin 150) {t : ℕ} (ht : t < 150) :
    signedSlot 240 t (slot (240 * 150) l identityLiteral150) = if t = l then 1 else 0 := by
  have hc : ∀ k : ℕ, cond (Nat.beq k l) 1 0 ≤ 2 := fun k ↦ by cases Nat.beq k l <;> simp
  rw [identityLiteral150_check, signedSlot, slot_packed_eq (fun k _ ↦ small_add_bias_lt (hc k)) t,
    ite_eq_left_iff.mpr (fun h ↦ absurd ht h), Nat.add_eq]
  by_cases h : t = (l : ℕ)
  · rw [show Nat.beq t l = true from Nat.beq_eq.mpr h, ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
    simp
  · rw [show Nat.beq t l = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.eq_of_beq_eq_true e),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    simp

end NavierStokes.SpectralProfile
