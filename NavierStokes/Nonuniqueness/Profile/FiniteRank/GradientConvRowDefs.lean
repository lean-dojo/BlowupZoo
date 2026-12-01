/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientMomentChecks
public import NavierStokes.Nonuniqueness.Profile.Certificates.AngularConversionRows

/-!
# Rounded conversion rows

The rounded conversion coefficients `⌊2^110 κ_{lk} / 2^600 + 1/2⌋` and
`⌊2^111 k κ_{lk} / (λ_l 2^600) + 1/2⌋` of the radial and polar kinds for `L = 150`
(`convRound0`, `convRound2`), packed in rows of `151` slots of width `W` (`gradConvRowBuild`).
For stored rows `ρ0`, `ρ2` the finite check `convRowCheck` compares every slot with the stored
conversion numerators; a passing check gives `ConvRowsSound 150 W r ρ0 ρ2`
(`convRowsSound_of_check`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics PDE.Analysis Finset
open NavierStokes.SpectralProfile (conversionNumerator conversionNumeratorFast
  conversionLiteral150 signedSlot_conversionLiteral150)

/-- `⌊2^110 κ_{lk} / 2^600 + 1/2⌋`. -/
def convRound0 (l k : ℕ) : ℕ := (2 ^ 110 * conversionNumeratorFast 150 l k + 2 ^ 599) / 2 ^ 600

/-- `⌊2^111 k κ_{lk} / (λ_l 2^600) + 1/2⌋`. -/
def convRound2 (l k : ℕ) : ℕ :=
  (2 ^ 111 * k * conversionNumeratorFast 150 l k + angularScale 2 l * 2 ^ 599) /
    (angularScale 2 l * 2 ^ 600)

/-- The rounded row of kind `κ` (`0` radial, `2` polar) and index `l` in `151` biased slots of
width `W`. -/
def gradConvRowBuild (W κ l : ℕ) : ℕ :=
  packSlots W 151 fun k ↦ cond (Nat.beq κ 0) (convRound0 l k) (convRound2 l k) + slotBias W

/-- The check of one slot pair against the conversion numerator `c`. -/
def convEntryOK (W r x0 x2 c lam k : ℕ) : Bool :=
  Nat.ble (slotBias W) x0 && Nat.ble (slotBias W) x2 &&
    Nat.ble (biasedAbs (2 ^ 110 * c) ((x0 - slotBias W) * 2 ^ 600)) (2 ^ 599) &&
    Nat.ble (x0 - slotBias W) r &&
    Nat.ble (biasedAbs (2 ^ 111 * k * c) ((x2 - slotBias W) * lam * 2 ^ 600)) (lam * 2 ^ 599) &&
    Nat.ble (x2 - slotBias W) r

/-- The check of the stored rounded rows against the stored conversion numerators. -/
def convRowCheck (W r : ℕ) (ρ0 ρ2 : ℕ → ℕ) : Bool :=
  natAll 150 fun l ↦ natAll 151 fun k ↦
    convEntryOK W r (slot W k (ρ0 l)) (slot W k (ρ2 l))
      (slot 840 k (slot (840 * 151) l conversionLiteral150) - slotBias 840) (angularScale 2 l) k

/-- A natural biased-distance bound gives the corresponding real absolute-difference bound. -/
theorem abs_sub_le_of_biasedAbs {a b e : ℕ} (h : biasedAbs b a ≤ e) :
    |(a : ℝ) - b| ≤ e := by
  have hd := cast_biasedAbs b a
  have h1 : ((biasedAbs b a : ℕ) : ℝ) ≤ e := by exact_mod_cast h
  have h2 : ((biasedAbs b a : ℕ) : ℝ) = |(a : ℝ) - b| := by
    have := congrArg (fun x : ℤ ↦ (x : ℝ)) hd
    simp only [Int.cast_natCast, Int.cast_abs, Int.cast_sub] at this
    exact this
  rw [← h2]
  exact h1

/-- Dividing a half-denominator rounding error by a positive denominator gives error at most one
half. -/
theorem abs_sub_div_le_half {X c D : ℝ} (hD : 0 < D) (h : |X * D - c| ≤ D / 2) :
    |X - c / D| ≤ 1 / 2 := by
  rw [show X - c / D = (X * D - c) / D by field_simp, abs_div, abs_of_pos hD,
    div_le_iff₀ hD]
  linarith

set_option exponentiation.threshold 700 in
/-- The 150 by 151 conversion checks and row-size bounds give sound radial and polar conversion rows
with the prescribed half-unit rounding error and magnitude bound. -/
theorem convRowsSound_of_check {W r : ℕ} {ρ0 ρ2 : ℕ → ℕ}
    (h0 : ∀ l < 150, ρ0 l < 2 ^ (W * (150 + 1))) (h2 : ∀ l < 150, ρ2 l < 2 ^ (W * (150 + 1)))
    (h : convRowCheck W r ρ0 ρ2 = true) : ConvRowsSound 150 W r ρ0 ρ2 := by
  have hentry : ∀ l < 150, ∀ k < 150 + 1, convEntryOK W r (slot W k (ρ0 l)) (slot W k (ρ2 l))
      (slot 840 k (slot (840 * 151) l conversionLiteral150) - slotBias 840)
        (angularScale 2 l) k = true := fun l hl k hk ↦ natAll_spec (natAll_spec h hl) hk
  have hc : ∀ l < 150, ∀ k < 150 + 1,
      slot 840 k (slot (840 * 151) l conversionLiteral150) - slotBias 840 =
        conversionNumerator 150 l k := fun l hl k hk ↦ by
    have e := signedSlot_conversionLiteral150 ⟨l, hl⟩ ⟨k, hk⟩
    simp only [signedSlot] at e
    have e' : slot 840 k (slot (840 * 151) l conversionLiteral150) =
        slotBias 840 + conversionNumerator 150 l k := by
      have : (slot 840 k (slot (840 * 151) l conversionLiteral150) : ℤ) =
          (slotBias 840 : ℤ) + (conversionNumerator 150 l k : ℤ) := by linarith
      exact_mod_cast this
    rw [e', Nat.add_sub_cancel_left]
  have hval : ∀ (ρ : ℕ → ℕ) (l k : ℕ), slotBias W ≤ slot W k (ρ l) →
      (signedSlot W k (ρ l) : ℤ) = ((slot W k (ρ l) - slotBias W : ℕ) : ℤ) := fun ρ l k hle ↦ by
    rw [signedSlot, Nat.cast_sub hle]
  have hlam : ∀ l, (0 : ℝ) < angularScale 2 l := fun l ↦ by
    rw [show angularScale 2 l = 4 * ((2 * l + 2) * (2 * l + 3)) from rfl]
    positivity
  refine ⟨h0, h2, fun l hl k hk ↦ ?_, fun l hl k hk ↦ ?_, fun l hl k hk ↦ ?_,
    fun l hl k hk ↦ ?_⟩
  · have e := hentry l hl k hk
    simp only [convEntryOK, Bool.and_eq_true, Nat.ble_eq] at e
    rw [hval ρ0 l k e.1.1.1.1.1, Int.natAbs_natCast]
    exact e.1.1.2
  · have e := hentry l hl k hk
    simp only [convEntryOK, Bool.and_eq_true, Nat.ble_eq] at e
    rw [hval ρ2 l k e.1.1.1.1.2, Int.natAbs_natCast]
    exact e.2
  · have e := hentry l hl k hk
    simp only [convEntryOK, Bool.and_eq_true, Nat.ble_eq] at e
    obtain ⟨⟨⟨⟨⟨hb0, -⟩, hd0⟩, -⟩, -⟩, -⟩ := e
    rw [hc l hl k hk] at hd0
    have hd' := abs_sub_le_of_biasedAbs hd0
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      at hd'
    rw [hval ρ0 l k hb0, show angularScale 0 l = 1 from rfl, convCoeff, Nat.cast_one, div_one,
      Int.cast_natCast, show 4 * 150 = 600 from rfl, ← mul_div_assoc]
    exact abs_sub_div_le_half (by positivity) (by
      rw [show (2 : ℝ) ^ 600 / 2 = 2 ^ 599 by rw [show 600 = 599 + 1 from rfl, pow_succ]; ring]
      exact hd')
  · have e := hentry l hl k hk
    simp only [convEntryOK, Bool.and_eq_true, Nat.ble_eq] at e
    obtain ⟨⟨⟨⟨⟨-, hb2⟩, -⟩, -⟩, hd2⟩, -⟩ := e
    rw [hc l hl k hk] at hd2
    have hd' := abs_sub_le_of_biasedAbs hd2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hd'
    rw [hval ρ2 l k hb2, convCoeff, Int.cast_natCast, show 4 * 150 = 600 from rfl]
    have hl0 := hlam l
    have hden : (0 : ℝ) < (angularScale 2 l : ℝ) * 2 ^ 600 := by positivity
    rw [show (2 : ℝ) ^ 110 * ((conversionNumerator 150 l k : ℝ) / 2 ^ 600 * (2 * k)) /
        (angularScale 2 l : ℝ) = (2 ^ 111 * k * (conversionNumerator 150 l k : ℝ)) /
          ((angularScale 2 l : ℝ) * 2 ^ 600) by
      rw [show (2 : ℝ) ^ 111 = 2 ^ 110 * 2 by rw [pow_succ]]; field_simp]
    refine abs_sub_div_le_half hden ?_
    rw [show (angularScale 2 l : ℝ) * 2 ^ 600 / 2 = (angularScale 2 l : ℝ) * 2 ^ 599 by
      rw [show 600 = 599 + 1 from rfl, pow_succ]; ring, ← mul_assoc]
    exact hd'

end NavierStokes.Nonuniqueness.FiniteRank
