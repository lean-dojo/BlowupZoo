/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.SumPrograms
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RatePrograms
public import Upstream.PDEAtlas.Analysis.Matrix.EnvelopeCongruence
public import Mathlib.Algebra.BigOperators.Field
import FloatLib.Tactic.Interval

/-!
# The pairing matrix behind (6.6) within three rank-one terms of an integer centre

## Motivation

Every entry of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) is, up
to the signs of the raw modes, a pairing `∫ ⟪ψ_a, Q ψ_b⟫`, which is certified within an error
that has four terms, one of them with a constant that depends on the rate classes of the two
modes. The sums of (4.76) need the errors of all pairings against the stored eigenvectors. Is
there an envelope of the errors with few rank-one terms, so that a few weighted sums of each
eigenvector suffice?

## The idea

The terms `ε_N (μ_a + μ_b) + ε_B` of the error are absorbed into the first one:
`ε_A μ_a μ_b + ε_N (μ_a + μ_b) + ε_B ≤ ε_A (μ_a + ν₀) (μ_b + ν₀)` when `ε_N ≤ ε_A ν₀` and
`ε_B ≤ ε_A ν₀²`. The constants `2 ^ (-k)` of the rate classes are bounded by a product
`γ_a γ_b` of weights of the two classes, because `e c + e c' ≤ k c c'` for the exponents `e` of
`classExponent`. With the rounding of the centre this leaves three rank-one terms. The matrix
is taken unscaled: the scalings `σ` of the centre are powers of two and go into the centre and
into the third term.

## Main results

* `classExponent_le`, `classExponent_add_le` (all classes): `e c ≤ 31` and
  `e c + e c' ≤ rateExponent c c'`.
* `abs_sub_center_le_of_class` (family: the sectors with integer tables of these shapes; the
  exponents and the constants `3072 · 311 / 2⁴⁸`, `2⁶⁵` are those of the pairing certificate):
  the entry in integers over powers of two, with the constant `955393 / 2⁴⁸ ≥ ε_A (1 + 2⁻⁵⁰)²` on
  the first term for `ε_A = 3072 · 311 / 2⁴⁸`, the factor `2` on the class term and `2⁻⁴⁰` on the
  uniform term.

## Relations

The entry error is that of `Sector.Certificate.mem_of_class` (`Pairing/RateClass.lean`) through
`Sector.Valid.errorAt_eq_rho` (`Pairing/Sector.lean`). The general step is
`PDE.Analysis.Matrix.abs_sub_center_div_le`
(`Upstream/PDEAtlas/Analysis/Matrix/EnvelopeCongruence.lean`). `Capture/Sums.lean` takes the
envelope as the field `entry` of its tables. The numeric side conditions are proved by
FloatLib's `interval`.

## What stays open

The bound `γ_a γ_b` of the class constants loses up to a factor `2⁹` for two modes of the last
class. The stored eigenvectors sit on modes of low rate, so the sums of (4.76) do not see it.
-/

@[expose] public section

open Finset CAS.Numerics NavierStokes.Nonuniqueness.Ball PDE.Analysis.Matrix
open NavierStokes.Nonuniqueness.Exact.Ball.Pairing

namespace NavierStokes.Nonuniqueness.Exact.Ball.Capture

/-- Every class exponent is at most `31`. -/
theorem classExponent_le (c : ℕ) : classExponent c ≤ 31 := by
  unfold classExponent
  rcases Nat.beq c 0 <;> rcases Nat.beq c 1 <;> rcases Nat.beq c 2 <;> rcases Nat.beq c 3 <;> decide

/-- **The class weights bound the class constants.** For all classes `c`, `c'`, the exponents
of `classExponent` add up to at most `rateExponent c c'`, so
`2 ^ (-rateExponent c c') ≤ 2 ^ (-e c) · 2 ^ (-e c')`: the constant of a pair of modes is at most
the product of two weights. The proof checks the `25` pairs of classes. -/
theorem classExponent_add_le (c c' : ℕ) :
    classExponent c + classExponent c' ≤ rateExponent c c' := by
  have key : ∀ c : ℕ, (c = 0 ∧ classExponent c = 31 ∧ rateBound4 c = 8) ∨
      (c = 1 ∧ classExponent c = 28 ∧ rateBound4 c = 12) ∨
      (c = 2 ∧ classExponent c = 26 ∧ rateBound4 c = 16) ∨
      (c = 3 ∧ classExponent c = 23 ∧ rateBound4 c = 20) ∨
      (classExponent c = 17 ∧ rateBound4 c = 25) := by
    intro c
    rcases c with _ | _ | _ | _ | c
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩)))
      unfold rateBound4
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
  unfold rateExponent
  rcases key c with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases key c' with ⟨-, h3, h4⟩ | ⟨-, h3, h4⟩ | ⟨-, h3, h4⟩ | ⟨-, h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4] <;> decide

/-- **The entries of a sector within three rank-one terms of the integer centre.** With the
entry error of the pairing certificate of a sector (node weight error `311 / 2⁴⁸`, weight bound
`2⁶⁵`, the remainder constants `2 ^ (-rateExponent)` of the classes `cls`), nonnegative frame
scales `ρ` within the relative error `2⁻⁵⁰` of `R / 2⁶²`, scalings `σ_a = 2 ^ q / 2 ^ p_a` and a
centre `cI / 2⁴⁰` within `2⁻⁴¹` of the scaled entries, which are at most `Γ ≤ 64`, every entry
`A a b` lies within

`955393 / 2⁴⁸ · (W1_a / 2¹¹⁰) (W1_b / 2¹¹⁰) + 2 (W2_a / 2¹¹³) (W2_b / 2¹¹³) +
2⁻⁴⁰ (2 ^ p_a / 2 ^ q) (2 ^ p_b / 2 ^ q)`

of `2 ^ p_a cI_ab 2 ^ p_b / 2 ^ (40 + 2 q)`, for the integer weights
`W1 = R (Mg + 9 · 2⁴²)` and `W2 = R Am 2 ^ (31 - classExponent cls)`. This is the hypothesis
`entry` of `Columns` (`Capture/Sums.lean`). The proof is `abs_sub_center_div_le` with `ν₀ = 9/64`
and `classExponent_add_le`; the inequalities between the constants are checked by `interval`. -/
theorem abs_sub_center_le_of_class {N : ℕ} {A : Fin N → Fin N → ℝ} {ρ σ : Fin N → ℝ}
    {E : Fin N → Fin N → ℤ} {cI : ℕ → ℕ → ℤ} {p R Mg Am cls W1 W2 : ℕ → ℕ} {q : ℕ} {Γ : ℝ}
    (hρ0 : ∀ a, 0 ≤ ρ a)
    (hA : ∀ a b : Fin N, |A a b - ρ a * ρ b * ((E a b : ℝ) / 2 ^ 35)| ≤ ρ a * ρ b *
      (3072 * (311 / 2 ^ 48) * ((Mg a : ℝ) / 2 ^ 48) * ((Mg b : ℝ) / 2 ^ 48) +
        1 / 2 ^ rateExponent (cls a) (cls b) * ((Am a : ℝ) / 2 ^ 20) * ((Am b : ℝ) / 2 ^ 20) +
        ((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * (311 / 2 ^ 48)) / 2 ^ 48 *
          ((Mg a : ℝ) / 2 ^ 48 + (Mg b : ℝ) / 2 ^ 48) +
        (((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * (311 / 2 ^ 48)) / 2 ^ 48 / 2 ^ 48 + 1 / 2 ^ 36)))
    (hσ : ∀ a : Fin N, σ a = 2 ^ q * ((2 : ℝ) ^ p a)⁻¹)
    (hρ : ∀ a : Fin N, |ρ a - (R a : ℝ) / 2 ^ 62| ≤ 1 / 2 ^ 50 * ((R a : ℝ) / 2 ^ 62))
    (hc : ∀ a b : Fin N, |σ a * σ b * ((R a : ℝ) / 2 ^ 62 * ((R b : ℝ) / 2 ^ 62) *
      ((E a b : ℝ) / 2 ^ 35)) - (cI a b : ℝ) / 2 ^ 40| ≤ 1 / 2 ^ 41)
    (hΓ : ∀ a b : Fin N, |σ a * σ b * ((R a : ℝ) / 2 ^ 62 * ((R b : ℝ) / 2 ^ 62) *
      ((E a b : ℝ) / 2 ^ 35))| ≤ Γ) (hΓle : Γ ≤ 64)
    (hW1 : ∀ a, W1 a = R a * (Mg a + 9 * 2 ^ 42))
    (hW2 : ∀ a, W2 a = R a * Am a * 2 ^ (31 - classExponent (cls a))) (a b : Fin N) :
    |A a b - ((2 ^ p a : ℕ) : ℝ) * (cI a b : ℝ) * ((2 ^ p b : ℕ) : ℝ) / 2 ^ (40 + 2 * q)| ≤
      ((955393 : ℕ) : ℝ) / 2 ^ 48 * ((W1 a : ℝ) / 2 ^ 110) * ((W1 b : ℝ) / 2 ^ 110) +
      ((2 : ℕ) : ℝ) * ((W2 a : ℝ) / 2 ^ 113) * ((W2 b : ℝ) / 2 ^ 113) +
      1 / 2 ^ 40 * (((2 ^ p a : ℕ) : ℝ) / 2 ^ q) * (((2 ^ p b : ℕ) : ℝ) / 2 ^ q) := by
  have hσpos : ∀ a : Fin N, 0 < σ a := fun a ↦ by rw [hσ a]; positivity
  have hΓ0 : 0 ≤ Γ := (abs_nonneg _).trans (hΓ a b)
  have key := abs_sub_center_div_le (A := A) (Q := fun a b ↦ (E a b : ℝ) / 2 ^ 35)
    (c := fun a b ↦ (cI a b : ℝ) / 2 ^ 40)
    (cc := fun a b ↦ 1 / 2 ^ rateExponent (cls a) (cls b)) (σ := σ) (ρ := ρ)
    (ρh := fun a ↦ (R a : ℝ) / 2 ^ 62) (μ := fun a ↦ (Mg a : ℝ) / 2 ^ 48)
    (ν := fun a ↦ (Am a : ℝ) / 2 ^ 20) (γ := fun a ↦ 1 / 2 ^ classExponent (cls a))
    (εA := 3072 * (311 / 2 ^ 48))
    (εN := ((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * (311 / 2 ^ 48)) / 2 ^ 48)
    (εB := ((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * (311 / 2 ^ 48)) / 2 ^ 48 / 2 ^ 48 + 1 / 2 ^ 36)
    (η := 1 / 2 ^ 50) (τ := 1 / 2 ^ 41) (Γ := Γ) (ν₀ := 9 / 64) hσpos hρ0
    (fun a ↦ by positivity) (fun a ↦ by positivity) (fun a ↦ by positivity) (by interval)
    (by interval) (by interval) (by interval)
    (fun a b ↦ by
      have h := hA a b
      rw [mul_add] at h ⊢
      convert h using 2)
    (fun a b ↦ by
      rw [div_mul_div_comm, one_mul, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (classExponent_add_le _ _)))
    (by interval) (fun a ↦ by positivity) hρ hc hΓ a b
  have hcen : (cI a b : ℝ) / 2 ^ 40 / (σ a * σ b) =
      ((2 ^ p a : ℕ) : ℝ) * (cI a b : ℝ) * ((2 ^ p b : ℕ) : ℝ) / 2 ^ (40 + 2 * q) := by
    rw [hσ a, hσ b, pow_add, pow_mul' (2 : ℝ) 2 q]
    push_cast
    field_simp
  have hw1 : ∀ a : Fin N, (R a : ℝ) / 2 ^ 62 * ((Mg a : ℝ) / 2 ^ 48 + 9 / 64) =
      (W1 a : ℝ) / 2 ^ 110 := fun a ↦ by
    rw [hW1 a]
    push_cast
    ring
  have hw2 : ∀ a : Fin N, (R a : ℝ) / 2 ^ 62 * (1 / 2 ^ classExponent (cls a) *
      ((Am a : ℝ) / 2 ^ 20)) = (W2 a : ℝ) / 2 ^ 113 := fun a ↦ by
    have he : (2 : ℝ) ^ 31 = 2 ^ classExponent (cls a) * 2 ^ (31 - classExponent (cls a)) := by
      rw [← pow_add, Nat.add_sub_cancel' (classExponent_le _)]
    rw [hW2 a]
    push_cast
    rw [show (2 : ℝ) ^ 113 = 2 ^ 62 * 2 ^ 20 * 2 ^ 31 by norm_num, he]
    field_simp
  have hs : ∀ a : Fin N, 1 / σ a = ((2 ^ p a : ℕ) : ℝ) / 2 ^ q := fun a ↦ by
    rw [hσ a]
    push_cast
    field_simp
  rw [hcen, hw1 a, hw1 b, hw2 a, hw2 b, hs a, hs b] at key
  refine key.trans ?_
  have hc1 : 3072 * (311 / 2 ^ 48) * (1 + 1 / 2 ^ 50) ^ 2 ≤ (((955393 : ℕ) : ℝ)) / 2 ^ 48 := by
    interval
  have hc2 : (1 + 1 / 2 ^ 50 : ℝ) ^ 2 ≤ ((2 : ℕ) : ℝ) := by interval
  have hc3 : 1 / 2 ^ 41 + 1 / 2 ^ 50 * (2 + 1 / 2 ^ 50) * Γ ≤ (1 : ℝ) / 2 ^ 40 := by interval
  gcongr

end NavierStokes.Nonuniqueness.Exact.Ball.Capture
