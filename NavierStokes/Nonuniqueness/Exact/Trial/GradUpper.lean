/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.GradFinal
public import NavierStokes.Nonuniqueness.Exact.Trial.MassUpper

/-!
# The bound (4.80) from the two families: the fields `q_j^U` and the gradients of the `φ_j^U`

## Motivation

(4.80) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is `‖∇G^U‖ ≤ 4.8`. By
Remark 8 it follows from a matrix `U` above the Gram matrix of the fields `q_j^U`, a matrix `V`
above the Gram matrix of the gradients `∇φ_j^U`, and `U V U ⪯ 4.8² U`. The gradient family gives
`V = κ₁ S + κ₂ I` with rational `κ₁`, `κ₂` and an integer matrix `S`. Which integer matrix
stands for `V` in the exact check?

## The idea

As for the mass (`Exact/Trial/MassUpper.lean`): the entries of `V` are rational numbers; rounded
down to the grid `2⁻⁴⁰`, with `18` units added on the diagonal, they give an integer matrix whose
quadratic form is above that of `V`. With it the matrix of `4.8² U - U V U` has integer entries,
and its dense `LDLᵀ` check has no rounding.

## Main results

* `smul_of_add_diagonal_eq_cast` (scope: all sizes, all rational `κ₁`, `κ₂`, all integer
  matrices): the matrix `κ₁ S + κ₂ I` has the rational entries `κ₁ Sᵢⱼ + κ₂ δᵢⱼ`.
* `trialGradKappaQ₁`, `trialGradKappaQ₂`, `trialGradUpperQ sums`, `trialGradUpper_eq_cast` (one
  example, the November data): the rational entries of the upper matrix of the gradient form.
* `trialGradVz sums` (one example): the integer upper matrix on the grid `2⁻⁴⁰`.
* `sum_integral_norm_sq_sum_smul_fderiv_phiEven_le_trialGradVz` (one example; all sound stored
  columns and all stored values that pass the 302 checks): `∑ᵢ ∫ |∑ₖ cₖ ∂ᵢφₖ|² ≤ cᵀ (Vz / 2⁴⁰) c`.
* `even_grad_amplification_le_of_families` (one example): `EvenGradAmplificationLe` from the
  enclosure of the Gram matrix of the `q_j^U`, the sound columns, the 302 checks of the gradient
  family, the sum of the row weights and two dense checks.

## Relations

`sum_integral_norm_sq_sum_smul_fderiv_phiEven_le`, `trialGradUpper`
(`Exact/Trial/GradFinal.lean`); `even_grad_amplification_le_of_ldltCheck`, `evenQUpper`
(`Exact/Forcing/EvenQBound.lean`); `CAS.Numerics.floorUpper`, `dotProduct_mulVec_le_floorUpper`
(staged, `Upstream/SymLean/Numerics/SandwichLDL.lean`). The twin for (4.79)
is `Exact/Trial/MassUpper.lean`. The hypotheses are put together for the November data in
`ExactCert/TrialGram/GradBound.lean`.

## What stays open

The enclosure of the Gram matrix of the `q_j^U`, the sound columns, the 302 checks, the sum of
the row weights and the two dense checks are hypotheses here.
-/

@[expose] public section

open MeasureTheory CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile (trigTableLiteral606 trigTableLiteral612)
open scoped RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- **A matrix `κ₁ S + κ₂ I` with rational `κ₁`, `κ₂` and an integer matrix `S` has the rational
entries `κ₁ Sᵢⱼ + κ₂ δᵢⱼ`.** For all sizes. -/
theorem smul_of_add_diagonal_eq_cast {n : ℕ} (κ₁ κ₂ : ℚ) (S : Fin n → Fin n → ℤ) :
    (κ₁ : ℝ) • Matrix.of (fun i j ↦ (S i j : ℝ)) + Matrix.diagonal (fun _ ↦ (κ₂ : ℝ)) =
      Matrix.of fun i j ↦ ((κ₁ * S i j + if i = j then κ₂ else 0 : ℚ) : ℝ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  split_ifs <;> push_cast <;> ring

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.November

/-- The coefficient `κ₁` of the upper matrix of the gradient form as a rational number:
`trialGradKappa₁` with `3.141593` written as a fraction. -/
def trialGradKappaQ₁ : ℚ :=
  4 * (3141593 / 1000000) * 22 ^ 3 *
    (513 / 512 * (3141593 / 1000000) / (606 * 612 * 176 ^ 2 * 2 ^ 66))

/-- The coefficient `κ₂` of the upper matrix of the gradient form as a rational number:
`trialGradKappa₂` with `3.141593` written as a fraction. -/
def trialGradKappaQ₂ : ℚ :=
  4 * (3141593 / 1000000) * 22 ^ 3 *
    (5437 * (513 / 512 * (3141593 / 1000000) / (606 * 612 * 176 ^ 2 * 2 ^ 66)) +
      513 * (3141593 / 1000000 / 606 * 1498449373 * (18 * (2425 / 10 ^ 21))))

/-- The rational `κ₁` is the real one. -/
theorem cast_trialGradKappaQ₁ : (trialGradKappaQ₁ : ℝ) = trialGradKappa₁ := by
  unfold trialGradKappaQ₁ trialGradKappa₁
  push_cast
  norm_num

/-- The rational `κ₂` is the real one. -/
theorem cast_trialGradKappaQ₂ : (trialGradKappaQ₂ : ℝ) = trialGradKappa₂ := by
  unfold trialGradKappaQ₂ trialGradKappa₂
  push_cast
  norm_num

/-- The rational entries of the upper matrix `κ₁ S + κ₂ I` of the gradient form of the even
inverse fields, for stored values `sums`. -/
def trialGradUpperQ (sums : ℕ → ℕ) (i j : Fin 18) : ℚ :=
  trialGradKappaQ₁ * (storedGradOf 18 sums i j : ℚ) + if i = j then trialGradKappaQ₂ else 0

/-- The upper matrix of the gradient form has the rational entries `trialGradUpperQ`. -/
theorem trialGradUpper_eq_cast (sums : ℕ → ℕ) :
    trialGradUpper sums = Matrix.of fun i j ↦ ((trialGradUpperQ sums i j : ℚ) : ℝ) := by
  rw [trialGradUpper, ← cast_trialGradKappaQ₁, ← cast_trialGradKappaQ₂]
  exact smul_of_add_diagonal_eq_cast trialGradKappaQ₁ trialGradKappaQ₂
    (fun i j ↦ storedGradOf 18 sums i j)

/-- The integer upper matrix of the gradient form on the grid `2 ^ (-40)`: the rational entries
rounded down, with `18` units added on the diagonal. -/
def trialGradVz (sums : ℕ → ℕ) : Fin 18 → Fin 18 → ℤ :=
  floorUpper (trialGradUpperQ sums) 40

/-- **The integer upper matrix is above the gradient form of the fields `φ_j^U`.** For sound
stored columns and stored values that pass the 302 checks of the gradient family, with the sum
of the integer row weights at most `1498449373 · 2¹²⁸`:
`∑ᵢ ∫ |∑ₖ cₖ ∂ᵢφₖ|² ≤ cᵀ (Vz / 2⁴⁰) c` for all `c`, with `Vz = trialGradVz sums`: the hypothesis
`hV` of `even_grad_amplification_le_of_ldltCheck`. -/
theorem sum_integral_norm_sq_sum_smul_fderiv_phiEven_le_trialGradVz {G : ℕ → ℕ → ℕ}
    (hG : GradColumnsSound (gradAngularWeight 612 trigTableLiteral612) EvenInteraction.thetaRow
      G) (sums : ℕ → ℕ)
    (hsums : ∀ a, 1 ≤ a → a ≤ 302 → trialGradCheckOf G a (sums a) = true)
    (hW : ∑ a ∈ Finset.range 302, gradRowWeight trigTableLiteral606 (a + 1) ≤
      1498449373 * 2 ^ 128) (c : Fin 18 → ℝ) :
    ∑ i : Fin 3, ∫ y, ‖∑ k, c k • fderiv ℝ (phiEven k) y (EuclideanSpace.single i 1)‖ ^ 2 ≤
      c ⬝ᵥ (Matrix.of fun i j ↦ (trialGradVz sums i j : ℝ) / 2 ^ 40) *ᵥ c := by
  refine (sum_integral_norm_sq_sum_smul_fderiv_phiEven_le hG sums hsums hW c).trans ?_
  rw [trialGradUpper_eq_cast]
  exact dotProduct_mulVec_le_floorUpper (trialGradUpperQ sums) 40 c

/-- **(4.80) from the two families.** Let the Gram entries of the fields `q_j^U` be within `e`
of the rationals read from a total `T` of the node family, with `18 (e + 2⁻⁴⁰) ≤ 2⁻¹⁸`, let the
stored columns be sound, let the stored values pass the 302 checks of the gradient family, let
the sum of the integer row weights be at most `1498449373 · 2¹²⁸`, and let the dense checks of
`4.8² U - U V U` (shift `0`) and of `U` (shift `τ > 0`) pass, for `U = evenQUpper T / 2⁴⁰` and
`V = trialGradVz sums / 2⁴⁰`. Then `Θ_∇φ^U ≤ 4.8`. -/
theorem even_grad_amplification_le_of_families {T : ℕ} {e : ℝ}
    (henc : ∀ a b : Fin 18, a ≤ b →
      |(∫ x, ⟪qEven a x, qEven b x⟫) - (evenQGramQ T a b : ℝ)| ≤ e)
    (he : 18 * (e + 1 / 2 ^ 40) ≤ 2 ^ 22 / 2 ^ 40) {G : ℕ → ℕ → ℕ}
    (hG : GradColumnsSound (gradAngularWeight 612 trigTableLiteral612) EvenInteraction.thetaRow
      G) {sums : ℕ → ℕ}
    (hsums : ∀ a, 1 ≤ a → a ≤ 302 → trialGradCheckOf G a (sums a) = true)
    (hW : ∑ a ∈ Finset.range 302, gradRowWeight trigTableLiteral606 (a + 1) ≤
      1498449373 * 2 ^ 128)
    {L L' : Fin 18 → Fin 18 → ℤ} {d d' : Fin 18 → ℕ} {τ : ℚ}
    (hK : ldltCheck (sandwichResidual (evenQUpper T) (trialGradVz sums) 40 40 (48 ^ 2)
      (10 ^ 2)) L d (2 * 40 + 40) 0 = true)
    (hU : ldltCheck (evenQUpper T) L' d' 40 τ = true) (hτ : 0 < τ) : EvenGradAmplificationLe :=
  even_grad_amplification_le_of_ldltCheck henc he
    (sum_integral_norm_sq_sum_smul_fderiv_phiEven_le_trialGradVz hG sums hsums hW) hK hU hτ

end NavierStokes.Nonuniqueness.Exact.November
