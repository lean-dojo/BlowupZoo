/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.MassFinal
public import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQBound

/-!
# The bound (4.79) from the two families: the fields `q_j^U` and the mass of the fields `φ_j^U`

## Motivation

(4.79) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is `‖G^U‖ ≤ 4.29`. By
Remark 8 it follows from a matrix `U` above the Gram matrix of the fields `q_j^U`, a matrix `V`
above the Gram matrix of the fields `φ_j^U`, and `U V U ⪯ 4.29² U`. The node family of the even
sector gives `U` as integers on a grid. The mass family gives `V = κ₁ G + κ₂ I` with rational
`κ₁`, `κ₂` and an integer matrix `G`. Which integer matrix stands for `V` in the exact check?

## The idea

The entries of `V` are rational numbers. Rounded down to the grid `2⁻⁴⁰`, with `18` units added
on the diagonal, they give an integer matrix whose quadratic form is above that of `V`, by the
Schur test. With it the matrix of `4.29² U - U V U` has integer entries, and its dense `LDLᵀ`
check has no rounding.

## Main results

All for one example, the November data, and all stored sums that pass the 76 checks of the mass
family.

* `trialMassUpperQ sums`: the rational entries of the upper matrix `κ₁ G + κ₂ I` of the mass
  form; `trialMassUpper_eq_cast`: they are the entries of `trialMassUpper sums`.
* `trialMassVz sums`, `trialSandwichN T sums`: the integer upper matrix on the grid `2⁻⁴⁰`, and
  the integer matrix of `10⁴ (4.29² U - U V U)`.
* `integral_norm_sq_sum_smul_phiEven_le_trialMassVz`: `∫ |∑ₖ cₖ φₖ|² ≤ cᵀ (Vz / 2⁴⁰) c` for all
  `c`.
* `even_amplification_le_of_families`: `EvenAmplificationLe` from the enclosure of the Gram matrix
  of the `q_j^U` at the numbers read from a total, the 76 checks of the mass family, and two dense
  checks.

## Relations

`integral_norm_sq_sum_smul_phiEven_le`, `trialMassUpper` (`Trial/MassFinal.lean`);
`even_amplification_le_of_ldltCheck`, `evenQUpper` (`Forcing/EvenQBound.lean`);
`CAS.Numerics.floorUpper`, `dotProduct_mulVec_le_floorUpper`, `sandwichResidualN` (staged,
`Upstream/SymLean/Numerics/SandwichLDL.lean`). The twin for (4.80) is
`Exact/Trial/GradUpper.lean`. The
enclosure is `abs_integral_inner_qEven_sub_evenQGramQ_le` (`ExactCert/EvenQGram/Bound.lean`), the
76 checks are `trialMassRows_check` (`ExactCert/TrialGram/MassSums.lean`).

## What stays open

The enclosure of the Gram matrix of the `q_j^U`, the two dense checks and the 76 checks of the
mass family are hypotheses here. They are put together for the November data in
`ExactCert/TrialGram/Bound.lean`.
-/

@[expose] public section

open MeasureTheory CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open scoped RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Exact.November

/-- The rational entries of the upper matrix `κ₁ G + κ₂ I` of the mass form of the even inverse
fields, for stored sums `sums`: the numbers of `trialMassUpper sums` with `3.141593` written as
a fraction. -/
def trialMassUpperQ (sums : ℕ → ℕ) (i j : Fin 18) : ℚ :=
  4 * (3141593 / 1000000) * 22 ^ 3 * (93412087671175 / 2 ^ 128) *
      (storedGramOf 18 sums i j : ℚ) +
    if i = j then
      4 * (3141593 / 1000000) * 22 ^ 3 *
        (1368 * (93412087671175 / 2 ^ 128) + 3475759773073571095598415580938 / 2 ^ 128)
    else 0

/-- The upper matrix of the mass form has the rational entries `trialMassUpperQ`. -/
theorem trialMassUpper_eq_cast (sums : ℕ → ℕ) :
    trialMassUpper sums = Matrix.of fun i j ↦ ((trialMassUpperQ sums i j : ℚ) : ℝ) := by
  ext i j
  rw [trialMassUpper_apply, Matrix.of_apply]
  unfold trialMassUpperQ trialMassKappa₁ trialMassKappa₂
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h]
    push_cast
    norm_num
  · rw [ite_eq_right h, ite_eq_right h]
    push_cast
    norm_num

/-- The integer upper matrix of the mass form on the grid `2 ^ (-40)`: the rational entries
rounded down, with `18` units added on the diagonal. -/
def trialMassVz (sums : ℕ → ℕ) : Fin 18 → Fin 18 → ℤ :=
  floorUpper (trialMassUpperQ sums) 40

/-- The integer matrix of `10⁴ (4.29² U - U V U)` as a function of natural numbers, zero outside
`18 × 18`, for `U = evenQUpper T / 2⁴⁰` and `V = trialMassVz sums / 2⁴⁰`: the form that the
proposal of a factor reads. -/
def trialSandwichN (T : ℕ) (sums : ℕ → ℕ) : ℕ → ℕ → ℤ :=
  sandwichResidualN (evenQUpper T) (trialMassVz sums) 40 40 (429 ^ 2) (100 ^ 2)

/-- **The integer upper matrix is above the mass form of the fields `φ_j^U`.** If the stored
sums pass the 76 checks of the mass family, then `∫ |∑ₖ cₖ φₖ|² ≤ cᵀ (Vz / 2⁴⁰) c` for all `c`,
with `Vz = trialMassVz sums`: the hypothesis `hV` of `even_amplification_le_of_ldltCheck`. -/
theorem integral_norm_sq_sum_smul_phiEven_le_trialMassVz (sums : ℕ → ℕ)
    (hsums : ∀ t < 76, trialMassCheck t (sums t) = true) (c : Fin 18 → ℝ) :
    ∫ y, ‖∑ k, c k • phiEven k y‖ ^ 2 ≤
      c ⬝ᵥ (Matrix.of fun i j ↦ (trialMassVz sums i j : ℝ) / 2 ^ 40) *ᵥ c := by
  refine (integral_norm_sq_sum_smul_phiEven_le sums hsums c).trans ?_
  rw [trialMassUpper_eq_cast]
  exact dotProduct_mulVec_le_floorUpper (trialMassUpperQ sums) 40 c

/-- **(4.79) from the two families.** Let the Gram entries of the fields `q_j^U` be within `e`
of the rationals read from a total `T` of the node family, with `18 (e + 2⁻⁴⁰) ≤ 2⁻¹⁸`, let the
stored sums pass the 76 checks of the mass family, and let the dense checks of
`4.29² U - U V U` (shift `0`) and of `U` (shift `τ > 0`) pass, for `U = evenQUpper T / 2⁴⁰` and
`V = trialMassVz sums / 2⁴⁰`. Then `Θ_φ^U ≤ 4.29`. -/
theorem even_amplification_le_of_families {T : ℕ} {e : ℝ}
    (henc : ∀ a b : Fin 18, a ≤ b →
      |(∫ x, ⟪qEven a x, qEven b x⟫) - (evenQGramQ T a b : ℝ)| ≤ e)
    (he : 18 * (e + 1 / 2 ^ 40) ≤ 2 ^ 22 / 2 ^ 40) {sums : ℕ → ℕ}
    (hsums : ∀ t < 76, trialMassCheck t (sums t) = true)
    {L L' : Fin 18 → Fin 18 → ℤ} {d d' : Fin 18 → ℕ} {τ : ℚ}
    (hK : ldltCheck (sandwichResidual (evenQUpper T) (trialMassVz sums) 40 40 (429 ^ 2)
      (100 ^ 2)) L d (2 * 40 + 40) 0 = true)
    (hU : ldltCheck (evenQUpper T) L' d' 40 τ = true) (hτ : 0 < τ) : EvenAmplificationLe :=
  even_amplification_le_of_ldltCheck henc he
    (integral_norm_sq_sum_smul_phiEven_le_trialMassVz sums hsums) hK hU hτ

end NavierStokes.Nonuniqueness.Exact.November
