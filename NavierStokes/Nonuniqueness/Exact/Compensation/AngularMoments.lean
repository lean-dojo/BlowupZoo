/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.EntryIntegral
public import NavierStokes.Nonuniqueness.Ball.AngularMoments

/-!
# The angular integrals of an expansion in fixed point

## Motivation

The entries of the matrix (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) contain the
angular integrals `∫₀^π aᵢ a'ⱼ g_n sin θ dθ` of two Bessel fields against the angular functions
of `Q`. Their closed form is a sum of about `l + l'` rational numbers with denominators up to
`2 · 4^(l + l')`, which is slow in exact arithmetic. Which integers, computed without fractions,
enclose an angular integral, and with what error?

## The idea

With `D = 2 · 4^(l + l')`, `D aᵢ a'ⱼ` is a sum of cosines or sines with natural weights, the
packed convolutions of the integer Legendre coefficients. The moment of one cosine against
`g_n sin θ` is a rational number, which is rounded on the grid `2^(-(w+1))`, and the moment of
one sine is a multiple of `π / 4`. So `2^(w+1) D` times the integral is an integer plus
`π 2^(w+1) / 4` times an integer, with an error of at most the sum of the weights. Level 8 has
this for the angular functions of the March matrix; the proofs only use that the function is
one term with coefficient `1`, which holds for every family.

## Main results

For every term with coefficient `1`, all degrees `l, l' ≤ 99`, both families and all frame
components (scope: all):

* `termMomentRat`, `termMomentPi`: the two integers.
* `abs_termMomentRat_sub_le`, `four_mul_piMoment_eq_termMomentPi`: the rational part within
  the weight sum, and the `π` part exactly.
* `Expansion.abs_angularIntegral_sub_fixed_le`: the enclosure of an angular integral of an
  expansion.
* `angularMomentRat_eq_termMomentRat`, `angularMomentPi_eq_termMomentPi`: level 8's integers are
  the case of the March term, and the two `example`s at the end derive level 8's two bounds.

## Relations

`collectedAngularSum`, `scaledRatFixed`, `scaledPiInt`, `angularMomentWeight`,
`abs_ratMoment_scaledTerms_sub_le` and `piMoment_scaledTerms_eq` are level 8's
(`NavierStokes/Nonuniqueness/Ball/AngularMoments.lean`), which states the result for
`compensationModeTerm`. The closed form is `Expansion.angularIntegral_eq_collected`
(`EntryIntegral`).

## What stays open

The integers are not tabulated for the November matrices here. For the five entries of `Q`
with the March angular families level 8's table applies (`Ball/AngularTable.lean`). The cost of
one integer in the kernel is in the README of `Exact/`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): (6.6), p. 63; Section 7.2, p. 66.
-/

@[expose] public section

open Finset PDE.Analysis PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball CAS.Numerics
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact

/-- The rational part of `2^(w+1) D ∫₀^π aᵢ a'ⱼ t sin θ`, rounded, for a term `t` and
`D = 2 · 4^(l + l')`. -/
def termMomentRat (w : ℕ) (t : TrigTerm) (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) : ℤ :=
  collectedAngularSum Neg.neg
    (fun J J' u v f s ↦ scaledRatFixed w (J + J') (packedConvolution J J' u v) f s t)
    k l k' l' i j

/-- Four times the `π` part of `D ∫₀^π aᵢ a'ⱼ t sin θ`, for a term `t`. -/
def termMomentPi (t : TrigTerm) (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) :
    ℤ :=
  collectedAngularSum Neg.neg
    (fun J J' u v f s ↦ scaledPiInt (J + J') (packedConvolution J J' u v) f s t) k l k' l' i j

/-- Level 8's rational integer is the case of the March term. -/
theorem angularMomentRat_eq_termMomentRat (w : ℕ) (k : ModeKind) (l : ℕ) (k' : ModeKind)
    (l' : ℕ) (i j : Fin 3) (n : ℕ) :
    angularMomentRat w k l k' l' i j n =
      termMomentRat w (compensationModeTerm (compensationSlot i j) n) k l k' l' i j :=
  rfl

/-- Level 8's `π` integer is the case of the March term. -/
theorem angularMomentPi_eq_termMomentPi (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) (n : ℕ) :
    angularMomentPi k l k' l' i j n =
      termMomentPi (compensationModeTerm (compensationSlot i j) n) k l k' l' i j :=
  rfl

/-- Every function of a family is a term with coefficient `1`. -/
theorem TrigFamily.term_coeff (f : TrigFamily) (n : ℕ) : (f.term n).coeff = 1 := by
  cases f <;> rfl

/-- **The rational part**, for a term with coefficient `1`: within the weight sum on the grid
`2^(-(w+1))`. -/
theorem abs_termMomentRat_sub_le (w : ℕ) {t : TrigTerm} (ht : t.coeff = 1) (k : ModeKind)
    (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) :
    |2 ^ (w + 1) * (2 * 4 ^ (l + l')) *
        ((trigTermsMul (collectedAngularTerms k l k' l' i j) [t]).map TrigTerm.ratMoment).sum -
        termMomentRat w t k l k' l' i j| ≤ angularMomentWeight k l k' l' i j := by
  have hD : (0 : ℚ) ≤ 2 * 4 ^ (l + l') := by positivity
  have hc : (2 * 4 ^ (l + l') : ℚ) * (1 / (2 * 4 ^ (l + l'))) = 1 := by field_simp
  have hc' : (2 * 4 ^ (l + l') : ℚ) * -(1 / (2 * 4 ^ (l + l'))) = -1 := by field_simp
  have one : |(1 : ℚ)| = 1 := abs_one
  have mone : |(-1 : ℚ)| = 1 := by norm_num
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [collectedAngularTerms, termMomentRat, angularMomentWeight,
      collectedAngularSum, h₁, h₂, trigTermsMul_append_left, List.map_append, List.sum_append,
      id] <;>
    push_cast
  · exact abs_two_runs_sub_le hD hc hc one one
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht)
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht) (by ring)
  · exact abs_two_runs_sub_le hD hc' hc mone one
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht)
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht) (by ring)
  · simp [trigTermsMul]
  · exact abs_two_runs_sub_le hD hc' hc mone one
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht)
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht) (by ring)
  · exact abs_two_runs_sub_le hD hc hc' one mone
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht)
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht) (by ring)
  · simp [trigTermsMul]
  · simp [trigTermsMul]
  · simp [trigTermsMul]
  · simp [trigTermsMul]

/-- **The `π` part**, for a term with coefficient `1`, is exact: four times it is
`termMomentPi` over `D`. -/
theorem four_mul_piMoment_eq_termMomentPi {t : TrigTerm} (ht : t.coeff = 1) (k : ModeKind) (l : ℕ)
    (k' : ModeKind) (l' : ℕ) (i j : Fin 3) :
    4 * (2 * 4 ^ (l + l')) *
        ((trigTermsMul (collectedAngularTerms k l k' l' i j) [t]).map TrigTerm.piMoment).sum =
        termMomentPi t k l k' l' i j := by
  have hc : (2 * 4 ^ (l + l') : ℚ) * (1 / (2 * 4 ^ (l + l'))) = 1 := by field_simp
  have hc' : (2 * 4 ^ (l + l') : ℚ) * -(1 / (2 * 4 ^ (l + l'))) = -1 := by field_simp
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [collectedAngularTerms, termMomentPi, collectedAngularSum, h₁, h₂,
      trigTermsMul_append_left, List.map_append, List.sum_append] <;>
    push_cast
  · exact four_mul_two_runs_eq hc hc (piMoment_scaledTerms_eq _ _ _ _ _ ht)
      (piMoment_scaledTerms_eq _ _ _ _ _ ht) (by ring)
  · exact four_mul_two_runs_eq hc' hc (piMoment_scaledTerms_eq _ _ _ _ _ ht)
      (piMoment_scaledTerms_eq _ _ _ _ _ ht) (by ring)
  · simp [trigTermsMul]
  · exact four_mul_two_runs_eq hc' hc (piMoment_scaledTerms_eq _ _ _ _ _ ht)
      (piMoment_scaledTerms_eq _ _ _ _ _ ht) (by ring)
  · exact four_mul_two_runs_eq hc hc' (piMoment_scaledTerms_eq _ _ _ _ _ ht)
      (piMoment_scaledTerms_eq _ _ _ _ _ ht) (by ring)
  · simp [trigTermsMul]
  · simp [trigTermsMul]
  · simp [trigTermsMul]
  · simp [trigTermsMul]

/-- **An angular integral of an expansion in fixed point.** For degrees `l, l' ≤ 99`, with
`D = 2 · 4^(l + l')` and `t` the term of the `n`-th angular function of the entry `(i, j)`,

`|2^(w+1) D ∫₀^π aᵢ a'ⱼ g_n sin θ dθ - (termMomentRat w t + π 2^(w+1) termMomentPi t / 4)|`

is at most the weight sum `angularMomentWeight`. The two integers are computed without
fractions. -/
theorem Expansion.abs_angularIntegral_sub_fixed_le {M L : ℕ} (Q : Expansion M L) (w : ℕ)
    (k : ModeKind) {l : ℕ} (hl : l ≤ 99) (k' : ModeKind) {l' : ℕ} (hl' : l' ≤ 99) (i j : Fin 3)
    (n : ℕ) :
    |2 ^ (w + 1) * (2 * 4 ^ (l + l')) * Q.angularIntegral k l k' l' i j n -
        (termMomentRat w ((Q.angular (compensationSlot i j)).term n) k l k' l' i j +
          Real.pi * 2 ^ (w + 1) *
            termMomentPi ((Q.angular (compensationSlot i j)).term n) k l k' l' i j / 4)| ≤
      angularMomentWeight k l k' l' i j := by
  rw [Q.angularIntegral_eq_collected k hl k' hl']
  have ht := (Q.angular (compensationSlot i j)).term_coeff n
  set t := (Q.angular (compensationSlot i j)).term n
  set R := ((trigTermsMul (collectedAngularTerms k l k' l' i j) [t]).map
    TrigTerm.ratMoment).sum
  set P := ((trigTermsMul (collectedAngularTerms k l k' l' i j) [t]).map
    TrigTerm.piMoment).sum
  have hR := abs_termMomentRat_sub_le w ht k l k' l' i j
  have hP := four_mul_piMoment_eq_termMomentPi ht k l k' l' i j
  have hP' : (4 * (2 * 4 ^ (l + l')) * (P : ℝ)) = (termMomentPi t k l k' l' i j : ℝ) := by
    exact_mod_cast hP
  have e : 2 ^ (w + 1) * (2 * 4 ^ (l + l')) * ((R : ℝ) + Real.pi * (P : ℝ)) -
      ((termMomentRat w t k l k' l' i j : ℝ) +
        Real.pi * 2 ^ (w + 1) * termMomentPi t k l k' l' i j / 4) =
      (((2 ^ (w + 1) * (2 * 4 ^ (l + l')) * R - termMomentRat w t k l k' l' i j : ℚ)) : ℝ) := by
    push_cast
    linear_combination (Real.pi * 2 ^ (w + 1) / 4) * hP'
  rw [e, ← Rat.cast_abs]
  exact_mod_cast hR

/-- Level 8's bound of the rational part for the March matrix is the case of the March term. -/
example (w : ℕ) (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (n : ℕ) :
    |2 ^ (w + 1) * (2 * 4 ^ (l + l')) *
        ((trigTermsMul (collectedAngularTerms k l k' l' i j)
          [compensationModeTerm (compensationSlot i j) n]).map TrigTerm.ratMoment).sum -
        angularMomentRat w k l k' l' i j n| ≤ angularMomentWeight k l k' l' i j :=
  abs_termMomentRat_sub_le w (compensationModeTerm_coeff _ n) k l k' l' i j

/-- Level 8's identity of the `π` part for the March matrix is the case of the March term. -/
example (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (n : ℕ) :
    4 * (2 * 4 ^ (l + l')) *
        ((trigTermsMul (collectedAngularTerms k l k' l' i j)
          [compensationModeTerm (compensationSlot i j) n]).map TrigTerm.piMoment).sum =
        angularMomentPi k l k' l' i j n :=
  four_mul_piMoment_eq_termMomentPi (compensationModeTerm_coeff _ n) k l k' l' i j

end NavierStokes.Nonuniqueness.Exact
