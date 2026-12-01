/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.GradientParity
public import NavierStokes.Nonuniqueness.Profile.ResidualAssembly
public import NavierStokes.Nonuniqueness.Profile.Compensation
public import NavierStokes.Nonuniqueness.Exact.Compensation.GradientPrograms

/-!
# The frame matrix of the velocity derivative from the node variables of the residual

## Motivation

The inequality (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) is about the symmetric
part of the frame matrix `G` of `∇Ū`. The certificate of the residual (4.65) already computes,
at every node of a grid, the sines and cosines of the node and 26 factors of the profile.
Which polynomial in these 30 numbers is the quadratic form of `G`?

## The idea

Every entry of `G` is `cos² β / s` times a combination of the velocity tables, their first
derivatives and their quotients by `sin β` and `sin θ`, with `cos β`, `sin β`, `cos θ` or
`sin θ` as coefficients. Twelve of the 26 factors occur. The quotients `U₁ / sin β` and
`U₂ / sin β` are not factors, but their quotients by `sin θ` are, and a product with `sin θ`
and the product rule give them and their derivatives in `θ`. So `2 s` times each of the six
entries of the symmetric part is a polynomial with integer coefficients in the node variables
(`gradientMonomials`), of degree at most four. A program on pairs of natural numbers evaluates
the six polynomials at scaled integer variables (`gradientPair`).

## Main results

* `gradientMonomials` (a construction, the same lists for all candidates): `2 s` times the six
  entries `(0,0)`, `(0,1)`, `(0,2)`, `(1,1)`, `(1,2)`, `(2,2)` of the symmetric part, as
  polynomials in the node variables.
* `CandidateCoefficients.symGradientTrig`, `sum_mul_gradientTrig_eq_sym` (all candidates, all
  `β`, `θ`, `w`): the six tables of the symmetric part, and the quadratic form
  `∑ wᵢ wⱼ Gᵢⱼ(β, θ)` as their sum with the weights of a symmetric matrix.
* `CandidateCoefficients.eval_symGradientTrig` (all candidates, all `β`, `θ`): each table has
  the value `1 / (2 s)` times its polynomial at the exact node variables.
* `CandidateCoefficients.symGradientTrig_parityAtβ_zero`, `…_parityAtβ_pi_div_two`,
  `…_parityAtθ_zero`, `…_parityAtθ_pi_div_two` (all candidates): the reflections of the six
  tables, with the signs `evenAtAxis` and `evenAtEquator` in `θ`.
* `pairValue_gradientPair` (all pairs): the program `gradientPair` computes `2^430` times the
  polynomials at the scaled variables, exactly.

## Relations

The parities of the nine entries are those of `Compensation/GradientParity.lean` and level
8's `gradientTrig_parityAtθ_pi_div_two`. `CompactifiedTrig.gradient`,
`CandidateCoefficients.gradientTrig` and `exactNodeVars`, `scaledNodeVars` are level 8's
(`Profile/CompactifiedTrig.lean`, `Profile/GradientTrig.lean`,
`Profile/ResidualAssembly.lean`, `Profile/ResidualRowCheck.lean`), and the node variables are
those of its residual formula `eval_residualTrig_eq_residualFormula`. The polynomials are
`CAS.Numerics.PairMonomial` lists, so `abs_pairPolyValue_sub_le_of_lt` bounds their change under
a change of the variables. The program `gradientPair` is in
`Compensation/GradientPrograms.lean`, with the tests that use it. Level 8's `fluidSymGrad` and
`sum_mul_gradientTrig_eq` are `symGradientTrig` and `sum_mul_gradientTrig_eq_sym` for its
candidate (`Compensation/GradientLevel8.lean`).

## What stays open

Nothing here. The node variables of a candidate at a node have to come from a certificate.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset CompactifiedTrig

/-- `2 s` times the entries `(0,0)`, `(0,1)`, `(0,2)`, `(1,1)`, `(1,2)`, `(2,2)` of the
symmetric part of the frame matrix of the velocity derivative, as polynomials in the node
variables `sin β, cos β, sin θ, cos θ` (indices `0` to `3`) and the factors (index `t + 4` for
the factor `t`). -/
def gradientMonomials : Fin 6 → List PairMonomial :=
  ![[⟨false, 2, [1, 1, 1, 5]⟩, ⟨true, 2, [0, 1, 1, 4]⟩],
    [⟨false, 1, [1, 1, 9]⟩, ⟨true, 1, [1, 1, 2, 16]⟩, ⟨false, 1, [1, 1, 1, 13]⟩,
      ⟨true, 1, [0, 1, 1, 12]⟩],
    [⟨true, 1, [1, 1, 2, 24]⟩, ⟨false, 1, [1, 1, 1, 20]⟩, ⟨true, 1, [0, 1, 1, 19]⟩],
    [⟨false, 2, [1, 1, 3, 16]⟩, ⟨false, 2, [1, 1, 2, 17]⟩, ⟨false, 2, [1, 1, 8]⟩],
    [⟨false, 1, [1, 1, 2, 25]⟩],
    [⟨false, 2, [1, 1, 8]⟩, ⟨false, 2, [1, 1, 3, 16]⟩]]

/-- Every variable of the six polynomials has an index below `30`. -/
theorem gradientMonomials_vars_lt (e : Fin 6) :
    ∀ μ ∈ gradientMonomials e, ∀ v ∈ μ.vars, v < 30 := by
  fin_cases e <;> decide

variable {M L : ℕ}

namespace CandidateCoefficients

variable (B : CandidateCoefficients M L)

/-- The derivative in `θ` of the quotient `U₁ / sin β`, from the factor `U₁ / (sin β sin θ)`
and its derivative: the product rule for `U₁ / sin β = sin θ · U₁ / (sin β sin θ)`. -/
theorem eval_dθ_divSinβ_polar (β θ : ℝ) :
    (divSinβ (B.velocityTrig 1)).dθ.eval β θ =
      (polarDivSinβθ B.velocityTrig).dθ.eval β θ * Real.sin θ +
        (polarDivSinβθ B.velocityTrig).eval β θ * Real.cos θ := by
  have hd := hasDerivAt_eval_θ (divSinβ (B.velocityTrig 1)) β θ
  have he : (divSinβ (B.velocityTrig 1)).eval β =
      fun t ↦ (polarDivSinβθ B.velocityTrig).eval β t * Real.sin t :=
    funext fun t ↦ (B.velocityTrig_supported.eval_polarDivSinβθ_mul_sin β t).symm
  rw [he] at hd
  exact hd.unique
    ((hasDerivAt_eval_θ (polarDivSinβθ B.velocityTrig) β θ).mul (Real.hasDerivAt_sin θ))

/-- The derivative in `θ` of the quotient `U₂ / sin β`, from the factor `U₂ / (sin β sin θ)`
and its derivative. -/
theorem eval_dθ_divSinβ_swirl (β θ : ℝ) :
    (divSinβ (B.velocityTrig 2)).dθ.eval β θ =
      (swirlDivSinβθ B.velocityTrig).dθ.eval β θ * Real.sin θ +
        (swirlDivSinβθ B.velocityTrig).eval β θ * Real.cos θ := by
  have hd := hasDerivAt_eval_θ (divSinβ (B.velocityTrig 2)) β θ
  have he : (divSinβ (B.velocityTrig 2)).eval β =
      fun t ↦ (swirlDivSinβθ B.velocityTrig).eval β t * Real.sin t :=
    funext fun t ↦ (B.velocityTrig_supported.eval_swirlDivSinβθ_mul_sin β t).symm
  rw [he] at hd
  exact hd.unique
    ((hasDerivAt_eval_θ (swirlDivSinβθ B.velocityTrig) β θ).mul (Real.hasDerivAt_sin θ))

/-! ### The symmetric part as six tables -/

/-- The six tables of the symmetric part of the frame matrix of the velocity derivative, in
the order `(0,0), (0,1), (0,2), (1,1), (1,2), (2,2)`. -/
noncomputable def symGradientTrig (e : Fin 6) : TrigPoly2 (2 * M + 4) (2 * L + 4) ℝ :=
  ![B.gradientTrig 0 0, (1 / 2 : ℝ) • (B.gradientTrig 0 1 + B.gradientTrig 1 0),
    (1 / 2 : ℝ) • (B.gradientTrig 0 2 + B.gradientTrig 2 0), B.gradientTrig 1 1,
    (1 / 2 : ℝ) • (B.gradientTrig 1 2 + B.gradientTrig 2 1), B.gradientTrig 2 2] e

/-- **The quadratic form of the frame matrix is the form of its symmetric part**: for every
candidate and all `β`, `θ`, `w`, `∑ wᵢ wⱼ Gᵢⱼ(β, θ)` is the sum of the six tables of the
symmetric part with the weights `w₀², 2 w₀ w₁, 2 w₀ w₂, w₁², 2 w₁ w₂, w₂²`. -/
theorem sum_mul_gradientTrig_eq_sym (β θ : ℝ) (w : Fin 3 → ℝ) :
    ∑ i, ∑ j, w i * w j * (B.gradientTrig i j).eval β θ =
      ∑ e, symmetricSixWeight w e * (B.symGradientTrig e).eval β θ := by
  simp only [Fin.sum_univ_three, Fin.sum_univ_six, symmetricSixWeight, symGradientTrig,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val, eval_smul, eval_add, Algebra.algebraMap_self,
    RingHom.id_apply]
  ring

/-- **The symmetric part of the frame matrix of the velocity derivative at a node.** For every
candidate, with scale `s`, every entry `e` and all `β`, `θ`: the table of the entry has the
value `1 / (2 s)` times the polynomial `gradientMonomials e` at the exact node variables. -/
theorem eval_symGradientTrig (e : Fin 6) (β θ : ℝ) :
    (B.symGradientTrig e).eval β θ =
      1 / (2 * B.scale) * pairPolyValue (gradientMonomials e) (exactNodeVars B β θ) := by
  have h1 := B.velocityTrig_supported.eval_polarDivSinβθ_mul_sin β θ
  have h2 := B.velocityTrig_supported.eval_swirlDivSinβθ_mul_sin β θ
  have h3 := B.eval_dθ_divSinβ_polar β θ
  have h4 := B.eval_dθ_divSinβ_swirl β θ
  fin_cases e <;>
    simp (disch := omega) only [symGradientTrig, gradientMonomials, pairPolyValue,
      PairMonomial.sign, List.map, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil,
      Bool.cond_false, Bool.cond_true, gradientTrig, CompactifiedTrig.gradient,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val, eval_smul, eval_add, eval_sub, eval_resize, eval_mul,
      eval_cosβ, eval_sinβ, eval_cosθ, Algebra.algebraMap_self, RingHom.id_apply,
      exactNodeVars, List.getD_cons_zero, List.getD_cons_succ, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, h3, h4, ← h1, ← h2] <;>
    push_cast <;>
    ring

/-! ### The parities of the six tables -/

/-- Every table of the symmetric part is even in `β` about `0`. -/
theorem symGradientTrig_parityAtβ_zero (e : Fin 6) :
    (B.symGradientTrig e).ParityAtβ 0 true := by
  have h := B.gradientTrig_parityAtβ_zero
  fin_cases e
  · exact h 0 0
  · exact ((h 0 1).add (h 1 0)).smul _
  · exact ((h 0 2).add (h 2 0)).smul _
  · exact h 1 1
  · exact ((h 1 2).add (h 2 1)).smul _
  · exact h 2 2

/-- Every table of the symmetric part is even in `β` about `π/2`. -/
theorem symGradientTrig_parityAtβ_pi_div_two (e : Fin 6) :
    (B.symGradientTrig e).ParityAtβ (Real.pi / 2) true := by
  have h := B.gradientTrig_parityAtβ_pi_div_two
  fin_cases e
  · exact h 0 0
  · exact ((h 0 1).add (h 1 0)).smul _
  · exact ((h 0 2).add (h 2 0)).smul _
  · exact h 1 1
  · exact ((h 1 2).add (h 2 1)).smul _
  · exact h 2 2

/-- About the axis `θ = 0` the tables of the entries `(0,1)` and `(0,2)` are odd and the
others even. -/
theorem symGradientTrig_parityAtθ_zero (e : Fin 6) :
    (B.symGradientTrig e).ParityAtθ 0 (evenAtAxis e) := by
  have h := B.gradientTrig_parityAtθ_zero
  fin_cases e
  · exact h 0 0
  · exact ((h 0 1).add (h 1 0)).smul _
  · exact ((h 0 2).add (h 2 0)).smul _
  · exact h 1 1
  · exact ((h 1 2).add (h 2 1)).smul _
  · exact h 2 2

/-- About the equator `θ = π/2` the tables of the entries `(0,1)` and `(1,2)` are odd and the
others even. -/
theorem symGradientTrig_parityAtθ_pi_div_two (e : Fin 6) :
    (B.symGradientTrig e).ParityAtθ (Real.pi / 2) (evenAtEquator e) := by
  have h := B.gradientTrig_parityAtθ_pi_div_two
  fin_cases e
  · exact h 0 0
  · exact ((h 0 1).add (h 1 0)).smul _
  · exact ((h 0 2).add (h 2 0)).smul _
  · exact h 1 1
  · exact ((h 1 2).add (h 2 1)).smul _
  · exact h 2 2

end CandidateCoefficients

/-! ### The program -/

-- The proof evaluates powers of two up to `2 ^ 430`, above 256, the default limit up to which a
-- power is evaluated.
set_option exponentiation.threshold 1024 in
/-- The pair code evaluates the six polynomials: its value is `2^430` times the polynomial at
the scaled variables, for all pairs. -/
theorem pairValue_gradientPair (x : ℕ → ℕ × ℕ) (e : Fin 6) :
    ((pairValue (gradientPair x e) : ℤ) : ℝ) =
      2 ^ 430 * pairPolyValue (gradientMonomials e) (scaledNodeVars x) := by
  fin_cases e <;>
    simp only [gradientPair, gradientMonomials, pairPolyValue, PairMonomial.sign, scaledNodeVars,
      List.map, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.cond_false,
      Bool.cond_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    norm_num <;>
    ring

end NavierStokes.SpectralProfile
