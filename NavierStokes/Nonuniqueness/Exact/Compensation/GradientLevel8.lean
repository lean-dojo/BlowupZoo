/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.GradientNodes
public import NavierStokes.Nonuniqueness.Exact.Compensation.SymmetricTables
public import NavierStokes.Nonuniqueness.Profile.FluidCompensation

/-!
# The six entries of the frame matrix: level 8's statements are cases

## Motivation

`Compensation/GradientNodes.lean` and `Compensation/SymmetricTables.lean` state, for every
candidate and for every six entries, two facts that level 8 proves inside its certificate of the
fluid compensation, the first for its own candidate. Are level 8's statements cases of the
general ones?

## The idea

Yes. Level 8's entry `fluidSymGrad e β θ` is the value of the table `symGradientTrig e` of its
candidate, by unfolding. So its form of the frame matrix in six entries is
`CandidateCoefficients.sum_mul_gradientTrig_eq_sym` for that candidate. Its bound of the change
of the form of six entries is `neg_le_sum_symmetricSixWeight_of_abs_sub_le` with `V = 0` and
`T = 0`, applied to the entries and to their negatives.

## Main results

* `fluidSymGrad_eq_eval_symGradientTrig` (one example, level 8's candidate): level 8's entry of
  the symmetric part is the value of the table of the general definition.
* Two `example`s (the first for one example, level 8's candidate; the second for all six
  entries): the statements of level 8's `sum_mul_gradientTrig_eq` and
  `abs_sum_symmetricSixWeight_le`, proved from the general theorems.

## Relations

Level 8: `fluidSymGrad`, `fluidSixPair` (`Profile/FluidCompensationValues.lean`),
`sum_mul_gradientTrig_eq` (`Profile/FluidCompensation.lean`), `abs_sum_symmetricSixWeight_le`
(`Profile/FluidCompensationBlocks.lean`). General: `CandidateCoefficients.symGradientTrig`,
`sum_mul_gradientTrig_eq_sym` (`Compensation/GradientNodes.lean`),
`neg_le_sum_symmetricSixWeight_of_abs_sub_le` (`Compensation/SymmetricTables.lean`). No module
of the certificates imports this one.

## What stays open

Level 8 is not edited, so it keeps its own proofs of both statements.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset Nonuniqueness

/-- Level 8's entry `e` of the symmetric part of the frame matrix of its candidate is the value
of the table `symGradientTrig e` of that candidate. -/
theorem fluidSymGrad_eq_eval_symGradientTrig (e : Fin 6) (β θ : ℝ) :
    fluidSymGrad e β θ = (frozenCandidate.symGradientTrig e).eval β θ := by
  fin_cases e <;>
    simp only [fluidSymGrad, fluidSixPair, CandidateCoefficients.symGradientTrig,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val, eval_smul, eval_add, Algebra.algebraMap_self,
      RingHom.id_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    ring

/-- Level 8's `sum_mul_gradientTrig_eq` is `CandidateCoefficients.sum_mul_gradientTrig_eq_sym`
for its candidate. -/
example : type_of% @sum_mul_gradientTrig_eq := by
  intro β θ w
  rw [frozenCandidate.sum_mul_gradientTrig_eq_sym]
  exact sum_congr rfl fun e _ ↦ by rw [fluidSymGrad_eq_eval_symGradientTrig]

/-- Level 8's `abs_sum_symmetricSixWeight_le` is `neg_le_sum_symmetricSixWeight_of_abs_sub_le`
with `V = 0` and `T = 0`, for the entries and for their negatives. -/
example : type_of% @abs_sum_symmetricSixWeight_le := by
  intro E ε hE v
  have h1 := neg_le_sum_symmetricSixWeight_of_abs_sub_le (E := E) (V := fun _ ↦ 0) (δ := ε)
    (T := 0) (w := v) (fun e ↦ by simpa using hE e) (by simp)
  have h2 := neg_le_sum_symmetricSixWeight_of_abs_sub_le (E := fun e ↦ -E e) (V := fun _ ↦ 0)
    (δ := ε) (T := 0) (w := v) (fun e ↦ by simpa using hE e) (by simp)
  have e2 : ∑ e, symmetricSixWeight v e * -E e = -∑ e, symmetricSixWeight v e * E e := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun e _ ↦ by ring
  rw [e2] at h2
  rw [abs_le]
  constructor <;> linarith

end NavierStokes.SpectralProfile
