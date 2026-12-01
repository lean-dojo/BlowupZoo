/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientColumnSums
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientAngularGram

/-!
# The two weighted derivative tables with `cot θ` as sums over the columns, at every angle

## Motivation

The Gram matrix of the gradients of the 25 stored odd inverse fields is behind (4.82) of Hou,
Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43). The entries `(θ, φ)` and `(φ, φ)` of
the derivative of an axisymmetric field contain `cot θ`. `GradientColumnSums.lean` writes the
two weighted tables as sums over the columns only after multiplication by `sin θ`. Which
functions of `θ` do the two tables have at every angle, also at the nodes `θ = 0` of a rule?

## The idea

The angular parts that are divided by `sin θ` are `T_l` and `sin((2l+2)θ)`. Both are `sin θ`
times a finite cosine sum: `polarOverSin L l` and `evenSineQuotient l`. These quotients are
continuous. A table is continuous in `θ`, so the two tables are the sums with the quotients at
every `θ`: two continuous functions that agree where `sin θ ≠ 0` are equal.

## Main results

* `Eigenpair.CandidateCoefficients.eval_partWeightedGradientTrig_one_two`,
  `eval_partWeightedGradientTrig_two_two` (scope: all stored odd fields, both parts, all `β`,
  `θ`): the tables `(θ, φ)` and `(φ, φ)` of a part as sums over the columns, with the mask of
  the part.
* `Eigenpair.CandidateCoefficients.eval_weightedGradientTrig_one_two`,
  `eval_weightedGradientTrig_two_two` (all stored odd fields, all `β`, `θ`): the same for the
  whole field, over all columns.

## Relations

Uses `GradientColumnForms.one_two`, `GradientColumnForms.two_two`, `partGradientColumnForms`,
`gradientColumnForms`, `gradQuotientRow` (`Exact/OddFields/GradientColumnSums.lean`),
`polarOverSin`, `polarAngularBasis_eq_sin_mul`, `continuous_polarOverSin`
(`Exact/OddFields/GradientAngularGram.lean`) and `PDE.Analysis.evenSineQuotient`,
`sin_mul_evenSineQuotient`, `continuous_evenSineQuotient`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/SineQuotient.lean`, staged). No
module uses the theorems of this module yet.

## What stays open

Nothing is evaluated or enclosed here.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open PDE.Analysis Finset

variable {M L : ℕ} (B : CandidateCoefficients M L)

/-- **The table `(θ, φ)` of a part of a stored odd field at every `(β, θ)`**:
`-∑ mask · gradQuotientRow 2 · R_l(θ) cos θ` with the regular quotient
`R_l = sin((2l+2)θ) / sin θ`. It is `GradientColumnForms.one_two` with `evenSineQuotient`. -/
theorem eval_partWeightedGradientTrig_one_two (i : Fin 2) (β θ : ℝ) :
    (B.partWeightedGradientTrig (i, (1, 2))).eval β θ = -∑ l : Fin L,
      partMask i 2 l * B.gradQuotientRow 2 l β * (evenSineQuotient l θ * Real.cos θ) :=
  GradientColumnForms.one_two (fun t ↦ B.partGradientColumnForms i β t)
    (E := fun l ↦ evenSineQuotient l) (fun l ↦ continuous_evenSineQuotient l)
    (fun l t ↦ (sin_mul_evenSineQuotient l t).symm) θ

/-- **The table `(φ, φ)` of a part of a stored odd field at every `(β, θ)`**:
`∑ mask · (gradQuotientRow 0 · S_l(θ) + gradQuotientRow 1 · Q_l(θ) cos θ)` with the regular
quotient `Q_l = T_l / sin θ`. It is `GradientColumnForms.two_two` with `polarOverSin`. -/
theorem eval_partWeightedGradientTrig_two_two (i : Fin 2) (β θ : ℝ) :
    (B.partWeightedGradientTrig (i, (2, 2))).eval β θ = ∑ l : Fin L,
      (partMask i 0 l * B.gradQuotientRow 0 l β * scalarAngularBasis L l θ +
        partMask i 1 l * B.gradQuotientRow 1 l β * (polarOverSin L l θ * Real.cos θ)) :=
  GradientColumnForms.two_two (fun t ↦ B.partGradientColumnForms i β t)
    (K := polarOverSin L) (fun l ↦ continuous_polarOverSin L l)
    (fun l t ↦ polarAngularBasis_eq_sin_mul L l t) θ

/-- **The table `(θ, φ)` of a stored odd field at every `(β, θ)`**, as a sum over all columns:
`-∑ gradQuotientRow 2 · R_l(θ) cos θ`. -/
theorem eval_weightedGradientTrig_one_two (β θ : ℝ) :
    (B.weightedGradientTrig 1 2).eval β θ = -∑ l : Fin L,
      B.gradQuotientRow 2 l β * (evenSineQuotient l θ * Real.cos θ) := by
  have h := GradientColumnForms.one_two (fun t ↦ B.gradientColumnForms β t)
    (E := fun l ↦ evenSineQuotient l) (fun l ↦ continuous_evenSineQuotient l)
    (fun l t ↦ (sin_mul_evenSineQuotient l t).symm) θ
  simpa only [one_mul] using h

/-- **The table `(φ, φ)` of a stored odd field at every `(β, θ)`**, as a sum over all columns:
`∑ (gradQuotientRow 0 · S_l(θ) + gradQuotientRow 1 · Q_l(θ) cos θ)`. -/
theorem eval_weightedGradientTrig_two_two (β θ : ℝ) :
    (B.weightedGradientTrig 2 2).eval β θ = ∑ l : Fin L,
      (B.gradQuotientRow 0 l β * scalarAngularBasis L l θ +
        B.gradQuotientRow 1 l β * (polarOverSin L l θ * Real.cos θ)) := by
  have h := GradientColumnForms.two_two (fun t ↦ B.gradientColumnForms β t)
    (K := polarOverSin L) (fun l ↦ continuous_polarOverSin L l)
    (fun l t ↦ polarAngularBasis_eq_sin_mul L l t) θ
  simpa only [one_mul] using h

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients
