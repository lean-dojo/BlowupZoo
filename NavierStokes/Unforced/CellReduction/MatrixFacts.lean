/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CellReduction.ReductionStatements
public import NavierStokes.Unforced.Cert.StatementLemmas

/-!
# Two matrix inequalities: operator norm and column norms, quadratic form and symmetric part

For a linear map `A` of `ℝ³`, with `matSq A = ∑ᵢ |A eᵢ|²` the sum of the squares of its columns, we
prove `‖A‖² ≤ matSq A` and, if `‖½ (A + Aᵀ)‖ ≤ S`, the lower bound `-S |u|² ≤ ⟨A u, u⟩` for all `u`.
`Breakdown.CertReduction.matrixFacts` states the two together, as the proposition
`MatrixFactsHolds`. The bridges of the cell layer bound `|G δ|` and `⟨∇W u, u⟩` at each point with
them: `NavierStokes.Unforced.CellReduction.ReductionClosed` and
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` use `matrixFacts`.

## Motivation

The bridges of the cell layer bound products such as `|G δ|` and `⟨∇W u, u⟩` at each point
before they integrate. Two inequalities on linear maps of `ℝ³` are used for this. This module
proves them. It serves the bridges from the numbers of a cell system to the clauses
`gap_transfer`, `form_shift`, `frozen_form` and `adjoint_quadratic` of the extended
certificate (question `unforced`).

## The idea

`matSq A = ∑ᵢ |A eᵢ|²` is the sum of the squares of the columns of `A`. Writing
`x = ∑ xᵢ eᵢ` and using the Cauchy-Schwarz inequality gives `|A x|² ≤ matSq A · |x|²`, hence
`‖A‖² ≤ matSq A`. For the second fact, `⟨A u, u⟩ = ⟨½ (A + Aᵀ) u, u⟩`, because the
antisymmetric part does not contribute, and this is at least `-‖½ (A + Aᵀ)‖ |u|²`.

## Main results

* **general lemma** `Breakdown.CertReduction.operatorSquareBound`: the proposition
  `OperatorSquareBoundHolds`: `‖A‖² ≤ matSq A` for every linear map `A` of `ℝ³`.
* **general lemma** `Breakdown.CertReduction.strainOfSymmetricPart`: the proposition
  `StrainOfSymmetricPartHolds`: if `‖½ (A + Aᵀ)‖ ≤ S`, then `-S |u|² ≤ ⟨A u, u⟩` for all `u`.
* **general lemma** `Breakdown.CertReduction.matrixFacts`: both together (`MatrixFactsHolds`).

## Relations

The propositions are stated in `NavierStokes.Unforced.CellReduction.ReductionStatements`, and
`Breakdown.matSq` is defined in `NavierStokes.Unforced.Cert.Statement`. The results are used
in `NavierStokes.Unforced.CellReduction.ConvectionIdentity`,
`NavierStokes.Unforced.CellReduction.FrozenIntegrand` and
`NavierStokes.Unforced.CellReduction.ReductionClosed`;
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes
`Breakdown.CertReduction.matrixFacts` to `Breakdown.CertReduction.adjointQuadTerm_of`.

The module uses the shared lemmas `Breakdown.norm_apply_sq_le_matSq` and `Breakdown.matSq_nonneg` of
`NavierStokes.Unforced.Cert.StatementLemmas`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertReduction

/-- The proposition `OperatorSquareBoundHolds`: `‖A‖² ≤ matSq A` for every continuous linear map `A`
of `ℝ³`, where `matSq A = ∑ᵢ ‖A eᵢ‖²`. -/
theorem operatorSquareBound : OperatorSquareBoundHolds := by
  intro A
  have hf := matSq_nonneg A
  have hb : ‖A‖ ≤ Real.sqrt (matSq A) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun x => ?_)
    have h := norm_apply_sq_le_matSq A x
    have hr : Real.sqrt (‖A x‖ ^ 2) ≤ Real.sqrt (matSq A * ‖x‖ ^ 2) := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hf, Real.sqrt_sq (norm_nonneg _)] at hr
  calc ‖A‖ ^ 2 ≤ Real.sqrt (matSq A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = matSq A := Real.sq_sqrt hf

/-- The proposition `StrainOfSymmetricPartHolds`: if `‖½ (A + Aᵀ)‖ ≤ S`, then `-S |u|² ≤ ⟨A u, u⟩`
for all `u`. -/
theorem strainOfSymmetricPart : StrainOfSymmetricPartHolds := by
  intro A S hS u
  set B : Space →L[ℝ] Space := (1 / 2 : ℝ) • (A + ContinuousLinearMap.adjoint A) with hBdef
  have hadj : inner ℝ ((ContinuousLinearMap.adjoint A) u) u = inner ℝ (A u) u := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  have hB : inner ℝ (B u) u = inner ℝ (A u) u := by
    rw [show B u = (1 / 2 : ℝ) • (A u + (ContinuousLinearMap.adjoint A) u) from rfl, inner_smul_left,
      inner_add_left, hadj]
    simp only [RCLike.conj_to_real]
    ring
  have habs : |inner ℝ (B u) u| ≤ S * ‖u‖ ^ 2 := by
    calc |inner ℝ (B u) u| ≤ ‖B u‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖B‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (S * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS (norm_nonneg _)) (norm_nonneg _)
      _ = S * ‖u‖ ^ 2 := by ring
  have := neg_le_of_abs_le habs
  rw [hB] at this
  linarith

/-- The propositions `OperatorSquareBoundHolds` and `StrainOfSymmetricPartHolds` hold together
(`MatrixFactsHolds`). The first says that `‖A‖² ≤ matSq A` for every continuous linear map `A` of
`ℝ³`. The second says that `‖½ (A + Aᵀ)‖ ≤ S` implies `-S |u|² ≤ ⟨A u, u⟩` for all `u`. -/
theorem matrixFacts : MatrixFactsHolds :=
  ⟨operatorSquareBound, strainOfSymmetricPart⟩

end CertReduction

end Breakdown
