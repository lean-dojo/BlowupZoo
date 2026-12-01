/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.CertificateStatements

/-!
# A subspace on which the root form of a signed tree is positive

The tree certificate ends with a dimension count: the form left at the root must be positive on a
subspace that is large enough. The main result is
`Breakdown.CertCell.Certificate.pivotCountPositive`: for a signed tree `T` on finite sets `A`, `B`
with `PassesPivotCount T` there is a subspace `P` of `ℝ^{A ⊕ B}` with `|A| ≤ dim P` on which the
root form of `T` is positive. `P` is the space of the vectors orthogonal to all columns, of which
there are at most `|B|`. `Breakdown.CertCell.Certificate.signedCertificateTerminal` uses it.

## Motivation

The tree certificate ends with a dimension count: the form left at the root must be positive
on a subspace that is large enough. This module proves that the count conditions of a signed
tree give such a subspace. It is a lemma of linear algebra for the cell layer (question
`unforced`).

## The idea

The root form of a signed tree on the variables `A ⊕ B` is the front matrix of the root, plus
the diagonal matrices of the slacks of all pivots, minus the squares `(c · x)²` of the columns
`c`. Let `P` be the space of the vectors that are orthogonal to all columns. If there are at
most `|B|` columns, then `dim P ≥ |A|`. On `P` the column terms vanish. If the front of the root
is nonnegative, every variable is a pivot of some node and all slacks are positive, then the
root form is positive at every nonzero vector of `P`.

## Main results

* **general lemma** `Breakdown.CertCell.Certificate.pivotCountPositive`: the proposition
  `PivotCountPositive`: for every signed tree `T` on finite sets `A`, `B` with
  `PassesPivotCount T`, there is a subspace `P` of `ℝ^{A ⊕ B}` with `|A| ≤ dim P` on which
  `T.rootForm` is positive.

The module has 5 private lemmas on the quadratic value of sums, diagonal matrices and outer
products.

## Relations

`Breakdown.CertCell.Certificate.PassesPivotCount` is defined in
`NavierStokes.Unforced.CertCell.StatementDefs`, and the root form and the proposition in
`NavierStokes.Unforced.CertCell.CertificateStatements`.
`Breakdown.CertCell.Certificate.signedCertificateTerminal`
(`NavierStokes.Unforced.CertCell.Certificate`) uses the result together with the terminal test
and the lower bound of a signed tree.

## What stays open

Nothing: the lemma is proved for all signed trees. That the tree of a cell system passes the
pivot count is a condition of the cell system (`Breakdown.CertCell.TreeConditionsGiven`).
-/

@[expose] public section

open Matrix Breakdown.CellCert.Finite

noncomputable section

namespace Breakdown.CertCell.Certificate

/-- A signed tree that passes the pivot count has a positive root form on a large subspace. For
every signed tree `T` on finite sets `A`, `B` with `PassesPivotCount T` there is a subspace `P` of
`ℝ^{A ⊕ B}` with `|A| ≤ dim P` such that `quadValue T.rootForm y > 0` for every nonzero `y` in `P`.
The proof takes for `P` the vectors orthogonal to all columns, whose dimension is at least `|A|`
because there are at most `|B|` columns, and on `P` the column terms vanish, the front of the root
is nonnegative and the slack of a pivot at a nonzero coordinate is positive. -/
theorem pivotCountPositive : PivotCountPositive := by
  intro A B _ _ T hT
  classical
  let _ : Fintype T.Node := T.nodeFintype
  let _ : Fintype T.Column := T.columnFintype
  let f : (A ⊕ B → ℝ) →ₗ[ℝ] (T.Column → ℝ) :=
    { toFun := fun x c => T.column c ⬝ᵥ x
      map_add' := by
        intro x y
        funext c
        simp [dotProduct_add]
      map_smul' := by
        intro r x
        funext c
        simp [dotProduct_smul] }
  refine ⟨LinearMap.ker f, ?_, ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 : Module.finrank ℝ (LinearMap.range f) ≤ Fintype.card T.Column := by
      simpa using Submodule.finrank_le (LinearMap.range f)
    have h3 : Module.finrank ℝ (A ⊕ B → ℝ) = Fintype.card A + Fintype.card B := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
    have h4 : Fintype.card T.Column ≤ Fintype.card B := hT.column_count
    omega
  · intro y hy hy0
    have hcol : ∀ c, T.column c ⬝ᵥ y = 0 := fun c => congrFun (LinearMap.mem_ker.mp hy) c
    unfold SignedTree.rootForm
    rw [CellCert.Finite.quad_sub_forms, CellCert.Finite.quad_add, CellCert.Finite.quad_sum, CellCert.Finite.quad_sum]
    simp only [CellCert.Finite.quad_diagonal_form, CellCert.Finite.quad_outer_form, hcol]
    have hzero : ∑ c : T.Column, (0 : ℝ) ^ 2 = 0 := by simp
    rw [hzero, sub_zero]
    refine add_pos_of_nonneg_of_pos (hT.root_front_nonneg y) ?_
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
      by_contra h
      exact hy0 (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    obtain ⟨ν, hν⟩ := hT.every_variable_pivoted j
    refine Finset.sum_pos' (fun μ _ => Finset.sum_nonneg (fun i _ => ?_))
      ⟨ν, Finset.mem_univ _, Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩⟩
    · split_ifs with h
      · exact mul_nonneg (hT.slack_positive _ _ h).le (sq_nonneg _)
      · simp
    · split_ifs with h
      · exact mul_nonneg (hT.slack_positive _ _ h).le (sq_nonneg _)
      · simp
    · rw [ite_eq_left hν]
      exact mul_pos (hT.slack_positive _ _ hν) (by positivity)

end Breakdown.CertCell.Certificate
