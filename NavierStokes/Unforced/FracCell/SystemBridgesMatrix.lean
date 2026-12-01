/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.CellSystemDefs
public import PDE.Analysis.LinearAlgebra.Matrix

/-!
# The row multiplier matrix of a cell, from the matrix of the test rows

## Motivation

The bound for one cell needs a symmetric matrix on the rows of the cell that dominates a
quadratic expression in the row multipliers and is bounded on the range of a reducer. The
cell system states the two inequalities for a matrix in the basis of the polynomial test
fields. The rows are the test fields after an orthonormalization, so the matrices have to
be transported. This module does the algebra. It serves the analogue with fractional
dissipation, in the step from a cell system to the bound for one cell
(question `unforced`).

## The idea

The row fields are `row a = ∑_b mix a b · test b`, where `mix` is the inverse square root of
the Gram matrix `testPairing` of the test fields. The matrix `mix` couples only test fields
of the same cell and harmonic. The cell system gives a symmetric matrix `systemMultiplier`
and a reducer `systemReducer`. A diagonal scaling by `σ_a = √ν / w_a`, with `ν = splitVisc`
and `w_a = 1` for the harmonic zero and `2` otherwise, turns them into `testMultiplierOf`
and `testReducerOf`. The conditions of the cell define
`multiplierMatrix = mix · testMultiplierOf · mixᵀ` and `reducer = testReducerOf · mix⁻¹`.
The change of variables `μ ↦ mixᵀ μ` in the quadratic forms carries the two inequalities
from the test basis to the rows, and the block structure of `mix` keeps the support in the
rows of the cell.

## Main results

* **all** `Breakdown.CellCert.CellSystem.rowMultiplier_of_test`: let
  `IsCellSystemFacts α c M MD RD Sp K₂ r C` hold for a cell entry `r`, and assume
  `mix · testPairing · mixᵀ = 1` and that `mix a b ≠ 0` only for rows `a`, `b` of the same
  cell and harmonic. Then `r.rows.multiplierMatrix` is symmetric and vanishes outside the
  row set of the cell; `multiplierLHS c r μ ≤ ∑ μ_a M_ab μ_b` for all `μ` supported in the
  row set; and `∑ (reducerᵀ w)_a M_ab (reducerᵀ w)_b ≤ ∑ wᵢ²` for all `w`.
* **all** `Breakdown.CellCert.CellSystem.testReducer_bound_of_system`: if
  `c.splitVisc > 0` and the quadratic form of `systemMultiplier` at `systemReducerᵀ w` is at
  most `∑ wᵢ²` for all `w`, then the same holds for `testMultiplierOf` and `testReducerOf`.

The module has three private lemmas: two restrict a quadratic form to a finite set of
indices, and one computes a congruence `(Xᵀ w) · A (Xᵀ w) = w · (X A Xᵀ) w`.

## Relations

The definitions `Breakdown.CellCert.CellSystem.testMultiplierOf`,
`Breakdown.CellCert.CellSystem.testReducerOf`, `Breakdown.CellCert.CellSystem.multiplierLHS`
and `Breakdown.CellCert.CellSystem.IsCellSystemFacts` are in
`NavierStokes.Unforced.FracCell.StatementDefs`. The two hypotheses on `mix` are proved in
`NavierStokes.Unforced.FracCell.GivenModelMixClauses`. The first theorem is used by
`Breakdown.CellCert.FinalCellSystem.cellOfSystem_of_rest` and
`Breakdown.CellCert.FinalCellSystem.cellDataFar_of_form` in
`NavierStokes.Unforced.FracCell.FinalChain`.

## What stays open

The inequality for the test matrix (`test_multiplier_bound`) and the bound on the reducer
(`system_reducer_bound`) are conditions of the cell system. The module only transports them.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown.CellCert.CellSystem

open Matrix
open SteadyCert Assembly Reduction GivenFields GivenModel Exterior Spectral CellAnalysis CellCoordinates CellFormula

theorem testReducer_bound_of_system {k N : ℕ} (c : FracCellData k N) {M : CellMesh} (RD : RowData M N) {slots : ℕ}
    (r : CellEntry M N k slots) (hν : 0 < c.splitVisc)
    (hsystem : ∀ w : Fin r.rows.reducerCount → ℝ,
      (r.systemReducer.transpose *ᵥ w) ⬝ᵥ (r.systemMultiplier *ᵥ (r.systemReducer.transpose *ᵥ w)) ≤ ∑ i, w i ^ 2) :
    ∀ w : Fin r.rows.reducerCount → ℝ,
      ((testReducerOf c RD r).transpose *ᵥ w) ⬝ᵥ (testMultiplierOf c RD r *ᵥ ((testReducerOf c RD r).transpose *ᵥ w))
        ≤ ∑ i, w i ^ 2 := by
  intro w
  have hσ : ∀ a, systemScale c RD a ≠ 0 := by
    intro a
    unfold systemScale systemWeight
    have : 0 < Real.sqrt c.splitVisc := Real.sqrt_pos.2 hν
    split_ifs <;> positivity
  have key : ((r.systemReducer * Matrix.diagonal (fun a => (systemScale c RD a)⁻¹)).transpose *ᵥ w) ⬝ᵥ
        ((Matrix.diagonal (systemScale c RD) * r.systemMultiplier * Matrix.diagonal (systemScale c RD)) *ᵥ
          ((r.systemReducer * Matrix.diagonal (fun a => (systemScale c RD a)⁻¹)).transpose *ᵥ w)) =
      (r.systemReducer.transpose *ᵥ w) ⬝ᵥ (r.systemMultiplier *ᵥ (r.systemReducer.transpose *ᵥ w)) := by
    have hv : (r.systemReducer * Matrix.diagonal (fun a => (systemScale c RD a)⁻¹)).transpose *ᵥ w =
        Matrix.diagonal (fun a => (systemScale c RD a)⁻¹) *ᵥ (r.systemReducer.transpose *ᵥ w) := by
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mulVec_mulVec]
    have h2 : Matrix.diagonal (systemScale c RD) * Matrix.diagonal (fun a => (systemScale c RD a)⁻¹) = (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hσ i)
    have hM : (Matrix.diagonal (systemScale c RD) * r.systemMultiplier * Matrix.diagonal (systemScale c RD)) *ᵥ
        (Matrix.diagonal (fun a => (systemScale c RD a)⁻¹) *ᵥ (r.systemReducer.transpose *ᵥ w)) =
        Matrix.diagonal (systemScale c RD) *ᵥ (r.systemMultiplier *ᵥ (r.systemReducer.transpose *ᵥ w)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Matrix.diagonal (systemScale c RD) * r.systemMultiplier), h2, Matrix.mul_one,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hv, hM]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hσ i]
  unfold testReducerOf testMultiplierOf
  rw [key]
  exact hsystem w

theorem rowMultiplier_of_test (α : ℝ) {k N : ℕ} (c : FracCellData k N) (M : CellMesh) (MD : ModelData M k)
    (RD : RowData M N) (Sp : CellSplit k N) (K₂ : Fin Sp.cellCount) (r : CellEntry M N k Sp.slots)
    (C : CellCoords k Sp.slots) (h : IsCellSystemFacts α c M MD RD Sp K₂ r C)
    (hmix : RD.mix * RD.testPairing * RD.mix.transpose = 1)
    (hblock : ∀ a b, RD.mix a b ≠ 0 → RD.cell a = RD.cell b ∧ RD.harmonic a = RD.harmonic b) :
    r.rows.multiplierMatrix.IsSymm ∧
      (∀ a b, (a ∉ r.rows.rowSet ∨ b ∉ r.rows.rowSet) → r.rows.multiplierMatrix a b = 0) ∧
      (∀ μ : Fin N → ℝ, (∀ a ∉ r.rows.rowSet, μ a = 0) →
        multiplierLHS c r μ ≤ ∑ a ∈ r.rows.rowSet, ∑ b ∈ r.rows.rowSet, μ a * r.rows.multiplierMatrix a b * μ b) ∧
      ∀ w : Fin r.rows.reducerCount → ℝ,
        (∑ a ∈ r.rows.rowSet, ∑ b ∈ r.rows.rowSet,
          (∑ i, r.rows.reducer i a * w i) * r.rows.multiplierMatrix a b * (∑ i, r.rows.reducer i b * w i))
          ≤ ∑ i, w i ^ 2 := by
  have hM := h.multiplier_of_test
  have hblk : ∀ a b, RD.mix a b ≠ 0 → (a ∈ r.rows.rowSet ↔ b ∈ r.rows.rowSet) := fun a b hm =>
    h.rowSet_blocks a b (hblock a b hm).1 (hblock a b hm).2
  have hdet0 : RD.mix.det ≠ 0 := by
    intro h0
    have e := congrArg Matrix.det hmix
    rw [Matrix.det_mul, Matrix.det_mul, h0, Matrix.det_one] at e
    simp at e
  have hdet : IsUnit RD.mix.det := isUnit_iff_ne_zero.mpr hdet0
  have hdetT : IsUnit RD.mix.transpose.det := by rwa [Matrix.det_transpose]
  have hTrows : ∀ a b, (a ∉ r.rows.rowSet ∨ b ∉ r.rows.rowSet) → testMultiplierOf c RD r a b = 0 := by
    intro a b hab
    simp only [testMultiplierOf, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [h.system_multiplier_rows a b hab]
    simp
  have hTsymm : (testMultiplierOf c RD r).transpose = testMultiplierOf c RD r := by
    unfold testMultiplierOf
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, h.system_multiplier_symm.eq, Matrix.mul_assoc]
  have hMrows : ∀ a b, (a ∉ r.rows.rowSet ∨ b ∉ r.rows.rowSet) → r.rows.multiplierMatrix a b = 0 := by
    intro a b hab
    rw [hM]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    rcases hab with ha | hb
    · have e : ∑ j, RD.mix a j * testMultiplierOf c RD r j d = 0 := Finset.sum_eq_zero fun j _ => by
        by_cases hm : RD.mix a j = 0
        · simp [hm]
        · have hj : j ∉ r.rows.rowSet := fun hj => ha ((hblk a j hm).2 hj)
          simp [hTrows j d (Or.inl hj)]
      rw [e, zero_mul]
    · by_cases hm : RD.mix b d = 0
      · simp [hm]
      · have hd : d ∉ r.rows.rowSet := fun hd => hb ((hblk b d hm).2 hd)
        have e : ∑ j, RD.mix a j * testMultiplierOf c RD r j d = 0 := Finset.sum_eq_zero fun j _ => by
          simp [hTrows j d (Or.inr hd)]
        rw [e, zero_mul]
  refine ⟨?_, hMrows, ?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [hM, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hTsymm, Matrix.mul_assoc]
  · intro μ hμ
    have hsupp : ∀ a ∉ r.rows.rowSet, (RD.mix.transpose *ᵥ μ) a = 0 := by
      intro a ha
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hm : RD.mix b a = 0
      · simp [hm]
      · have hb : b ∉ r.rows.rowSet := fun hb => ha ((hblk b a hm).1 hb)
        simp [hμ b hb]
    have hb := h.test_multiplier_bound (RD.mix.transpose *ᵥ μ) hsupp
    have hback : (RD.mix.transpose)⁻¹ *ᵥ (RD.mix.transpose *ᵥ μ) = μ := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec]
    rw [hback, transpose_mulVec_dotProduct_mulVec RD.mix, ← hM, dotProduct_mulVec_eq_sum_of_vec_zero _ _ _ hμ] at hb
    exact hb
  · intro w
    have hv : ∀ a, (∑ i, r.rows.reducer i a * w i) = (r.rows.reducer.transpose *ᵥ w) a := by
      intro a
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    simp only [hv]
    rw [sum_eq_dotProduct_mulVec_of_matrix_zero _ _ _ hMrows, transpose_mulVec_dotProduct_mulVec, h.reducer_of_test, hM]
    have hinv : RD.mix⁻¹ * RD.mix = 1 := Matrix.nonsing_inv_mul _ hdet
    have e1 : RD.mix.transpose * (RD.mix⁻¹).transpose = 1 := by
      rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
    have key : testReducerOf c RD r * RD.mix⁻¹ * (RD.mix * testMultiplierOf c RD r * RD.mix.transpose) *
        (testReducerOf c RD r * RD.mix⁻¹).transpose =
        testReducerOf c RD r * testMultiplierOf c RD r * (testReducerOf c RD r).transpose := by
      rw [Matrix.transpose_mul]
      calc testReducerOf c RD r * RD.mix⁻¹ * (RD.mix * testMultiplierOf c RD r * RD.mix.transpose) *
            ((RD.mix⁻¹).transpose * (testReducerOf c RD r).transpose)
          = testReducerOf c RD r * (RD.mix⁻¹ * RD.mix) * testMultiplierOf c RD r *
              (RD.mix.transpose * (RD.mix⁻¹).transpose) * (testReducerOf c RD r).transpose := by
            simp only [Matrix.mul_assoc]
        _ = testReducerOf c RD r * testMultiplierOf c RD r * (testReducerOf c RD r).transpose := by
            rw [hinv, e1, Matrix.mul_one, Matrix.mul_one]
    rw [key, ← transpose_mulVec_dotProduct_mulVec]
    by_cases hν : 0 < c.splitVisc
    · exact testReducer_bound_of_system c RD r hν h.system_reducer_bound w
    · have hz : testMultiplierOf c RD r = 0 := by
        have hs : systemScale c RD = 0 := by
          funext a
          simp [systemScale, Real.sqrt_eq_zero'.mpr (not_lt.mp hν)]
        simp [testMultiplierOf, hs]
      rw [hz]
      simp only [Matrix.zero_mulVec, dotProduct_zero]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _

end Breakdown.CellCert.CellSystem
