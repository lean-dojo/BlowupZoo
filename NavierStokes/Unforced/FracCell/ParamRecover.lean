/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.ParamDefs

/-!
# A vector that satisfies the relations is recovered from its free coordinates

## Motivation

The data of a field in a cell satisfy linear relations, and the formula for the form of the
cell eliminates one coordinate per relation. This module proves that the elimination is exact
on the vectors that satisfy the relations (`ParamRecoverStatement`). It serves the analogue
with fractional dissipation, in the formula for the form of one cell (question `unforced`). The
module is also in the import closure of the cell layer of the unforced equations.

## The idea

Write `u` as its free part plus a vector supported on the solved coordinates, with the values
`c_j = u(solved j)`. The relations `R u = 0` then read `R (freePart u) + B c = 0`, where `B` is
the square block of `R` on the solved columns. Since `B` is invertible,
`c = -B⁻¹ R (freePart u)`. This is the value that `param u` puts on the solved coordinates, so
`param u = u`.

## Main results

* **all** `Breakdown.CellCert.CellFormula.paramRecover`: `ParamRecoverStatement` holds. That is:
  for every finite type `D`, every `P : ParamData D` with `IsParamData P` and every
  `u : D → ℂ` with `P.relation *ᵥ u = 0`, `P.param u = u`.

The other two declarations of the module are private: the decomposition of a vector into its
free part and its solved coordinates, and the action of `relation` on the solved part.

## Relations

Proves the statement of `NavierStokes.Unforced.FracCell.ParamDefs`; the definitions are in
`NavierStokes.Unforced.FracCell.StatementDefs`. `Breakdown.CellCert.CellFormula.paramRecover` is
used in `NavierStokes.Unforced.FracCell.CellAnalysisAssembly`, where it gives
`Breakdown.CellCert.CellFormula.shiftedParam_of`, and in
`NavierStokes.Unforced.CertCell.LocalRelations`.

## What stays open

Nothing: the statement is proved in full generality. That the block on the solved coordinates
is invertible is part of the hypothesis `IsParamData`.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Breakdown.CellCert.CellFormula

private theorem decomp {D : Type} [Fintype D] [DecidableEq D] (P : ParamData D)
    (hinj : Function.Injective P.solved) (u : D → ℂ) :
    u = P.freePart u + ∑ j, Pi.single (P.solved j) (u (P.solved j)) := by
  funext d
  simp only [Pi.add_apply, Finset.sum_apply, ParamData.freePart]
  by_cases hd : d ∈ P.solvedSet
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hd
    rw [ite_eq_left hd, zero_add, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hinj.ne hb.symm]
    · simp
  · rw [ite_eq_right hd]
    have hne : ∀ j, d ≠ P.solved j := fun j h =>
      hd (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    simp [hne]

private theorem mulVec_sum_single {D : Type} [Fintype D] [DecidableEq D] (P : ParamData D)
    (c : Fin P.relCount → ℂ) :
    P.relation *ᵥ (∑ j, Pi.single (P.solved j) (c j)) = P.solvedBlock *ᵥ c := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum, ParamData.solvedBlock]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.single_apply]

theorem paramRecover : ParamRecoverStatement := by
  intro D _ _ P hP u hu
  set c : Fin P.relCount → ℂ := fun j => u (P.solved j) with hcdef
  have hdec := decomp P hP.solved_injective u
  have h0 : P.relation *ᵥ P.freePart u = -(P.solvedBlock *ᵥ c) := by
    have h1 := hu
    rw [hdec, Matrix.mulVec_add, mulVec_sum_single] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hc : P.solvedBlock⁻¹ *ᵥ (P.relation *ᵥ P.freePart u) = -c := by
    rw [h0, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hP.solvedBlock_invertible, Matrix.one_mulVec]
  unfold ParamData.param
  rw [hc]
  conv_rhs => rw [hdec]
  simp only [Pi.neg_apply, Pi.single_neg, Finset.sum_neg_distrib, sub_neg_eq_add, hcdef]

end Breakdown.CellCert.CellFormula
