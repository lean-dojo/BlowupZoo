/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.InstanceStatements
public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageLimit
public import PDE.Analysis.LinearAlgebra.Matrix

/-!
# The row fields are orthonormal

The row fields of a cell system are `rowFieldOf a = ∑_b N_{ab} generator_b`, with `N` the inverse
square root of the Gram matrix `G`. `Breakdown.CertCell.Instance.rowFieldsOrthonormal` derives
`RowFieldsOrthonormal` from `CellVecFieldRegular`: for row values with `IsRowValues` and positive
definite `G`, the pairing over a period of the row fields `a` and `b` is `1` if `a = b` and `0`
otherwise. `NavierStokes.Unforced.CertCell.CellLayerConclusion` applies it to
`Breakdown.CertCell.Instance.cellVecFieldRegular`.

## Motivation

The extended certificate asks for row fields that are orthonormal for the pairing over one
period of space-time. In a cell system the row fields are defined from the generator fields
by `rowFieldOf a = ∑_b N_{ab} generator_b`, with `N` the inverse square root of the Gram
matrix `G` of the generators. Are they orthonormal? The module proves the proposition
`RowFieldsOrthonormal`. It serves the instance part of the cell layer (question `unforced`).

## The idea

The pairing is bilinear on finite combinations of fields whose inner products are
integrable. The generators are bounded with bounded support, so these inner products are
integrable. Hence the pairing of the row fields `a` and `b` is `(N G Nᵀ)_{ab}`. For a
positive definite symmetric matrix `G` and `N = G^{-1/2}`, defined by the functional
calculus, `N G Nᵀ = 1`.

## Main results

* **all** `Breakdown.CertCell.Instance.rowFieldsOrthonormal`: `CellVecFieldRegular` implies
  `RowFieldsOrthonormal`. The conclusion: for row values with `IsRowValues` whose Gram matrix
  `fieldPairingMatrix` is positive definite, `periodPairing (rowFieldOf a) (rowFieldOf b)` is
  `1` if `a = b` and `0` otherwise.
* **general lemma** `Breakdown.CertCell.Instance.Internal.RowOrthonormal.pairing_of_combinations`:
  the pairing of `∑_i c_i g_i` with `∑_j d_j g_j` is `∑_{i,j} c_i d_j ⟨g_i, g_j⟩`, if each
  inner product `⟨g_i, g_j⟩` is integrable over a period.

## Relations

The module uses a lemma on the integrability of an inner product over a period from
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageLimit`. The propositions are defined
in `NavierStokes.Unforced.CertCell.InstanceStatements`. The theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerConclusion`, in the field `orthonormal` of
`Breakdown.CertCell.instanceParts_holds`, with
`Breakdown.CertCell.Instance.cellVecFieldRegular`. The first lemma is used in
`NavierStokes.Unforced.CertCell.InstanceNormIdentity`.

The module uses the shared lemmas `PDE.Analysis.posDef_cfc_inv_sqrt_mul_mul_transpose` of
`PDE.Analysis.LinearAlgebra.Matrix`.

## What stays open

Positive definiteness of the Gram matrix is a hypothesis of the proposition;
`NavierStokes.Unforced.CertCell.InstancePairingPosDef` and
`NavierStokes.Unforced.CertCell.InstancePairingFormula` supply it for row values with
`IsRowValues`.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Instance

namespace Internal.RowOrthonormal

open Coercive.Internal.PassageLimit

/-- The pairing of `∑_i c_i g_i` with `∑_j d_j g_j` is `∑_{i,j} c_i d_j ⟨g_i, g_j⟩`, if each inner
product `⟨g_i, g_j⟩` is integrable over a period. -/
theorem pairing_of_combinations {ι : Type*} [Fintype ι] (c d : ι → ℝ) (g : ι → ℝ → Space → Space)
    (hint : ∀ i j, Integrable (fun z : ℝ × Space => inner ℝ (g i z.1 z.2) (g j z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume)) :
    periodPairing (fun σ y => ∑ i, c i • g i σ y) (fun σ y => ∑ j, d j • g j σ y) =
      ∑ i, ∑ j, c i * d j * periodPairing (g i) (g j) := by
  have hpt : ∀ z : ℝ × Space, inner ℝ (∑ i, c i • g i z.1 z.2) (∑ j, d j • g j z.1 z.2) =
      ∑ i, ∑ j, c i * d j * inner ℝ (g i z.1 z.2) (g j z.1 z.2) := by
    intro z
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hI : Integrable (fun z : ℝ × Space => ∑ i, ∑ j, c i * d j * inner ℝ (g i z.1 z.2) (g j z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _
  have hI' : Integrable (fun z : ℝ × Space => inner ℝ (∑ i, c i • g i z.1 z.2) (∑ j, d j • g j z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) :=
    hI.congr (ae_of_all _ fun z => (hpt z).symm)
  rw [periodPairing_eq_integral (A := fun σ y => ∑ i, c i • g i σ y) (B := fun σ y => ∑ j, d j • g j σ y) hI']
  rw [integral_congr_ae (ae_of_all _ hpt)]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, periodPairing_eq_integral (hint i j)]

end Internal.RowOrthonormal

open Internal.RowOrthonormal Coercive.Internal.PassageLimit

/-- `CellVecFieldRegular` implies `RowFieldsOrthonormal`. The conclusion: for row values with
`IsRowValues` whose Gram matrix `fieldPairingMatrix` is positive definite,
`periodPairing (rowFieldOf a) (rowFieldOf b)` is `1` if `a = b` and `0` otherwise. The hypothesis
says that the field of a `CellVecField` on a cell mesh is measurable, of period one, bounded with
bounded support, and square integrable over a period. -/
theorem rowFieldsOrthonormal (hreg : CellVecFieldRegular) : RowFieldsOrthonormal := by
  intro rowCount M R m tauMax hR hG a b
  have hM := hR.mesh_valid
  have hint : ∀ i j, Integrable
      (fun z : ℝ × Space => inner ℝ (R.generatorField M.box m i z.1 z.2) (R.generatorField M.box m j z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := fun i j =>
    integrable_inner_prod (hreg M (R.generator i) m hM).1 (hreg M (R.generator j) m hM).1
      (hreg M (R.generator i) m hM).2.2.2 (hreg M (R.generator j) m hM).2.2.2
  have key := pairing_of_combinations (R.mix M.box m a) (R.mix M.box m b) (R.generatorField M.box m) hint
  have hmix : R.mix M.box m = hG.isHermitian.cfc (fun x => (Real.sqrt x)⁻¹) := by
    unfold RowValues.mix
    rw [dite_eq_left hG.isHermitian]
  have hs := posDef_cfc_inv_sqrt_mul_mul_transpose _ hG
  rw [← hmix] at hs
  have hab := congrFun (congrFun hs a) b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hab
  show periodPairing (fun σ y => ∑ i, R.mix M.box m a i • R.generatorField M.box m i σ y)
    (fun σ y => ∑ j, R.mix M.box m b j • R.generatorField M.box m j σ y) = if a = b then 1 else 0
  rw [key, ← hab, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold RowValues.fieldPairingMatrix
  ring

end Instance

end CertCell

end Breakdown
