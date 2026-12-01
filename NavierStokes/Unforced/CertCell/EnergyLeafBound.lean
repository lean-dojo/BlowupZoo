/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.EnergyLeafBoundForm
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula
public import PDE.Analysis.LinearAlgebra.Matrix

/-!
# The energy part of the form of a cell is bounded by the energy budget

The form of a cell is the sum of an energy part and a residual, and the energy part acts on the data
of the resolved labels only. The main result is
`Breakdown.CertCell.CellCalculus.energyLeafBound_of_periodic`: three statements on the energy form,
the resolved energy and the low slot form give `EnergyLeafBoundStatement`, if every perturbation is
a periodic field of second order. Under `CellCalculusConditions`, that statement bounds the value of
`energyLeafForm` at the state of a perturbation by `energyBudget`. The three are
`HarmonicEnergyFormValueStatement`, `LabelResolvedEnergyStatement` and `LowSlotFormValueStatement`,
and `NavierStokes.Unforced.CertCell.CellLayerPartProofs` supplies them.

## Motivation

The form of a cell is the sum of an energy part and a residual. The energy part acts on the
data of the resolved labels only. Its value at the state of a perturbation must be at most
the energy that the second derivative of the perturbation provides on the cell, minus the
part that is kept for the tails. This module proves that bound. It serves the cell form
assembly of the cell layer (question `unforced`).

## The idea

The energy leaf form is block diagonal: one block for each resolved label `ι`, and zero on the
ports and on `κ`, `ζ`. The block of `ι` is the energy form of the layout, with the two floors
`hessFloor ι` and `curlHessFloor ι` as weights, plus the low slot form of the local matrix of
the leaf. The value of the energy form at the harmonic data is the floors times the strain
and the vorticity energy of the label. By the resolved energy statement these energies, plus
the tails, are at most `∫ r |H_ι|²` and `∫ r |curl H_ι|²` over the cell. The value of the low
slot form is the integral of the local matrix on the low parts of the data. Summing over the
resolved labels gives the energy budget of the cell.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.energyLeafBound_of_periodic`: if
  `HarmonicEnergyFormValueStatement`, `LabelResolvedEnergyStatement` and
  `LowSlotFormValueStatement` hold and every perturbation is a periodic field of second order,
  then `EnergyLeafBoundStatement` holds: under the cell calculus conditions, for every cell,
  parameter, perturbation, periodic pressure and `κ`, `ζ`, `η`, the value of `energyLeafForm D R K`
  at the cell state is at most `energyBudget D R K v G H Pg`.
* **all** `Breakdown.CertCell.CellCalculus.EnergyLeafInternal.modeBlock_le`: under the three
  statements, the value of the block of one resolved label at its data is at most the term of
  that label in the energy budget.
* **general lemma** `Breakdown.CertCell.CellCalculus.EnergyLeafInternal.value_blockDiagonal'`,
  `Breakdown.CertCell.CellCalculus.EnergyLeafInternal.value_fromBlocks`,
  `Breakdown.CellCert.CellFormula.qfv_add` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellFormula`),
  `PDE.Analysis.mulVec_blockDiagonal_sigma_apply` (in `PDE.Analysis.LinearAlgebra.Matrix`): the
  value of a block diagonal form is the sum of the values of the blocks; a form with one nonzero
  block sees only that block; the value is additive in the matrix.

## Relations

`Breakdown.CertCell.CellCalculus.energyLeafForm` and
`Breakdown.CertCell.CellCalculus.modeBlockForm` are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`, the budget and the statements in
`NavierStokes.Unforced.CertCell.CellCalculusStatements` and
`NavierStokes.Unforced.CertCell.EnergyLeafBoundForm`.
`Breakdown.CertCell.cellFormAssembly_closed`
(`NavierStokes.Unforced.CertCell.CellLayerPartProofs`) supplies the hypotheses with
`Breakdown.CertCell.CellCalculus.harmonicEnergyFormValue_of_lift`,
`Breakdown.CertCell.CellCalculus.labelResolvedEnergy_holds` and
`Breakdown.CertCell.CellCalculus.lowSlotFormValue_holds`, and passes the result to
`Breakdown.CertCell.CellCalculus.cellFormAssembly_of`.

The module uses the shared lemma `Breakdown.CellCert.CellAnalysis.lw_rHat` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

## What stays open

The four hypotheses are proved in their own modules. The cell calculus conditions (valid
layouts and leaves) are conditions on the data of a cell system. The residual of the form is
not treated here.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Matrix

namespace Breakdown

namespace CertCell

namespace CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

namespace EnergyLeafInternal

theorem value_fromBlocks {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix X X ℂ) (x : X → ℂ) (y : Y → ℂ) :
    quadFormValue (Matrix.fromBlocks A (0 : Matrix X Y ℂ) (0 : Matrix Y X ℂ) (0 : Matrix Y Y ℂ)) (Sum.elim x y)
      = quadFormValue A x := by
  unfold quadFormValue
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero]
  simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero]

theorem value_blockDiagonal' {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
    (M : (i : ι) → Matrix (X i) (X i) ℂ) (x : (Σ i, X i) → ℂ) :
    quadFormValue (Matrix.blockDiagonal' M) x = ∑ i, quadFormValue (M i) (fun b => x ⟨i, b⟩) := by
  unfold quadFormValue
  rw [← Complex.re_sum]
  congr 1
  simp only [dotProduct]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [mulVec_blockDiagonal_sigma_apply]
  rfl

end EnergyLeafInternal

namespace EnergyLeafInternal

variable {k : ℕ} {C : Type} {nE nM : ℕ}

/-- If three statements hold, the value of `modeBlockForm` of a resolved label `ι` at its mode data
is at most the term of `ι` in `energyBudget`. The three are `HarmonicEnergyFormValueStatement`,
`LabelResolvedEnergyStatement` and `LowSlotFormValueStatement`. The data are cell layer data with
`CellCalculusConditions D R`, a parameter `q` of the certificate, a periodic field of second order
`(v, G, H)` and a periodic pressure `Pg`. -/
theorem modeBlock_le (h0 : HarmonicEnergyFormValueStatement) (h1 : LabelResolvedEnergyStatement)
    (h2 : LowSlotFormValueStatement) (D : CellLayerData k C nE nM) (R : CellCalculusEntry D)
    (hR : CellCalculusConditions D R) (K : Fin D.mesh.count) (q : Fin k → ℝ) (hq : q ∈ D.cert.params)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (hv : IsPeriodicSecondOrder v G H)
    (Pg : ℝ → Space → Space) (hPg : IsPeriodicPressure Pg) (ι : ℤ × ℤ) (hι : ι ∈ D.mesh.resolved K) :
    quadFormValue (modeBlockForm D R K ⟨ι, hι⟩) (modeData (R.layouts K) ι v G H Pg)
      ≤ (R.leaves K).hessFloor ι * ((∫ p in (D.mesh.box K).rect, p.1 * slopeSq D.azimuthOrder ι H p)
            - labelStrainTail (D.mesh.box K) D.azimuthOrder ι ((R.layouts K).layout ι).degCoef G H)
          + (R.leaves K).curlHessFloor ι * ((∫ p in (D.mesh.box K).rect, p.1 * curlSlopeSq D.azimuthOrder ι H p)
            - labelVorticityTail (D.mesh.box K) D.azimuthOrder ι ((R.layouts K).layout ι).degCoef G H)
          + ∑ n : ((R.layouts K).layout ι).modes,
              (∫ p in (D.mesh.box K).rect, (p.1 : ℂ) *
                matrixSesq ((R.leaves K).localMatrix ι p)
                  (pairVec (lowStrainOf ((R.layouts K).layout ι) (modeData (R.layouts K) ι v G H Pg) n · · p)
                    (lowVelocityOf ((R.layouts K).layout ι) (modeData (R.layouts K) ι v G H Pg) n · p))
                  (pairVec (lowStrainOf ((R.layouts K).layout ι) (modeData (R.layouts K) ι v G H Pg) n · · p)
                    (lowVelocityOf ((R.layouts K).layout ι) (modeData (R.layouts K) ι v G H Pg) n · p))).re := by
  have hlay := (hR.layouts_valid K).layout_valid ι hι
  obtain ⟨c, S, _, _, hL⟩ := id hlay
  have hK : IsCellBox (D.mesh.box K) := hL.box_valid
  have hbox : ((R.layouts K).layout ι).box = D.mesh.box K := hL.box_eq
  have hT := hR.leaves_valid K q hq
  have hax : (D.mesh.box K).IsAxis → ι.1 = 0 := fun h => hR.axis_modes K h ι hι
  have hE := h1 (D.mesh.box K) hK D.azimuthOrder ((R.layouts K).layout ι).degCoef
    ((R.layouts K).layout ι).degSide v G H hv ι hax
  obtain ⟨hmeas, Cb, hCb⟩ := hT.matrix_regular ι hι
  have hbd : ∃ C : ℝ, ∀ p ∈ ((R.layouts K).layout ι).box.rect, ∀ i j, ‖(R.leaves K).localMatrix ι p i j‖ ≤ C :=
    ⟨Cb, fun p hp => hCb p (hbox ▸ hp)⟩
  have hlow := h2 ((R.layouts K).layout ι) ((R.leaves K).localMatrix ι) (modeData (R.layouts K) ι v G H Pg)
    hmeas hbd (hbox ▸ hK)
  have hen := h0 D.azimuthOrder (D.mesh.box K) (R.layouts K).bases ι ((R.layouts K).layout ι) hlay hax v G H Pg
    hv hPg ((R.leaves K).hessFloor ι) ((R.leaves K).curlHessFloor ι)
  unfold modeBlockForm
  rw [CellCert.CellFormula.qfv_add]
  change quadFormValue (energyForm (D.mesh.box K) (R.layouts K).bases (layoutIndex ((R.layouts K).layout ι))
      D.azimuthOrder (fun _ => (R.leaves K).hessFloor ι) (fun _ => (R.leaves K).curlHessFloor ι) (fun _ => 0))
      (harmonicData ((R.layouts K).layout ι) (labelTime ι) v G H Pg) + _ ≤ _
  rw [hen, hlow, hbox]
  simp only [CellCert.CellAnalysis.lw_rHat]
  have he : 0 ≤ (R.leaves K).hessFloor ι := (hT.hessFloor_pos ι hι).le
  have hw : 0 ≤ (R.leaves K).curlHessFloor ι := hT.curlHessFloor_nonneg ι hι
  have a1 := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hE.1) he
  have a2 := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hE.2) hw
  linarith

end EnergyLeafInternal

open EnergyLeafInternal in
/-- If three statements hold and every perturbation is a periodic field of second order, then
`EnergyLeafBoundStatement` holds. The three are `HarmonicEnergyFormValueStatement`,
`LabelResolvedEnergyStatement` and `LowSlotFormValueStatement`. The conclusion says that, under
`CellCalculusConditions`, for every cell, parameter, perturbation, periodic pressure and `κ`, `ζ`,
`η`, the value of `energyLeafForm D R K` at the cell state is at most `energyBudget D R K v G H Pg`.
-/
theorem energyLeafBound_of_periodic (h0 : HarmonicEnergyFormValueStatement) (h1 : LabelResolvedEnergyStatement)
    (h2 : LowSlotFormValueStatement)
    (hP : ∀ Γ P v G H g, IsPerturbation Γ P v G H g → IsPeriodicSecondOrder v G H) :
    EnergyLeafBoundStatement := by
  intro k C nE nM D R hR K q hq v G H g hpert Pg hPg κ ζ η
  have hv := hP _ _ v G H g hpert
  unfold energyLeafForm cellState
  rw [value_fromBlocks, value_fromBlocks, value_blockDiagonal']
  unfold energyBudget
  rw [← Finset.sum_coe_sort (D.mesh.resolved K)]
  exact Finset.sum_le_sum fun ι _ => modeBlock_le h0 h1 h2 D R hR K q hq v G H hv Pg hPg ι.1 ι.2

end CellCalculus

end CertCell

end Breakdown
