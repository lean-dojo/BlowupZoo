/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.LayoutRowValuePressure
public import NavierStokes.Unforced.FracCell.LayoutRowValueVolume
public import NavierStokes.Unforced.FracCell.LayoutRowNormalFace
public import NavierStokes.Unforced.FracCell.StrainFaceGuarded
public import NavierStokes.Unforced.FracCell.AxisGradModeIntegrable
public import NavierStokes.Unforced.FracCell.RowFacePolynomial
import PDE.Analysis.MeasureTheory.Integral.CollarEstimate

/-!
# The row value formula: the pairing of the equation with a row is linear in the cell data

## Motivation

The bound for one cell replaces a perturbation by finitely many numbers, the true data of
the field in the layout of the cell: coefficients of low modes in polynomial bases and
moments on segments of the faces. The form of the certificate contains the pairings of the
linearized equation with the rows of the cell. This module proves that such a pairing is a
fixed linear functional of the true data and of the multipliers. It serves the analogue
with fractional dissipation (question `unforced`), in the bound for one cell.

## The idea

The quantity is `lowRowValue`: the `L²` pairing with the row of the model field of the
perturbation `(v, G, H, κ)` plus the pressure gradient `Q`, minus the pairing of the
coupling of the high modes, divided by `4π`. The model field is the sum of a transport part
(drift and the two cross products with the model velocity and the model curl), the viscous
term `-splitVisc · tr H`, and the model actuators with the multipliers `κ`. Four identities
give the claim. The volume identity: the transport part without the high coupling, plus
`splitVisc` times the pairing of `G` with the gradient of the row, is a sum over the low
coefficients of the strain and of the velocity. The viscous identity: after an integration
by parts the viscous term is that gradient pairing plus boundary terms on the segments. The
pressure identity: the pressure term is a sum of pressure moments on the faces, because the
row is divergence free. The normal part of the viscous boundary terms is rewritten through
face moments of the strain. The actuator terms are constants times `κ`.

## Main results

* **all** `Breakdown.CellCert.CellFormula.layoutRowValue_holds`: the proposition
  `LayoutRowValueStatement`. For `1 < α < 5/4`, cell data `c` with `IsFormData α c`, valid
  data of a cell (`IsCellData`), rows of the shape `IsRowShape`, a valid pressure layout `L`,
  and rows whose modes have traces on the segments and normal traces on the pressure
  segments in the span of the test polynomials: for every admissible field tuple `x` and
  every row `a` of the cell,
  `lowRowValue c K S α x a = layoutRowValue c α L R a (L.trueData x) κ`, where `κ` is the
  multiplier component of `x`.
* **all** `Breakdown.CellCert.CellFormula.layoutRowValue_of_strainFace`: the same statement
  with `StrainFaceStatement` as a hypothesis.

The module has 3 private lemmas: the splitting of the pairing into its four terms and of the
sum over the data into the four sums.

## Relations

The statement is in `NavierStokes.Unforced.FracCell.FormulaDefs`. The proof uses
`Breakdown.FracInternal.LayoutRowVolume.volume_identity_holds` and
`Breakdown.FracInternal.LayoutRowVolume.viscous_identity_holds`,
`Breakdown.FracInternal.LayoutRowPressure.pressure_identity_of_modes`,
`Breakdown.FracInternal.LayoutRowNormalFace.normal_face_sum`, and the strain face statement
from `NavierStokes.Unforced.FracCell.StrainFaceGuarded` and
`NavierStokes.Unforced.FracCell.AxisGradModeIntegrable`.
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` uses
`Breakdown.CellCert.CellFormula.layoutRowValue_holds`.

## What stays open

Nothing inside the statement beyond its hypotheses. The hypotheses on the cell data, on the
shape of the rows and on their traces are conditions that the cell system supplies for rows
given by row data.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellFormula

open SteadyCert Assembly CellAnalysis CellAnalysis.CellScalars FracInternal.LayoutRowParts
  FracInternal.LayoutRowPressure FracInternal.LayoutRowNormalFace

private theorem field_pairing_split {k N : ℕ} (c : FracCellData k N) (α : ℝ) (x : FieldTuple k) (a : Fin N)
    (hT : Integrable (fun y => inner ℝ (transportPart c α x y) (c.row a y)))
    (hS : Integrable (fun y => inner ℝ (secondTrace (x.2.2.1 y)) (c.row a y)))
    (hQ : Integrable (fun y => inner ℝ (x.2.2.2.2 y) (c.row a y)))
    (hA : ∀ i, Integrable (fun y => inner ℝ (c.modelActuator i y) (c.row a y))) :
    l2Pair (fun y => c.modelFieldOf α x.1 x.2.1 x.2.2.1 x.2.2.2.1 y + x.2.2.2.2 y) (c.row a) =
      l2Pair (transportPart c α x) (c.row a) - c.splitVisc * l2Pair (fun y => secondTrace (x.2.2.1 y)) (c.row a)
        + l2Pair x.2.2.2.2 (c.row a) + ∑ i, x.2.2.2.1 i * ∫ y, inner ℝ (c.modelActuator i y) (c.row a y) := by
  have hpt : ∀ y, inner ℝ (c.modelFieldOf α x.1 x.2.1 x.2.2.1 x.2.2.2.1 y + x.2.2.2.2 y) (c.row a y) =
      inner ℝ (transportPart c α x y) (c.row a y) - c.splitVisc * inner ℝ (secondTrace (x.2.2.1 y)) (c.row a y)
        + inner ℝ (x.2.2.2.2 y) (c.row a y) + ∑ i, x.2.2.2.1 i * inner ℝ (c.modelActuator i y) (c.row a y) := by
    intro y
    simp only [FracCellData.modelFieldOf, transportPart, inner_add_left, inner_sub_left, sum_inner,
      real_inner_smul_left]
    ring
  unfold l2Pair
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have hA' : Integrable (fun y => ∑ i, x.2.2.2.1 i * inner ℝ (c.modelActuator i y) (c.row a y)) :=
    integrable_finsetSum _ (fun i _ => (hA i).const_mul _)
  have hTS : Integrable (fun y => inner ℝ (transportPart c α x y) (c.row a y)
      - c.splitVisc * inner ℝ (secondTrace (x.2.2.1 y)) (c.row a y)) := hT.sub (hS.const_mul _)
  have hTSQ : Integrable (fun y => inner ℝ (transportPart c α x y) (c.row a y)
      - c.splitVisc * inner ℝ (secondTrace (x.2.2.1 y)) (c.row a y) + inner ℝ (x.2.2.2.2 y) (c.row a y)) :=
    hTS.add hQ
  have hS' : Integrable (fun y => c.splitVisc * inner ℝ (secondTrace (x.2.2.1 y)) (c.row a y)) := hS.const_mul _
  rw [integral_add hTSQ hA', integral_add hTS hQ, integral_sub hT hS', integral_const_mul,
    integral_finsetSum _ (fun i _ => (hA i).const_mul _)]
  simp only [integral_const_mul]

private theorem data_sum_split {k N slots : ℕ} (c : FracCellData k N) (α : ℝ) (L : CellLayout)
    (R : CellRows N slots k) (a : Fin N) (x : FieldTuple k)
    (hN : gradSideNormalSum c L a x = ∑ d : L.Datum, normalFaceRowData c L a d * L.trueData x d) :
    ∑ d : L.Datum, layoutRowData c α L R a d * L.trueData x d =
      strainSum c α L R a x + velocitySum c α L R a x + gradSideSum c L a x + presSideSum c L a x := by
  rw [gradSide_split, hN]
  simp only [layoutRowData, add_mul, Finset.sum_add_distrib]
  generalize (∑ d : L.Datum, normalFaceRowData c L a d * L.trueData x d) = NF
  simp only [CellLayout.Datum, CellDatum, Fintype.sum_sum_type, CellLayout.trueData, Sum.elim_inl,
    Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, strainSum, velocitySum, gradSideTangentSum, presSideSum]
  ring

theorem layoutRowValue_of_strainFace (hSF : StrainFaceStatement) : LayoutRowValueStatement := by
  intro α hα1 hα2 k N slots c hc K S B Cl R hD hR L hL hseg hpres x hx a ha
  have hface := rowFacePoly_of_segments hL.layout hseg
  obtain ⟨hT, hS, hQ, hH⟩ := pairings_integrable hα1 hα2 hc hD hR hL hx ha
  have hA : ∀ i, Integrable (fun y => inner ℝ (c.modelActuator i y) (c.row a y)) := fun i =>
    MeasureTheory.integrable_inner_of_memLp_two (hD.actuator_memLp i) (hc.base.row_two a)
  have h1 := FracInternal.LayoutRowVolume.volume_identity_holds hα1 hα2 hc hD hR hL hx ha
  have h2 := FracInternal.LayoutRowVolume.viscous_identity_holds hα1 hα2 hc hD hR hL hx ha hseg
  have h3 := pressure_identity_of_modes hα1 hα2 hc hD hR hL hx ha hpres
  have hN := normal_face_sum hα1 hα2 hc hD hR hL hx ha hseg hface hSF
  unfold lowRowValue layoutRowValue layoutRowKappa
  rw [field_pairing_split c α x a hT hS hQ hA, data_sum_split c α L R a x hN, Complex.add_re, Complex.add_re,
    Complex.add_re]
  rw [Complex.add_re] at h1
  simp only [mul_div_assoc']
  rw [← Finset.sum_div]
  linear_combination h1 + h2 + h3

theorem layoutRowValue_holds : LayoutRowValueStatement :=
  layoutRowValue_of_strainFace (strainFace_of_axis axisGradModeIntegrable_holds)

end CellFormula

end CellCert

end Breakdown
