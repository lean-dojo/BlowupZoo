/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SharpYSharpCross
public import NavierStokes.Unforced.FracCell.SharpTargetSquare

/-!
# The target fields of a cell are square integrable: the strain target

## Motivation

In the sharp bound of a cell the unresolved part of a field is paired with target functions
`Y`, built from the low part of the field, the model, the actuators and the pins. The
pairings are integrals over the rectangle of the cell, so the targets must be square
integrable there. This module proves it for the strain target and the velocity target. It
serves the analogue with fractional dissipation, in the bound for one cell of the fractional
cell system (question `unforced`).

## The idea

The strain target is `r / w` times a sum of three kinds of terms: modes of the strain and of
the gradient of the curl of the model applied to the low parts of the field; the local matrix
of the cell applied to the low parts; and modes of the actuator gradients and of the pin
fields. The model is bounded on the region of the mesh, the low parts are polynomials and the
local matrices are bounded, so the first two kinds are bounded on the rectangle. The actuator
gradients and the pin fields are square integrable, so their modes are square integrable for
the line weight. The velocity target has only bounded terms.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.yStrainSquare_holds`: `YStrainSquareStatement`
  holds. For `1 < α < 5/4`, form data, cell data with an axisymmetric weight, an admissible
  tuple, reals `ζ` and every mode `n` in `yModes`, each entry of `yStrain` and each component
  of `yVelocity` is measurable on the rectangle and its square times the line weight is
  integrable there.

This is the only declaration of the module.

## Relations

The statement `Breakdown.CellCert.CellAnalysis.YStrainSquareStatement` is defined in
`NavierStokes.Unforced.FracCell.SharpYSharpCross`. The proof uses the lemmas on bounded and
weighted square integrable functions of `NavierStokes.Unforced.FracCell.SharpTargetSquare`. The
theorem is used by `NavierStokes.Unforced.FracCell.CellAnalysisAssembly`.

## What stays open

Nothing inside the module. The bounds of the model and of the local matrices and the square
integrability of the actuator gradients and pin fields are parts of the form data and of the
cell data, which a fractional cell system supplies.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly SharpTargetSquare.Internal

theorem yStrainSquare_holds : YStrainSquareStatement := by
  intro α _ _ k N c hform K S B Cl slots R hcell _ x _ ζ
  have hK := hcell.box
  obtain ⟨C0, hC0⟩ := hform.model_bounded
  have hsol : ∀ y ∈ K.solid, ‖c.modelStrain y‖ ≤ C0 ∧ ‖c.modelCurlGrad y‖ ≤ C0 := fun y hy =>
    ⟨(hC0 y (hcell.solid_in_region hy)).2.2.1, (hC0 y (hcell.solid_in_region hy)).2.2.2⟩
  obtain ⟨_, _, mS, mG⟩ := hform.model_measurable
  have hR : BoundedOnRect K (fun p => ((CellScalars.rHat K p : ℝ) : ℂ)) := boundedOnRect_rHat hK
  have bS : ∀ β a b, BoundedOnRect K (fun p => CellScalars.strainMode c β p a b) :=
    fun β a b => modeMat_bd hK mS _ _ a b (fun y hy => (hsol y hy).1)
  have bG : ∀ β a b, BoundedOnRect K (fun p => CellScalars.curlGradMode c β p a b) :=
    fun β a b => modeMat_bd hK mG _ _ a b (fun y hy => (hsol y hy).2)
  have bLS : ∀ n' a b, BoundedOnRect K (fun p => K.lowStrainAt c.order n' S.degHigh x.2.1 p a b) :=
    fun n' a b => Bd_proj _ _ _
  have bLV : ∀ n' a, BoundedOnRect K (fun p => K.lowVelocityAt c.order n' S.degHigh x.1 p a) :=
    fun n' a => Bd_proj _ _ _
  have bL : ∀ n ∈ S.resolved, ∀ i j, BoundedOnRect K (fun p => S.localMatrix n p i j) := by
    intro n hn i j
    obtain ⟨hm, C, hC⟩ := hcell.scalars.data_regular.1 n hn
    exact ⟨(hm i j).aestronglyMeasurable, C, fun p hp => hC p hp i j⟩
  have wA : ∀ i n a b, IsWeightedSquareOn K (fun p => modeMat c.order n (c.modelActuatorGrad i) p.1 p.2 a b) :=
    fun i n a b => modeMat_W hK (SteadyCert.memLp_grad (hform.modelActuatorGrad_data i).1
      (hform.modelActuatorGrad_data i).2.1) _ _ a b
  have wP : ∀ i n a b, IsWeightedSquareOn K (fun p => modeMat c.order n (c.modelPinField i) p.1 p.2 a b) :=
    fun i n a b => modeMat_W hK (SteadyCert.memLp_grad (hform.modelPin_data i).1 (hform.modelPin_data i).2.1) _ _ a b
  refine ⟨fun n _ a b => ?_, fun n _ b => ?_⟩
  · exact yStrain_W hK c S _ _ _ _ n hR (fun n' a b => wave_bd (bS _) (bG _) (bLS n') (bLV n') a b)
      (fun hn => (split_bd (bL n hn) (bLS n) (bLV n)).1) (wA · n) (wP · n) a b
  · exact W_of_Bd hK (yVel_bd c S _ _ n hR (fun n' b => waveV_bd (bG _) (bLS n') b)
      (fun hn => (split_bd (bL n hn) (bLS n) (bLV n)).2) b)

end Breakdown.CellCert.CellAnalysis
