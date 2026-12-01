/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.SegmentPairDefs
public import NavierStokes.Unforced.FracCell.CornerIndependenceParts
public import NavierStokes.Unforced.FracCell.ModeRadialPartsA
public import NavierStokes.Unforced.FracCell.ModeStripIntegrable
import PDE.Analysis.MeasureTheory.Integrability

/-!
# The radial gradient mode and its radial derivative form a weak pair

## Motivation

The moments of the normal derivative on a radial face segment are strip moments of a gradient
mode and of a mode of the second derivative. For them to be independent of the strip, the two
modes must form a weak derivative pair in the radial direction. This module proves it. It
serves the analogue with fractional dissipation (the bound for one cell of the fractional cell
system), and the cell layer of the unforced chain reaches it too (question `unforced`).

## The idea

For a field of second order the mode `(a, 0, 0)` of the second derivative is the weak radial
derivative of the mode `(a, 0)` of the gradient, against smooth test functions supported in
`r > 0`. The gradient mode is integrable on `[0, R] × [-Z, Z]`. The mode of the second
derivative times `r` is integrable there, because the second derivative is locally integrable
and the volume element is `r dr dθ dz`. Away from the axis the factor `r` can be dropped.

## Main results

* **all** `Breakdown.CellCert.CellFormula.modes_radial_pair_gradient`: for an admissible tuple
  `x`, a layout `L` of the same order, a mode `n` and a component `a`,
  `IsRadialWeakPair (L.gradModeOf n x a 0) (L.secondModeOf n x a 0 0)`.

This is the only declaration of the module.

## Relations

The module uses `Breakdown.CellCert.CellFormula.IsRadialWeakPair` of
`NavierStokes.Unforced.FracCell.SegmentPairDefs`, the lemmas on modes of
`NavierStokes.Unforced.FracCell.ModeRadialPartsA`, and
`NavierStokes.Unforced.FracCell.ModeStripIntegrable`. The theorem is used by
`NavierStokes.Unforced.FracCell.SegmentIndependenceParts`,
`NavierStokes.Unforced.FracCell.LayoutRowViscousSides` and
`NavierStokes.Unforced.FracCell.LayoutRowNormalFace`.

## What stays open

Nothing: the pair is proved for every admissible tuple.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellFormula

open SteadyCert Assembly CellAnalysis
open Breakdown.FracInternal.CornerModes Breakdown.CellCert.CellAnalysis.LowEntry.Internal
open Breakdown.CellCert.CellAnalysis.ModeRadialPartsA.Internal

theorem modes_radial_pair_gradient {k N : ℕ} (c : FracCellData k N) (x : FieldTuple k) (hx : IsAdmissible c x)
    (L : CellLayout) (hL : L.order = c.order) (n : ℤ) (a : Fin 3) :
    IsRadialWeakPair (L.gradModeOf n x a 0) (L.secondModeOf n x a 0 0) := by
  have hs : IsSecondOrderField L.order x.1 x.2.1 x.2.2.1 := by rw [hL]; exact hx.1
  have hc : Continuous (fun q : ℝ × (Space →L[ℝ] Space →L[ℝ] Space) =>
      gradKernel L.order n a 0 q.1 (q.2 (radialUnit q.1))) :=
    (gradKernel_cont L.order n a 0).comp
      (continuous_fst.prodMk (continuous_snd.clm_apply (CellAnalysis.radialUnit_cont.comp continuous_fst)))
  have hb : ∀ θ (M : Space →L[ℝ] Space →L[ℝ] Space), ‖gradKernel L.order n a 0 θ (M (radialUnit θ))‖ ≤ ‖M‖ := by
    intro θ M
    refine (gradKernel_bound L.order n a 0 θ _).trans ((M.le_opNorm _).trans ?_)
    simpa using mul_le_mul_of_nonneg_left (CellAnalysis.unit_norm θ 0) (norm_nonneg M)
  have he : ∀ p : ℝ × ℝ, L.secondModeOf n x a 0 0 p = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, gradKernel L.order n a 0 θ (x.2.2.1 (cylPoint p.1 θ p.2) (radialUnit θ)) :=
    fun p => third_eq L.order n x.2.2.1 a 0 p
  have hw : ∀ R Z : ℝ, IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) * L.secondModeOf n x a 0 0 p)
      (Set.Icc 0 R ×ˢ Set.Icc (-Z) Z) := by
    intro R Z
    have h := Breakdown.FracInternal.ModeHeightAxis.weighted_int R Z (SteadyCert.second_loc hs) (fun θ M => gradKernel L.order n a 0 θ (M (radialUnit θ))) hc hb
    have e : (fun p : ℝ × ℝ => (p.1 : ℂ) * L.secondModeOf n x a 0 0 p) = fun p => (1 / (2 * Real.pi) : ℂ) *
        ((p.1 : ℂ) * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
          gradKernel L.order n a 0 θ (x.2.2.1 (cylPoint p.1 θ p.2) (radialUnit θ))) := by
      funext p
      rw [he]
      ring
    rw [e]
    exact h.const_mul _
  have hm : AEStronglyMeasurable (L.secondModeOf n x a 0 0)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))) := by
    have h := (CellAnalysis.kmeas (SteadyCert.second_loc hs).aestronglyMeasurable
      (fun θ M => gradKernel L.order n a 0 θ (M (radialUnit θ))) hc).const_mul (1 / (2 * Real.pi) : ℂ)
    exact h.congr (Filter.Eventually.of_forall fun p => (he p).symm)
  refine ⟨fun R Z => ⟨?_, hw R Z⟩, fun δ R Z hδ => integrableOn_prod_of_integrableOn_fst_mul δ R Z hδ (hw R Z) hm,
    fun ψ hψ hc hpos => weak_radial hs n a 0 ψ hψ hc hpos⟩
  exact (modeStripIntegrable L.order x.1 x.2.1 x.2.2.1 hs n R (-Z) Z).2 a 0

end Breakdown.CellCert.CellFormula
