/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.CompareStatements
public import NavierStokes.Unforced.Torus.ShellTorusBase
import PDE.Analysis.Complex.Definitions

/-!
# Dilation of transplanted test fields, and the advection term built from shell data

Three small facts for the comparison of the torus with `ℝ³`: a transplant is the transplant of a
dilated field at another scale, a dilated test field is a test field, and the advection term built
from shell data is bounded in `L^(3/2)`. The first is `Breakdown.Periodic.transplantDilate`:
`transplantField μ f = transplantField (μ * c) (dilateField c f)` for `μ > 0` and `c > 0`.
`NavierStokes.Unforced.Torus.CompareFinal` passes it and `Breakdown.Periodic.dilateTest` to
`Breakdown.Periodic.seedComparison`, and `Breakdown.Periodic.advectShellBounds`, which assumes
`Freq.GradSixDecay` and `Freq.EmbedNorm`, to `Breakdown.Periodic.windowBound`.

## Motivation

The comparison between `ℝ³` and the torus in the torus chain (question `unforced`) uses three
small facts. A transplant at one scale is the transplant of a dilated field at another scale.
A dilated test field is a test field. The advection term built from shell data is bounded in
`L^(3/2)` and vanishes outside the ball. This module proves them, the propositions
`Breakdown.Periodic.TransplantDilate`, `Breakdown.Periodic.DilateTest` and
`Breakdown.Periodic.AdvectShellBounds`.

## The idea

The transplant of `f` at the scale `μ` is `x ↦ μ^(-1/2) f((x - c)/√μ)` near the centre `c` of
the cell, extended periodically, and the dilation is `(dilateField c f)(y) = √c f(√c y)`. A
substitution gives `transplant_μ f = transplant_{μc} (dilateField c f)`. The dilation keeps
smoothness, compact support and zero divergence. For a test field `φ` and shell data
`ζ = (G, v)`, with `G` in `L²` and `v` in `L⁶`, the advection term is the function
`∑ⱼ (φⱼ Gⱼ + vⱼ ∂ⱼφ)` cut to the ball `|y| ≤ b`. Its `L^(3/2)` norm is at most
`C ‖embedX φ‖ ‖ζ‖`, by the inequality `‖φ‖_{L⁶} ≤ S ‖∇φ‖_{L²}` and
`‖embedX φ‖ = ‖∇φ‖_{L²}`; this bound is quoted from
`NavierStokes.Unforced.Torus.ShellTorusBase`.

## Main results

* **all** `Breakdown.Periodic.transplantDilate`: for `μ > 0`, `c > 0` and every field `f`,
  `transplantField μ f = transplantField (μ c) (dilateField c f)`.
* **all** `Breakdown.Periodic.dilateTest`: for `c > 0`, the dilation of a test field is a test
  field.
* **all** `Breakdown.Periodic.advectShellBounds`: there is `C ≥ 0` such that for every test
  field `φ`, radius `b` and shell data `ζ` the `L^(3/2)` norm of `advectShell φ b ζ` is at
  most `C ‖embedX φ‖ ‖ζ‖`; and `advectShell φ b ζ` vanishes almost everywhere outside the
  ball of radius `b`. Hypotheses: `Freq.GradSixDecay`, `Freq.EmbedNorm`.

## Relations

The propositions are defined in `NavierStokes.Unforced.Torus.CompareStatements`.
`NavierStokes.Unforced.Torus.CompareFinal` passes `Breakdown.Periodic.transplantDilate` and
`Breakdown.Periodic.dilateTest` to `Breakdown.Periodic.seedComparison`, and
`Breakdown.Periodic.advectShellBounds` to `Breakdown.Periodic.windowBound`. The fractional
analogue `NavierStokes.Unforced.Frac.TorusBlowupExports` uses all three.

The module uses the shared lemma `Breakdown.fderiv_dilate` of
`NavierStokes.Unforced.Space.Calculus`.

## What stays open

Nothing: the first two results hold as stated; the third is conditional on two properties of
the whole-space realization, which `NavierStokes.Unforced.Torus.Main` supplies.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

/-- For `μ > 0`, `c > 0` and every field `f`, `transplantField μ f = transplantField (μ c)
(dilateField c f)`. -/
theorem transplantDilate : TransplantDilate := by
  intro μ c f hμ hc
  funext x
  simp only [transplantField, simCoord, dilateField]
  rw [Real.sqrt_mul hμ.le, smul_smul, smul_smul]
  have hm : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hcs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  congr 1
  · field_simp
  · congr 1
    congr 1
    field_simp

/-- For `c > 0`, the dilation of a test field is a test field. -/
theorem dilateTest : DilateTest := by
  intro c f hc hf
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · exact (h1.comp (contDiff_const_smul _)).const_smul _
  · have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hk : HasCompactSupport (f ∘ (Homeomorph.smulOfNeZero (Real.sqrt c) hs)) :=
      h2.comp_homeomorph _
    exact hk.comp_left (g := fun v : Space => Real.sqrt c • v) (smul_zero _)
  · intro y
    have hd : Differentiable ℝ f := h1.differentiable (by simp)
    unfold divergenceAt
    have := h3 (Real.sqrt c • y)
    unfold divergenceAt at this
    have e : ∀ i : Fin 3, (fderiv ℝ (dilateField c f) y (unitVector i)) i =
        (Real.sqrt c * Real.sqrt c) * (fderiv ℝ f (Real.sqrt c • y) (unitVector i)) i := by
      intro i
      rw [show dilateField c f = fun z => Real.sqrt c • f (Real.sqrt c • z) from rfl,
        fderiv_dilate hd]
      rfl
    simp only [e]
    rw [← Finset.mul_sum, this, mul_zero]

/-- If `Freq.GradSixDecay` and `Freq.EmbedNorm` hold, there is `C ≥ 0` such that the `L^(3/2)` norm
of `advectShell φ b ζ` is at most `C ‖embedX φ‖ ‖ζ‖`. This holds for every test field `φ`, radius
`b` and shell data `ζ`. Also `advectShell φ b ζ` vanishes almost everywhere outside the closed ball
of radius `b`. -/
theorem advectShellBounds (hG : Freq.GradSixDecay) (hE : Freq.EmbedNorm) : AdvectShellBounds :=
  ⟨ShellTorus.Internal.advectShell_threeHalves hG hE, ShellTorus.Internal.advectShell_ae_zero⟩

end Breakdown.Periodic
