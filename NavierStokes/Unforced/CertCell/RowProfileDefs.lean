/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.CellCalculusStatements

/-!
# The row profile of a label: modes, side traces written as strip integrals, pressure

The normal derivative of a mode has no pointwise trace on a side `r = c` of a cell, so the trace is
defined as an integral over the strip up to the opposite side `r = o`.
`Breakdown.CertCell.CellCalculus.labelRowProfile` is the row profile of a label `ι`: the modes of
`v`, `G`, the Laplacian and `Pg`, with the strip traces of the normal derivative and of the pressure
mode on the sides. The traces are `Breakdown.CertCell.CellCalculus.radialStripTrace` and
`Breakdown.CertCell.CellCalculus.heightStripTrace`. `NavierStokes.Unforced.CertCell.RowLowPartCore`
and `NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow` use the row profile.

## Motivation

The row identity of the cell calculus is stated for a row profile: the functions on a cell
that enter the weak form of the linearized equation for one mode. This module defines the row
profile that belongs to a label of a perturbation and a pressure gradient, with its traces on
the sides of the cell. It serves the cell calculus of the cell layer (question `unforced`).

## The idea

The perturbation has only weak second derivatives, so the normal derivative of a mode has no
pointwise trace on a side of a cell. The trace is defined through the strip between the side
`r = c` and the opposite side `r = o`: for a smooth `F`,
`F(c, z) = (1/(c - o)) ∫_o^c (F + (r - o) ∂ᵣF) dr`, and the right side makes sense when `F`
and `∂ᵣF` are only integrable. `radialStripTrace` and `heightStripTrace` are these integrals
in `r` and in `z`. The row profile of a label `ι` collects the velocity mode, the gradient
mode, the trace of the second derivative mode (the Laplacian), the mode of the pressure
gradient, the strip traces of the normal derivative on the four sides, and the strip traces
of the pressure mode. The pressure mode is built from the potentials of the cosine and sine
harmonics in time of the pressure gradient.

## Main results

The module has definitions only.

* **definition** `Breakdown.CertCell.CellCalculus.radialStripTrace`,
  `Breakdown.CertCell.CellCalculus.heightStripTrace`: `edgeSign c o` times the integral over
  the interval between `c` and `o` of `F/(c - o) + ((r - o)/(c - o)) dF` in `r`, at fixed `z`;
  and the same in `z`, at fixed `r`.
* **definition** `Breakdown.CertCell.CellCalculus.otherRadius`,
  `Breakdown.CertCell.CellCalculus.otherHeight`: the side opposite to the side `e` of a cell
  box: `r₂` for `e = 0` and `r₁` otherwise; `z₂` for `e = 0` and `z₁` otherwise.
* **definition** `Breakdown.CertCell.CellCalculus.labelPressure`: the angular mode of index
  `ι.1` of `potentialOf` of the cosine harmonic of `Pg` at the frequency `labelTime ι`, plus
  `i` times that of the sine harmonic.
* **definition** `Breakdown.CertCell.CellCalculus.labelRowProfile`: the row profile of a
  label: `vel` and `grad` are the modes of `v` and `G`, `lap` is the sum over `c` of
  `slopeAt m ι H a c c`, `presGrad` is the mode of `Pg`, the side fields are the strip traces
  of `(gradAt m ι G a 0, slopeAt m ι H a 0 0)` in `r` and of
  `(gradAt m ι G a 2, slopeAt m ι H a 2 2)` in `z`, and the pressure sides are the strip
  traces of `labelPressure` with the components `0` and `2` of the mode of `Pg`.

## Relations

The structure `Breakdown.CertCell.CellCalculus.RowProfile` and the modes are defined in
`NavierStokes.Unforced.CertCell.CellCalculusStatements`. The module is imported by 18
modules. The row profile is used by `NavierStokes.Unforced.CertCell.LabelRowProfile` (the row
profile of a label satisfies `Breakdown.CertCell.CellCalculus.IsRowProfile`), by
`NavierStokes.Unforced.CertCell.RowLowPartCore` and by
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow`.

## What stays open

Nothing is proved here. `potentialOf` is a choice with a default: it is a potential of the
field only when one exists. One exists for the harmonics of a periodic pressure gradient
(`Breakdown.CertCell.CellCalculus.IsPeriodicPressure`), by `potentialOf_spec` of
`NavierStokes.Unforced.FracCell.MeshGaugeLinearPotential`.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

def radialStripTrace (c o : ℝ) (F dF : ℝ × ℝ → ℂ) (z : ℝ) : ℂ :=
  edgeSign c o * ∫ r in Set.Icc (min c o) (max c o),
    ((((1 / (c - o) : ℝ)) : ℂ) * F (r, z) + (((r - o) / (c - o) : ℝ) : ℂ) * dF (r, z))

def heightStripTrace (c o : ℝ) (F dF : ℝ × ℝ → ℂ) (r : ℝ) : ℂ :=
  edgeSign c o * ∫ z in Set.Icc (min c o) (max c o),
    ((((1 / (c - o) : ℝ)) : ℂ) * F (r, z) + (((z - o) / (c - o) : ℝ) : ℂ) * dF (r, z))

def otherRadius (K : CellBox) (e : Fin 2) : ℝ := if e = 0 then K.r₂ else K.r₁

def otherHeight (K : CellBox) (e : Fin 2) : ℝ := if e = 0 then K.z₂ else K.z₁

/-- The angular mode of index `ι.1` of `potentialOf` of the cosine harmonic of `Pg` at the frequency
`labelTime ι`, plus `i` times that of the sine harmonic. -/
def labelPressure (m : ℕ) (ι : ℤ × ℤ) (Pg : ℝ → Space → Space) (p : ℝ × ℝ) : ℂ :=
  presMode m ι.1 (potentialOf (harmonicCos (labelTime ι) Pg)) p.1 p.2
    + Complex.I * presMode m ι.1 (potentialOf (harmonicSin (labelTime ι) Pg)) p.1 p.2

/-- The row profile of the label `ι` on the box `K`, with strip traces on the sides. Its `vel`,
`grad` and `presGrad` are the modes of `v`, `G` and `Pg`, and `lap` is the sum over `c` of
`slopeAt m ι H a c c`. The side fields are the strip traces of
`(gradAt m ι G a 0, slopeAt m ι H a 0 0)` in `r` and of `(gradAt m ι G a 2, slopeAt m ι H a 2 2)` in
`z`, and the pressure sides are the strip traces of `labelPressure m ι Pg` with the components `0`
and `2` of the mode of `Pg`. -/
def labelRowProfile (K : CellBox) (m : ℕ) (ι : ℤ × ℤ) (v : ℝ → Space → Space)
    (G : ℝ → Space → (Space →L[ℝ] Space)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (Pg : ℝ → Space → Space) : RowProfile where
  vel := velArray m ι v
  grad := gradArray m ι G
  lap := fun p a => ∑ c : Fin 3, slopeAt m ι H a c c p
  presGrad := velArray m ι Pg
  radialSide := fun e z a => radialStripTrace (sideRadius K e) (otherRadius K e) (gradAt m ι G a 0)
    (slopeAt m ι H a 0 0) z
  heightSide := fun e r a => heightStripTrace (sideHeight K e) (otherHeight K e) (gradAt m ι G a 2)
    (slopeAt m ι H a 2 2) r
  radialPres := fun e z => radialStripTrace (sideRadius K e) (otherRadius K e) (labelPressure m ι Pg)
    (fun p => velAt m ι Pg 0 p) z
  heightPres := fun e r => heightStripTrace (sideHeight K e) (otherHeight K e) (labelPressure m ι Pg)
    (fun p => velAt m ι Pg 2 p) r

end CellCalculus

end CertCell

end Breakdown
