/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyStatements
public import NavierStokes.Unforced.CertCell.AssemblyAnnihilatorGradientClosure

/-!
# A field orthogonal to all divergence-free test fields is a gradient: the node

The cell layer needs a pressure, and the pressure comes from the lemma of de Rham on `ℝ³`, restated
here in the words of the assembly. The one declaration is
`Breakdown.CertCell.Assembly.annihilatorGradient_holds`: a measurable field `Q` with `|Q|²` locally
integrable and `∫ Q·φ = 0` for every smooth, compactly supported, divergence-free `φ` is a gradient
field. `Breakdown.CertCell.pressureRecovery_closed` in
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` uses it.

## Motivation

The equations of a perturbation are tested against divergence-free fields, so they hold only
modulo a field that annihilates all such test fields. The cell layer needs a pressure: that
field must be the gradient of a function. This module states the fact in the form of the
node `AnnihilatorGradientHolds`. It serves the recovery of the pressure in the cell layer
(question `unforced`), chain cell.

## The idea

This is the lemma of de Rham for locally square integrable fields on `ℝ³`. The proof is in
three modules: a potential by integration along segments, mollification, and a passage to
the limit. This module only restates the result in the words of the assembly.

## Main results

* **general lemma** `Breakdown.CertCell.Assembly.annihilatorGradient_holds`: the proposition
  `AnnihilatorGradientHolds`. Let `Q` be a measurable field on `ℝ³` with `|Q|²` locally
  integrable. If `∫ Q·φ = 0` for every smooth, compactly supported, divergence-free `φ`,
  then `Q` is a gradient field: there is a function `q` with `q²` locally integrable and
  `∫ ∂ⱼφ · q = -∫ φ Qⱼ` for every scalar test function `φ` and every `j`.

The module has this one declaration.

## Relations

The proof is `gradient_of_annihilator` of
`NavierStokes.Unforced.CertCell.AssemblyAnnihilatorGradientClosure`. The proposition is stated
in `NavierStokes.Unforced.CertCell.AssemblyStatements`, and `Breakdown.SteadyCert.IsGradientField`
is defined in `NavierStokes.Unforced.FracCert.Defs`. The result is used by
`NavierStokes.Unforced.CertCell.CellLayerPartProofs`, as an input of
`Breakdown.CertCell.Assembly.pressureRecoveryHolds_of_pressureParts`.

## What stays open

Nothing: the lemma does not mention the equations and is proved in full generality as stated.
-/

@[expose] public section

noncomputable section

namespace Breakdown.CertCell.Assembly

/-- A locally square integrable field that annihilates divergence-free test fields is a gradient.
This is the proposition `Breakdown.CertCell.Assembly.AnnihilatorGradientHolds`: if `Q` is measurable
on `ℝ³`, `|Q|²` is locally integrable and `∫ Q·φ = 0` for every smooth, compactly supported,
divergence-free `φ`, then `Breakdown.SteadyCert.IsGradientField Q`. The proof is
`Breakdown.CertCell.AnnihilatorGradient.Internal.gradient_of_annihilator` applied to `Q`, with the
hypothesis on test fields unfolded into its three properties. -/
theorem annihilatorGradient_holds : AnnihilatorGradientHolds :=
  fun Q hQm hQ2 hann => AnnihilatorGradient.Internal.gradient_of_annihilator Q hQm hQ2
    (fun φ h1 h2 h3 => hann φ ⟨h1, h2, h3⟩)

end Breakdown.CertCell.Assembly
