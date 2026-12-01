/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.RHeat
public import NavierStokes.Unforced.Frac.RDilation
public import NavierStokes.Unforced.Frac.RRotation
public import NavierStokes.Unforced.Frac.RDecayEmbed
public import NavierStokes.Unforced.Frac.RVelocityDilate
public import NavierStokes.Unforced.Frac.RPhi
public import NavierStokes.Unforced.Frac.RBilin
public import NavierStokes.Unforced.Frac.RBilinShiftCont
public import NavierStokes.Unforced.Frac.RBilinDilate
public import NavierStokes.Unforced.Frac.RBilinRotate
public import NavierStokes.Unforced.Frac.RBilinTestCompact
public import NavierStokes.Unforced.Frac.RBilinH1
public import NavierStokes.Unforced.Frac.RFrame

/-!
# The fractional realization on `Freq.X`, closed

## Motivation

The modules `R*` of the folder prove the properties of the fractional heat flow, dilation and
bilinear term on `Freq.X` one implication at a time. This module feeds them into each other
and exports statements with the single hypothesis `α > 1`, among them the existence of the
framework. It serves the realization of the fractional equations, in the analogue with
fractional dissipation (question `unforced`).

## The idea

Each theorem is a composition of the end theorems of the imported modules. The heat
semigroup has no hypothesis. It gives the dilation algebra and the bounds of the test
operator; these give the bilinear term and its bound; then continuity, the shift rule, the
dilation rule, compactness at test fields and the commutation with rotations. These facts
fill the fields of a `ScaledMildFramework` on `Freq.X` with the exponent
`dilExponent α = 1 - 3/(4α)`.

## Main results

* **all** `Breakdown.Freq.fracFramework_holds`: for `α > 1`, `FracFrameworkSpec α` and
  `FracCommutes α`: there is a `ScaledMildFramework` on `X` with exponent `dilExponent α`
  whose `G`, `K`, `D` are `fracHeatX α`, `fracBilinX α`, `fracDilX α`, and every such
  framework commutes with `rotX R` for every linear isometry `R` of `ℝ³`.
* **all** `Breakdown.Freq.fracBilin_holds`: for `α > 1`, `FracBilinExists α` and
  `FracBilinBound α`: the bilinear operator exists and
  `‖fracBilinX α τ u v‖ ≤ C τ^{-3/(4α)} ‖u‖ ‖v‖`.
* **all** `Breakdown.Freq.fracDilationAlgebra_holds`: for `α > 1`, `FracDilationAlgebra α`.
* **all** `Breakdown.Freq.fracPhi_holds`: for `α > 1`, `FracPhiBounds α` and
  `FracPhiVelocity α`.
* **all** `Breakdown.Freq.fracVelocityDilate_holds`: for `α > 1`, `FracVelocityDilate α`: the
  velocity of `fracDilX α μ x` is `scaleField α μ` of the velocity of `x`, almost everywhere.
* **all** `Breakdown.Freq.fracBilinH1_holds`: for `α > 1`, `FracBilinH1Formula α`.

## Relations

The module imports the thirteen modules `NavierStokes.Unforced.Frac.RHeat` to
`NavierStokes.Unforced.Frac.RFrame`. Its statements are used by
`NavierStokes.Unforced.Frac.PBlowup`, `NavierStokes.Unforced.Frac.POrbit`,
`NavierStokes.Unforced.Frac.PWeak`, the two export modules, the torus modules of the folder
and the folder `FracCert`.

## What stays open

Nothing: the statements are proved for every `α > 1`. The framework is an abstract setting;
that its mild solutions are solutions of the fractional equations is proved in the modules
`RegPower*`.
-/

@[expose] public section

namespace Breakdown.Freq

theorem fracDilationAlgebra_holds (α : ℝ) (hα : 1 < α) : FracDilationAlgebra α :=
  fracDilationAlgebra α (by linarith) (fracHeatSemigroup α)

theorem fracPhi_holds (α : ℝ) (hα : 1 < α) : FracPhiBounds α ∧ FracPhiVelocity α :=
  fracPhiBoundsVelocity α hα (fracHeatSemigroup α)

theorem fracBilin_holds (α : ℝ) (hα : 1 < α) : FracBilinExists α ∧ FracBilinBound α :=
  fracBilinExistsBound α hα (fracPhi_holds α hα).1

theorem fracVelocityDilate_holds (α : ℝ) (hα : 1 < α) : FracVelocityDilate α :=
  fracVelocityDilate α (by linarith) (fracDilationAlgebra_holds α hα)
    (fracEmbedDilate α (by linarith) (fracDilationAlgebra_holds α hα) (decayFieldScale α (by linarith)))
    (decayFieldScale α (by linarith))

theorem fracFramework_holds (α : ℝ) (hα : 1 < α) : FracFrameworkSpec α ∧ FracCommutes α :=
  fracFramework_of α hα (fracHeatSemigroup α) (fracDilationAlgebra_holds α hα)
    (fracDilationContinuous α (by linarith) (fracDilationAlgebra_holds α hα))
    (fracBilin_holds α hα).1 (fracBilin_holds α hα).2
    (fracBilinContinuous α hα (fracBilin_holds α hα).1 (fracBilin_holds α hα).2
      (fracPhi_holds α hα).1 (fracPhi_holds α hα).2 (fracHeatSemigroup α))
    (fracBilinShift α (fracBilin_holds α hα).1 (fracHeatSemigroup α))
    (fracBilinDilate α hα (fracBilin_holds α hα).1 (fracDilationAlgebra_holds α hα)
      (fracVelocityDilate_holds α hα) (fracHeatSemigroup α))
    (fracBilinCompact α hα (fracBilinTestFormula α hα (fracBilin_holds α hα).1) (fracBilin_holds α hα).2)
    (fracRotationAlgebra α (by linarith) (fracHeatSemigroup α) (fracDilationAlgebra_holds α hα))
    (fracBilinRotate α (fracBilin_holds α hα).1
      (fracRotationAlgebra α (by linarith) (fracHeatSemigroup α) (fracDilationAlgebra_holds α hα)))

theorem fracBilinH1_holds (α : ℝ) (hα : 1 < α) : FracBilinH1Formula α :=
  Breakdown.FracInternal.BilinH1.formula α hα (fracBilin_holds α hα).1

end Breakdown.Freq
