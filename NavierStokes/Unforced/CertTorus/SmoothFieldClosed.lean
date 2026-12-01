/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.HomWiener
public import NavierStokes.Unforced.CertTorus.VelocityOfSymbol
public import NavierStokes.Unforced.CertTorus.BilinSymbol
public import NavierStokes.Unforced.CertTorus.DerivSobolev
public import NavierStokes.Unforced.CertTorus.DerivAlgebra
public import NavierStokes.Unforced.CertTorus.DerivHeat
public import NavierStokes.Unforced.CertTorus.DerivIntegral
public import NavierStokes.Unforced.CertTorus.DerivClosed
public import NavierStokes.Unforced.CertTorus.ShiftCovariance
public import NavierStokes.Unforced.CertTorus.DiffQuotient
public import NavierStokes.Unforced.CertTorus.BilinLeibnizOfShift
public import NavierStokes.Unforced.CertTorus.PicardConverges
public import NavierStokes.Unforced.CertTorus.PicardDerivBound
public import NavierStokes.Unforced.CertTorus.LocalGainOfPicard
public import NavierStokes.Unforced.CertTorus.MildRestrict
public import NavierStokes.Unforced.CertTorus.MildSmoothing
public import NavierStokes.Unforced.CertTorus.DuhamelSymbolOfBilinSymbol
public import NavierStokes.Unforced.CertTorus.SymbolCurve
public import NavierStokes.Unforced.CertTorus.WienerSolution
public import NavierStokes.Unforced.CertTorus.DilateSymbol
public import NavierStokes.Unforced.CertTorus.RotateSymbol
public import NavierStokes.Unforced.CertTorus.WindowResidual
public import NavierStokes.Unforced.CertTorus.OrbitWindows
public import NavierStokes.Unforced.CertTorus.PhysFieldDerivBound
public import NavierStokes.Unforced.CertTorus.PressureGradL2OfWiener
public import NavierStokes.Unforced.CertTorus.OrbitSmoothOfWindows
public import NavierStokes.Unforced.CertTorus.OrbitHomSobolevOfWindows
public import NavierStokes.Unforced.CertTorus.OrbitDerivBoundOfSymbolCurve
public import NavierStokes.Unforced.CertTorus.OrbitTailOfSymbolCurve

/-!
# Every orbit is the velocity of a smooth orbit field, without hypotheses

Every orbit `w` of the realization on the Fourier side is the velocity of a smooth field `W` with a
pressure `q`, in the sense of `IsSmoothOrbitField W q P R`. This is
`Breakdown.FarField.smoothFieldOfOrbit_holds`, the proposition `SmoothFieldOfOrbit`, which we get
without hypotheses by applying `Breakdown.FarField.smoothFieldOfOrbit_of_symbolCalculus` to 29
proofs. `NavierStokes.Unforced.CertTorus.Main` uses it with
`Breakdown.FarField.integralEquationOfOrbit_holds` and `Breakdown.FarField.farFieldDecay_holds`.

## Motivation

The first statement of the folder, `SmoothFieldOfOrbit`, is reduced to 29 propositions of the
regularity theory on the Fourier side, each proved in its own module. This module feeds the
proofs into the reduction and obtains the statement without hypotheses. This closes the first
of the three statements in the proof that a weak profile gives a profile, on the way from a
cell system to the statement on the torus (question `unforced`).

## The idea

The module applies `smoothFieldOfOrbit_of_symbolCalculus` to the 29 proofs. In the order of
the argument: the weighted integrability of the velocity symbol and the formulas for the
velocity and for the symbol of the bilinear term; the calculus of derivatives in `X`, with
the Leibniz rule from translations; the convergence and the derivative bounds of the Picard
iterates, the local gain and the smoothing of mild solutions; the Duhamel formula on symbols,
the differentiable symbol curve and the classical solution that it defines; the action of
dilations and rotations; and the four statements on orbits: smoothness, Sobolev regularity,
bounded derivatives and vanishing tail.

## Main results

* **all** `Breakdown.FarField.smoothFieldOfOrbit_holds`: the proposition `SmoothFieldOfOrbit`.
  For every orbit `w` of the realization on the Fourier side, with period `P` and isometry
  `R`, there are `W` and `q` with `IsSmoothOrbitField W q P R` such that `W(s, ·)` is almost
  everywhere the velocity of `w(s)` for every `s`.

## Relations

The module uses `Breakdown.FarField.smoothFieldOfOrbit_of_symbolCalculus` of
`NavierStokes.Unforced.CertTorus.RegularStatements` and the theorems of the 29 modules that
it imports, from `NavierStokes.Unforced.CertTorus.HomWiener` to
`NavierStokes.Unforced.CertTorus.OrbitTailOfSymbolCurve`. `NavierStokes.Unforced.CertTorus.Main`
uses the theorem, with `Breakdown.FarField.integralEquationOfOrbit_holds` and
`Breakdown.FarField.farFieldDecay_holds`.

## What stays open

Nothing: the statement is proved for every orbit. That a weak profile gives an orbit is
proved in the folder `Weak`; that a weak profile exists is the hypothesis of the theorems of
`NavierStokes.Unforced.CertTorus.Main`.
-/

@[expose] public section

namespace Breakdown.FarField

/-- Every orbit is the velocity of a smooth orbit field with a pressure. For an orbit `w` with
period `P` and isometry `R` there are `W` and `q` with `IsSmoothOrbitField W q P R`, and `W s` is
almost everywhere the velocity of `w s` for every `s`. The proof is
`smoothFieldOfOrbit_of_symbolCalculus` applied to the 29 proofs of its hypotheses, from
`homWiener_holds` to `orbitTailOfSymbolCurve_holds`. -/
theorem smoothFieldOfOrbit_holds : SmoothFieldOfOrbit :=
  smoothFieldOfOrbit_of_symbolCalculus homWiener_holds velocityOfSymbolOfWiener_holds
    bilinSymbolOfVelocity_holds derivSobolev_holds derivAlgebra_holds derivHeat_holds
    derivIntegral_holds derivClosed_holds shiftCovariance_holds diffQuotient_holds
    bilinLeibnizOfShift_holds picardConverges_holds picardDerivBoundOfCalculus_holds
    localGainOfPicard_holds mildRestrict_holds mildSmoothingOfLocalGain_holds
    duhamelSymbolOfBilinSymbol_holds symbolCurveOfDuhamel_holds wienerSolution_holds
    dilateSymbol_holds rotateSymbol_holds windowResidual_holds orbitWindows_holds
    physFieldDerivBound_holds pressureGradL2OfWiener_holds orbitSmoothOfWindows_holds
    orbitHomSobolevOfWindows_holds orbitDerivBoundOfSymbolCurve_holds
    orbitTailOfSymbolCurve_holds

end Breakdown.FarField
