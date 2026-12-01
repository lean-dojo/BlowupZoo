/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.RegularStatements
public import NavierStokes.Unforced.Transfer.Exports
import PDE.Analysis.Complex.Definitions

/-!
# An orbit gives mild solutions in the time of the equations, on windows that end before time one

An orbit `w` is a mild solution in self-similar variables, and the regularity theory of the folder
is written in the time `t` of the equations. `Breakdown.FarField.orbitWindows_holds` makes the link,
the proposition `OrbitWindows`: for every orbit `w`, every `s₀` and `0 < T < 1`, the curve
`t ↦ dilX (1 - t)⁻¹ (w (s₀ - log(1 - t)))` is a mild solution on `[0, T]`. The proof restricts
`Breakdown.orbitPhysical` to `[0, T]`. `Breakdown.FarField.smoothFieldOfOrbit_holds` of
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed` uses it.

## Motivation

An orbit `w` is a mild solution in self-similar variables. The regularity theory of the
folder is written for mild solutions in the time `t` of the equations. This module makes the
link: for every `s₀` and `0 < T < 1` the curve `t ↦ dilX (1 - t)⁻¹ (w (s₀ - log(1 - t)))` is a
mild solution on `[0, T]`. This is the proposition `OrbitWindows`. It serves the regularity
of an orbit in the proof that a weak profile gives a profile, on the way from a cell system
to the statement on the torus (question `unforced`).

## The idea

The change of variables `s = s₀ - log(1 - t)` with the dilation by `(1 - t)⁻¹` turns the
flow in self-similar variables into the flow of the equations. The abstract transfer theory
proves, for every orbit of a framework, that this curve is continuous on `[0, 1)` and
satisfies the Duhamel formula there. The module restricts this to `[0, T]`.

## Main results

* **all** `Breakdown.FarField.orbitWindows_holds`: the proposition `OrbitWindows`. For every
  orbit `w` of the realization on the Fourier side (with a period `P` and an isometry `R`),
  every `s₀` and `0 < T < 1`: `IsMildX (t ↦ dilX (1 - t)⁻¹ (w (s₀ - log(1 - t)))) 0 T`.

The module has no other declaration.

## Relations

`Breakdown.FarField.OrbitWindows` is defined in
`NavierStokes.Unforced.CertTorus.RegularStatements`. The proof is one application of
`Breakdown.orbitPhysical` of `NavierStokes.Unforced.Transfer.Exports`. The theorem is used in
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed`, as a hypothesis of
`Breakdown.FarField.OrbitSmoothOfWindows` and `Breakdown.FarField.OrbitHomSobolevOfWindows`.

## What stays open

Nothing: the statement is proved for every orbit. The windows stay away from `t = 1`.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FarField

open Freq

/-- For every orbit `w` in `X`, every `s₀` and `0 < T < 1`,
`t ↦ dilX (1 - t)⁻¹ (w (s₀ - log(1 - t)))` is a mild solution on `[0, T]`. Here `w` is an orbit of
the realization on the Fourier side, that is `realization.F.IsOrbit (realization.rot R) w P` for a
period `P` and an isometry `R`, and a mild solution is a curve with `IsMildX`. This is the
proposition `OrbitWindows`. -/
theorem orbitWindows_holds : OrbitWindows := by
  intro w P R hw s₀ T _ hT1
  obtain ⟨hc, hd⟩ := orbitPhysical X realization.F w hw.cont hw.flow s₀
  exact ⟨hc.mono (Icc_subset_Ico_right hT1), fun t ht => hd t ⟨ht.1, ht.2.trans_lt hT1⟩⟩

end Breakdown.FarField
