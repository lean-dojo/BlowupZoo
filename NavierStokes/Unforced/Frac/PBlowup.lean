/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StProfile
public import NavierStokes.Unforced.Frac.RExports
public import NavierStokes.Unforced.Frac.PAxial
public import NavierStokes.Unforced.FreqTr.Realization
import PDE.Analysis.Complex.Definitions

/-!
# From a rotating profile to a mild solution that converges to the orbit of the profile

## Motivation

The fractional chain needs a mild solution in the space `Freq.X`, with a datum that is the
embedding of a test field, that approaches the self-similar solution of the profile as the
time tends to one. This module produces it from the transfer theorem. It is the step "a
solution that follows the orbit" of the analogue with fractional dissipation on `ℝ³`
(question `unforced`).

## The idea

A profile with viscosity `ν` is rescaled to a profile `U` with unit viscosity. Its slices
`rotatingSlice a U s`, the profile turned by the angle `-a s`, give an orbit of the framework
with the fractional heat flow, the bilinear term and the dilation of `Freq.X`. The orbit has
any period `P' > 0`, with the rotation by the angle `-a P'` as isometry; the proof takes
`P' = 1`. The framework has the dilation exponent `dilExponent α = 1 - 3/(4α)`, which is
positive for `α > 1`. The transfer theorem for this exponent, applied with the dense subspace
spanned by embeddings of test fields, gives the solution; its datum is the embedding of one
test field.

## Main results

* **all** `Breakdown.fracMildBlowup_of`: assume `ScaledTransferHolds`, `FracProfileOrbit`,
  `UnitViscosity`, `ProfileExistsIff` and `RotatingSliceDecay` (the last is not used in the
  proof). Then `FracMildBlowup` holds: if `1 < α < 5/4` and a rotating profile exists, there
  are a profile `(U, P)` with rate `a` and unit viscosity and a framework `F` on `Freq.X` with
  `F.G = fracHeatX α`, `F.K = fracBilinX α`, `F.D = fracDilX α` such that for every `ε > 0`
  there are a test field `φ` and a mild solution `u` on `[0, 1)` with `u 0 = embedX φ`,
  `‖u 0 - embedX U‖ < ε` and
  `‖F.D (1 - t) (u t) - embedX (rotatingSlice a U (-log (1 - t)))‖ ≤ C (1 - t)^κ'` for some
  `C` and `κ' > 0`.

The 2 private declarations say that the slice at `s = 0` is the profile and that
`dilExponent α > 0` for `α > 1`.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StProfile` and
`NavierStokes.Unforced.Frac.ScaledStatements`. The module uses
`Breakdown.Freq.fracFramework_holds` of `NavierStokes.Unforced.Frac.RExports` and the density
of test fields of `NavierStokes.Unforced.FreqTr.Realization`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, with `Breakdown.scaledTransferHolds`,
`Breakdown.fracProfileOrbit_of_weak`, `Breakdown.unitViscosity` and
`Breakdown.profileExistsIff` as hypotheses.

## What stays open

The five propositions are hypotheses here; the export module supplies them. The profile is a
hypothesis of the conclusion. The solution is a mild solution in `Freq.X`; that it is a smooth
solution is proved elsewhere.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown

theorem fracMildBlowup_of (h1 : ScaledTransferHolds) (h2 : FracProfileOrbit) (h3 : UnitViscosity)
    (h4 : ProfileExistsIff) (_h5 : RotatingSliceDecay) : FracMildBlowup := by
  intro α hα hα' hex
  obtain ⟨U, P, a, ν, hp⟩ := (h4 α).1 hex
  have hp1 := h3 α hα hα' a ν U P hp
  refine ⟨a, _, _, hp1, ?_⟩
  obtain ⟨⟨F, hG, hK, hD⟩, hC⟩ := Freq.fracFramework_holds α hα
  refine ⟨F, hG, hK, hD, ?_⟩
  intro ε hε
  have horb := h2 α hα hα' a _ _ hp1 F hG hK hD 1 one_pos
  obtain ⟨u, hu0, hclose, hmild, C, κ', hκ', hrate⟩ :=
    h1 Freq.X (dilExponent α) (dilExponent_pos hα) F _ (hC F hG hK hD _) _ 1 horb
      Freq.testSpan Freq.testDense_holds.2 ε hε
  obtain ⟨φ, hφ, hφe⟩ := Freq.testSpan_holds _ hu0
  refine ⟨φ, u, hφ, hφe.symm, ?_, hmild, C, κ', hκ', hrate⟩
  rw [rotatingSlice_zero] at hclose
  exact hclose

end Breakdown
