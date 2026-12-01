/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Profile.Dilate
public import NavierStokes.Unforced.Profile.DilateDecay
public import NavierStokes.Unforced.Profile.Parts
public import NavierStokes.Unforced.Profile.Slice
public import NavierStokes.Unforced.Profile.SliceContinuity
public import NavierStokes.Unforced.Profile.TimeDeriv
public import NavierStokes.Unforced.Profile.Momentum
public import NavierStokes.Unforced.Profile.Difference
public import NavierStokes.Unforced.Profile.L2
public import NavierStokes.Unforced.Profile.PairingDeriv
public import NavierStokes.Unforced.Profile.Weak
public import NavierStokes.Unforced.Profile.Mild
public import NavierStokes.Unforced.Profile.FrameAlgebra
public import NavierStokes.Unforced.Profile.ChangeOfVariables
public import NavierStokes.Unforced.Profile.FlowMild
public import NavierStokes.Unforced.Profile.OrbitParts

/-!
# A profile gives an orbit of the self-similar flow in every realization

If a profile exists, then in every realization of the Navier–Stokes equations the self-similar flow
has an orbit that is periodic up to an isometry. The main result is `Breakdown.profileOrbit_holds`,
the proposition `ProfileOrbitHolds`: there are a curve `w`, a period `P` and a linear isometry `R`
with `Rlz.F.IsOrbit (Rlz.rot R) w P`. The orbit is `s ↦ Rlz.embed (W s)`, as
`Breakdown.embeddedProfileOrbit_holds` says. `NavierStokes.Unforced.Uniqueness.Space` uses the first
theorem and `NavierStokes.Unforced.Torus.Main` the second.

## Motivation

The first step of the proof: if a profile exists, then in every realization of the
Navier–Stokes equations the self-similar flow has an orbit that is periodic up to an isometry
(`Breakdown.ProfileOrbitHolds`). The transfer theorem then produces a solution that follows
this orbit. This module closes the step by feeding the modules of the folder into each other
(question `unforced`). The chains space, torus, weak and cell reach it.

## The idea

The orbit is `s ↦ embed (W(s))`. The module is an assembly. First the profile in physical
variables is a mild solution: time derivative, momentum equation, pairing with test fields,
weak form, continuity in `L²`, and the bridge `mild_of_weak` of the realization. Then a mild
solution of this form satisfies the Duhamel formula of the self-similar flow. Finally the
embedded profile is continuous in `s`, is not identically zero, and is periodic up to the
isometry, by the rules of the embedding.

## Main results

* **all** `Breakdown.profileOrbit_holds`: for every realization `Rlz` on a Hilbert space, if a
  profile exists (`PeriodicSimilarityProfileExists`), then there are a curve `w`, a period
  `P` and a linear isometry `R` with `Rlz.F.IsOrbit (Rlz.rot R) w P` (`ProfileOrbitHolds`).
  No further hypothesis.
* **all** `Breakdown.embeddedProfileOrbit_holds`: the same with the orbit named: for a
  similarity profile `(W, q)` that satisfies `W(s + P, y) = R W(s, R⁻¹y)` with `P > 0` and is
  not identically zero, the curve `s ↦ Rlz.embed (W s)` is an orbit (`EmbeddedProfileOrbit`).
* **all** `Breakdown.physicalMild_unconditional`: the profile in physical variables is a mild
  solution on `[0, T]` for `0 < T < 1` in every realization (`PhysicalMild`).
* **all** `Breakdown.flowOfMild_unconditional`: a mild solution of the form
  `u(r) = D_{1/(1-r)} w(s₀ - log(1 - r))` gives the Duhamel formula of the self-similar flow
  for `w` (`FlowOfMild`).

## Relations

The module imports the sixteen proof modules of the folder.
`NavierStokes.Unforced.Uniqueness.Space` uses `Breakdown.profileOrbit_holds` for the statement
on `ℝ³`, `NavierStokes.Unforced.Torus.Main` uses `Breakdown.embeddedProfileOrbit_holds` for the
torus, and `NavierStokes.Unforced.Weak.OrbitOfParts` uses
`Breakdown.flowOfMild_unconditional` for weak profiles.

## What stays open

The existence of a profile. The theorems are implications from
`Breakdown.PeriodicSimilarityProfileExists`, or statements about a given similarity profile;
no profile is constructed in the library.
-/

@[expose] public section

noncomputable section

namespace Breakdown

/-- The profile in physical variables is a mild solution on `[0, T]`, `0 < T < 1`, in every
realization. This is `PhysicalMild`, for a similarity profile whose embedding is continuous in `s`.
The proof is `physicalMild_holds` applied to the proofs of its five hypotheses, among them
`physicalL2_holds` applied to `physicalDifference_holds`, and `physicalWeak_holds` applied to
`physicalPairingDeriv_holds`. -/
theorem physicalMild_unconditional : PhysicalMild :=
  physicalMild_holds (decayFieldDilate_holds dilateCalculus_holds) sliceDecay_holds
    (physicalL2_holds (physicalDifference_holds physicalTimeDeriv_holds similarityDerivBound_holds))
    (physicalWeak_holds
      (physicalPairingDeriv_holds physicalTimeDeriv_holds
        (physicalMomentum_holds physicalTimeDeriv_holds dilateCalculus_holds gradientScale_holds)
        similarityDerivBound_holds)
      sumSecondPartialsPairing_holds gradientPairingZero_holds)
    dilateJointContinuous_holds

/-- A mild solution in physical time gives the Duhamel formula of the self-similar flow. This is
`FlowOfMild`, for `u(r) = F.D (1 - r)⁻¹ (w (s₀ - log(1 - r)))`, and the proof is `flowOfMild_holds`
applied to `kernelDilate_holds` and `expChangeOfVariables_holds`. -/
theorem flowOfMild_unconditional : FlowOfMild :=
  flowOfMild_holds kernelDilate_holds expChangeOfVariables_holds

/-- The embedded profile `s ↦ Rlz.embed (W s)` is an orbit of the self-similar flow in every
realization. The hypotheses are that `(W, q)` is a similarity profile, not identically zero, with
`W(s + P, y) = R W(s, R⁻¹y)` and `P > 0`. The proof is `embeddedOrbitOfParts_holds` applied to
`decayFieldSub_holds`, `sliceDecay_holds`, `sliceGradientContinuous_holds`,
`physicalMild_unconditional` and `flowOfMild_unconditional`. -/
theorem embeddedProfileOrbit_holds : EmbeddedProfileOrbit :=
  embeddedOrbitOfParts_holds decayFieldSub_holds sliceDecay_holds sliceGradientContinuous_holds
    physicalMild_unconditional flowOfMild_unconditional

/-- If a profile exists, the self-similar flow has an orbit in every realization. That is,
`PeriodicSimilarityProfileExists` gives a curve `w`, a period `P` and a linear isometry `R` with
`Rlz.F.IsOrbit (Rlz.rot R) w P`. The proof is `orbitOfParts_holds` applied to the same five theorems
as `embeddedProfileOrbit_holds`. -/
theorem profileOrbit_holds : ProfileOrbitHolds :=
  orbitOfParts_holds decayFieldSub_holds sliceDecay_holds sliceGradientContinuous_holds
    physicalMild_unconditional flowOfMild_unconditional

end Breakdown
