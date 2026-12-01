/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.DecayStatements

/-!
# The far part of the Newtonian gradient of a double divergence decays like `|y|⁻³`

With the kernel cut off near `y` by the factor `1 - nearCutoff y z`, the Newtonian gradient of a
double divergence `Σ ∂ₐ∂_b f_{ab}` is at most `C A/(1 + ‖y‖)³` in absolute value, for a `C²` tensor
`f` with `‖∇ᵐf(z)‖ ≤ A/(1 + ‖z‖)^{2+m}`, `m ≤ 2`. `Breakdown.FarField.newtonFar_of_identity` proves
this proposition, `NewtonFar`, from `NewtonFarIdentity` and `NewtonFarEstimate`. The identity moves
the two derivatives to the kernel, and the estimate bounds the resulting integral.
`Breakdown.FarField.farFieldDecay_holds` of `NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`
uses it with `f = W ⊗ W`, for the pressure gradient.

## Motivation

The pressure gradient of a profile is, up to the sign, the Newtonian gradient of the source
`Σ ∂ᵢ∂ⱼ (WᵢWⱼ)`. The part of the integral away from the point `y` is estimated after moving
the two derivatives to the kernel. This module composes the identity and the estimate into
the proposition `NewtonFar`. It serves the decay of the far field in the proof that a weak
profile gives a profile, on the way from a cell system to the statement on the torus
(question `unforced`).

## The idea

The far part is `∫ farWeight i y z · Σ ∂ₐ∂_b f_{ab}(z) dz`, where `farWeight` is the component
`i` of the gradient of the Newtonian kernel at `y - z` times one minus the cutoff near `y`.
The identity `NewtonFarIdentity` writes it as `∫ Σ ∂ₐ∂_b farWeight · f_{ab}`. The estimate
`NewtonFarEstimate` bounds that integral by `C A/(1 + |y|)³` when `|f| ≤ A/(1 + |z|)²`. The
bound on `f` is the case `m = 0` of the hypothesis.

## Main results

* **general lemma** `Breakdown.FarField.newtonFar_of_identity`: `NewtonFarIdentity` and
  `NewtonFarEstimate` imply `NewtonFar`: there is `C` such that for every `C²` tensor `f` with
  `‖∇ᵐf(z)‖ ≤ A/(1 + ‖z‖)^{2+m}` for `m ≤ 2`, the far part of the Newtonian gradient of
  `Σ ∂ₐ∂_b f_{ab}` at `y` is integrable and at most `C A/(1 + ‖y‖)³` in absolute value.

The module has no other declaration.

## Relations

The propositions and `Breakdown.FarField.farWeight` are defined in
`NavierStokes.Unforced.CertTorus.DecayStatements`. The hypotheses are proved in
`NavierStokes.Unforced.CertTorus.NewtonFarIdentity` and
`NavierStokes.Unforced.CertTorus.NewtonFarEstimate`. The theorem is used in
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`, as a hypothesis of
`Breakdown.FarField.farFieldDecay_of_parts`.

## What stays open

Nothing: the implication is proved as stated. It does not refer to the equations.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace Breakdown.FarField

/-- `NewtonFarIdentity` and `NewtonFarEstimate` imply `NewtonFar`, the bound of the far part of the
Newtonian gradient of a source `divDivSource f`. `NewtonFar` says: there is `C` such that for every
`C²` tensor `f` with `‖iteratedFDeriv ℝ m f z‖ ≤ A / (1 + ‖z‖) ^ (2 + m)` for `m ≤ 2`, the function
`z ↦ FundSol.kernelGrad (y - z) i * ((1 - nearCutoff y z) * divDivSource f z)` is integrable with
integral at most `C * A / (1 + ‖y‖) ^ 3` in absolute value. `NewtonFarIdentity` moves the two
derivatives of the source onto `farWeight i y`, and `NewtonFarEstimate` bounds the integral that
results. -/
theorem newtonFar_of_identity : NewtonFarIdentity → NewtonFarEstimate → NewtonFar := by
  intro hI hE
  obtain ⟨C, hC⟩ := hE
  refine ⟨C, fun f A hf hb i y => ?_⟩
  have hcont : Continuous f := hf.continuous
  have hb0 : ∀ z, ‖f z‖ ≤ A / (1 + ‖z‖) ^ 2 := by
    intro z
    have h := hb 0 (by norm_num) z
    simpa [norm_iteratedFDeriv_zero] using h
  have heq : (fun z => FundSol.kernelGrad (y - z) i * ((1 - nearCutoff y z) * divDivSource f z)) =
      fun z => farWeight i y z * divDivSource f z := by
    funext z
    unfold farWeight
    ring
  obtain ⟨hint, hid⟩ := hI f A hf hb i y
  rw [heq]
  refine ⟨hint, ?_⟩
  rw [hid]
  exact hC f A hcont hb0 i y

end Breakdown.FarField
