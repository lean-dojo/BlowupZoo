/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Weak.StatementsSlice
public import NavierStokes.Unforced.FreqTr.Realization
public import PDE.Analysis.Complex.Definitions

/-!
# The inner product with an embedded test field is a pairing with the velocity

The Hilbert space `X` of the Fourier realization is abstract and a weak profile is a concrete field,
so we need the inner product with an embedded test field in terms of the velocity.
`Breakdown.WeakProfile.pairingVelocity_holds` gives it: for every `x` in `X` with velocity `v` and
every test field `φ`, `⟨x, embedX φ⟩ = ∫ v · (-Δφ)`. Both sides are continuous in `x` and agree on
embedded test fields, which are dense in `X`. `NavierStokes.Unforced.Weak.Main`,
`NavierStokes.Unforced.Cert.HeldWeakEquation` and `NavierStokes.Unforced.FracCert.EmbedWeak` use it.

## Motivation

The Hilbert space `X` of the Fourier realization is abstract; a weak profile is a concrete
field. To translate the weak equations one needs the inner product of an element with an
embedded test field in terms of the velocity. This module gives the formula. It serves the step
from a weak profile to an orbit, for the breakdown on `ℝ³` from a weak profile
(question `unforced`); the certificate and fractional chains use it as well.

## The idea

For an embedded test field `χ` the inner product with the embedding of `φ` is `∫ ∇χ : ∇φ`, which
equals `∫ χ · (-Δφ)` by integration by parts. Both sides of the claimed identity are continuous
in `x`: the right side is the pairing of the velocity, which lies in `L⁶`, with `-Δφ`, which
lies in `L^{6/5}`. The embedded test fields span a dense subspace, so the identity holds on all
of `X`.

## Main results

* **all** `Breakdown.WeakProfile.pairingVelocity_holds`: for every `x` in `X` with velocity `v`
  and every test field `φ`, `⟨x, embed φ⟩ = ∫ v · (-Δφ) dy`. This is the proposition
  `PairingVelocity`.
* **general lemma** `Breakdown.WeakProfile.Internal.PairingVelocity.pairing_eq_lp`: if `-Δφ` lies in
  `L^{6/5}`, the integral `∫ v · (-Δφ)` is the duality pairing between `L⁶` and `L^{6/5}`.

## Relations

Uses the proposition `Breakdown.WeakProfile.PairingVelocity` of
`NavierStokes.Unforced.Weak.StatementsSlice` and the density of test fields in the Fourier
realization (`Breakdown.Freq.testDense_holds`). Used by `NavierStokes.Unforced.Weak.Main`,
`NavierStokes.Unforced.Cert.HeldWeakEquation`,
`NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof`,
`NavierStokes.Unforced.FracCert.EmbedWeak` and three modules `Mild*` of the folder `FracCert`.

## What stays open

Nothing: the identity is proved for every element of `X`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.WeakProfile

open Freq

namespace Internal.PairingVelocity

open Freq.Internal.VelocityInjective

/-- If `-Δφ` lies in `L^{6/5}`, then for every `x` in `X` with velocity `v`, `∫ v · (-Δφ)` is the
duality pairing of `v` in `L⁶` with `-Δφ` in `L^{6/5}`. -/
theorem pairing_eq_lp (φ : Space → Space) (hG : MemLp (negSsp φ) (6 / 5) volume) (x : X) :
    ∫ y, inner ℝ ((velocity x : Space → Space) y) (negSsp φ y) =
      (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).lpPairing (volume : Measure Space) 6 (6 / 5)
        (velocity x) (hG.toLp _) := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hG.coeFn_toLp] with z hz
  rw [hz]
  rfl

end Internal.PairingVelocity

open Internal.PairingVelocity Freq.Internal.VelocityInjective in
/-- For every `x` in `X` with velocity `v` and every test field `φ`,
`⟨x, embedX φ⟩ = ∫ v · (-Δφ) dy`. This is the proposition `PairingVelocity`. -/
theorem pairingVelocity_holds : PairingVelocity := by
  intro x φ hφ
  have hG : MemLp (negSsp φ) (6 / 5) volume :=
    (negSsp_continuous φ hφ).memLp_of_hasCompactSupport (negSsp_hasCompactSupport φ hφ)
  have hspec : VelocitySpec velocity := Freq.velocity_spec velocity_holds
  let P := (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ).lpPairing (volume : Measure Space) 6 (6 / 5)
  have heq : (fun y : X => inner ℝ y (embedX φ)) = fun y => P (velocity y) (hG.toLp _) := by
    apply Continuous.ext_on testDense_holds.2 (by fun_prop)
      ((P.flip (hG.toLp _)).continuous.comp velocity.continuous)
    intro y hy
    obtain ⟨ψ, hψ, rfl⟩ := testSpan_holds y hy
    show inner ℝ (embedX ψ) (embedX φ) = P (velocity (embedX ψ)) (hG.toLp _)
    rw [pairing_test embedMem_holds Breakdown.Freq.fieldOpRealized gradCompatible ψ φ hψ hφ,
      ← pairing_eq_lp φ hG]
    apply integral_congr_ae
    filter_upwards [(hspec ψ hψ) ▸ toLp6_test ψ hψ] with z hz
    rw [hz]
  rw [congrFun heq x, pairing_eq_lp φ hG]

end Breakdown.WeakProfile
