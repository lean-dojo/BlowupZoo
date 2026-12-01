/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.FreeTransportMild
public import PDE.Analysis.Complex.Definitions

/-!
# The transport identity for the solution of the free problem

One clause of `IsPerturbation` is the weak form of the definition of the transport field `g`.
`Breakdown.Cert.Internal.FreePerturbation.transport_of_reading` derives it from five node
propositions for a reading `(v, G, H)` of `freeInv P f` and a transport part `g`:
`∫ ⟨v, -(1/P) ∂σφ - φ - (y·∇)φ/2⟩ = ∫ ⟨g, φ⟩` for smooth compactly supported `φ`. It combines the
mild formula of `NavierStokes.Unforced.Cert.FreeTransportMild` with
`Breakdown.Cert.Internal.FreePerturbation.integral_inner_transportPart`, an integration by parts in
space. `NavierStokes.Unforced.Cert.FreePerturbation` and `NavierStokes.Unforced.Cert.TimeModulus`
use it.

## Motivation

One clause of `IsPerturbation` is a weak identity: the velocity `v`, tested against the adjoint
of `(1/P) ∂σ + 1/2 + (y·∇)/2`, gives the transport field `g`. For the solution of the free
problem this identity has to be derived from the formula that defines the solution. This module
states the result in the form that the perturbation property needs. It serves the free problem
in the fixed point argument that leads from a certificate, in either form, to a weak profile
(question `unforced`); the chains certificate and cell reach it.

## The idea

Let `(v, G, H)` be a reading of `u = freeInv P f` and `g` a transport part, a representative
of `f + Δv`. The mild formula, tested against a smooth compactly supported field `φ`, gives
`∫ ⟨v, -(1/P) ∂σφ - φ - (y·∇)φ/2⟩ = ∫ ⟨F, φ⟩ - ∫ G : ∇φ`, where `F = g - tr H` has the slices
of `f`. Integration by parts in space at each time turns `∫ G : ∇φ` into `-∫ ⟨tr H, φ⟩`. So
`∫ ⟨g, φ⟩ = ∫ ⟨F, φ⟩ - ∫ G : ∇φ`, and the two identities together are the clause `transport`.

## Main results

* **all** `Breakdown.Cert.Internal.FreePerturbation.transport_of_reading`: for `P > 0`, `f` in
  `HH`, a reading `(v, G, H)` of `freeInv P f`, a transport part `g` and a smooth compactly
  supported field `φ` on `ℝ × ℝ³` (not necessarily divergence free),
  `∫ ⟨v, -(1/P) ∂σφ - φ - (y·∇)φ/2⟩ = ∫ ⟨g, φ⟩`. Hypotheses: `FreeInvHolds`,
  `ProjectionHolds`, `PropagatorBoundHolds`, `GradInvHolds`, `GraphClosedHolds`; the proof uses
  the first, the third and the fourth.
* **all** `Breakdown.Cert.Internal.FreePerturbation.integral_inner_transportPart`: for a
  reading of any `u` and a transport part `g` of `(f, u)`,
  `∫ ⟨g, φ⟩ = ∫ ⟨g - tr H, φ⟩ - ∫ G : ∇φ`.

## Relations

The mild formula is `Breakdown.Cert.Internal.FreePerturbation.mild_transport` of
`NavierStokes.Unforced.Cert.FreeTransportMild`; the transport part and the integration by
parts are in `NavierStokes.Unforced.Cert.FreeTransportReading`.
`Breakdown.Cert.freePerturbationHolds_of` uses the first theorem for the clause `transport`,
and `NavierStokes.Unforced.Cert.TimeModulus` uses it for the modulus of continuity in time.

## What stays open

The propositions are hypotheses here; other modules prove them without any assumption on a
certificate.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.FreePerturbation

/-- For a reading `(v, G, H)` of `u`, a transport part `g` of `(f, u)` and a test vector field `φ`,
`∫ ⟨g, φ⟩ = ∫ ⟨g - tr H, φ⟩ - ∫ G : ∇φ`. Here `φ` is smooth with compact support in `ℝ × ℝ³`
(`IsSpaceTimeTestVector`), the integrals are over `ℝ × ℝ³`, and `g - tr H` is `fullField g H`. -/
theorem integral_inner_transportPart {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hr : IsReadingOf u v G H) {f : HH} {g : ℝ → Space → Space} (hg : IsTransportPart f u g)
    (φ : ℝ → Space → Space) (hφ : IsSpaceTimeTestVector φ) :
    ∫ z : ℝ × Space, inner ℝ (g z.1 z.2) (φ z.1 z.2) =
      (∫ z : ℝ × Space, inner ℝ (fullField g H z.1 z.2) (φ z.1 z.2))
        - ∫ z : ℝ × Space, matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2) := by
  have hF := isPeriodicField_fullField hr hg
  have hφc : Continuous (fun z : ℝ × Space => φ z.1 z.2) := hφ.1.continuous
  have i1 := integrable_inner_of_periodic hF.1 hF.2.1 hF.2.2 hφc hφ.2
  have i2 := integrable_inner_of_periodic (F := fun σ y => secondDerivTrace (H σ y))
    (continuous_secondDerivTrace.comp_aestronglyMeasurable hr.measurable_second)
    (fun σ y => by simp only [hr.periodic_second σ y]) (sumSecondPartials_finite_of_reading hr) hφc hφ.2
  have e0 : (fun z : ℝ × Space => inner ℝ (g z.1 z.2) (φ z.1 z.2)) =
      fun z => inner ℝ (fullField g H z.1 z.2) (φ z.1 z.2)
        + inner ℝ (secondDerivTrace (H z.1 z.2)) (φ z.1 z.2) := by
    funext z
    rw [← inner_add_left]
    simp only [fullField, sub_add_cancel]
  rw [e0, integral_add i1 i2, (integral_matInner_eq hr φ hφ).2, sub_neg_eq_add]

/-- The velocity read off the free solution satisfies the weak transport identity
`∫ ⟨v, -(1/P) ∂σφ - φ - (y·∇)φ/2⟩ = ∫ ⟨g, φ⟩`. Here `(v, G, H)` is a reading of `freeInv P f` with
`P > 0`, `g` is a transport part and `φ` is smooth with compact support on `ℝ × ℝ³`, and of the five
propositions in the hypotheses the proof uses `FreeInvHolds`, `PropagatorBoundHolds` and
`GradInvHolds`. The proof is the mild formula `mild_transport` for the field `fullField g H`,
rewritten with `integral_inner_transportPart`. -/
theorem transport_of_reading (hInv : FreeInvHolds) (_hProj : ProjectionHolds) (hB : PropagatorBoundHolds)
    (hG : GradInvHolds) (_hGr : GraphClosedHolds) {P : ℝ} (hP : 0 < P)
    (f : HH) {v : VelField} {G : GradField} {H : SecondField} (hr : IsReadingOf (freeInv P f) v G H)
    {g : ℝ → Space → Space} (hg : IsTransportPart f (freeInv P f) g) (φ : ℝ → Space → Space)
    (hφ : IsSpaceTimeTestVector φ) :
    ∫ z : ℝ × Space, inner ℝ (v z.1 z.2) (-(1 / P) • deriv (fun s => φ s z.2) z.1 - φ z.1 z.2
      - (1 / 2 : ℝ) • fderiv ℝ (φ z.1) z.2 z.2) = ∫ z : ℝ × Space, inner ℝ (g z.1 z.2) (φ z.1 z.2) := by
  have hF := isPeriodicField_fullField hr hg
  have hFs := fullField_slices hr hg
  have key := mild_transport hInv hB hG hP f hr hF hFs φ hφ
  rw [integral_inner_transportPart hr hg φ hφ]
  exact key

end Internal.FreePerturbation

end Breakdown.Cert
