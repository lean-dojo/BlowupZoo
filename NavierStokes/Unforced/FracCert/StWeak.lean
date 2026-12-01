/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StProfile
public import PDE.Analysis.Complex.Definitions

/-!
# Weak rotating profiles and the self-similar maps: definitions and statements

## Motivation

The fixed point of the steady certificate produces a profile that is known only as an element
of the space `X` that solves the profile equation against test fields. This module defines
that notion, the weak rotating profile, and the self-similar maps that move it, and states
the theorem that a weak rotating profile gives a rotating profile. It serves the analogue
with fractional dissipation (question `unforced`), at the joint of its two steps; the cell
chain reaches the module too.

## The idea

For a test field `φ` the drift is moved to `φ` by integration by parts, which gives the drift
adjoint `(1 - 2/α) φ - (1/(2α)) (∇φ) y - a ((∇φ)(Jy) - Jφ)`. A weak rotating profile with rate
`a` is a nonzero `U` in `X` with
`∫ ⟨U, driftAdjoint φ⟩ + ∫ ⟨U, (-Δ)^α φ⟩ + trilinear U U φ = 0` for all nice fields `φ`, where
`U` stands for its velocity field. There is no pressure, because nice fields are divergence
free, and the viscosity is one. The map `simOp α a μ` on `X` is the dilation by `1/μ`
composed with the rotation about the axis by the angle `a log μ`; `simAdj α a μ` is its
adjoint on test fields.

## Main results

The module has definitions only.

* **definition** `Breakdown.FracCert.driftAdjoint`: the adjoint of the drift on test fields.
* **definition** `Breakdown.FracCert.IsWeakRotatingProfile`,
  `Breakdown.FracCert.WeakRotatingProfileExists`: the weak profile equation for `U ≠ 0` in `X`
  and a rate `a`; the existence of such a pair.
* **definition** `Breakdown.FracCert.WeakToProfileStatement`: for `1 < α < 5/4`, if a weak
  rotating profile exists, then `RotatingFractionalProfileExists α`.
* **definition** `Breakdown.FracCert.simOp`, `Breakdown.FracCert.simAdj`: the self-similar map
  on `X` and its adjoint on fields,
  `y ↦ μ^{2/α - 1} φ(μ^{1/(2α)} y)` rotated by the angle `-a log μ`.
* **definition** `Breakdown.FracCert.NiceDriftClosedStatement`,
  `Breakdown.FracCert.NiceSimAdjClosedStatement`: the drift adjoint and `simAdj` send nice
  fields to nice fields.
* **definition** `Breakdown.FracCert.SimAdjPairingStatement`: for `α > 1` and `μ > 0`,
  `∫ ⟨velocity (simOp α a μ x), φ⟩ = ∫ ⟨velocity x, simAdj α a μ φ⟩`.
* **definition** `Breakdown.FracCert.SimAdjDerivStatement`: for `t < 1`, the derivative in `τ`
  at `t` of `∫ ⟨velocity x, simAdj α a (1 - τ) ψ⟩` is
  `(1 - t)⁻¹ ∫ ⟨velocity x, driftAdjoint α a (simAdj α a (1 - t) ψ)⟩`.

## Relations

The module imports `NavierStokes.Unforced.Frac.StProfile`, which defines the rotation about
the axis and brings the space `X` with its operators. The propositions are proved in
`NavierStokes.Unforced.FracCert.WeakToProfile`, `NavierStokes.Unforced.FracCert.WeakNiceDrift`,
`NavierStokes.Unforced.FracCert.WeakNiceSim`, `NavierStokes.Unforced.FracCert.WeakSimPair` and
`NavierStokes.Unforced.FracCert.WeakSimDeriv`. `NavierStokes.Unforced.FracCert.StHeld` states
with `WeakRotatingProfileExists` that a certificate gives a weak rotating profile.

## What stays open

Nothing is claimed here: the module only defines and states. The statement
`WeakToProfileStatement` is an implication between two existence statements; it does not say
that the profile is the field of the weak profile.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq

def driftAdjoint (α a : ℝ) (φ : Space → Space) (y : Space) : Space :=
  (1 - 4 * (1 / (2 * α))) • φ y - (1 / (2 * α)) • fderiv ℝ φ y y
    - a • (fderiv ℝ φ y (axialTurn y) - axialTurn (φ y))

def IsWeakRotatingProfile (α a : ℝ) (U : X) : Prop :=
  U ≠ 0 ∧ ∀ φ, IsNiceField φ →
    (∫ y, inner ℝ ((velocity U : Space → Space) y) (driftAdjoint α a φ y)) +
      (∫ y, inner ℝ ((velocity U : Space → Space) y) (fractionalPowerAt α φ y)) +
      trilinear U U φ = 0

def WeakRotatingProfileExists (α : ℝ) : Prop := ∃ (a : ℝ) (U : X), IsWeakRotatingProfile α a U

def WeakToProfileStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → WeakRotatingProfileExists α → RotatingFractionalProfileExists α

def simOp (α a μ : ℝ) : X →L[ℝ] X :=
  (fracDilX α μ⁻¹).comp (rotX (axialRotation (a * Real.log μ))).toContinuousLinearEquiv.toContinuousLinearMap

def simAdj (α a μ : ℝ) (φ : Space → Space) : Space → Space :=
  pushForward (axialRotation (-(a * Real.log μ))) (fun y => μ ^ (4 * (1 / (2 * α)) - 1) • φ (μ ^ (1 / (2 * α)) • y))

def NiceDriftClosedStatement : Prop :=
  ∀ α a : ℝ, 0 < α → ∀ φ, IsNiceField φ → IsNiceField (driftAdjoint α a φ)

def NiceSimAdjClosedStatement : Prop :=
  ∀ α a μ : ℝ, 0 < α → 0 < μ → ∀ φ, IsNiceField φ → IsNiceField (simAdj α a μ φ)

def SimAdjPairingStatement : Prop :=
  ∀ α a μ : ℝ, 1 < α → 0 < μ → ∀ x : X, ∀ φ, IsNiceField φ →
    ∫ y, inner ℝ ((velocity (simOp α a μ x) : Space → Space) y) (φ y) =
      ∫ y, inner ℝ ((velocity x : Space → Space) y) (simAdj α a μ φ y)

def SimAdjDerivStatement : Prop :=
  ∀ α a : ℝ, 1 < α → ∀ x : X, ∀ ψ, IsNiceField ψ → ∀ t : ℝ, t < 1 →
    HasDerivAt (fun τ => ∫ y, inner ℝ ((velocity x : Space → Space) y) (simAdj α a (1 - τ) ψ y))
      (∫ y, inner ℝ ((velocity x : Space → Space) y)
        ((1 - t)⁻¹ • driftAdjoint α a (simAdj α a (1 - t) ψ) y)) t

end Breakdown.FracCert
