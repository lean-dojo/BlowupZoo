/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StFree
public import NavierStokes.Unforced.FracCert.StWeak
public import NavierStokes.Unforced.Held.Statements

/-!
# Statements for the fixed point of the steady certificate with held pins

## Motivation

A steady fractional certificate gives a weak rotating profile through a fixed point around the
approximate profile, in which `k` linear functionals of the perturbation, the pins, are held
at zero and the coefficients `κ` of `k` extra forces, the actuators, are unknowns. This module
defines the objects of that argument and states its steps, from the a priori bound to the
weak profile. It serves the step "a certificate gives a weak rotating profile" of the analogue
with fractional dissipation (question `unforced`); the cell chain reaches the module too.

## The idea

At a parameter `p` of the box the full field of a perturbation `(v, G, H)` with weak fractional
power `P` and multipliers `κ` is the linearized operator at the approximate profile:
`drift v + P + 2 symProduct(W, ∇W, v, G) + ∑ κᵢ actuatorᵢ`. A held solution solves
`full field + G u + defect + gradient = 0` with all pins of `G` equal to zero. The steps are:
the a priori bound for linear states; the solvability of the linear problem; existence and
uniqueness of a small held solution at each `p`; continuity in `p` of the adjusted multiplier
`d.multiplier p + κ`; two enclosures of it on the test set; a zero of it; and, at a zero, a
weak rotating profile, which is not zero.

## Main results

The module has definitions only.

* **definition** `Breakdown.SteadyCert.FracCertData.fullField`,
  `Breakdown.SteadyCert.FracCertData.IsLinearState`,
  `Breakdown.SteadyCert.FracCertData.IsHeldSolution`,
  `Breakdown.SteadyCert.FracCertData.heldMultiplier`: the full field; a field of second order
  with a weak fractional power and a drift in `L²`; a held solution; the adjusted multiplier.
* **definition** `Breakdown.SteadyCert.AprioriBoundStatement`,
  `Breakdown.SteadyCert.LinearSolveStatement`: the size of a linear state is bounded by a
  function of the norm of its full field modulo gradients, of its row seminorm and of its
  pins; the linear problem is solvable for every right side in `L²` of the symmetry class and
  all values of the pins.
* **definition** `Breakdown.SteadyCert.HeldExistsStatement`,
  `Breakdown.SteadyCert.HeldUniqueStatement`: at each parameter of the box there is a held
  solution of size at most `d.heldRadius`; two held solutions that are small in energy agree.
* **definition** `Breakdown.SteadyCert.HeldMultiplierContinuousStatement`: there is a function
  `Φ`, continuous on the box, that is the adjusted multiplier of a small held solution at each
  parameter.
* **definition** `Breakdown.SteadyCert.ActiveEnclosureStatement`,
  `Breakdown.SteadyCert.StiffEnclosureStatement`,
  `Breakdown.SteadyCert.TestBoxSubsetStatement`: the enclosures of
  `frameᵀ (adjusted multiplier) - slope · p` on the test set, in the active coordinates and in
  the other ones; the test set lies in the box.
* **definition** `Breakdown.SteadyCert.HeldZeroStatement`,
  `Breakdown.SteadyCert.HeldNonzeroStatement`: at some parameter a small held solution has
  adjusted multiplier zero; the profile plus a small held solution is not zero almost
  everywhere.
* **definition** `Breakdown.SteadyCert.HeldWeakProfileStatement`,
  `Breakdown.SteadyCert.CertificateWeakProfileStatement`: a small held solution with adjusted
  multiplier zero gives a weak rotating profile; so does a certificate.

## Relations

The module uses `NavierStokes.Unforced.FracCert.StFree`, `NavierStokes.Unforced.FracCert.StWeak`
and the test set of `NavierStokes.Unforced.Held.Statements`. The propositions are proved in
`NavierStokes.Unforced.FracCert.AprioriBound`, `NavierStokes.Unforced.FracCert.LinearSolveCore`,
`NavierStokes.Unforced.FracCert.HeldExists`, `NavierStokes.Unforced.FracCert.HeldUnique`,
`NavierStokes.Unforced.FracCert.HeldMultiplierContinuous`,
`NavierStokes.Unforced.FracCert.ActiveEnclosure`, `NavierStokes.Unforced.FracCert.StiffEnclosure`,
`NavierStokes.Unforced.FracCert.CertTestBox`, `NavierStokes.Unforced.FracCert.HeldZero`,
`NavierStokes.Unforced.FracCert.HeldNonzero`, `NavierStokes.Unforced.FracCert.HeldWeakProfile`
and `NavierStokes.Unforced.FracCert.CertificateWeakProfile`.

## What stays open

Nothing is claimed here: the module only defines and states. Every statement is about given
data `d` with `IsFracCert α d`.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace SteadyCert

namespace FracCertData

variable {k N : ℕ} (d : FracCertData k N)

def fullField (α : ℝ) (p : Fin k → ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : Space → Space) (κ : Fin k → ℝ) (y : Space) : Space :=
  d.localField α p v G H κ y + d.splitField P H y

structure IsLinearState (α : ℝ) (p : Fin k → ℝ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : Space → Space) : Prop where
  second : IsSecondOrderField d.order v G H
  power : IsWeakFractionalPower α v P
  drift : MemLp (driftField α (d.rotationRate p) v G) 2 volume

structure IsHeldSolution (α : ℝ) (p : Fin k → ℝ) (u : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (P : Space → Space) (κ : Fin k → ℝ) : Prop where
  state : d.IsLinearState α p u G H P
  equation : ∃ Q : Space → Space, IsGradientField Q ∧
    ∀ᵐ y ∂volume, d.fullField α p u G H P κ y + G y (u y) + d.defect α p y + Q y = 0
  pins : ∀ i, d.pins G i = 0

def heldMultiplier (p : Fin k → ℝ) (κ : Fin k → ℝ) : Fin k → ℝ := fun i => d.multiplier p i + κ i

end FracCertData

def AprioriBoundStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ p ∈ box d.radius, ∀ v G H P, d.IsLinearState α p v G H P → ∀ κ : Fin k → ℝ,
      d.size G H κ ≤ d.boundFn (projectedNorm (d.fullField α p v G H P κ))
        (Real.sqrt (d.rowsModGrad (d.fullField α p v G H P κ) ^ 2 + d.pinWeight * vecNorm (d.pins G) ^ 2)) 0

def LinearSolveStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ p ∈ box d.radius, ∀ F : Space → Space, MemLp F 2 volume → IsClassField d.order F →
    ∀ z : Fin k → ℝ, ∃ v G H P, ∃ κ : Fin k → ℝ, d.IsLinearState α p v G H P ∧
      (∃ Q : Space → Space, IsGradientField Q ∧ ∀ᵐ y ∂volume, d.fullField α p v G H P κ y = F y + Q y) ∧
      ∀ i, d.pins G i = z i

def HeldExistsStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ p ∈ box d.radius, ∃ u G H P, ∃ κ : Fin k → ℝ, d.IsHeldSolution α p u G H P κ ∧
      d.size G H κ ≤ d.heldRadius

def HeldUniqueStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ p ∈ box d.radius, ∀ u G H P κ u' G' H' P' κ', d.IsHeldSolution α p u G H P κ →
      d.IsHeldSolution α p u' G' H' P' κ' →
      (Real.sqrt (d.energy G H) + Real.sqrt (d.energy G' H')) * (d.rowConst * d.productConst) < 1 →
      (∀ᵐ y ∂volume, u y = u' y) ∧ κ = κ'

def HeldMultiplierContinuousStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∃ Φ : (Fin k → ℝ) → Fin k → ℝ, ContinuousOn Φ (box d.radius) ∧ ∀ p ∈ box d.radius,
      ∃ u G H P, d.IsHeldSolution α p u G H P (fun i => Φ p i - d.multiplier p i) ∧
        d.size G H (fun i => Φ p i - d.multiplier p i) ≤ d.heldRadius

def ActiveEnclosureStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ p ∈ d.testBox, ∀ u G H P κ, d.IsHeldSolution α p u G H P κ → d.size G H κ ≤ d.heldRadius →
      ∀ j ∈ d.activeSet, |(d.frameᵀ *ᵥ d.heldMultiplier p κ) j - d.slope j * p j| ≤ |d.slope j| * d.radius j

def StiffEnclosureStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ p ∈ d.testBox, ∀ u G H P κ, d.IsHeldSolution α p u G H P κ → d.size G H κ ≤ d.heldRadius →
      ∑ j ∈ d.activeSetᶜ, ((d.frameᵀ *ᵥ d.heldMultiplier p κ) j - d.slope j * p j) ^ 2 ≤ d.ellipsoidRadius ^ 2

def TestBoxSubsetStatement : Prop :=
  ∀ α : ℝ, ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d → d.testBox ⊆ box d.radius

def HeldZeroStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∃ p ∈ box d.radius, ∃ u G H P, ∃ κ : Fin k → ℝ, d.IsHeldSolution α p u G H P κ ∧
      d.size G H κ ≤ d.heldRadius ∧ d.heldMultiplier p κ = 0

def HeldNonzeroStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ p ∈ box d.radius, ∀ u G H P κ, d.IsHeldSolution α p u G H P κ → d.size G H κ ≤ d.heldRadius →
      ¬ (∀ᵐ y ∂volume, d.profile p y + u y = 0)

def HeldWeakProfileStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ p ∈ box d.radius, ∀ u G H P κ, d.IsHeldSolution α p u G H P κ → d.size G H κ ≤ d.heldRadius →
      d.heldMultiplier p κ = 0 → FracCert.WeakRotatingProfileExists α

def CertificateWeakProfileStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → FracCertificateHypothesis α → FracCert.WeakRotatingProfileExists α

end SteadyCert

end Breakdown
