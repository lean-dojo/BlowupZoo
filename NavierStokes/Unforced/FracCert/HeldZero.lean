/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StHeld
public import NavierStokes.Unforced.Held.Exports
import PDE.Analysis.LinearAlgebra.Matrix

/-!
# A parameter at which the multipliers of the held solution vanish

## Motivation

A held solution solves the profile equation with an extra force, the sum of the actuators with
the coefficients `d.multiplier p + κ`. A weak profile needs this force to vanish. This module
finds a parameter `p` at which it does. It serves the step "a certificate gives a weak rotating
profile" of the analogue with fractional dissipation (question `unforced`).

## The idea

For each parameter `p` of the box there is a held solution, and its adjusted multiplier
`Φ(p) = d.multiplier p + κ(p)` depends continuously on `p` (first hypothesis). On the test set
of the certificate, a box in the active coordinates and an ellipsoid in the other ones, two
enclosures say that `Uᵀ Φ(p) - s p` stays in the scaled box and in the ball, where `U` is the
frame matrix and `s` the slopes (second and third hypothesis). The abstract statement
`Breakdown.Held.testSetZero`, a consequence of a fixed point theorem on a convex compact set,
then gives a zero of `Φ` in the test set. It needs `U` to be invertible. This follows from the
condition `| |U z|² - |z|² | ≤ δ |z|²` with `δ < 1` of a certificate: `U z = 0` forces `z = 0`.

## Main results

* **all** `Breakdown.SteadyCert.heldZero`: assume `HeldMultiplierContinuousStatement`,
  `ActiveEnclosureStatement`, `StiffEnclosureStatement` and `TestBoxSubsetStatement`. Then for
  `1 < α < 5/4` and data `d` with `IsFracCert α d` there are a parameter `p` of the box and a
  held solution at `p`, of size at most `d.heldRadius`, with `d.heldMultiplier p κ = 0`
  (`HeldZeroStatement`).

## Relations

The propositions are defined in `NavierStokes.Unforced.FracCert.StHeld`. The module uses
`Breakdown.Held.testSetZero` of `NavierStokes.Unforced.Held.Exports`.
`NavierStokes.Unforced.FracCert.Main` supplies the four hypotheses
(`Breakdown.SteadyCert.heldMultiplierContinuous`, `Breakdown.SteadyCert.activeEnclosure`,
`Breakdown.SteadyCert.stiffEnclosure`, `Breakdown.SteadyCert.testBoxSubset`) and passes the
result to `Breakdown.SteadyCert.certificateWeakProfile`.

The module uses the shared lemmas `PDE.Analysis.isUnit_det_of_sum_sq_mulVec_le` of
`PDE.Analysis.LinearAlgebra.Matrix`.

## What stays open

The four hypotheses are propositions that other modules prove. The theorem is for given data
`d` with `IsFracCert α d`; that such data exist is not proved.
-/

open PDE.Analysis

@[expose] public section

open Matrix

noncomputable section

namespace Breakdown

namespace SteadyCert

theorem heldZero (h1 : HeldMultiplierContinuousStatement) (h2 : ActiveEnclosureStatement)
    (h3 : StiffEnclosureStatement) (h4 : TestBoxSubsetStatement) : HeldZeroStatement := by
  intro α hα1 hα2 k N d hd
  obtain ⟨Φ, hΦc, hΦ⟩ := h1 α hα1 hα2 d hd
  have hsub : d.testBox ⊆ box d.radius := h4 α d hd
  have hm : ∀ p, d.heldMultiplier p (fun i => Φ p i - d.multiplier p i) = Φ p := by
    intro p
    funext i
    simp [FracCertData.heldMultiplier]
  obtain ⟨p, hp, hp0⟩ := Held.testSetZero d.activeSet d.radius d.slope d.ellipsoidRadius d.frame Φ
    (fun j _ => hd.radius_nonneg j) hd.ellipsoidRadius_nonneg hd.slope_ne_zero
    (isUnit_det_of_sum_sq_mulVec_le d.frame d.frameDefect hd.frame_near hd.frameDefect_lt)
    (hΦc.mono hsub)
    (fun p hp j hj => by
      obtain ⟨u, G, H, P, hs, hsz⟩ := hΦ p (hsub hp)
      have := h2 α hα1 hα2 d hd p hp u G H P _ hs hsz j hj
      rwa [hm] at this)
    (fun p hp => by
      obtain ⟨u, G, H, P, hs, hsz⟩ := hΦ p (hsub hp)
      have := h3 α hα1 hα2 d hd p hp u G H P _ hs hsz
      rwa [hm] at this)
  obtain ⟨u, G, H, P, hs, hsz⟩ := hΦ p (hsub hp)
  exact ⟨p, hsub hp, u, G, H, P, _, hs, hsz, by rw [hm, hp0]⟩

end SteadyCert

end Breakdown
