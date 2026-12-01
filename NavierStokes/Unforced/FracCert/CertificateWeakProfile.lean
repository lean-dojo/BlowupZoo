/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StHeld

/-!
# From a steady fractional certificate to a weak rotating profile: the last composition

## Motivation

The analogue with fractional dissipation takes a steady certificate as its hypothesis and
needs a weak rotating profile, a nonzero weak solution of the steady equations in a rotating
frame. The argument has two halves: a held solution whose multiplier vanishes exists, and
such a held solution gives a weak profile. This module composes the two halves. It serves
the analogue with fractional dissipation, in the step from a steady certificate to a weak
rotating profile (question `unforced`).

## The idea

A certificate is data `d` with `IsFracCert α d`. The first statement gives a parameter `p`
of the box and a held solution `(u, G, H, P, κ)` at `p` whose size is at most `heldRadius`
and whose held multiplier is zero. The second statement says that a held solution with these
properties yields a weak rotating profile. The theorem applies the second statement to the
solution that the first one provides.

## Main results

* **all** `Breakdown.SteadyCert.certificateWeakProfile`: if `HeldZeroStatement` and
  `HeldWeakProfileStatement` hold, then `CertificateWeakProfileStatement` holds: for every
  `α` with `1 < α < 5/4`, `FracCertificateHypothesis α` implies
  `FracCert.WeakRotatingProfileExists α`.

## Relations

The three statements are defined in `NavierStokes.Unforced.FracCert.StHeld`,
`Breakdown.SteadyCert.FracCertificateHypothesis` in `NavierStokes.Unforced.FracCert.Defs`
and `Breakdown.FracCert.WeakRotatingProfileExists` in
`NavierStokes.Unforced.FracCert.StWeak`. The hypotheses are proved by
`Breakdown.SteadyCert.heldZero` and `Breakdown.SteadyCert.heldWeakProfile`, from further
statements. The theorem is used by
`Breakdown.SteadyCert.ChainInternal.certificateWeakProfile_holds` in
`NavierStokes.Unforced.FracCert.Main`, and then by
`Breakdown.SteadyCert.fracCertificate_profile_chain` and
`Breakdown.SteadyCert.fracCertificate_profile_proved`.

## What stays open

The hypothesis `FracCertificateHypothesis α`, the existence of a steady certificate, has no
known instance in the library. The theorem is an implication between statements; its two
hypotheses are proved in other modules.
-/

@[expose] public section

namespace Breakdown

namespace SteadyCert

theorem certificateWeakProfile (h1 : HeldZeroStatement) (h2 : HeldWeakProfileStatement) :
    CertificateWeakProfileStatement := by
  intro α hα1 hα2 hcert
  obtain ⟨k, N, d, hd⟩ := hcert
  obtain ⟨p, hp, u, G, H, P, κ, hheld, hsize, hzero⟩ := h1 α hα1 hα2 d hd
  exact h2 α hα1 hα2 d hd p hp u G H P κ hheld hsize hzero

end SteadyCert

end Breakdown
