/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.RegularStatements
import PDE.Analysis.Complex.Definitions

/-!
# A mild solution gains one derivative on a short interval

If a mild solution `u` in `X` on `[a, b]` has `‖u t‖ ≤ M` and its derivatives of order at most `k`
at `a` are bounded by `M`, then on `(a, min(b, a + δ)]` they are bounded by `B`, and those of order
`k + 1` by `B (t - a)^{-1/2}`. `Breakdown.FarField.localGainOfPicard_holds` proves this proposition,
`LocalGain`, from `PicardConverges`, `PicardDerivBound` and `DerivClosed`. Here `δ` and `B` depend
on `k` and `M` only, and the bounds pass from the Picard iterates to their limit.
`Breakdown.FarField.smoothFieldOfOrbit_holds` of `NavierStokes.Unforced.CertTorus.SmoothFieldClosed`
uses it.

## Motivation

The regularity of a mild solution in `X` is obtained one derivative at a time. The step is a
local statement: if the derivatives of the solution up to the order `k` are bounded by `M` at
the time `a`, then on `(a, a + δ]` they stay bounded, and the derivatives of the order `k + 1`
exist with norm at most `B (t - a)^{-1/2}`. This is the proposition `LocalGain`. The module
derives it from three other propositions. It serves the regularity of an orbit in the proof
that a weak profile gives a profile, on the way from a cell system to the statement on the
torus (question `unforced`).

## The idea

A mild solution is the limit of its Picard iterates on a short interval whose length depends
on a bound of its norm (`PicardConverges`). The iterates satisfy the two derivative bounds
uniformly in the index of the iteration (`PicardDerivBound`). A limit in `X` of elements whose
derivative exists with a common bound has the derivative with the same bound (`DerivClosed`).
Take the smaller of the two lengths.

## Main results

* **all** `Breakdown.FarField.localGainOfPicard_holds`: the proposition `LocalGainOfPicard`,
  that is `PicardConverges → PicardDerivBound → DerivClosed → LocalGain`. The conclusion: for
  each `k` and `M` there are `δ` in `(0, 1]` and `B` such that for every mild solution `u` on
  `[a, b]` with `‖u t‖ ≤ M` and with all derivatives of `u a` of order at most `k` bounded by
  `M`, at every `t` in `(a, min(b, a + δ)]` the derivatives of `u t` of order at most `k` are
  bounded by `B` and those of order `k + 1` by `B (t - a)^{-1/2}`.

The module has no other declaration.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertTorus.RegularStatements`. The
hypotheses are proved in `NavierStokes.Unforced.CertTorus.PicardConverges`,
`NavierStokes.Unforced.CertTorus.PicardDerivBound` and
`NavierStokes.Unforced.CertTorus.DerivClosed`. The theorem is used in
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed`; its conclusion is a hypothesis of
`Breakdown.FarField.MildSmoothingOfLocalGain`.

## What stays open

Nothing: the implication is proved as stated.
-/

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology

noncomputable section

namespace Breakdown.FarField

/-- If `PicardConverges`, `PicardDerivBound` and `DerivClosed` hold, then `LocalGain` holds, the
local gain of one derivative for mild solutions in `X`. `LocalGain` says: for each `k` and `M` there
are `δ` in `(0, 1]` and `B` such that for every mild solution `u` on `[a, b]` with `‖u t‖ ≤ M`,
whose derivatives of `u a` of order at most `k` exist with norm at most `M`, the derivatives of
`u t` of order at most `k` exist with norm at most `B` at every `t` in `(a, min(b, a + δ)]`. Those
of order `k + 1` exist with norm at most `B (t - a)^(-1/2)`. -/
theorem localGainOfPicard_holds : LocalGainOfPicard := by
  intro hPc hPd hDc k M
  obtain ⟨δ₁, hδ₁, hconv⟩ := hPc M
  obtain ⟨δ₂, B, hδ₂, hδ₂1, hbd⟩ := hPd k M
  refine ⟨min δ₁ δ₂, B, lt_min hδ₁ hδ₂, (min_le_right _ _).trans hδ₂1, ?_⟩
  intro u a b hab hu hM hder t ht
  have hta : a < t := ht.1
  have htb : t ≤ min b (a + min δ₁ δ₂) := ht.2
  have ht1 : t ∈ Icc a (min b (a + δ₁)) :=
    ⟨hta.le, le_min (htb.trans (min_le_left _ _))
      (htb.trans ((min_le_right _ _).trans (add_le_add le_rfl (min_le_left _ _))))⟩
  have ht2 : t ∈ Ioc a (a + δ₂) :=
    ⟨hta, htb.trans ((min_le_right _ _).trans (add_le_add le_rfl (min_le_right _ _)))⟩
  have hlim := hconv u a b hab hu hM t ht1
  have hn := fun n => hbd (u a) a hder n t ht2
  refine ⟨fun m hm α => ?_, fun α => ?_⟩
  · choose ys hys using fun n => (hn n).1 m hm α
    exact hDc m α (u t) (fun n => fixedPointIter (u a) a n t) ys B hlim
      (fun n => (hys n).1) (fun n => (hys n).2)
  · choose ys hys using fun n => (hn n).2 α
    exact hDc (k + 1) α (u t) (fun n => fixedPointIter (u a) a n t) ys _ hlim
      (fun n => (hys n).1) (fun n => (hys n).2)

end Breakdown.FarField
