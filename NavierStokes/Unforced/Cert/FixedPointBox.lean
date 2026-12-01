/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Held.ConvexCompactFixedPoint

/-!
# The fixed point theorem of Brouwer for a box

## Motivation

The first form of a certificate finds the parameter at which the extra forces vanish as a fixed
point of a continuous map of a box into itself. This is the theorem of Brouwer for a box in
`ℝᵏ`. It serves the last step of the fixed point argument from a certificate of the first form
(question `unforced`); the chains certificate, cell and fractional reach it.

## The idea

A box `[a, b]` with `a ≤ b` is nonempty, convex and compact. So the statement is a case of the
theorem for convex compact sets, `Breakdown.Held.convexCompactFixedPoint`, which this repository
takes from PDEAtlas. The package of the authors proved the case of a box first, by a
combinatorial lemma on a grid, in six modules; these are gone.

## Main results

* **general lemma** `Breakdown.exists_fixedPoint_box`: for `a ≤ b` in `ℝᵏ` and a map `f` that is
  continuous on the box `Set.Icc a b` and maps it into itself, there is `x` in the box with
  `f x = x`.

This is the only declaration of the module.

## Relations

The theorem is `Breakdown.Held.convexCompactFixedPoint` of
`NavierStokes.Unforced.Held.ConvexCompactFixedPoint` for the set `Set.Icc a b`. It is used by
`Breakdown.exists_zero_of_inclusion` in `NavierStokes.Unforced.Cert.BoxZero`, which finds the
zero of the multiplier for the first form of a certificate.

## What stays open

Nothing: the theorem is proved in full generality as stated.
-/

@[expose] public section

namespace Breakdown

/-- The fixed point theorem of Brouwer for a box of `ℝᵏ`: the case `K = Set.Icc a b` of
`Breakdown.Held.convexCompactFixedPoint`. -/
theorem exists_fixedPoint_box {k : ℕ} (a b : Fin k → ℝ) (hab : a ≤ b)
    (f : (Fin k → ℝ) → (Fin k → ℝ))
    (hf : ContinuousOn f (Set.Icc a b)) (hmap : Set.MapsTo f (Set.Icc a b) (Set.Icc a b)) :
    ∃ x ∈ Set.Icc a b, f x = x :=
  Held.convexCompactFixedPoint (Set.Icc a b) (convex_Icc a b) isCompact_Icc ⟨a, le_refl a, hab⟩
    f hf hmap

end Breakdown
