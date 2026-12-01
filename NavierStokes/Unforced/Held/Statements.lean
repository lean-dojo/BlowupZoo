/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib

/-!
# Three abstract statements for the zero of the multipliers of an extended certificate

The test set `Breakdown.Held.testSet` is a box `|pⱼ| ≤ radⱼ` in the coordinates of `Ja` and an
ellipsoid `∑ (sⱼ pⱼ)² ≤ εs²` in the others. `Breakdown.Held.TestSetZeroStatement` says that a
continuous `Φ` on it has a zero there if, with `U` invertible, `xⱼ = (Uᵀ Φ(p))ⱼ - sⱼ pⱼ` has
`|xⱼ| ≤ |sⱼ| radⱼ` on `Ja` and `∑ xⱼ² ≤ εs²` off `Ja`. Brouwer's fixed point theorem and an estimate
with an approximate adjoint vector are stated too. The folder proves all three, and
`NavierStokes.Unforced.Cert.ExtendedAssembly` takes two as hypotheses.

## Motivation

The fixed point argument of an extended certificate works with an equation that has `k`
auxiliary forces, and then needs a parameter at which their multipliers vanish. It uses three
facts that do not mention the equations. This module states them, so that the modules of
`Cert` can take them as hypotheses. It serves the extended certificate (step 5 of the chain,
from a certificate to a weak profile; question `unforced`). The chains certificate, cell and
fractional reach the module.

## The idea

The test set is a subset of `ℝᵏ`: a box `|pⱼ| ≤ radⱼ` in the coordinates of a set `Ja` and an
ellipsoid `∑ (sⱼ pⱼ)² ≤ εs²` in the other coordinates. The first statement says that a
continuous map `Φ` on the test set has a zero there, if `Uᵀ Φ(p) - s p` is enclosed in the
same box and ellipsoid, for an invertible matrix `U`. The second is the fixed point theorem
of Brouwer for convex compact sets, from which the first follows. The third is an estimate in
an inner product space: pairing an equation `L u + ∑ κⱼ bⱼ + Q u = -R` with an approximate
adjoint vector `ζ` bounds a linear combination of the numbers `κⱼ`.

## Main results

The module has definitions only.

* **definition** `Breakdown.Held.testSet`: the set of `p` in `ℝᵏ` with `|pⱼ| ≤ radⱼ` for `j`
  in `Ja` and `∑_{j not in Ja} (sⱼ pⱼ)² ≤ εs²`.
* **definition** `Breakdown.Held.TestSetZeroStatement`: the statement on the zero of `Φ`
  described above.
* **definition** `Breakdown.Held.ConvexCompactFixedPointStatement`: every continuous map of a
  nonempty convex compact subset of `ℝᵏ` into itself has a fixed point.
* **definition** `Breakdown.Held.AdjointEnclosureStatement`: the estimate
  `|∑ⱼ u₀ⱼ κⱼ + ⟨R, ζ⟩ + ∑ⱼ cⱼ pinⱼ(u)| ≤ l r² + r (δ² + ∑ⱼ (⟨bⱼ, ζ⟩ - u₀ⱼ)² / μ²)^(1/2)`
  under the hypotheses listed in `NavierStokes.Unforced.Held.AdjointEnclosure`.

## Relations

The module imports Mathlib only. `NavierStokes.Unforced.Held.TestSetZero`,
`NavierStokes.Unforced.Held.ConvexCompactFixedPoint` and
`NavierStokes.Unforced.Held.AdjointEnclosure` prove the statements.
`NavierStokes.Unforced.Cert.ExtendedExistsZeroHeld`,
`NavierStokes.Unforced.Cert.ExtendedAdjointEnclosure` and
`NavierStokes.Unforced.Cert.ExtendedAssembly` take them as hypotheses, and
`NavierStokes.Unforced.FracCert.Defs` uses the test set.

## What stays open

Nothing is claimed here: the module only states. The three statements are proved in the
folder without hypotheses.
-/

@[expose] public section

open Matrix

noncomputable section

namespace Breakdown.Held

/-- The set of `p` in `ℝᵏ` with `|pⱼ| ≤ radⱼ` for `j` in `Ja` and `∑_{j not in Ja} (sⱼ pⱼ)² ≤ εs²`.
-/
def testSet {k : ℕ} (Ja : Finset (Fin k)) (rad s : Fin k → ℝ) (εs : ℝ) : Set (Fin k → ℝ) :=
  {p | (∀ j ∈ Ja, |p j| ≤ rad j) ∧ ∑ j ∈ Jaᶜ, (s j * p j) ^ 2 ≤ εs ^ 2}

/-- The proposition that a continuous `Φ` on `testSet Ja rad s εs` has a zero there if
`xⱼ = (Uᵀ Φ(p))ⱼ - sⱼ pⱼ` stays in the same box and ellipsoid. That is, `|xⱼ| ≤ |sⱼ| radⱼ` for `j`
in `Ja` and `∑ xⱼ² ≤ εs²` over `j` not in `Ja`, for every `p` of the set. It assumes that `U` is
invertible, `radⱼ ≥ 0` on `Ja`, `εs ≥ 0` and `sⱼ ≠ 0` for all `j`. -/
def TestSetZeroStatement : Prop :=
  ∀ {k : ℕ} (Ja : Finset (Fin k)) (rad s : Fin k → ℝ) (εs : ℝ) (U : Matrix (Fin k) (Fin k) ℝ)
    (Φ : (Fin k → ℝ) → Fin k → ℝ),
    (∀ j ∈ Ja, 0 ≤ rad j) → 0 ≤ εs → (∀ j, s j ≠ 0) → IsUnit U.det →
    ContinuousOn Φ (testSet Ja rad s εs) →
    (∀ p ∈ testSet Ja rad s εs, ∀ j ∈ Ja, |(Uᵀ *ᵥ Φ p) j - s j * p j| ≤ |s j| * rad j) →
    (∀ p ∈ testSet Ja rad s εs, ∑ j ∈ Jaᶜ, ((Uᵀ *ᵥ Φ p) j - s j * p j) ^ 2 ≤ εs ^ 2) →
    ∃ p ∈ testSet Ja rad s εs, Φ p = 0

/-- The proposition that every continuous map of a nonempty convex compact subset of `ℝᵏ` into
itself has a fixed point. -/
def ConvexCompactFixedPointStatement : Prop :=
  ∀ {k : ℕ} (K : Set (Fin k → ℝ)), Convex ℝ K → IsCompact K → K.Nonempty →
    ∀ f : (Fin k → ℝ) → Fin k → ℝ, ContinuousOn f K → Set.MapsTo f K K → ∃ x ∈ K, f x = x

/-- The proposition that pairing an equation `L u + ∑ⱼ κⱼ bⱼ + Q u = -R` with an approximate adjoint
vector `ζ` bounds a combination of the `κⱼ`. The bound is `|∑ⱼ u₀ⱼ κⱼ + ⟨R, ζ⟩ + ∑ⱼ cⱼ pinⱼ(u)| ≤ l
r² + r (δ² + ∑ⱼ (⟨bⱼ, ζ⟩ - u₀ⱼ)² / μ²)^(1/2)`. It assumes `E ≥ 0`, `μ > 0`, `δ ≥ 0`, `l ≥ 0`,
`|⟨L v, ζ⟩ - ∑ⱼ cⱼ pinⱼ(v)| ≤ δ √(E v)` for all `v`, `|⟨Q u, ζ⟩| ≤ l E(u)` and
`√(E(u) + μ² ∑ⱼ κⱼ²) ≤ r`. -/
def AdjointEnclosureStatement : Prop :=
  ∀ {Y V : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (E : V → ℝ) (L : V →ₗ[ℝ] Y) (Q : V → Y) (b : Fin k → Y) (pin : V →ₗ[ℝ] Fin k → ℝ)
    (ζ : Y) (c : Fin k → ℝ) (u₀ : Fin k → ℝ) (δ l μ r : ℝ),
    (∀ v, 0 ≤ E v) → 0 < μ → 0 ≤ δ → 0 ≤ l →
    (∀ v, |inner ℝ (L v) ζ - ∑ j, c j * pin v j| ≤ δ * Real.sqrt (E v)) →
    ∀ (u : V) (κ : Fin k → ℝ) (R : Y), |inner ℝ (Q u) ζ| ≤ l * E u →
    L u + ∑ j, κ j • b j + Q u = -R →
    Real.sqrt (E u + μ ^ 2 * ∑ j, κ j ^ 2) ≤ r →
    |∑ j, u₀ j * κ j + inner ℝ R ζ + ∑ j, c j * pin u j| ≤
      l * r ^ 2 + r * Real.sqrt (δ ^ 2 + (∑ j, (inner ℝ (b j) ζ - u₀ j) ^ 2) / μ ^ 2)

end Breakdown.Held
