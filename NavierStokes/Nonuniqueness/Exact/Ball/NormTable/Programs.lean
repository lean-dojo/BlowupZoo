/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.BasisNorms

/-!
# The programs of a table of squared norms of the ball modes

## Motivation

The diagonal matrix `B` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) holds the
energies of the Bessel fields, each a squared norm times a number that the root gives. Level 8
encloses the squared norms through a root interval of half width `2⁻³²`, which leaves them with
a relative width up to `4.6·10⁻⁶`. Which program gives the same enclosure for a narrower root
interval?

## The idea

The roots are known within `2⁻⁶⁴` of a numerator over `2⁶⁴`. Round the numerator to the grid
`2⁻ᵉ`, enclose the squared norm on the interval of half width `2⁻ᵉ` around it with level 8's
`basisNormEnclosure`, and compare with two stored bounds on the grid `2⁻ᵍ`. The exponents `e`
and `g` are arguments, so one program serves every table.

## Main results

Definitions only, for all modes, exponents and bounds.

* `normCheckAt e g kind l n mlo mhi`: the check of the two bounds `mlo / 2ᵍ`, `mhi / 2ᵍ`.
* `normLoAt`, `normHiAt`: the bounds that the enclosure gives, rounded outward to the grid.
  They are run when a table is elaborated, not by the kernel.

## Relations

`basisNormEnclosure` is level 8's (`Ball/BasisNorms.lean`). Level 8's `massCheck`
(`Ball/CaptureModeChecks.lean`) is `normCheckAt 32 40` (`massCheck_eq_normCheckAt` in
`NormTable/Check.lean`, which also has what a passing check proves). The tables are in
`NavierStokes/Nonuniqueness/ExactCert/BallNorms/`.

## What stays open

Nothing here: these are programs. This module has no proofs, so that the shards of a table do
not depend on a proof.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Ball.NormTable

open PDE.Fluid.Stokes.Ball CAS.Continuum NavierStokes.Nonuniqueness.Ball

/-- The root numerator `n` (over `2 ^ 64`) rounded to the grid `2 ^ (-e)`, for `e ≤ 63`. -/
def roundedRoot (e n : ℕ) : ℕ := (n + 2 ^ (63 - e)) / 2 ^ (64 - e)

/-- The enclosure of the squared norm of the basis function of family `kind` and degree `l` on
the root interval `[(c - 1) / 2 ^ e, (c + 1) / 2 ^ e]`, for `c` the root numerator `n` rounded
to the grid `2 ^ (-e)`. -/
def normEnclosureAt (e : ℕ) (kind : ModeKind) (l n : ℕ) : RationalInterval :=
  basisNormEnclosure kind l (((roundedRoot e n - 1 : ℕ) : ℚ) / 2 ^ e)
    (((roundedRoot e n + 1 : ℕ) : ℚ) / 2 ^ e)

/-- The check of the squared-norm bounds `mlo / 2 ^ g`, `mhi / 2 ^ g` of the basis function of
family `kind` and degree `l` at a root within `2 ^ (-64)` of `n / 2 ^ 64`, through the root
interval of half width `2 ^ (-e)` around `n` rounded to the grid `2 ^ (-e)`. -/
def normCheckAt (e g : ℕ) (kind : ModeKind) (l n mlo mhi : ℕ) : Bool :=
  Nat.ble ((roundedRoot e n - 1) * 2 ^ (64 - e) + 1) n &&
    Nat.ble (n + 1) ((roundedRoot e n + 1) * 2 ^ (64 - e)) && Nat.ble 2 (roundedRoot e n) &&
    decide ((mlo : ℚ) / 2 ^ g ≤ (normEnclosureAt e kind l n).lo) &&
    decide ((normEnclosureAt e kind l n).hi ≤ (mhi : ℚ) / 2 ^ g)

/-- The lower end of the enclosure, rounded down to the grid `2 ^ (-g)`. -/
def normLoAt (e g : ℕ) (kind : ModeKind) (l n : ℕ) : ℕ :=
  ((normEnclosureAt e kind l n).lo * 2 ^ g).floor.toNat

/-- The upper end of the enclosure, rounded up to the grid `2 ^ (-g)`. -/
def normHiAt (e g : ℕ) (kind : ModeKind) (l n : ℕ) : ℕ :=
  ((normEnclosureAt e kind l n).hi * 2 ^ g).ceil.toNat

end NavierStokes.Nonuniqueness.Exact.Ball.NormTable
