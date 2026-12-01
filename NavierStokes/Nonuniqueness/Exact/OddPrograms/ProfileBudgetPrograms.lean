/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.BudgetPrograms

/-!
# The programs of the frequency budgets of the rows of a profile

## Motivation

The residual table of a stored odd field of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) at a
profile reads ten series of the profile: its values, its weighted derivatives in `β`, its
derivatives in `θ` and the quotient of its swirl by `sin θ`. The radial rule of the ball family
of (4.78) needs how much the coefficients in `β` of each of these rows add up to in each band
of the frequency. Which natural numbers does the kernel compute for it, from the stored rows
of the profile?

## The idea

The construction is that of the fields (`BudgetPrograms.lean`), with the families of the
profile. A series is a list of terms on one family of angular rows. A term is a coefficient
function of `β` (a code: `1`, `cos β` or `-sin β` here), a source (`0` radial, `1` polar, `2`
swirl) and a transform (`0` the value, else the derivative in `β`). The radial and the swirl
source have the modes `sin ((2m+1)β)` of degree `2m + 1`. The polar array of a profile is not
stored: `-2 μ_l` times its column sum is the sum of the radial data against the transposed
modes `3 κ_i + (i+1) κ_(i+1) - i κ_(i-1)`, of degree `2i + 3`. So the polar source reads the
radial rows, with its own degrees and weights.

The stored rows of a profile are near its coefficients, not equal to them: each coefficient is
within one unit of the grid of its slot. So the mass of a data row takes `|slot| + 1` in the
place of `|slot|` (`nearRowMass`). The rest is as for a field: a table of the masses of the
rows for every pair of a source and a family that a series reads (`profilePairs`, with
`massTable`, `massTableCheck`, `tableMass` of `BudgetPrograms.lean`), the mass of a list of
terms in a band (`profileTermListMass`), and the masses of the ten series, which a stored row
is compared with slot by slot (`profileSeriesMassCheck`).

This module has definitions only, so that the kernel checks of the masses import no proof.

## Main results

Definitions only (scope: all numbers; `profileSeries` and `profilePairs` are one list each).

* `profileWeight`, `profileDegree`, `profileData`: the natural weights and the degrees of the
  family of a source of a profile under a transform, and the data rows of a source.
* `profVecTerms`: the terms of the six exact vectors `17` to `22` of a profile.
* `nearRowMass`, `profileMass`, `profilePairs`: the mass of a data row near its entries, of
  the rows of a profile, and the pairs of a source and a family whose masses are stored.
* `profileTermListMass`: the mass of a list of terms in a band, with `8` times the norms of
  the coefficient functions.
* `profileSeries`, `profileSeriesMass`, `profileSeriesMassRow`, `profileSeriesMassCheck`: the
  series of the leaves `13` to `22`, their masses, the packed row of the masses, and the check
  of a stored row.

## Relations

The weights are `InverseResidual.stageWOne`, `stageWOdd`, `stageWPolar`, `stageWPolarDeriv`
(`Exact/InverseResidual/OperatorStageChecks.lean`), those of the kernel checks of the caps of
the profile. `coefDegree`, `coefNorm8`, `massTable`, `massTableCheck`, `tableMass` are the
programs of the fields (`BudgetPrograms.lean`), and `PDE.Analysis.termMass` is the mass of a
term in a band (`BandIndex.lean`). `rowMass` of `BudgetPrograms.lean` is the mass of a row
that holds its entries; `nearRowMass` adds the unit of the grid. The vectors and the families
of the leaves are `profVecExact` (`Exact/InverseResidual/OperatorVecDefs.lean`) and `leafVec`,
`leafFam` (`LeafRows.lean`). What the numbers bound is in `ProfileBudgets.lean`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics PDE.Analysis
open NavierStokes.Nonuniqueness.Exact.InverseResidual (stageWOne stageWOdd stageWPolar
  stageWPolarDeriv)

/-! ### The sources of a profile -/

/-- The natural weights of the family of the data rows of the source `p` of a profile (`0`
radial, `1` polar, `2` swirl) under the transform `t` (`0` the value `sin ((2m+1)β)`, else its
derivative): the weights of the transposed modes for the polar source, `1` and `2m + 1` for
the other sources. -/
def profileWeight (p t : ℕ) : ℕ → ℕ :=
  cond (Nat.beq p 1) (cond (Nat.beq t 0) stageWPolar stageWPolarDeriv)
    (cond (Nat.beq t 0) stageWOne stageWOdd)

/-- The degree of the mode of the data row `m` of the source `p` of a profile: `2m + 3` for
the polar source, whose modes are the transposed ones, `2m + 1` for the other sources. -/
def profileDegree (p m : ℕ) : ℕ :=
  cond (Nat.beq p 1) (Nat.add (Nat.mul 2 m) 3) (Nat.add (Nat.mul 2 m) 1)

/-- The data row `k` of the source `p` of a profile with the radial rows `prad` and the swirl
rows `psw`: a swirl row for `p = 2`, a radial row for every other source. The polar source
reads the radial rows. -/
def profileData (prad psw : ℕ → ℕ) (p k : ℕ) : ℕ := cond (Nat.beq p 2) (psw k) (prad k)

/-! ### The terms of the exact vectors -/

/-- The terms of the exact vector `17 ≤ v < 23` of a profile, each a triple of the code of a
coefficient function, a source and a transform: the values of the three sources (`17, 18, 19`)
and their weighted derivatives `cos β ∂_β - sin β` (`20, 21, 22`). No term for the other
indices. -/
def profVecTerms : ℕ → List (ℕ × ℕ × ℕ)
  | 17 => [(0, 0, 0)]
  | 18 => [(0, 1, 0)]
  | 19 => [(0, 2, 0)]
  | 20 => [(1, 0, 1), (2, 0, 0)]
  | 21 => [(1, 1, 1), (2, 1, 0)]
  | 22 => [(1, 2, 1), (2, 2, 0)]
  | _ => []

/-! ### The masses -/

/-- The mass of a data row `x` of `L` signed slots of width `w` whose entries are known within
one unit of the grid, for the column sizes `colw`: `∑_{l<L} (|slot l| + 1) · colw l`. -/
def nearRowMass (w L x : ℕ) (colw : ℕ → ℕ) : ℕ :=
  natSum L fun l ↦ Nat.mul (Nat.add (slotAbs w l x) 1) (colw l)

/-- The mass of the data row `k` of the source `p` of a profile with `K` columns for the
column sizes `colw f` of the family `f` of angular rows. -/
def profileMass (w K : ℕ) (prad psw : ℕ → ℕ) (colw : ℕ → ℕ → ℕ) (p f k : ℕ) : ℕ :=
  nearRowMass w K (profileData prad psw p k) (colw f)

/-- The pairs of a source and a family of angular rows whose masses a profile stores: the
radial source with the families `0, 1`, the polar source with `2, 3`, the swirl with
`4, 5, 6`. Every series of `profileSeries` reads such pairs only. -/
def profilePairs : List (ℕ × ℕ) := [(0, 0), (0, 1), (1, 2), (1, 3), (2, 4), (2, 5), (2, 6)]

/-- The mass in the band `b` of a list of terms of a profile with `N` radial rows on the
family `f`, with `8` times the norms of the coefficient functions: the sum over the terms of
`coefNorm8` times the mass of the term. No term of a profile reads the code `10`, so the
number that stands for `λ` is `0`. -/
def profileTermListMass (Δ N : ℕ) (mass : ℕ → ℕ → ℕ → ℕ) (T : List (ℕ × ℕ × ℕ))
    (f b : ℕ) : ℕ :=
  List.foldr (fun τ s ↦ Nat.add (Nat.mul (coefNorm8 0 τ.1)
    (termMass Δ N (coefDegree τ.1) (profileDegree τ.2.1) (profileWeight τ.2.1 τ.2.2)
      (mass τ.2.1 f) b)) s) 0 T

/-! ### The series of the leaves -/

/-- The series of the leaves `13` to `22` of the residual table, in their order, each a list
of terms and a family of angular rows of the profile: the values of the three sources on the
families `0, 2, 4`, their weighted derivatives on the same families, their derivatives in `θ`
on the families `1, 3, 5`, and the swirl on the family `6` of the quotients by `sin θ`. -/
def profileSeries : List (List (ℕ × ℕ × ℕ) × ℕ) :=
  [(profVecTerms 17, 0), (profVecTerms 18, 2), (profVecTerms 19, 4), (profVecTerms 20, 0),
    (profVecTerms 21, 2), (profVecTerms 22, 4), (profVecTerms 17, 1), (profVecTerms 18, 3),
    (profVecTerms 19, 5), (profVecTerms 19, 6)]

/-- The mass of the series `s` of `profileSeries` in the band `b`. Zero for `s ≥ 10`. -/
def profileSeriesMass (Δ N : ℕ) (mass : ℕ → ℕ → ℕ → ℕ) (s b : ℕ) : ℕ :=
  profileTermListMass Δ N mass (List.getD profileSeries s ([], 0)).1
    (List.getD profileSeries s ([], 0)).2 b

/-- The masses of the ten series in the bands `b < nb`, side by side in slots of `320` bits:
the slot `nb s + b` holds the mass of the series `s` in the band `b`. -/
def profileSeriesMassRow (Δ nb N : ℕ) (mass : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  packSlots 320 (Nat.mul nb 10) fun i ↦
    profileSeriesMass Δ N mass (Nat.div i nb) (Nat.mod i nb)

/-- The check of a stored row of masses: for every series `s < 10` and band `b < nb` the mass
is at most the slot `nb s + b` of the stored row. -/
def profileSeriesMassCheck (Δ nb N : ℕ) (mass : ℕ → ℕ → ℕ → ℕ) (lit : ℕ) : Bool :=
  natAll 10 fun s ↦ natAll nb fun b ↦
    Nat.ble (profileSeriesMass Δ N mass s b) (slot 320 (Nat.add (Nat.mul nb s) b) lit)

end NavierStokes.Nonuniqueness.Exact.OddPrograms
