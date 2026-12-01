/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddBall.NodeWords
public import NavierStokes.Nonuniqueness.Exact.OddBall.ModesNearBelow

/-!
# The mode records of the profile at a node of the ball rule

## Motivation

The row programs of `Exact/OddPrograms/` are sound at a node if its words are sound for the
families of the fields (`OddPrograms.WordsSoundAt`) and the four families of modes of the
profile are near their words (`OddPrograms.ProfileModesAt`). At a node `r = 32 u / v` of the
ball rule of the raw residual columns of the odd family of Hou, Wang and Yang
(arXiv:2509.25116v3, (4.78), p. 43) the words are those of the literal `ballWords u v`. The
first hypothesis is `wordsSoundAt_ballWords`. Does the second one hold there too?

## The idea

The literal has words within `2⁻⁶²` of `cos (kβ)`, `sin (kβ)` for every `k < 1404`
(`abs_betaModesOf_ballWords_sub_le`), and the record of a profile of `N₁` rows asks this of the
frequencies up to `2N₁ + 1` only (`profileModesAt_of_forall_le`). So it holds for every
`N₁ ≤ 701`.

## Main results

* `profileModesAt_ballWords` (scope: all nodes with `v > 0`, every number of rows `N₁` with
  `2N₁ + 1 ≤ 1403`): `OddPrograms.ProfileModesAt N₁ 351 (ballWords u v) 1 (ballBeta u v)`. The
  profile of the November data has `N₁ = 700`.

## Relations

`abs_betaModesOf_ballWords_sub_le` (`NodeWords.lean`), `profileModesAt_of_forall_le`
(`ModesNearBelow.lean`), `OddPrograms.ProfileModesAt` (`Exact/OddPrograms/ProfileRowsEq.lean`).
The record is the hypothesis `hm` of `inverseRowKernel_residualRowsNear_of_wordsSoundAt`
(`ExactCert/OddPrograms/InverseRows.lean`) and of its companions for the eigenfunction and the
trial, at `N₁ = November.opKernel.N₁`.

## What stays open

The instance at `November.opKernel.N₁` is not stated here: this module does not import the
record of the November data. `ExactCert/OddBall/GroupSound.lean` uses it
(`two_mul_opKernel_N₁_add_one_le`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open NavierStokes.Nonuniqueness.Determinant (ballBeta)
open NavierStokes.Nonuniqueness.Exact.OddPrograms (ProfileModesAt)

/-- **The four families of modes of a profile are near their words at a node of the ball
rule.** For all nodes `r = 32 u / v` with `v > 0` and every number of rows `N₁` with
`2N₁ + 1 ≤ 1403`: the record `OddPrograms.ProfileModesAt` of the literal `ballWords u v`, read
with the mesh parameter `351` at the node index `1`, at the angle
`ballBeta u v = arctan (16 u / (11 v))`. The literal has sound words for every frequency
`k < 1404`, and the record reads the frequencies up to `2N₁ + 1`. -/
theorem profileModesAt_ballWords {u v : ℕ} (hv : 0 < v) {N₁ : ℕ} (hN₁ : 2 * N₁ + 1 ≤ 1403) :
    ProfileModesAt N₁ 351 (ballWords u v) 1 (ballBeta u v) :=
  profileModesAt_of_forall_le hN₁ fun i k hk ↦
    abs_betaModesOf_ballWords_sub_le hv i (show k < 1404 by omega)

end NavierStokes.Nonuniqueness.Exact.OddBall
