/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorVecSums

/-!
# The 23 vectors of scalars of a row program, as explicit rows: definitions

## Motivation

The row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) forms, at a
mesh node, 23 vectors of scalars from its 23 first stages (`OperatorKernel.scalarsOf`). To
state anything about a vector one has to name its integer entries, the exact scalars that
they approximate, and the two numbers (summed distance, summed size) that the rules of
`OperatorVecSums.lean` give. What are they, written once for all 23 vectors?

## The idea

Each vector is a first stage, or a rounded combination of first stages with the words of
the node. So its entries are a function of the entries `st s` of the stages (`vecRow`), its
exact values the same combination of the exact stages `X s` with `sin β`, `cos β` and the node
constants (`vecExact` for the fields, `profVecExact` for the profile), and its two numbers
the combination of the numbers `E s`, `Ξ s` of the stages that the rule of its kind gives
(`vecErr`, `vecSize`). The definitions are a list of 23 cases; the theorems about them are in
`OperatorVecSpec.lean`.

## Main results

Definitions only (scope: all records).

* `OperatorKernel.stageWidth`, `vecWidth`, `vecLen`: the slot width of the stage `s` and of
  the vector `v`, and their number of slots.
* `OperatorKernel.vecRow`: the integer entries of the vector `v` from the entries of the
  stages.
* `vecExact`, `profVecExact`: the exact vectors `v < 17` of a field and `17 ≤ v < 23` of the
  profile from the exact stages.
* `vecErr`, `vecSize`: the summed distance and the summed size of the vector `v` from those of
  the stages.

## Relations

`OperatorKernel.scalarsOf`, `stagesOf` (`OperatorRowPrograms.lean`); the rules
`ColsNear.weighted`, `drift`, `driftQuot`, `cosMul`, `negCosMul`, `pressure`, `mulAdd`,
`addMul` (`OperatorVecSums.lean`), whose numbers `vecErr` and `vecSize` repeat; `nodeU`,
`nodeD1`, `nodeD2` (`OperatorLeavesCleared.lean`). The exact vectors are the exact scalars
`H` of the records `SeriesNear` of the 26 leaf theorems with a series (`OperatorLeafNear.lean`,
`OperatorLeafSums.lean`; the leaf `23` has no series) and of the two pressure rows
(`OperatorPressNear.lean`).

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

namespace OperatorKernel

variable (K : OperatorKernel)

/-- The slot width of the first stage `s`: `wt` for the tables (`14 ≤ s ≤ 16`), `v` for the
profile (`17 ≤ s`), `w` for the fields. -/
def stageWidth (s : ℕ) : ℕ :=
  cond (Nat.ble 14 s && Nat.ble s 16) K.wt (cond (Nat.ble 17 s) K.v K.w)

/-- The slot width of the vector `v` of scalars: `wt` for the tables (`12 ≤ v ≤ 14`), `v` for
the profile (`17 ≤ v`), `w` for the fields. -/
def vecWidth (v : ℕ) : ℕ :=
  cond (Nat.ble 12 v && Nat.ble v 14) K.wt (cond (Nat.ble 17 v) K.v K.w)

/-- The number of slots of the stage or of the vector `v`: the columns of the profile for
`17 ≤ v`, the columns of all fields otherwise. -/
def vecLen (v : ℕ) : ℕ := cond (Nat.ble 17 v) K.K K.nF

/-- **The integer entries of the 23 vectors of scalars** at the node `a`, from the entries
`st s` of the 23 first stages: the stages themselves (`0, 1, 2`, `12` to `14`, `16`, `17` to
`19`), the weighted derivatives (`3, 4, 5`, `20, 21, 22`), the drifts (`8`, `10`), the drift
with the term of the quotient, rounded by `63` bits (`6`), a stage, a sum of two stages and
minus a stage, each times `cos β` (`7`, `9`, `11`), and the radial pressure (`15`), each
rounded as the program rounds it. Zero past the 23rd. -/
def vecRow (a : ℕ) (st : ℕ → ℕ → ℤ) (v : ℕ) : ℕ → ℤ :=
  match v with
  | 0 => st 0
  | 1 => st 1
  | 2 => st 2
  | 3 => fun k ↦ (K.cosB a * st 3 k - K.sinB a * st 0 k + 2 ^ (62 - 1)) / 2 ^ 62
  | 4 => fun k ↦ (K.cosB a * st 4 k - K.sinB a * st 1 k + 2 ^ (62 - 1)) / 2 ^ 62
  | 5 => fun k ↦ (K.cosB a * st 5 k - K.sinB a * st 2 k + 2 ^ (62 - 1)) / 2 ^ 62
  | 6 => fun k ↦ (2 * (K.cu a * st 0 k + K.cd1 a * st 3 k + K.cd2 a * st 6 k) +
      K.cosB a * (4 * st 9 k + st 10 k) + 2 ^ (63 - 1)) / 2 ^ 63
  | 7 => fun k ↦ (K.cosB a * st 9 k + 2 ^ (62 - 1)) / 2 ^ 62
  | 8 => fun k ↦ (K.cu a * st 1 k + K.cd1 a * st 4 k + K.cd2 a * st 7 k + 2 ^ (62 - 1)) / 2 ^ 62
  | 9 => fun k ↦ (K.cosB a * (st 10 k + 8 * st 9 k) + 2 ^ (62 - 1)) / 2 ^ 62
  | 10 => fun k ↦ (K.cu a * st 2 k + K.cd1 a * st 5 k + K.cd2 a * st 8 k + 2 ^ (62 - 1)) / 2 ^ 62
  | 11 => fun k ↦ (-(K.cosB a * st 11 k) + 2 ^ (62 - 1)) / 2 ^ 62
  | 12 => st 14
  | 13 => st 15
  | 14 => st 16
  | 15 => fun k ↦ (K.sinB a * st 12 k - K.sinSq a * st 13 k + 2 ^ (62 - 1)) / 2 ^ 62
  | 16 => st 13
  | 17 => st 17
  | 18 => st 18
  | 19 => st 19
  | 20 => fun k ↦ (K.cosB a * st 20 k - K.sinB a * st 17 k + 2 ^ (62 - 1)) / 2 ^ 62
  | 21 => fun k ↦ (K.cosB a * st 21 k - K.sinB a * st 18 k + 2 ^ (62 - 1)) / 2 ^ 62
  | 22 => fun k ↦ (K.cosB a * st 22 k - K.sinB a * st 19 k + 2 ^ (62 - 1)) / 2 ^ 62
  | _ => fun _ ↦ 0

end OperatorKernel

/-- **The exact vectors of scalars of a field**, `v < 17`, from its exact first stages `X s`
at the `L` columns, for the scale `σ` of the field and the values `s`, `c` of the sine and the
cosine of the node. Zero from the 17th on. -/
noncomputable def vecExact {L : ℕ} (σ s c : ℝ) (X : ℕ → Fin L → ℝ) (v : ℕ) : Fin L → ℝ :=
  match v with
  | 0 => X 0
  | 1 => X 1
  | 2 => X 2
  | 3 => fun l ↦ c * X 3 l - s * X 0 l
  | 4 => fun l ↦ c * X 4 l - s * X 1 l
  | 5 => fun l ↦ c * X 5 l - s * X 2 l
  | 6 => fun l ↦ nodeU σ s c * X 0 l + nodeD1 σ s c * X 3 l + nodeD2 s c * X 6 l +
      c / 2 * (4 * X 9 l + X 10 l)
  | 7 => fun l ↦ c * X 9 l
  | 8 => fun l ↦ nodeU σ s c * X 1 l + nodeD1 σ s c * X 4 l + nodeD2 s c * X 7 l
  | 9 => fun l ↦ c * (X 10 l + 8 * X 9 l)
  | 10 => fun l ↦ nodeU σ s c * X 2 l + nodeD1 σ s c * X 5 l + nodeD2 s c * X 8 l
  | 11 => fun l ↦ -(c * X 11 l)
  | 12 => X 14
  | 13 => X 15
  | 14 => X 16
  | 15 => fun l ↦ s * X 12 l - s ^ 2 * X 13 l
  | 16 => X 13
  | _ => fun _ ↦ 0

/-- **The exact vectors of scalars of the profile**, `17 ≤ v < 23`, from its exact first
stages `X s` at the `K` columns, for the values `s`, `c` of the sine and the cosine of the
node. Zero elsewhere. -/
noncomputable def profVecExact {K : ℕ} (s c : ℝ) (X : ℕ → Fin K → ℝ) (v : ℕ) : Fin K → ℝ :=
  match v with
  | 17 => X 17
  | 18 => X 18
  | 19 => X 19
  | 20 => fun l ↦ c * X 20 l - s * X 17 l
  | 21 => fun l ↦ c * X 21 l - s * X 18 l
  | 22 => fun l ↦ c * X 22 l - s * X 19 l
  | _ => fun _ ↦ 0

/-- **The summed distance of the vector `v`** on the grid `2^-m` over `L` columns, from the
summed distances `E s` and sizes `Ξ s` of the first stages: the number that the rule of the
kind of `v` gives (`ColsNear.weighted`, `drift`, `driftQuot` after `mulAdd` for `6`, `cosMul`
(for `9` after `addMul`), `negCosMul`, `pressure`). -/
noncomputable def vecErr (m L : ℕ) (E Ξ : ℕ → ℝ) (v : ℕ) : ℝ :=
  match v with
  | 0 => E 0
  | 1 => E 1
  | 2 => E 2
  | 3 => (Ξ 3 + E 3) / 2 ^ 62 + E 3 + ((Ξ 0 + E 0) / 2 ^ 62 + E 0) + L * (1 / 2 ^ (m + 1))
  | 4 => (Ξ 4 + E 4) / 2 ^ 62 + E 4 + ((Ξ 1 + E 1) / 2 ^ 62 + E 1) + L * (1 / 2 ^ (m + 1))
  | 5 => (Ξ 5 + E 5) / 2 ^ 62 + E 5 + ((Ξ 2 + E 2) / 2 ^ 62 + E 2) + L * (1 / 2 ^ (m + 1))
  | 6 => 497 / 2 ^ 62 * (Ξ 0 + E 0) + 245 * E 0 + (501 / 2 ^ 62 * (Ξ 3 + E 3) + 246 * E 3) +
      (5 / 2 ^ 62 * (Ξ 6 + E 6) + E 6) +
      ((4 * Ξ 9 + Ξ 10 + (4 * E 9 + E 10)) / 2 ^ 62 + (4 * E 9 + E 10)) / 2 +
      L * (1 / 2 ^ (m + 1))
  | 7 => (Ξ 9 + E 9) / 2 ^ 62 + E 9 + L * (1 / 2 ^ (m + 1))
  | 8 => 497 / 2 ^ 62 * (Ξ 1 + E 1) + 245 * E 1 + (501 / 2 ^ 62 * (Ξ 4 + E 4) + 246 * E 4) +
      (5 / 2 ^ 62 * (Ξ 7 + E 7) + E 7) + L * (1 / 2 ^ (m + 1))
  | 9 => (Ξ 10 + 8 * Ξ 9 + (E 10 + 8 * E 9)) / 2 ^ 62 + (E 10 + 8 * E 9) +
      L * (1 / 2 ^ (m + 1))
  | 10 => 497 / 2 ^ 62 * (Ξ 2 + E 2) + 245 * E 2 + (501 / 2 ^ 62 * (Ξ 5 + E 5) + 246 * E 5) +
      (5 / 2 ^ 62 * (Ξ 8 + E 8) + E 8) + L * (1 / 2 ^ (m + 1))
  | 11 => (Ξ 11 + E 11) / 2 ^ 62 + E 11 + L * (1 / 2 ^ (m + 1))
  | 12 => E 14
  | 13 => E 15
  | 14 => E 16
  | 15 => (Ξ 12 + E 12) / 2 ^ 62 + E 12 + (3 / 2 ^ 62 * (Ξ 13 + E 13) + E 13) +
      L * (1 / 2 ^ (m + 1))
  | 16 => E 13
  | 17 => E 17
  | 18 => E 18
  | 19 => E 19
  | 20 => (Ξ 20 + E 20) / 2 ^ 62 + E 20 + ((Ξ 17 + E 17) / 2 ^ 62 + E 17) +
      L * (1 / 2 ^ (m + 1))
  | 21 => (Ξ 21 + E 21) / 2 ^ 62 + E 21 + ((Ξ 18 + E 18) / 2 ^ 62 + E 18) +
      L * (1 / 2 ^ (m + 1))
  | 22 => (Ξ 22 + E 22) / 2 ^ 62 + E 22 + ((Ξ 19 + E 19) / 2 ^ 62 + E 19) +
      L * (1 / 2 ^ (m + 1))
  | _ => 0

/-- **The summed size of the exact vector `v`** from the summed sizes `Ξ s` of the exact
first stages: the triangle inequality with `|sin β|, |cos β| ≤ 1` and the bounds `245`, `246`,
`1` of the node constants. -/
noncomputable def vecSize (Ξ : ℕ → ℝ) (v : ℕ) : ℝ :=
  match v with
  | 0 => Ξ 0
  | 1 => Ξ 1
  | 2 => Ξ 2
  | 3 => Ξ 3 + Ξ 0
  | 4 => Ξ 4 + Ξ 1
  | 5 => Ξ 5 + Ξ 2
  | 6 => 245 * Ξ 0 + 246 * Ξ 3 + Ξ 6 + (4 * Ξ 9 + Ξ 10) / 2
  | 7 => Ξ 9
  | 8 => 245 * Ξ 1 + 246 * Ξ 4 + Ξ 7
  | 9 => Ξ 10 + 8 * Ξ 9
  | 10 => 245 * Ξ 2 + 246 * Ξ 5 + Ξ 8
  | 11 => Ξ 11
  | 12 => Ξ 14
  | 13 => Ξ 15
  | 14 => Ξ 16
  | 15 => Ξ 12 + Ξ 13
  | 16 => Ξ 13
  | 17 => Ξ 17
  | 18 => Ξ 18
  | 19 => Ξ 19
  | 20 => Ξ 20 + Ξ 17
  | 21 => Ξ 21 + Ξ 18
  | 22 => Ξ 22 + Ξ 19
  | _ => 0

end NavierStokes.Nonuniqueness.Exact.InverseResidual
