/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageEntries
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageModes
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowPrograms
import Mathlib.Tactic.IntervalCases

/-!
# Records of the row programs that hold the same rows of the profile

## Motivation

The row program of the residual of a stored odd field
(`Exact/OddPrograms/RowPrograms.lean`) reads the profile through six first stages, the entries
`17` to `22` of its list of stages. The even family has kernel checks of the stored rows of
the profile, stated for its own record. Which fields of a record do the six stages read, what
do they ask of the words of a node, and where do they sit in the list of stages of the odd
program?

## The idea

A first stage of the profile reads nine fields of a record: the mesh and its words, the
numbers of rows and of columns of the profile, the slot width, the radial and the swirl rows,
and their two shifts. The mesh and its words enter through the words of the modes at a node
alone. The other seven fields are the data of the profile: two records that have them in
common (`SameProfileData`) form their six stages from the same rows, with the same sizes and
shifts, at whatever meshes they have. So a statement about the rows of the profile that does
not name a mesh, such as a kernel check of their weighted sums, holds for both.

Of the words of a node the six stages ask four facts, one for each family of modes of the
profile: the modes `sin ((2m+1)β)`, their derivatives and the two transposed families are near
their words, with the natural weights (`ProfileModesAt`). The node need not be a node of a
mesh: `β` is any angle. At a node of a mesh with sound words the four facts hold
(`profileModesAt_betaNode`).

And the entries `17` to `22` of the list of stages of the odd program are
`OperatorKernel.profStage` of its base record: the same six entries as in the list of the even
program of that record.

## Main results

* `OperatorKernel.SameProfileData` (definition; all pairs of records of the even program): the
  seven equations.
* `ProfileModesAt N₁ N lit a β` (definition; every number of rows `N₁`, every mesh parameter,
  literal, node index and angle): the four records `ModesNear` of the families of the profile.
* `profileModesAt_betaNode` (scope `all`: every mesh `N > 0` with sound words, every node
  index and number of rows): the four records at the angle `betaNode N a`.
* `RowKernel.stageListFrom_getD_eq_base` (scope `all`: all records of the odd program, all
  nodes, all numbers of the mode families): the entries `17` to `22` of the list of stages are
  those of the list of the even program of the base record.

## Relations

`OperatorKernel` with `profStage`, `stageList`
(`Exact/InverseResidual/OperatorRowPrograms.lean`), `OperatorKernel.stageList_eq`
(`Exact/InverseResidual/OperatorStageEntries.lean`); `ModesNear`, `modesNear_sinMode`,
`modesNear_sinModeDeriv`, `modesNear_profTransposed_sinMode`,
`modesNear_profTransposed_sinModeDeriv` (`Exact/InverseResidual/OperatorStageModes.lean`);
`RowKernel.stageListFrom` (`RowPrograms.lean`). Used by
`ExactCert/OddPrograms/ProfileStages.lean`, which proves the statements about the six stages
of the November profile for every record with the seven fields of the record of the even
family, at every node with the four records `ProfileModesAt`.

## What stays open

Nothing here. Which records have the seven fields in common is a statement about the records;
the four records at an angle that is not a node of a mesh are a statement about the words of
that node.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

namespace OperatorKernel

/-! ### Records that hold the same rows of the profile -/

/-- **Two records hold the same rows of the profile.** The seven fields that a first stage of
the profile reads, apart from the mesh and its words, are equal: the numbers `N₁` of rows and
`K` of columns of the profile, the slot width `v`, the radial rows `prad` and the swirl rows
`psw`, and their shifts `rq`, `rs`. Nothing is asked of the meshes `N`, of their literals
`lit` of words, or of the other fields. -/
structure SameProfileData (K₁ K₂ : OperatorKernel) : Prop where
  /-- The numbers of rows of the profile are equal. -/
  N₁ : K₁.N₁ = K₂.N₁
  /-- The numbers of columns of the profile are equal. -/
  K : K₁.K = K₂.K
  /-- The slot widths of the stages of the profile are equal. -/
  v : K₁.v = K₂.v
  /-- The radial rows of the profile are equal. -/
  prad : K₁.prad = K₂.prad
  /-- The swirl rows of the profile are equal. -/
  psw : K₁.psw = K₂.psw
  /-- The shifts of the first stages of the radial rows are equal. -/
  rq : K₁.rq = K₂.rq
  /-- The shifts of the first stages of the swirl rows are equal. -/
  rs : K₁.rs = K₂.rs

end OperatorKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open NavierStokes.SpectralProfile (betaBias betaCoefSin betaCoefDCos)
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)
open NavierStokes.Nonuniqueness.Determinant (betaNode sinMode sinModeDeriv)
open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-! ### The words of a node for the four families of the profile -/

/-- **The four families of modes of a profile with `N₁` rows are near their words at the node
`a`, for the angle `β`.** With the words of the mesh parameter `N` and the literal `lit` read
at the node index `a`: the modes `sin ((2m+1)β)` and their derivatives `(2m+1) cos ((2m+1)β)`
are near the words `betaCoefSin`, `betaCoefDCos` less the bias, and so are the two transposed
families (the polar stages) near the transposed words, each with its natural weight
(`ModesNear`: distance `W_m 2⁻⁶²`, size `W_m`). The angle `β` is any real number; nothing says
that it is a node of the mesh. These four records are all that the six first stages of the
profile ask of a node. -/
structure ProfileModesAt (N₁ N lit a : ℕ) (β : ℝ) : Prop where
  /-- The modes `sin ((2m+1)β)`, weight `1` (the stages `17`, `19`). -/
  value : ModesNear N₁ sinMode β (betaCoefSin N N₁ lit a) (betaBias N₁) stageWOne
  /-- The derivatives `(2m+1) cos ((2m+1)β)`, weight `2m + 1` (the stages `20`, `22`). -/
  deriv : ModesNear N₁ sinModeDeriv β (betaCoefDCos N N₁ lit a) (betaBias N₁) stageWOdd
  /-- The transposed family of the modes, weight `2i + 4` (the stage `18`). -/
  transposed : ModesNear N₁ (profTransposed sinMode) β
    (polTransposed (betaCoefSin N N₁ lit a) (betaBias N₁) N₁) ((2 * N₁ + 4) * betaBias N₁)
    stageWPolar
  /-- The transposed family of the derivatives (the stage `21`). -/
  transposedDeriv : ModesNear N₁ (profTransposed sinModeDeriv) β
    (polTransposed (betaCoefDCos N N₁ lit a) (betaBias N₁) N₁) ((2 * N₁ + 4) * betaBias N₁)
    stageWPolarDeriv

/-- **At a node of a mesh with sound words the four families of the profile are near their
words.** For every mesh `N > 0` whose literal `lit` has sound words, every node index `a`,
also past the mesh size, and every number of rows `N₁`: the record `ProfileModesAt` at the
angle `betaNode N a = a π / (2N)`. The four parts are the statements of the even program for
a mesh node. -/
theorem profileModesAt_betaNode {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit)
    (a N₁ : ℕ) : ProfileModesAt N₁ N lit a (betaNode N a) where
  value := modesNear_sinMode hN hlit a N₁
  deriv := modesNear_sinModeDeriv hN hlit a N₁
  transposed := modesNear_profTransposed_sinMode hN hlit a N₁
  transposedDeriv := modesNear_profTransposed_sinModeDeriv hN hlit a N₁

/-! ### The six stages of the profile in the list of the odd program -/

/-- **The six stages of the profile in the list of the odd program are those of the even
program of its base record.** For every record of the odd program, every node `a` and all
numbers `cE`, `cO` of the two mode families: the entries `17 ≤ s < 23` of
`K.stageListFrom a cE cO` are the entries of `K.base.stageList a`, the six values
`K.base.profStage a src κ`. -/
theorem RowKernel.stageListFrom_getD_eq_base (K : RowKernel) (a : ℕ) (cE cO : ℕ → ℕ → ℕ)
    {s : ℕ} (h17 : 17 ≤ s) (hs : s < 23) :
    (K.stageListFrom a cE cO).getD s 0 = (K.base.stageList a).getD s 0 := by
  rw [RowKernel.stageListFrom, K.base.stageList_eq a]
  interval_cases s <;> simp only [List.getD_cons_succ, List.getD_cons_zero]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
