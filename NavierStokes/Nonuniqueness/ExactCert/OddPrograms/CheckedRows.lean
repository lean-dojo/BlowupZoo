/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.MeshRows
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.RowNumbers
import Mathlib.Tactic.NormNum

/-!
# The rows of the residual at a node with sound words whose check passes

## Motivation

The rules for (4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, p. 43)
read the rows of the residual of a stored odd field at the period nodes `a π / (2N)` of a mesh
`N` and at nodes that are not nodes of a mesh. The instance layer of `MeshRows.lean` gives
them conditionally on the numbers of the error of a row, and `RowNumbers.lean` evaluates these
numbers once, at caps that the three families of the November data share. How far are the
three integers of a node from the rows of the residual, when nothing is assumed but the words
of the node and its kernel check?

## The idea

One call. For a record `meshKernel N lit F r rad sw pr lam gl` and a field whose data, on a
grid `2^-D` with `D ≤ 127`, have caps of the weighted sums that are at most the common caps on
the grid `2^-127`, the distances of the 27 leaves are at most `commonLeafErr`
(`leafErr_le_commonLeafErr`), the sizes of the leaves are `residualLeafSize`, and the error of
each of the three rows is at most `484 · 14 / 10^13` (`err1_velExprOf_commonLeafErr_le`). None
of these numbers depends on the node: the node enters through its words, which have to be
sound at the angle `β` of the node (`WordsSoundAt`) and near the four families of the profile
(`ProfileModesAt`). At a node of a mesh `N > 0` with `WordsSound N lit` both hold. The number
`λ` enters the numbers through its distance from the integer of the record and its size; they
are evaluated for the distance `0` and the bound `1/8`. So the statement is for every integer
`lam` on a grid `2^-gl` that is exactly a number `λ` with `|λ| ≤ 1/8`, and the stored
eigenvalue is its case. The slot width `640` and the cap `2^245` of the record are written
out.

## Main results

* `RowKernel.residualRowsNear_of_rowCheck_of_wordsSoundAt` (scope: every record
  `K = meshKernel N lit F r rad sw pr lam gl` with `CappedRows`, every node index `a` and
  angle `β` with `WordsSoundAt N lit a β (2 * 300 + 3) 1` and `ProfileModesAt`, every field
  `j < F` with its data facts on a grid `2^-D`, `D ≤ 127`, `r + 80 = D + 62`, whose caps moved
  to the grid `2^-127` are at most the common caps, every `lam`, `gl` with
  `LamNear lam gl λ 0 (1/8) g` and `g + 2 ≤ r`, and a passed check `K.rowCheck a`): the three
  integers `K.residualRow a j k` have `ResidualRowsNear` with the slot width `640`, the scale
  `22² · 2^222`, the cap `2^245` and the distance `14 / 10^13` from the Laurent rows of
  `B.rawResidualTrig profile λ` at `β`. A node `a` of a mesh `N > 0` whose literal has sound
  words is the case `β = betaNode N a = a π / (2N)`, with `wordsSoundAt_betaNode` and
  `profileModesAt_betaNode` for the two hypotheses about the node.

## Relations

`RowKernel.residualRowsNear_of_numbers_of_wordsSoundAt`, `base_eq_of_eq_meshKernel`,
`CappedRows`, `LamNear`, `meshKernel` (`MeshRows.lean`, `Records.lean`);
`leafErr_le_commonLeafErr`, `err1_velExprOf_commonLeafErr_le`,
`size_velExprOf_residualLeafSize_le`, `RowKernel.cap_div_le_of_base_eq`,
`entry_bits_lt_of_base_eq`, `nX_mul_two_pow_lt_of_base_eq`, `commonVelocityCap`,
`commonPressureCap` (`RowNumbers.lean`); `ResidualRowsNear` (`Exact/OddPrograms/RowsNear.lean`);
`WordsSoundAt`, `wordsSoundAt_betaNode` (`Exact/OddPrograms/NodeRecords.lean`),
`ProfileModesAt`, `profileModesAt_betaNode` (`Exact/OddPrograms/ProfileRowsEq.lean`);
`FiniteRank.WordsSound` (`Profile/FiniteRank/FactorNodes.lean`). The three families call it in
`EigenRows.lean`, `InverseRows.lean` and `AuxiliaryRows.lean`, with `lamNear_rawEigenvalue` for
the number.

## What stays open

The statements are conditional on the kernel check of the node: no node is checked here. At a
node that is not a node of a mesh the sound words and the four records of the profile are
hypotheses. For a number `λ` that the integer of a record only approximates, the numbers of
the error have to be evaluated again;
`RowKernel.residualRowsNear_of_numbers_of_wordsSoundAt` takes them as hypotheses.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)
open NavierStokes.Nonuniqueness.Determinant (betaNode)
open NavierStokes.Nonuniqueness.Exact.OddFields (FieldRows)

namespace RowKernel

variable {K : RowKernel} {N lit F r : ℕ} {rad sw pr : ℕ → ℕ → ℕ} {lam : ℤ} {gl : ℕ}
  {capV : ℕ → ℕ → ℕ} {capP : ℕ → ℕ} {C Cp : ℕ}

/-- **The rows of the residual of a field of a record `meshKernel` at a node with sound words
whose check passes.** For a node index `a` and an angle `β`, which need not be a node of a
mesh, such that the words of the node are sound at `β` on the frequencies up to `2 · 300 + 3`
(`WordsSoundAt`) and the four families of the profile are near their words at the node
(`ProfileModesAt` with the `700` rows of the profile); a family with `CappedRows`; a stored
odd field `B` of the scale `22` whose coefficients the rows of the field `j < F` hold on the
grid `2^-D`, `D ≤ 127`, `r + 80 = D + 62`; caps `capV c t`, `capP t` that, moved to the grid
`2^-127`, are at most the common caps of the three families; an integer `lam` on the grid
`2^-gl` that is exactly a number `lamR` with `|lamR| ≤ 1/8` (`LamNear` with the distance `0`),
`g + 2 ≤ r`; and a passed kernel check `K.rowCheck a`: the three integers
`K.residualRow a j k`, over the scale `22² · 2^222`, are within `14 / 10^13` of the Laurent
rows on the window `1001` of the tables `B.rawResidualTrig profile lamR k` at `β`, in the sum
of absolute values over the slots, with nonzero entries on the slots of the parities
`residualSlotParity`, in slots of `640` bits, and sums of absolute values at most `2^245`: the
proposition `ResidualRowsNear`, for all degrees `Nβ ≥ 2007`, `Nθ ≥ 1001` of the table. The
distance is the same at every node. -/
theorem residualRowsNear_of_rowCheck_of_wordsSoundAt {Nβ Nθ : ℕ}
    (hK : K = meshKernel N lit F r rad sw pr lam gl) {a : ℕ} {β : ℝ}
    (hnode : WordsSoundAt N lit a β (2 * 300 + 3) 1)
    (hm : ProfileModesAt November.opKernel.N₁ N lit a β) (h₁ : 2007 ≤ Nβ) (h₂ : 1001 ≤ Nθ)
    (hD : CappedRows F r rad sw pr capV capP C Cp)
    {B : Eigenpair.CandidateCoefficients 300 150} (hB : B.scale = 22) {j : ℕ} (hj : j < F)
    {D d dp : ℕ} (hrows : FieldRows B D 224 d (rad j) (sw j))
    (hprows : PressureRows B D 224 dp (pr j)) (he : r + 80 = D + 62) (hD127 : D ≤ 127)
    (hV : ∀ c < 3, ∀ t < 5, capV c t * 2 ^ (127 - D) ≤ commonVelocityCap c t)
    (hP : ∀ t < 2, capP t * 2 ^ (127 - D) ≤ commonPressureCap t) {lamR : ℝ} {g : ℕ}
    (hnum : LamNear lam gl lamR 0 (1 / 8) g) (hgr : g + 2 ≤ r)
    (hcheck : K.rowCheck a = true) :
    ResidualRowsNear Nβ Nθ 640 (22 ^ 2 * 2 ^ 222) (2 ^ 245) (fun k ↦ K.residualRow a j k) B
      November.profile lamR β (14 / 10 ^ 13) := by
  have hKb := base_eq_of_eq_meshKernel hK
  have hW : K.base.W = 640 := congrArg OperatorKernel.W hKb
  have hX : K.base.capX = 2 ^ 245 := congrArg OperatorKernel.capX hKb
  have h := residualRowsNear_of_numbers_of_wordsSoundAt hK hnode hm h₁ h₂ hD hB hj hrows
    hprows he he hnum hgr (leafErr_le_commonLeafErr hD127 hV hP) (cap_div_le_of_base_eq hKb)
    err1_velExprOf_commonLeafErr_le (entry_bits_lt_of_base_eq hKb)
    (nX_mul_two_pow_lt_of_base_eq hKb) size_velExprOf_residualLeafSize_le hcheck
  rw [hW, hX, show (484 * (14 / 10 ^ 13) / 22 ^ 2 : ℝ) = 14 / 10 ^ 13 from by norm_num] at h
  exact h

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
