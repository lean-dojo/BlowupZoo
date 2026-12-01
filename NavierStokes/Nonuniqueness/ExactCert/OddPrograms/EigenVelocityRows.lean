/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.EigenRows
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The rows of the weighted velocity of the November eigenfunction at the nodes of a mesh

## Motivation

The rule for the pairings of (4.87) pairs, at each period node `a π / (2N)` of a mesh `N`,
the rows of the residual of a stored odd field with the rows of the weighted velocity of the
stored eigenfunction (Hou, Wang and Yang, arXiv:2509.25116v3, Section 4.5, p. 43). Are the
three integers that the program forms for the weighted velocity near the Laurent rows of the
weighted velocity tables of the eigenfunction, and how near?

## The idea

`RowKernel.weightedVelocityRowsNear_of_wordsSoundAt` (`MeshRows.lean`) gives the proposition
`VelocityRowsNear` for a field of a record at a node with sound words from the record
`CappedRows` of its data rows, the data facts of the field, a bound of the distance and the
check of the node. For the eigenfunction the first two are `eigenCappedRows`
(`EigenRows.lean`) and `eigenFieldRows` (`DataSound.lean`). The distance is a rational number
made of the caps of the weighted sums of the data: at most `2^-51`. Neither the mesh nor the
integer that stands for `λ` enters it.

## Main results

* `eigenVelocityErr_le` (one example, the three components): the distance
  `weightedVelocityErr` at the caps of the eigenfunction is at most `1 / 2^51`.
* `eigenRowKernel_weightedVelocityRowsNear_of_wordsSoundAt` (scope: every mesh parameter,
  literal, node index `a` and angle `β` with `WordsSoundAt N lit a β (2 * 300 + 3) 1`, every
  record `eigenRowKernel N lit lam gl`, a passed check `weightedVelocityCheck a 0`): the three
  rows are within `2^-51` of the Laurent rows on the window `300` of
  `rawEigenfunction.weightedVelocityTrig` at `β`, over the scale `2^80`, with the slot
  parities `velocitySlotParity` and the cap of the record: the proposition
  `VelocityRowsNear`. The angle need not be a node of a mesh.
* `eigenRowKernel_weightedVelocityRowsNear` (scope: every mesh `N > 0` with sound words, every
  node index `a` whose check passes): the case `β = betaNode N a = a π / (2N)`.
* `eigenRowKernel_trigTableLiteral2008_weightedVelocityRowsNear` (scope: the mesh `2008`): the
  case of that mesh.

## Relations

`RowKernel.weightedVelocityRowsNear_of_wordsSoundAt` (`MeshRows.lean`), which is
`RowKernel.weightedVelocityRowsNear` (`Exact/OddPrograms/VelocityRowSound.lean`) at a record
`meshKernel` and a node with sound words; `WordsSoundAt`, `wordsSoundAt_betaNode`
(`Exact/OddPrograms/NodeRecords.lean`); `weightedVelocityErr`, `velocitySlotParity`
(`VelocityRowSound.lean`); `eigenRowKernel` (`Records.lean`),
`eigenCappedRows` (`EigenRows.lean`), `eigenFieldRows` (`DataSound.lean`), `eigenVelocityCap`
(`EigenDataCaps.lean`), `oddLamScale` (`AngularNear.lean`); `VelocityRowsNear`
(`Exact/OddPrograms/RowsNear.lean`); `EigenResidual.wordsSound_trigTableLiteral2008`
(`MeshWords2008.lean`).

## What stays open

The kernel check of the node is a hypothesis: no node is checked in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)
open NavierStokes.Nonuniqueness.Determinant (betaNode)

/-- **The distance of a row of the weighted velocity of the eigenfunction** is at most
`1 / 2^51`, for the three components: `weightedVelocityErr` at the caps `eigenVelocityCap c 4`
of the weighted sums of the data over the grids of the eigenfunction, with the row sums
`oddLamScale` and the distance `2^-81` of the stored angular rows. -/
theorem eigenVelocityErr_le : ∀ c < 3,
    weightedVelocityErr 80 150 80
        ((eigenVelocityCap c 4 : ℝ) / 2 ^ (127 + 62) + (150 : ℕ) / 2 ^ (80 + 1))
        ((eigenVelocityCap c 4 : ℝ) / 2 ^ 127) (oddLamScale (velocityFamily c)) (1 / 2 ^ 81) ≤
      1 / 2 ^ 51 := by
  intro c hc
  interval_cases c
  · rw [show eigenVelocityCap 0 4 = 36 * 2 ^ 125 from rfl,
      show oddLamScale (velocityFamily 0) = 2 from by decide]
    simp only [weightedVelocityErr, seriesBound]
    norm_num
  · rw [show eigenVelocityCap 1 4 = 52 * 2 ^ 131 from rfl,
      show oddLamScale (velocityFamily 1) = 1 from by decide]
    simp only [weightedVelocityErr, seriesBound]
    norm_num
  · rw [show eigenVelocityCap 2 4 = 58 * 2 ^ 117 from rfl,
      show oddLamScale (velocityFamily 2) = 1 from by decide]
    simp only [weightedVelocityErr, seriesBound]
    norm_num

/-- **The rows of the weighted velocity of the eigenfunction at a node with sound words.** For
every mesh parameter `N`, literal `lit`, node index `a` and angle `β`, which need not be a
node of a mesh, such that the words of the node are sound at `β` on the frequencies up to
`2 · 300 + 3` (`WordsSoundAt`), every integer `lam` on a grid `2^-gl`, and a passed check
`(eigenRowKernel N lit lam gl).weightedVelocityCheck a 0`: the three integers
`weightedVelocityRow a 0 k` of the record, over `2^80`, are within `1 / 2^51` of the Laurent
rows on the window `300` of the weighted velocity tables
`rawEigenfunction.weightedVelocityTrig k` at `β`, in the sum of absolute values over the `601`
slots, with nonzero entries on the slots of the parities `velocitySlotParity` and sums of
absolute values at most the cap `2^92` of the record. The statement asks nothing of the
integer `lam` and nothing of the profile, and the distance is the same at every node. -/
theorem eigenRowKernel_weightedVelocityRowsNear_of_wordsSoundAt {N lit a : ℕ} {β : ℝ}
    (hnode : WordsSoundAt N lit a β (2 * 300 + 3) 1) {lam : ℤ} {gl : ℕ}
    (hcheck : (eigenRowKernel N lit lam gl).weightedVelocityCheck a 0 = true) :
    VelocityRowsNear (eigenRowKernel N lit lam gl).base.W
      (2 * (eigenRowKernel N lit lam gl).base.L) (2 ^ 80) velocitySlotParity
      (eigenRowKernel N lit lam gl).base.capY
      (fun k ↦ (eigenRowKernel N lit lam gl).weightedVelocityRow a 0 k)
      (fun k ↦ November.rawEigenfunction.weightedVelocityTrig k) β (1 / 2 ^ 51) :=
  RowKernel.weightedVelocityRowsNear_of_wordsSoundAt (K := eigenRowKernel N lit lam gl) rfl
    hnode eigenCappedRows (j := 0) (by norm_num) eigenFieldRows rfl hcheck eigenVelocityErr_le

/-- **The rows of the weighted velocity of the eigenfunction at a node of a mesh with sound
words.** For every mesh `N > 0` whose literal `lit` has sound words, every integer `lam` on a
grid `2^-gl` and every node index `a` whose check
`(eigenRowKernel N lit lam gl).weightedVelocityCheck a 0` passes: the three integers
`weightedVelocityRow a 0 k` of the record, over `2^80`, are within `1 / 2^51` of the Laurent
rows on the window `300` of the weighted velocity tables
`rawEigenfunction.weightedVelocityTrig k` at `β = a π / (2N)`, in the sum of absolute values
over the `601` slots, with nonzero entries on the slots of the parities `velocitySlotParity`
and sums of absolute values at most the cap `2^92` of the record. The statement asks nothing
of the integer `lam`, and the distance is the same at every mesh. This is
`eigenRowKernel_weightedVelocityRowsNear_of_wordsSoundAt` at the angle of the mesh node. -/
theorem eigenRowKernel_weightedVelocityRowsNear {N lit : ℕ} (hpos : 0 < N)
    (hlit : WordsSound N lit) {lam : ℤ} {gl a : ℕ}
    (hcheck : (eigenRowKernel N lit lam gl).weightedVelocityCheck a 0 = true) :
    VelocityRowsNear (eigenRowKernel N lit lam gl).base.W
      (2 * (eigenRowKernel N lit lam gl).base.L) (2 ^ 80) velocitySlotParity
      (eigenRowKernel N lit lam gl).base.capY
      (fun k ↦ (eigenRowKernel N lit lam gl).weightedVelocityRow a 0 k)
      (fun k ↦ November.rawEigenfunction.weightedVelocityTrig k) (betaNode N a)
      (1 / 2 ^ 51) :=
  eigenRowKernel_weightedVelocityRowsNear_of_wordsSoundAt (wordsSoundAt_betaNode hpos hlit a _)
    hcheck

/-- **The rows of the weighted velocity of the eigenfunction at a node of the mesh 2008.** For
every integer `lam` on a grid `2^-gl` and every node index `a` whose check
`weightedVelocityCheck a 0` of the record
`eigenRowKernel 2008 EigenResidual.trigTableLiteral2008 lam gl` passes: the three integers
`weightedVelocityRow a 0 k` of the record have `VelocityRowsNear` with the scale `2^80`, the
parities `velocitySlotParity`, the cap of the record and the distance `1 / 2^51` from the
Laurent rows of `rawEigenfunction.weightedVelocityTrig` at `β = a π / 4016`. This is
`eigenRowKernel_weightedVelocityRowsNear` at the mesh `2008` with its sound words. -/
theorem eigenRowKernel_trigTableLiteral2008_weightedVelocityRowsNear {lam : ℤ} {gl a : ℕ}
    (hcheck : (eigenRowKernel 2008 EigenResidual.trigTableLiteral2008 lam
      gl).weightedVelocityCheck a 0 = true) :
    VelocityRowsNear (eigenRowKernel 2008 EigenResidual.trigTableLiteral2008 lam gl).base.W
      (2 * (eigenRowKernel 2008 EigenResidual.trigTableLiteral2008 lam gl).base.L) (2 ^ 80)
      velocitySlotParity (eigenRowKernel 2008 EigenResidual.trigTableLiteral2008 lam gl).base.capY
      (fun k ↦ (eigenRowKernel 2008 EigenResidual.trigTableLiteral2008 lam
        gl).weightedVelocityRow a 0 k)
      (fun k ↦ November.rawEigenfunction.weightedVelocityTrig k) (betaNode 2008 a)
      (1 / 2 ^ 51) :=
  eigenRowKernel_weightedVelocityRowsNear (by norm_num)
    EigenResidual.wordsSound_trigTableLiteral2008 hcheck

end NavierStokes.Nonuniqueness.Exact.OddPrograms
