/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.Normalization
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.MeshWords1410
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.CheckedRows
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSound
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.EigenDataCaps
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.MeshWords2008
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The rows of the residual of the November eigenfunction at the nodes of a mesh

## Motivation

The rules for (4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, p. 43)
pair rows of residuals at the period nodes `a π / (2N)` of a mesh `N`. For the stored
eigenfunction at the stored eigenvalue: how far are the three integers that the row program
computes at a node from the rows of the residual table, when nothing is assumed but the
kernel check of the node?

## The idea

The record of the eigenfunction at a mesh `N` with the words `lit` is a record `meshKernel`
with one field and the shift `109` (`eigenRowKernel_eq_meshKernel`), so the instance layer of
`MeshRows.lean` applies to it. This module supplies what is specific to the eigenfunction,
and none of it reads the mesh:

* `eigenCappedRows`: the data rows are slots of `224 · 150` bits, the weighted sums of the data
  pass their caps (`EigenDataCaps.lean`), and the caps are at most `2^143` and `2^131`, which
  leave room in the slots;
* the data rows hold the coefficients on the grid `2^-127` (`eigenFieldRows`,
  `eigenPressureRows`), and `109 + 80 = 127 + 62`;
* the integer of the record over `2^55` is the stored eigenvalue, exactly
  (`lamNear_rawEigenvalue`).

With the numbers of `RowNumbers.lean` nothing is left but the kernel check of the node: one
call of `RowKernel.residualRowsNear_of_rowCheck_of_wordsSoundAt`, at every node with sound
words; a node of a mesh `N > 0` whose literal has sound words is a case, and the meshes
`1410` and `2008` are two cases of that.

## Main results

* `eigenVelocityCap_le`, `eigenPressureCap_le`, `eigenCappedRows` (one example, the
  eigenfunction): the record `CappedRows` of its data rows.
* `eigenRowKernel_residualRowsNear_of_wordsSoundAt` (scope: every mesh parameter, literal,
  node index `a` and angle `β` with `WordsSoundAt N lit a β (2 * 300 + 3) 1` and
  `ProfileModesAt`, the record `eigenRowKernel N lit (-4077108353970909) 55`, a passed kernel
  check of the node): the three rows are within `14 / 10^13` of the Laurent rows of the table
  `rawEigenfunction.rawResidualTrig profile rawEigenvalue` at `β`, over the scale
  `22² · 2^222`, in slots of `640` bits with the cap `2^245`. The angle need not be a node of
  a mesh. At a node `a` of a mesh `N > 0` with sound words, where
  `β = betaNode N a = a π / (2N)`, the two hypotheses about the node are
  `wordsSoundAt_betaNode` and `profileModesAt_betaNode`.

## Relations

`RowKernel.residualRowsNear_of_rowCheck_of_wordsSoundAt` (`CheckedRows.lean`); `WordsSoundAt`,
`wordsSoundAt_betaNode` (`Exact/OddPrograms/NodeRecords.lean`), `ProfileModesAt`,
`profileModesAt_betaNode` (`Exact/OddPrograms/ProfileRowsEq.lean`); `CappedRows`,
`lamNear_rawEigenvalue` (`MeshRows.lean`); `eigenRowKernel` (`Records.lean`);
`eigenFieldRows`, `eigenPressureRows` (`DataSound.lean`); `eigenRadialCap_check`,
`eigenPolarCap_check`, `eigenSwirlCap_check`, `eigenPressureCap_check` (`EigenDataCaps.lean`);
`eigenCap_le_common` (`RowNumbers.lean`); `November.rawEigenfunction_scale`
(`Exact/Candidates/Normalization.lean`). The words of the meshes `1410` and `2008` are sound:
`Residual.wordsSound_trigTableLiteral1410` (`Exact/InverseResidual/MeshWords1410.lean`),
`EigenResidual.wordsSound_trigTableLiteral2008` (`MeshWords2008.lean`). The rows of the
weighted velocity of the eigenfunction are in `EigenVelocityRows.lean`, which uses
`eigenCappedRows`. The same statements for the 25 odd inverse fields are in
`InverseRows.lean`.

## What stays open

The statements about rows are conditional on the kernel check of the node: no node is checked
in this module, so no row of the eigenfunction is certified by it.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)
open NavierStokes.Nonuniqueness.Determinant (betaNode)

/-- The caps of the velocity data of the eigenfunction are at most `2^143`. -/
theorem eigenVelocityCap_le : ∀ c < 3, ∀ t < 5, eigenVelocityCap c t ≤ 2 ^ 143 := by
  intro c hc t ht
  interval_cases c <;> interval_cases t <;> cega

/-- The caps of the pressure rows of the eigenfunction are at most `2^131`. -/
theorem eigenPressureCap_le : ∀ t < 2, eigenPressureCap t ≤ 2 ^ 131 := by
  intro t ht
  interval_cases t <;> cega

/-- **The data rows of the eigenfunction with the caps of their weighted sums**: the record
`CappedRows` of a family of one field with the shift `109`. The rows are slots of `224 · 150`
bits; the 17 kernel checks of `EigenDataCaps.lean` pass with the caps `eigenVelocityCap`,
`eigenPressureCap`; the caps are at most `2^143` and `2^131`, and
`(2^62 + 1) 2^143 + 2^108 < 2^223`. -/
theorem eigenCappedRows :
    CappedRows 1 109 (fun _ ↦ eigenRad) (fun _ ↦ eigenSw) (fun _ ↦ eigenPr) eigenVelocityCap
      eigenPressureCap (2 ^ 143) (2 ^ 131) where
  rad_lt := fun _ _ _ _ ↦ slot_lt _ _ _
  sw_lt := fun _ _ _ _ ↦ slot_lt _ _ _
  pr_lt := fun _ _ _ _ ↦ slot_lt _ _ _
  le_shift := by norm_num
  shift_le := by norm_num
  radial := fun _ _ ↦ eigenRadialCap_check
  polar := fun _ _ ↦ eigenPolarCap_check
  swirl := fun _ _ ↦ eigenSwirlCap_check
  pressure := fun _ _ ↦ eigenPressureCap_check
  capV_le := eigenVelocityCap_le
  capP_le := eigenPressureCap_le
  fit := by norm_num
  pfit := by norm_num

/-- **The rows of the residual of the eigenfunction at a node with sound words whose check
passes.** For every mesh parameter `N`, literal `lit`, node index `a` and angle `β`, which
need not be a node of a mesh, such that the words of the node are sound at `β` on the
frequencies up to `2 · 300 + 3` (`WordsSoundAt`) and the four families of the profile are near
their words at the node (`ProfileModesAt` with the `700` rows of the profile), and a passed
kernel check `(eigenRowKernel N lit (-4077108353970909) 55).rowCheck a`: the three integers
`residualRow a 0 k` of the record, over the scale `22² · 2^222`, are within `14 / 10^13` of
the Laurent rows on the window `1001` of the tables
`rawEigenfunction.rawResidualTrig profile rawEigenvalue k` at `β`, in the sum of absolute
values over the slots, with nonzero entries on the slots of the parities `residualSlotParity`,
in slots of `640` bits and with sums of absolute values at most `2^245`: the proposition
`ResidualRowsNear`, for all degrees `Nβ ≥ 2007`, `Nθ ≥ 1001` of the table. The distance is
the same at every node. -/
theorem eigenRowKernel_residualRowsNear_of_wordsSoundAt {N lit a : ℕ} {β : ℝ}
    (hnode : WordsSoundAt N lit a β (2 * 300 + 3) 1)
    (hm : ProfileModesAt November.opKernel.N₁ N lit a β) {Nβ Nθ : ℕ} (h₁ : 2007 ≤ Nβ)
    (h₂ : 1001 ≤ Nθ)
    (hcheck : (eigenRowKernel N lit (-4077108353970909) 55).rowCheck a = true) :
    ResidualRowsNear Nβ Nθ 640 (22 ^ 2 * 2 ^ 222) (2 ^ 245)
      (fun k ↦ (eigenRowKernel N lit (-4077108353970909) 55).residualRow a 0 k)
      November.rawEigenfunction November.profile November.rawEigenvalue β (14 / 10 ^ 13) :=
  RowKernel.residualRowsNear_of_rowCheck_of_wordsSoundAt
    (K := eigenRowKernel N lit (-4077108353970909) 55) rfl hnode hm h₁ h₂ eigenCappedRows
    November.rawEigenfunction_scale (j := 0) (by norm_num) eigenFieldRows eigenPressureRows
    rfl le_rfl eigenCap_le_common.1 eigenCap_le_common.2 lamNear_rawEigenvalue (by norm_num)
    hcheck

end NavierStokes.Nonuniqueness.Exact.OddPrograms
