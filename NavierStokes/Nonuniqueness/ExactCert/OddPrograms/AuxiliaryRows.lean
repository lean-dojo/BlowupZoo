/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.MeshWords1410
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AuxiliaryDataCaps
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.CheckedRows
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSound
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.MeshWords2008
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The rows of the residual of the trial at the nodes of a mesh

## Motivation

The rules for (4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, p. 43)
are formed, in the paper-exact proof, from the rows of the residual of stored odd fields at the
period nodes `a π / (2N)` of a mesh `N` (`MeshRows.lean`). One family of these fields is the
trial of (4.87) alone, the stored field `rawAuxiliary`, taken at the stored eigenvalue. Are the
three integers that the row program forms for the trial near the Laurent rows of its residual
table, and how near?

## The idea

The record of the trial at a mesh `N` with the words `lit` is a record `meshKernel` with one
field and the shift `93` (`auxiliaryRowKernel_eq_meshKernel`), so the instance layer of
`MeshRows.lean` applies once the trial has `CappedRows`: its rows are slots of `224 · 150`
bits, the weighted sums of its data pass their kernel checks with the caps
`auxiliaryVelocityCap`, `auxiliaryPressureCap` (`AuxiliaryDataCaps.lean`), and the caps are at
most `2^129` and `2^116`, which leave room in a slot. The rows hold the coefficients of the
trial on the grid `2^-111` (`auxiliaryFieldRows`, `auxiliaryPressureRows`), and
`93 + 80 = 111 + 62`. None of these facts reads the mesh. With the numbers of
`RowNumbers.lean` nothing is left but the kernel check of the node.

## Main results

* `auxiliaryVelocityCap_le`, `auxiliaryPressureCap_le`, `auxiliaryCappedRows` (one example,
  the trial): the record `CappedRows` of its data rows.
* `auxiliaryRowKernel_residualRowsNear_of_wordsSoundAt` (scope: the stored eigenvalue; every
  mesh parameter, literal, node index `a` and angle `β` with
  `WordsSoundAt N lit a β (2 * 300 + 3) 1` and `ProfileModesAt`; a passed kernel check of the
  node): the three rows are within `14 / 10^13` of the Laurent rows of
  `rawAuxiliary.rawResidualTrig profile rawEigenvalue` at `β`, over the scale `22² · 2^222`,
  in slots of `640` bits with the cap `2^245`. The angle need not be a node of a mesh. At a
  node `a` of a mesh `N > 0` with sound words, where `β = betaNode N a = a π / (2N)`, the two
  hypotheses about the node are `wordsSoundAt_betaNode` and `profileModesAt_betaNode`.

## Relations

`RowKernel.residualRowsNear_of_rowCheck_of_wordsSoundAt` (`CheckedRows.lean`); `WordsSoundAt`,
`wordsSoundAt_betaNode` (`Exact/OddPrograms/NodeRecords.lean`), `ProfileModesAt`,
`profileModesAt_betaNode` (`Exact/OddPrograms/ProfileRowsEq.lean`); `CappedRows`,
`lamNear_rawEigenvalue` (`MeshRows.lean`); `auxiliaryRowKernel` (`Records.lean`);
`auxiliaryFieldRows`, `auxiliaryPressureRows` (`DataSound.lean`);
`auxiliaryVelocityCap`, `auxiliaryPressureCap`, `auxiliaryRadialCap_check`,
`auxiliaryPolarCap_check`, `auxiliarySwirlCap_check`, `auxiliaryPressureCap_check`
(`AuxiliaryDataCaps.lean`); `auxiliaryCap_le_common` (`RowNumbers.lean`);
`November.rawAuxiliary_scale` (`Exact/Candidates/AuxiliaryBound.lean`); `ResidualRowsNear`
(`Exact/OddPrograms/RowsNear.lean`). The words of the meshes `1410` and `2008` are sound:
`Residual.wordsSound_trigTableLiteral1410` (`Exact/InverseResidual/MeshWords1410.lean`),
`EigenResidual.wordsSound_trigTableLiteral2008` (`MeshWords2008.lean`). The same statements
for the odd inverse fields are in `InverseRows.lean`, for the eigenfunction in
`EigenRows.lean`.

## What stays open

Every statement about rows is conditional on the kernel check of the node: no node is checked
in this module. The rows of the weighted velocity of the trial are not stated.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)
open NavierStokes.Nonuniqueness.Determinant (betaNode)

/-- The caps of the velocity data of the trial are at most `2^129`. -/
theorem auxiliaryVelocityCap_le : ∀ c < 3, ∀ t < 5, auxiliaryVelocityCap c t ≤ 2 ^ 129 := by
  intro c hc t ht
  interval_cases c <;> interval_cases t <;> cega

/-- The caps of the pressure rows of the trial are at most `2^116`. -/
theorem auxiliaryPressureCap_le : ∀ t < 2, auxiliaryPressureCap t ≤ 2 ^ 116 := by
  intro t ht
  interval_cases t <;> cega

/-- **The data rows of the trial with the caps of their weighted sums**: the record
`CappedRows` of a family of one field with the shift `93`. The rows are slots of `224 · 150`
bits; the 17 kernel checks of `AuxiliaryDataCaps.lean` pass with the caps
`auxiliaryVelocityCap`, `auxiliaryPressureCap`; the caps are at most `2^129` and `2^116`, and
`(2^62 + 1) 2^129 + 2^92 < 2^223`. -/
theorem auxiliaryCappedRows :
    CappedRows 1 93 (fun _ ↦ auxiliaryRad) (fun _ ↦ auxiliarySw) (fun _ ↦ auxiliaryPr)
      auxiliaryVelocityCap auxiliaryPressureCap (2 ^ 129) (2 ^ 116) where
  rad_lt := fun _ _ _ _ ↦ slot_lt _ _ _
  sw_lt := fun _ _ _ _ ↦ slot_lt _ _ _
  pr_lt := fun _ _ _ _ ↦ slot_lt _ _ _
  le_shift := by norm_num
  shift_le := by norm_num
  radial := fun _ _ ↦ auxiliaryRadialCap_check
  polar := fun _ _ ↦ auxiliaryPolarCap_check
  swirl := fun _ _ ↦ auxiliarySwirlCap_check
  pressure := fun _ _ ↦ auxiliaryPressureCap_check
  capV_le := auxiliaryVelocityCap_le
  capP_le := auxiliaryPressureCap_le
  fit := by norm_num
  pfit := by norm_num

/-- **The rows of the residual of the trial at the stored eigenvalue, at a node with sound
words whose check passes.** For every mesh parameter `N`, literal `lit`, node index `a` and
angle `β`, which need not be a node of a mesh, such that the words of the node are sound at
`β` on the frequencies up to `2 · 300 + 3` (`WordsSoundAt`) and the four families of the
profile are near their words at the node (`ProfileModesAt` with the `700` rows of the
profile), and a passed kernel check
`(auxiliaryRowKernel N lit (-4077108353970909) 55).rowCheck a`: the three integers
`residualRow a 0 k` of the record, over the scale `22² · 2^222`, are within `14 / 10^13` of the
Laurent rows on the window `1001` of the tables
`rawAuxiliary.rawResidualTrig profile rawEigenvalue k` at `β`, in the sum of absolute values
over the slots, with nonzero entries on the slots of the parities `residualSlotParity`, in
slots of `640` bits and with sums of absolute values at most `2^245`: the proposition
`ResidualRowsNear`, for all degrees `Nβ ≥ 2007`, `Nθ ≥ 1001` of the table. The distance is
the same at every node. -/
theorem auxiliaryRowKernel_residualRowsNear_of_wordsSoundAt {N lit a : ℕ} {β : ℝ}
    (hnode : WordsSoundAt N lit a β (2 * 300 + 3) 1)
    (hm : ProfileModesAt November.opKernel.N₁ N lit a β) {Nβ Nθ : ℕ} (h₁ : 2007 ≤ Nβ)
    (h₂ : 1001 ≤ Nθ)
    (hcheck : (auxiliaryRowKernel N lit (-4077108353970909) 55).rowCheck a = true) :
    ResidualRowsNear Nβ Nθ 640 (22 ^ 2 * 2 ^ 222) (2 ^ 245)
      (fun k ↦ (auxiliaryRowKernel N lit (-4077108353970909) 55).residualRow a 0 k)
      November.rawAuxiliary November.profile November.rawEigenvalue β (14 / 10 ^ 13) :=
  RowKernel.residualRowsNear_of_rowCheck_of_wordsSoundAt
    (K := auxiliaryRowKernel N lit (-4077108353970909) 55) rfl hnode hm h₁ h₂
    auxiliaryCappedRows November.rawAuxiliary_scale (j := 0) (by norm_num) auxiliaryFieldRows
    auxiliaryPressureRows rfl (by norm_num) auxiliaryCap_le_common.1 auxiliaryCap_le_common.2
    lamNear_rawEigenvalue (by norm_num) hcheck

end NavierStokes.Nonuniqueness.Exact.OddPrograms
