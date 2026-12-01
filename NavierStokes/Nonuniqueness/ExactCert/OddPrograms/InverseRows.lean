/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.MeshWords1410
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.CheckedRows
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataCapsChecks
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataSound
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.MeshWords2008
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The rows of the residual of the November odd inverse fields at the nodes of a mesh

## Motivation

The rules for (4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, p. 43)
are formed, in the paper-exact proof, from the rows of the residual of stored odd fields at the
period nodes `a π / (2N)` of a mesh `N` (`MeshRows.lean`). One family of these fields is the 25
odd inverse fields, taken at the stored eigenvalue. A record of the row program holds some of
these fields, `j₀, …, j₀ + F - 1`. Are the three integers that the program forms for a field of
such a record near the Laurent rows of the residual table of that field, and how near?

## The idea

A record of the inverse fields at a mesh `N` with the words `lit` is a record `meshKernel` with
the shift `93` (`inverseRowKernel_eq_meshKernel`), so the instance layer of `MeshRows.lean`
applies once the family has `CappedRows`: its rows are slots of `224 · 150` bits, the weighted
sums of the data of each of the 25 fields pass their kernel checks with the caps
`velocityCap`, `pressureCap` (`DataCapsChecks.lean`), and the caps are at most `2^132` and
`2^121`, which leave room in a slot. The field `j` of the record is
`rawInverseOdd ⟨j₀ + j, _⟩`, whose coefficients the rows hold on the grid `2^-111`
(`fieldRows`, `pressureRows`), and `93 + 80 = 111 + 62`. None of these facts reads the mesh.
With the numbers of `RowNumbers.lean` nothing is left but the kernel check of the node, at
every mesh `N > 0` whose literal has sound words. The meshes `1410` and `2008` are two cases.

## Main results

* `velocityCap_le`, `pressureCap_le`, `cappedRows` (scope: every `j₀`, `F` with
  `j₀ + F ≤ 25`): the record `CappedRows` of the fields `j₀, …, j₀ + F - 1`.
* `inverseRowKernel_residualRowsNear_of_wordsSoundAt` (scope: the stored eigenvalue; every
  mesh parameter, literal, node index `a` and angle `β` with
  `WordsSoundAt N lit a β (2 * 300 + 3) 1` and `ProfileModesAt`, every record
  `inverseRowKernel N lit (-4077108353970909) 55 j₀ F` with `j₀ + F ≤ 25`, every field
  `j < F`, a passed kernel check of the node): the three rows are within `14 / 10^13` of the
  Laurent rows of `(rawInverseOdd ⟨j₀ + j, _⟩).rawResidualTrig profile rawEigenvalue` at `β`,
  over the scale `22² · 2^222`, in slots of `640` bits with the cap `2^245`. The angle need
  not be a node of a mesh.
* `inverseRowKernel_residualRowsNear` (scope: every mesh `N > 0` with sound words, every node
  index `a` whose kernel check passes): the case `β = betaNode N a = a π / (2N)`.
* `inverseRowKernel_trigTableLiteral2008_residualRowsNear` (scope: the mesh `2008`): the case
  of that mesh, with no hypothesis but the kernel check of the node.

## Relations

`RowKernel.residualRowsNear_of_rowCheck_of_wordsSoundAt` (`CheckedRows.lean`);
`WordsSoundAt`, `wordsSoundAt_betaNode` (`Exact/OddPrograms/NodeRecords.lean`),
`ProfileModesAt`, `profileModesAt_betaNode` (`Exact/OddPrograms/ProfileRowsEq.lean`);
`CappedRows`, `lamNear_rawEigenvalue` (`MeshRows.lean`; for a number `λ` that the integer of
a record only approximates, `RowKernel.residualRowsNear_of_numbers_of_wordsSoundAt` there
takes the numbers of the error as hypotheses); `inverseRowKernel`, `meshKernel`
(`Records.lean`); `fieldRows`, `pressureRows` (`DataSound.lean`); `velocityCap`, `pressureCap`
(`DataCaps.lean`); `radialCap_check`, `polarCap_check`, `swirlCap_check`, `pressureCap_check`
(`DataCapsChecks.lean`); `cap_le_common` (`RowNumbers.lean`); `November.rawInverseOdd_scale`
(`Exact/Candidates/Inverse.lean`); `ResidualRowsNear` (`Exact/OddPrograms/RowsNear.lean`);
`EigenResidual.wordsSound_trigTableLiteral2008` (`MeshWords2008.lean`).

## What stays open

Every statement about rows is conditional on the kernel check of the node: no node is checked
in this module. The rows of the weighted velocity of these fields are not stated.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)
open NavierStokes.Nonuniqueness.Determinant (betaNode)

/-- The caps of the velocity data of the odd inverse fields are at most `2^132`. -/
theorem velocityCap_le : ∀ c < 3, ∀ t < 5, velocityCap c t ≤ 2 ^ 132 := by
  intro c hc t ht
  interval_cases c <;> interval_cases t <;> cega

/-- The caps of the pressure rows of the odd inverse fields are at most `2^121`. -/
theorem pressureCap_le : ∀ t < 2, pressureCap t ≤ 2 ^ 121 := by
  intro t ht
  interval_cases t <;> cega

/-- **The data rows of the odd inverse fields `j₀, …, j₀ + F - 1` with the caps of their
weighted sums**, for `j₀ + F ≤ 25`: the record `CappedRows` with the shift `93`. The rows are
slots of `224 · 150` bits; the 17 kernel checks of each field pass with the caps `velocityCap`,
`pressureCap` of the family; the caps are at most `2^132` and `2^121`, and
`(2^62 + 1) 2^132 + 2^92 < 2^223`. -/
theorem cappedRows {j₀ F : ℕ} (hF : j₀ + F ≤ 25) :
    CappedRows F 93 (fun j ↦ rad (Nat.add j₀ j)) (fun j ↦ sw (Nat.add j₀ j))
      (fun j ↦ pr (Nat.add j₀ j)) velocityCap pressureCap (2 ^ 132) (2 ^ 121) where
  rad_lt := fun _ _ _ _ ↦ slot_lt _ _ _
  sw_lt := fun _ _ _ _ ↦ slot_lt _ _ _
  pr_lt := fun _ _ _ _ ↦ slot_lt _ _ _
  le_shift := by norm_num
  shift_le := by norm_num
  radial := fun j hj ↦ radialCap_check (j₀ + j) (by omega)
  polar := fun j hj ↦ polarCap_check (j₀ + j) (by omega)
  swirl := fun j hj ↦ swirlCap_check (j₀ + j) (by omega)
  pressure := fun j hj ↦ pressureCap_check (j₀ + j) (by omega)
  capV_le := velocityCap_le
  capP_le := pressureCap_le
  fit := by norm_num
  pfit := by norm_num

/-- **The rows of the residual of an odd inverse field at the stored eigenvalue, at a node
with sound words whose check passes.** For every mesh parameter `N`, literal `lit`, node index
`a` and angle `β`, which need not be a node of a mesh, such that the words of the node are
sound at `β` on the frequencies up to `2 · 300 + 3` (`WordsSoundAt`) and the four families of
the profile are near their words at the node (`ProfileModesAt` with the `700` rows of the
profile); every record `inverseRowKernel N lit (-4077108353970909) 55 j₀ F` with
`j₀ + F ≤ 25`, every field `j < F`, and a passed kernel check `rowCheck a`: the three integers
`residualRow a j k` of the record, over the scale `22² · 2^222`, are within `14 / 10^13` of
the Laurent rows on the window `1001` of the tables
`(rawInverseOdd ⟨j₀ + j, _⟩).rawResidualTrig profile rawEigenvalue k` at `β`, in the sum of
absolute values over the slots, with nonzero entries on the slots of the parities
`residualSlotParity`, in slots of `640` bits and with sums of absolute values at most `2^245`:
the proposition `ResidualRowsNear`, for all degrees `Nβ ≥ 2007`, `Nθ ≥ 1001` of the table.
The distance is the same at every node. -/
theorem inverseRowKernel_residualRowsNear_of_wordsSoundAt {N lit a : ℕ} {β : ℝ}
    (hnode : WordsSoundAt N lit a β (2 * 300 + 3) 1)
    (hm : ProfileModesAt November.opKernel.N₁ N lit a β) {Nβ Nθ : ℕ} (h₁ : 2007 ≤ Nβ)
    (h₂ : 1001 ≤ Nθ) {j₀ F : ℕ} (hF : j₀ + F ≤ 25) {j : ℕ} (hj : j < F)
    (hcheck : (inverseRowKernel N lit (-4077108353970909) 55 j₀ F).rowCheck a = true) :
    ResidualRowsNear Nβ Nθ 640 (22 ^ 2 * 2 ^ 222) (2 ^ 245)
      (fun k ↦ (inverseRowKernel N lit (-4077108353970909) 55 j₀ F).residualRow a j k)
      (November.rawInverseOdd ⟨j₀ + j, by omega⟩) November.profile November.rawEigenvalue β
      (14 / 10 ^ 13) :=
  RowKernel.residualRowsNear_of_rowCheck_of_wordsSoundAt
    (K := inverseRowKernel N lit (-4077108353970909) 55 j₀ F) rfl hnode hm h₁ h₂
    (cappedRows hF) (November.rawInverseOdd_scale _) hj (fieldRows ⟨j₀ + j, by omega⟩)
    (pressureRows ⟨j₀ + j, by omega⟩) rfl (by norm_num) cap_le_common.1 cap_le_common.2
    lamNear_rawEigenvalue (by norm_num) hcheck

/-- **The rows of the residual of an odd inverse field at the stored eigenvalue, at a node of
a mesh with sound words whose check passes.** For every mesh `N > 0` whose literal `lit` has
sound words, every record `inverseRowKernel N lit (-4077108353970909) 55 j₀ F` with
`j₀ + F ≤ 25`, every field `j < F` and every node index `a` whose kernel check `rowCheck a`
passes: the three integers `residualRow a j k` of the record, over the scale `22² · 2^222`,
are within `14 / 10^13` of the Laurent rows on the window `1001` of the tables
`(rawInverseOdd ⟨j₀ + j, _⟩).rawResidualTrig profile rawEigenvalue k` at `β = a π / (2N)`, in
the sum of absolute values over the slots, with nonzero entries on the slots of the parities
`residualSlotParity`, in slots of `640` bits and with sums of absolute values at most `2^245`:
the proposition `ResidualRowsNear`, for all degrees `Nβ ≥ 2007`, `Nθ ≥ 1001` of the table.
The kernel check of the node is the only hypothesis about the node, and the distance is the
same at every mesh. This is `inverseRowKernel_residualRowsNear_of_wordsSoundAt` at the angle
of the mesh node. -/
theorem inverseRowKernel_residualRowsNear {N lit : ℕ} (hpos : 0 < N) (hlit : WordsSound N lit)
    {Nβ Nθ : ℕ} (h₁ : 2007 ≤ Nβ) (h₂ : 1001 ≤ Nθ) {j₀ F : ℕ} (hF : j₀ + F ≤ 25) {j : ℕ}
    (hj : j < F) {a : ℕ}
    (hcheck : (inverseRowKernel N lit (-4077108353970909) 55 j₀ F).rowCheck a = true) :
    ResidualRowsNear Nβ Nθ 640 (22 ^ 2 * 2 ^ 222) (2 ^ 245)
      (fun k ↦ (inverseRowKernel N lit (-4077108353970909) 55 j₀ F).residualRow a j k)
      (November.rawInverseOdd ⟨j₀ + j, by omega⟩) November.profile November.rawEigenvalue
      (betaNode N a) (14 / 10 ^ 13) :=
  inverseRowKernel_residualRowsNear_of_wordsSoundAt (wordsSoundAt_betaNode hpos hlit a _)
    (profileModesAt_betaNode hpos hlit a _) h₁ h₂ hF hj hcheck

/-- **The rows of the residual of an odd inverse field at the stored eigenvalue, at a node of
the mesh 2008 whose check passes.** For every record
`inverseRowKernel 2008 EigenResidual.trigTableLiteral2008 (-4077108353970909) 55 j₀ F` with
`j₀ + F ≤ 25`, every field `j < F` and every node index `a` whose kernel check `rowCheck a`
passes: the three integers `residualRow a j k` of the record have `ResidualRowsNear` with the
slot width `640`, the scale `22² · 2^222`, the cap `2^245` and the distance `14 / 10^13` from
the Laurent rows of `(rawInverseOdd ⟨j₀ + j, _⟩).rawResidualTrig profile rawEigenvalue` at
`β = a π / 4016`. The kernel check of the node is the only hypothesis. This is
`inverseRowKernel_residualRowsNear` at the mesh `2008` with its sound words. -/
theorem inverseRowKernel_trigTableLiteral2008_residualRowsNear {Nβ Nθ : ℕ} (h₁ : 2007 ≤ Nβ)
    (h₂ : 1001 ≤ Nθ) {j₀ F : ℕ} (hF : j₀ + F ≤ 25) {j : ℕ} (hj : j < F) {a : ℕ}
    (hcheck : (inverseRowKernel 2008 EigenResidual.trigTableLiteral2008 (-4077108353970909) 55
      j₀ F).rowCheck a = true) :
    ResidualRowsNear Nβ Nθ 640 (22 ^ 2 * 2 ^ 222) (2 ^ 245)
      (fun k ↦ (inverseRowKernel 2008 EigenResidual.trigTableLiteral2008 (-4077108353970909) 55
        j₀ F).residualRow a j k)
      (November.rawInverseOdd ⟨j₀ + j, by omega⟩) November.profile November.rawEigenvalue
      (betaNode 2008 a) (14 / 10 ^ 13) :=
  inverseRowKernel_residualRowsNear (by norm_num) EigenResidual.wordsSound_trigTableLiteral2008
    h₁ h₂ hF hj hcheck

end NavierStokes.Nonuniqueness.Exact.OddPrograms
