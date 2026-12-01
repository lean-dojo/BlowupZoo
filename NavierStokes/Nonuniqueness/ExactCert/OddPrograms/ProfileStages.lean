/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.Records
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.NodeStages
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.MeshWords1410
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.NodeRecords
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ProfileRowsEq
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.VectorNear
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The stages of the profile in the row program of a stored odd field, at every node

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field
(`Exact/OddPrograms/RowPrograms.lean`), which serves (4.78) and (4.87) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43), reads the profile `Ū` through six first stages. The rows of the
program are read at the nodes `a π / (2N)` of more than one mesh `N`, and at angles that are
not nodes of a mesh. Which integers are the six stages at a node, how large are they, and how
far are they from the exact stages of the profile at the angle of the node?

## The idea

A stage of the profile is a rounded sum of the stored rows of the profile against the words
of a family of modes at the node. The node enters through these words alone. The even family
proved three facts for every family of modes that is near its words with natural weights (the
record `ModesNear`), with no reference to a node or to a mesh.

* The stage is the packed row of its entries, and the entries are at most `2^121`: kernel
  checks bound the sums of the absolute values of the stored rows with the weights of the
  family, and the bounds are below the limit of the slots.
* Over `2^80` the entries lie within `cap / 2^182 + 2^-72` of the exact stage, summed over the
  `350` columns, and the exact stage is at most `cap / 2^120 + 1` in that sum, where `cap` is
  the bound of the kernel check.

So the three facts hold at every node index `a` and angle `β` at which the four families of
the profile have the record `ModesNear` with the weights of these kernel checks
(`ProfileModesAt`), with the same numbers, and no kernel check is added. The integers are the
entries `profileStageRow N lit a s`: the entries of the even family with the words of the
node in the place of the words of its own mesh. At a node of a mesh `N > 0` whose literal has
sound words the four records hold, so the mesh nodes are a case.

The statements are for a record of the even program that has the seven fields of the profile
in common with the record of the even family (`OperatorKernel.SameProfileData`): the numbers
of rows and of columns, the slot width, the radial and the swirl rows, and their two shifts.
The mesh parameter and its words are free. The base records of the odd family have these
seven fields for every mesh parameter and literal.

## Main results

* `profileStageRow N lit a s` (definition; every mesh parameter `N`, literal `lit`, node `a`):
  the integer entries of the stage `17 ≤ s < 23` of the November profile.
* `residualBase_sameProfileData` (scope `family`: every mesh parameter, literal, number of
  fields and shift): `residualBase N lit F r` has the seven fields of `November.opKernel`.
* `profileStageRow_spec` (scope `family`: every record with the seven fields of
  `November.opKernel`, every node index and angle with `ProfileModesAt`; the six stages): the
  stage is the packed row of `profileStageRow`, and the entries are at most `2^121`.
* `opProfExact_eq_profileStageReals` (scope `example`: the November profile; every angle):
  the exact stages of the even family are `profileStageReals November.profile`.
* `colsNear_profileStageRow` (scope `family`: every node index and angle with
  `ProfileModesAt`, the six stages; the profile is the November profile): the record
  `ColsNear` on the grid `2^-80` against `profileStageReals November.profile β s`, with the
  numbers `November.opStageErr s`, `November.opStageSize s`, which depend on no node.
* `RowKernel.profileStages_of_modesNear` (scope `family`: every record of the odd program
  with the base `residualBase N lit F r`, every node index `a` and angle `β` with
  `ProfileModesAt` and sound words at `β`): the statements above and the node words, in the
  form of the hypotheses of `RowKernel.residualRowsNear`.
* `profileStageRow_eq_opStageRow` (scope `example`: the mesh `1410`): at the mesh of the even
  family the integers are `November.opStageRow a s`. Two examples derive the statements of the
  even family about its record from the general ones.

## Relations

Used, from the even family: `November.opKernel_pradStage_fits`, `opKernel_pswStage_fits`,
`opProfile_colsNear`, `stageW_le_of_lt` (`ExactCert/OperatorRows/NodeStages.lean`); the kernel
checks `opStagePrad_one` to `opStagePsw_odd` and `opCap_fit_profile` (`StageSumsProfile.lean`);
the sums `opKernel_sum_abs_pradEntry_sub_le` to `opKernel_sum_abs_pswRow_le`
(`StageNear.lean`); the definitions `opProfExact`, `opStageErr`, `opStageSize`, `opStageRow`
(`NodeDefs.lean`) and `opKernel` (`Instance.lean`); `OperatorKernel.stageList_eq`
(`Exact/InverseResidual/OperatorStageEntries.lean`), `OperatorKernel.profStage_zero`,
`profStage_one`, `profStage_two` (`OperatorStageSound.lean`). From the odd program:
`OperatorKernel.SameProfileData`, `ProfileModesAt`, `profileModesAt_betaNode`,
`RowKernel.stageListFrom_getD_eq_base` (`Exact/OddPrograms/ProfileRowsEq.lean`),
`profileStageReals` (`VectorNear.lean`), `WordsSoundAt`, `wordsSoundAt_betaNode`,
`RowKernel.nodeWords_of_wordsSoundAt` (`NodeRecords.lean`), `residualBase` (`Records.lean`),
`November.profile` (`Exact/Candidates/Profile.lean`), `Determinant.betaNode`
(`Determinant/ResidualSplitNodes.lean`).

Cases: `November.opStageRow_spec` for the stages `17` to `22` and
`November.opProfStage_colsNear` (`NodeStages.lean`) are the statements at the record and the
mesh of the even family. The two examples at the end prove this.

Users: `MeshRows.lean`, for the hypotheses `hstP`, `hbP`, `hwP`, `hcP` and `hw` of
`RowKernel.residualRowsNear` (`Exact/OddPrograms/ProgramSound.lean`). The words of the meshes
`1410` and `2008` are sound: `Residual.wordsSound_trigTableLiteral1410`
(`Exact/InverseResidual/MeshWords1410.lean`) and
`EigenResidual.wordsSound_trigTableLiteral2008` (`MeshWords2008.lean`).

## What stays open

The stored angular rows of the profile, which the leaves of the program read, are not in this
module (`AngularNear.lean`). No node is checked here, and the record `ProfileModesAt` of a node
that is not a node of a mesh is a hypothesis.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics
open NavierStokes.SpectralProfile (betaBias betaCoefSin betaCoefDCos)
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)
open NavierStokes.Nonuniqueness.Determinant (betaNode NodeWords)
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.November (opKernel opKernel_wordsSound opStageRow
  opProfExact opStageErr opStageSize opCapPradOne opCapPradOdd opCapPradPolar
  opCapPradPolarDeriv opCapPswOne opCapPswOdd opStagePrad_one opStagePrad_odd opStagePrad_polar
  opStagePrad_polarDeriv opStagePsw_one opStagePsw_odd opCap_fit_profile opKernel_pradStage_fits
  opKernel_pswStage_fits opProfile_colsNear stageW_le_of_lt opProfStage_colsNear
  opKernel_sum_abs_pradEntry_sub_le opKernel_sum_abs_ppolEntry_sub_le
  opKernel_sum_abs_pswEntry_sub_le opKernel_sum_abs_pradRow_le opKernel_sum_abs_ppolRow_le
  opKernel_sum_abs_pswRow_le)

/-! ### The integers of the six stages at a node -/

/-- **The integer entries of the stage `17 ≤ s < 23` of the November profile at the node `a`
of the mesh parameter `N` with the words `lit`**: the entries of `stageEntry` on the stored
radial rows (`17`, `18`, `20`, `21`) and swirl rows (`19`, `22`) of the profile, with the
words of `sin ((2m+1)β)` (`17`, `19`), of its derivative (`20`, `22`) and of their transposed
families (`18`, `21`) at the node. The sizes, the slot width, the shifts and the rows are
those of the record `November.opKernel`; the mesh parameter and the literal are arguments.
Zero for the other `s`. At the mesh of the even family these are its integers
`November.opStageRow a s` (`profileStageRow_eq_opStageRow`). -/
def profileStageRow (N lit a s : ℕ) : ℕ → ℤ :=
  match s with
  | 17 => stageEntry 1 opKernel.v opKernel.N₁ (betaBias opKernel.N₁) opKernel.rq
      (betaCoefSin N opKernel.N₁ lit a) opKernel.prad
  | 18 => stageEntry 1 opKernel.v opKernel.N₁ ((2 * opKernel.N₁ + 4) * betaBias opKernel.N₁)
      opKernel.rq (polTransposed (betaCoefSin N opKernel.N₁ lit a) (betaBias opKernel.N₁)
        opKernel.N₁) opKernel.prad
  | 19 => stageEntry 1 opKernel.v opKernel.N₁ (betaBias opKernel.N₁) opKernel.rs
      (betaCoefSin N opKernel.N₁ lit a) opKernel.psw
  | 20 => stageEntry 1 opKernel.v opKernel.N₁ (betaBias opKernel.N₁) opKernel.rq
      (betaCoefDCos N opKernel.N₁ lit a) opKernel.prad
  | 21 => stageEntry 1 opKernel.v opKernel.N₁ ((2 * opKernel.N₁ + 4) * betaBias opKernel.N₁)
      opKernel.rq (polTransposed (betaCoefDCos N opKernel.N₁ lit a) (betaBias opKernel.N₁)
        opKernel.N₁) opKernel.prad
  | 22 => stageEntry 1 opKernel.v opKernel.N₁ (betaBias opKernel.N₁) opKernel.rs
      (betaCoefDCos N opKernel.N₁ lit a) opKernel.psw
  | _ => fun _ ↦ 0

/-- **The base records of the odd family hold the rows of the profile of the even record, for
every mesh parameter.** For every mesh parameter `N`, literal `lit`, number of fields `F` and
shift `r`, the record `residualBase N lit F r` has the sizes `700` and `350` of the profile,
the slot width `224`, the radial and the swirl rows of the November profile and the shifts
`102` of `November.opKernel`. Each of the seven equations holds by the definitions of the two
records. -/
theorem residualBase_sameProfileData (N lit F r : ℕ) :
    (residualBase N lit F r).SameProfileData opKernel where
  N₁ := rfl
  K := rfl
  v := rfl
  prad := rfl
  psw := rfl
  rq := rfl
  rs := rfl

/-! ### The six stages as packed rows of bounded integers -/

/-- **The six stages of the profile at a node whose words are near the four families of the
profile are packed rows of bounded integers.** Let the record `K₁` of the even program have
the seven fields of the profile of `November.opKernel`, and let the four families of the
profile have the record `ProfileModesAt` at the node index `a` of `K₁` for some angle `β`. For
every stage `17 ≤ s < 23`: the entry `s` of the list of first stages of `K₁` is the packed row
of the integers `profileStageRow K₁.N K₁.lit a s`, in `K₁.K` slots of the width `K₁.v`, and
these integers are at most `2^121` in absolute value. So the vectors of scalars of the profile
can be formed from integers at every such node, with the room `121 + 70 ≤ 224` that they ask.
Each case is the statement of the even family for a family of modes
(`opKernel_pradStage_fits`, `opKernel_pswStage_fits`) at the words of the node, with the
kernel check of the rows of the profile for the weights of the family; the checks depend on no
node. -/
theorem profileStageRow_spec {K₁ : OperatorKernel} (h : K₁.SameProfileData opKernel) {a : ℕ}
    {β : ℝ} (hm : ProfileModesAt opKernel.N₁ K₁.N K₁.lit a β) {s : ℕ} (h17 : 17 ≤ s)
    (hs : s < 23) :
    (K₁.stageList a).getD s 0 = zPack K₁.v K₁.K (profileStageRow K₁.N K₁.lit a s) ∧
      ∀ k < K₁.K, |profileStageRow K₁.N K₁.lit a s k| ≤ 2 ^ 121 := by
  have gS := hm.value
  have gD := hm.deriv
  have gT := hm.transposed
  have gTD := hm.transposedDeriv
  rw [K₁.stageList_eq a]
  interval_cases s <;> simp only [List.getD_cons_succ, List.getD_cons_zero, profileStageRow]
  · rw [K₁.profStage_zero a 0, Nat.beq_refl, Bool.cond_true, h.N₁, h.K, h.v, h.rq, h.prad]
    exact opKernel_pradStage_fits gS opStagePrad_one
      (opCap_fit_profile opCapPradOne (by simp))
  · rw [K₁.profStage_one a 0, Nat.beq_refl, Bool.cond_true, h.N₁, h.K, h.v, h.rq, h.prad]
    exact opKernel_pradStage_fits gT opStagePrad_polar
      (opCap_fit_profile opCapPradPolar (by simp))
  · rw [K₁.profStage_two a 0, Nat.beq_refl, Bool.cond_true, h.N₁, h.K, h.v, h.rs, h.psw]
    exact opKernel_pswStage_fits gS opStagePsw_one (opCap_fit_profile opCapPswOne (by simp))
  · rw [K₁.profStage_zero a 1, show Nat.beq 1 0 = false from rfl, Bool.cond_false, h.N₁, h.K,
      h.v, h.rq, h.prad]
    exact opKernel_pradStage_fits gD opStagePrad_odd
      (opCap_fit_profile opCapPradOdd (by simp))
  · rw [K₁.profStage_one a 1, show Nat.beq 1 0 = false from rfl, Bool.cond_false, h.N₁, h.K,
      h.v, h.rq, h.prad]
    exact opKernel_pradStage_fits gTD opStagePrad_polarDeriv
      (opCap_fit_profile opCapPradPolarDeriv (by simp))
  · rw [K₁.profStage_two a 1, show Nat.beq 1 0 = false from rfl, Bool.cond_false, h.N₁, h.K,
      h.v, h.rs, h.psw]
    exact opKernel_pswStage_fits gD opStagePsw_odd (opCap_fit_profile opCapPswOdd (by simp))

/-! ### The six stages against the exact stages of the profile -/

/-- **The exact stages of the profile of the even family are `profileStageReals` at the
November profile**, for the six stages `17 ≤ s < 23` and every angle `β`: the two definitions
have the same six cases. -/
theorem opProfExact_eq_profileStageReals (β : ℝ) {s : ℕ} (h17 : 17 ≤ s) (hs : s < 23) :
    opProfExact β s = profileStageReals November.profile β s := by
  interval_cases s <;> rfl

/-- **The six stages of the profile against the exact stages, at a node whose words are near
the four families of the profile.** For every mesh parameter `N`, literal `lit`, node index
`a` and angle `β` with the record `ProfileModesAt`, and every stage `17 ≤ s < 23`: over the
`350` columns of the profile, the integers `profileStageRow N lit a s` over `2^80` lie within
`November.opStageErr s` of the exact stage `profileStageReals November.profile β s` in the sum
of absolute values, and the exact stage is at most `November.opStageSize s` in that sum. The
two numbers are those of the even family: they are made of the bounds of the kernel checks of
the rows of the profile, of the rounding of the columns and of the distance `2^-120` of the
stored rows from the profile, and none of these depends on the node. This is the hypothesis
`hcP` of `RowKernel.residualRowsNear`. Each case takes the two sums of the source of the stage
(`StageNear.lean` of the even family) with its family of modes at the words of the node. -/
theorem colsNear_profileStageRow {N lit a : ℕ} {β : ℝ}
    (hm : ProfileModesAt opKernel.N₁ N lit a β) {s : ℕ} (h17 : 17 ≤ s) (hs : s < 23) :
    ColsNear 80 (fun l : Fin 350 ↦ profileStageRow N lit a s l)
      (profileStageReals November.profile β s) (opStageErr s) (opStageSize s) := by
  rw [← opProfExact_eq_profileStageReals β h17 hs]
  have gS := hm.value
  have gD := hm.deriv
  have gT := hm.transposed
  have gTD := hm.transposedDeriv
  have wS := stageW_le_of_lt stageWOne (by simp)
  have wD := stageW_le_of_lt stageWOdd (by simp)
  have wT := stageW_le_of_lt stageWPolar (by simp)
  have wTD := stageW_le_of_lt stageWPolarDeriv (by simp)
  interval_cases s <;> simp only [profileStageRow, opProfExact, opStageErr, opStageSize]
  · exact (opProfile_colsNear wS
      (opKernel_sum_abs_pradEntry_sub_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_one gS.near
        (gS.abs_le_two_pow wS))
      (opKernel_sum_abs_pradRow_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_one gS.size)).mono
      (by norm_num [opCapPradOne]) (by norm_num [opCapPradOne])
  · exact (opProfile_colsNear wT
      (opKernel_sum_abs_ppolEntry_sub_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_polar gT.near
        (gT.abs_le_two_pow wT))
      (opKernel_sum_abs_ppolRow_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_polar gT.size)).mono
      (by norm_num [opCapPradPolar]) (by norm_num [opCapPradPolar])
  · exact (opProfile_colsNear wS
      (opKernel_sum_abs_pswEntry_sub_le _ _ (fun _ _ ↦ le_rfl) opStagePsw_one gS.near
        (gS.abs_le_two_pow wS))
      (opKernel_sum_abs_pswRow_le _ _ (fun _ _ ↦ le_rfl) opStagePsw_one gS.size)).mono
      (by norm_num [opCapPswOne]) (by norm_num [opCapPswOne])
  · exact (opProfile_colsNear wD
      (opKernel_sum_abs_pradEntry_sub_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_odd gD.near
        (gD.abs_le_two_pow wD))
      (opKernel_sum_abs_pradRow_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_odd gD.size)).mono
      (by norm_num [opCapPradOdd]) (by norm_num [opCapPradOdd])
  · exact (opProfile_colsNear wTD
      (opKernel_sum_abs_ppolEntry_sub_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_polarDeriv
        gTD.near (gTD.abs_le_two_pow wTD))
      (opKernel_sum_abs_ppolRow_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_polarDeriv
        gTD.size)).mono
      (by norm_num [opCapPradPolarDeriv]) (by norm_num [opCapPradPolarDeriv])
  · exact (opProfile_colsNear wD
      (opKernel_sum_abs_pswEntry_sub_le _ _ (fun _ _ ↦ le_rfl) opStagePsw_odd gD.near
        (gD.abs_le_two_pow wD))
      (opKernel_sum_abs_pswRow_le _ _ (fun _ _ ↦ le_rfl) opStagePsw_odd gD.size)).mono
      (by norm_num [opCapPswOdd]) (by norm_num [opCapPswOdd])

/-! ### The profile part of a record at a node -/

/-- **The profile part of the row program of a stored odd field at any node with sound
words.** For a record `K` of the odd program with the base `residualBase N lit F r` (every
mesh parameter `N`, literal `lit`, number of fields `F` and shift `r`: the records of the
inverse fields, of the eigenfunction and of the trial), a node index `a` and an angle `β`,
which need not be a node of a mesh, such that the four families of the profile are near their
words at the node (`ProfileModesAt` with the `700` rows of the profile) and the words of the
node are sound at `β` (`WordsSoundAt`, for any number of frequencies and any tolerance):

* the entries `17 ≤ s < 23` of the list of stages of the node are the packed rows of the
  integers `profileStageRow N lit a s`, in the slots of the profile;
* these integers are at most `2^121` in absolute value, and `121 + 70` is at most the slot
  width;
* over `2^80` they lie within `November.opStageErr s` of the exact stages
  `profileStageReals November.profile β s` in the sum over the `350` columns, and the exact
  stages are at most `November.opStageSize s` in that sum;
* the two words of the node are node words of `β`.

These are the hypotheses `hstP`, `hbP`, `hwP`, `hcP` and `hw` of `RowKernel.residualRowsNear`.
The stages of the profile need no kernel check for a new node: the even family checked the
rows of the profile once, with weights that hold at every node. The first four parts use the
four records alone; the last uses the sound words alone. -/
theorem RowKernel.profileStages_of_modesNear (K : RowKernel) {N lit F r : ℕ}
    (hK : K.base = residualBase N lit F r) {a : ℕ} {β : ℝ}
    (hm : ProfileModesAt opKernel.N₁ N lit a β) {G u : ℕ}
    (hnode : WordsSoundAt N lit a β G u) :
    (∀ s, 17 ≤ s → s < 23 →
        (K.stageList a).getD s 0 = zPack K.base.v K.base.K (profileStageRow N lit a s)) ∧
      (∀ s, 17 ≤ s → s < 23 → ∀ k < K.base.K, |profileStageRow N lit a s k| ≤ 2 ^ 121) ∧
      121 + 70 ≤ K.base.v ∧
      (∀ s, 17 ≤ s → s < 23 → ColsNear 80 (fun l : Fin 350 ↦ profileStageRow N lit a s l)
        (profileStageReals November.profile β s) (opStageErr s) (opStageSize s)) ∧
      NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β) := by
  have h : K.base.SameProfileData opKernel := by
    rw [hK]
    exact residualBase_sameProfileData N lit F r
  have eN : K.base.N = N := congrArg OperatorKernel.N hK
  have el : K.base.lit = lit := congrArg OperatorKernel.lit hK
  have ev : K.base.v = 224 := congrArg OperatorKernel.v hK
  have hm' : ProfileModesAt opKernel.N₁ K.base.N K.base.lit a β := by
    rw [eN, el]
    exact hm
  have spec : ∀ s, 17 ≤ s → s < 23 →
      (K.base.stageList a).getD s 0 = zPack K.base.v K.base.K (profileStageRow N lit a s) ∧
        ∀ k < K.base.K, |profileStageRow N lit a s k| ≤ 2 ^ 121 := by
    intro s h17 hs
    have h0 := profileStageRow_spec h hm' h17 hs
    rw [eN, el] at h0
    exact h0
  have hnode' : WordsSoundAt K.base.N K.base.lit a β G u := by
    rw [eN, el]
    exact hnode
  refine ⟨fun s h17 hs ↦ (K.stageListFrom_getD_eq_base a (K.laterCoef a) (K.firstCoef a) h17
      hs).trans (spec s h17 hs).1, fun s h17 hs ↦ (spec s h17 hs).2, ?_,
    fun s h17 hs ↦ colsNear_profileStageRow hm h17 hs,
    K.nodeWords_of_wordsSoundAt hnode'⟩
  rw [ev]
  norm_num

/-! ### The mesh of the even family -/

/-- **At the mesh `1410` the integers of the six stages are those of the even family**: for
every node index `a` and every stage `17 ≤ s < 23`, `profileStageRow` at the mesh `1410` with
the words `Residual.trigTableLiteral1410` is `November.opStageRow a s`. The two definitions
have the same six cases, and the mesh and the literal of `November.opKernel` are these two. -/
theorem profileStageRow_eq_opStageRow (a : ℕ) {s : ℕ} (h17 : 17 ≤ s) (hs : s < 23) :
    profileStageRow 1410 Residual.trigTableLiteral1410 a s = opStageRow a s := by
  interval_cases s <;> rfl

/-- The statement of the even family for the six stages of the profile of its record, the
cases `17 ≤ s < 23` of `November.opStageRow_spec` with the slot width and the number of slots
written out, is `profileStageRow_spec` at the record `November.opKernel` and at a node of its
mesh. -/
example (a : ℕ) {s : ℕ} (h17 : 17 ≤ s) (hs : s < 23) :
    (opKernel.stageList a).getD s 0 = zPack opKernel.v opKernel.K (opStageRow a s) ∧
      ∀ k < opKernel.K, |opStageRow a s k| ≤ 2 ^ 121 := by
  rw [← profileStageRow_eq_opStageRow a h17 hs]
  exact profileStageRow_spec ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (profileModesAt_betaNode (by decide) opKernel_wordsSound a opKernel.N₁) h17 hs

/-- The statement of the even family about the distances of the six stages of the profile,
`November.opProfStage_colsNear`, is `colsNear_profileStageRow` at a node of the mesh `1410`. -/
example (a : ℕ) {s : ℕ} (h17 : 17 ≤ s) (hs : s < 23) :
    type_of% (opProfStage_colsNear a h17 hs) := by
  rw [← profileStageRow_eq_opStageRow a h17 hs, opProfExact_eq_profileStageReals _ h17 hs]
  exact colsNear_profileStageRow
    (profileModesAt_betaNode (by norm_num) Residual.wordsSound_trigTableLiteral1410 a
      opKernel.N₁) h17 hs

end NavierStokes.Nonuniqueness.Exact.OddPrograms
