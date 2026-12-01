/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.Correction
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.NodeRecords
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ProgramSound
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.VelocityRowSound
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularNear
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.ProfileStages
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.Records
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The rows of a family of stored odd fields at a node with sound words

## Motivation

The rules for (4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, p. 43)
need, at the period nodes `a π / (2N)` of a mesh `N` and at nodes that are not nodes of a
mesh, the rows of the residual and of the weighted velocity of three families of stored odd
fields: the eigenfunction, the 25 odd inverse fields and the trial of (4.87). The soundness
theorems of the two row programs ask the same facts of each family. Which of them are specific
to a family, which hold for the three at once, and which depend on the node?

## The idea

The three records differ only in their data rows, the number of their fields, the shift of
their first stages and the integer that stands for `λ`: at the mesh `N` with the literal `lit`
of words, each is a record `meshKernel N lit F r rad sw pr lam gl`. The profile and its
stages, the stored angular rows, the slot widths and the caps of the rows are shared. So the
instance layer is written once, for every record that is a `meshKernel`. A family supplies
three things, none of which reads the mesh.

* `CappedRows`: its data rows have 150 slots, the shift `r` leaves room in the slots
  (`84 ≤ r ≤ 223`), and the weighted sums of the data rows against the weights of the mode
  families at a node pass their kernel checks with caps `capV c t`, `capP t` that are at most
  `C`, `Cp`, where `(2^62 + 1) C + 2^(r-1) < 2^223` and the same for `Cp`.
* For a field of the family: the records `FieldRows` and `PressureRows` of its coefficients on
  the grids `2^-D`, `2^-Dp` with `r + 80 = D + 62 = Dp + 62`.
* `LamNear`: the integer `lam` over `2^gl` is within `δ` of the number `λ`, `|λ| ≤ Λ`, and the
  node constant of the eigenvalue term is at most `2^g`, with `61 ≤ g`; the fits of the stages
  ask `g + 2 ≤ r`.

Everything else is discharged here from two facts about the node index `a` and an angle `β`:
the words of the node are sound at `β` on the frequencies up to `2 · 300 + 3`
(`WordsSoundAt N lit a β (2 * 300 + 3) 1`), and the four families of the profile are near
their words at the node (`ProfileModesAt` with the `700` rows of the profile). Then the node
has node words and the records of the ten mode families; the six stages of the profile are
packed rows of the integers `profileStageRow N lit a s`, with the numbers of the even family,
which depend on no node; the stored angular rows have their records. The widths of the entries
of the stages are `223 - r` bits, `228 - r` with the factor `22` of the pressure and
`223 - r + g` for the eigenvalue term. The angle need not be a node of a mesh. At a node of a
mesh `N > 0` whose literal has sound words (`WordsSound N lit`) the two facts hold at
`β = betaNode N a`, so the statements for a mesh are cases.

The statements are about a record `K` with `K = meshKernel N lit F r rad sw pr lam gl`, so
that a family states its corollaries for its own record, by `rfl`, with no change of a
statement. A mesh enters a corollary through two facts: `0 < N` and the soundness of its
words, which is a theorem for each of the meshes `1410` and `2008`.

## Main results

* `eigenRowKernel_eq_meshKernel`, `inverseRowKernel_eq_meshKernel`,
  `auxiliaryRowKernel_eq_meshKernel` (scope: every mesh and literal): the three records of the
  November data are records `meshKernel` (the definition is in `Records.lean`).
* `CappedRows`, `LamNear` (records): what a family supplies.
* `abs_rawEigenvalue_le`, `lamNear_rawEigenvalue` (one example: the stored eigenvalue): the
  integer `-4077108353970909` over `2^55` is the stored eigenvalue, which is at most `1/8` in
  absolute value, and the node constant is at most `2^68`: `LamNear` with the distance `0`.
* `RowKernel.abs_stageSum_add_lt_of_checks` (scope: all records, all pairs of mode families
  with words and weights): the sums of the stages of the three sources under one transform fit
  their slots, from the checks of the data rows.

For every record `K = meshKernel N lit F r rad sw pr lam gl` (scope: all `N`, `lit`, `F`, `r`,
rows, `lam`, `gl` with the hypotheses named), at every node index `a` and angle `β` with
`WordsSoundAt N lit a β (2 * 300 + 3) 1`:

* `RowKernel.wordsSoundAt_base_of_eq_meshKernel`, `modesNear_of_wordsSoundAt`: the words in
  the form of the record and the records of the ten mode families.
* `RowKernel.exists_stagesNear_of_wordsSoundAt` (conditional on the six stages of the profile;
  no kernel check of a node): integers `st s k` with `StagesNear` for the 23 stages of the
  field `j` at the angle `β`, with the bounds `2 ^ (228 - r)`, `2 ^ (223 - r + g)` of the
  entries and the grid `2^-80`. The rows of the residual below take it; it stands apart for
  the other row programs on the same stages.
* `RowKernel.residualRowsNear_of_wordsSoundAt` (conditional on the profile stages, the stored
  rows, the numbers of the error and the kernel check of the node) and
  `RowKernel.residualRowsNear_of_numbers_of_wordsSoundAt` (with `ProfileModesAt`; conditional
  on the numbers and the kernel check only): `ResidualRowsNear` for the three rows of the
  field `j` at the angle `β`.
* `RowKernel.weightedVelocityRowsNear_of_wordsSoundAt` (conditional on the distance `hε` and
  on the kernel check of the node): `VelocityRowsNear` for the three rows of the weighted
  velocity of the field `j` at `β`. It asks nothing of `lam` and nothing of the profile.

Facts of the record, at no node:

* `RowKernel.base_eq_of_eq_meshKernel`, `base_M_lt_of_eq_meshKernel`,
  `nX_mul_lt_of_eq_meshKernel`: the base of the record and two of its sizes.
* `RowKernel.velocityCap_check_of_eq_meshKernel`, `pressureCap_check_of_eq_meshKernel`,
  `rows_lt_of_eq_meshKernel`: the checks and the row lengths of `CappedRows` in the form of
  the soundness theorems.

The statements about rows have no separate form for a mesh: at a node of a mesh they are
called with `wordsSoundAt_betaNode` and `profileModesAt_betaNode`.

## Relations

`RowKernel.exists_stagesNear_of_checks`, `residualRowsNear`
(`Exact/OddPrograms/ProgramSound.lean`), `RowKernel.StagesNear`, `residualRowsNear_of_stages`
(`RowsSound.lean`),
`RowKernel.weightedVelocityRowsNear` (`VelocityRowSound.lean`), `stageSum_fit_of_check`
(`StageFits.lean`), `nodeWords_of_wordsSoundAt`, `modesNear_laterCoef`, `modesNear_firstCoef`,
`laterCoef_le`, `firstCoef_le`, `laterWeight`, `firstWeight` (`NodeRecords.lean`),
`modesNear_mergedMode` (`StageModes.lean`), `modesNear_polarMode` (`StageNear.lean`);
`November.rawEigenvalue_eq` (`Exact/Candidates/Correction.lean`);
`RowKernel.profileStages_of_modesNear`, `profileStageRow` (`ProfileStages.lean`);
`ProfileModesAt`, `profileModesAt_betaNode` (`Exact/OddPrograms/ProfileRowsEq.lean`);
`WordsSoundAt` (`NodeRecords.lean`);
`RowKernel.leafSlots_of_base_eq`, `gS_le_of_base_eq`, `gS_le_of_base_eq_of_le`,
`lam_parity_of_base_eq`, `plam_parity_of_base_eq`, `angularNear_of_base_eq`, `oddLamScale`
(`AngularNear.lean`); `meshKernel`, `residualBase`, `eigenRowKernel`, `inverseRowKernel`,
`auxiliaryRowKernel` (`Records.lean`); `FiniteRank.WordsSound`
(`Profile/FiniteRank/FactorNodes.lean`). The words of the meshes `1410` and `2008` are sound:
`Residual.wordsSound_trigTableLiteral1410` (`Exact/InverseResidual/MeshWords1410.lean`) and
`EigenResidual.wordsSound_trigTableLiteral2008` (`MeshWords2008.lean`); a family passes one
of them. The families are in `EigenRows.lean`, `EigenVelocityRows.lean`, `InverseRows.lean`,
`AuxiliaryRows.lean`: each proves `CappedRows` for its rows and states the corollaries for
its record. `CheckedRows.lean` adds the numbers of `RowNumbers.lean`. `stageFits_of_checks`
(`StageFits.lean`) has the three steps of `abs_stageSum_add_lt_of_checks` for its five
transforms.

## What stays open

Every statement about rows is conditional: the numbers of the error of a row and the kernel
check of a node are hypotheses, and no node is checked here. At a node that is not a node of a
mesh the sound words and the four records of the profile are hypotheses too.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)
open NavierStokes.Nonuniqueness.Determinant (betaNode NodeWords)
open NavierStokes.Nonuniqueness.Exact.OddFields (FieldRows stageData stageCount)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE)

/-! ### The three records of the November data are records `meshKernel` -/

/-- The record of the eigenfunction at the mesh `N` with the words `lit` is a record
`meshKernel` with one field and the shift `109`, for every mesh, literal, integer `lam` and
grid. -/
theorem eigenRowKernel_eq_meshKernel (N lit : ℕ) (lam : ℤ) (gl : ℕ) :
    eigenRowKernel N lit lam gl =
      meshKernel N lit 1 109 (fun _ ↦ eigenRad) (fun _ ↦ eigenSw) (fun _ ↦ eigenPr) lam gl :=
  rfl

/-- The record of the odd inverse fields `j₀, …, j₀ + F - 1` at the mesh `N` with the words
`lit` is a record `meshKernel` with `F` fields and the shift `93`, for every mesh, literal,
integer `lam` and grid. -/
theorem inverseRowKernel_eq_meshKernel (N lit : ℕ) (lam : ℤ) (gl j₀ F : ℕ) :
    inverseRowKernel N lit lam gl j₀ F =
      meshKernel N lit F 93 (fun j ↦ rad (Nat.add j₀ j)) (fun j ↦ sw (Nat.add j₀ j))
        (fun j ↦ pr (Nat.add j₀ j)) lam gl := rfl

/-- The record of the trial at the mesh `N` with the words `lit` is a record `meshKernel` with
one field and the shift `93`, for every mesh, literal, integer `lam` and grid. -/
theorem auxiliaryRowKernel_eq_meshKernel (N lit : ℕ) (lam : ℤ) (gl : ℕ) :
    auxiliaryRowKernel N lit lam gl =
      meshKernel N lit 1 93 (fun _ ↦ auxiliaryRad) (fun _ ↦ auxiliarySw)
        (fun _ ↦ auxiliaryPr) lam gl := rfl

/-! ### What a family supplies -/

/-- **The data rows of a family of `F` fields with the caps of their weighted sums**, for the
shift `r` of the first stages. The rows of every field have 150 slots of 224 bits; the shift
leaves room for the entries of the stages (`84 ≤ r ≤ 223`); the weighted sums of the radial,
polar and swirl data under the five transforms and of the pressure rows, with the natural
weights of the mode families at a node of a mesh with sound words, pass their kernel checks
with the caps `capV c t` and `capP t`; and the caps are at most `C` and `Cp`, which leave room
in a slot. Nothing here depends on a node or on the number `λ`. -/
structure CappedRows (F r : ℕ) (rad sw pr : ℕ → ℕ → ℕ) (capV : ℕ → ℕ → ℕ) (capP : ℕ → ℕ)
    (C Cp : ℕ) : Prop where
  /-- A radial row has 150 slots of 224 bits. -/
  rad_lt : ∀ j < F, ∀ m < 300, rad j m < 2 ^ (224 * 150)
  /-- A swirl row has 150 slots of 224 bits. -/
  sw_lt : ∀ j < F, ∀ m < 300, sw j m < 2 ^ (224 * 150)
  /-- A pressure row has 150 slots of 224 bits. -/
  pr_lt : ∀ j < F, ∀ m < 300, pr j m < 2 ^ (224 * 150)
  /-- The shift leaves 80 bits above an entry of a stage of the pressure times `22`. -/
  le_shift : 84 ≤ r
  /-- A rounded stage fits a slot of 224 bits. -/
  shift_le : r ≤ 223
  /-- The weighted sums of the radial data pass their caps, for the five transforms. -/
  radial : ∀ j < F, ∀ t < 5,
    weightedBlockCheck 224 (stageCount 300 0) 150 1 (stageData 224 300 (rad j) (sw j) 0)
      (mergedCoef 300 (laterWeight 1 t) (firstWeight 300 1 t)) (fun _ ↦ capV 0 t) = true
  /-- The weighted sums of the polar data pass their caps, for the five transforms. -/
  polar : ∀ j < F, ∀ t < 5,
    weightedBlockCheck 224 (stageCount 300 1) 150 1 (stageData 224 300 (rad j) (sw j) 1)
      (polarStageWeight 300 (laterWeight 1 t) (firstWeight 300 1 t)) (fun _ ↦ capV 1 t) = true
  /-- The weighted sums of the swirl data pass their caps, for the five transforms. -/
  swirl : ∀ j < F, ∀ t < 5,
    weightedBlockCheck 224 (stageCount 300 2) 150 1 (stageData 224 300 (rad j) (sw j) 2)
      (laterWeight 1 t) (fun _ ↦ capV 2 t) = true
  /-- The weighted sums of the pressure rows pass their caps, for the value and the
  derivative. -/
  pressure : ∀ j < F, ∀ t < 2,
    weightedBlockCheck 224 300 150 1 (pr j) (laterWeight 1 t) (fun _ ↦ capP t) = true
  /-- The caps of the velocity data are at most `C`. -/
  capV_le : ∀ c < 3, ∀ t < 5, capV c t ≤ C
  /-- The caps of the pressure rows are at most `Cp`. -/
  capP_le : ∀ t < 2, capP t ≤ Cp
  /-- A sum of a stage of the velocity fits its slot with the rounding offset. -/
  fit : ((2 ^ 62 + 1 : ℕ) : ℤ) * C + 2 ^ (r - 1) < 2 ^ (224 - 1)
  /-- A sum of a stage of the pressure fits its slot with the rounding offset. -/
  pfit : ((2 ^ 62 + 1 : ℕ) : ℤ) * Cp + 2 ^ (r - 1) < 2 ^ (224 - 1)

/-- **The integer of a record near a number `λ`, with the size of the node constant.** The
integer `lam` over `2^gl`, `gl ≥ 1`, is within `δ` of the real number `lamR`, which is at most
`Λ` in absolute value, and the node constant `484 λ sin β` of the eigenvalue term on the grid
`2^-62`, with its rounding, is at most `2^g`, where `61 ≤ g`. -/
structure LamNear (lam : ℤ) (gl : ℕ) (lamR δ Λ : ℝ) (g : ℕ) : Prop where
  /-- The grid of the integer is at least `2^-1`. -/
  one_le_gl : 1 ≤ gl
  /-- The integer over its grid is within `δ` of the number. -/
  near : |(lam : ℝ) / 2 ^ gl - lamR| ≤ δ
  /-- The number is at most `Λ` in absolute value. -/
  abs_le : |lamR| ≤ Λ
  /-- The node constant of the eigenvalue term on the grid `2^-62` is at most `2^g`. -/
  const_le : (484 * Λ + (484 * (δ * (1 + 1 / 2 ^ 62) + Λ / 2 ^ 62) + 1 / 2 ^ 63)) * 2 ^ 62 ≤
    (2 : ℝ) ^ g
  /-- The product of the node constant with an entry of a stage can be rounded by 62 bits. -/
  le_g : 61 ≤ g

/-! ### The stored eigenvalue -/

/-- The stored eigenvalue is at most `1/8` in absolute value. -/
theorem abs_rawEigenvalue_le : |November.rawEigenvalue| ≤ 1 / 8 := by
  rw [November.rawEigenvalue_eq, abs_le]
  constructor <;> norm_num

/-- **The integer `-4077108353970909` on the grid `2^-55` is the stored eigenvalue**: the
record `LamNear` with the distance `0` and the bound `1/8`, for which the node constant of the
eigenvalue term, `(484/8 + 484/(8 · 2^62) + 2^-63) 2^62`, is at most `2^68`. One example; the
records of the three families at the stored eigenvalue use it. -/
theorem lamNear_rawEigenvalue :
    LamNear (-4077108353970909) 55 November.rawEigenvalue 0 (1 / 8) 68 where
  one_le_gl := by norm_num
  near := by
    have e : ((-4077108353970909 : ℤ) : ℝ) / 2 ^ 55 = November.rawEigenvalue := by
      rw [November.rawEigenvalue_eq]
      push_cast
      rfl
    rw [e, sub_self, abs_zero]
  abs_le := abs_rawEigenvalue_le
  const_le := by norm_num
  le_g := by norm_num

namespace RowKernel

/-! ### The fits of the stages of one transform, for every record -/

/-- **The sums of the stages of the three sources under one transform fit their slots, from
checks of the data rows.** For every record `K` and two mode families with the numbers `cE`,
`cO` at the bias `betaBiasE M` and the natural weights `WE`, `WO` on `M + 1` rows
(`ModesNear`), at most twice the bias on the rows `m < M`: if for every field `j` the checks of
the data rows of the three sources with the weights `K.sourceWeight c WE WO` pass with caps at
most `C`, and `(2^62 + 1) C + 2^(r-1) < 2^(w-1)`, then the sums of the radial, of the polar and
of the swirl stage of every field fit a slot with the rounding offset. These are the fields
`rad`, `pol`, `sw` of `StageFits` at one transform; no fact about the number `λ` is used. -/
theorem abs_stageSum_add_lt_of_checks (K : RowKernel) {β : ℝ} {κE κO : ℕ → ℝ → ℝ}
    {cE cO WE WO : ℕ → ℕ}
    (hE : ModesNear (K.base.M + 1) κE β cE (betaBiasE K.base.M) WE)
    (hO : ModesNear (K.base.M + 1) κO β cO (betaBiasE K.base.M) WO)
    (hcE : ∀ m < K.base.M, cE m ≤ 2 * betaBiasE K.base.M)
    (hcO : ∀ m < K.base.M, cO m ≤ 2 * betaBiasE K.base.M)
    {capF : ℕ → ℕ → ℕ → ℕ} {C : ℕ}
    (hcF : ∀ j < K.base.F, ∀ c < 3,
      weightedBlockCheck K.base.w (stageCount K.base.M c) 150 1
        (stageData K.base.w K.base.M (K.rad j) (K.sw j) c) (K.sourceWeight c WE WO)
        (capF j c) = true)
    (hCF : ∀ j < K.base.F, ∀ c < 3, capF j c 0 ≤ C)
    (hcap : ((2 ^ 62 + 1 : ℕ) : ℤ) * C + 2 ^ (K.base.r - 1) < 2 ^ (K.base.w - 1)) :
    (∀ j < K.base.F, ∀ l < 150,
        |stageSum K.base.w (stageCount K.base.M 0) (betaBiasE K.base.M)
            (mergedCoef K.base.M cE cO)
            (stageData K.base.w K.base.M (K.rad j) (K.sw j) 0) l| + 2 ^ (K.base.r - 1) <
          2 ^ (K.base.w - 1)) ∧
      (∀ j < K.base.F, ∀ l < 150,
        |stageSum K.base.w (stageCount K.base.M 1) (polarBias K.base.M)
            (polarCoef K.base.M cE cO)
            (stageData K.base.w K.base.M (K.rad j) (K.sw j) 1) l| + 2 ^ (K.base.r - 1) <
          2 ^ (K.base.w - 1)) ∧
      ∀ j < K.base.F, ∀ l < 150,
        |stageSum K.base.w (stageCount K.base.M 2) (betaBiasE K.base.M) cE
            (stageData K.base.w K.base.M (K.rad j) (K.sw j) 2) l| + 2 ^ (K.base.r - 1) <
          2 ^ (K.base.w - 1) :=
  ⟨fun j hj ↦ stageSum_fit_of_check
      (modesNear_mergedMode (hE.mono (Nat.le_add_right _ 1))
        (hO.mono (Nat.le_add_right _ 1))).coef_le
      (hcF j hj 0 (by norm_num)) (by norm_num) (hCF j hj 0 (by norm_num)) hcap,
    fun j hj ↦ stageSum_fit_of_check (modesNear_polarMode hE hO hcE hcO).coef_le
      (hcF j hj 1 (by norm_num)) (by norm_num) (hCF j hj 1 (by norm_num)) hcap,
    fun j hj ↦ stageSum_fit_of_check (hE.mono (Nat.le_add_right _ 1)).coef_le
      (hcF j hj 2 (by norm_num)) (by norm_num) (hCF j hj 2 (by norm_num)) hcap⟩

variable {K : RowKernel} {N lit F r : ℕ} {rad sw pr : ℕ → ℕ → ℕ} {lam : ℤ} {gl : ℕ}

/-! ### The record and the node -/

/-- The base of a record `meshKernel` of the mesh `N` with the words `lit` is
`residualBase N lit F r`: the hypothesis of the statements about the profile stages and the
stored angular rows. -/
theorem base_eq_of_eq_meshKernel (hK : K = meshKernel N lit F r rad sw pr lam gl) :
    K.base = residualBase N lit F r := by
  subst hK
  rfl

/-- A record `meshKernel` has fewer than `2^14` radial modes. -/
theorem base_M_lt_of_eq_meshKernel (hK : K = meshKernel N lit F r rad sw pr lam gl) :
    K.base.M < 2 ^ 14 := by
  subst hK
  exact (by norm_num : (300 : ℕ) < 2 ^ 14)

/-- The words of a node that are sound at an angle `β` on the frequencies up to `2 · 300 + 3`,
for the mesh parameter and the literal of a record `meshKernel`, in the form in which the
statements about the record read them: with the projections of its base. The angle is any
real number. -/
theorem wordsSoundAt_base_of_eq_meshKernel (hK : K = meshKernel N lit F r rad sw pr lam gl)
    {a : ℕ} {β : ℝ} (hnode : WordsSoundAt N lit a β (2 * 300 + 3) 1) :
    WordsSoundAt K.base.N K.base.lit a β (2 * K.base.M + 3) 1 := by
  subst hK
  rw [show (meshKernel N lit F r rad sw pr lam gl).base.M = 300 from rfl]
  exact hnode

/-- **The records of the ten mode families at a node with sound words**, for a record
`meshKernel`, a node index `a` and an angle `β` at which the words of the node are sound on
the frequencies up to `2 · 300 + 3`: the numbers of the two families under the five transforms
have the natural weights `laterWeight 1 t`, `firstWeight M 1 t` at the angle `β`, and are at
most twice the bias. These are the hypotheses `hmE`, `hmO`, `hcE`, `hcO` of
`RowKernel.exists_stagesNear_of_checks`. The angle need not be a node of a mesh. -/
theorem modesNear_of_wordsSoundAt (hK : K = meshKernel N lit F r rad sw pr lam gl) {a : ℕ}
    {β : ℝ} (hnode : WordsSoundAt N lit a β (2 * 300 + 3) 1) :
    (∀ t < 5, ModesNear (K.base.M + 1) (laterMode (stageKind t)) β
        (K.laterCoef a t) (betaBiasE K.base.M) (laterWeight 1 t)) ∧
      (∀ t < 5, ModesNear (K.base.M + 1) (firstMode K.base.M (stageKind t)) β
        (K.firstCoef a t) (betaBiasE K.base.M) (firstWeight K.base.M 1 t)) ∧
      (∀ t < 5, ∀ m < K.base.M, K.laterCoef a t m ≤ 2 * betaBiasE K.base.M) ∧
      ∀ t < 5, ∀ m < K.base.M, K.firstCoef a t m ≤ 2 * betaBiasE K.base.M := by
  have hb := wordsSoundAt_base_of_eq_meshKernel hK hnode
  have hM := base_M_lt_of_eq_meshKernel hK
  exact ⟨K.modesNear_laterCoef le_rfl hM hb.modes, K.modesNear_firstCoef le_rfl hM hb.modes,
    fun t ht m hm ↦ K.laterCoef_le a hM t ht m hm.le,
    fun t ht m hm ↦ K.firstCoef_le a hM t ht m hm.le⟩

-- The fit of the entries of a leaf compares `2003 · 2^285` with `2^640`, above the default
-- limit `256` up to which a power is evaluated.
set_option exponentiation.threshold 1024 in
/-- **A leaf of a record `meshKernel` with entries of absolute value at most `2^(224 + 61)`
fits the slots of the rows**: `2003 · 2^285 < 2^640 - 1`, the hypothesis under which the check
of the kernel reads the sum of the absolute values of a packed leaf. -/
theorem nX_mul_lt_of_eq_meshKernel (hK : K = meshKernel N lit F r rad sw pr lam gl) :
    K.base.nX * 2 ^ (K.base.W₂ + 61) < 2 ^ K.base.W - 1 := by
  subst hK
  unfold OperatorKernel.nX
  rw [show (meshKernel N lit F r rad sw pr lam gl).base.L = 150 from rfl,
    show (meshKernel N lit F r rad sw pr lam gl).base.K = 350 from rfl,
    show (meshKernel N lit F r rad sw pr lam gl).base.W₂ = 224 from rfl,
    show (meshKernel N lit F r rad sw pr lam gl).base.W = 640 from rfl]
  norm_num

/-! ### The checks of the data, in the form of the soundness theorems -/

variable {capV : ℕ → ℕ → ℕ} {capP : ℕ → ℕ} {C Cp : ℕ}

/-- The weighted sums of the radial, polar and swirl data of a record `meshKernel` pass their
caps, for the weights of the mode families at a mesh node and the five transforms: the checks
of `CappedRows` in the form `hchF` of `RowKernel.exists_stagesNear_of_checks`. -/
theorem velocityCap_check_of_eq_meshKernel (hK : K = meshKernel N lit F r rad sw pr lam gl)
    (hD : CappedRows F r rad sw pr capV capP C Cp) : ∀ j < K.base.F, ∀ c < 3, ∀ t < 5,
    weightedBlockCheck K.base.w (stageCount K.base.M c) 150 1
      (stageData K.base.w K.base.M (K.rad j) (K.sw j) c)
      (K.sourceWeight c (laterWeight 1 t) (firstWeight 300 1 t)) (fun _ ↦ capV c t) = true := by
  subst hK
  intro j hj c hc t ht
  interval_cases c
  · exact hD.radial j hj t ht
  · exact hD.polar j hj t ht
  · exact hD.swirl j hj t ht

/-- The weighted sums of the pressure rows of a record `meshKernel` pass their caps: the
checks of `CappedRows` in the form `hchQ` of `RowKernel.exists_stagesNear_of_checks`. -/
theorem pressureCap_check_of_eq_meshKernel (hK : K = meshKernel N lit F r rad sw pr lam gl)
    (hD : CappedRows F r rad sw pr capV capP C Cp) : ∀ j < K.base.F, ∀ t < 2,
    weightedBlockCheck K.base.w K.base.M 150 1 (K.pr j) (laterWeight 1 t) (fun _ ↦ capP t) =
      true := by
  subst hK
  exact hD.pressure

/-- The data rows of a record `meshKernel` have 150 slots of the width of the stages, for the
radial, the swirl and the pressure rows of every field: the three facts of `CappedRows` in
the forms `hrad`, `hsw`, `hpr` of `RowKernel.exists_stagesNear_of_checks`. -/
theorem rows_lt_of_eq_meshKernel (hK : K = meshKernel N lit F r rad sw pr lam gl)
    (hD : CappedRows F r rad sw pr capV capP C Cp) :
    (∀ j < K.base.F, ∀ m < K.base.M, K.rad j m < 2 ^ (K.base.w * 150)) ∧
      (∀ j < K.base.F, ∀ m < K.base.M, K.sw j m < 2 ^ (K.base.w * 150)) ∧
      ∀ j < K.base.F, ∀ m < K.base.M, K.pr j m < 2 ^ (K.base.w * 150) := by
  subst hK
  rw [show (meshKernel N lit F r rad sw pr lam gl).base.w = 224 from rfl]
  exact ⟨hD.rad_lt, hD.sw_lt, hD.pr_lt⟩

/-! ### The stages of a field -/

variable {lamR δ Λ : ℝ} {g : ℕ}

/-- **The 23 stages of a field of a record `meshKernel` at a node with sound words.** For a
node index `a` and an angle `β`, which need not be a node of a mesh, such that the words of
the node are sound at `β` on the frequencies up to `2 · 300 + 3` (`WordsSoundAt`), a family
with `CappedRows`, a stored odd field `B` whose coefficients the rows of the field `j < F` hold
on the grids `2^-D`, `2^-Dp`, `r + 80 = D + 62 = Dp + 62`, a number with `LamNear` and
`g + 2 ≤ r`, numbers `E s`, `Ξ s` that are at least `stageErr`, `stageSize` of the caps `capV`,
`capP` for `s < 17` (`hEle`, `hΞle`), and the six stages of the profile as packed rows of
integers `stP s` with entries at most `2 ^ bP`, within `E s` of the exact stages on the grid
`2^-80` with the sizes `Ξ s` (`hstP`, `hbP`, `hcP`): there are integers `st s k` with
`StagesNear` with the bounds `2 ^ (228 - r)` and `2 ^ (223 - r + g)` of the entries, on the
grid `2^-80`, at the number `lamR`. The case of `RowKernel.exists_stagesNear_of_checks` at
these records; no kernel check of a node is among the hypotheses. -/
theorem exists_stagesNear_of_wordsSoundAt (hK : K = meshKernel N lit F r rad sw pr lam gl)
    {a : ℕ} {β : ℝ} (hnode : WordsSoundAt N lit a β (2 * 300 + 3) 1)
    (hD : CappedRows F r rad sw pr capV capP C Cp)
    {B : Eigenpair.CandidateCoefficients 300 150} {j : ℕ} (hj : j < F)
    {D d Dp dp : ℕ} (hrows : FieldRows B D 224 d (rad j) (sw j))
    (hprows : PressureRows B Dp 224 dp (pr j)) (he : r + 80 = D + 62)
    (hep : r + 80 = Dp + 62) (hnum : LamNear lam gl lamR δ Λ g) (hgr : g + 2 ≤ r)
    {E Ξ : ℕ → ℝ}
    (hEle : ∀ s < 17,
      stageErr 80 150 (484 * (δ * (1 + 1 / 2 ^ 62) + Λ / 2 ^ 62) + 1 / 2 ^ 63) (484 * Λ)
          (fun c t ↦ (capV c t : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (80 + 1))
          (fun c t ↦ (capV c t : ℝ) / 2 ^ D)
          (fun t ↦ (capP t : ℝ) / 2 ^ (Dp + 62) + (150 : ℕ) / 2 ^ (80 + 1))
          (fun t ↦ (capP t : ℝ) / 2 ^ Dp) s ≤ E s)
    (hΞle : ∀ s < 17,
      stageSize (484 * Λ) (fun c t ↦ (capV c t : ℝ) / 2 ^ D)
          (fun t ↦ (capP t : ℝ) / 2 ^ Dp) s ≤ Ξ s)
    {stP : ℕ → ℕ → ℤ} {bP : ℕ}
    (hstP : ∀ s, 17 ≤ s → s < 23 →
      (K.stageList a).getD s 0 = zPack K.base.v K.base.K (stP s))
    (hbP : ∀ s, 17 ≤ s → s < 23 → ∀ k < K.base.K, |stP s k| ≤ 2 ^ bP)
    (hcP : ∀ s, 17 ≤ s → s < 23 → ColsNear 80 (fun l : Fin 350 ↦ stP s l)
      (profileStageReals November.profile β s) (E s) (Ξ s)) :
    ∃ st : ℕ → ℕ → ℤ,
      K.StagesNear B November.profile lamR β a j 80 st (228 - r) (223 - r + g) bP E Ξ := by
  obtain ⟨hmE, hmO, hcE, hcO⟩ := modesNear_of_wordsSoundAt hK hnode
  have hw := K.nodeWords_of_wordsSoundAt (wordsSoundAt_base_of_eq_meshKernel hK hnode)
  have hcF := velocityCap_check_of_eq_meshKernel hK hD
  have hcQ := pressureCap_check_of_eq_meshKernel hK hD
  have hrl := rows_lt_of_eq_meshKernel hK hD
  have h84 := hD.le_shift
  have h223 := hD.shift_le
  have h61 := hnum.le_g
  subst hK
  exact (meshKernel N lit F r rad sw pr lam gl).exists_stagesNear_of_checks (hL := rfl) (B := B)
    November.profile (j := j) hj (D := D) (d := d) (Dp := Dp) (dp := dp) (e := 80) hrows hprows
    hrl.1 hrl.2.1 hrl.2.2 (by omega : 1 ≤ r) he (by omega : 1 ≤ r) hep (by omega : r + 1 ≤ 224)
    (by omega : r + 1 ≤ 224) (by norm_num : 62 + 1 ≤ 224) hw (WE := laterWeight 1)
    (WO := firstWeight 300 1) hmE hmO hcE hcO (δ := δ) (Λ := Λ) hnum.one_le_gl hnum.near
    hnum.abs_le (capF := fun _ c t _ ↦ capV c t) (capQ := fun _ t _ ↦ capP t) (C := C)
    (Cp := Cp) hcF hcQ (fun _ _ c hc t ht ↦ hD.capV_le c hc t ht)
    (fun _ _ t ht ↦ hD.capP_le t ht) hD.fit hD.pfit (b := 223 - r) (bp := 223 - r) (g := g)
    (bF := 228 - r) (bT := 223 - r + g) (by omega : 224 - 1 = 223 - r + r)
    (by omega : 224 - 1 = 223 - r + r) hnum.const_le (by omega : 62 ≤ g + 1)
    (by omega : 223 - r + g + 3 ≤ 224) (by omega : 223 - r + 70 ≤ 224)
    (by omega : 223 - r ≤ 228 - r) (by omega : 223 - r + 5 ≤ 228 - r)
    (by omega : g + (223 - r) ≤ 223 - r + g + 62) hEle hΞle hstP hbP hcP

/-! ### The rows of the residual -/

/-- **The rows of the residual of a field of a record `meshKernel` at a node with sound
words, conditional on the profile stages, the stored rows and the numbers.** For a node index
`a` and an angle `β`, which need not be a node of a mesh, such that the words of the node are
sound at `β` on the frequencies up to `2 · 300 + 3` (`WordsSoundAt`), a family with
`CappedRows`, a stored odd field `B` of the scale `22` whose coefficients the rows of the
field `j < F` hold on the grids `2^-D`, `2^-Dp`, `r + 80 = D + 62 = Dp + 62`, and a number
with `LamNear` and `g + 2 ≤ r`, let

* the six stages of the profile at the node be packed rows of integers `stP s` with entries
  at most `2 ^ bP`, within `EP s` of the exact stages `profileStageReals profile β s` on the
  grid `2^-80`, with sizes `ΞP s` (`hstP`, `hbP`, `hwP`, `hcP`);
* the stored angular rows have the sizes `LeafSlots`, the parities of the odd family and the
  distances `AngularNear` on the grid `2^-80` (`hslots`, `hgS`, `hgP`, `hlam`, `hplam`, `hN`);
* `ε₁`, `S`, `E'`, `g'` be numbers as in `RowKernel.residualRowsNear`, for the stage numbers
  of the caps `capV`, `capP` of the family with `δ`, `Λ` (`hε`, `hSle`, `hE`, `hg'`, `hfit`,
  `hSx`);
* the node pass its kernel check (`hcheck`).

Then the three integers `K.residualRow a j k` have `ResidualRowsNear` with the scale
`22² · 2^222`, the cap of the record and the distance `E' / 22²` from the Laurent rows of
`B.rawResidualTrig profile lamR` at `β`, for all degrees `Nβ ≥ 2007`, `Nθ ≥ 1001` of the
table. -/
theorem residualRowsNear_of_wordsSoundAt {Nβ Nθ : ℕ}
    (hK : K = meshKernel N lit F r rad sw pr lam gl) {a : ℕ} {β : ℝ}
    (hnode : WordsSoundAt N lit a β (2 * 300 + 3) 1) (h₁ : 2007 ≤ Nβ) (h₂ : 1001 ≤ Nθ)
    (hD : CappedRows F r rad sw pr capV capP C Cp)
    {B : Eigenpair.CandidateCoefficients 300 150} (hB : B.scale = 22) {j : ℕ} (hj : j < F)
    {D d Dp dp : ℕ} (hrows : FieldRows B D 224 d (rad j) (sw j))
    (hprows : PressureRows B Dp 224 dp (pr j)) (he : r + 80 = D + 62)
    (hep : r + 80 = Dp + 62) (hnum : LamNear lam gl lamR δ Λ g) (hgr : g + 2 ≤ r)
    {stP : ℕ → ℕ → ℤ} {bP : ℕ}
    (hstP : ∀ s, 17 ≤ s → s < 23 →
      (K.stageList a).getD s 0 = zPack K.base.v K.base.K (stP s))
    (hbP : ∀ s, 17 ≤ s → s < 23 → ∀ k < K.base.K, |stP s k| ≤ 2 ^ bP)
    (hwP : bP + 70 ≤ K.base.v) {EP ΞP : ℕ → ℝ}
    (hcP : ∀ s, 17 ≤ s → s < 23 → ColsNear 80 (fun l : Fin 350 ↦ stP s l)
      (profileStageReals November.profile β s) (EP s) (ΞP s))
    {gS gP gΛ gΛP : ℕ} (hslots : K.base.LeafSlots gS gP gΛ gΛP)
    (hgS : ∀ v < 17, K.base.gS v ≤ gS + 1)
    (hgP : ∀ v, 17 ≤ v → v < 23 → K.base.gS v ≤ gP + 1)
    (hlam : ∀ f < 13, ∀ l < K.base.L, ∀ k < K.base.nA,
      signedSlot K.base.W₂ k (K.base.lam f l) ≠ 0 → k % 2 = fieldFamilyParity f)
    (hplam : ∀ f < 7, ∀ l < K.base.K, ∀ k < K.base.nP,
      signedSlot K.base.W₂ k (K.base.plam f l) ≠ 0 → k % 2 = profileFamilyParity f)
    {A₁ P₁ : ℕ → ℤ} {η ηP : ℕ → ℝ} (hN : K.AngularNear 150 350 80 A₁ η P₁ ηP)
    {ε₁ S : ℕ → ℝ}
    (hε : ∀ i, leafErr 80 150 350
        (fun s ↦ if s < 17 then
          stageErr 80 150 (484 * (δ * (1 + 1 / 2 ^ 62) + Λ / 2 ^ 62) + 1 / 2 ^ 63) (484 * Λ)
            (fun c t ↦ (capV c t : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (80 + 1))
            (fun c t ↦ (capV c t : ℝ) / 2 ^ D)
            (fun t ↦ (capP t : ℝ) / 2 ^ (Dp + 62) + (150 : ℕ) / 2 ^ (80 + 1))
            (fun t ↦ (capP t : ℝ) / 2 ^ Dp) s
          else EP s)
        (fun s ↦ if s < 17 then
          stageSize (484 * Λ) (fun c t ↦ (capV c t : ℝ) / 2 ^ D)
            (fun t ↦ (capP t : ℝ) / 2 ^ Dp) s
          else ΞP s)
        A₁ η P₁ ηP i ≤ ε₁ i)
    (hSle : ∀ i, (K.base.cap i : ℝ) / 2 ^ opLeafScale i ≤ S i) {E' : ℝ}
    (hE : ∀ k : Fin 3, RowExpr.err1 ε₁ S opScalarErr opScalarSize (velExprOf 350 k) ≤ E')
    {g' : ℕ} (hg' : g' + 1 < K.base.W) (hfit : K.base.nX * 2 ^ g' < 2 ^ K.base.W - 1)
    (hSx : ∀ k : Fin 3, 2 ^ 222 * RowExpr.size S opScalarSize (velExprOf 350 k) ≤
      (2 : ℝ) ^ g')
    (hcheck : K.rowCheck a = true) :
    ResidualRowsNear Nβ Nθ K.base.W (22 ^ 2 * 2 ^ 222) K.base.capX
      (fun k ↦ K.residualRow a j k) B November.profile lamR β (E' / 22 ^ 2) := by
  have hw := K.nodeWords_of_wordsSoundAt (wordsSoundAt_base_of_eq_meshKernel hK hnode)
  have hX := nX_mul_lt_of_eq_meshKernel hK
  have h84 := hD.le_shift
  have h223 := hD.shift_le
  subst hK
  refine (exists_stagesNear_of_wordsSoundAt rfl hnode hD hj hrows hprows he hep hnum hgr ?hEle
    ?hΞle hstP hbP ?hcP).elim fun st hst ↦
    (meshKernel N lit F r rad sw pr lam gl).residualRowsNear_of_stages (hL := rfl) (hK := rfl)
      (hwt := rfl) (hr₂ := rfl) B November.profile hB (h₁ := h₁) (h₂ := h₂) hj hw hst
      (by omega : 228 - r + 80 ≤ 224) (by omega : 223 - r + g + 2 ≤ 224) hwP (b := 80) rfl
      hslots hgS hgP hlam hplam hN (by norm_num : 224 + 62 < 640) hX hε hSle hE hg' hfit hSx
      hcheck
  case hEle => exact fun s hs ↦ le_of_eq (ite_eq_left hs).symm
  case hΞle => exact fun s hs ↦ le_of_eq (ite_eq_left hs).symm
  case hcP =>
    intro s h17 hs
    simp only [show ¬s < 17 by omega, ↓reduceIte]
    exact hcP s h17 hs

/-- **The rows of the residual of a field of a record `meshKernel` at a node with sound
words, conditional on the numbers and on the check of the node.** For a node index `a` and an
angle `β`, which need not be a node of a mesh, such that the words of the node are sound at
`β` on the frequencies up to `2 · 300 + 3` (`WordsSoundAt`) and the four families of the
profile are near their words at the node (`ProfileModesAt` with the `700` rows of the
profile), a family with `CappedRows`, a stored odd field `B` of the scale `22` held by the
rows of the field `j < F`, and a number with `LamNear` and `g + 2 ≤ r`: with the stages of the
profile at the node (the integers `profileStageRow N lit a`, with the numbers
`November.opStageErr`, `opStageSize` of the even family, which hold at every node) and the
stored angular rows of the records (`oddLamScale`, `opLamPScale`, distance `2^-81`), let
`ε₁ i` be at least the distance `leafErr` of the leaf `i`, `S i` at least the size of the leaf
that the check tests, `E'` a bound of `RowExpr.err1` of the three expressions and `2 ^ g'` a
bound of an entry of a row that fits its slot, and let the node pass its kernel check. Then
the three integers `K.residualRow a j k` have `ResidualRowsNear` with the scale
`22² · 2^222`, the cap of the record and the distance `E' / 22²` from the Laurent rows of
`B.rawResidualTrig profile lamR` at `β`. The numbers `ε₁`, `S`, `E'`, `g'` depend on no
node. -/
theorem residualRowsNear_of_numbers_of_wordsSoundAt {Nβ Nθ : ℕ}
    (hK : K = meshKernel N lit F r rad sw pr lam gl) {a : ℕ} {β : ℝ}
    (hnode : WordsSoundAt N lit a β (2 * 300 + 3) 1)
    (hm : ProfileModesAt November.opKernel.N₁ N lit a β) (h₁ : 2007 ≤ Nβ) (h₂ : 1001 ≤ Nθ)
    (hD : CappedRows F r rad sw pr capV capP C Cp)
    {B : Eigenpair.CandidateCoefficients 300 150} (hB : B.scale = 22) {j : ℕ} (hj : j < F)
    {D d Dp dp : ℕ} (hrows : FieldRows B D 224 d (rad j) (sw j))
    (hprows : PressureRows B Dp 224 dp (pr j)) (he : r + 80 = D + 62)
    (hep : r + 80 = Dp + 62) (hnum : LamNear lam gl lamR δ Λ g) (hgr : g + 2 ≤ r)
    {ε₁ S : ℕ → ℝ}
    (hε : ∀ i, leafErr 80 150 350
        (fun s ↦ if s < 17 then
          stageErr 80 150 (484 * (δ * (1 + 1 / 2 ^ 62) + Λ / 2 ^ 62) + 1 / 2 ^ 63) (484 * Λ)
            (fun c t ↦ (capV c t : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (80 + 1))
            (fun c t ↦ (capV c t : ℝ) / 2 ^ D)
            (fun t ↦ (capP t : ℝ) / 2 ^ (Dp + 62) + (150 : ℕ) / 2 ^ (80 + 1))
            (fun t ↦ (capP t : ℝ) / 2 ^ Dp) s
          else November.opStageErr s)
        (fun s ↦ if s < 17 then
          stageSize (484 * Λ) (fun c t ↦ (capV c t : ℝ) / 2 ^ D)
            (fun t ↦ (capP t : ℝ) / 2 ^ Dp) s
          else November.opStageSize s)
        oddLamScale (fun _ ↦ 1 / 2 ^ 81) November.opLamPScale (fun _ ↦ 1 / 2 ^ 81) i ≤ ε₁ i)
    (hSle : ∀ i, (K.base.cap i : ℝ) / 2 ^ opLeafScale i ≤ S i) {E' : ℝ}
    (hE : ∀ k : Fin 3, RowExpr.err1 ε₁ S opScalarErr opScalarSize (velExprOf 350 k) ≤ E')
    {g' : ℕ} (hg' : g' + 1 < K.base.W) (hfit : K.base.nX * 2 ^ g' < 2 ^ K.base.W - 1)
    (hSx : ∀ k : Fin 3, 2 ^ 222 * RowExpr.size S opScalarSize (velExprOf 350 k) ≤
      (2 : ℝ) ^ g')
    (hcheck : K.rowCheck a = true) :
    ResidualRowsNear Nβ Nθ K.base.W (22 ^ 2 * 2 ^ 222) K.base.capX
      (fun k ↦ K.residualRow a j k) B November.profile lamR β (E' / 22 ^ 2) := by
  have hKb := base_eq_of_eq_meshKernel hK
  obtain ⟨hstP, hbP, hwP, hcP, -⟩ := K.profileStages_of_modesNear hKb hm hnode
  exact residualRowsNear_of_wordsSoundAt hK hnode h₁ h₂ hD hB hj hrows hprows he hep hnum hgr
    hstP hbP hwP hcP (leafSlots_of_base_eq hKb) (gS_le_of_base_eq hKb)
    (gS_le_of_base_eq_of_le hKb) (lam_parity_of_base_eq hKb) (plam_parity_of_base_eq hKb)
    (angularNear_of_base_eq hKb) hε hSle hE hg' hfit hSx hcheck

/-! ### The rows of the weighted velocity -/

/-- **The rows of the weighted velocity of a field of a record `meshKernel` at a node with
sound words.** For a node index `a` and an angle `β`, which need not be a node of a mesh, such
that the words of the node are sound at `β` on the frequencies up to `2 · 300 + 3`
(`WordsSoundAt`), a family with `CappedRows`, a stored odd field `B` whose velocity
coefficients the rows of the field `j < F` hold on the grid `2^-D`, `r + 80 = D + 62`, and a
passed check `K.weightedVelocityCheck a j`: if `ε` bounds the three numbers
`weightedVelocityErr` at the caps `capV c 4` of the weighted sums of the data, with the row
sums `oddLamScale` and the distance `2^-81` of the stored angular rows, then the three
integers `K.weightedVelocityRow a j k`, over `2^80`, are within `ε` of the Laurent rows on the
window `300` of the weighted velocity tables `B.weightedVelocityTrig k` at `β`, in the sum of
absolute values over the `601` slots, with nonzero entries on the slots of the parities
`velocitySlotParity` and sums of absolute values at most the cap of the record: the
proposition `VelocityRowsNear`. The statement asks nothing of the integer `lam` of the record
and nothing of the profile: the fits of the three stages of the quotient by `cos β` come from
the checks of the data. -/
theorem weightedVelocityRowsNear_of_wordsSoundAt
    (hK : K = meshKernel N lit F r rad sw pr lam gl) {a : ℕ} {β : ℝ}
    (hnode : WordsSoundAt N lit a β (2 * 300 + 3) 1)
    (hD : CappedRows F r rad sw pr capV capP C Cp)
    {B : Eigenpair.CandidateCoefficients 300 150} {j : ℕ} (hj : j < F) {D d : ℕ}
    (hrows : FieldRows B D 224 d (rad j) (sw j)) (he : r + 80 = D + 62)
    (hcheck : K.weightedVelocityCheck a j = true) {ε : ℝ}
    (hε : ∀ c < 3, weightedVelocityErr 80 150 80
      ((capV c 4 : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (80 + 1)) ((capV c 4 : ℝ) / 2 ^ D)
      (oddLamScale (velocityFamily c)) (1 / 2 ^ 81) ≤ ε) :
    VelocityRowsNear K.base.W (2 * K.base.L) (2 ^ 80) velocitySlotParity K.base.capY
      (fun k ↦ K.weightedVelocityRow a j k) (fun k ↦ B.weightedVelocityTrig k) β ε := by
  have hKb := base_eq_of_eq_meshKernel hK
  obtain ⟨hmE, hmO, hcE, hcO⟩ := modesNear_of_wordsSoundAt hK hnode
  have hw := K.nodeWords_of_wordsSoundAt (wordsSoundAt_base_of_eq_meshKernel hK hnode)
  have hcF := velocityCap_check_of_eq_meshKernel hK hD
  have hX := nX_mul_lt_of_eq_meshKernel hK
  have hrl := rows_lt_of_eq_meshKernel hK hD
  have h84 := hD.le_shift
  have h223 := hD.shift_le
  subst hK
  obtain ⟨hfit0, hfit1, hfit2⟩ :=
    (meshKernel N lit F r rad sw pr lam gl).abs_stageSum_add_lt_of_checks (hmE 4 (by norm_num))
      (hmO 4 (by norm_num)) (hcE 4 (by norm_num)) (hcO 4 (by norm_num))
      (capF := fun _ c _ ↦ capV c 4) (C := C)
      (fun j hj c hc ↦ hcF j hj c hc 4 (by norm_num))
      (fun _ _ c hc ↦ hD.capV_le c hc 4 (by norm_num)) hD.fit
  exact (meshKernel N lit F r rad sw pr lam gl).weightedVelocityRowsNear (Kp := 350) rfl rfl
    (B := B) (j := j) hj (D := D) (d := d) (e := 80) hrows hrl.1 hrl.2.1
    (by omega : 1 ≤ r) he hw (WE := laterWeight 1 4) (WO := firstWeight 300 1 4)
    (hmE 4 (by norm_num)) (hmO 4 (by norm_num)) (hcE 4 (by norm_num)) (hcO 4 (by norm_num))
    hfit0 hfit1 hfit2 (bs := 223 - r) (by omega : 224 - 1 = 223 - r + r)
    (by omega : 223 - r + 66 ≤ 224) (capF := fun c _ ↦ capV c 4)
    (fun c hc ↦ hcF j hj c hc 4 (by norm_num)) (bΛ := 80) rfl (leafSlots_of_base_eq hKb)
    (fun c hc ↦ gS_le_of_base_eq hKb (12 + c) (by omega)) (lam_parity_of_base_eq hKb)
    (angularNear_of_base_eq hKb) (by norm_num : 224 + 62 < 640) hX hcheck hε

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
