/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowsSound
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageFits

/-!
# The soundness of the row program of the residual of a stored odd field

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field
(`RowPrograms.lean`) gives three packed integers at a node `β`. The rules for (4.78) and
(4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) take them with the proposition
`ResidualRowsNear`. Under which conditions on the record of the program, on its data and on
the words of the node does the program have it, for every field and every node?

## The idea

`RowKernel.residualRowsNear_of_stages` (`RowsSound.lean`) gives the proposition from the 23
first stages of the node as packed rows with their distances from the exact stages, the
proposition `RowKernel.StagesNear`. Here `StagesNear` is proved for the stages of the program
(`exists_stagesNear_of_checks`): the seventeen stages of the fields are derived from what a
record can be tested for:

* the data rows of the field hold the coefficients of the field (`FieldRows`, `PressureRows`);
* the numbers of the ten mode families at the node are near the modes, with weights
  (`ModesNear`), and the node has node words;
* the integer `K.lam` on its grid is near the number `λ`;
* the weighted sums of the data rows against the weights pass a natural-number check with
  caps (`weightedBlockCheck`), for every field of the record: this bounds the sums that the
  stages form, so that they fit their slots, and it bounds the distances of the stages.

The six stages of the profile are those of the row program of the even family; they enter as
packed rows with their distances. The rows of the residual follow in one more step. The
statement about the stages stands apart, so that another row program on the same stages (the
leaves of the solve of (4.87), `Exact/AuxSolve/SolveRowsSound.lean`) can take it.

## Main results

* `RowKernel.exists_stagesNear_of_checks` (scope: all records with 150 angular columns; all
  stored odd fields held by the data rows; all profiles; all numbers `λ` near the integer of
  the record; all `β` with node words and mode records; all nodes and all fields of the
  record; all numbers `E s`, `Ξ s` that are at least `stageErr`, `stageSize` of the caps):
  integers `st s k` with `StagesNear`, from the checks of the weighted sums of the data and
  the six stages of the profile.
* `RowKernel.residualRowsNear` (scope: all records with 150 angular columns, one slot width
  for the stages of the fields and rows on the grid `2^-80`; all stored odd fields of the
  scale `22` held by the data rows; all profiles; all numbers `λ` near the integer of the
  record; all `β` with node words and mode records; all nodes that pass their check; all
  fields of the record): `ResidualRowsNear` for the three rows of the field at the node, with
  the distance `E' / 22²` for every `E'` that bounds `RowExpr.err1` of the three expressions
  at distances of the leaves that are at least `leafErr`. It is the first result at the stage
  numbers of the caps, followed by `residualRowsNear_of_stages`.

## Relations

`RowKernel.StagesNear`, `residualRowsNear_of_stages` (`RowsSound.lean`);
`RowKernel.stageList_getD_eq_zPack`, `stageRowFrom`, `StageFits` (`StageRows.lean`);
`stageFits_of_checks`, `stageRowFrom_colsNear_of_checks`, `abs_stageRowFrom_le_of_lt`,
`abs_stageRowFrom_le_of_ge`, `abs_eigenConst_le`, `abs_eigenvalueTerm_le` (`StageFits.lean`);
`abs_eigenConst_sub_le`, `stageErr`, `stageSize`, `stageReals` (`StageNear.lean`); `leafErr`,
`RowKernel.AngularNear` (`LeafNear.lean`);
`OddFields.FieldRows` (`Exact/OddFields/StageValues.lean`), `PressureRows`
(`StageExact.lean`); `ModesNear`, `weightedBlockCheck` of the even program
(`Exact/InverseResidual/OperatorStageModes.lean`, `OperatorStageChecks.lean`). The statements
for the records at a node with sound words are `RowKernel.exists_stagesNear_of_wordsSoundAt`,
which uses `exists_stagesNear_of_checks`, and `RowKernel.residualRowsNear_of_wordsSoundAt`
(`ExactCert/OddPrograms/MeshRows.lean`), which uses it and `residualRowsNear_of_stages`.

## What stays open

No record is shown to satisfy the hypotheses in this module, and `E'` is not evaluated. The
stages of the profile, the sizes, parities and distances of the stored angular rows and the
mode records of the node are hypotheses. No module calls `residualRowsNear`: the statements at
a node with sound words go through its two steps, so that the stages are derived once for
every row program; it stays as the statement of the soundness from the data of a record
alone.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.OddFields (FieldRows stageData stageCount)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE)
open NavierStokes.Nonuniqueness.Determinant (NodeWords)

namespace RowKernel

variable (K : RowKernel)

/-! ### The data of a record at a node

The hypotheses that `exists_stagesNear_of_checks` and `residualRowsNear` share: a record with
150 angular columns, a field held by the data rows of the field `j`, a profile, the words and
the mode records of the node, the number `λ`, and the caps and widths of the weighted sums of
the data. They are the variables of this section, in the order in which the two statements
take them. -/

section Checks

variable {N Kp : ℕ} (hL : K.base.L = 150)
    {B : Eigenpair.CandidateCoefficients K.base.M 150}
    (A : SpectralProfile.CandidateCoefficients N Kp) {lam β : ℝ} {a j : ℕ} (hj : j < K.base.F)
    -- the data rows
    {D d Dp dp e : ℕ} (hrows : FieldRows B D K.base.w d (K.rad j) (K.sw j))
    (hprows : PressureRows B Dp K.base.w dp (K.pr j))
    (hrad : ∀ j < K.base.F, ∀ m < K.base.M, K.rad j m < 2 ^ (K.base.w * 150))
    (hsw : ∀ j < K.base.F, ∀ m < K.base.M, K.sw j m < 2 ^ (K.base.w * 150))
    (hpr : ∀ j < K.base.F, ∀ m < K.base.M, K.pr j m < 2 ^ (K.base.w * 150))
    (hr : 1 ≤ K.base.r) (he : K.base.r + e = D + 62) (hrp : 1 ≤ K.base.rp)
    (hep : K.base.rp + e = Dp + 62) (hrw : K.base.r + 1 ≤ K.base.w)
    (hrpw : K.base.rp + 1 ≤ K.base.w) (hw62 : 62 + 1 ≤ K.base.w)
    -- the node
    (hw : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β))
    {WE WO : ℕ → ℕ → ℕ}
    (hmE : ∀ t < 5, ModesNear (K.base.M + 1) (laterMode (stageKind t)) β (K.laterCoef a t)
      (betaBiasE K.base.M) (WE t))
    (hmO : ∀ t < 5, ModesNear (K.base.M + 1) (firstMode K.base.M (stageKind t)) β
      (K.firstCoef a t) (betaBiasE K.base.M) (WO t))
    (hcE : ∀ t < 5, ∀ m < K.base.M, K.laterCoef a t m ≤ 2 * betaBiasE K.base.M)
    (hcO : ∀ t < 5, ∀ m < K.base.M, K.firstCoef a t m ≤ 2 * betaBiasE K.base.M)
    -- the number `λ`
    {δ Λ : ℝ} (hgl : 1 ≤ K.gl) (hlam' : |(K.lam : ℝ) / 2 ^ K.gl - lam| ≤ δ) (hΛ : |lam| ≤ Λ)
    -- the caps of the weighted sums of the data
    {capF : ℕ → ℕ → ℕ → ℕ → ℕ} {capQ : ℕ → ℕ → ℕ → ℕ} {C Cp : ℕ}
    (hchF : ∀ j < K.base.F, ∀ c < 3, ∀ t < 5,
      weightedBlockCheck K.base.w (stageCount K.base.M c) 150 1
        (stageData K.base.w K.base.M (K.rad j) (K.sw j) c)
        (K.sourceWeight c (WE t) (WO t)) (capF j c t) = true)
    (hchQ : ∀ j < K.base.F, ∀ t < 2,
      weightedBlockCheck K.base.w K.base.M 150 1 (K.pr j) (WE t) (capQ j t) = true)
    (hCF : ∀ j < K.base.F, ∀ c < 3, ∀ t < 5, capF j c t 0 ≤ C)
    (hCQ : ∀ j < K.base.F, ∀ t < 2, capQ j t 0 ≤ Cp)
    (hcap : ((2 ^ 62 + 1 : ℕ) : ℤ) * C + 2 ^ (K.base.r - 1) < 2 ^ (K.base.w - 1))
    (hcapp : ((2 ^ 62 + 1 : ℕ) : ℤ) * Cp + 2 ^ (K.base.rp - 1) < 2 ^ (K.base.w - 1))
    {b bp g bF bT : ℕ} (hb : K.base.w - 1 = b + K.base.r)
    (hbp : K.base.w - 1 = bp + K.base.rp)
    (hg : (484 * Λ + (484 * (δ * (1 + 1 / 2 ^ 62) + Λ / 2 ^ 62) + 1 / 2 ^ 63)) * 2 ^ 62 ≤
      (2 : ℝ) ^ g)
    (hg62 : 62 ≤ g + 1) (hwg : b + g + 3 ≤ K.base.w) (hwp : bp + 70 ≤ K.base.w)
    (hbF1 : b ≤ bF) (hbF2 : bp + 5 ≤ bF) (hbT : g + b ≤ bT + 62)

include hL hj hrows hprows hrad hsw hpr hr he hrp hep hrw hrpw hw62 hw hmE hmO hcE hcO hgl hlam'
  hΛ hchF hchQ hCF hCQ hcap hcapp hb hbp hg hg62 hwg hwp hbF1 hbF2 hbT

/-- **The 23 stages of a field at a node are packed rows near the exact stages, from the
checks of the data.** For a record `K` with 150 angular columns; a stored odd field `B` whose
coefficients the rows of the field `j` of the record hold on the grids `2^-D`, `2^-Dp`
(`hrows`, `hprows`); a profile `A`; a number `λ` within `δ` of the integer of the record over
its grid, with `|λ| ≤ Λ`; an angle `β` with node words at the node `a` (`hw`) and with the
numbers of the ten mode families at `a` near the modes, with weights `WE t`, `WO t` (`hmE`,
`hmO`, `hcE`, `hcO`); let

* the radial, the swirl and the pressure rows of every field of the record fit `150` slots
  (`hrad`, `hsw`, `hpr`), and the shifts `r`, `rp` of the first stages be those of the grids:
  `r + e = D + 62` and `rp + e = Dp + 62` for the grid `2^-e` of the stages (`he`, `hep`),
  with `1 ≤ r`, `1 ≤ rp`, `1 ≤ gl` and `r + 1`, `rp + 1`, `63` at most the slot width `w`
  (`hr`, `hrp`, `hgl`, `hrw`, `hrpw`, `hw62`);
* the weighted sums of the data rows of every field of the record against these weights
  pass `weightedBlockCheck` with caps at most `C` and `Cp` that leave room in the slots
  (`hchF`, `hchQ`, `hCF`, `hCQ`, `hcap`, `hcapp`), and the widths leave room for the bounds
  `2^b`, `2^bp`, `2^g`, `2^bF`, `2^bT` of the entries of the stages (`hb` to `hbT`);
* `E s`, `Ξ s`, `s < 17`, be numbers that are at least the numbers `stageErr`, `stageSize` of
  the stages of the field for the caps of the field `j` (`hEle`, `hΞle`);
* the six stages of the profile be packed rows of integers `stP s` with entries at most
  `2 ^ bP`, within `E s` of the exact stages `profileStageReals A β s` with the sizes `Ξ s`
  (`hstP`, `hbP`, `hcP`).

Then there are integers `st s k` with `StagesNear` on the grid `2^-e`, with the bounds `2^bF`,
`2^bT`, `2^bP` and the numbers `E`, `Ξ`. In the proof the seventeen stages of the field are
the integers `stageRowFrom` of the program: packed rows because the weighted sums of the data
pass their caps (`StageFits`), bounded by the same caps, and near the exact stages by
`stageRowFrom_colsNear_of_checks`; the six of the profile are the integers `stP s`. -/
theorem exists_stagesNear_of_checks
    -- the numbers of the stages of the field
    {E Ξ : ℕ → ℝ}
    (hEle : ∀ s < 17,
      stageErr e 150 (484 * (δ * (1 + 1 / 2 ^ 62) + Λ / 2 ^ 62) + 1 / 2 ^ 63) (484 * Λ)
          (fun c t ↦ (capF j c t 0 : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (e + 1))
          (fun c t ↦ (capF j c t 0 : ℝ) / 2 ^ D)
          (fun t ↦ (capQ j t 0 : ℝ) / 2 ^ (Dp + 62) + (150 : ℕ) / 2 ^ (e + 1))
          (fun t ↦ (capQ j t 0 : ℝ) / 2 ^ Dp) s ≤ E s)
    (hΞle : ∀ s < 17,
      stageSize (484 * Λ) (fun c t ↦ (capF j c t 0 : ℝ) / 2 ^ D)
          (fun t ↦ (capQ j t 0 : ℝ) / 2 ^ Dp) s ≤ Ξ s)
    -- the stages of the profile
    {stP : ℕ → ℕ → ℤ} {bP : ℕ}
    (hstP : ∀ s, 17 ≤ s → s < 23 →
      (K.stageList a).getD s 0 = zPack K.base.v K.base.K (stP s))
    (hbP : ∀ s, 17 ≤ s → s < 23 → ∀ k < K.base.K, |stP s k| ≤ 2 ^ bP)
    (hcP : ∀ s, 17 ≤ s → s < 23 → ColsNear e (fun l : Fin Kp ↦ stP s l)
      (profileStageReals A β s) (E s) (Ξ s)) :
    ∃ st : ℕ → ℕ → ℤ, K.StagesNear B A lam β a j e st bF bT bP E Ξ := by
  have hgc : |K.eigenConst a| ≤ 2 ^ g :=
    K.abs_eigenConst_le hw hgl hlam' hΛ (N := 2 ^ g) (by exact_mod_cast hg)
  have hfitS : K.StageFits a (K.laterCoef a) (K.firstCoef a) :=
    K.stageFits_of_checks hL hr hrp hw hmE hmO hcE hcO hchF hchQ hCF hCQ hcap hcapp hb hbp hgc
      hg62 hwg hwp
  have hκ := K.abs_eigenConst_sub_le hw hgl hlam' hΛ
  have hγ : |484 * lam * Real.sin β| ≤ 484 * Λ := abs_eigenvalueTerm_le hΛ β
  refine ⟨fun s ↦ if s < 17 then K.stageRowFrom a (K.laterCoef a) (K.firstCoef a) s else stP s,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [hs, ↓reduceIte]
    exact K.stageList_getD_eq_zPack hL hrw hrpw hw62 hrad hsw hpr hfitS hs
  · intro s h17 hs
    simp only [show ¬s < 17 by omega, ↓reduceIte]
    exact hstP s h17 hs
  · intro s hs k hk
    simp only [show s < 17 by omega, ↓reduceIte]
    exact K.abs_stageRowFrom_le_of_lt hL hr hrp hw hb hbp hfitS hbF1 hbF2 hs hk
  · intro s h14 hs k hk
    simp only [hs, ↓reduceIte]
    exact K.abs_stageRowFrom_le_of_ge hL hr hb hgc hfitS hbT h14 hs hk
  · intro s h17 hs k hk
    simp only [show ¬s < 17 by omega, ↓reduceIte]
    exact hbP s h17 hs k hk
  · intro s hs
    simp only [hs, ↓reduceIte]
    exact (K.stageRowFrom_colsNear_of_checks hL hrows hprows hr he hrp hep hw hκ hγ hmE hmO hcE
      hcO (hchF j hj) (hchQ j hj) hs).mono (hEle s hs) (hΞle s hs)
  · intro s h17 hs
    simp only [show ¬s < 17 by omega, ↓reduceIte]
    exact hcP s h17 hs

/-- **The three rows of a field at a node are near the rows of the residual table.** For a
record `K` with 150 angular columns, the profile size `Kp`, one slot width for all stages of
the fields (`hwt`) and rows on the grid `2^-80`; a stored odd field `B` of the scale `22` whose
coefficients the rows of the field `j` of the record hold on the grids `2^-D`, `2^-Dp`
(`hrows`, `hprows`); a profile `A`; a number `λ` within `δ` of the integer of the record over
its grid, with `|λ| ≤ Λ`; an angle `β` with node words at the node `a` (`hw`) and with the
numbers of the ten mode families at `a` near the modes, with weights `WE t`, `WO t` (`hmE`,
`hmO`, `hcE`, `hcO`); let

* the radial, the swirl and the pressure rows of every field of the record fit `150` slots
  (`hrad`, `hsw`, `hpr`), and the shifts `r`, `rp` of the first stages be those of the grids:
  `r + e = D + 62` and `rp + e = Dp + 62` for the grid `2^-e` of the stages, `e + bΛ = 160`
  for the grid `2^-bΛ` of the stored angular rows (`he`, `hep`, `hmb`), with `1 ≤ r`,
  `1 ≤ rp`, `1 ≤ gl` and `r + 1`, `rp + 1`, `63` at most the slot width `w` (`hr`, `hrp`,
  `hgl`, `hrw`, `hrpw`, `hw62`);
* the weighted sums of the data rows of every field of the record against these weights
  pass `weightedBlockCheck` with caps at most `C` and `Cp` that leave room in the slots
  (`hchF`, `hchQ`, `hCF`, `hCQ`, `hcap`, `hcapp`), and the widths leave room for the bounds
  `2^b`, `2^bp`, `2^g`, `2^bF`, `2^bT` of the entries of the stages (`hb` to `hbT`, `hwF`,
  `hwT`);
* the six stages of the profile be packed rows of integers `stP s` with bounded entries
  (`hstP`, `hbP`, `hwP`), within `EP s` of the exact stages `profileStageReals A β s`
  (`hcP`);
* the stored angular rows have the sizes, parities and distances of
  `residualRowsNear_of_stages` (`hslots`, `hgS`, `hgP`, `hlam`, `hplam`, `hN`, `hW`, `hX`);
* `E'` bound `RowExpr.err1` of the three expressions at distances `ε₁ i` of the leaves that
  are at least `leafErr` for the stage numbers `stageErr`, `stageSize` of the caps of the
  field `j` (and `EP`, `ΞP` for the profile) (`hε`), sizes `S i` at least the sizes that the
  check tests (`hSle`), and the distances and sizes of the scalars (`hE`), and an entry of a
  row be at most `2 ^ g'` by these sizes (`hSx`, `hg'`, `hfit`);
* the node pass its check (`hcheck`).

Then the three integers `K.residualRow a j k` have `ResidualRowsNear` with the scale
`22² · 2^222`, the cap of the record and the distance `E' / 22²` from the Laurent rows of
`B.rawResidualTrig A lam` at `β`, for all degrees `Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2Kp + 301` of the
table (`h₁`, `h₂`). The proof is two steps: `exists_stagesNear_of_checks` at the stage numbers
of the caps, then `residualRowsNear_of_stages`. The hypotheses about the data, the node, the
number `λ`, the caps and the widths up to `hbT` are the variables of this section. The
hypotheses `hwt` and `hwT` are about the width `wt`. No value of the odd program depends on
it; it enters through the statement of the vectors
(`OperatorKernel.scalarsOf_getD_eq_zPack`, `VectorRows.lean`), which has the stage widths of
the even program (`OperatorKernel.stageWidth`, `vecWidth`), where the stages `14` to `16` sit
in slots of the width `wt`. -/
theorem residualRowsNear {Nβ Nθ : ℕ} (hK : K.base.K = Kp) (hwt : K.base.wt = K.base.w)
    (hr₂ : K.base.r₂ = 80) (hB : B.scale = 22)
    (h₁ : 2 * N + 1 + (2 * K.base.M + 3) + 3 ≤ Nβ) (h₂ : 2 * Kp + 2 * 150 + 1 ≤ Nθ)
    (hwF : bF + 80 ≤ K.base.w) (hwT : bT + 2 ≤ K.base.wt)
    -- the stages of the profile
    {stP : ℕ → ℕ → ℤ} {bP : ℕ}
    (hstP : ∀ s, 17 ≤ s → s < 23 →
      (K.stageList a).getD s 0 = zPack K.base.v K.base.K (stP s))
    (hbP : ∀ s, 17 ≤ s → s < 23 → ∀ k < K.base.K, |stP s k| ≤ 2 ^ bP)
    (hwP : bP + 70 ≤ K.base.v) {EP ΞP : ℕ → ℝ}
    (hcP : ∀ s, 17 ≤ s → s < 23 → ColsNear e (fun l : Fin Kp ↦ stP s l)
      (profileStageReals A β s) (EP s) (ΞP s))
    -- the stored angular rows
    {bΛ : ℕ} (hmb : e + bΛ = 160) {gS gP gΛ gΛP : ℕ}
    (hslots : K.base.LeafSlots gS gP gΛ gΛP) (hgS : ∀ v < 17, K.base.gS v ≤ gS + 1)
    (hgP : ∀ v, 17 ≤ v → v < 23 → K.base.gS v ≤ gP + 1)
    (hlam : ∀ f < 13, ∀ l < K.base.L, ∀ k < K.base.nA,
      signedSlot K.base.W₂ k (K.base.lam f l) ≠ 0 → k % 2 = fieldFamilyParity f)
    (hplam : ∀ f < 7, ∀ l < K.base.K, ∀ k < K.base.nP,
      signedSlot K.base.W₂ k (K.base.plam f l) ≠ 0 → k % 2 = profileFamilyParity f)
    {A₁ P₁ : ℕ → ℤ} {η ηP : ℕ → ℝ} (hN : K.AngularNear 150 Kp bΛ A₁ η P₁ ηP)
    (hW : K.base.W₂ + 62 < K.base.W)
    (hX : K.base.nX * 2 ^ (K.base.W₂ + 61) < 2 ^ K.base.W - 1)
    -- the numbers of the rows
    {ε₁ S : ℕ → ℝ}
    (hε : ∀ i, leafErr e 150 Kp
        (fun s ↦ if s < 17 then
          stageErr e 150 (484 * (δ * (1 + 1 / 2 ^ 62) + Λ / 2 ^ 62) + 1 / 2 ^ 63) (484 * Λ)
            (fun c t ↦ (capF j c t 0 : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (e + 1))
            (fun c t ↦ (capF j c t 0 : ℝ) / 2 ^ D)
            (fun t ↦ (capQ j t 0 : ℝ) / 2 ^ (Dp + 62) + (150 : ℕ) / 2 ^ (e + 1))
            (fun t ↦ (capQ j t 0 : ℝ) / 2 ^ Dp) s
          else EP s)
        (fun s ↦ if s < 17 then
          stageSize (484 * Λ) (fun c t ↦ (capF j c t 0 : ℝ) / 2 ^ D)
            (fun t ↦ (capQ j t 0 : ℝ) / 2 ^ Dp) s
          else ΞP s)
        A₁ η P₁ ηP i ≤ ε₁ i)
    (hSle : ∀ i, (K.base.cap i : ℝ) / 2 ^ opLeafScale i ≤ S i) {E' : ℝ}
    (hE : ∀ k : Fin 3, RowExpr.err1 ε₁ S opScalarErr opScalarSize (velExprOf Kp k) ≤ E')
    {g' : ℕ} (hg' : g' + 1 < K.base.W) (hfit : K.base.nX * 2 ^ g' < 2 ^ K.base.W - 1)
    (hSx : ∀ k : Fin 3, 2 ^ 222 * RowExpr.size S opScalarSize (velExprOf Kp k) ≤
      (2 : ℝ) ^ g')
    (hcheck : K.rowCheck a = true) :
    ResidualRowsNear Nβ Nθ K.base.W (22 ^ 2 * 2 ^ 222) K.base.capX
      (fun k ↦ K.residualRow a j k) B A lam β (E' / 22 ^ 2) := by
  refine (K.exists_stagesNear_of_checks hL A hj hrows hprows hrad hsw hpr hr he hrp hep hrw hrpw
    hw62 hw hmE hmO hcE hcO hgl hlam' hΛ hchF hchQ hCF hCQ hcap hcapp hb hbp hg hg62 hwg hwp hbF1
    hbF2 hbT ?hEle ?hΞle hstP hbP ?hcP).elim fun st hst ↦
    K.residualRowsNear_of_stages hL hK hwt hr₂ B A hB h₁ h₂ hj hw hst hwF hwT hwP hmb hslots hgS
      hgP hlam hplam hN hW hX hε hSle hE hg' hfit hSx hcheck
  case hEle => exact fun s hs ↦ le_of_eq (ite_eq_left hs).symm
  case hΞle => exact fun s hs ↦ le_of_eq (ite_eq_left hs).symm
  case hcP =>
    intro s h17 hs
    simp only [show ¬s < 17 by omega, ↓reduceIte]
    exact hcP s h17 hs

end Checks

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
