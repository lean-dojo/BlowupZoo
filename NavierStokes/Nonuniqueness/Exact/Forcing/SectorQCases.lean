/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.SectorQRule
public import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQEnclosure
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.InnerCombination
import FloatLib.Tactic.Interval

/-!
# The even family of (4.84) as a case of the statements for a row sector

## Motivation

The family of (4.84) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) has its
own programs and its own proofs for the `18` retained even eigenfunctions
(`Forcing/EvenQPrograms.lean`, `EvenQNode.lean`, `EvenQRule.lean`, `EvenQEnclosure.lean`). The
same steps are stated for every valid row sector (`Forcing/SectorQNode.lean`,
`SectorQRule.lean`). Are the statements of the even family cases of the general ones?

## The idea

Yes, and Lean checks it. Four equations say that the outputs, the panel sums and the two error
numbers of the even family are those of the sector `evenRows` with the caps `2⁵⁵`, `2⁵⁶`. With
them, each statement of the even family is proved again from the general statement, as an
`example` whose type is read from the theorem of the even family, so that no statement is
copied by hand.

## Main results

All for one example, the even sector of the November data.

* `evenQOut_eq`, `evenQPanelSum_eq`, `evenQRE_eq`, `evenQRho_eq`: the four equations.
* `abs_fieldTrig_evenRows_sub_le`: the row bound of the even sector in the form of the
  hypothesis `hf` of the general theorems.
* Six `example`s: `evenQ_node_cs`, `abs_integral_ball_evenQ_sub_le`, `evenQValue_eq_slot`,
  `evenQ_error_le` and `integral_inner_qEven_eq` follow from the general statements, and
  `evenQGramQ` is `totalGramQ evenK6Lam`.
* Two `example`s: level 8's panel sums `evenTabPanelSum`, `oddTabPanelSum` of its table kernel
  are `sectorQPanelSum` of their outputs.

## Relations

`RowSector.Valid.zeroTable_node_cs` (`Forcing/SectorQNode.lean`),
`RowSector.Valid.abs_integral_ball_sub_tabGramValue_le`, `tabGramValue_eq_signedSlot`,
`tabGramError_le_of_bounds`, `totalGramQ`, `Q_apply_eq_zero_of_notMem_ball`
(`Forcing/SectorQRule.lean`), `sectorQPanelSum` (`Forcing/SectorQPrograms.lean`),
`PDE.Analysis.integral_inner_smul_apply_eq_setIntegral` (staged). The even side: `evenQOut`,
`evenQPanelSum` (`Forcing/EvenQPrograms.lean`), `evenQRE`, `evenQRho`, `evenQ_node_cs`
(`Forcing/EvenQNode.lean`), `abs_integral_ball_evenQ_sub_le` (`Forcing/EvenQRule.lean`),
`evenQ_slot`, `evenQValue_eq_slot`, `evenQ_error_le` (`Forcing/EvenQEnclosure.lean`),
`evenQGramQ` (`Forcing/EvenQBound.lean`), `integral_inner_qEven_eq`
(`Candidates/FiniteRankBounds.lean`), `evenRows_valid`, `evenRows_nodeRow`, `evenPsiData_spec`,
`abs_fieldTrig_evenPsi_sub_le` (`Forcing/FieldRows.lean`, `NovemberFieldRows.lean`),
`evenPsi_gramAmplitude_le` (`Forcing/NovemberAmplitude.lean`). Level 8's sums are of
`Ball/QGram/EvenTableNodes.lean` and `OddTableNodes.lean`. The odd sector has no proofs of its
own: `Forcing/OddQRule.lean` applies the general statements.

## What stays open

The even modules keep their second proofs, about `230` lines. The terms of the examples can
replace them once `entryKind`, `Expansion.continuous_normalizedEntry_right`,
`RowSector.continuous_frame` and `compensation_isSin` stand below the sector modules, so that
the even modules can import these; only the node command and `evenQOut` would make the kernel
check the `80` even node modules again. `evenQ_gram_enclosure` is not derived here; it is the
assembly of the steps, as `abs_gramQOdd_sub_totalGramQ_le` is for the odd sector.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics MeasureTheory
open PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

/-! ### The four equations -/

/-- The node outputs of the even family are those of the sector `evenRows` with the even sector
data and the caps `2 ^ 55`, `2 ^ 56`. -/
theorem evenQOut_eq : evenQOut = evenRows.qOut evenPsiData (2 ^ 55) (2 ^ 56) := by
  funext p i
  unfold evenQOut RowSector.qOut sectorQNodeOut
  rw [evenRows_nodeRow]

/-- The panel sums of the even family are `sectorQPanelSum` of its outputs. -/
theorem evenQPanelSum_eq : evenQPanelSum = sectorQPanelSum 342 evenQOut := rfl

/-- The rounding of the pairings of the even family is `sectorQRE` for rows with sums of
absolute values at most `1`. -/
theorem evenQRE_eq : evenQRE = sectorQRE 1 := by
  unfold evenQRE sectorQRE
  norm_num

/-- The pointwise error of the rows of the even family is `sectorQRho` for the error
`evenRowError` and the cap `1/2`. -/
theorem evenQRho_eq : evenQRho = sectorQRho evenRowError (1 / 2) := rfl

/-- The hypothesis `hf` of the theorems for a valid row sector, for the even sector of the
November eigenvectors: the rows are within `evenRowError` of the frame components. -/
theorem abs_fieldTrig_evenRows_sub_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin 18)
    (I : Fin 3) (θ : ℝ) :
    |fieldTrig (psiModel evenPsiData (evenRows.nodeRow 0 u v % 2 ^ (80 * 1257))
        (evenRows.nodeRow 1 u v % 2 ^ (80 * 1257)) (evenRows.cwOf evenPsiNum 20 18) angA0Of
        angA1Of a) I θ -
      1 / √(2 / π) * evenRows.frame evenCoeff a (32 * u / v) θ I| ≤ evenRowError := by
  rw [evenRows_nodeRow]
  exact abs_fieldTrig_evenPsi_sub_le hv huv a I θ

/-! ### The statements of the even family from the general ones -/

/-- The node statement of the even sector, `evenQ_node_cs` (`Forcing/EvenQNode.lean`), is the
case `evenRows`, `α = 1/2`, `ω = 1` of `RowSector.Valid.zeroTable_node_cs`. -/
example : type_of% @evenQ_node_cs := by
  intro p hp i hflag a b hab
  rw [evenQOut_eq] at hflag
  rw [evenQOut_eq, evenQRE_eq, evenQRho_eq]
  exact evenRows_valid.zeroTable_node_cs evenPsiData_spec (m := 18) rfl
    (fun hv huv c I θ ↦ abs_fieldTrig_evenRows_sub_le hv huv c I θ)
    (by norm_num) (by norm_num) hp i hflag hab

/-- The rule of the even sector, `abs_integral_ball_evenQ_sub_le` (`Forcing/EvenQRule.lean`),
is the case `evenRows` of `RowSector.Valid.abs_integral_ball_sub_tabGramValue_le`, with the
bound `4500` of the amplitudes. -/
example : type_of% @abs_integral_ball_evenQ_sub_le := by
  intro hflags a b hab
  rw [evenQOut_eq] at hflags
  have h := evenRows_valid.abs_integral_ball_sub_tabGramValue_le evenPsiData_spec (m := 18) rfl
    (C := evenCoeff) (fun hv huv c I θ ↦ abs_fieldTrig_evenRows_sub_le hv huv c I θ)
    (ac := 2 ^ 55) (wc := 2 ^ 56) (α := 1 / 2) (ω := 1) (by norm_num) (by norm_num)
    (kind := fun k : Fin 1257 ↦ (evenMode k).kind) (degree := fun k ↦ (evenMode k).degree)
    (root := evenRoot) evenRows_kind evenRows_degree (fun k ↦ (congrFun evenRows_root k).symm)
    basisParameters_evenRoot evenPsi_gramAmplitude_le hflags hab
  simp only [evenQValue, evenPsiFun_eq]
  rw [evenQOut_eq, evenQRE_eq, evenQRho_eq]
  exact h

/-- The slot statement of the even family, `evenQValue_eq_slot`
(`Forcing/EvenQEnclosure.lean`), is a case of `tabGramValue_eq_signedSlot`. -/
example : type_of% @evenQValue_eq_slot := by
  intro T hT hP a b hab
  unfold evenQValue
  exact tabGramValue_eq_signedSlot (fun k hk ↦ evenQ_slot hT (by omega))
    (fun k hk ↦ hP k (by omega)) hab b.isLt

/-- The error bound of the even family, `evenQ_error_le` (`Forcing/EvenQEnclosure.lean`), is
`tabGramError_le_of_bounds` with one inequality of numbers. -/
example : type_of% @evenQ_error_le := by
  intro Va Vb ha hb
  have h1 := tabGramError_le_of_bounds (RE' := 1 / 10 ^ 12) (ρ' := 5 / 10 ^ 12) (s := 6)
    evenQRE_le evenQRho_nonneg evenQRho_le ha hb (by norm_num) (by interval)
  have h2 : ((1 : ℝ) / 10 ^ 12 + 6 * (5 / 10 ^ 12) ^ 2) * (10923 + 1280 / 2 ^ 65) +
      525 * (5 / 10 ^ 12) * 6 + 1280 * 2 ^ 24 / 2 ^ 65 +
        2 * π * (4500 * 4500 / 2 ^ 63) ≤ 274 / 10 ^ 10 := by interval
  linarith

/-- The rational entries of the even family, `evenQGramQ` (`Forcing/EvenQBound.lean`), are
`totalGramQ` for the numerators of the even eigenvalues. -/
example : evenQGramQ = totalGramQ evenK6Lam := rfl

/-- The statement of the even fields, `integral_inner_qEven_eq`
(`Candidates/FiniteRankBounds.lean`), is a case of
`PDE.Analysis.integral_inner_smul_apply_eq_setIntegral`. -/
example : type_of% @integral_inner_qEven_eq := fun _ _ _ _ ha hb ↦
  PDE.Analysis.integral_inner_smul_apply_eq_setIntegral (A := fun x ↦ ⇑(Q x))
    Q_apply_eq_zero_of_notMem_ball _ _ ha hb

/-! ### Level 8's panel sums -/

/-- Level 8's panel sum of its even table kernel is `sectorQPanelSum` of its outputs. -/
example : evenTabPanelSum = sectorQPanelSum 380 evenTabOut := rfl

/-- Level 8's panel sum of its odd table kernel is `sectorQPanelSum` of its outputs. -/
example : oddTabPanelSum = sectorQPanelSum 650 oddTabOut := rfl

end NavierStokes.Nonuniqueness.Exact.November
