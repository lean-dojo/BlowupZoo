/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.AuxSolve.PeriodNodeSound
public import NavierStokes.Nonuniqueness.Exact.AuxSolve.PeriodNorm
public import NavierStokes.Nonuniqueness.Exact.AuxSolve.Reduction
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodCheck
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.SolveRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightBounds
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.InstanceData

/-!
# The three norms of the residual of the solve from passing tests at the nodes of the mesh 2008

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is bounded
through the squared `L²` norms of the table part `T⁰`, of the adjoint part `A⁰` and of the
Laplacian of the stored eigenfunction. A kernel tests every node `a π / 4016` of the mesh 2008
(`periodNodeOk`). Which sums over the 8032 nodes bound the three norms once all tests pass?

## The idea

A field known through tables of the degrees `(2007, 1001)` at the scale `22` has its squared
norm bounded by `4π · 22³` times a sum over the 8032 nodes of the upper terms of the nodes
(`integral_norm_sq_le_sum_nodeUpper` at `N = 4016`, the moment record of the window `2002`),
for all integers `U a` that are at least the stored integers of the upper ends of the weights:
a lower bound of the form of the rows is asked at the nodes with `U a < 0` only. For `T⁰` the
rows of a node are the sums of the adjoint rows of the eigenfunction and the Stokes rows of
the trial, near the rows of the sum of the tables
(`auxiliaryTablePartRowsNear_of_wordsSoundAt`), and the test gives an upper bound of their
form at every node and a lower bound where the integer of the weight is negative: `U` is the
stored integer. For `A⁰` and for the Laplacian the test gives upper bounds only, so `U` is the
positive part of the stored integer, which is still an upper end; these two norms are needed
crudely.

## Main results

All at the mesh 2008 with the November moment record and the stored weights.

* `nodeRadius`: the radius of a node integral about the form of its rows.
* `betaNode_eq_mul_pi_div` (all meshes `N`, all node indices): the node `a` of the mesh `N` is
  the node `a π / (2N)` of the period rule.
* `integral_norm_sq_le_sum_weight` (scope: all fields known through tables of the degrees
  `(2007, 1001)` at the scale `22` with the parities of a velocity, all packed rows near their
  rows at the 8032 nodes, all integers `U a` that are at least the stored integers of the
  weights, all integer bounds of the forms, a lower one where `U a < 0`): the squared norm is
  at most `4π · 22³ ∑_a nodeUpper …` with the upper ends `U a / eigenWeightDen` of the weights.
  The stored integers and their positive parts are two cases.
* `tablePartRowsNear_of_checks`, `adjointRowsNear_of_checks`, `laplaceRowsNear_of_checks` (one
  example each, the November data at the mesh 2008): at a node whose checks pass, the rows of
  `T⁰`, the adjoint rows and the Laplacian rows of the eigenfunction are near the rows of
  their tables, within `11/10^13 + 4/10^13`, `11/10^13`, `4/10^13`.
* `integral_norm_sq_le_of_periodNodeOk` (one example, the November data): if every node
  `a < 8032` passes `periodNodeOk` with some words, the three norms are bounded by the three
  sums of the stored bounds of the nodes.

## Relations

`AuxSolve.integral_norm_sq_le_sum_nodeUpper`, `nodeUpper` (`Exact/AuxSolve/PeriodNorm.lean`),
`periodNodeCheck_spec` (`PeriodNodeSound.lean`), `November.isTableField_auxiliaryTablePart`,
`isTableField_auxiliaryAdjointPart`, `isTableField_laplacian_rawEigenfunction` (`Reduction.lean`),
`November.opKernel_momentSpec`, `EigenResidual.quarterPeriodWeight_le_eigenWeightUpper`,
`OddPrograms.auxiliaryTablePartRowsNear_of_wordsSoundAt`,
`eigenRowKernel_rowsNear_of_wordsSoundAt` with the numbers `err1_adjointExprOf_le`,
`size_adjointExprOf_le`, `err1_laplaceExprOf_le`, `size_laplaceExprOf_le` (`SolveRows.lean`,
any node with sound words), `solveRowExprs_adjointExprOf`, `solveRowExprs_laplaceExprOf`
(`Exact/AuxSolve/SolveRowsSound.lean`), `solveRowTables_adjointExprOf`,
`solveRowTables_laplaceExprOf` (`SolveExactRows.lean`), `wordsSoundAt_betaNode`
(`Exact/OddPrograms/NodeRecords.lean`), `profileModesAt_betaNode` (`ProfileRowsEq.lean`),
`EigenResidual.wordsSound_trigTableLiteral2008`. `ExactCert/AuxSolve/PeriodBound.lean` adds up
the sums.

## What stays open

No node is tested here and no sum is evaluated. `betaNode_eq_mul_pi_div` is a fact about the
nodes of a mesh alone and belongs next to `Determinant.betaNode`
(`Determinant/ResidualSplitNodes.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems.Spherical Finset MeasureTheory
open CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank (velocityParityθ₀ velocityParityθπ)
open NavierStokes.Nonuniqueness.Determinant (betaNode)
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.OddPrograms
open NavierStokes.Nonuniqueness.Exact.RowPairing
open NavierStokes.Nonuniqueness.Exact.November
open NavierStokes.Nonuniqueness.Exact.EigenResidual

/-- **The radius of a node integral about the form of its rows**, for rows within `ε` of the
exact rows with the cap `cap`, at the scale `22² · 2^222` and the moment record on the grid
`2^-80` with the distance `2^-81`: `3 (2 ε s + 2 ε² + s² / 2^81)`, `s = cap / (22² · 2^222)`. -/
def nodeRadius (ε : ℝ) (cap : ℕ) : ℝ :=
  3 * (ε * (cap / (22 ^ 2 * 2 ^ 222)) + cap / (22 ^ 2 * 2 ^ 222) * ε + 2 * (ε * ε) +
    1 / 2 ^ 81 * (cap / (22 ^ 2 * 2 ^ 222) * (cap / (22 ^ 2 * 2 ^ 222))))

/-- The node `a` of the mesh `N` is the node `a π / N'` of the period rule at `N' = 2N`, for
every mesh `N` and every node index `a`. -/
theorem betaNode_eq_mul_pi_div (N a : ℕ) :
    betaNode N a = a * Real.pi / ((2 * N : ℕ) : ℝ) := by
  norm_num [betaNode]

/-- A cap of at most `2^232` passes the test of the forms of the moment record of 640 bits on
the grid `2^-80`: `cap² · 2^80 ≤ 2^544 < 2^639`. -/
theorem cap_mul_cap_mul_lt {cap : ℕ} (h : cap ≤ 2 ^ 232) :
    (cap : ℤ) * cap * 2 ^ 80 < 2 ^ 639 := by
  have hc : (cap : ℤ) ≤ 2 ^ 232 := by exact_mod_cast h
  have h0 : (0 : ℤ) ≤ cap := by positivity
  calc (cap : ℤ) * cap * 2 ^ 80 ≤ 2 ^ 232 * 2 ^ 232 * 2 ^ 80 := by gcongr
    _ = 2 ^ (232 + 232 + 80) := by rw [pow_add, pow_add]
    _ < 2 ^ 639 := pow_lt_pow_right₀ (by norm_num) (by norm_num)

variable {F : ℝ^3 → ℝ^3} {p : Fin 3 → TrigPoly2 2007 1001 ℝ} {X : ℕ → ℕ → ℤ} {ε : ℝ} {cap : ℕ}

/-- **The squared norm of a field known through tables from the forms of its rows at the 8032
nodes of the mesh 2008.** Let `F` be known through tables of the degrees `(2007, 1001)` at the
scale `22`, with the parities of a velocity. At every node `a < 8032` let `X a` be three packed
rows of 640 bits near the rows of the tables on the window `1001`, at the scale `22² · 2^222`,
with a cap `cap ≤ 2^232` and the distance `ε`; let the integer `U a` be at least the stored
integer `periodWeight a` of the upper end of the weight; let `fhi a` be at least the form of
the rows with the November moment record, and `flo a` at most the form at the nodes with
`U a < 0`. Then

`∫ |F|² ≤ 4π · 22³ ∑_{a < 8032} nodeUpper (U a / eigenWeightDen) (22⁴ 2^524) e (flo a) (fhi a)`,
`e = nodeRadius ε cap`. With `U = periodWeight` the lower bounds are asked where the stored
weight is negative. With the positive parts `U a = (periodWeight a).toNat` no node asks for a
lower bound, and the bound gives away the nodes with negative weights. -/
theorem integral_norm_sq_le_sum_weight
    (hF : IsTableField 22 velocityParityθ₀ velocityParityθπ F p)
    (hcap : cap ≤ 2 ^ 232)
    (hX : ∀ a < 8032, VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) residualSlotParity cap
      (fun k ↦ X a k) p (betaNode 2008 a) ε)
    {U : ℕ → ℤ} (hU : ∀ a < 8032, periodWeight a ≤ U a) {flo fhi : ℕ → ℤ}
    (hf : ∀ a < 8032, (U a < 0 →
        flo a ≤ pairForm November.opKernel 1001 1001 (X a) (X a)) ∧
      pairForm November.opKernel 1001 1001 (X a) (X a) ≤ fhi a) :
    ∫ y, ‖F y‖ ^ 2 ≤ 4 * Real.pi * 22 ^ 3 * ∑ a ∈ range 8032,
      nodeUpper ((U a : ℝ) / eigenWeightDen)
        (22 ^ 2 * 2 ^ 222 * (22 ^ 2 * 2 ^ 222) * 2 ^ 80) (nodeRadius ε cap) (flo a) (fhi a) := by
  have h := integral_norm_sq_le_sum_nodeUpper November.opKernel (r₀ := 80)
    (by rw [show November.opKernel.W = 640 from rfl]; norm_num) opKernel_momentSpec hF
    (by norm_num) (N := 2 * 2008) (by norm_num) (T := 1001) le_rfl
    (le_of_eq (show 1001 + 1001 = November.opKernel.Tm from rfl)) (X := X) (σ := 22 ^ 2 * 2 ^ 222)
    (by positivity) (r := residualSlotParity) (cap := cap)
    (fun a ha ↦ by
      rw [show November.opKernel.W = 640 from rfl, ← betaNode_eq_mul_pi_div 2008 a]
      exact hX a ha)
    (by rw [show November.opKernel.W = 640 from rfl]; exact cap_mul_cap_mul_lt hcap)
    (wu := fun a ↦ (U a : ℝ) / eigenWeightDen)
    (fun a ha ↦ (quarterPeriodWeight_le_eigenWeightUpper a ha).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hU a ha) eigenWeightDen_pos.le))
    (flo := flo) (fhi := fhi)
    (fun a ha ↦ ⟨fun hw ↦ (hf a ha).1 (by
      by_contra h0
      exact absurd hw (not_lt.mpr (div_nonneg (by exact_mod_cast not_lt.mp h0)
        eigenWeightDen_pos.le))), (hf a ha).2⟩)
  exact h

/-- **The rows of `T⁰` at a node of the mesh 2008 whose checks pass**: the sums of the adjoint
rows of the eigenfunction and of the Stokes rows of the trial are within `11/10^13 + 4/10^13`,
in the sum of absolute values, of the rows of the tables of `T⁰` at `η = 23187/100000`, with
the cap `2^231 + 2^231`: `auxiliaryTablePartRowsNear_of_wordsSoundAt` at the two records and
the words of the mesh 2008, with the caps and the guard width of `periodNodeOk`. -/
theorem tablePartRowsNear_of_checks {a : ℕ}
    (hE : solveEigenKernel.solveLeafCheck (Nat.pow 2 92) (Nat.pow 2 240) a = true)
    (hEd : solveEigenKernel.derivGuards 96 a = true)
    (hW : solveTrialKernel.solveLeafCheck (Nat.pow 2 92) (Nat.pow 2 240) a = true)
    (hWd : solveTrialKernel.derivGuards 96 a = true)
    (hA : rowCaps solveEigenKernel (solveEigenKernel.adjointRow a 0) (Nat.pow 2 231) = true)
    (hB : rowCaps solveTrialKernel (solveTrialKernel.stokesRow a 0) (Nat.pow 2 231) = true) :
    VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) residualSlotParity
      (Nat.pow 2 231 + Nat.pow 2 231) (fun k ↦ sumRow solveEigenKernel solveTrialKernel a k)
      (auxiliaryTablePartTrig (23187 / 100000)) (betaNode 2008 a)
      (11 / 10 ^ 13 + 4 / 10 ^ 13) :=
  auxiliaryTablePartRowsNear_of_wordsSoundAt (KE := solveEigenKernel) (KW := solveTrialKernel)
    rfl rfl (wordsSoundAt_betaNode (by norm_num) wordsSound_trigTableLiteral2008 a _)
    (profileModesAt_betaNode (by norm_num) wordsSound_trigTableLiteral2008 a _) le_rfl le_rfl
    (by norm_num) le_rfl le_rfl hE hEd hW hWd hA hB

/-- **The adjoint rows at a node of the mesh 2008 whose checks pass** are within `11/10^13`, in
the sum of absolute values, of the rows of the tables of `A⁰`, with the cap `2^231` that the
test of the node checks: `eigenRowKernel_rowsNear_of_wordsSoundAt` at the adjoint family, the
words of the mesh 2008 and the caps and the guard width of `periodNodeOk`. -/
theorem adjointRowsNear_of_checks {a : ℕ}
    (hc : solveEigenKernel.solveLeafCheck (Nat.pow 2 92) (Nat.pow 2 240) a = true)
    (hd : solveEigenKernel.derivGuards 96 a = true)
    (hr : rowCaps solveEigenKernel (solveEigenKernel.adjointRow a 0) (Nat.pow 2 231) = true) :
    VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) residualSlotParity (Nat.pow 2 231)
      (fun k ↦ solveEigenKernel.adjointRow a 0 k)
      (fun k ↦ (rawEigenfunction.adjointResidualTrig profile (auxiliaryMultiplier + 1 / 2) k :
        TrigPoly2 2007 1001 ℝ)) (betaNode 2008 a) (11 / 10 ^ 13) :=
  eigenRowKernel_rowsNear_of_wordsSoundAt (K := solveEigenKernel) rfl
    (wordsSoundAt_betaNode (by norm_num) wordsSound_trigTableLiteral2008 a _)
    (profileModesAt_betaNode (by norm_num) wordsSound_trigTableLiteral2008 a _) (by norm_num)
    le_rfl le_rfl hc hd (solveRowExprs_adjointExprOf 150 350)
    (solveRowTables_adjointExprOf rawEigenfunction profile auxiliaryMultiplier (Nβ := 2007)
      (Nθ := 1001) (by norm_num) (by norm_num))
    err1_adjointExprOf_le size_adjointExprOf_le hr

/-- **The Laplacian rows at a node of the mesh 2008 whose checks pass** are within `4/10^13`
of the rows of the tables of the Laplacian of the stored eigenfunction, with the cap `2^230`:
`eigenRowKernel_rowsNear_of_wordsSoundAt` at the Laplacian family and the words of the mesh
2008. -/
theorem laplaceRowsNear_of_checks {a : ℕ}
    (hc : solveEigenKernel.solveLeafCheck (Nat.pow 2 92) (Nat.pow 2 240) a = true)
    (hd : solveEigenKernel.derivGuards 96 a = true)
    (hr : rowCaps solveEigenKernel (solveEigenKernel.laplaceRow a 0) (Nat.pow 2 230) = true) :
    VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) residualSlotParity (Nat.pow 2 230)
      (fun k ↦ solveEigenKernel.laplaceRow a 0 k)
      (fun k ↦ (rawEigenfunction.laplacianTrig profile k : TrigPoly2 2007 1001 ℝ))
      (betaNode 2008 a) (4 / 10 ^ 13) :=
  eigenRowKernel_rowsNear_of_wordsSoundAt (K := solveEigenKernel) rfl
    (wordsSoundAt_betaNode (by norm_num) wordsSound_trigTableLiteral2008 a _)
    (profileModesAt_betaNode (by norm_num) wordsSound_trigTableLiteral2008 a _) (by norm_num)
    le_rfl le_rfl hc hd (solveRowExprs_laplaceExprOf 150 350)
    (solveRowTables_laplaceExprOf rawEigenfunction profile auxiliaryMultiplier (Nβ := 2007)
      (Nθ := 1001) (by norm_num) (by norm_num))
    err1_laplaceExprOf_le size_laplaceExprOf_le hr

/-- **The three norms of the residual of the solve from passing tests at all nodes.** If every
node `a < 8032` of the mesh 2008 passes `periodNodeOk` with the words `blocks (a / 32)`, then
the squared norms of `T⁰` (at `η = 23187/100000`), of `A⁰` and of the Laplacian of the stored
eigenfunction are at most `4π · 22³` times the sums over the nodes of the upper terms at the
stored bounds: for `T⁰` with the stored upper ends of the weights, the upper bound
`periodBound … 1` of the form, the lower bound `periodBound … 0` and the radius of rows within
`11/10^13 + 4/10^13` at the cap `2^232`; for `A⁰` and the Laplacian with the positive parts of
the weights and the upper bounds `periodBound … 2`, `periodBound … 3`. The rows are near the
rows of the tables by the three statements above. -/
theorem integral_norm_sq_le_of_periodNodeOk {blocks : ℕ → List ℕ}
    (hall : ∀ a < 8032, periodNodeOk (blocks (a / 32)) a = true) :
    (∫ y, ‖auxiliaryTablePart (23187 / 100000) y‖ ^ 2 ≤ 4 * Real.pi * 22 ^ 3 *
        ∑ a ∈ range 8032, nodeUpper ((periodWeight a : ℝ) / eigenWeightDen)
          (22 ^ 2 * 2 ^ 222 * (22 ^ 2 * 2 ^ 222) * 2 ^ 80)
          (nodeRadius (11 / 10 ^ 13 + 4 / 10 ^ 13) (Nat.pow 2 231 + Nat.pow 2 231))
          (periodBound (blocks (a / 32)) a 0) (periodBound (blocks (a / 32)) a 1)) ∧
      (∫ y, ‖auxiliaryAdjointPart y‖ ^ 2 ≤ 4 * Real.pi * 22 ^ 3 *
        ∑ a ∈ range 8032,
          nodeUpper ((((Int.toNat (periodWeight a) : ℕ) : ℤ) : ℝ) / eigenWeightDen)
            (22 ^ 2 * 2 ^ 222 * (22 ^ 2 * 2 ^ 222) * 2 ^ 80)
            (nodeRadius (11 / 10 ^ 13) (Nat.pow 2 231)) 0
            (periodBound (blocks (a / 32)) a 2)) ∧
      ∫ y, ‖PDE.laplacian rawEigenfunction.cartesianVelocity y‖ ^ 2 ≤ 4 * Real.pi * 22 ^ 3 *
        ∑ a ∈ range 8032,
          nodeUpper ((((Int.toNat (periodWeight a) : ℕ) : ℤ) : ℝ) / eigenWeightDen)
            (22 ^ 2 * 2 ^ 222 * (22 ^ 2 * 2 ^ 222) * 2 ^ 80)
            (nodeRadius (4 / 10 ^ 13) (Nat.pow 2 230)) 0
            (periodBound (blocks (a / 32)) a 3) := by
  have hs := fun a (ha : a < 8032) ↦ periodNodeCheck_spec (hall a ha)
  have hXT := fun a (ha : a < 8032) ↦
    tablePartRowsNear_of_checks (hs a ha).1.1 (hs a ha).1.2 (hs a ha).2.1.1 (hs a ha).2.1.2
      (hs a ha).2.2.1.1 (hs a ha).2.2.1.2.2
  have hXA := fun a (ha : a < 8032) ↦
    adjointRowsNear_of_checks (hs a ha).1.1 (hs a ha).1.2 (hs a ha).2.2.1.1
  have hXL := fun a (ha : a < 8032) ↦
    laplaceRowsNear_of_checks (hs a ha).1.1 (hs a ha).1.2 (hs a ha).2.2.1.2.1
  refine ⟨?_, ?_, ?_⟩
  · exact integral_norm_sq_le_sum_weight (isTableField_auxiliaryTablePart _)
      (X := fun a ↦ sumRow solveEigenKernel solveTrialKernel a)
      (by simp only [Nat.pow_eq]; norm_num) hXT (U := periodWeight) (fun _ _ ↦ le_rfl)
      (fun a ha ↦ (hs a ha).2.2.2.1)
  · exact integral_norm_sq_le_sum_weight isTableField_auxiliaryAdjointPart
      (X := fun a ↦ solveEigenKernel.adjointRow a 0) (by simp only [Nat.pow_eq]; norm_num) hXA
      (U := fun a ↦ ((Int.toNat (periodWeight a) : ℕ) : ℤ))
      (fun a _ ↦ Int.self_le_toNat (periodWeight a))
      (fun a ha ↦ ⟨fun h ↦ absurd h (not_lt.mpr (Int.natCast_nonneg _)),
        (hs a ha).2.2.2.2.1⟩)
  · exact integral_norm_sq_le_sum_weight isTableField_laplacian_rawEigenfunction
      (X := fun a ↦ solveEigenKernel.laplaceRow a 0) (by simp only [Nat.pow_eq]; norm_num) hXL
      (U := fun a ↦ ((Int.toNat (periodWeight a) : ℕ) : ℤ))
      (fun a _ ↦ Int.self_le_toNat (periodWeight a))
      (fun a ha ↦ ⟨fun h ↦ absurd h (not_lt.mpr (Int.natCast_nonneg _)),
        (hs a ha).2.2.2.2.2⟩)

end NavierStokes.Nonuniqueness.Exact.AuxSolve
