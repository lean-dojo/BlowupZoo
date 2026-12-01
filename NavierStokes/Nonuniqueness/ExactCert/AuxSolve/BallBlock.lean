/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallBlockPairs
public import NavierStokes.Nonuniqueness.Exact.AuxSolve.Reduction
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallBlockPrograms
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.SolveRows
public import NavierStokes.Nonuniqueness.Exact.OddBall.TableRowSound
public import NavierStokes.Nonuniqueness.Exact.OddBall.TableWeight
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.GroupSound
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.NodeEnclosure
public import Upstream.SymLean.Numerics.BiasedRowsConcat
public import Upstream.SymLean.Numerics.PackedRowNearMul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The block of the solve at a node of the ball: what the two checks of the node give

## Motivation

The residual of the solve of the trial of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
pp. 39 and 43) needs the 25 pairings over the ball of radius `32` of the table part
`T⁰ = auxiliaryTablePart (23187/100000)` with the fields `Q ψ̄_j`. A node module of the ball
family checks two Booleans at a node `r = 32 u / v`: `solveRowsCheck` (the row program of the
two records, the sums of the table rows, the stored rows) and `solveOutputCheck` (the output of
the node kernel, the entry rows, the flag). What do the two checks say about the angular
pairing of two of the 30 fields of the block at the radius of the node, with no other
hypothesis about the table?

## The idea

The first check gives the three rows of the table of `T⁰`. The adjoint rows of the
eigenfunction and the Stokes rows of the trial are packed rows near the rows of their tables at
the angle `β = arctan (16 u / (11 v))` of the node, because the words of the node are sound
there; their sum is near the row of the tables of `T⁰`, and the factor `2^61` moves it to the
scale of the table program. The table program then gives six rows whose field is near minus
`cos² β / sin β / 2^s` times the tables, and the test of the sums bounds it. The fifteen rows
of the group `0`, side by side, are the stored number, so the kernel reads the table of `T⁰`
at the column `0` and zero tables at the columns `1` to `4`; the other groups are fifteen zero
rows. Minus the weight times the tables is minus `2^-s` times the frame components of `T⁰` on
the meridian of the node, because `T⁰` is known through its tables.

The second check gives the output, the guard of the entry rows and the flag. The node theorem
of a block, in the units of the fields, then gives every pair of entries of the block `0`
within a Cauchy-Schwarz error of `2π` times the angular integral of the pairing of the two
fields `X_k`: `X_0 = T⁰ + Q ψ̄_0`, `X_k = Q ψ̄_k` for `1 ≤ k ≤ 24` and `X_{25 + t} = Q ψ̄_t`.

## Main results

All for one example, the November data.

* `solveRowsCheck_spec`, `solveOutputCheck_spec` (all arguments): the parts of the two checks.
* `packedRowNear_solveTableRow` (all nodes with `v > 0`; the six parts of the check of the two
  records are hypotheses): the row `solveTableRow (ballWords u v) k` is a packed row near the
  row of the tables of `T⁰` at `β`, over `484 · 2^283`, with the distance `11/10^13 + 4/10^13`.
* `solveTableErr` (definition), `solveTable_sound` (all nodes with `u, v > 0`, all scales; the
  same hypotheses, the test of the sums and the size of the shifted weight): the table of the
  column `0` is sound in the sense of `OddBall.WideTableSound`, with the exact table
  `-(cos² β / sin β / 2^s)` times the tables of `T⁰`.
* `sub_zBias_slot_groupOfRows`, `storedTable_groupOfRows` (all fifteen packed rows that fit):
  the tables that the kernel reads from fifteen rows side by side. `storedTable_zeroGroup`,
  `storedTable_solveGroup_zero`, `storedTable_solveGroup_of_pos`, `storedTable_solveTabs_get`:
  the stored rows of the block of the solve meet the hypothesis `hget` of the node theorem.
* `solveRho` (definition), `solveBlockOut_rescaled_cs_of_checks` (all nodes `0 < u ≤ v`, all
  scales `s ≤ 126`, all entries `a ≤ b < 30`; the two checks, bounds of the caps and the size
  of the shifted weight are the hypotheses): the node theorem of the block of the solve.
* `solveBallShift_le` (every `p`), `shiftRight_tableWeight_solveBallShift_le` (every panel
  `p < 64` and node `i < 32` of the rule with `64` panels): the scale of a panel is at most
  `8`, and the shifted weight of a node is at most `2^92`.
* `solveBallBlock_cs` (every node `i < 32` of every panel `p < 64` whose two checks pass, all
  entries `a ≤ b < 30`): the node theorem of the family, with no other hypothesis.

## Relations

`solveBlockOut_rescaled_cs`, `columnZero`, `solveColumns`, `neg_weight_mul_eval_ballBeta_eq`
(`ExactCert/AuxSolve/BallBlockPairs.lean`); the programs of
`ExactCert/AuxSolve/BallBlockPrograms.lean` and `BallNodeCheck.lean`;
`auxiliaryTablePartRowsNear_of_wordsSoundAt` (`ExactCert/AuxSolve/SolveRows.lean`), the rows
of the table of `T⁰` at a node with sound words; `OddBall.wordsSoundAt_ballWords`,
`profileModesAt_ballWords` (`Exact/OddBall/NodeWords.lean`, `NodeModes.lean`);
`OddBall.rowTable_sound`, `WideTableSound`, `rowTableErr` (`Exact/OddBall/TableRowSound.lean`),
`abs_shiftRight_tableWeight_sub_le` (`Exact/OddBall/TableWeight.lean`);
`WideTableSound.isWideTable`, `WideTableSound.wideTableNear`, `nodeRoundErr`, `entryRowErr`,
`gramNodeU_pos` (`ExactCert/OddBall/NodeEnclosure.lean`);
`two_mul_opKernel_N₁_add_one_le`, `tableRows_eq_mk_of_eq_zero`, `tableRows_get_zero_false`,
`tableRows_get_one_true`, `tableRows_get_two_true` (`ExactCert/OddBall/GroupSound.lean`);
`CAS.Numerics.slot_packSlots_toNat_add_zBias_sub_zBias`, `PackedRowNear.natCast_mul` (staged);
`RowPairing.eval_eq_laurentEval_velocityLaurentRow`, `laurentShape_velocityLaurentRow`
(`Exact/RowPairing/NodePairing.lean`); level 8's `gramNode_spec`.
`OddBall.sub_zBias_slot_groupTables` is the case of the rows of five columns of
`sub_zBias_slot_groupOfRows`; an `example` proves it. `OddBall.columnTable_sound`
(`Exact/OddBall/ColumnTableSound.lean`) is the twin of `solveTable_sound` for a residual
column, and `OddBall.blockOut_rescaled_cs_of_groupCheck`, `ballBlockOut_cs` are the twins of
the node theorem and of its family form for the 25 residual columns. The statement of
`solveBallBlock_cs` has the form of the node hypotheses of
`BallRule.abs_integral_ball_sub_panelGramValue_le` (`Exact/BallRule/PanelRule.lean`), with the
real factor `4 ^ solveBallShift p` on the value of a pair.

## What stays open

No node is checked here, and nothing is summed over the nodes. The error functions are not
evaluated. The integral of `⟨Q ψ̄_j, T⁰⟩` over the ball is the difference of the integrals of
the pairs `(0, e_j)` and `(e_j, 25)` (`setIntegral_inner_Q_oddPsiFun_eq_sub`); the rule over
the nodes for these two pairs is not applied here.
-/

@[expose] public noncomputable section

open Real CAS.Numerics
open PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.OddBall
open NavierStokes.Nonuniqueness.Determinant (ballBeta sin_ballBeta_pos)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)
open NavierStokes.Nonuniqueness.Exact.OddPrograms (RowKernel velocityLaurentRow
  residualSlotParity eigenRowKernel auxiliaryRowKernel
  auxiliaryTablePartRowsNear_of_wordsSoundAt)
open NavierStokes.Nonuniqueness.Exact.RowPairing (eval_eq_laurentEval_velocityLaurentRow
  laurentShape_velocityLaurentRow)
open NavierStokes.Nonuniqueness.Exact.November (auxiliaryTablePart auxiliaryTablePartTrig
  isTableField_auxiliaryTablePart)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

/-! ### The parts of the two checks -/

/-- **The parts of a passed check of the rows of a node.** If `solveRowsCheck` is `true`, then
both records pass the check of their leaves and the guards of their derivative stages at the
node index `1`, the adjoint rows and the Stokes rows pass their caps, the three table rows pass
the test of their sums, and the fifteen rows of the group `0` side by side are `tab`. -/
theorem solveRowsCheck_spec {lit u v s gD capD capM capA capB capH capT tab : ℕ}
    (h : solveRowsCheck lit u v s gD capD capM capA capB capH capT tab = true) :
    ((ballEigenKernel lit).solveLeafCheck capD capM 1 = true ∧
        (ballEigenKernel lit).derivGuards gD 1 = true) ∧
      ((ballTrialKernel lit).solveLeafCheck capD capM 1 = true ∧
        (ballTrialKernel lit).derivGuards gD 1 = true) ∧
      (rowCaps (ballEigenKernel lit) ((ballEigenKernel lit).adjointRow 1 0) capA = true ∧
        rowCaps (ballTrialKernel lit) ((ballTrialKernel lit).stokesRow 1 0) capB = true) ∧
      rowSumsOk (Nat.shiftRight (tableWeight u v) s) (solveTableRow lit) capH capT = true ∧
      solveGroup lit u v s = tab := by
  simp only [solveRowsCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hE, hEd⟩, hW⟩, hWd⟩, hA⟩, hB⟩, hS⟩, hT⟩ := h
  exact ⟨⟨hE, hEd⟩, ⟨hW, hWd⟩, ⟨hA, hB⟩, hS, Nat.eq_of_beq_eq_true hT⟩

/-- **The parts of a passed check of the output of a node.** If `solveOutputCheck` is `true`,
then the output of the block on the stored rows `tab` is `out`, the slots of the unscaled
entry rows fit `56` bits, and the flag of the output is `1`. -/
theorem solveOutputCheck_spec {u v s tab out : ℕ} (h : solveOutputCheck u v s tab out = true) :
    solveBlockOut u v s tab = out ∧ entryRowsOk u v = true ∧ slot 128 930 out = 1 := by
  simp only [solveOutputCheck, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨Nat.eq_of_beq_eq_true h1, h2, Nat.eq_of_beq_eq_true h3⟩

/-! ### The rows of the column `0` -/

/-- The record of the eigenfunction at a ball node is `eigenRowKernel` at the mesh `351` and
the multiplier of the trial. By definition. -/
theorem ballEigenKernel_eq (lit : ℕ) :
    ballEigenKernel lit = eigenRowKernel 351 lit (-1419878944274035) 49 :=
  rfl

/-- The record of the trial at a ball node is `auxiliaryRowKernel` at the mesh `351` and the
mass weight on the grid `2^-62`. By definition. -/
theorem ballTrialKernel_eq (lit : ℕ) :
    ballTrialKernel lit = auxiliaryRowKernel 351 lit 1069311637092758433 62 :=
  rfl

/-- **`2^61` times the sum row of two records, in the notation of integers**: `2^61` times the
sum of the adjoint row of the first record and the Stokes row of the second at the node `a`.
For all records; by definition. It is stated for variables so that no row program is unfolded
when the two notations are compared. -/
theorem two_pow_mul_sumRow_eq (KE KW : RowKernel) (a k : ℕ) :
    Int.mul (Int.ofNat (Nat.pow 2 61)) (sumRow KE KW a k) =
      ((2 ^ 61 : ℕ) : ℤ) * (KE.adjointRow a 0 k + KW.stokesRow a 0 k) :=
  rfl

/-- The row of the table of `T⁰` in the notation of integers: `2^61` times the sum of the
adjoint row of the eigenfunction and the Stokes row of the trial. -/
theorem solveTableRow_eq (lit k : ℕ) :
    solveTableRow lit k = ((2 ^ 61 : ℕ) : ℤ) *
      ((ballEigenKernel lit).adjointRow 1 0 k + (ballTrialKernel lit).stokesRow 1 0 k) :=
  two_pow_mul_sumRow_eq (ballEigenKernel lit) (ballTrialKernel lit) 1 k

/-- The scale of the row of the table of `T⁰`: `2^61 · 22² · 2^222 = 484 · 2^283`, the scale
that the table program takes. -/
theorem solveScale_eq : ((2 ^ 61 : ℕ) : ℝ) * (22 ^ 2 * 2 ^ 222) = 484 * 2 ^ 283 := by
  have h : (2 : ℝ) ^ 283 = 2 ^ 61 * 2 ^ 222 := pow_add (2 : ℝ) 61 222
  rw [h, Nat.cast_pow, Nat.cast_ofNat]
  norm_num

/-- **The rows of the table of `T⁰` at a node of the ball.** For all nodes `r = 32 u / v` with
`v > 0` and every component `k`: if the two records with the words `ballWords u v` pass the
check of their leaves at caps `capD ≤ 2^92`, `capM ≤ 2^240` and the guards of the derivative
stages at a width `gD ≤ 104`, and the adjoint rows and the Stokes rows pass the caps `capA`
and `capB`, then the integer `solveTableRow (ballWords u v) k` is a packed row of `2003` slots
of `640` bits near the Laurent row on the window `1001` of the table `k` of
`T⁰ = auxiliaryTablePart (23187/100000)` at `β = ballBeta u v`, over the scale
`2^61 · 22² · 2^222`, with the cap `2^61 (capA + capB)` and the distance `11/10^13 + 4/10^13`.
The checks are the only hypotheses about the node: the words of `ballWords u v` are sound at
`β`, and the mode records of the profile hold there. -/
theorem packedRowNear_solveTableRow {u v gD capD capM capA capB : ℕ} (hv : 0 < v)
    (hgD : gD ≤ 104) (hcapD : capD ≤ 2 ^ 92) (hcapM : capM ≤ 2 ^ 240)
    (hE : (ballEigenKernel (ballWords u v)).solveLeafCheck capD capM 1 = true)
    (hEd : (ballEigenKernel (ballWords u v)).derivGuards gD 1 = true)
    (hW : (ballTrialKernel (ballWords u v)).solveLeafCheck capD capM 1 = true)
    (hWd : (ballTrialKernel (ballWords u v)).derivGuards gD 1 = true)
    (hA : rowCaps (ballEigenKernel (ballWords u v))
      ((ballEigenKernel (ballWords u v)).adjointRow 1 0) capA = true)
    (hB : rowCaps (ballTrialKernel (ballWords u v))
      ((ballTrialKernel (ballWords u v)).stokesRow 1 0) capB = true) (k : Fin 3) :
    PackedRowNear 640 2003 (((2 ^ 61 : ℕ) : ℝ) * (22 ^ 2 * 2 ^ 222)) (residualSlotParity k)
      (2 ^ 61 * (capA + capB)) (solveTableRow (ballWords u v) k)
      (velocityLaurentRow (auxiliaryTablePartTrig (23187 / 100000)) (ballBeta u v) 1001 k)
      (11 / 10 ^ 13 + 4 / 10 ^ 13) := by
  rw [ballEigenKernel_eq] at hE hEd hA
  rw [ballTrialKernel_eq] at hW hWd hB
  have hsum : PackedRowNear 640 (2 * 1001 + 1) (22 ^ 2 * 2 ^ 222) (residualSlotParity k)
      (capA + capB)
      ((eigenRowKernel 351 (ballWords u v) (-1419878944274035) 49).adjointRow 1 0 k +
        (auxiliaryRowKernel 351 (ballWords u v) 1069311637092758433 62).stokesRow 1 0 k)
      (velocityLaurentRow (auxiliaryTablePartTrig (23187 / 100000)) (ballBeta u v) 1001 k)
      (11 / 10 ^ 13 + 4 / 10 ^ 13) :=
    auxiliaryTablePartRowsNear_of_wordsSoundAt (N := 351) (lit := ballWords u v) (a := 1)
      (β := ballBeta u v) rfl rfl (wordsSoundAt_ballWords hv (by norm_num) (by norm_num))
      (profileModesAt_ballWords hv two_mul_opKernel_N₁_add_one_le) (Nβ := 2007) (Nθ := 1001)
      le_rfl le_rfl hgD hcapD hcapM hE hEd hW hWd hA hB k
  rw [solveTableRow_eq, ballEigenKernel_eq, ballTrialKernel_eq]
  exact hsum.natCast_mul (by positivity)

/-! ### The table of the column `0` -/

/-- **The distance of the table of the column `0` from its exact table at a node**: the
distance `rowTableErr` of the table program for the weight `cos² β / sin β / 2^s` of the node
`r = 32 u / v` at the scale `s`, the error `2` of the integer weight, the distance
`11/10^13 + 4/10^13` of the rows, their size `2^61 (capA + capB)` over the scale
`2^61 · 22² · 2^222`, and the cap `capT` of the dropped tails. -/
def solveTableErr (u v s capA capB capT : ℕ) : ℝ :=
  rowTableErr (cos (ballBeta u v) ^ 2 / sin (ballBeta u v) / 2 ^ s) 2
    (11 / 10 ^ 13 + 4 / 10 ^ 13)
    (((2 ^ 61 * (capA + capB) : ℕ) : ℝ) / (((2 ^ 61 : ℕ) : ℝ) * (22 ^ 2 * 2 ^ 222))) capT

-- The lemma compares products of powers of two up to `2 ^ 402`; they are above 256, the
-- default limit up to which a power is evaluated.
set_option exponentiation.threshold 1024 in
/-- For a shifted weight of at most `2^92` and caps of the adjoint rows and of the Stokes rows
of at most `2^232`, the weight times the cap `2^61 (capA + capB)` of the rows of the table of
`T⁰` is at most `2^402`, the size that the table program allows. -/
private theorem weight_mul_rowCap_le {Ω capA capB : ℕ} (hΩ : Ω ≤ 2 ^ 92)
    (hA : capA ≤ 2 ^ 232) (hB : capB ≤ 2 ^ 232) :
    (Ω : ℤ) * ((2 ^ 61 * (capA + capB) : ℕ) : ℤ) ≤ 2 ^ 402 := by
  have hA' : (capA : ℤ) ≤ 2 ^ 232 := by exact_mod_cast hA
  have hB' : (capB : ℤ) ≤ 2 ^ 232 := by exact_mod_cast hB
  have hΩ' : (Ω : ℤ) ≤ 2 ^ 92 := by exact_mod_cast hΩ
  have hc : ((2 ^ 61 * (capA + capB) : ℕ) : ℤ) = 2 ^ 61 * ((capA : ℤ) + capB) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add]
  have h1 : (2 : ℤ) ^ 61 * ((capA : ℤ) + capB) ≤ 2 ^ 61 * (2 ^ 232 + 2 ^ 232) :=
    mul_le_mul_of_nonneg_left (add_le_add hA' hB') (by positivity)
  have h3 : (2 : ℤ) ^ 61 * (2 ^ 232 + 2 ^ 232) ≤ 2 ^ 310 := by norm_num
  have h4 : (0 : ℤ) ≤ 2 ^ 61 * ((capA : ℤ) + capB) := by positivity
  have h5 : (2 : ℤ) ^ 92 * 2 ^ 310 = 2 ^ 402 := (pow_add (2 : ℤ) 92 310).symm
  rw [hc]
  exact (mul_le_mul hΩ' (h1.trans h3) h4 (by positivity)).trans h5.le

/-- **The table of the column `0` at a node of the ball is sound.** For all nodes
`r = 32 u / v` with `u, v > 0` and every scale `s`: under the hypotheses of
`packedRowNear_solveTableRow`, if the caps of the adjoint rows and of the Stokes rows are at
most `2^232`, the integer weight of the node shifted by `s` bits is at most `2^92`, and the
three table rows pass the test of their sums with the caps `capH ≤ 2^60` and `capT`, then
`solveTable (ballWords u v) u v s` has `WideTableSound` with the coefficient functions
`rowTableCoef` of the table program, the exact table

`-(cos² β / sin β / 2^s · p_i(β, θ))`, `β = ballBeta u v`, `p` the tables of `T⁰`,

the distance `solveTableErr u v s capA capB capT` and the bound `2 capH / 2^48` plus that
distance. It is `OddBall.rowTable_sound` at the rows of `packedRowNear_solveTableRow` and the
weight of `abs_shiftRight_tableWeight_sub_le`; a table is the series of its Laurent row. -/
theorem solveTable_sound {u v s gD capD capM capA capB capH capT : ℕ} (hu : 0 < u)
    (hv : 0 < v) (hgD : gD ≤ 104) (hcapD : capD ≤ 2 ^ 92) (hcapM : capM ≤ 2 ^ 240)
    (hcapA : capA ≤ 2 ^ 232) (hcapB : capB ≤ 2 ^ 232) (hcapH : capH ≤ 2 ^ 60)
    (hΩ : Nat.shiftRight (tableWeight u v) s ≤ 2 ^ 92)
    (hE : (ballEigenKernel (ballWords u v)).solveLeafCheck capD capM 1 = true)
    (hEd : (ballEigenKernel (ballWords u v)).derivGuards gD 1 = true)
    (hW : (ballTrialKernel (ballWords u v)).solveLeafCheck capD capM 1 = true)
    (hWd : (ballTrialKernel (ballWords u v)).derivGuards gD 1 = true)
    (hA : rowCaps (ballEigenKernel (ballWords u v))
      ((ballEigenKernel (ballWords u v)).adjointRow 1 0) capA = true)
    (hB : rowCaps (ballTrialKernel (ballWords u v))
      ((ballTrialKernel (ballWords u v)).stokesRow 1 0) capB = true)
    (hS : rowSumsOk (Nat.shiftRight (tableWeight u v) s) (solveTableRow (ballWords u v)) capH
      capT = true) :
    WideTableSound (solveTable (ballWords u v) u v s)
      (rowTableCoef (Nat.shiftRight (tableWeight u v) s) (solveTableRow (ballWords u v)))
      (fun i θ ↦ -(cos (ballBeta u v) ^ 2 / sin (ballBeta u v) / 2 ^ s *
        (auxiliaryTablePartTrig (23187 / 100000) i).eval (ballBeta u v) θ))
      (solveTableErr u v s capA capB capT)
      (2 * capH / 2 ^ 48 + solveTableErr u v s capA capB capT) := by
  have hw : 0 ≤ cos (ballBeta u v) ^ 2 / sin (ballBeta u v) / 2 ^ s :=
    div_nonneg (div_nonneg (sq_nonneg _) (sin_ballBeta_pos hu hv).le) (by positivity)
  have hfun : (fun (i : Fin 3) (θ : ℝ) ↦
      -(cos (ballBeta u v) ^ 2 / sin (ballBeta u v) / 2 ^ s *
        laurentEval (decide (i = 0)) 1001 (velocityLaurentRow
          (auxiliaryTablePartTrig (23187 / 100000)) (ballBeta u v) 1001 i) θ)) =
      fun i θ ↦ -(cos (ballBeta u v) ^ 2 / sin (ballBeta u v) / 2 ^ s *
        (auxiliaryTablePartTrig (23187 / 100000) i).eval (ballBeta u v) θ) :=
    funext fun i ↦ funext fun θ ↦ congrArg
      (fun y : ℝ ↦ -(cos (ballBeta u v) ^ 2 / sin (ballBeta u v) / 2 ^ s * y))
      (eval_eq_laurentEval_velocityLaurentRow
        (isTableField_auxiliaryTablePart (23187 / 100000)).parityθ₀ le_rfl (ballBeta u v) θ
        i).symm
  rw [← hfun]
  unfold solveTableErr solveTable
  exact rowTable_sound (Z := solveTableRow (ballWords u v))
    (fun k ↦ packedRowNear_solveTableRow hv hgD hcapD hcapM hE hEd hW hWd hA hB k)
    (fun k ↦ laurentShape_velocityLaurentRow _ _ 1001 k) solveScale_eq
    (weight_mul_rowCap_le hΩ hcapA hcapB) (abs_shiftRight_tableWeight_sub_le hu hv s) hw hS
    hcapH

/-! ### The tables that the kernel reads from fifteen rows side by side -/

/-- Fifteen rows side by side are a packing, in `15` slots of width `128 · 799`, of the natural
numbers `row (m / 3) (m % 3)` plus the bias of `799` slots of width `128`. By definition. -/
theorem groupOfRows_eq_packSlots (row : ℕ → ℕ → ℤ) :
    groupOfRows row = packSlots (128 * 799) 15 fun m ↦
      Int.toNat (Int.add (row (m / 3) (m % 3)) (zBias 128 799)) :=
  rfl

/-- **A slot of fifteen rows side by side.** For all rows `row t k`, `t < 5`, `k < 3`, that are
packed rows of `799` slots of width `128` whose entries fit: the slot `3 t + k` of width
`128 · 799` of `groupOfRows row`, as an integer, less the bias of `799` slots is the row
`row t k`. -/
theorem sub_zBias_slot_groupOfRows {row : ℕ → ℕ → ℤ}
    (hrows : ∀ t < 5, ∀ k < 3, ∃ c, row t k = zPack 128 799 c ∧ ZFits 128 799 c)
    {t k : ℕ} (ht : t < 5) (hk : k < 3) :
    Int.sub (Int.ofNat (slot (128 * 799) (3 * t + k) (groupOfRows row))) (zBias 128 799) =
      row t k := by
  have hm : 3 * t + k < 15 := by omega
  have hdiv : (3 * t + k) / 3 = t := by omega
  have hmod : (3 * t + k) % 3 = k := by omega
  have h : Int.sub (Int.ofNat (slot (128 * 799) (3 * t + k)
      (packSlots (128 * 799) 15 fun m ↦
        Int.toNat (Int.add (row (m / 3) (m % 3)) (zBias 128 799)))))
      (zBias 128 799) = row ((3 * t + k) / 3) ((3 * t + k) % 3) :=
    slot_packSlots_toNat_add_zBias_sub_zBias (W := 128) (n := 799) (F := 15) (by norm_num)
      (fun j hj ↦ hrows (j / 3) (by omega) (j % 3) (by omega)) hm
  rw [hdiv, hmod] at h
  rw [groupOfRows_eq_packSlots]
  exact h

/-- `OddBall.sub_zBias_slot_groupTables` (`ExactCert/OddBall/GroupSound.lean`), a slot of the
fifteen table rows of five residual columns, is the case of the rows `groupRow` of
`sub_zBias_slot_groupOfRows`: `groupTables` is `groupOfRows` at these rows. -/
example : type_of% @sub_zBias_slot_groupTables := by
  intro _ _ _ _ _ hrows _ _ ht hk
  exact sub_zBias_slot_groupOfRows hrows ht hk

/-- **The table that the kernel reads from fifteen rows side by side.** For all rows `row t k`
that are packed rows of `799` slots of width `128` whose entries fit, and every column `t < 5`:
the table `storedTable (groupOfRows row) t` has the cosine row `row t 0` of the component `0`,
the sine rows `row t 1`, `row t 2` of the components `1`, `2`, and three zero rows. -/
theorem storedTable_groupOfRows {row : ℕ → ℕ → ℤ}
    (hrows : ∀ t < 5, ∀ k < 3, ∃ c, row t k = zPack 128 799 c ∧ ZFits 128 799 c)
    {t : ℕ} (ht : t < 5) :
    storedTable (groupOfRows row) t = ⟨row t 0, 0, 0, row t 1, 0, row t 2⟩ := by
  have h0 := sub_zBias_slot_groupOfRows hrows ht (k := 0) (by norm_num)
  have h1 := sub_zBias_slot_groupOfRows hrows ht (k := 1) (by norm_num)
  have h2 := sub_zBias_slot_groupOfRows hrows ht (k := 2) (by norm_num)
  rw [Nat.add_zero] at h0
  simp only [storedTable, Nat.mul_eq, Nat.add_eq]
  rw [h0, h1, h2]

/-- **The five tables that the kernel reads from `zeroGroup` are zero tables.** -/
theorem storedTable_zeroGroup {t : ℕ} (ht : t < 5) : storedTable zeroGroup t = zeroTable :=
  storedTable_groupOfRows (row := fun _ _ ↦ 0)
    (fun _ _ _ _ ↦ ⟨fun _ ↦ 0, (zPack_zero 128 799).symm, isWideTable_zero.fits 0 false⟩) ht

/-- The row `0` of the column `0` of the group `0` of the block of the solve is the cosine row
of the radial component of the table of `T⁰`. -/
theorem solveGroupRow_zero_zero (lit u v s : ℕ) :
    solveGroupRow lit u v s 0 0 = (solveTable lit u v s).r0c := by
  unfold solveGroupRow
  rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true, Bool.cond_true]

/-- The row `1` of the column `0` of the group `0` is the sine row of the polar component. -/
theorem solveGroupRow_zero_one (lit u v s : ℕ) :
    solveGroupRow lit u v s 0 1 = (solveTable lit u v s).r1s := by
  unfold solveGroupRow
  rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true, show Nat.beq 1 0 = false from rfl,
    Bool.cond_false, show Nat.beq 1 1 = true from rfl, Bool.cond_true]

/-- The row `2` of the column `0` of the group `0` is the sine row of the azimuthal
component. -/
theorem solveGroupRow_zero_two (lit u v s : ℕ) :
    solveGroupRow lit u v s 0 2 = (solveTable lit u v s).r2s := by
  unfold solveGroupRow
  rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true, show Nat.beq 2 0 = false from rfl,
    Bool.cond_false, show Nat.beq 2 1 = false from rfl, Bool.cond_false]

/-- The rows of the columns `1` to `4` of the group `0` are zero rows. -/
theorem solveGroupRow_succ (lit u v s n k : ℕ) : solveGroupRow lit u v s (n + 1) k = 0 := by
  unfold solveGroupRow
  rw [show Nat.beq (n + 1) 0 = false from rfl, Bool.cond_false]

/-- **The fifteen rows of the group `0` of the block of the solve are packed rows that fit**,
if the six rows of the table of `T⁰` are: the rows of the column `0` are the cosine row of the
component `0` and the sine rows of the components `1`, `2` of that table, and the others are
zero rows. This is the hypothesis of `storedTable_groupOfRows` for the group `0`. -/
theorem exists_solveGroupRow_eq_zPack {lit u v s : ℕ} {tc₀ : Fin 3 → Bool → ℕ → ℤ}
    (hget : ∀ i τ', (solveTable lit u v s).get i τ' = zPack 128 799 (tc₀ i τ'))
    (hfit : ∀ i τ', ZFits 128 799 (tc₀ i τ')) :
    ∀ t < 5, ∀ k < 3, ∃ c, solveGroupRow lit u v s t k = zPack 128 799 c ∧ ZFits 128 799 c := by
  intro t _ k hk
  cases t with
  | zero =>
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · exact ⟨tc₀ 0 false, (solveGroupRow_zero_zero lit u v s).trans
        ((tableRows_get_zero_false _).symm.trans (hget 0 false)), hfit 0 false⟩
    · exact ⟨tc₀ 1 true, (solveGroupRow_zero_one lit u v s).trans
        ((tableRows_get_one_true _).symm.trans (hget 1 true)), hfit 1 true⟩
    · exact ⟨tc₀ 2 true, (solveGroupRow_zero_two lit u v s).trans
        ((tableRows_get_two_true _).symm.trans (hget 2 true)), hfit 2 true⟩
  | succ n =>
    exact ⟨fun _ ↦ 0, (solveGroupRow_succ lit u v s n k).trans (zPack_zero 128 799).symm,
      isWideTable_zero.fits 0 false⟩

/-- **The table that the kernel reads at the column `0` of the group `0` is the table of
`T⁰`**, if the six rows of that table are packed rows that fit. -/
theorem storedTable_solveGroup_zero {lit u v s : ℕ} {tc₀ : Fin 3 → Bool → ℕ → ℤ}
    (hget : ∀ i τ', (solveTable lit u v s).get i τ' = zPack 128 799 (tc₀ i τ'))
    (hfit : ∀ i τ', ZFits 128 799 (tc₀ i τ')) :
    storedTable (solveGroup lit u v s) 0 = solveTable lit u v s := by
  have h := storedTable_groupOfRows (exists_solveGroupRow_eq_zPack hget hfit) (t := 0)
    (by norm_num)
  rw [solveGroupRow_zero_zero, solveGroupRow_zero_one, solveGroupRow_zero_two] at h
  exact h.trans (tableRows_eq_mk_of_eq_zero (solveTable lit u v s) rfl rfl rfl).symm

/-- **The tables that the kernel reads at the columns `1` to `4` of the group `0` are zero
tables**, if the six rows of the table of `T⁰` are packed rows that fit. -/
theorem storedTable_solveGroup_of_pos {lit u v s : ℕ} {tc₀ : Fin 3 → Bool → ℕ → ℤ}
    (hget : ∀ i τ', (solveTable lit u v s).get i τ' = zPack 128 799 (tc₀ i τ'))
    (hfit : ∀ i τ', ZFits 128 799 (tc₀ i τ')) {t : ℕ} (ht0 : 0 < t) (ht : t < 5) :
    storedTable (solveGroup lit u v s) t = zeroTable := by
  have h := storedTable_groupOfRows (exists_solveGroupRow_eq_zPack hget hfit) ht
  cases t with
  | zero => exact absurd ht0 (lt_irrefl 0)
  | succ _ =>
    rw [solveGroupRow_succ, solveGroupRow_succ, solveGroupRow_succ] at h
    exact h

/-- The stored rows of the group `0` are the argument. -/
theorem solveTabs_zero (tab : ℕ) : solveTabs tab 0 = tab :=
  rfl

/-- The stored rows of every other group are fifteen zero rows. -/
theorem solveTabs_of_pos (tab : ℕ) {g : ℕ} (hg : 0 < g) : solveTabs tab g = zeroGroup := by
  cases g with
  | zero => exact absurd hg (lt_irrefl 0)
  | succ n =>
    unfold solveTabs
    rw [show Nat.beq (n + 1) 0 = false from rfl, Bool.cond_false]

/-- **The stored rows of the block of the solve meet the hypothesis of the node theorem.** If
the six rows of the table of `T⁰` at the node are the packed rows of coefficients `tc₀` that
fit, then for every column `a < 25` the rows of the table that the kernel reads from
`solveTabs (solveGroup lit u v s)` are the packed rows of `columnZero tc₀ a`: the rows of the
table of `T⁰` at the column `0` and zero rows at the others. This is the hypothesis `hget` of
`solveBlockOut_rescaled_cs`. -/
theorem storedTable_solveTabs_get {lit u v s : ℕ} {tc₀ : Fin 3 → Bool → ℕ → ℤ}
    (hget : ∀ i τ', (solveTable lit u v s).get i τ' = zPack 128 799 (tc₀ i τ'))
    (hfit : ∀ i τ', ZFits 128 799 (tc₀ i τ')) :
    ∀ a < 25, ∀ i τ',
      (storedTable (solveTabs (solveGroup lit u v s) (a / 5)) (a % 5)).get i τ' =
        zPack 128 799 (columnZero tc₀ a i τ') := by
  intro a _ i τ'
  cases a with
  | zero =>
    rw [Nat.zero_div, Nat.zero_mod, solveTabs_zero, columnZero_zero,
      storedTable_solveGroup_zero hget hfit]
    exact hget i τ'
  | succ n =>
    have h799 : zPack 128 799 (columnZero tc₀ (n + 1) i τ') = 0 := zPack_zero 128 799
    have hlt : (n + 1) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    rw [h799]
    by_cases hg : (n + 1) / 5 = 0
    · have hpos : 0 < (n + 1) % 5 := by omega
      rw [hg, solveTabs_zero, storedTable_solveGroup_of_pos hget hfit hpos hlt, zeroTable_get,
        zPack_zero]
    · rw [solveTabs_of_pos _ (Nat.pos_of_ne_zero hg), storedTable_zeroGroup hlt, zeroTable_get,
        zPack_zero]

/-! ### The node -/

/-- **The pointwise error of the rows of the entry `k` of the block of the solve at the scale
`s`, in the units of the fields**, at the node `r = 32 u / v`: `2^s` times `OddBall.blockRho`
with the error `entryRowErr s` of the entry rows and, at the column `0`, the distance
`solveTableErr u v s capA capB capT` and the bound `2 capH / 2^48` plus that distance of the
table of `T⁰`. The other columns have the zero table, with the distance `0` and the bound
`0`. -/
def solveRho (u v s capA capB capH capT k : ℕ) : ℝ :=
  2 ^ s * blockRho (entryRowErr s) (columnZero (solveTableErr u v s capA capB capT))
    (columnZero (2 * capH / 2 ^ 48 + solveTableErr u v s capA capB capT)) k

/-- **The kernel of the block of the solve at a node whose two checks pass, in the units of
the fields.** Let `r = 32 u / v` with `0 < u ≤ v`, let `s ≤ 126` be the scale, and let the caps
satisfy `gD ≤ 104`, `capD ≤ 2^92`, `capM ≤ 2^240`, `capA ≤ 2^232`, `capB ≤ 2^232`,
`capH ≤ 2^60`; let the integer weight of the node shifted by `s` bits be at most `2^92`. If
`solveRowsCheck` passes at the words `ballWords u v` with the stored rows `tab`, and
`solveOutputCheck` passes with the output `out`, then for two entries `a ≤ b < 30` the value
`K_ab = 4^s · tabPairValue 30 out a b` satisfies

`|K_ab - 2π ∫₀^π ⟨X_a, X_b⟩(point r θ 0) sin θ dθ| ≤
  RE_s + √6 (ρ_b √(K_aa + RE_s) + ρ_a √(K_bb + RE_s)) + 6 ρ_a ρ_b`,

`K_aa + RE_s ≥ 0`, `K_bb + RE_s ≥ 0` and `|K_ab| ≤ 4^s (6 · 4² + sectorQRE 4)`, with the fields
`X_k = blockField (solveColumns T⁰) 0 k` for `T⁰ = auxiliaryTablePart (23187/100000)` (that
is `X_0 = T⁰ + Q ψ̄_0`, `X_k = Q ψ̄_k` for `1 ≤ k ≤ 24`, `X_{25 + t} = Q ψ̄_t`),
`RE_s = nodeRoundErr s` and `ρ_k = solveRho u v s capA capB capH capT k`. Nothing else is
asked about the node, the table or the entry rows. The first check gives the table of the
column `0` and the stored rows (`solveTable_sound`, `storedTable_solveTabs_get`), the field
`T⁰` is known through its tables (`neg_weight_mul_eval_ballBeta_eq`), and the statement is
`solveBlockOut_rescaled_cs`. -/
theorem solveBlockOut_rescaled_cs_of_checks
    {u v s gD capD capM capA capB capH capT tab out : ℕ} (hu : 0 < u) (huv : u ≤ v)
    (hs : s ≤ 126) (hgD : gD ≤ 104) (hcapD : capD ≤ 2 ^ 92) (hcapM : capM ≤ 2 ^ 240)
    (hcapA : capA ≤ 2 ^ 232) (hcapB : capB ≤ 2 ^ 232) (hcapH : capH ≤ 2 ^ 60)
    (hΩ : Nat.shiftRight (tableWeight u v) s ≤ 2 ^ 92)
    (hrows : solveRowsCheck (ballWords u v) u v s gD capD capM capA capB capH capT tab = true)
    (hout : solveOutputCheck u v s tab out = true) {a b : ℕ} (hab : a ≤ b) (hb : b < 30) :
    |(4 : ℝ) ^ s * tabPairValue 30 out a b -
        2 * π * ∫ θ in (0 : ℝ)..π,
          ⟪blockField (solveColumns (auxiliaryTablePart (23187 / 100000))) 0 a
              (point (32 * u / v) θ 0),
            blockField (solveColumns (auxiliaryTablePart (23187 / 100000))) 0 b
              (point (32 * u / v) θ 0)⟫ * sin θ| ≤
      nodeRoundErr s + √6 *
          (solveRho u v s capA capB capH capT b *
            √(4 ^ s * tabPairValue 30 out a a + nodeRoundErr s) +
          solveRho u v s capA capB capH capT a *
            √(4 ^ s * tabPairValue 30 out b b + nodeRoundErr s)) +
        6 * solveRho u v s capA capB capH capT a * solveRho u v s capA capB capH capT b ∧
    0 ≤ 4 ^ s * tabPairValue 30 out a a + nodeRoundErr s ∧
    0 ≤ 4 ^ s * tabPairValue 30 out b b + nodeRoundErr s ∧
    |4 ^ s * tabPairValue 30 out a b| ≤ 4 ^ s * (6 * 4 ^ 2 + sectorQRE 4) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  obtain ⟨⟨hE, hEd⟩, ⟨hW, hWd⟩, ⟨hA, hB⟩, hS, hT⟩ := solveRowsCheck_spec hrows
  obtain ⟨hO, hok, hflagO⟩ := solveOutputCheck_spec hout
  have hsound := solveTable_sound hu hv hgD hcapD hcapM hcapA hcapB hcapH hΩ hE hEd hW hWd hA
    hB hS
  have hget := storedTable_solveTabs_get hsound.get hsound.fits
  rw [hT] at hget
  have hfield : ∀ i : Fin 3, ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      -(cos (ballBeta u v) ^ 2 / sin (ballBeta u v) / 2 ^ s *
        (auxiliaryTablePartTrig (23187 / 100000) i).eval (ballBeta u v) θ) =
      -(2 ^ s)⁻¹ * ⟪frame θ 0 i,
        auxiliaryTablePart (23187 / 100000) (point (32 * u / v) θ 0)⟫ := fun i θ hθ ↦
    neg_weight_mul_eval_ballBeta_eq (isTableField_auxiliaryTablePart (23187 / 100000)) hu hv
      (div_eq_inv_mul _ _) i hθ
  have hO' : blockOut u v s (solveTabs tab) 0 = out := hO
  have hflag : slot 128 930 (blockOut u v s (solveTabs tab) 0) = 1 := by
    rw [hO']
    exact hflagO
  have h := solveBlockOut_rescaled_cs hu huv hs hok hget hsound.isWideTable
    hsound.wideTableNear hfield hflag hab hb
  rw [hO'] at h
  unfold nodeRoundErr solveRho
  exact h

/-! ### The node of the family -/

/-- **The scale of every panel is at most `8`**, for every `p`: the ten listed scales are at
most `8` (a kernel check), and the scale of a panel from `10` on is `0`. -/
theorem solveBallShift_le (p : ℕ) : solveBallShift p ≤ 8 := by
  by_cases hp : p < 10
  · have h : ∀ q < 10, solveBallShift q ≤ 8 := by cega
    exact h p hp
  · have h0 : solveBallShift p = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hp)
    rw [h0]
    exact Nat.zero_le 8

/-- The test that the weight of the tables at each of the `32` nodes of the panel `p` of the
rule with `64` panels, shifted by the scale of the panel in the block of the solve, is at most
`2^92`. -/
def solvePanelWeightsOk (p : ℕ) : Bool :=
  CAS.Numerics.natAll 32 fun i ↦ Nat.ble
    (Nat.shiftRight (tableWeight (gramNodeU p i) (gramNodeV 64 i)) (solveBallShift p))
    (Nat.pow 2 92)

/-- The weights of the tables pass the test `solvePanelWeightsOk` in every panel of the rule
with `64` panels: one kernel check of the 2048 weights. -/
theorem solvePanelWeightsOk_all : CAS.Numerics.natAll 64 solvePanelWeightsOk = true := by
  cega

/-- **The weight of the tables at every node of the rule with `64` panels, shifted by the
scale of its panel in the block of the solve, is at most `2^92`.** A kernel check of the 2048
weights at the scales of this family; the scales of the family of the residual columns do not
enter. -/
theorem shiftRight_tableWeight_solveBallShift_le {p i : ℕ} (hp : p < 64) (hi : i < 32) :
    Nat.shiftRight (tableWeight (gramNodeU p i) (gramNodeV 64 i)) (solveBallShift p) ≤
      2 ^ 92 :=
  Nat.le_of_ble_eq_true
    (CAS.Numerics.natAll_spec (CAS.Numerics.natAll_spec solvePanelWeightsOk_all hp) hi)

/-- **The node theorem of the ball family of the residual of the solve.** Let `i < 32` be a
node of the panel `p < 64` of the rule with `64` panels whose two checks pass:
`solveBallRowsCheck p i tab` for a number `tab` and `solveBallOutputCheck p i tab out` for a
number `out`. Let `u = gramNodeU p i`, `v = gramNodeV 64 i`, the radius `r = 32 u / v` and the
scale `s = solveBallShift p`. Then for two entries `a ≤ b < 30` the value
`K_ab = 4^s · tabPairValue 30 out a b` satisfies

`|K_ab - 2π ∫₀^π ⟨X_a, X_b⟩(point r θ 0) sin θ dθ| ≤
  RE_s + √6 (ρ_b √(K_aa + RE_s) + ρ_a √(K_bb + RE_s)) + 6 ρ_a ρ_b`,

`K_aa + RE_s ≥ 0`, `K_bb + RE_s ≥ 0` and `|K_ab| ≤ 4^s (6 · 4² + sectorQRE 4)`, with the fields
`X_k = blockField (solveColumns T⁰) 0 k` for `T⁰ = auxiliaryTablePart (23187/100000)`,
`RE_s = nodeRoundErr s` and `ρ_k = solveRho u v s (2^231) (2^231) (2^48) (2^10) k`, the caps
of the family. There is no other hypothesis: it is `solveBlockOut_rescaled_cs_of_checks` at
the node, whose numerator is positive and at most its denominator, whose scale is at most `8`
and whose shifted weight is at most `2^92`. -/
theorem solveBallBlock_cs {p i tab out : ℕ} (hp : p < 64) (hi : i < 32)
    (hrows : solveBallRowsCheck p i tab = true)
    (hout : solveBallOutputCheck p i tab out = true) {a b : ℕ} (hab : a ≤ b) (hb : b < 30) :
    |(4 : ℝ) ^ solveBallShift p * tabPairValue 30 out a b -
        2 * π * ∫ θ in (0 : ℝ)..π,
          ⟪blockField (solveColumns (auxiliaryTablePart (23187 / 100000))) 0 a
              (point (32 * gramNodeU p i / gramNodeV 64 i) θ 0),
            blockField (solveColumns (auxiliaryTablePart (23187 / 100000))) 0 b
              (point (32 * gramNodeU p i / gramNodeV 64 i) θ 0)⟫ * sin θ| ≤
      nodeRoundErr (solveBallShift p) + √6 *
          (solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
              (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) b *
            √(4 ^ solveBallShift p * tabPairValue 30 out a a +
              nodeRoundErr (solveBallShift p)) +
          solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
              (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) a *
            √(4 ^ solveBallShift p * tabPairValue 30 out b b +
              nodeRoundErr (solveBallShift p))) +
        6 * solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
            (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) a *
          solveRho (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) (Nat.pow 2 231)
            (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) b ∧
    0 ≤ 4 ^ solveBallShift p * tabPairValue 30 out a a + nodeRoundErr (solveBallShift p) ∧
    0 ≤ 4 ^ solveBallShift p * tabPairValue 30 out b b + nodeRoundErr (solveBallShift p) ∧
    |4 ^ solveBallShift p * tabPairValue 30 out a b| ≤
      4 ^ solveBallShift p * (6 * 4 ^ 2 + sectorQRE 4) := by
  have hu : 0 < gramNodeU p i := gramNodeU_pos hi p
  have huv : gramNodeU p i ≤ gramNodeV 64 i := (gramNode_spec hp ⟨i, hi⟩).2.2
  have hrows' : solveRowsCheck (ballWords (gramNodeU p i) (gramNodeV 64 i)) (gramNodeU p i)
      (gramNodeV 64 i) (solveBallShift p) 96 (Nat.pow 2 92) (Nat.pow 2 240) (Nat.pow 2 231)
      (Nat.pow 2 231) (Nat.pow 2 48) (Nat.pow 2 10) tab = true := hrows
  have hout' : solveOutputCheck (gramNodeU p i) (gramNodeV 64 i) (solveBallShift p) tab out =
      true := hout
  have hs : solveBallShift p ≤ 126 := (solveBallShift_le p).trans (by norm_num)
  have h231 : Nat.pow 2 231 ≤ 2 ^ 232 := by
    simp only [Nat.pow_eq]
    norm_num
  have h48 : Nat.pow 2 48 ≤ 2 ^ 60 := by
    simp only [Nat.pow_eq]
    norm_num
  exact solveBlockOut_rescaled_cs_of_checks (gD := 96) (capD := Nat.pow 2 92)
    (capM := Nat.pow 2 240) hu huv hs (by norm_num) le_rfl le_rfl h231 h231 h48
    (shiftRight_tableWeight_solveBallShift_le hp hi) hrows' hout' hab hb

end NavierStokes.Nonuniqueness.Exact.AuxSolve
