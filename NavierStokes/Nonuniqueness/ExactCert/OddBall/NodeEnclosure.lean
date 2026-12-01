/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.NodeFacts
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.ScaledEntryRows
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.NodeWeights
public import NavierStokes.Nonuniqueness.Exact.OddBall.ColumnTableSound
public import NavierStokes.Nonuniqueness.Exact.OddBall.TableWeight
import NavierStokes.Nonuniqueness.Ball.QGram.TableRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The node theorem of the ball family from the checks of a node

## Motivation

The rule over the ball behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) sums, over the `2048` nodes of the radial rule with `64` panels, the values of the pairs
that the node kernel stores for each block of fields. A panel module proves `NodeChecks` for
every node of its panel: the stored outputs are the outputs of the node as a program, the flags
of the five blocks are `1`, the entry rows pass their guard and the table rows of the five
groups pass their checks. What does a checked node say about the angular pairing of two of its
30 fields at the radius of the node, and with which error?

## The idea

Every step is an existing statement; this module chains them.

* A passed group check gives the rows of the residual of the five fields of the group and the
  rows of the weighted velocity of the eigenfunction at the node, and the test of the sums of
  the fifteen table rows. With the parities in `θ` of the two tables, the size of the
  multipliers, the size of the integer weight of the node and its distance from the exact
  weight, the statement about the rows of a column says that the table of every column is
  sound: its six rows are packed rows that fit their slots, exactly symmetric or
  antisymmetric, and their field is within a known distance of minus the weight times the
  table of the column.
* Rows that fit are read back from the stored number of the group, so the table that the node
  kernel reads from the stored rows is the table of the column, and it is sound too.
* The node theorem of a block, at the scale `0` or at a scale `s ≥ 1`, then gives the value of
  every pair within a Cauchy-Schwarz error of `4^(-s) · 2π ∫₀^π ⟨X_a, X_b⟩ sin θ dθ`, for
  fields `X = T + Q ψ̄` whose table part `T` has the table of the column, times the weight, as
  frame components on the meridian of the node.
* The kernel ran on the fields divided by `2^s`. Multiplied by `4^s`, the statement is in the
  units of the fields: the pointwise errors of the rows are multiplied by `2^s`, the rounding
  of the pairings by `4^s`.

At a node of the family the scale is `familyShift p` (`FamilyShift.lean`): `8` in the first
panel, the scale of the panels that have one of their own, `0` in the others.

## Main results

* `nodeRoundErr`, `columnTableDist`, `columnTableBound`, `entryRowErr`, `nodeRho`
  (definitions): the rounding of the pairings, the distance and the bound of the table of a
  column, the error of the entry rows and the pointwise error of the rows of an entry, in the
  units of the fields. `columnExact` (definition): the exact table of a column.
* `entryRowErr_nonneg`, `entryRowErr_le` (all scales), `sectorQRE_four_le`:
  `0 ≤ entryRowErr s ≤ 22 / 10^14` and `sectorQRE 4 ≤ 34 / 10^13`.
* `gramNodeU_pos` (every panel, every node `i < 32`); `velocityKernel_base_W`,
  `velocityKernel_base_L`, `velocityKernel_base_capY` (all words);
  `abs_multiplierNumerator_le` (one example, the 25 stored multipliers, a kernel check): the
  small facts of the chain.
* `WideTableSound.isWideTable`, `WideTableSound.wideTableNear` (all tables): what the node
  theorem of a block asks of a table, from the statement about its rows.
* `groupTable_sound`, `storedTable_sound` (one example, the November data; all nodes
  `r = 32 u / v` with `u, v > 0`, all scales, groups `g < 5` and columns `t < 5`; conditional
  on the group check and on the size of the shifted weight): the table of a column and the
  table read from the stored rows are sound.
* `abs_sq_mul_sub_le_of_abs_sub_le` (all reals): a Cauchy-Schwarz enclosure of a pairing of
  fields divided by `S`, multiplied by `S²`.
* `blockOut_rescaled_cs` (one example, the November data; all nodes `0 < u ≤ v` with a passed
  guard of the entry rows, all scales `s ≤ 126`, all blocks, fields and tables; the facts
  about the tables and the flag are hypotheses): the node theorem of a block in the units of
  the fields, at every scale.
* `blockOut_rescaled_cs_of_groupCheck` (the same scope; conditional on the group checks, the
  guard, the flag, the size of the shifted weight and the frame components of the table
  parts): the same from the checks.
* `ballBlockOut_cs` (one example, the rule with `64` panels; every node `i < 32` of every panel
  `p < 64` with `NodeChecks`, every block `g < 5`, all entries `a ≤ b < 30`, all families `T`
  of table parts with the frame components of the tables at the node): the node theorem of the
  family.

## Relations

`NodeChecks`, `ballBlockOut_eq_blockOut` (`NodeFacts.lean`); `groupCheck_spec`,
`residualRowsNear_of_rowCheck`, `weightedVelocityRowsNear_of_weightedVelocityCheck`,
`storedTable_eq_groupTable`, `exists_groupRow_eq_zPack`, `groupTable_eq` (`GroupSound.lean`);
`columnTable_sound` (`Exact/OddBall/ColumnTableSound.lean`), `WideTableSound`, `rowTableErr`
(`Exact/OddBall/TableRowSound.lean`), `abs_shiftRight_tableWeight_sub_le`
(`Exact/OddBall/TableWeight.lean`), `shiftRight_tableWeight_le` (`NodeWeights.lean`);
`blockOut_zero_cs`, `abs_blockPairValue_le`, `blockField`, `blockRho` (`ColumnNode.lean`),
`blockOut_scaled_cs`, `abs_blockPairValue_scaled_le` (`ScaledEntryRows.lean`), `IsWideTable`,
`WideTableNear` (`Exact/OddBall/FieldNode.lean`);
`Eigenpair.CandidateCoefficients.rawResidualTrig_parityAtθ_zero`
(`Exact/Odd/ResidualTable.lean`), `weightedVelocityTrig_parityAtθ_zero`
(`Exact/Odd/ResidualRule.lean`); `Determinant.sin_ballBeta_pos`
(`Determinant/OddBallRowsSpec.lean`); level 8's `gramNode_spec` (`Ball/QGram/RadialNodes.lean`),
`gramNodeU_bounds` (`Ball/QGram/TableRule.lean`), `qRowsError_le` (`Ball/QGram/QRowsError.lean`),
`qRowsError_nonneg` (`Ball/QGram/NodeChain.lean`) and `tableRoundErr`
(`Ball/QGram/TableRounding.lean`); `sectorQRE` (`Exact/Forcing/SectorQNode.lean`). The ball
family of the residual of the solve needs the same bounds of the rounding and of the error of
the entry rows (`ExactCert/AuxSolve/BallNodeErrors.lean`). The statement has the form
of the node hypotheses of `BallRule.abs_integral_ball_sub_panelGramValue_le`
(`Exact/BallRule/PanelRule.lean`), with the real factor `4 ^ familyShift p` on the value of a
pair.

## What stays open

The checks of the node are a hypothesis (`NodeChecks`): the panel modules prove them. That the
table part `T a` of the column `a` has the frame components `cos² β / sin β` times its table on
the meridian of the node is a hypothesis; it is a statement about the column fields. Of the
error functions only the rounding and the error of the entry rows are bounded here; the
others are evaluated in `RuleNumbers.lean`. (4.78) is not proved here.
-/

@[expose] public noncomputable section

open Real CAS.Numerics
open PDE.Analysis (TrigPoly2)
open PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Determinant (ballBeta sin_ballBeta_pos)
open NavierStokes.Nonuniqueness.Exact.OddPrograms (VelocityRowsNear residualSlotParity
  velocitySlotParity)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-! ### The nodes -/

/-- For integers `D ≥ 0`, `n` and `a ≤ b`: the natural part of `(2 a + 1) D + n` is at most
the natural part of `(2 b + 1) D + n`. -/
private theorem toNat_two_mul_add_one_mul_add_le {D n a b : ℤ} (hD : 0 ≤ D) (hab : a ≤ b) :
    ((2 * a + 1) * D + n).toNat ≤ ((2 * b + 1) * D + n).toNat := by
  refine Int.toNat_le_toNat ?_
  nlinarith [mul_le_mul_of_nonneg_right hab hD]

/-- **The numerator of every node of every panel is positive**, for `i < 32`: the numerator
grows with the panel, and it is positive in the first panel (level 8's `gramNodeU_bounds`). -/
theorem gramNodeU_pos {i : ℕ} (hi : i < 32) (p : ℕ) : 0 < gramNodeU p i := by
  have h0 : 0 < gramNodeU 0 i := (gramNodeU_bounds 0 (by norm_num) i hi).1
  have hle : gramNodeU 0 i ≤ gramNodeU p i := by
    unfold gramNodeU
    exact toNat_two_mul_add_one_mul_add_le (Int.natCast_nonneg _)
      (by exact_mod_cast Nat.zero_le p)
  exact lt_of_lt_of_le h0 hle

/-! ### The record of the eigenfunction and the multipliers -/

/-- The rows of the record of the eigenfunction have slots of `640` bits, for all words. -/
theorem velocityKernel_base_W (lit : ℕ) : (velocityKernel lit).base.W = 640 :=
  rfl

/-- The record of the eigenfunction has `150` columns, for all words. -/
theorem velocityKernel_base_L (lit : ℕ) : (velocityKernel lit).base.L = 150 :=
  rfl

/-- The cap of the rows of the weighted velocity of the record of the eigenfunction is `2^92`,
for all words. -/
theorem velocityKernel_base_capY (lit : ℕ) : (velocityKernel lit).base.capY = 2 ^ 92 :=
  rfl

/-- **The 25 stored multipliers are at most `2^66` in absolute value**, in units of `2^-61`: a
kernel check of the 25 integers. -/
theorem abs_multiplierNumerator_le {j : ℕ} (hj : j < 25) : |multiplierNumerator j| ≤ 2 ^ 66 := by
  have h : ∀ j < 25, -2 ^ 66 ≤ multiplierNumerator j ∧ multiplierNumerator j ≤ 2 ^ 66 := by
    cega
  exact abs_le.mpr (h j hj)

/-! ### What the node theorem of a block asks of a table -/

/-- **The rows of a sound table are a table on the window `399`**: they fit their slots,
vanish from the slot `799` and are exactly symmetric or antisymmetric about the slot `399`. -/
theorem WideTableSound.isWideTable {t : TableRows} {tc : Fin 3 → Bool → ℕ → ℤ}
    {ta : Fin 3 → ℝ → ℝ} {εt τ : ℝ} (h : WideTableSound t tc ta εt τ) : IsWideTable tc where
  fits := h.fits
  supp := h.support
  reflect := fun i τ' x hx ↦ by
    have h0 := sub_eq_zero.mp (abs_nonpos_iff.mp (h.reflect i τ' x hx))
    cases τ'
    · rw [ite_eq_right Bool.false_ne_true] at h0 ⊢
      exact (Int.cast_injective h0).symm
    · rw [ite_eq_left rfl] at h0 ⊢
      have e : tc i true x = -tc i true (798 - x) :=
        Int.cast_injective (h0.trans (Int.cast_neg _).symm)
      rw [e, neg_neg]

/-- **The field of a sound table is near its exact table**, which is continuous and bounded:
the statement for all angles gives the one on `[0, π]`. -/
theorem WideTableSound.wideTableNear {t : TableRows} {tc : Fin 3 → Bool → ℕ → ℤ}
    {ta : Fin 3 → ℝ → ℝ} {εt τ : ℝ} (h : WideTableSound t tc ta εt τ) :
    WideTableNear tc ta εt τ where
  continuous := h.continuous
  abs_sub_le := fun i θ _ ↦ h.near i θ
  abs_le := fun i θ _ ↦ h.bound i θ

/-! ### The error functions -/

/-- **The rounding of the pairings of a node at the scale `s`, in the units of the fields**:
`4^s` times the rounding `sectorQRE 4` of the node kernel. -/
def nodeRoundErr (s : ℕ) : ℝ := 4 ^ s * sectorQRE 4

/-- **The distance of the field of the table rows of a column from its exact table**, for the
weight `w` of the node and the multiplier `μ` of the column: `rowTableErr` with the distance
`2` of the integer weight, the distances `14 / 10^13` and `1 / 2^51` of the rows of the
residual and of the weighted velocity, their caps `2^245` and `2^92` over their scales
`22² · 2^222` and `2^80`, and the cap `2^10` of the dropped tails. Written out:

`2 (1002 / 2^49 + w (14 / 10^13 + |μ| / 2^51)
    + (484 · 2 / 2^88) (2^245 / (22² · 2^222) + |μ| 2^92 / 2^80) + 2^10 / 2^48)`. -/
def columnTableDist (w μ : ℝ) : ℝ :=
  rowTableErr w 2 (14 / 10 ^ 13 + |μ| * (1 / 2 ^ 51))
    (2 ^ 245 / (22 ^ 2 * 2 ^ 222) + |μ| * (2 ^ 92 / 2 ^ 80)) (2 ^ 10)

/-- **The bound of the exact table of a column**, for the weight `w` and the multiplier `μ`:
the cap `2^60` of the kept halves of its rows, twice, in units of `2^-48`, plus
`columnTableDist w μ`. -/
def columnTableBound (w μ : ℝ) : ℝ := 2 * 2 ^ 60 / 2 ^ 48 + columnTableDist w μ

/-- **The error of the entry rows of the November `Q` at the scale `s`**: `qRowsError` at the
scale `0`, and `qRowsError / 2^s + 601 / 2^52` for the rows divided by `2^s`, `s ≥ 1`. -/
def entryRowErr (s : ℕ) : ℝ := if s = 0 then qRowsError else qRowsError / 2 ^ s + 601 / 2 ^ 52

/-- **The pointwise error of the rows of the entry `k` of a block at the scale `s`, in the
units of the fields**, for the weight `w` of the node: `2^s` times `blockRho` with the error
`entryRowErr s` of the entry rows and, for a column `c < 25` with the multiplier
`μ_c = multiplierNumerator c / 2^61`, the distance `columnTableDist w μ_c` and the bound
`columnTableBound w μ_c` of its table. -/
def nodeRho (s : ℕ) (w : ℝ) (k : ℕ) : ℝ :=
  2 ^ s * blockRho (entryRowErr s)
    (fun c ↦ columnTableDist w ((multiplierNumerator c : ℝ) / 2 ^ 61))
    (fun c ↦ columnTableBound w ((multiplierNumerator c : ℝ) / 2 ^ 61)) k

/-- At the scale `0` the error of the entry rows is `qRowsError`. -/
theorem entryRowErr_zero : entryRowErr 0 = qRowsError := by
  unfold entryRowErr
  exact ite_eq_left rfl

/-- At a scale `s ≥ 1` the error of the entry rows is `qRowsError / 2^s + 601 / 2^52`. -/
theorem entryRowErr_of_pos {s : ℕ} (hs : 1 ≤ s) :
    entryRowErr s = qRowsError / 2 ^ s + 601 / 2 ^ 52 := by
  unfold entryRowErr
  exact ite_eq_right (by omega)

/-- The error of the entry rows of the November `Q` is nonnegative at every scale. -/
theorem entryRowErr_nonneg (s : ℕ) : 0 ≤ entryRowErr s := by
  have h := qRowsError_nonneg
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [entryRowErr_zero]
    exact h
  · rw [entryRowErr_of_pos (Nat.succ_le_of_lt hs)]
    positivity

/-- **The error of the entry rows of the November `Q` is at most `2.2 · 10⁻¹³` at every
scale**: `qRowsError ≤ 8 / 10^14` at the scale `0`, and `qRowsError / 2^s + 601 / 2^52` at a
scale `s ≥ 1`. -/
theorem entryRowErr_le (s : ℕ) : entryRowErr s ≤ 22 / 10 ^ 14 := by
  have h := qRowsError_le
  have h0 := qRowsError_nonneg
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [entryRowErr_zero]
    linarith
  · rw [entryRowErr_of_pos (Nat.succ_le_of_lt hs)]
    have h1 : qRowsError / 2 ^ s ≤ qRowsError := div_le_self h0 (one_le_pow₀ (by norm_num))
    have h2 : (601 : ℝ) / 2 ^ 52 ≤ 14 / 10 ^ 14 := by norm_num
    linarith

/-- **The rounding of the pairings of the node kernel is at most `3.4 · 10⁻¹²`**: the number
`sectorQRE 4 = 4 (5 / 2^49 + 3196 · 37 / 2^57)`. -/
theorem sectorQRE_four_le : sectorQRE 4 ≤ 34 / 10 ^ 13 := by
  unfold sectorQRE tableRoundErr
  norm_num

/-! ### The table of a column at a node -/

/-- **The exact table of the column `c` at the angle `β`, for the weight `w`**: minus `w`
times the residual table of the odd inverse field `c` less `μ_c` times the weighted velocity
table of the eigenfunction, `μ_c = multiplierNumerator c / 2^61`. The index of the field is
reduced modulo `25`, which changes nothing for a column `c < 25`. -/
def columnExact (w β : ℝ) (c : ℕ) : Fin 3 → ℝ → ℝ := fun i θ ↦
  -(w * (((November.rawInverseOdd (Fin.ofNat 25 c)).rawResidualTrig November.profile
      November.rawEigenvalue i : TrigPoly2 2007 1001 ℝ).eval β θ -
    (multiplierNumerator c : ℝ) / 2 ^ 61 *
      (November.rawEigenfunction.weightedVelocityTrig i).eval β θ))

/-- **The table of a column of a checked group is sound.** For all nodes `r = 32 u / v` with
`u, v > 0`, every scale `s`, group `g < 5` and column `t < 5`: if the group check
`groupCheck (ballWords u v) u v s g tab` passes and the integer weight of the node shifted by
`s` bits is at most `2^92`, then `groupTable (ballWords u v) u v s g t` has `WideTableSound`
with the coefficient functions `rowTableCoef` of the rows of the column, the exact table
`columnExact w β (5 g + t)` at `β = ballBeta u v` and the weight
`w = cos² β / sin β / 2^s`, the distance `columnTableDist w μ` and the bound
`columnTableBound w μ`, `μ = multiplierNumerator (5 g + t) / 2^61`. It is
`columnTable_sound` at the rows of the node: the check gives the two triples of rows and the
sums, the two tables have the parities of a velocity, the multiplier is at most `2^66`, and
the shifted weight is within `2` of `2^88 w / 484`. -/
theorem groupTable_sound {u v s g t tab : ℕ} (hu : 0 < u) (hv : 0 < v) (hg : g < 5)
    (ht : t < 5) (h : groupCheck (ballWords u v) u v s g tab = true)
    (hΩ : Nat.shiftRight (tableWeight u v) s ≤ 2 ^ 92) :
    WideTableSound (groupTable (ballWords u v) u v s g t)
      (rowTableCoef (Nat.shiftRight (tableWeight u v) s)
        (columnRow (groupKernel (ballWords u v) g) (velocityKernel (ballWords u v))
          (multiplierNumerator (5 * g + t)) 1 t))
      (columnExact (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s)
        (ballBeta u v) (5 * g + t))
      (columnTableDist (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s)
        ((multiplierNumerator (5 * g + t) : ℝ) / 2 ^ 61))
      (columnTableBound (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s)
        ((multiplierNumerator (5 * g + t) : ℝ) / 2 ^ 61)) := by
  obtain ⟨hrow, hvel, hsums, -⟩ := groupCheck_spec h
  have h25 : 5 * g + t < 25 := by omega
  have hfin : Fin.ofNat 25 (5 * g + t) = ⟨5 * g + t, h25⟩ :=
    Fin.ext ((Fin.val_ofNat 25 (5 * g + t)).trans (Nat.mod_eq_of_lt h25))
  have hR : VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) residualSlotParity (2 ^ 245)
      (fun k ↦ (groupKernel (ballWords u v) g).residualRow 1 t k)
      (fun k ↦ ((November.rawInverseOdd ⟨5 * g + t, h25⟩).rawResidualTrig November.profile
        November.rawEigenvalue k : TrigPoly2 2007 1001 ℝ)) (ballBeta u v) (14 / 10 ^ 13) :=
    residualRowsNear_of_rowCheck hv hg hrow le_rfl le_rfl ht
  have hV := weightedVelocityRowsNear_of_weightedVelocityCheck hv hvel
  rw [velocityKernel_base_W, velocityKernel_base_L, velocityKernel_base_capY] at hV
  have hV' : VelocityRowsNear 640 300 (2 ^ 80) velocitySlotParity (2 ^ 92)
      (fun k ↦ (velocityKernel (ballWords u v)).weightedVelocityRow 1 0 k)
      (fun k ↦ November.rawEigenfunction.weightedVelocityTrig k) (ballBeta u v)
      (1 / 2 ^ 51) := hV
  have hw : 0 ≤ Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s :=
    div_nonneg (div_nonneg (sq_nonneg _) (sin_ballBeta_pos hu hv).le) (by positivity)
  have hS := columnTable_sound
    (fun k ↦ (November.rawInverseOdd ⟨5 * g + t, h25⟩).rawResidualTrig_parityAtθ_zero
      November.profile (by norm_num) (by norm_num) November.rawEigenvalue k)
    (fun k ↦ November.rawEigenfunction.weightedVelocityTrig_parityAtθ_zero k) le_rfl
    (by norm_num) hR hV' le_rfl le_rfl (abs_multiplierNumerator_le h25) hΩ
    (abs_shiftRight_tableWeight_sub_le hu hv s) hw (hsums t ht) le_rfl
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hS
  rw [groupTable_eq]
  unfold columnExact columnTableBound columnTableDist
  rw [hfin]
  exact hS

/-- **The table that the node kernel reads from the stored rows of a checked group is
sound.** Under the hypotheses of `groupTable_sound`, for every column `t < 5`:
`storedTable tab t` has `WideTableSound` with the coefficient functions, the exact table, the
distance and the bound of `groupTable_sound`. The rows of the five columns of the group fit
their slots, so the stored table is the table of the column
(`storedTable_eq_groupTable`). -/
theorem storedTable_sound {u v s g tab : ℕ} (hu : 0 < u) (hv : 0 < v) (hg : g < 5)
    (h : groupCheck (ballWords u v) u v s g tab = true)
    (hΩ : Nat.shiftRight (tableWeight u v) s ≤ 2 ^ 92) {t : ℕ} (ht : t < 5) :
    WideTableSound (storedTable tab t)
      (rowTableCoef (Nat.shiftRight (tableWeight u v) s)
        (columnRow (groupKernel (ballWords u v) g) (velocityKernel (ballWords u v))
          (multiplierNumerator (5 * g + t)) 1 t))
      (columnExact (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s)
        (ballBeta u v) (5 * g + t))
      (columnTableDist (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s)
        ((multiplierNumerator (5 * g + t) : ℝ) / 2 ^ 61))
      (columnTableBound (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s)
        ((multiplierNumerator (5 * g + t) : ℝ) / 2 ^ 61)) := by
  have hall := fun (t' : ℕ) (ht' : t' < 5) ↦ groupTable_sound hu hv hg ht' h hΩ
  have hrows : ∀ t' < 5, ∀ k < 3, ∃ c,
      groupRow (ballWords u v) u v s g t' k = zPack 128 799 c ∧ ZFits 128 799 c :=
    fun t' ht' k hk ↦ exists_groupRow_eq_zPack
      (fun i τ' ↦ ⟨_, (hall t' ht').get i τ', (hall t' ht').fits i τ'⟩) hk
  rw [storedTable_eq_groupTable (groupCheck_spec h).2.2.2 hrows ht]
  exact hall t ht

/-- **The exact table of a column is minus the frame components of its table part, over
`2^s`.** At the node `r = 32 u / v`, let the frame component `k` of the table part `T c` of
every column `c` on the meridian be `cos² β / sin β` times the residual table of the odd
inverse field `c` less `μ_c` times the weighted velocity table of the eigenfunction, at
`β = ballBeta u v`. Then for every scale `s`, at `0 < θ < π`, the exact table
`columnExact (cos² β / sin β / 2^s) β c` is `-(2^s)⁻¹` times that frame component. -/
theorem columnExact_eq_neg_mul_inner {u v s : ℕ} {T : Fin 25 → ℝ^3 → ℝ^3}
    (hT : ∀ (c : Fin 25) (k : Fin 3), ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      ⟪frame θ 0 k, T c (point (32 * u / v) θ 0)⟫ =
        Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) *
          (((November.rawInverseOdd c).rawResidualTrig November.profile
              November.rawEigenvalue k : TrigPoly2 2007 1001 ℝ).eval (ballBeta u v) θ -
            (multiplierNumerator c : ℝ) / 2 ^ 61 *
              (November.rawEigenfunction.weightedVelocityTrig k).eval (ballBeta u v) θ))
    (c : Fin 25) (k : Fin 3) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) π) :
    columnExact (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s)
        (ballBeta u v) c k θ =
      -(2 ^ s)⁻¹ * ⟪frame θ 0 k, T c (point (32 * u / v) θ 0)⟫ := by
  have hfin : Fin.ofNat 25 (c : ℕ) = c :=
    Fin.ext ((Fin.val_ofNat 25 (c : ℕ)).trans (Nat.mod_eq_of_lt c.isLt))
  simp only [columnExact]
  rw [hfin, hT c k θ hθ]
  ring

/-! ### The scale -/

/-- `4^s` is the square of `2^s`. -/
theorem four_pow_eq_sq (s : ℕ) : (4 : ℝ) ^ s = (2 ^ s) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **A Cauchy-Schwarz enclosure of a pairing of scaled fields, in the units of the fields.**
For reals with `S > 0`: if `K` is within `R + c (ρ_b √(K_aa + R) + ρ_a √(K_bb + R)) + d ρ_a ρ_b`
of `X / S²`, then `S² K` is within the same expression in `S² R`, `S ρ_a`, `S ρ_b`, `S² K_aa`,
`S² K_bb` of `X`. The enclosure is homogeneous of degree two in the fields. -/
theorem abs_sq_mul_sub_le_of_abs_sub_le {K X Kaa Kbb R ρa ρb S c d : ℝ} (hS : 0 < S)
    (h : |K - S⁻¹ ^ 2 * X| ≤ R + c * (ρb * √(Kaa + R) + ρa * √(Kbb + R)) + d * ρa * ρb) :
    |S ^ 2 * K - X| ≤ S ^ 2 * R + c * (S * ρb * √(S ^ 2 * Kaa + S ^ 2 * R) +
        S * ρa * √(S ^ 2 * Kbb + S ^ 2 * R)) + d * (S * ρa) * (S * ρb) := by
  have hS2 : 0 < S ^ 2 := by positivity
  have hinv : S ^ 2 * S⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hS.ne', one_pow]
  have hsqrt : ∀ y : ℝ, √(S ^ 2 * y) = S * √y := fun y ↦ by
    rw [Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS.le]
  have ha : √(S ^ 2 * Kaa + S ^ 2 * R) = S * √(Kaa + R) := by
    rw [← mul_add]
    exact hsqrt _
  have hb : √(S ^ 2 * Kbb + S ^ 2 * R) = S * √(Kbb + R) := by
    rw [← mul_add]
    exact hsqrt _
  have e : S ^ 2 * K - X = S ^ 2 * (K - S⁻¹ ^ 2 * X) := by
    rw [mul_sub, ← mul_assoc, hinv, one_mul]
  rw [e, abs_mul, abs_of_pos hS2, ha, hb]
  refine (mul_le_mul_of_nonneg_left h hS2.le).trans (le_of_eq ?_)
  ring

/-! ### The node theorem of a block in the units of the fields -/

/-- **The kernel of a block of residual columns at a node, at every scale, in the units of
the fields.** Let `r = 32 u / v` with `0 < u ≤ v`, let `s ≤ 126`, let the guard
`entryRowsOk u v` of the unscaled entry rows pass, and let `g < 5` be a block. For every column
`a < 25` let the rows of its stored table be the packed rows of a table `tc a` on the window
`399`, whose field is within `εt a` of a continuous exact table `ta a` bounded by `τ a`, and
let `ta a` be minus `2^(-s)` times the frame components of a field `T a` on the meridian of the
node. If the flag of `blockOut u v s tabs g` is `1`, then for two entries `a ≤ b < 30` the
value `K_ab` of the pair, times `4^s`, is within
`4^s RE + √6 (2^s ρ_b √(4^s K_aa + 4^s RE) + 2^s ρ_a √(4^s K_bb + 4^s RE)) + 6 (2^s ρ_a) (2^s ρ_b)`
of `2π ∫₀^π ⟨X_a, X_b⟩(point r θ 0) sin θ dθ`; `4^s K_aa + 4^s RE` and `4^s K_bb + 4^s RE` are
nonnegative; and `4^s |K_ab| ≤ 4^s (6 · 4² + RE)`. Here `X_k = blockField T g k`,
`RE = sectorQRE 4` and `ρ_k = blockRho (entryRowErr s) εt τ k`. It is `blockOut_zero_cs` at
the scale `0` and `blockOut_scaled_cs` multiplied by `4^s` at a scale `s ≥ 1`. -/
theorem blockOut_rescaled_cs {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) {s : ℕ} (hs : s ≤ 126)
    (hok : entryRowsOk u v = true) {tabs : ℕ → ℕ} {g : ℕ} (hg : g < 5)
    {T : Fin 25 → ℝ^3 → ℝ^3} {tc : ℕ → Fin 3 → Bool → ℕ → ℤ} {ta : ℕ → Fin 3 → ℝ → ℝ}
    {εt τ : ℕ → ℝ}
    (hget : ∀ a < 25, ∀ i τ',
      (storedTable (tabs (a / 5)) (a % 5)).get i τ' = zPack 128 799 (tc a i τ'))
    (hwide : ∀ a < 25, IsWideTable (tc a))
    (hnear : ∀ a < 25, WideTableNear (tc a) (ta a) (εt a) (τ a))
    (hfield : ∀ (a : Fin 25) (i : Fin 3), ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      ta a i θ = -(2 ^ s)⁻¹ * ⟪frame θ 0 i, T a (point (32 * u / v) θ 0)⟫)
    (hflag : slot 128 930 (blockOut u v s tabs g) = 1) {a b : ℕ} (hab : a ≤ b) (hb : b < 30) :
    |(4 : ℝ) ^ s * tabPairValue 30 (blockOut u v s tabs g) a b -
        2 * π * ∫ θ in (0 : ℝ)..π,
          ⟪blockField T g a (point (32 * u / v) θ 0),
            blockField T g b (point (32 * u / v) θ 0)⟫ * sin θ| ≤
      4 ^ s * sectorQRE 4 + √6 * (2 ^ s * blockRho (entryRowErr s) εt τ b *
          √(4 ^ s * tabPairValue 30 (blockOut u v s tabs g) a a + 4 ^ s * sectorQRE 4) +
        2 ^ s * blockRho (entryRowErr s) εt τ a *
          √(4 ^ s * tabPairValue 30 (blockOut u v s tabs g) b b + 4 ^ s * sectorQRE 4)) +
        6 * (2 ^ s * blockRho (entryRowErr s) εt τ a) *
          (2 ^ s * blockRho (entryRowErr s) εt τ b) ∧
    0 ≤ 4 ^ s * tabPairValue 30 (blockOut u v s tabs g) a a + 4 ^ s * sectorQRE 4 ∧
    0 ≤ 4 ^ s * tabPairValue 30 (blockOut u v s tabs g) b b + 4 ^ s * sectorQRE 4 ∧
    |4 ^ s * tabPairValue 30 (blockOut u v s tabs g) a b| ≤
      4 ^ s * (6 * 4 ^ 2 + sectorQRE 4) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · have hfield0 : ∀ (a : Fin 25) (i : Fin 3), ∀ θ ∈ Set.Ioo (0 : ℝ) π,
        ta a i θ = -⟪frame θ 0 i, T a (point (32 * u / v) θ 0)⟫ := fun c i θ hθ ↦ by
      have h := hfield c i θ hθ
      rw [pow_zero, inv_one, neg_one_mul] at h
      exact h
    obtain ⟨h1, h2, h3⟩ := blockOut_zero_cs hu huv hg hget hwide hnear hfield0 hflag hab hb
    have h4 := abs_blockPairValue_le (nodeInputs_scaledEntryRows_zero hv)
      (isTwoSided_entryRowCoeff hv) hg hget hwide hflag hab hb
    simp only [pow_zero, one_mul, entryRowErr_zero]
    exact ⟨h1, h2, h3, h4⟩
  · have hs1 : 1 ≤ s := by omega
    obtain ⟨h1, h2, h3⟩ :=
      blockOut_scaled_cs hu huv hs1 hs hok hg hget hwide hnear hfield hflag hab hb
    have h4 := abs_blockPairValue_scaled_le hv hs1 hs hok hg hget hwide hflag hab hb
    have hS : (0 : ℝ) < 2 ^ s := by positivity
    have hC : (0 : ℝ) < (2 ^ s) ^ 2 := by positivity
    rw [four_pow_eq_sq s, entryRowErr_of_pos hs1]
    refine ⟨abs_sq_mul_sub_le_of_abs_sub_le hS h1, ?_, ?_, ?_⟩
    · rw [← mul_add]
      exact mul_nonneg hC.le h2
    · rw [← mul_add]
      exact mul_nonneg hC.le h3
    · rw [abs_mul, abs_of_pos hC]
      exact mul_le_mul_of_nonneg_left h4 hC.le

/-- **The kernel of a block at a node whose groups pass their checks, in the units of the
fields.** Let `r = 32 u / v` with `0 < u ≤ v`, `β = ballBeta u v` and `s ≤ 126`. Let the guard
`entryRowsOk u v` pass, let the integer weight of the node shifted by `s` bits be at most
`2^92`, and let the five group checks `groupCheck (ballWords u v) u v s g' (tabs g')` pass.
Let `T` be fields whose frame component `k` on the meridian of the node is `cos² β / sin β`
times the residual table of the odd inverse field `c` less `μ_c` times the weighted velocity
table of the eigenfunction, `μ_c = multiplierNumerator c / 2^61`. If the flag of
`blockOut u v s tabs g`, `g < 5`, is `1`, then for two entries `a ≤ b < 30` the value `K_ab`
of the pair, times `4^s`, is within
`RE_s + √6 (ρ_b √(4^s K_aa + RE_s) + ρ_a √(4^s K_bb + RE_s)) + 6 ρ_a ρ_b` of
`2π ∫₀^π ⟨X_a, X_b⟩(point r θ 0) sin θ dθ`; `4^s K_aa + RE_s` and `4^s K_bb + RE_s` are
nonnegative; and `4^s |K_ab| ≤ 4^s (6 · 4² + sectorQRE 4)`. Here `X_k = blockField T g k`,
`RE_s = nodeRoundErr s` and `ρ_k = nodeRho s (cos² β / sin β / 2^s) k`. The tables of the
columns are sound by `storedTable_sound`, and the statement is `blockOut_rescaled_cs`. -/
theorem blockOut_rescaled_cs_of_groupCheck {u v s : ℕ} (hu : 0 < u) (huv : u ≤ v)
    (hs : s ≤ 126) (hok : entryRowsOk u v = true)
    (hΩ : Nat.shiftRight (tableWeight u v) s ≤ 2 ^ 92) {tabs : ℕ → ℕ}
    (hgroups : ∀ g' < 5, groupCheck (ballWords u v) u v s g' (tabs g') = true)
    {T : Fin 25 → ℝ^3 → ℝ^3}
    (hT : ∀ (c : Fin 25) (k : Fin 3), ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      ⟪frame θ 0 k, T c (point (32 * u / v) θ 0)⟫ =
        Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) *
          (((November.rawInverseOdd c).rawResidualTrig November.profile
              November.rawEigenvalue k : TrigPoly2 2007 1001 ℝ).eval (ballBeta u v) θ -
            (multiplierNumerator c : ℝ) / 2 ^ 61 *
              (November.rawEigenfunction.weightedVelocityTrig k).eval (ballBeta u v) θ))
    {g : ℕ} (hg : g < 5) (hflag : slot 128 930 (blockOut u v s tabs g) = 1) {a b : ℕ}
    (hab : a ≤ b) (hb : b < 30) :
    |(4 : ℝ) ^ s * tabPairValue 30 (blockOut u v s tabs g) a b -
        2 * π * ∫ θ in (0 : ℝ)..π,
          ⟪blockField T g a (point (32 * u / v) θ 0),
            blockField T g b (point (32 * u / v) θ 0)⟫ * sin θ| ≤
      nodeRoundErr s + √6 *
          (nodeRho s (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s) b *
            √(4 ^ s * tabPairValue 30 (blockOut u v s tabs g) a a + nodeRoundErr s) +
          nodeRho s (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s) a *
            √(4 ^ s * tabPairValue 30 (blockOut u v s tabs g) b b + nodeRoundErr s)) +
        6 * nodeRho s (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s) a *
          nodeRho s (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s) b ∧
    0 ≤ 4 ^ s * tabPairValue 30 (blockOut u v s tabs g) a a + nodeRoundErr s ∧
    0 ≤ 4 ^ s * tabPairValue 30 (blockOut u v s tabs g) b b + nodeRoundErr s ∧
    |4 ^ s * tabPairValue 30 (blockOut u v s tabs g) a b| ≤
      4 ^ s * (6 * 4 ^ 2 + sectorQRE 4) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hS : ∀ c < 25, WideTableSound (storedTable (tabs (c / 5)) (c % 5))
      (rowTableCoef (Nat.shiftRight (tableWeight u v) s)
        (columnRow (groupKernel (ballWords u v) (c / 5)) (velocityKernel (ballWords u v))
          (multiplierNumerator c) 1 (c % 5)))
      (columnExact (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s)
        (ballBeta u v) c)
      (columnTableDist (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s)
        ((multiplierNumerator c : ℝ) / 2 ^ 61))
      (columnTableBound (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s)
        ((multiplierNumerator c : ℝ) / 2 ^ 61)) := fun c hc ↦ by
    have h := storedTable_sound hu hv (g := c / 5) (by omega) (hgroups (c / 5) (by omega)) hΩ
      (t := c % 5) (by omega)
    rw [Nat.div_add_mod] at h
    exact h
  unfold nodeRoundErr nodeRho
  exact blockOut_rescaled_cs hu huv hs hok hg
    (tc := fun c ↦ rowTableCoef (Nat.shiftRight (tableWeight u v) s)
      (columnRow (groupKernel (ballWords u v) (c / 5)) (velocityKernel (ballWords u v))
        (multiplierNumerator c) 1 (c % 5)))
    (ta := columnExact (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s)
      (ballBeta u v))
    (εt := fun c ↦ columnTableDist
      (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s)
      ((multiplierNumerator c : ℝ) / 2 ^ 61))
    (τ := fun c ↦ columnTableBound
      (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s)
      ((multiplierNumerator c : ℝ) / 2 ^ 61))
    (fun c hc i τ' ↦ (hS c hc).get i τ') (fun c hc ↦ (hS c hc).isWideTable)
    (fun c hc ↦ (hS c hc).wideTableNear)
    (fun c i θ hθ ↦ columnExact_eq_neg_mul_inner hT c i hθ) hflag hab hb

/-! ### The node of the family -/

/-- **The node theorem of the ball family.** Let `i < 32` be a node of the panel `p < 64` of
the rule with `64` panels that passed its checks (`NodeChecks p i out`, for any `out`), with
`u = gramNodeU p i`, `v = gramNodeV 64 i`, the radius `r = 32 u / v`, the angle
`β = ballBeta u v` and the scale `s = familyShift p`. Let `T` be fields whose frame component
`k` on the meridian of the node is `cos² β / sin β` times the residual table of the odd
inverse field `c` less `μ_c` times the weighted velocity table of the eigenfunction,
`μ_c = multiplierNumerator c / 2^61`. Then for every block `g < 5` and two entries
`a ≤ b < 30` the value `K_ab = 4^s · tabPairValue 30 (ballBlockOut g p i) a b` satisfies

`|K_ab - 2π ∫₀^π ⟨X_a, X_b⟩(point r θ 0) sin θ dθ| ≤
  RE_s + √6 (ρ_b √(K_aa + RE_s) + ρ_a √(K_bb + RE_s)) + 6 ρ_a ρ_b`,

`K_aa + RE_s ≥ 0`, `K_bb + RE_s ≥ 0` and `|K_ab| ≤ 4^s (6 · 4² + sectorQRE 4)`, with the
fields `X_k = blockField T g k` (the column `T_k + Q ψ̄_k` for `k < 25`, the field
`Q ψ̄_{5 g + k - 25}` otherwise), `RE_s = nodeRoundErr s` and
`ρ_k = nodeRho s (cos² β / sin β / 2^s) k`. It is `blockOut_rescaled_cs_of_groupCheck` at the
node: the numerator of the node is positive and at most its denominator, the scale is at most
`8`, the shifted weight is at most `2^92`, and the output of the block is the node kernel on
the computed table rows. -/
theorem ballBlockOut_cs {p i out : ℕ} (hp : p < 64) (hi : i < 32) (h : NodeChecks p i out)
    {T : Fin 25 → ℝ^3 → ℝ^3}
    (hT : ∀ (c : Fin 25) (k : Fin 3), ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      ⟪frame θ 0 k, T c (point (32 * gramNodeU p i / gramNodeV 64 i) θ 0)⟫ =
        Real.cos (ballBeta (gramNodeU p i) (gramNodeV 64 i)) ^ 2 /
            Real.sin (ballBeta (gramNodeU p i) (gramNodeV 64 i)) *
          (((November.rawInverseOdd c).rawResidualTrig November.profile
              November.rawEigenvalue k : TrigPoly2 2007 1001 ℝ).eval
              (ballBeta (gramNodeU p i) (gramNodeV 64 i)) θ -
            (multiplierNumerator c : ℝ) / 2 ^ 61 *
              (November.rawEigenfunction.weightedVelocityTrig k).eval
                (ballBeta (gramNodeU p i) (gramNodeV 64 i)) θ))
    {g : ℕ} (hg : g < 5) {a b : ℕ} (hab : a ≤ b) (hb : b < 30) :
    |(4 : ℝ) ^ familyShift p * tabPairValue 30 (ballBlockOut g p i) a b -
        2 * π * ∫ θ in (0 : ℝ)..π,
          ⟪blockField T g a (point (32 * gramNodeU p i / gramNodeV 64 i) θ 0),
            blockField T g b (point (32 * gramNodeU p i / gramNodeV 64 i) θ 0)⟫ * sin θ| ≤
      nodeRoundErr (familyShift p) + √6 *
          (nodeRho (familyShift p)
              (Real.cos (ballBeta (gramNodeU p i) (gramNodeV 64 i)) ^ 2 /
                Real.sin (ballBeta (gramNodeU p i) (gramNodeV 64 i)) / 2 ^ familyShift p) b *
            √(4 ^ familyShift p * tabPairValue 30 (ballBlockOut g p i) a a +
              nodeRoundErr (familyShift p)) +
          nodeRho (familyShift p)
              (Real.cos (ballBeta (gramNodeU p i) (gramNodeV 64 i)) ^ 2 /
                Real.sin (ballBeta (gramNodeU p i) (gramNodeV 64 i)) / 2 ^ familyShift p) a *
            √(4 ^ familyShift p * tabPairValue 30 (ballBlockOut g p i) b b +
              nodeRoundErr (familyShift p))) +
        6 * nodeRho (familyShift p)
            (Real.cos (ballBeta (gramNodeU p i) (gramNodeV 64 i)) ^ 2 /
              Real.sin (ballBeta (gramNodeU p i) (gramNodeV 64 i)) / 2 ^ familyShift p) a *
          nodeRho (familyShift p)
            (Real.cos (ballBeta (gramNodeU p i) (gramNodeV 64 i)) ^ 2 /
              Real.sin (ballBeta (gramNodeU p i) (gramNodeV 64 i)) / 2 ^ familyShift p) b ∧
    0 ≤ 4 ^ familyShift p * tabPairValue 30 (ballBlockOut g p i) a a +
      nodeRoundErr (familyShift p) ∧
    0 ≤ 4 ^ familyShift p * tabPairValue 30 (ballBlockOut g p i) b b +
      nodeRoundErr (familyShift p) ∧
    |4 ^ familyShift p * tabPairValue 30 (ballBlockOut g p i) a b| ≤
      4 ^ familyShift p * (6 * 4 ^ 2 + sectorQRE 4) := by
  have hu : 0 < gramNodeU p i := gramNodeU_pos hi p
  have huv : gramNodeU p i ≤ gramNodeV 64 i := (gramNode_spec hp ⟨i, hi⟩).2.2
  have hgroups : ∀ g' < 5, groupCheck (ballWords (gramNodeU p i) (gramNodeV 64 i))
      (gramNodeU p i) (gramNodeV 64 i) (familyShift p) g' (ballTables p i g') = true :=
    fun g' hg' ↦ h.groups g' hg'
  have hflag := h.flags g hg
  rw [ballBlockOut_eq_blockOut p i hg] at hflag ⊢
  exact blockOut_rescaled_cs_of_groupCheck (s := familyShift p) hu huv
    ((familyShift_le p).trans (by norm_num)) h.entry (shiftRight_tableWeight_le hp hi)
    (tabs := ballTables p i) hgroups hT hg hflag hab hb

end NavierStokes.Nonuniqueness.Exact.OddBall
