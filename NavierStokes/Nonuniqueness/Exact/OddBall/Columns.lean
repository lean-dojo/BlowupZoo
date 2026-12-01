/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.OddResidualTable
public import NavierStokes.Nonuniqueness.Determinant.OddBallRowsSpec
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.TableFieldMeridian
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.InnerCombination
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.TraceFormSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ball integrals of the raw residual columns from the columns with the stored eigenfunction

## Motivation

The bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is reduced to enclosures of
the integrals over the ball `Ω` of radius `32` of `⟨q_i, E_j⟩` and `⟨E_i, E_j⟩`, for the raw
residual columns `E_j = Q ψ̄_j + R_j - μ_j v̄` at the stored eigenvalue
(`OddMatrix.BallEnclosures`). The column contains the normalized eigenfunction
`v̄ = v_raw / ‖v_raw‖`, and `‖v_raw‖` is no rational number, so a kernel family cannot form `v̄`.
It forms the columns `X_j = Q ψ̄_j + R_j - μ_j v_raw` with the stored eigenfunction. Which
integrals of the fields `X_j` and `Q ψ̄_i` give the integrals of the columns `E_j`, and how far
off are they when only a bound of `‖v_raw‖⁻¹ - 1` is known?

## The idea

Write `V = v_raw` and `δ = ‖v_raw‖⁻¹ - 1`. Then `v̄ = V + δ V`, so at every point

`E_j = X_j - μ_j δ V`.

The pairing is bilinear and every field is square integrable on the ball, so

* `∫_Ω ⟨q_i, E_j⟩ = ν_i⁻¹ (∫_Ω ⟨Q ψ̄_i, X_j⟩ - μ_j δ ∫_Ω ⟨Q ψ̄_i, V⟩)`, since `q_i = ν_i⁻¹ Q ψ̄_i`;
* `∫_Ω ⟨E_i, E_j⟩ = ∫_Ω ⟨X_i, X_j⟩ - μ_j δ ∫_Ω ⟨X_i, V⟩ - μ_i δ ∫_Ω ⟨X_j, V⟩
  + μ_i μ_j δ² ∫_Ω |V|²`.

The terms with `δ` are small and need no value. By the Cauchy-Schwarz inequality on the ball a
pairing with `V` is at most the norm of the other field on the ball times the norm of `V`, and
`∫_Ω |V|² ≤ ‖v_raw‖² ≤ 4` as soon as `|δ| ≤ 1/2`. So with `|δ| ≤ ρ ≤ 1/2`,
`∫_Ω |Q ψ̄_i|² ≤ a²` and `∫_Ω |X_j|² ≤ x_j²`:

* `|∫_Ω ⟨q_i, E_j⟩ - ν_i⁻¹ ∫_Ω ⟨Q ψ̄_i, X_j⟩| ≤ |ν_i⁻¹| · 2 |μ_j| ρ a`;
* `|∫_Ω ⟨E_i, E_j⟩ - ∫_Ω ⟨X_i, X_j⟩| ≤ 2 ρ (|μ_j| x_i + |μ_i| x_j) + 4 ρ² |μ_i| |μ_j|`.

The table part of `X_j`, the field `T'_j = R_j - μ_j V`, is known through tables as the table
part `T_j` of `E_j` is, without the factor `‖v_raw‖⁻¹`: the residual tables of `Φ_j` minus
`μ_j` times the weighted velocity tables of the stored eigenfunction. These are the two tables
whose rows in `θ` the row programs compute at a node. At the node `r = 32 u / v` of the ball
rule the frame components of `T'_j` are `cos² β / sin β` times the tables at
`β = arctan (r / 22) = arctan (16 u / (11 v))`.

## Main results

All for one example, the 25 odd inverse fields and the eigenpair of the November data.

* `columnTableField`, `columnTableTrig`, `isTableField_columnTableField`,
  `columnTableTrig_apply`, `eval_columnTableTrig` (all `β`, `θ`): the field `T'_j`, its tables
  of the degrees `(2007, 1001)` at the scale `22`, and the tables through the residual tables
  and the weighted velocity tables.
* `arctan_node_div_eq_ballBeta` (all `u`, `v`), `inner_frame_columnTableField_point` (all
  nodes `u > 0`, `v > 0`, all `0 < θ < π`): the compactified radius of a node, and the frame
  components of `T'_j` on the meridian of a node.
* `ballColumn`, `memLp_two_ballColumn`, `rawResidualOddAt_eq_ballColumn_sub`,
  `residualTableOdd_eq_columnTableField_sub` (all points): the column `X_j`, and
  `E_j = X_j - μ_j δ V`, `T_j = T'_j - μ_j δ V`.
* `setIntegral_inner_qOdd_rawResidualOddAt`, `setIntegral_inner_rawResidualOddAt`: the two
  ball integrals, exactly.
* `rawNorm_le_two_of_abs_inv_sub_one_le`, `setIntegral_norm_sq_rawEigenfunction_le`,
  `abs_setIntegral_inner_rawEigenfunction_le` (all `ρ ≤ 1/2`, all sets `s`, all fields that
  are square integrable on `s`): `‖v_raw‖ ≤ 2`, `∫_s |V|² ≤ ‖v_raw‖²` and `|∫_s ⟨f, V⟩| ≤ 2 a`
  for `∫_s |f|² ≤ a²`.
* `abs_setIntegral_inner_qOdd_rawResidualOddAt_sub_le`,
  `abs_setIntegral_inner_rawResidualOddAt_sub_le` (all `ρ ≤ 1/2`, all bounds of the diagonal
  integrals): the two enclosures.

## Relations

Uses `November.rawResidualOddAt_eq_smul_qOdd_add`, `residualTableOdd`,
`isTableField_rawResidual_rawInverseOdd`, `isTableField_rawEigenfunction`
(`Exact/Candidates/OddResidualTable.lean`), `IsTableField.sub`, `const_smul`, `resize`
(`TableField.lean`, staged), `IsTableField.inner_frame_point` (`TableFieldMeridian.lean`,
staged), `PDE.Analysis.integral_inner_sub_smul_right`, `integral_inner_sub_smul_sub_smul`
(`InnerCombination.lean`, staged), `PDE.Analysis.abs_integral_inner_le_mul`
(`TraceFormSplit.lean`, staged), PDEAtlas's `integral_norm_sq_eq_eLpNorm_toReal_sq` and level
8's `Determinant.ballBeta`.
`OddFields.arctan_node_eq_ballBeta` (`Exact/OddFields/BallRowSound.lean`) is
`arctan_node_div_eq_ballBeta` with the scale of a stored field in the place of `22`; it is not
derived from the statement here. The two parity hypotheses of `columnTable_sound`
(`Exact/OddBall/ColumnTableSound.lean`) for the two triples of tables are two `example`s. The
corollary for `OddMatrix.BallEnclosures`, the multipliers as numbers and the columns as the
fields `blockField columnTableField` of the node kernel are in
`ExactCert/OddBall/ColumnEnclosures.lean`.

## What stays open

Nothing is enclosed here: the bound `ρ` of `‖v_raw‖⁻¹ - 1`, the integrals of the fields `X_j`
and `Q ψ̄_i` and the bounds of the diagonal integrals are hypotheses. A bound of `ρ` in this
tree is `2.001·10⁻⁶` (`OddFields.abs_inv_rawNorm_sub_one_le`,
`ExactCert/OddFields/CrossFinal.lean`). The pairings `∫_Ω ⟨Q ψ̄_i, V⟩` are bounded here by the
Cauchy-Schwarz inequality. They have a certificate over `ℝ³`, where `Q` vanishes off the ball
(`November.abs_integral_inner_Q_psiOdd_rawEigenfunction_sub_le`,
`ExactCert/OddCentres/Bound.lean`), and `setIntegral_inner_qOdd_rawResidualOddAt` takes any
bound of them. The factor `2` for `‖v_raw‖` is not sharp.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open MeasureTheory PDE.Analysis PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.FiniteRank (velocityParityθ₀ velocityParityθπ)
open NavierStokes.Nonuniqueness.Determinant (ballBeta)
open NavierStokes.Nonuniqueness.Exact.November (rawInverseOdd multiplier rawEigenfunction
  rawEigenvalue rawNorm vbar profile Q psiOdd qOdd oddEigenTable rawResidualOddAt
  residualTableOdd memLp_two_Q_psiOdd memLp_rawEigenfunction rawNorm_pos
  isTableField_rawResidual_rawInverseOdd isTableField_rawEigenfunction
  rawResidualOddAt_eq_smul_qOdd_add)
open scoped RealInnerProductSpace

/-! ### The table part of a column, with the stored eigenfunction -/

/-- **The table part of a column with the stored eigenfunction in the place of the normalized
one**: `T'_j = R_j - μ_j V`, with `R_j = 𝓛^U Φ_j - λ_raw Φ_j - ∇p_j` the residual of the stored
field `Φ_j` at the stored eigenvalue, `μ_j` the stored multiplier and `V` the stored
eigenfunction. The table part of the paper's column at the stored eigenvalue is
`T_j = T'_j - μ_j (‖v_raw‖⁻¹ - 1) V` (`residualTableOdd_eq_columnTableField_sub`). -/
def columnTableField (j : Fin 25) : ℝ^3 → ℝ^3 :=
  (rawInverseOdd j).rawResidual profile rawEigenvalue -
    multiplier j • rawEigenfunction.cartesianVelocity

/-- The tables of `columnTableField j`, of the degrees `(2007, 1001)`: the residual tables of
`Φ_j` at the stored eigenvalue minus `μ_j` times the padded weighted velocity tables of the
stored eigenfunction. -/
def columnTableTrig (j : Fin 25) : Fin 3 → TrigPoly2 2007 1001 ℝ :=
  (fun k ↦ ((rawInverseOdd j).rawResidualTrig profile rawEigenvalue k : TrigPoly2 2007 1001 ℝ)) -
    multiplier j • fun k ↦
      ((rawEigenfunction.weightedVelocityTrig k).resize : TrigPoly2 2007 1001 ℝ)

/-- **The field `T'_j` is known through its tables**, at the scale `22`, with the parities of a
velocity. -/
theorem isTableField_columnTableField (j : Fin 25) :
    IsTableField 22 velocityParityθ₀ velocityParityθπ (columnTableField j) (columnTableTrig j) :=
  (isTableField_rawResidual_rawInverseOdd rawEigenvalue j).sub
    ((isTableField_rawEigenfunction.resize (by norm_num) (by norm_num)).const_smul (multiplier j))

/-- The table of the component `i` of `T'_j`, as a table of the degrees `(2007, 1001)`: the
residual table of `Φ_j` at the stored eigenvalue minus `μ_j` times the padded weighted
velocity table of the stored eigenfunction. By definition. -/
theorem columnTableTrig_apply (j : Fin 25) (i : Fin 3) :
    columnTableTrig j i =
      ((rawInverseOdd j).rawResidualTrig profile rawEigenvalue i : TrigPoly2 2007 1001 ℝ) -
        multiplier j •
          ((rawEigenfunction.weightedVelocityTrig i).resize : TrigPoly2 2007 1001 ℝ) :=
  rfl

/-- **The tables of `T'_j` through the two tables that the row programs know.** At every
`(β, θ)` the table of the component `i` is the residual table of `Φ_j` at the stored eigenvalue
minus `μ_j` times the weighted velocity table of the stored eigenfunction: padding a table
does not change its values. -/
theorem eval_columnTableTrig (j : Fin 25) (i : Fin 3) (β θ : ℝ) :
    (columnTableTrig j i).eval β θ =
      ((rawInverseOdd j).rawResidualTrig profile rawEigenvalue i :
          TrigPoly2 2007 1001 ℝ).eval β θ -
        multiplier j * (rawEigenfunction.weightedVelocityTrig i).eval β θ := by
  rw [columnTableTrig_apply, TrigPoly2.eval_sub, TrigPoly2.eval_smul,
    Algebra.algebraMap_self_apply, TrigPoly2.eval_resize (by norm_num) (by norm_num)]

/-- The residual tables of `Φ_j` at the stored eigenvalue have the parities in `θ` about `0` of
a velocity: a part of `November.isTableField_rawResidual_rawInverseOdd`. With the next
statement these are the two parity hypotheses of `columnTable_sound`
(`Exact/OddBall/ColumnTableSound.lean`) for the tables of a column. -/
example (j : Fin 25) (k : Fin 3) :
    TrigPoly2.ParityAtθ 0 (velocityParityθ₀ k)
      ((rawInverseOdd j).rawResidualTrig profile rawEigenvalue k : TrigPoly2 2007 1001 ℝ) :=
  (isTableField_rawResidual_rawInverseOdd rawEigenvalue j).parityθ₀ k

/-- The weighted velocity tables of the stored eigenfunction have the parities in `θ` about `0`
of a velocity: `Eigenpair.CandidateCoefficients.weightedVelocityTrig_parityAtθ_zero` at the
stored eigenfunction. -/
example (k : Fin 3) :
    TrigPoly2.ParityAtθ 0 (velocityParityθ₀ k) (rawEigenfunction.weightedVelocityTrig k) :=
  rawEigenfunction.weightedVelocityTrig_parityAtθ_zero k

/-- **The compactified radius of a node of the ball rule at the scale `22`**: for the node
`r = 32 u / v`, `arctan (r / 22)` is `ballBeta u v = arctan (16 u / (11 v))`, for all `u`, `v`.
`OddFields.arctan_node_eq_ballBeta` is the same identity with the scale of a stored field. -/
theorem arctan_node_div_eq_ballBeta (u v : ℕ) :
    Real.arctan (32 * (u : ℝ) / v / 22) = ballBeta u v := by
  have h : (32 : ℝ) * u / v / 22 = 16 * u / (11 * v) := by ring
  rw [ballBeta, h]

/-- **The frame components of `T'_j` at a node of the ball rule.** At the node `r = 32 u / v`
with `u > 0`, `v > 0` and at `0 < θ < π`, component `i` of `T'_j` at the meridian point of
radius `r` and polar angle `θ` is `cos² β / sin β` times the table `columnTableTrig j i` at
`β = ballBeta u v = arctan (16 u / (11 v))` and `θ`. It is `IsTableField.inner_frame_point` at
the scale `22`. -/
theorem inner_frame_columnTableField_point {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (j : Fin 25)
    (i : Fin 3) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    ⟪frame θ 0 i, columnTableField j (point (32 * u / v) θ 0)⟫ =
      Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) *
        (columnTableTrig j i).eval (ballBeta u v) θ := by
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hr : (0 : ℝ) < 32 * u / v := by positivity
  have h := (isTableField_columnTableField j).inner_frame_point (by norm_num) hr hθ 0 i
  rw [arctan_node_div_eq_ballBeta u v] at h
  exact h

/-- **The table part of the paper's column from the one with the stored eigenfunction**, at the
stored eigenvalue and at every point: `T_j = T'_j - μ_j (‖v_raw‖⁻¹ - 1) V`, because
`v̄ = ‖v_raw‖⁻¹ V`. -/
theorem residualTableOdd_eq_columnTableField_sub (j : Fin 25) (x : ℝ^3) :
    residualTableOdd rawEigenvalue j x =
      columnTableField j x -
        (multiplier j * (rawNorm⁻¹ - 1)) • rawEigenfunction.cartesianVelocity x := by
  have h1 : residualTableOdd rawEigenvalue j x =
      (rawInverseOdd j).rawResidual profile rawEigenvalue x - multiplier j • vbar x := rfl
  have h2 : columnTableField j x = (rawInverseOdd j).rawResidual profile rawEigenvalue x -
      multiplier j • rawEigenfunction.cartesianVelocity x := rfl
  have h3 : vbar x = rawNorm⁻¹ • rawEigenfunction.cartesianVelocity x := rfl
  rw [h1, h2, h3]
  module

/-! ### The column with the stored eigenfunction -/

/-- **The column `X_j = Q ψ̄_j + T'_j`** that a kernel family computes: the raw residual column
at the stored eigenvalue with the stored eigenfunction in the place of the normalized one. The
column of the paper is `E_j = X_j - μ_j (‖v_raw‖⁻¹ - 1) V`
(`rawResidualOddAt_eq_ballColumn_sub`). -/
def ballColumn (j : Fin 25) (x : ℝ^3) : ℝ^3 := Q x (psiOdd j x) + columnTableField j x

/-- The column `X_j` is in `L²(ℝ³)`: `Q ψ̄_j` is, and a field known through tables is. -/
theorem memLp_two_ballColumn (j : Fin 25) : MemLp (ballColumn j) 2 volume := by
  have h : MemLp (fun x ↦ Q x (psiOdd j x) + columnTableField j x) 2 volume :=
    (memLp_two_Q_psiOdd j).add (isTableField_columnTableField j).memLp
  exact h

/-- **`E_j = X_j - μ_j (‖v_raw‖⁻¹ - 1) V`** at every point: the raw residual column at the
stored eigenvalue is the column with the stored eigenfunction minus a multiple of the stored
eigenfunction, because `v̄ = ‖v_raw‖⁻¹ V`. -/
theorem rawResidualOddAt_eq_ballColumn_sub (j : Fin 25) (x : ℝ^3) :
    rawResidualOddAt rawEigenvalue j x =
      ballColumn j x -
        (multiplier j * (rawNorm⁻¹ - 1)) • rawEigenfunction.cartesianVelocity x := by
  have hq : oddEigenTable.eigenvalue j • qOdd j x = Q x (psiOdd j x) := by
    rw [qOdd, smul_smul, mul_inv_cancel₀ (oddEigenTable.eigenvalue_ne_zero j), one_smul]
  rw [rawResidualOddAt_eq_smul_qOdd_add, hq, residualTableOdd_eq_columnTableField_sub,
    ballColumn]
  exact (add_sub_assoc _ _ _).symm

/-! ### The two ball integrals, exactly -/

/-- **The pairing of a field `q_i` with a raw column over the ball, exactly**:
`∫_Ω ⟨q_i, E_j⟩ = ν_i⁻¹ (∫_Ω ⟨Q ψ̄_i, X_j⟩ - μ_j δ ∫_Ω ⟨Q ψ̄_i, V⟩)` with `δ = ‖v_raw‖⁻¹ - 1`, the
columns `E_j` at the stored eigenvalue and `Ω` the ball of radius `32`. The field `q_i` is
`ν_i⁻¹ Q ψ̄_i`, and the three fields are square integrable on the ball. -/
theorem setIntegral_inner_qOdd_rawResidualOddAt (i j : Fin 25) :
    ∫ x in Metric.ball (0 : ℝ^3) 32, ⟪qOdd i x, rawResidualOddAt rawEigenvalue j x⟫ =
      (oddEigenTable.eigenvalue i)⁻¹ *
        ((∫ x in Metric.ball (0 : ℝ^3) 32, ⟪Q x (psiOdd i x), ballColumn j x⟫) -
          multiplier j * (rawNorm⁻¹ - 1) *
            ∫ x in Metric.ball (0 : ℝ^3) 32,
              ⟪Q x (psiOdd i x), rawEigenfunction.cartesianVelocity x⟫) := by
  have hA : MemLp (fun x ↦ Q x (psiOdd i x)) 2
      (volume.restrict (Metric.ball (0 : ℝ^3) 32)) := (memLp_two_Q_psiOdd i).restrict _
  have hX := (memLp_two_ballColumn j).restrict (Metric.ball (0 : ℝ^3) 32)
  have hV := memLp_rawEigenfunction.restrict (Metric.ball (0 : ℝ^3) 32)
  have hpt : (fun x ↦ ⟪qOdd i x, rawResidualOddAt rawEigenvalue j x⟫) = fun x ↦
      (oddEigenTable.eigenvalue i)⁻¹ * ⟪Q x (psiOdd i x), ballColumn j x -
        (multiplier j * (rawNorm⁻¹ - 1)) • rawEigenfunction.cartesianVelocity x⟫ :=
    funext fun x ↦ by
      rw [rawResidualOddAt_eq_ballColumn_sub j x, qOdd, real_inner_smul_left]
  rw [hpt, integral_const_mul]
  exact congrArg ((oddEigenTable.eigenvalue i)⁻¹ * ·)
    (integral_inner_sub_smul_right hA hX hV _)

/-- **The pairing of two raw columns over the ball, exactly**:
`∫_Ω ⟨E_i, E_j⟩ = ∫_Ω ⟨X_i, X_j⟩ - μ_j δ ∫_Ω ⟨X_i, V⟩ - μ_i δ ∫_Ω ⟨X_j, V⟩ + μ_i δ μ_j δ ∫_Ω ⟨V, V⟩`
with `δ = ‖v_raw‖⁻¹ - 1`, the columns `E_j` at the stored eigenvalue and `Ω` the ball of radius
`32`. It is the expansion of the pairing of two combinations
(`PDE.Analysis.integral_inner_sub_smul_sub_smul`) on the ball. -/
theorem setIntegral_inner_rawResidualOddAt (i j : Fin 25) :
    ∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪rawResidualOddAt rawEigenvalue i x, rawResidualOddAt rawEigenvalue j x⟫ =
      (∫ x in Metric.ball (0 : ℝ^3) 32, ⟪ballColumn i x, ballColumn j x⟫) -
          multiplier j * (rawNorm⁻¹ - 1) *
            (∫ x in Metric.ball (0 : ℝ^3) 32,
              ⟪ballColumn i x, rawEigenfunction.cartesianVelocity x⟫) -
          multiplier i * (rawNorm⁻¹ - 1) *
            (∫ x in Metric.ball (0 : ℝ^3) 32,
              ⟪ballColumn j x, rawEigenfunction.cartesianVelocity x⟫) +
        multiplier i * (rawNorm⁻¹ - 1) * (multiplier j * (rawNorm⁻¹ - 1)) *
          ∫ x in Metric.ball (0 : ℝ^3) 32,
            ⟪rawEigenfunction.cartesianVelocity x, rawEigenfunction.cartesianVelocity x⟫ := by
  have hXi := (memLp_two_ballColumn i).restrict (Metric.ball (0 : ℝ^3) 32)
  have hXj := (memLp_two_ballColumn j).restrict (Metric.ball (0 : ℝ^3) 32)
  have hV := memLp_rawEigenfunction.restrict (Metric.ball (0 : ℝ^3) 32)
  have hpt : (fun x ↦
        ⟪rawResidualOddAt rawEigenvalue i x, rawResidualOddAt rawEigenvalue j x⟫) = fun x ↦
      ⟪ballColumn i x -
          (multiplier i * (rawNorm⁻¹ - 1)) • rawEigenfunction.cartesianVelocity x,
        ballColumn j x -
          (multiplier j * (rawNorm⁻¹ - 1)) • rawEigenfunction.cartesianVelocity x⟫ :=
    funext fun x ↦ by
      rw [rawResidualOddAt_eq_ballColumn_sub i x, rawResidualOddAt_eq_ballColumn_sub j x]
  rw [hpt]
  exact integral_inner_sub_smul_sub_smul hXi hXj hV hV _ _

/-! ### The norm of the stored eigenfunction, and the pairings with it -/

/-- **The norm of the stored eigenfunction is at most `2`** as soon as `‖v_raw‖⁻¹` is within
`ρ ≤ 1/2` of `1`: then `‖v_raw‖⁻¹ ≥ 1/2`. -/
theorem rawNorm_le_two_of_abs_inv_sub_one_le {ρ : ℝ} (hρ : |rawNorm⁻¹ - 1| ≤ ρ)
    (hρ2 : ρ ≤ 1 / 2) : rawNorm ≤ 2 := by
  have h1 : (1 : ℝ) / 2 ≤ rawNorm⁻¹ := by
    have h := (abs_le.mp hρ).1
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 rawNorm_pos.le
  rw [inv_mul_cancel₀ rawNorm_pos.ne'] at h2
  linarith

/-- **The integral of `|V|²` over any set is at most `‖v_raw‖²`**, for the stored eigenfunction
`V`: the integrand is not negative, and its integral over `ℝ³` is the square of the `L²`
norm. -/
theorem setIntegral_norm_sq_rawEigenfunction_le (s : Set (ℝ^3)) :
    ∫ x in s, ‖rawEigenfunction.cartesianVelocity x‖ ^ 2 ≤ rawNorm ^ 2 := by
  have hint : Integrable (fun x ↦ ‖rawEigenfunction.cartesianVelocity x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm memLp_rawEigenfunction.aestronglyMeasurable).mp
      memLp_rawEigenfunction
  have h : ∫ x in s, ‖rawEigenfunction.cartesianVelocity x‖ ^ 2 ≤
      ∫ x, ‖rawEigenfunction.cartesianVelocity x‖ ^ 2 :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)
  rw [rawNorm]
  exact h.trans_eq (integral_norm_sq_eq_eLpNorm_toReal_sq memLp_rawEigenfunction)

/-- **The integral of `|V|²` over any set is at most `2²`** as soon as `‖v_raw‖⁻¹` is within
`ρ ≤ 1/2` of `1`: it is at most `‖v_raw‖²`, and `‖v_raw‖ ≤ 2`. -/
theorem setIntegral_norm_sq_rawEigenfunction_le_two_sq {ρ : ℝ} (hρ : |rawNorm⁻¹ - 1| ≤ ρ)
    (hρ2 : ρ ≤ 1 / 2) (s : Set (ℝ^3)) :
    ∫ x in s, ‖rawEigenfunction.cartesianVelocity x‖ ^ 2 ≤ 2 ^ 2 :=
  (setIntegral_norm_sq_rawEigenfunction_le s).trans
    (pow_le_pow_left₀ rawNorm_pos.le (rawNorm_le_two_of_abs_inv_sub_one_le hρ hρ2) 2)

/-- **A pairing with the stored eigenfunction over a set.** If `‖v_raw‖⁻¹` is within `ρ ≤ 1/2`
of `1` and `∫_s |f|² ≤ a²` with `a ≥ 0`, for a set `s` and a field `f` that is square integrable
on `s`, then `|∫_s ⟨f, V⟩| ≤ 2 a`: the Cauchy-Schwarz inequality on `s`, and `∫_s |V|² ≤ 2²`. -/
theorem abs_setIntegral_inner_rawEigenfunction_le {ρ a : ℝ} (hρ : |rawNorm⁻¹ - 1| ≤ ρ)
    (hρ2 : ρ ≤ 1 / 2) {s : Set (ℝ^3)} {f : ℝ^3 → ℝ^3} (hf : MemLp f 2 (volume.restrict s))
    (ha : 0 ≤ a) (hfa : ∫ x in s, ‖f x‖ ^ 2 ≤ a ^ 2) :
    |∫ x in s, ⟪f x, rawEigenfunction.cartesianVelocity x⟫| ≤ a * 2 :=
  abs_integral_inner_le_mul (b := 2) hf (memLp_rawEigenfunction.restrict s) ha (by norm_num)
    hfa (setIntegral_norm_sq_rawEigenfunction_le_two_sq hρ hρ2 s)

/-! ### The enclosures -/

/-- For real numbers, `|n (J - m d p) - n J| ≤ |n| · 2 |m| ρ a` if `|d| ≤ ρ` and `|p| ≤ 2 a`. -/
private theorem abs_mul_sub_sub_le {n J m d p ρ a : ℝ} (hd : |d| ≤ ρ) (hp : |p| ≤ a * 2) :
    |n * (J - m * d * p) - n * J| ≤ |n| * (2 * |m| * ρ * a) := by
  have hρ0 : 0 ≤ ρ := (abs_nonneg d).trans hd
  have e : n * (J - m * d * p) - n * J = -(n * (m * (d * p))) := by ring
  have h1 : |d * p| ≤ ρ * (a * 2) := by
    rw [abs_mul]
    exact mul_le_mul hd hp (abs_nonneg p) hρ0
  have h2 : |m * (d * p)| ≤ |m| * (ρ * (a * 2)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg m)
  rw [e, abs_neg, abs_mul]
  refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg n)).trans_eq ?_
  ring

/-- For real numbers, `|(X - m₂ d p₁ - m₁ d p₂ + m₁ d (m₂ d) w) - X|` is at most
`2 ρ (|m₂| a₁ + |m₁| a₂) + 4 ρ² |m₁| |m₂|` if `|d| ≤ ρ`, `|p₁| ≤ 2 a₁`, `|p₂| ≤ 2 a₂` and
`|w| ≤ 4`. -/
private theorem abs_sub_sub_add_sub_le {X p₁ p₂ w m₁ m₂ d ρ a₁ a₂ : ℝ} (hd : |d| ≤ ρ)
    (hp₁ : |p₁| ≤ a₁ * 2) (hp₂ : |p₂| ≤ a₂ * 2) (hw : |w| ≤ 2 * 2) :
    |X - m₂ * d * p₁ - m₁ * d * p₂ + m₁ * d * (m₂ * d) * w - X| ≤
      2 * ρ * (|m₂| * a₁ + |m₁| * a₂) + 4 * ρ ^ 2 * |m₁| * |m₂| := by
  have hρ0 : 0 ≤ ρ := (abs_nonneg d).trans hd
  have e : X - m₂ * d * p₁ - m₁ * d * p₂ + m₁ * d * (m₂ * d) * w - X =
      -(m₂ * (d * p₁)) + -(m₁ * (d * p₂)) + m₁ * m₂ * (d * (d * w)) := by ring
  have h1 : |d * p₁| ≤ ρ * (a₁ * 2) := by
    rw [abs_mul]
    exact mul_le_mul hd hp₁ (abs_nonneg p₁) hρ0
  have h2 : |d * p₂| ≤ ρ * (a₂ * 2) := by
    rw [abs_mul]
    exact mul_le_mul hd hp₂ (abs_nonneg p₂) hρ0
  have h3 : |d * w| ≤ ρ * (2 * 2) := by
    rw [abs_mul]
    exact mul_le_mul hd hw (abs_nonneg w) hρ0
  have h4 : |d * (d * w)| ≤ ρ * (ρ * (2 * 2)) := by
    rw [abs_mul]
    exact mul_le_mul hd h3 (abs_nonneg (d * w)) hρ0
  have t1 : |-(m₂ * (d * p₁))| ≤ |m₂| * (ρ * (a₁ * 2)) := by
    rw [abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg m₂)
  have t2 : |-(m₁ * (d * p₂))| ≤ |m₁| * (ρ * (a₂ * 2)) := by
    rw [abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg m₁)
  have t3 : |m₁ * m₂ * (d * (d * w))| ≤ |m₁| * |m₂| * (ρ * (ρ * (2 * 2))) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left h4 (mul_nonneg (abs_nonneg m₁) (abs_nonneg m₂))
  rw [e]
  refine ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)).trans_eq ?_
  ring

/-- **The pairing of a field `q_i` with a raw column over the ball, from the column with the
stored eigenfunction.** Let `‖v_raw‖⁻¹` be within `ρ ≤ 1/2` of `1` and `∫_Ω |Q ψ̄_i|² ≤ a²` with
`a ≥ 0`, for the ball `Ω` of radius `32`. Then

`|∫_Ω ⟨q_i, E_j⟩ - ν_i⁻¹ ∫_Ω ⟨Q ψ̄_i, X_j⟩| ≤ |ν_i⁻¹| · 2 |μ_j| ρ a`,

with the columns `E_j` at the stored eigenvalue. The difference is
`-ν_i⁻¹ μ_j (‖v_raw‖⁻¹ - 1) ∫_Ω ⟨Q ψ̄_i, V⟩` (`setIntegral_inner_qOdd_rawResidualOddAt`), and
the pairing with `V` is at most `2 a`. -/
theorem abs_setIntegral_inner_qOdd_rawResidualOddAt_sub_le {ρ a : ℝ}
    (hρ : |rawNorm⁻¹ - 1| ≤ ρ) (hρ2 : ρ ≤ 1 / 2) (i j : Fin 25) (ha : 0 ≤ a)
    (hA : ∫ x in Metric.ball (0 : ℝ^3) 32, ‖Q x (psiOdd i x)‖ ^ 2 ≤ a ^ 2) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32, ⟪qOdd i x, rawResidualOddAt rawEigenvalue j x⟫) -
        (oddEigenTable.eigenvalue i)⁻¹ *
          ∫ x in Metric.ball (0 : ℝ^3) 32, ⟪Q x (psiOdd i x), ballColumn j x⟫| ≤
      |(oddEigenTable.eigenvalue i)⁻¹| * (2 * |multiplier j| * ρ * a) := by
  have hQ : MemLp (fun x ↦ Q x (psiOdd i x)) 2
      (volume.restrict (Metric.ball (0 : ℝ^3) 32)) := (memLp_two_Q_psiOdd i).restrict _
  have hI := abs_setIntegral_inner_rawEigenfunction_le hρ hρ2 hQ ha hA
  rw [setIntegral_inner_qOdd_rawResidualOddAt]
  exact abs_mul_sub_sub_le hρ hI

/-- **The pairing of two raw columns over the ball, from the columns with the stored
eigenfunction.** Let `‖v_raw‖⁻¹` be within `ρ ≤ 1/2` of `1`, and `∫_Ω |X_i|² ≤ x_i²`,
`∫_Ω |X_j|² ≤ x_j²` with `x_i, x_j ≥ 0`, for the ball `Ω` of radius `32`. Then

`|∫_Ω ⟨E_i, E_j⟩ - ∫_Ω ⟨X_i, X_j⟩| ≤ 2 ρ (|μ_j| x_i + |μ_i| x_j) + 4 ρ² |μ_i| |μ_j|`,

with the columns `E_j` at the stored eigenvalue. The difference is the three terms with
`‖v_raw‖⁻¹ - 1` of `setIntegral_inner_rawResidualOddAt`; the pairings of `X_i`, `X_j` with `V`
are at most `2 x_i`, `2 x_j`, and `∫_Ω |V|² ≤ 4`. -/
theorem abs_setIntegral_inner_rawResidualOddAt_sub_le {ρ xi xj : ℝ}
    (hρ : |rawNorm⁻¹ - 1| ≤ ρ) (hρ2 : ρ ≤ 1 / 2) (i j : Fin 25) (hxi : 0 ≤ xi) (hxj : 0 ≤ xj)
    (hXi : ∫ x in Metric.ball (0 : ℝ^3) 32, ‖ballColumn i x‖ ^ 2 ≤ xi ^ 2)
    (hXj : ∫ x in Metric.ball (0 : ℝ^3) 32, ‖ballColumn j x‖ ^ 2 ≤ xj ^ 2) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32,
          ⟪rawResidualOddAt rawEigenvalue i x, rawResidualOddAt rawEigenvalue j x⟫) -
        ∫ x in Metric.ball (0 : ℝ^3) 32, ⟪ballColumn i x, ballColumn j x⟫| ≤
      2 * ρ * (|multiplier j| * xi + |multiplier i| * xj) +
        4 * ρ ^ 2 * |multiplier i| * |multiplier j| := by
  have hV := memLp_rawEigenfunction.restrict (Metric.ball (0 : ℝ^3) 32)
  have hPi := abs_setIntegral_inner_rawEigenfunction_le hρ hρ2
    ((memLp_two_ballColumn i).restrict (Metric.ball (0 : ℝ^3) 32)) hxi hXi
  have hPj := abs_setIntegral_inner_rawEigenfunction_le hρ hρ2
    ((memLp_two_ballColumn j).restrict (Metric.ball (0 : ℝ^3) 32)) hxj hXj
  have hW := abs_setIntegral_inner_rawEigenfunction_le hρ hρ2 hV (by norm_num : (0 : ℝ) ≤ 2)
    (setIntegral_norm_sq_rawEigenfunction_le_two_sq hρ hρ2 (Metric.ball (0 : ℝ^3) 32))
  rw [setIntegral_inner_rawResidualOddAt]
  exact abs_sub_sub_add_sub_le hρ hPi hPj hW

end NavierStokes.Nonuniqueness.Exact.OddBall
