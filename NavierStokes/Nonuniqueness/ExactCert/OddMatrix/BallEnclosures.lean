/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.Enclosures
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddResidualTable
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.NormSqAddSmul
import CAS.Numerics.Tactic

/-!
# (4.78) from the ball integrals of the raw residual columns and their norms off the ball

## Motivation

(4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is reduced to enclosures of the
matrices `G_BR` and `GR` of the raw residual columns at the stored eigenvalue
(`residual_le_of_radii`). A certificate does not reach these matrices in one piece: the columns
are ball modes plus a table in the ball `Ω` of radius `32`, and a table alone off it. Which
statements about the ball and about the outside, each of the kind that one family of nodes
proves, give (4.78)?

## The idea

`G_BR i j = ∫_Ω ⟨q_i, E_j⟩`, because `q_i` vanishes off the ball, and
`GR i j = ∫_Ω ⟨E_i, E_j⟩ + ∫_{ℝ³ ∖ Ω} ⟨T_i, T_j⟩` with the table parts `T_j` of the columns. The
second integral is small, and no value of it is needed: by the Cauchy-Schwarz inequality it is
at most `d` in absolute value as soon as the 25 integrals `∫_{ℝ³ ∖ Ω} |T_j|²` are at most `d`.
So a ball family that encloses the two families of ball integrals around the stored centres of
`G_BR` and `GR`, within `r₁₂` and `r_Ω`, and an upper bound `d` of the 25 norms off the ball,
enclose `GR` within `r_Ω + d`, and the test of (4.78) passes when the radii fit its shifts.

The stored centres of `GR` are those of the whole integral. The ball integral differs from the
centre by the part off the ball, at most `4.64·10⁻⁷` in absolute value in floating point (on the
diagonal it is below the centre), so `r_Ω` cannot be smaller than that.

## Main results

* `BallEnclosures r₁₂ r_Ω`: the two families of ball integrals of the raw residual columns at
  the stored eigenvalue within `r₁₂`, `r_Ω` of the stored centres of `G_BR` and `GR`, as a
  proposition (one example, the November data; all radii).
* `abs_setIntegral_compl_ball_inner_residualTableOdd_le` (one example; every number in the
  place of the eigenvalue, every `d`): the pairings of the table parts off the ball are at most
  `d` in absolute value if their 25 norms squared off the ball are at most `d`.
* `residual_le_of_ballEnclosures` (one example; all radii, all `d`, all weights `q > 0` with
  `25 (2⁻¹² / 25 + r₁₂ q) ≤ 2⁻¹¹` and `25 (r₁₂ + (r_Ω + d) q) ≤ q · 2⁻¹⁴`): (4.78) from the bound
  of the raw residual of the eigenpair, `BallEnclosures r₁₂ r_Ω` and the bound `d` of the 25
  norms off the ball.
* `setIntegral_norm_sq_residualTableOdd_le` (one example; every number in the place of the
  eigenvalue, every set, all `d₀`, `ρ`, `m`): the norm squared over a set of the table part
  `R_i - μ_i v̄` is at most `(√d₀ + m ρ ‖v_raw‖)²` if the one of `R_i - μ_i v_raw`, with the
  stored eigenfunction not normalized, is at most `d₀`, `|‖v_raw‖⁻¹ - 1| ≤ ρ` and `|μ_i| ≤ m`.
  The node family of the columns has the rows of `R_i - μ_i v_raw`.
* `binary64DyadicValue_multiplier_mem`, `abs_multiplier_le` (one example, the 25 stored
  multipliers; one comparison of rational numbers by the kernel): `|μ_j| ≤ 21`, a bound `m` for
  the statement above and for the ball family.

## Relations

`residual_le_of_radii` (`Enclosures.lean`); the splits at the ball
`November.crossQResidualOddAt_eq_setIntegral`, `gramResidualOddAt_eq_ball_add_compl` and the
tables of `T_j`, `isTableField_residualTableOdd` (`Exact/Candidates/OddResidualTable.lean`);
`PDE.Analysis.abs_integral_inner_le_eLpNorm_mul`, `integral_norm_sq_eq_eLpNorm_toReal_sq`
(PDEAtlas) on the measure restricted to the complement of the ball. `residual_le_of_radii`
asks for the two matrices in one piece; this module asks for
what the families prove. The norms off the ball are sums over the nodes of a period with the
weights of the interval `[arctan (32/22), π/2]`
(`November.integral_compl_ball_inner_residualTableOdd_eq_sum_integral`, `N > 4014`).
`setIntegral_norm_sq_residualTableOdd_le` is `PDE.Analysis.integral_norm_sq_add_const_smul_le`
(`Upstream/PDEAtlas/Analysis/MeasureTheory/Lp/NormSqAddSmul.lean`) on the measure restricted to
the set; its user is `OddPairing.setIntegral_compl_ball_norm_sq_residualTableOdd_le_of_nodeChecks`
(`ExactCert/OddPairing/ExteriorEnclosure.lean`), which bounds the norms off the ball by sums
over the nodes of the mesh `2008`, off the smaller ball whose edge is the node `1238` of that
mesh, so that no finer mesh is needed. `abs_multiplier_le` is used there with `m = 21`
(`ExactCert/OddPairing/ExteriorChecks.lean`) and in the assembly of the ball family
(`ExactCert/OddBall/BallAssemblyChecks.lean`, `ColumnBudgets.lean`, `RuleNumbers.lean`).

## What stays open

Nothing of the reduction. `BallEnclosures` and a bound `d` of the norms off the ball are not
proved in this module: the ball family of the odd residual columns proves
`BallEnclosures (2·10⁻⁶) (1.4·10⁻⁶)` (`ExactCert/OddBall/Bound.lean`), the node family of the
mesh `2008` proves `d = 5.3·10⁻⁷` (`ExactCert/OddPairing/ExteriorChecks.lean`), and
`OddFamilyBounds.lean` has (4.78) from the two. With `q = 4` the two conditions allow
`r₁₂ ≤ 2.44·10⁻⁶` and `r₁₂ / 4 + r_Ω + d ≤ 2.44·10⁻⁶`; in floating point the largest of the 25
norms squared off the ball is `4.64·10⁻⁷`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddMatrix

open MeasureTheory NavierStokes.Nonuniqueness.Exact.November
open CAS.Numerics (binary64DyadicValue)
open scoped RealInnerProductSpace

/-- **The enclosures of the ball integrals of the raw residual columns**, for the November
data: with the columns `E_j` at the stored eigenvalue and `Ω` the ball of radius `32`, every
integral `∫_Ω ⟨q_i, E_j⟩` is within `r₁₂` of the stored centre of `G_BR`, and every integral
`∫_Ω ⟨E_i, E_j⟩` within `rΩ` of the stored centre of `GR` (the centres in units of `2^-30`). -/
structure BallEnclosures (r₁₂ rΩ : ℝ) : Prop where
  /-- Every pairing over the ball of a field `q_i` with a raw column is within `r₁₂` of the
  centre of `G_BR`. -/
  crossQ : ∀ i j, |(∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪qOdd i x, rawResidualOddAt rawEigenvalue j x⟫) - (centerBR i j : ℝ) / 2 ^ 30| ≤ r₁₂
  /-- Every pairing over the ball of two raw columns is within `rΩ` of the centre of `GR`. -/
  gram : ∀ i j, |(∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪rawResidualOddAt rawEigenvalue i x, rawResidualOddAt rawEigenvalue j x⟫) -
        (centerR i j : ℝ) / 2 ^ 30| ≤ rΩ

/-- **The pairings of the table parts off the ball from their norms.** If the 25 integrals
`∫_{ℝ³ ∖ Ω} |T_j|²` of the table parts of the raw columns at `lam` are at most `d`, every pairing
`∫_{ℝ³ ∖ Ω} ⟨T_i, T_j⟩` is at most `d` in absolute value: the Cauchy-Schwarz inequality on the
complement of the ball, and `2 a b ≤ a² + b²`. -/
theorem abs_setIntegral_compl_ball_inner_residualTableOdd_le {lam d : ℝ}
    (hd : ∀ i, ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖residualTableOdd lam i x‖ ^ 2 ≤ d)
    (i j : Fin 25) :
    |∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ⟪residualTableOdd lam i x, residualTableOdd lam j x⟫| ≤
      d := by
  have hi := (isTableField_residualTableOdd lam i).memLp.restrict (Metric.ball (0 : ℝ^3) 32)ᶜ
  have hj := (isTableField_residualTableOdd lam j).memLp.restrict (Metric.ball (0 : ℝ^3) 32)ᶜ
  have h := PDE.Analysis.abs_integral_inner_le_eLpNorm_mul hi hj
  have ni := PDE.Analysis.integral_norm_sq_eq_eLpNorm_toReal_sq hi
  have nj := PDE.Analysis.integral_norm_sq_eq_eLpNorm_toReal_sq hj
  have di := hd i
  have dj := hd j
  rw [ni] at di
  rw [nj] at dj
  refine h.trans ?_
  nlinarith [sq_nonneg ((eLpNorm (residualTableOdd lam i) 2
    (volume.restrict (Metric.ball (0 : ℝ^3) 32)ᶜ)).toReal -
      (eLpNorm (residualTableOdd lam j) 2 (volume.restrict (Metric.ball (0 : ℝ^3) 32)ᶜ)).toReal)]

/-- **The norm of the table part `T_i = R_i - μ_i v̄` of a column over a set, from the column
with the stored eigenfunction.** Let `s` be any set, `lam` any number in the place of the
eigenvalue, and let the column `R_i(lam) - μ_i v_raw` with the stored eigenfunction, which is
not normalized, satisfy `∫_s |R_i - μ_i v_raw|² ≤ d₀`. If `|‖v_raw‖⁻¹ - 1| ≤ ρ` and `|μ_i| ≤ m`,
then

`∫_s |T_i|² ≤ (√d₀ + m ρ ‖v_raw‖)²`.

Since `v̄ = ‖v_raw‖⁻¹ v_raw`, `T_i = (R_i - μ_i v_raw) + μ_i (1 - ‖v_raw‖⁻¹) v_raw`, and the
`L²` norm of `v_raw` over `s` is at most its norm over `ℝ³`: the triangle inequality in `L²` of
the set (`PDE.Analysis.integral_norm_sq_add_const_smul_le`). With `s` the complement of the
ball of radius `32` and `lam` the stored eigenvalue the conclusion is the hypothesis `hd` of
`residual_le_of_ballEnclosures` for the field `i`. -/
theorem setIntegral_norm_sq_residualTableOdd_le {lam d₀ ρ m : ℝ} (i : Fin 25) (s : Set (ℝ^3))
    (hd : ∫ x in s, ‖(rawInverseOdd i).rawResidual profile lam x -
      multiplier i • rawEigenfunction.cartesianVelocity x‖ ^ 2 ≤ d₀)
    (hρ : |rawNorm⁻¹ - 1| ≤ ρ) (hm : |multiplier i| ≤ m) :
    ∫ x in s, ‖residualTableOdd lam i x‖ ^ 2 ≤ (Real.sqrt d₀ + m * ρ * rawNorm) ^ 2 := by
  have hf : MemLp (fun x ↦ (rawInverseOdd i).rawResidual profile lam x -
      multiplier i • rawEigenfunction.cartesianVelocity x) 2 (volume.restrict s) :=
    ((isTableField_rawResidual_rawInverseOdd lam i).memLp.sub
      (memLp_rawEigenfunction.const_smul (multiplier i))).restrict s
  have hg : MemLp rawEigenfunction.cartesianVelocity 2 (volume.restrict s) :=
    memLp_rawEigenfunction.restrict s
  -- the norm of `v_raw` over the set is at most its norm over the space
  have hgn : (eLpNorm rawEigenfunction.cartesianVelocity 2 (volume.restrict s)).toReal ≤
      rawNorm := by
    rw [rawNorm]
    exact ENNReal.toReal_mono memLp_rawEigenfunction.eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have key := PDE.Analysis.integral_norm_sq_add_const_smul_le hf hg
    (multiplier i * (1 - rawNorm⁻¹)) hd hgn
  -- the table part with `v̄` is the one with `v_raw` plus `μ_i (1 - ‖v_raw‖⁻¹) v_raw`
  have hpt : ∀ x, residualTableOdd lam i x =
      (rawInverseOdd i).rawResidual profile lam x -
          multiplier i • rawEigenfunction.cartesianVelocity x +
        (multiplier i * (1 - rawNorm⁻¹)) • rawEigenfunction.cartesianVelocity x := fun x ↦ by
    rw [residualTableOdd, Pi.sub_apply, Pi.smul_apply, vbar, smul_smul, mul_sub, mul_one,
      sub_smul]
    abel
  simp only [hpt]
  refine key.trans (pow_le_pow_left₀
    (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) rawNorm_pos.le))
    (add_le_add le_rfl ?_) 2)
  rw [abs_mul, abs_sub_comm 1 rawNorm⁻¹]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hm hρ (abs_nonneg _) ((abs_nonneg _).trans hm)) rawNorm_pos.le

/-- The dyadic values of the 25 stored multipliers lie between `-21` and `21`: a comparison of
rational numbers by the kernel. -/
theorem binary64DyadicValue_multiplier_mem : ∀ j : Fin 25,
    -21 ≤ binary64DyadicValue (Data.InverseOdd.multiplier j) ∧
      binary64DyadicValue (Data.InverseOdd.multiplier j) ≤ 21 := by
  cega

/-- **The 25 multipliers `μ_j` are at most `21` in absolute value**, the hypothesis `hm` of
`setIntegral_norm_sq_residualTableOdd_le` with `m = 21`. The largest is about `20.4` in
floating point. -/
theorem abs_multiplier_le (j : Fin 25) : |multiplier j| ≤ 21 := by
  have h1 := (Rat.cast_le (K := ℝ)).mpr (binary64DyadicValue_multiplier_mem j).1
  have h2 := (Rat.cast_le (K := ℝ)).mpr (binary64DyadicValue_multiplier_mem j).2
  push_cast at h1 h2
  rw [multiplier]
  exact abs_le.mpr ⟨h1, h2⟩

/-- **(4.78) from the ball integrals of the raw columns and their norms off the ball**:
`Θ_r^v ≤ 0.027` for the November data, under the bound `‖E_raw‖ ≤ ε_v` of the raw residual of
the eigenpair, if the two families of ball integrals of the columns at the stored eigenvalue
are within `r₁₂`, `rΩ` of the stored centres of `G_BR` and `GR` (`BallEnclosures`), the 25
integrals `∫_{ℝ³ ∖ Ω} |T_j|²` of the table parts are at most `d`, and, for a weight `q > 0`,
`25 (2⁻¹² / 25 + r₁₂ q) ≤ 2⁻¹¹` and `25 (r₁₂ + (rΩ + d) q) ≤ q · 2⁻¹⁴`. The splits at the ball
give `G_BR` within `r₁₂` and `GR` within `rΩ + d` of their centres, which is
`residual_le_of_radii`. -/
theorem residual_le_of_ballEnclosures (hraw : RawResidualBound) {r₁₂ rΩ d q : ℝ} (hq : 0 < q)
    (hB : BallEnclosures r₁₂ rΩ)
    (hd : ∀ i, ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖residualTableOdd rawEigenvalue i x‖ ^ 2 ≤ d)
    (h₁ : 25 * (1 / 102400 + r₁₂ * q) ≤ 1 / 2 ^ 11)
    (h₂ : 25 * (r₁₂ + (rΩ + d) * q) ≤ q * (1 / 2 ^ 14)) : OddResidualLe := by
  refine residual_le_of_radii hraw hq (fun i j ↦ ?_) (fun i j ↦ ?_) h₁ h₂
  · rw [crossQResidualOddAt_eq_setIntegral]
    exact hB.crossQ i j
  · rw [gramResidualOddAt_eq_ball_add_compl, add_sub_right_comm]
    exact (abs_add_le _ _).trans
      (add_le_add (hB.gram i j) (abs_setIntegral_compl_ball_inner_residualTableOdd_le hd i j))

end NavierStokes.Nonuniqueness.Exact.OddMatrix
