/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.ExteriorSums
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.PairingEnclosure
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.BallEnclosures

/-!
# The norms off the ball of the odd residual columns, below rational upper ends

## Motivation

`ExteriorSums.lean` puts the 25 numbers `∫_{|x| ≥ 32} |R_i - μ_i v_raw|²` for (4.78) of Hou,
Wang and Yang (arXiv:2509.25116v3, p. 43) below `4π · 22³` times sums over the 8032 nodes of
the weight of the node times a number near an integer between two stored ends. Which rational
numbers, that a kernel can compute from the stored values of the nodes and from integer ends of
the weights, lie above these integrals, and which comparison of rational numbers gives the
bound of the 25 norms off the ball that `OddMatrix.residual_le_of_ballEnclosures` asks for?

## The idea

The weights `V_a = intervalPeriodWeight 4016 (1238 π / 4016) (π/2) a` lie between integers
`vl a`, `vu a` over one denominator `Dv`. So the sum over the nodes is at most the upper
interval sum of the ends of the weights and of the forms, plus the cost of the radii. The
stored ends of the forms are multiples of `2^474`; the factor leaves the sum
(`sum_mul_mem_of_intervals_radii_mul_right`), so the kernel adds up the ends on the grid of the
stored numbers, in 251 blocks of 32 nodes, and compares the sum with a stored integer `U`.
The radius of a node is a polynomial in its stored cap `s_a`, so the cost is a combination of
the three integer sums `∑ A_a`, `∑ A_a s_a`, `∑ A_a s_a²`, `A_a` the larger absolute end of
the weight (`sum_selfRadius_mul_absEnd`). The kernel compares each with a stored number `A0`,
`A1`, `A2`; the cost is not negative term by term, so upper bounds of the three sums are
enough. The factor `4π · 22³` is taken with the larger product of the two ends of `π`
(`piScaleHigh`). Only an upper end is formed: (4.78) needs an upper bound.

The node family has the rows of `R_i - μ_i v_raw`, with the stored eigenfunction, which is not
normalized. The table part of the column of the paper is `T_i = R_i - μ_i v̄` with
`v̄ = v_raw / ‖v_raw‖`. The step costs `m ρ ‖v_raw‖` in the `L²` norm
(`OddMatrix.setIntegral_norm_sq_residualTableOdd_le`), with `m` a bound of the multipliers and
`ρ` a bound of `|‖v_raw‖⁻¹ - 1|`. So with a rational `q₀ ≥ 0` whose square is above the 25
rational ends, every norm squared off the ball is at most `(q₀ + m ρ r)²`, `r ≥ ‖v_raw‖`.

## Main results

One example, the November data at the mesh `2008`; all stored values `S a` whose tests pass,
all integer ends `vl`, `vu` of the weights over a rational `Dv > 0`, and all stored bounds `U`,
`A0`, `A1`, `A2` of the sums.

* `columnHighQ U A0 A1 A2 Dv ε`: the rational upper end.
* `piScale_sum_le_columnHighQ` (scope: all weights between integer ends, all sequences `I`,
  all ends `lo`, `hi` on the grid, all caps `s`, all integer factors `c > 0`):
  `4π · 22³ ∑ V_a I_a ≤ columnHighQ U A0 A1 A2 Dv ε`.
* `setIntegral_compl_ball_norm_sq_column_le`:
  `∫_{|x| ≥ 32} |R_i - μ_i v_raw|² ≤ columnHighQ U A0 A1 A2 Dv ε` for every `i : Fin 25`, when
  both declarations of every node pass.
* `setIntegral_compl_ball_norm_sq_residualTableOdd_le_of_nodeChecks`:
  `∫_{|x| ≥ 32} |T_i|² ≤ (q₀ + m ρ r)²` for every `i`, if
  `columnHighQ (U j) A0 A1 A2 Dv ε ≤ q₀²` for every `j`. It is the hypothesis `hd` of
  `OddMatrix.residual_le_of_ballEnclosures` with `d = (q₀ + m ρ r)²`.
* `rawNorm_le` (no hypothesis): `‖v_raw‖ ≤ 1.000001`, a value of `r`.

## Relations

`exists_setIntegral_compl_ball_norm_sq_column_le_sum`, `columnRadius` (`ExteriorSums.lean`);
`piScaleHigh`, `le_piScaleHigh` (`PairingEnclosure.lean`), whose `piScale_mem_of_sum` is the
two-sided relative with one radius for all nodes and the stored weights of the quarter period;
`RowPairing.sum_mul_mem_of_intervals_radii_mul_right`, `sum_selfRadius_mul_absEnd`,
`intervalUpperBlocks`, `absEndSumBlocks`, `absEndMulSumBlocks` with their equations
(`Exact/RowPairing/WeightedSums.lean`); `columnLowGrid`, `columnHighGrid`,
`formLow_eq_gridLow_mul`, `formHigh_eq_gridHigh_mul` (`StoredEnds.lean`);
`OddMatrix.setIntegral_norm_sq_residualTableOdd_le`, `OddMatrix.residual_le_of_ballEnclosures`
(`ExactCert/OddMatrix/BallEnclosures.lean`); `OddFields.abs_inv_rawNorm_sub_one_le`
(`ExactCert/OddFields/CrossFinal.lean`) gives `ρ = 2.001 · 10⁻⁶`, and
`OddMatrix.abs_multiplier_le` (`BallEnclosures.lean`) gives `m = 21`; `November.rawNorm_le_sqrt`,
`OddFields.integral_inner_rawEigenfunction_le` (`CrossFinal.lean`) for `rawNorm_le`.

## What stays open

The hypotheses: the tests of all nodes, the integer ends of the weights of
`[1238 π / 4016, π/2]`, the bound of the stored caps, the four comparisons of sums with stored
integers, which are kernel checks on the stored values of all nodes, the comparisons of the 25
rational ends with `q₀²`, and the bounds `m`, `ρ`, `r`. None of them is proved here. In
floating point the largest of the 25 norms squared off the ball of the rule is
`4.6455 · 10⁻⁷`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open PDE.Analysis Finset MeasureTheory CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.RowPairing NavierStokes.Nonuniqueness.Exact.November

/-! ### The rational upper end -/

/-- The upper end of a norm off the ball `∫_{|x| ≥ 32} |R_i - μ_i v_raw|²`, as a rational
number: from an integer `U` at least the upper interval sum of the ends of its forms on the
grid `1 / (22⁴ · 2^50)`, numbers `A0`, `A1`, `A2` at least the sums `∑ A_a`, `∑ A_a s_a`,
`∑ A_a s_a²` (`A_a` the larger absolute end of the weight of the node, `s_a` its stored cap),
the denominator `Dv` of the ends of the weights and the distance `ε` of the rows. The second
term is the cost of the radii of the nodes, `3 (2 ε S + 2 ε² + η S²)` with
`S = s_a / (22² · 2^222)` and `η = 2^-81`, added up against `A_a / Dv`. -/
def columnHighQ (U : ℤ) (A0 A1 A2 : ℕ) (Dv ε : ℚ) : ℚ :=
  piScaleHigh ((U : ℚ) / Dv / (22 ^ 4 * 2 ^ 50) +
    3 * (2 * ε / (22 ^ 2 * 2 ^ 222) * A1 + 2 * (ε * ε) * A0 +
      1 / 2 ^ 81 / (22 ^ 2 * 2 ^ 222) / (22 ^ 2 * 2 ^ 222) * A2) / Dv)

/-! ### The sum over the nodes -/

/-- **`4π · 22³` times a sum over the nodes at most its rational upper end, with the radius of
a column at each node.** Let every weight `V a`, `a < 8032`, lie between `vl a / Dv` and
`vu a / Dv`, `Dv > 0`, and let every `I a` be within `columnRadius ε (s a)` of
`F / (22⁴ · 2^50 · c)` for an integer `F` between `lo a · c` and `hi a · c`, with an integer
`c > 0` and `ε ≥ 0`. Let `U` be at least the upper interval sum of the ends `lo a`, `hi a`, and
`A0`, `A1`, `A2` at least the sums `∑ A_a`, `∑ A_a s_a`, `∑ A_a s_a²` over the 8032 nodes,
`A_a = max |vl a| |vu a|`, all four as programs in 251 blocks of 32 nodes. Then

`4π · 22³ ∑_{a < 8032} V a · I a ≤ columnHighQ U A0 A1 A2 Dv ε`.

The common factor `c` of the ends leaves the sum (`sum_mul_mem_of_intervals_radii_mul_right`),
so the kernel adds up the ends `lo a`, `hi a`. The cost of the radii is not negative term by
term, so the bounds `A0`, `A1`, `A2` enter with `ε ≥ 0`. The scale of the forms enters through
its real value `D'`. -/
theorem piScale_sum_le_columnHighQ {V I : ℕ → ℝ} {lo hi vl vu : ℕ → ℤ} {s : ℕ → ℕ} {c : ℤ}
    {Dv ε : ℚ} {D' : ℝ} {U : ℤ} {A0 A1 A2 : ℕ} (hc : 0 < c) (hDv : 0 < Dv) (hε : 0 ≤ ε)
    (hD' : (22 ^ 4 * 2 ^ 50 : ℝ) * c = D')
    (hV : ∀ a < 2 * 4016, (vl a : ℝ) / (Dv : ℝ) ≤ V a ∧ V a ≤ (vu a : ℝ) / (Dv : ℝ))
    (hI : ∀ a < 2 * 4016, ∃ F : ℤ, lo a * c ≤ F ∧ F ≤ hi a * c ∧
      |I a - F / D'| ≤ columnRadius ε (s a))
    (hU : intervalUpperBlocks 251 32 vl vu lo hi ≤ U)
    (h0 : absEndSumBlocks 251 32 vl vu ≤ A0)
    (h1 : absEndMulSumBlocks 251 32 vl vu s ≤ A1)
    (h2 : absEndMulSumBlocks 251 32 vl vu (fun a ↦ Nat.mul (s a) (s a)) ≤ A2) :
    4 * Real.pi * 22 ^ 3 * ∑ a ∈ range (2 * 4016), V a * I a ≤
      ((columnHighQ U A0 A1 A2 Dv ε : ℚ) : ℝ) := by
  subst hD'
  have hDvr : (0 : ℝ) < (Dv : ℝ) := Rat.cast_pos.mpr hDv
  have hεr : (0 : ℝ) ≤ (ε : ℝ) := Rat.cast_nonneg.mpr hε
  have hG : (0 : ℝ) < 22 ^ 4 * 2 ^ 50 := by positivity
  -- the sum is at most the upper interval sum of the ends on the grid, with the radius of each
  -- node: the common factor of the ends cancels against the denominator
  have hs : ∑ a ∈ range (2 * 4016), V a * I a ≤
      (intervalUpper (2 * 4016) vl vu lo hi : ℝ) / (Dv : ℝ) / (22 ^ 4 * 2 ^ 50) +
        ∑ a ∈ range (2 * 4016), columnRadius ε (s a) *
          (((max (vl a).natAbs (vu a).natAbs : ℕ) : ℝ) / (Dv : ℝ)) :=
    (sum_mul_mem_of_intervals_radii_mul_right (W := V) (wl := vl) (wu := vu) hc hG hDvr hI
      hV).2
  -- the cost of the radii as three integer sums
  have hcost : ∑ a ∈ range (2 * 4016), columnRadius ε (s a) *
        (((max (vl a).natAbs (vu a).natAbs : ℕ) : ℝ) / (Dv : ℝ)) =
      3 * (2 * (ε : ℝ) / (22 ^ 2 * 2 ^ 222) * (absEndMulSum (2 * 4016) vl vu s : ℝ) +
          2 * ((ε : ℝ) * (ε : ℝ)) * (absEndSum (2 * 4016) vl vu : ℝ) +
          1 / 2 ^ 81 / (22 ^ 2 * 2 ^ 222) / (22 ^ 2 * 2 ^ 222) *
            (absEndMulSum (2 * 4016) vl vu (fun a ↦ Nat.mul (s a) (s a)) : ℝ)) / (Dv : ℝ) :=
    sum_selfRadius_mul_absEnd (2 * 4016) vl vu s (ε : ℝ) (1 / 2 ^ 81) (22 ^ 2 * 2 ^ 222) (Dv : ℝ)
  rw [hcost] at hs
  -- the four programs in blocks are the sums over the 8032 nodes
  have eU : intervalUpperBlocks 251 32 vl vu lo hi = intervalUpper (2 * 4016) vl vu lo hi :=
    intervalUpperBlocks_eq 251 32 vl vu lo hi
  have e0 : absEndSumBlocks 251 32 vl vu = absEndSum (2 * 4016) vl vu :=
    absEndSumBlocks_eq 251 32 vl vu
  have e2 : ∀ t : ℕ → ℕ, absEndMulSumBlocks 251 32 vl vu t = absEndMulSum (2 * 4016) vl vu t :=
    fun t ↦ absEndMulSumBlocks_eq 251 32 vl vu t
  rw [eU] at hU
  rw [e0] at h0
  rw [e2] at h1 h2
  -- the stored bounds of the four sums
  have hU' : (intervalUpper (2 * 4016) vl vu lo hi : ℝ) / (Dv : ℝ) / (22 ^ 4 * 2 ^ 50) ≤
      (U : ℝ) / (Dv : ℝ) / (22 ^ 4 * 2 ^ 50) :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Int.cast_le.mpr hU) hDvr.le) hG.le
  have hk1 : (0 : ℝ) ≤ 2 * (ε : ℝ) / (22 ^ 2 * 2 ^ 222) :=
    div_nonneg (mul_nonneg (by norm_num) hεr) (by positivity)
  have hk0 : (0 : ℝ) ≤ 2 * ((ε : ℝ) * (ε : ℝ)) := mul_nonneg (by norm_num) (mul_self_nonneg _)
  have hk2 : (0 : ℝ) ≤ 1 / 2 ^ 81 / (22 ^ 2 * 2 ^ 222) / (22 ^ 2 * 2 ^ 222) := by positivity
  have hcostle :
      3 * (2 * (ε : ℝ) / (22 ^ 2 * 2 ^ 222) * (absEndMulSum (2 * 4016) vl vu s : ℝ) +
          2 * ((ε : ℝ) * (ε : ℝ)) * (absEndSum (2 * 4016) vl vu : ℝ) +
          1 / 2 ^ 81 / (22 ^ 2 * 2 ^ 222) / (22 ^ 2 * 2 ^ 222) *
            (absEndMulSum (2 * 4016) vl vu (fun a ↦ Nat.mul (s a) (s a)) : ℝ)) / (Dv : ℝ) ≤
        3 * (2 * (ε : ℝ) / (22 ^ 2 * 2 ^ 222) * (A1 : ℝ) + 2 * ((ε : ℝ) * (ε : ℝ)) * (A0 : ℝ) +
          1 / 2 ^ 81 / (22 ^ 2 * 2 ^ 222) / (22 ^ 2 * 2 ^ 222) * (A2 : ℝ)) / (Dv : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h1) hk1)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h0) hk0))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h2) hk2)) (by norm_num)) hDvr.le
  rw [columnHighQ]
  refine le_piScaleHigh ?_
  push_cast
  linarith only [hs, hU', hcostle]

/-! ### The norms off the ball -/

-- the factor `2^474` of the stored ends is above the default threshold of evaluated powers
set_option exponentiation.threshold 700 in
/-- **A norm off the ball `∫_{|x| ≥ 32} |R_i - μ_i v_raw|²` at most its rational upper end.**
Let both declarations of every node `a < 8032` pass with the stored value `S a` (`NodeChecks`).
Let the weights `intervalPeriodWeight 4016 (1238 π / 4016) (π/2) a` of the interval between the
node `1238` and `π/2` lie between `vl a / Dv` and `vu a / Dv`, `Dv > 0`. Let `capT` bound the
stored caps of the rows of the columns, with `capT² · 2^80 < 2^639`. For a field `i` let
`ε ≥ 14 / 10^13 + |μ_i| / 2^51`, let `U` be at least the upper interval sum of the ends of its
forms on the grid (`columnLowGrid`, `columnHighGrid`), and `A0`, `A1`, `A2` at least the sums
`∑ A_a`, `∑ A_a s_a`, `∑ A_a s_a²` with `A_a = max |vl a| |vu a|` and `s_a = storedCapT (S a)`,
all four as programs in 251 blocks of 32 nodes. Then

`∫_{|x| ≥ 32} |R_i - μ_i v_raw|² ≤ columnHighQ U A0 A1 A2 Dv ε`,

where `R_i = (𝓛^U - λ_raw) Φ_i - ∇p_i` is the residual of the stored odd inverse field `i` at
the stored eigenvalue and `v_raw` the stored eigenfunction, not normalized. The fields `0` to
`12` are those of the first declaration of a node, `13` to `24` those of the second. -/
theorem setIntegral_compl_ball_norm_sq_column_le {S : ℕ → ℕ}
    (hc : ∀ a < 2 * 4016, NodeChecks a (S a)) {vl vu : ℕ → ℤ} {Dv : ℚ} (hDv : 0 < Dv)
    (hV : ∀ a < 2 * 4016,
      (vl a : ℝ) / (Dv : ℝ) ≤
          intervalPeriodWeight 4016 (1238 * Real.pi / 4016) (Real.pi / 2) a ∧
        intervalPeriodWeight 4016 (1238 * Real.pi / 4016) (Real.pi / 2) a ≤
          (vu a : ℝ) / (Dv : ℝ))
    {capT : ℕ} (hT : ∀ a < 2 * 4016, storedCapT (S a) ≤ capT)
    (hfit : (capT : ℤ) * capT * 2 ^ 80 < 2 ^ 639) (i : Fin 25) {ε : ℚ}
    (hε : 14 / 10 ^ 13 + |multiplier i| / 2 ^ 51 ≤ (ε : ℝ)) {U : ℤ} {A0 A1 A2 : ℕ}
    (hU : intervalUpperBlocks 251 32 vl vu (fun a ↦ columnLowGrid (S a) i)
      (fun a ↦ columnHighGrid (S a) i) ≤ U)
    (h0 : absEndSumBlocks 251 32 vl vu ≤ A0)
    (h1 : absEndMulSumBlocks 251 32 vl vu (fun a ↦ storedCapT (S a)) ≤ A1)
    (h2 : absEndMulSumBlocks 251 32 vl vu
      (fun a ↦ Nat.mul (storedCapT (S a)) (storedCapT (S a))) ≤ A2) :
    ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ,
        ‖(rawInverseOdd i).rawResidual profile rawEigenvalue x -
          multiplier i • rawEigenfunction.cartesianVelocity x‖ ^ 2 ≤
      ((columnHighQ U A0 A1 A2 Dv ε : ℚ) : ℝ) := by
  -- the distance of the rows is not negative
  have hε0 : (0 : ℚ) ≤ ε := by
    have h : (0 : ℝ) ≤ 14 / 10 ^ 13 + |multiplier i| / 2 ^ 51 := by positivity
    exact Rat.cast_nonneg.mp (h.trans hε)
  -- the record of the field `i` and its place in it
  obtain ⟨j₀, n, j, hF, hc', hj, hij⟩ := exists_fieldsCheck_of_nodeChecks hc i
  -- the stored cap of every node fits the width of the moment row
  have hfit' : ∀ a < 2 * 4016,
      (storedCapT (S a) : ℤ) * storedCapT (S a) * 2 ^ 80 < 2 ^ 639 := fun a ha ↦ by
    have h : (storedCapT (S a) : ℤ) ≤ (capT : ℤ) := by exact_mod_cast hT a ha
    have h0 : (0 : ℤ) ≤ (storedCapT (S a) : ℤ) := by positivity
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (mul_le_mul h h h0 (h0.trans h)) (by positivity)) hfit
  obtain ⟨I, hI, hd⟩ :=
    exists_setIntegral_compl_ball_norm_sq_column_le_sum hF hc' hfit' hj hij hε
  -- the column, pointwise
  have hpt : ∀ x, residualTableOddOf rawEigenvalue (multiplier i) i x =
      (rawInverseOdd i).rawResidual profile rawEigenvalue x -
        multiplier i • rawEigenfunction.cartesianVelocity x := fun x ↦ by
    rw [residualTableOddOf, Pi.sub_apply, Pi.smul_apply]
  simp only [hpt] at hI
  -- the stored ends are the ends on the grid times `2^474`
  have hd' : ∀ a < 2 * 4016, ∃ F : ℤ,
      columnLowGrid (S a) i * ((2 ^ 474 : ℕ) : ℤ) ≤ F ∧
        F ≤ columnHighGrid (S a) i * ((2 ^ 474 : ℕ) : ℤ) ∧
        |I a - F / (22 ^ 2 * 2 ^ 222 * (22 ^ 2 * 2 ^ 222) * 2 ^ 80)| ≤
          columnRadius ε (storedCapT (S a)) := hd
  exact hI.trans (piScale_sum_le_columnHighQ
    (V := intervalPeriodWeight 4016 (1238 * Real.pi / 4016) (Real.pi / 2))
    (lo := fun a ↦ columnLowGrid (S a) i) (hi := fun a ↦ columnHighGrid (S a) i)
    (s := fun a ↦ storedCapT (S a)) (c := ((2 ^ 474 : ℕ) : ℤ)) (by positivity) hDv hε0
    (by push_cast; norm_num) hV hd' hU h0 h1 h2)

/-- **The norm of the stored eigenfunction is at most `1.000001`**: its mass is at most
`1.000002` (`OddFields.integral_inner_rawEigenfunction_le`, from the node family of the block
of the eigenfunction), and `1.000002 ≤ 1.000001²`. -/
theorem rawNorm_le : rawNorm ≤ 1000001 / 10 ^ 6 := by
  have h := November.rawNorm_le_sqrt (m := (1000001 / 10 ^ 6) ^ 2)
    (OddFields.integral_inner_rawEigenfunction_le.trans
      (by norm_num : (1000002 : ℝ) / 10 ^ 6 ≤ (1000001 / 10 ^ 6) ^ 2))
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000001 / 10 ^ 6)] at h

/-- **The 25 norms off the ball of the table parts `T_i = R_i - μ_i v̄` from kernel sums and
comparisons of rational numbers.** Let both declarations of every node pass with the stored
value `S a`, let the weights of the interval between the node `1238` and `π/2` lie between
`vl a / Dv` and `vu a / Dv`, `Dv > 0`, and let `capT` bound the stored caps of the rows of the
columns, with `capT² · 2^80 < 2^639`. Let `|μ_j| ≤ m` for the 25 multipliers,
`|‖v_raw‖⁻¹ - 1| ≤ ρ`, `‖v_raw‖ ≤ r`, and `ε ≥ 14 / 10^13 + m / 2^51`. Let `U j` be at least
the upper interval sum of the ends on the grid of every field `j < 25`, and `A0`, `A1`, `A2`
at least the three sums of the cost of the radii. If a rational `q₀ ≥ 0` has
`columnHighQ (U j) A0 A1 A2 Dv ε ≤ q₀²` for every `j`, then for every field `i`

`∫_{|x| ≥ 32} |T_i|² ≤ (q₀ + m ρ r)²`,

with `T_i = R_i - μ_i v̄` the table part of the raw residual column at the stored eigenvalue:
the hypothesis `hd` of `OddMatrix.residual_le_of_ballEnclosures` with `d = (q₀ + m ρ r)²`. It
is `setIntegral_compl_ball_norm_sq_column_le` for the column with the stored eigenfunction and
`OddMatrix.setIntegral_norm_sq_residualTableOdd_le` for the step to the normalized one. The
numbers `U j`, `A0`, `A1`, `A2` are stored bounds: the kernel compares them with the sums, and
the comparisons `ht` read the stored bounds only. -/
theorem setIntegral_compl_ball_norm_sq_residualTableOdd_le_of_nodeChecks {S : ℕ → ℕ}
    (hc : ∀ a < 2 * 4016, NodeChecks a (S a)) {vl vu : ℕ → ℤ} {Dv : ℚ} (hDv : 0 < Dv)
    (hV : ∀ a < 2 * 4016,
      (vl a : ℝ) / (Dv : ℝ) ≤
          intervalPeriodWeight 4016 (1238 * Real.pi / 4016) (Real.pi / 2) a ∧
        intervalPeriodWeight 4016 (1238 * Real.pi / 4016) (Real.pi / 2) a ≤
          (vu a : ℝ) / (Dv : ℝ))
    {capT : ℕ} (hT : ∀ a < 2 * 4016, storedCapT (S a) ≤ capT)
    (hfit : (capT : ℤ) * capT * 2 ^ 80 < 2 ^ 639) {m ρ r : ℝ}
    (hm : ∀ j : Fin 25, |multiplier j| ≤ m) (hρ : |rawNorm⁻¹ - 1| ≤ ρ) (hr : rawNorm ≤ r)
    {ε : ℚ} (hε : 14 / 10 ^ 13 + m / 2 ^ 51 ≤ (ε : ℝ)) {U : ℕ → ℤ} {A0 A1 A2 : ℕ}
    (hU : ∀ j < 25, intervalUpperBlocks 251 32 vl vu (fun a ↦ columnLowGrid (S a) j)
      (fun a ↦ columnHighGrid (S a) j) ≤ U j)
    (h0 : absEndSumBlocks 251 32 vl vu ≤ A0)
    (h1 : absEndMulSumBlocks 251 32 vl vu (fun a ↦ storedCapT (S a)) ≤ A1)
    (h2 : absEndMulSumBlocks 251 32 vl vu
      (fun a ↦ Nat.mul (storedCapT (S a)) (storedCapT (S a))) ≤ A2)
    {q₀ : ℚ} (hq₀ : 0 ≤ q₀) (ht : ∀ j : Fin 25, columnHighQ (U j) A0 A1 A2 Dv ε ≤ q₀ ^ 2)
    (i : Fin 25) :
    ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖residualTableOdd rawEigenvalue i x‖ ^ 2 ≤
      ((q₀ : ℝ) + m * ρ * r) ^ 2 := by
  -- the distance of the rows of the field `i`
  have hεi : 14 / 10 ^ 13 + |multiplier i| / 2 ^ 51 ≤ (ε : ℝ) := by
    have h : |multiplier i| / 2 ^ 51 ≤ m / 2 ^ 51 :=
      div_le_div_of_nonneg_right (hm i) (by positivity)
    linarith only [h, hε]
  -- the column with the stored eigenfunction, below the square of `q₀`
  have hd₀ := setIntegral_compl_ball_norm_sq_column_le hc hDv hV hT hfit i hεi
    (hU i i.isLt) h0 h1 h2
  have hq : ((columnHighQ (U i) A0 A1 A2 Dv ε : ℚ) : ℝ) ≤ (q₀ : ℝ) ^ 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (ht i)
    rw [Rat.cast_pow q₀ 2] at h
    exact h
  -- from the stored eigenfunction to the normalized one
  have hq0 : (0 : ℝ) ≤ (q₀ : ℝ) := Rat.cast_nonneg.mpr hq₀
  have key := OddMatrix.setIntegral_norm_sq_residualTableOdd_le i (Metric.ball (0 : ℝ^3) 32)ᶜ
    (hd₀.trans hq) hρ (hm i)
  rw [Real.sqrt_sq hq0] at key
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm i)
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans hρ
  exact key.trans (pow_le_pow_left₀
    (add_nonneg hq0 (mul_nonneg (mul_nonneg hm0 hρ0) rawNorm_pos.le))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (mul_nonneg hm0 hρ0))) 2)

end NavierStokes.Nonuniqueness.Exact.OddPairing
