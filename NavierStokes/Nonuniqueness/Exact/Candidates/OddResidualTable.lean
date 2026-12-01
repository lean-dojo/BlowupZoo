/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.AuxiliaryBound
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddTableField
public import NavierStokes.Nonuniqueness.Exact.Candidates.RawScaling
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.TableFieldExterior
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Rows

/-!
# The raw residual columns of the odd family: the column in the ball, its table part outside

## Motivation

The bounds (4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) are reduced to
integrals of the 25 raw residual columns `E_j = Q ψ̄_j + 𝓛^U Φ_j - lam Φ_j - ∇p_j - μ_j v̄` at a
number `lam` (the stored eigenvalue in the reductions, `λ̄` in the paper): their Gram matrix
`GR`, their pairings `G_BR` with the fields `q_i = Q ψ̄_i / ν_i`, and their pairings with `v̄`. No
certificate has these integrals. Of which integrals of simpler fields are they made, and in
which of these forms can a certificate enclose them?

## The idea

A column is the sum of two fields of different kinds. The first, `ν_j q_j = Q ψ̄_j`, vanishes
outside the ball `Ω` of radius `32` and is a combination of ball modes. The second,

`T_j = (𝓛^U - lam) Φ_j - ∇p_j - μ_j v̄`,

is known through tables on the whole space (`IsTableField`): the residual of the stored field
`Φ_j` at the profile through `rawResidualTrig`, and `v̄` through the weighted velocity tables of
the stored eigenfunction, so `T_j` has tables of the degrees `(2007, 1001)` at the scale `22`.

The two parts nearly cancel in the ball. In floating point the eigenvalues `ν_j` reach `42.9`
and the Gram numbers of the parts reach `95.4`, while the entries of `GR` are at most
`4.2·10⁻⁴`: a sum of the four integrals `⟨ν_i q_i, ν_j q_j⟩`, `⟨ν_i q_i, T_j⟩`, `⟨T_i, ν_j q_j⟩`,
`⟨T_i, T_j⟩` over `ℝ³` would lose more than five digits. So the matrices are split at the ball,
where a rule pairs the columns themselves:

* `GR i j = ∫_Ω ⟨E_i, E_j⟩ + ∫_{ℝ³ ∖ Ω} ⟨T_i, T_j⟩`, since `E_j = T_j` off the ball;
* `G_BR i j = ∫_Ω ⟨q_i, E_j⟩`, since `q_i` vanishes off the ball.

In the first integral the value of `Q ψ̄_j + T_j` is formed at each node before it is paired.
The second is small (its trace is `2.8·10⁻⁶` in floating point) and involves table fields
only: it is a sum over the nodes in `β` of the period, with the weights of the interval
`[arctan (32/22), π/2]`, of the integrals in `θ` of the products of the tables, with no
remainder (`integral_compl_ball_inner_residualTableOdd_eq_sum_integral`). For (4.87) no such
split is needed:
the pairing `⟨E_j, v̄⟩ = ν_j ⟨q_j, v̄⟩ + ⟨T_j, v̄⟩` is asked to `10⁻⁴` only, and the source
coefficient `c_j` is `⟨R_j, v̄⟩` with `R_j = T_j + μ_j v̄`
(`sourceCoeff_eq_integral_inverseEquationOdd`), a pairing of two fields known through tables,
so it is such a sum over the nodes in `β` too, with the weights of `[0, π/2]`.

The integrals in `θ` stay in these sums, because a certificate will not sample the tables in
`θ`: at a node in `β` each component of a table is the sum of the series of its Laurent rows
in `θ`, and the integral of a product of two such series against `sin θ` has a closed form in
the rows, which is not stated in Lean.

Every statement about the columns holds for every number `lam`. The paper's columns contain
`-λ̄ Φ_j`, and `λ̄` is not a stored number: it is the raw eigenvalue of the authors' file plus
the pairing `⟨E_raw, v̄⟩` of the raw residual of the eigenpair with `v̄`. The reductions of
(4.78) and (4.87) take the columns at the raw eigenvalue, an exact dyadic number, and pay
`|λ̄ - λ_raw| ≤ ε_v` for it (`odd_residual_le_of_gram`, `abs_integral_inner_rawResidualOdd_vbar_le`,
`Candidates/OddResidual.lean`), so a certificate never needs `λ̄`. The pairing `⟨E_raw, v̄⟩` is
again one of two fields known through tables, so `λ̄ - λ_raw` is a sum of the same kind
(`lambdaBar_sub_rawEigenvalue_eq_sum_integral`); nothing uses it.

## Main results

All for one example, the 25 odd inverse fields and the eigenpair of the November data.

* `isTableField_rawResidual_rawInverseOdd`, `isTableField_inverseEquationOdd`,
  `isTableField_rawEigenfunction`, `isTableField_vbar`, `residualTableOdd`,
  `residualTableOddTrig`, `isTableField_residualTableOdd`: the fields `R_j`, `v_raw`, `v̄` and
  `T_j` are known through tables at
  the scale `22`, with the parities of a velocity, for every number `lam`. The field `R_j` of
  `Candidates/AuxiliaryBound.lean` is by definition the residual
  `Eigenpair.CandidateCoefficients.rawResidual` of `Φ_j` at the November profile and `λ̄`.
* `rawResidualOddAt_eq_smul_qOdd_add`, `qOdd_eq_zero_of_notMem_ball`,
  `rawResidualOddAt_eq_of_notMem_ball` (every `lam`): `E_j = ν_j q_j + T_j` at every point,
  `q_j = 0` and `E_j = T_j` off the ball.
* `gramResidualOddAt_eq_ball_add_compl`, `crossQResidualOddAt_eq_setIntegral` (every `lam`): the
  two splits at the ball.
* `integral_compl_ball_inner_residualTableOdd_eq_sum_integral`: `∫_{ℝ³ ∖ Ω} ⟨T_i, T_j⟩` is
  `4π · 22³` times the sum over the nodes `a π/N` of the period, with the weights of the
  interval `[arctan (32/22), π/2]`, of the integrals in `θ` of the sum of the products of the
  tables against `sin θ`, for `N > 4014`.
* `integral_inner_rawResidualOddAt_vbar` (every `lam`): `⟨E_j, v̄⟩ = ν_j ⟨q_j, v̄⟩ + ⟨T_j, v̄⟩`.
* Two `example`s: `∫ ⟨T_j, v̄⟩` and the source coefficient `c_j` are `4π · 22³` times such sums
  with the weights `quarterPeriodWeight N` of `[0, π/2]`, for `N > 2610`.
* `isTableField_rawResidualField`, `lambdaBar_sub_rawEigenvalue_eq_sum_integral`: the number
  `λ̄` of the columns is the raw eigenvalue plus `‖v_raw‖⁻¹` times the pairing of the raw
  residual of the stored eigenfunction with `v̄`, which is `4π · 22³` times a sum of the same
  kind, for `N > 2610`.
* An `example`: at every `β` the residual table of `Φ_j` is the sum of the cosine series and
  the sine series of its two Laurent rows on the window `1001`.

## Relations

Uses `IsTableField.sub`, `const_smul`, `resize`
(`Upstream/PDEAtlas/CoordinateSystems/Spherical/TableField.lean`, staged),
`IsTableField.setIntegral_compl_ball_inner_eq_sum_integral`,
`IsTableField.integral_inner_eq_sum_integral` (`TableFieldExterior.lean`, staged),
`isTableField_rawResidual`, `isTableField_cartesianVelocity` (`Candidates/OddTableField.lean`),
`TrigPoly2.eval_eq_laurentCos_add_laurentSin`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/TrigPoly2Rows.lean`, staged),
`rawResidualOdd_eq`, `inverseEquationOdd`, `sourceCoeff_eq_integral_inverseEquationOdd`
(`Candidates/AuxiliaryBound.lean`), `lambdaBar` (`Candidates/Eigenpair.lean`),
`rawResidualField`, `rawResidual_eq`, `rawResidualField_eq` (`Candidates/RawScaling.lean`),
`rawResidualOddAt`, `gramResidualOddAt`, `crossQResidualOddAt`
(`Candidates/OddResidual.lean`) and `Q_eq_zero_of_le` (`Compensation/November.lean`). The
enclosures that (4.78) and (4.87) ask for are the two that `OddMatrix.residual_le_of_radii` takes
and `OddMatrix.AuxiliaryEnclosures` (`ExactCert/OddMatrix/Enclosures.lean`), about the columns at
`rawEigenvalue`. The two splits at the ball are used by `OddMatrix.residual_le_of_ballEnclosures`
(`ExactCert/OddMatrix/BallEnclosures.lean`), and the tables of the columns by the families of
the ball and of the mesh `2008` (`Exact/OddBall/Columns.lean`, `ExactCert/OddPairing/`).

## What stays open

Nothing is enclosed here. The integrals over the ball need a node family for fields that are
ball modes plus a table from a program. The sums with the integral in `θ` kept (the
complement, `⟨T_j, v̄⟩`, `c_j`, `λ̄ - λ_raw`) need the integral in `θ` of a product of two
series in closed form, and the first needs enclosures of its weights. All need a program for
the rows in `θ` of the tables at the nodes; that the series of one of the two rows of a
component vanishes by its parity in `θ` would halve the rows and is not in this tree. For the
odd family the ball family of `ExactCert/OddBall/` encloses the integrals over the ball, and
the node family of the mesh `2008` (`ExactCert/OddPairing/`) bounds the integrals of `|T_j|²`
off the ball and the pairings `⟨E_j, v̄⟩`. The sum of
`lambdaBar_sub_rawEigenvalue_eq_sum_integral` is not evaluated, and nothing needs it: the
number `λ̄` enters (4.78) and (4.87) through `|λ̄ - λ_raw| ≤ ‖E_raw‖` alone. The residual of
the solve of the trial of (4.87) is not treated here: `ExactCert/AuxSolve/SolveResidual.lean`
bounds it (`AuxSolve.integral_norm_sq_auxiliaryResidual_centerC_sub_smul_le`). The float values
are from the planner's matrices on the grid `2048, 1536, 1024` and are not proofs.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems.Spherical
  CAS.Analysis NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank (velocityParityθ₀ velocityParityθπ)
open scoped RealInnerProductSpace

/-! ### The fields known through tables -/

/-- **The field `R_j(lam) = 𝓛^U Φ_j - lam Φ_j - ∇p_j` is known through the residual tables of
`Φ_j` at `lam`**, of the degrees `(2007, 1001)`, at the scale `22`, for every number `lam`. -/
theorem isTableField_rawResidual_rawInverseOdd (lam : ℝ) (j : Fin 25) :
    IsTableField 22 velocityParityθ₀ velocityParityθπ
      ((rawInverseOdd j).rawResidual profile lam)
      (fun k ↦ ((rawInverseOdd j).rawResidualTrig profile lam k : TrigPoly2 2007 1001 ℝ)) := by
  have h := (rawInverseOdd j).isTableField_rawResidual profile (rawInverseOdd_scale_pos j)
    (by rw [profile_scale, rawInverseOdd_scale]) lam (Nβ := 2007) (Nθ := 1001)
    (by norm_num) (by norm_num)
  rw [rawInverseOdd_scale] at h
  exact h

/-- **The field `R_j` is known through the residual tables of `Φ_j`** at `λ̄`, of the degrees
`(2007, 1001)`, at the scale `22`: `isTableField_rawResidual_rawInverseOdd` at `λ̄`. -/
theorem isTableField_inverseEquationOdd (j : Fin 25) :
    IsTableField 22 velocityParityθ₀ velocityParityθπ (inverseEquationOdd j)
      (fun k ↦ ((rawInverseOdd j).rawResidualTrig profile lambdaBar k :
        TrigPoly2 2007 1001 ℝ)) :=
  isTableField_rawResidual_rawInverseOdd lambdaBar j

/-- **The stored eigenfunction `v_raw` is known through its weighted velocity tables**, at the
scale `22`, with the parities of a velocity. The node families of the pairings
(`ExactCert/OddPairing/`) and of the ball (`Exact/OddBall/Columns.lean`) pair the columns with
`v_raw`, which is not normalized. -/
theorem isTableField_rawEigenfunction :
    IsTableField 22 velocityParityθ₀ velocityParityθπ rawEigenfunction.cartesianVelocity
      rawEigenfunction.weightedVelocityTrig := by
  have h := rawEigenfunction.isTableField_cartesianVelocity rawEigenfunction_scale_pos
  rw [rawEigenfunction_scale] at h
  exact h

/-- **The normalized eigenfunction `v̄` is known through the weighted velocity tables of the
stored eigenfunction** over its norm, at the scale `22`: `isTableField_rawEigenfunction` times
`‖v_raw‖⁻¹`. -/
theorem isTableField_vbar :
    IsTableField 22 velocityParityθ₀ velocityParityθπ vbar
      (rawNorm⁻¹ • rawEigenfunction.weightedVelocityTrig) :=
  isTableField_rawEigenfunction.const_smul rawNorm⁻¹

/-- **The part `T_j = R_j(lam) - μ_j v̄` of the raw residual column at `lam` that is known
through tables**: `E_j = Q ψ̄_j + T_j` (`rawResidualOddAt_eq_smul_qOdd_add`). -/
def residualTableOdd (lam : ℝ) (j : Fin 25) : ℝ^3 → ℝ^3 :=
  (rawInverseOdd j).rawResidual profile lam - multiplier j • vbar

/-- The tables of `T_j` at `lam`, of the degrees `(2007, 1001)`: the residual tables of `Φ_j`
at `lam` minus `μ_j` times the padded tables of `v̄`. -/
def residualTableOddTrig (lam : ℝ) (j : Fin 25) : Fin 3 → TrigPoly2 2007 1001 ℝ :=
  (fun k ↦ ((rawInverseOdd j).rawResidualTrig profile lam k : TrigPoly2 2007 1001 ℝ)) -
    multiplier j • fun k ↦
      (((rawNorm⁻¹ • rawEigenfunction.weightedVelocityTrig) k).resize : TrigPoly2 2007 1001 ℝ)

/-- **The field `T_j` is known through its tables**, at the scale `22`, with the parities of a
velocity, for every number `lam`. -/
theorem isTableField_residualTableOdd (lam : ℝ) (j : Fin 25) :
    IsTableField 22 velocityParityθ₀ velocityParityθπ (residualTableOdd lam j)
      (residualTableOddTrig lam j) :=
  (isTableField_rawResidual_rawInverseOdd lam j).sub
    ((isTableField_vbar.resize (by norm_num) (by norm_num)).const_smul (multiplier j))

/-! ### The column in the ball and off the ball -/

/-- **`E_j = ν_j q_j + T_j`** at every point, for every number `lam`: the raw residual column
is the ball field `Q ψ̄_j = ν_j q_j` plus the field `T_j` known through tables. -/
theorem rawResidualOddAt_eq_smul_qOdd_add (lam : ℝ) (j : Fin 25) (x : ℝ^3) :
    rawResidualOddAt lam j x =
      oddEigenTable.eigenvalue j • qOdd j x + residualTableOdd lam j x := by
  have e : rawResidualOddAt lam j x =
      Q x (psiOdd j x) + (rawInverseOdd j).rawResidual profile lam x - multiplier j • vbar x :=
    congrArg (· - multiplier j • vbar x) (add_sub_assoc _ _ _)
  rw [e, qOdd, smul_smul, mul_inv_cancel₀ (oddEigenTable.eigenvalue_ne_zero j), one_smul,
    residualTableOdd, Pi.sub_apply, Pi.smul_apply, add_sub_assoc]

/-- The field `q_j` vanishes off the ball of radius `32`, where `Q` is zero. -/
theorem qOdd_eq_zero_of_notMem_ball (j : Fin 25) {x : ℝ^3}
    (hx : x ∉ Metric.ball (0 : ℝ^3) 32) : qOdd j x = 0 := by
  rw [qOdd, Q_eq_zero_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hx)]
  exact smul_zero _

/-- **Off the ball the raw residual column is its table part**: `E_j = T_j` where `Q` is zero,
for every number `lam`. -/
theorem rawResidualOddAt_eq_of_notMem_ball (lam : ℝ) (j : Fin 25) {x : ℝ^3}
    (hx : x ∉ Metric.ball (0 : ℝ^3) 32) :
    rawResidualOddAt lam j x = residualTableOdd lam j x := by
  rw [rawResidualOddAt_eq_smul_qOdd_add, qOdd_eq_zero_of_notMem_ball j hx, smul_zero, zero_add]

/-- **The Gram matrix `GR` split at the ball**, for every number `lam`:
`GR i j = ∫_Ω ⟨E_i, E_j⟩ + ∫_{ℝ³ ∖ Ω} ⟨T_i, T_j⟩` with `Ω` the ball of radius `32`. In the first
integral the two parts `ν_j q_j` and `T_j` of a column, which nearly cancel, stand under one
integral; the second has table fields only. -/
theorem gramResidualOddAt_eq_ball_add_compl (lam : ℝ) (i j : Fin 25) :
    gramResidualOddAt lam i j =
      (∫ x in Metric.ball (0 : ℝ^3) 32, ⟪rawResidualOddAt lam i x, rawResidualOddAt lam j x⟫) +
        ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ,
          ⟪residualTableOdd lam i x, residualTableOdd lam j x⟫ := by
  have hint : Integrable fun x ↦ ⟪rawResidualOddAt lam i x, rawResidualOddAt lam j x⟫ :=
    integrable_inner_of_memLp_two (memLp_two_rawResidualOddAt lam i)
      (memLp_two_rawResidualOddAt lam j)
  have hout : ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ,
        ⟪rawResidualOddAt lam i x, rawResidualOddAt lam j x⟫ =
      ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ⟪residualTableOdd lam i x, residualTableOdd lam j x⟫ :=
    setIntegral_congr_fun measurableSet_ball.compl fun x hx ↦ by
      simp only [rawResidualOddAt_eq_of_notMem_ball lam i hx,
        rawResidualOddAt_eq_of_notMem_ball lam j hx]
  rw [gramResidualOddAt, Matrix.of_apply, ← hout]
  exact (integral_add_compl measurableSet_ball hint).symm

/-- **The part of `GR` off the ball as a sum over the nodes in `β`**: for `N > 4014`,
`∫_{ℝ³ ∖ Ω} ⟨T_i, T_j⟩ = 4π · 22³ ∑_{a < 2N} V_a ∫₀^{π/2} (∑_k (T_i)_k (T_j)_k)(a π/N, θ) sin θ dθ`
with the tables of the two table parts and the weights
`V = intervalPeriodWeight N (arctan (32/22)) (π/2)` of the compactified radii of the complement
of the ball `Ω` of radius `32 = 22 tan (arctan (32/22))`. No remainder, and no node in `θ`:
the integral in `θ` at a node has a closed form in the rows of the tables there, which is not
stated in Lean. -/
theorem integral_compl_ball_inner_residualTableOdd_eq_sum_integral (lam : ℝ) (i j : Fin 25)
    {Nn : ℕ} (hN : 4014 < Nn) :
    ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ⟪residualTableOdd lam i x, residualTableOdd lam j x⟫ =
      4 * Real.pi * 22 ^ 3 * ∑ a : Fin (2 * Nn),
        intervalPeriodWeight Nn (Real.arctan (32 / 22)) (Real.pi / 2) a *
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            (∑ k, (residualTableOddTrig lam i k).eval (a * Real.pi / Nn) θ *
              (residualTableOddTrig lam j k).eval (a * Real.pi / Nn) θ) * Real.sin θ := by
  have h := (isTableField_residualTableOdd lam i).setIntegral_compl_ball_inner_eq_sum_integral
    (isTableField_residualTableOdd lam j) (by norm_num) (β₀ := Real.arctan (32 / 22))
    ⟨Real.arctan_pos.mpr (by norm_num), Real.arctan_lt_pi_div_two _⟩ (N := Nn) (by omega)
  have e : (22 : ℝ) * (32 / 22) = 32 := by norm_num
  rw [Real.tan_arctan, e] at h
  exact h

/-- **The matrix `G_BR` as integrals over the ball**, for every number `lam`:
`G_BR i j = ∫_Ω ⟨q_i, E_j⟩`, since `q_i` vanishes off the ball of radius `32`. -/
theorem crossQResidualOddAt_eq_setIntegral (lam : ℝ) (i j : Fin 25) :
    crossQResidualOddAt lam i j =
      ∫ x in Metric.ball (0 : ℝ^3) 32, ⟪qOdd i x, rawResidualOddAt lam j x⟫ := by
  rw [crossQResidualOddAt, Matrix.of_apply]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
  rw [qOdd_eq_zero_of_notMem_ball i hx, inner_zero_left]

/-- **The pairing of a column with `v̄` by parts**, for every number `lam`:
`⟨E_j, v̄⟩ = ν_j ⟨q_j, v̄⟩ + ⟨T_j, v̄⟩`. At the stored eigenvalue these are the 25 numbers of
`OddMatrix.AuxiliaryEnclosures.pairings`, which are asked to `10⁻⁴` only, so the two parts, of
the size of `c_j`, may be enclosed apart. -/
theorem integral_inner_rawResidualOddAt_vbar (lam : ℝ) (j : Fin 25) :
    ∫ x, ⟪rawResidualOddAt lam j x, vbar x⟫ =
      oddEigenTable.eigenvalue j * (∫ x, ⟪qOdd j x, vbar x⟫) +
        ∫ x, ⟪residualTableOdd lam j x, vbar x⟫ := by
  have h1 : Integrable fun x ↦ oddEigenTable.eigenvalue j * ⟪qOdd j x, vbar x⟫ :=
    (integrable_inner_of_memLp_two (memLp_two_qOdd j) memLp_vbar).const_mul _
  have h2 : Integrable fun x ↦ ⟪residualTableOdd lam j x, vbar x⟫ :=
    integrable_inner_of_memLp_two (isTableField_residualTableOdd lam j).memLp memLp_vbar
  have hpt : (fun x ↦ ⟪rawResidualOddAt lam j x, vbar x⟫) = fun x ↦
      oddEigenTable.eigenvalue j * ⟪qOdd j x, vbar x⟫ + ⟪residualTableOdd lam j x, vbar x⟫ := by
    funext x
    rw [rawResidualOddAt_eq_smul_qOdd_add, inner_add_left, real_inner_smul_left]
  rw [hpt, integral_add h1 h2, integral_const_mul]

/-! ### The sums over the nodes in `β` -/

/-- The pairing of a table part with `v̄` is `4π · 22³` times the sum over the nodes in `β` of
the period, with the weights `quarterPeriodWeight N` of `[0, π/2]`, of the integrals in `θ` of
the sum of the products of the tables against `sin θ`, for `N > 2610` and every number `lam`. -/
example (lam : ℝ) (j : Fin 25) {Nn : ℕ} (hN : 2610 < Nn) :
    ∫ x, ⟪residualTableOdd lam j x, vbar x⟫ =
      4 * Real.pi * 22 ^ 3 * ∑ a : Fin (2 * Nn), quarterPeriodWeight Nn a *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (∑ k, (residualTableOddTrig lam j k).eval (a * Real.pi / Nn) θ *
            ((rawNorm⁻¹ • rawEigenfunction.weightedVelocityTrig) k).eval (a * Real.pi / Nn) θ) *
              Real.sin θ :=
  (isTableField_residualTableOdd lam j).integral_inner_eq_sum_integral isTableField_vbar
    (by norm_num) (by omega)

/-- The source coefficient `c_j` of (4.87) is `4π · 22³` times a sum of the same kind, for
`N > 2610`, with the residual tables of `Φ_j` and the tables of `v̄`: the weights are
`quarterPeriodWeight N`, and each term is the integral in `θ` of the sum of the products of
the tables against `sin θ`. -/
example (j : Fin 25) {Nn : ℕ} (hN : 2610 < Nn) :
    sourceCoeff j =
      4 * Real.pi * 22 ^ 3 * ∑ a : Fin (2 * Nn), quarterPeriodWeight Nn a *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (∑ k, ((rawInverseOdd j).rawResidualTrig profile lambdaBar k :
              TrigPoly2 2007 1001 ℝ).eval (a * Real.pi / Nn) θ *
            ((rawNorm⁻¹ • rawEigenfunction.weightedVelocityTrig) k).eval (a * Real.pi / Nn) θ) *
              Real.sin θ :=
  (sourceCoeff_eq_integral_inverseEquationOdd j).trans
    ((isTableField_inverseEquationOdd j).integral_inner_eq_sum_integral isTableField_vbar
      (by norm_num) (by omega))

/-! ### The eigenvalue of the columns -/

/-- **The raw residual of the eigenpair is known through the residual tables of the stored
eigenfunction** at the November profile and the raw eigenvalue, of the degrees `(2007, 1001)`,
at the scale `22`. -/
theorem isTableField_rawResidualField :
    IsTableField 22 velocityParityθ₀ velocityParityθπ rawResidualField
      (fun k ↦ (rawEigenfunction.rawResidualTrig profile rawEigenvalue k :
        TrigPoly2 2007 1001 ℝ)) := by
  have h := rawEigenfunction.isTableField_rawResidual profile rawEigenfunction_scale_pos
    (by rw [profile_scale, rawEigenfunction_scale]) rawEigenvalue (Nβ := 2007) (Nθ := 1001)
    (by norm_num) (by norm_num)
  rw [rawEigenfunction_scale, ← rawResidualField_eq] at h
  exact h

/-- **The correction of the eigenvalue as a sum over the nodes in `β`.** The number `λ̄` in the
columns is `λ_raw + ⟨E_raw, v̄⟩` (`lambdaBar`), where `E_raw`, the residual of the normalized
pair at the raw eigenvalue, is `‖v_raw‖⁻¹` times the raw residual `E` of the stored
eigenfunction (`rawResidual_eq`). So for `N > 2610`

`λ̄ - λ_raw = ‖v_raw‖⁻¹ · 4π · 22³ ∑_{a < 2N} W_a ∫₀^{π/2} (∑_k (E)_k (v̄)_k)(a π/N, θ) sin θ dθ`

with the residual tables `(E)_k` of the stored eigenfunction, the tables `(v̄)_k` of `v̄` and
`W = quarterPeriodWeight N`; no remainder. The sum is not evaluated, and (4.78) and (4.87) do
not need it: their reductions take the residual columns at `λ_raw` and use
`|λ̄ - λ_raw| ≤ ‖E_raw‖` alone (`abs_rawEigenvalue_sub_lambdaBar_le`,
`Candidates/OddResidual.lean`). -/
theorem lambdaBar_sub_rawEigenvalue_eq_sum_integral {Nn : ℕ} (hN : 2610 < Nn) :
    lambdaBar - rawEigenvalue =
      rawNorm⁻¹ * (4 * Real.pi * 22 ^ 3 * ∑ a : Fin (2 * Nn), quarterPeriodWeight Nn a *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (∑ k, (rawEigenfunction.rawResidualTrig profile rawEigenvalue k :
              TrigPoly2 2007 1001 ℝ).eval (a * Real.pi / Nn) θ *
            ((rawNorm⁻¹ • rawEigenfunction.weightedVelocityTrig) k).eval (a * Real.pi / Nn) θ) *
              Real.sin θ) := by
  have hfun : (fun x ↦ ⟪eigenResidual vbar qbar rawEigenvalue x, vbar x⟫) = fun x ↦
      rawNorm⁻¹ * ⟪rawResidualField x, vbar x⟫ := by
    funext x
    have h : eigenResidual vbar qbar rawEigenvalue x = rawNorm⁻¹ • rawResidualField x :=
      congrFun rawResidual_eq x
    rw [h, real_inner_smul_left]
  rw [lambdaBar, add_sub_cancel_left, hfun, integral_const_mul]
  exact congrArg (rawNorm⁻¹ * ·) (isTableField_rawResidualField.integral_inner_eq_sum_integral
    isTableField_vbar (by norm_num) (by omega))

/-! ### The rows of a residual table -/

/-- At every `β` the residual table of `Φ_j` at any number `lam` is, as a function of `θ`, the
cosine series of a symmetric Laurent row plus the sine series of an antisymmetric one, on the
window `1001`: the rows of the table at the exact modes in `β` (`TrigPoly2.rowθ`). A program
that returns these rows at a node gives the values of the table at every `θ`. -/
example (lam : ℝ) (j : Fin 25) (k : Fin 3) (β θ : ℝ) :
    ((rawInverseOdd j).rawResidualTrig profile lam k : TrigPoly2 2007 1001 ℝ).eval β θ =
      laurentCos 1001 (((rawInverseOdd j).rawResidualTrig profile lam k :
        TrigPoly2 2007 1001 ℝ).cosLaurentRowθ (trigModes β) 1001) θ +
      laurentSin 1001 (((rawInverseOdd j).rawResidualTrig profile lam k :
        TrigPoly2 2007 1001 ℝ).sinLaurentRowθ (trigModes β) 1001) θ :=
  eval_eq_laurentCos_add_laurentSin _ le_rfl β θ

end NavierStokes.Nonuniqueness.Exact.November
