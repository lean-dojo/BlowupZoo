/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.Correction
public import NavierStokes.Nonuniqueness.Exact.Odd.ResidualRule
public import PDE.Analysis.Lp.TwoNorm
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.Normalize

/-!
# The bound (4.66) from two integrals of the raw fields

## Motivation

`November.RawResidualBound` is a statement about the normalized pair `(v̄, q̄)`: the raw fields
divided by the norm of the raw velocity, a number that no computation knows exactly. A
certificate works with the raw fields. Which two inequalities on the raw fields give the bound?

## The idea

The residual is linear in the pair, so the residual of the normalized pair is the raw residual
`E` divided by `‖v_raw‖`. Hence `‖E_raw‖ = ‖E‖ / ‖v_raw‖`, and the bound `‖E_raw‖ ≤ ε_v`
follows from an upper bound `∫ |E|² ≤ ε_v² m` and a lower bound `m ≤ ∫ |v_raw|²`, for any
number `m > 0`. Both integrals are node sums (`Exact/Odd/ResidualRule.lean`).

## Main results

* `November.eigenResidual_smul` (all fields, pressures and numbers): the residual of the
  eigenpair equation is homogeneous in the pair.
* `November.rawResidualField`, `rawResidual_eq`, `rawResidualField_eq` (one example, the
  November data): the raw residual, its link with `rawResidual` and with the residual of
  `Exact/Odd/ResidualRule.lean`.
* `November.rawResidualBound_of_integrals` (one example): `RawResidualBound` from
  `m ≤ ∫ |v_raw|²` and `∫ |E|² ≤ ε_v² m`.

## Relations

The bound of a function divided by the norm of another is
`PDE.Analysis.eLpNorm_toReal_inv_smul_le_of_lintegral`
(`Upstream/PDEAtlas/Analysis/MeasureTheory/Lp/Normalize.lean`). The
homogeneity is `NavierStokes.stationaryVelocityLinearization_const_smul` and
`NavierStokes.gradient_const_smul_field`. `Candidates/Correction.lean` turns
`RawResidualBound` into (4.66) and (4.67).

## What stays open

The two integral bounds are not proved here: they are the certificate,
`integral_inner_rawResidual_le_of_rowChecks` and
`le_integral_inner_cartesianVelocity_of_rowChecks` (`ExactCert/EigenResidual/Assembly.lean`),
which `EigenResidual.rawResidualBound_of_rowChecks` (`ExactCert/EigenResidual/Final.lean`)
puts into `rawResidualBound_of_integrals`. Floating point gives
`∫ |E|² = 2.0696 · 10⁻¹¹` and `∫ |v_raw|² = 1.000000000000`, so the first bound has a margin of
10.5 percent for `m` close to `1`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory SpectralProfile CAS.Numerics
open scoped ENNReal RealInnerProductSpace

/-- **The residual of the eigenpair equation is homogeneous in the pair**: for all fields `v`,
pressures `q` and numbers `c`, `λ`, the residual of `(c v, c q)` is `c` times the residual of
`(v, q)`. The linearized operator and the gradient are linear, with no regularity hypothesis. -/
theorem eigenResidual_smul (c : ℝ) (v : ℝ^3 → ℝ^3) (q : ℝ^3 → ℝ) (lam : ℝ) (x : ℝ^3) :
    eigenResidual (c • v) (c • q) lam x = c • eigenResidual v q lam x := by
  simp only [eigenResidual, linearizedVelocityResidual,
    NavierStokes.stationaryVelocityLinearization_const_smul,
    NavierStokes.gradient_const_smul_field, Pi.smul_apply, smul_sub, smul_add,
    smul_comm c lam]

/-- The raw residual of the November data, before the normalization: the residual of the raw
velocity of `up_eig.mat` with minus its stored pressure, at the raw eigenvalue. -/
def rawResidualField : ℝ^3 → ℝ^3 :=
  eigenResidual rawEigenfunction.cartesianVelocity (-Data.Eigenpair.field.oddPressure)
    rawEigenvalue

/-- **`E_raw` is the raw residual divided by the norm of the raw velocity.** -/
theorem rawResidual_eq : rawResidual = fun x ↦ rawNorm⁻¹ • rawResidualField x := by
  funext x
  have hv : vbar = rawNorm⁻¹ • rawEigenfunction.cartesianVelocity := rfl
  have hq : qbar = rawNorm⁻¹ • (-Data.Eigenpair.field.oddPressure) := funext fun y ↦ by
    rw [qbar, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg]
  rw [rawResidual, hv, hq, eigenResidual_smul, rawResidualField]

/-- The raw residual is the residual of `Exact/Odd/ResidualRule.lean` for the November field at
the November profile: the pressure of the first column is the stored pressure of the file. -/
theorem rawResidualField_eq :
    rawResidualField = rawEigenfunction.rawResidual profile rawEigenvalue := by
  funext x
  have hp : rawEigenfunction.firstColumn.cartesianPressure = Data.Eigenpair.field.oddPressure :=
    rfl
  rw [rawResidualField, eigenResidual, Eigenpair.CandidateCoefficients.rawResidual, hp,
    PDE.gradient_neg, sub_eq_add_neg]

/-- The raw residual is square integrable. -/
theorem memLp_rawResidualField : MemLp rawResidualField 2 volume := by
  rw [rawResidualField_eq]
  exact rawEigenfunction.memLp_rawResidual profile rawEigenfunction_scale_pos profile_scale_pos
    rawEigenvalue

/-- For a square integrable field, `∫⁻ |f|²` is the integral of `⟪f, f⟫`. -/
theorem lintegral_sq_eq_ofReal_integral_inner {f : ℝ^3 → ℝ^3} (hf : MemLp f 2 volume) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) = ENNReal.ofReal (∫ x, ⟪f x, f x⟫) := by
  rw [ofReal_integral_eq_lintegral_ofReal (MeasureTheory.integrable_inner_of_memLp_two hf hf)
    (Filter.Eventually.of_forall fun x ↦ real_inner_self_nonneg)]
  simp only [real_inner_self_eq_norm_sq]

/-- **`RawResidualBound` from two bounds of the raw fields.** If `0 < c ≤ ‖v_raw‖` and
`‖E‖ ≤ ε_v c` for the raw residual `E`, then `‖E_raw‖ ≤ ε_v`. -/
theorem rawResidualBound_of_bounds {c : ℝ} (hc : 0 < c) (hmass : c ≤ rawNorm)
    (hres : eLpNorm rawResidualField 2 volume ≤ ENNReal.ofReal (epsV * c)) :
    RawResidualBound := by
  rw [RawResidualBound, rawResidual_eq]
  exact PDE.Analysis.eLpNorm_toReal_inv_smul_le (by norm_num [epsV]) hc hmass hres

/-- **`RawResidualBound` from the two integrals that a certificate bounds.** If, for a number
`m > 0`, `m ≤ ∫ |v_raw|²` and `∫ |E|² ≤ ε_v² m`, where `E = L_Ū v_raw - λ_raw v_raw - ∇q_raw` is
the raw residual, then `‖E_raw‖_{L²} ≤ ε_v`, which gives (4.66) and (4.67). Both integrals are
the node sums of `Exact/Odd/ResidualRule.lean`. -/
theorem rawResidualBound_of_integrals {m : ℝ} (hm : 0 < m)
    (hmass : m ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x, rawEigenfunction.cartesianVelocity x⟫)
    (hres : ∫ x, ⟪rawEigenfunction.rawResidual profile rawEigenvalue x,
      rawEigenfunction.rawResidual profile rawEigenvalue x⟫ ≤ epsV ^ 2 * m) :
    RawResidualBound := by
  rw [← rawResidualField_eq] at hres
  rw [RawResidualBound, rawResidual_eq]
  refine PDE.Analysis.eLpNorm_toReal_inv_smul_le_of_lintegral
    memLp_rawEigenfunction.aestronglyMeasurable memLp_rawResidualField.aestronglyMeasurable
    memLp_rawEigenfunction.eLpNorm_ne_top (by norm_num [epsV]) hm ?_ ?_
  · rw [lintegral_sq_eq_ofReal_integral_inner memLp_rawEigenfunction]
    exact ENNReal.ofReal_le_ofReal hmass
  · rw [lintegral_sq_eq_ofReal_integral_inner memLp_rawResidualField]
    exact ENNReal.ofReal_le_ofReal hres

end NavierStokes.Nonuniqueness.Exact.November
