/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NodeVars
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SinWeights
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.PeriodWeightBounds
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FinalBounds
public import NavierStokes.Nonuniqueness.Exact.Candidates.RawScaling

/-!
# The residual of the November eigenpair from its row checks

## Motivation

`November.RawResidualBound` says `‖E_raw‖_{L²(ℝ³)} ≤ ε_v = 4.81·10⁻⁶` for the residual of the
normalized eigenpair of the authors' November file at its stored eigenvalue; it gives (4.66)
and (4.67) of arXiv:2509.25116v3 (p. 42). The certificate asks the kernel for 2009 row checks.
What is left between these checks and the bound?

## The idea

Nothing but putting the pieces together. The energy of the raw residual and the mass of the raw
velocity are exact node sums over the 8032 nodes of the period rule in `β` and the 1411 nodes
in `θ`. A passing row check encloses the row sums of the program values
(`EigenResidual.Assembly`). The program values are within `δ` of the exact node values
(`EigenResidual.NodeVars`, with `δ = 2 · 10⁻¹⁵` for the residual and `10⁻¹³` for the mass). The
stored sine weights bound the weights in `θ` from both sides (`EigenResidual.SinWeights`), and
the stored enclosures bound the weights in `β` (`EigenResidual.PeriodWeightBounds`). So the
energy is at most `4π 22³ Q_E` and the mass at least `4π 22³ Q_m`, where `Q_E` and `Q_m` are
the two bounds of `EigenResidual.FinalBounds`, and `Q_E ≤ ε_v² Q_m` there. The step from the two
integrals to the bound is `November.rawResidualBound_of_integrals`.

## Main results

* `rawResidualBound_of_rowChecks` (one example, the November eigenpair): `RawResidualBound`
  from the 2009 passing row checks `eigenRowCheckAt j = true`.
* `le_integral_inner_rawVelocity_of_rowChecks` (one example): the lower bound
  `4π 22³ · eigenMassBound` of the mass of the stored eigenfunction, from the same row checks.

## Relations

The two integrals are `integral_inner_rawResidual_le_of_rowChecks` and
`le_integral_inner_cartesianVelocity_of_rowChecks` (`EigenResidual.Assembly`), for
`B = November.rawEigenfunction`, `A = November.profile`, `NB = 2008`, `P = 1410`, the degrees
`Nβ = 2007`, `Nθ = 1001`, `ρ = 2^-47` and `κ = eigenKappa`. Their hypotheses are
`quarterSinWeight_le_tables_weight`, `one_sub_mul_tables_weight_le`,
`abs_eigenExact_sub_eigenVars_le`, `comboErr_eigenNode_le`, `massErr_eigenNode_le`,
`quarterPeriodWeight_le_eigenWeightUpper`, `eigenWeightLower_le_quarterPeriodWeight`,
`eigenEnergySum_le`, `le_eigenMassSum` and `eigenBounds_compare`. The (4.65) certificate ends
with `Residual.profile_residual_le` in the same way. `November.eigenpair_residual_le_of_raw` and
`eigenvalue_le_of_raw` (`Exact/Candidates/Correction.lean`) take the conclusion.

## What stays open

The row checks are a hypothesis here: they are the 2009 kernel checks of the modules `Rows*`,
and the theorem is applied to them in the last module of the family, `EigenResidual.Bound`. The
value of the stored eigenvalue is `November.rawEigenvalue_eq` (`Exact/Candidates/Correction.lean`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics CAS.Analysis PDE.Analysis NavierStokes.Nonuniqueness.Exact.Residual
open MeasureTheory
open scoped RealInnerProductSpace

/-- The checks at the rows are the row checks of the program variables `eigenVars j`: the form
that the two theorems of `EigenResidual.Assembly` take. -/
theorem eigenRowCheck_eigenVars_of_rowChecks
    (hrows : ∀ j : Fin (2008 + 1), eigenRowCheckAt j = true) :
    ∀ j ≤ 2008, eigenRowCheck 1410 tables.weight (eigenVars j) (eigenStored j)
      (eigenTol j) = true := fun j hj ↦
  (eigenProgramRowCheck_eq tables oddTables 2008 700 300 trigTableLiteral2008 profileRad
    profilePol profileSw profilePr eigenRad eigenPol eigenSw eigenPr eigenA0 eigenB0 j
    (eigenStored j) (eigenTol j)).symm.trans (hrows ⟨j, by omega⟩)

-- The hypotheses on the sums carry the unit `2^306` of the mass sums, with an exponent above
-- 256, the default limit up to which a power of natural numbers is evaluated during
-- elaboration.
set_option exponentiation.threshold 2000 in
/-- **The mass of the raw eigenfunction from the row checks.** If the two-sided row check of
the residual program of the November eigenpair passes at each of the 2009 rows, then
`4π 22³ · eigenMassBound ≤ ∫ |v_raw|²` for the stored eigenfunction `v_raw` of `up_eig.mat`
(the scale of the field is `22`). The bound is about `0.9999998`. The bounds (4.68) and (4.69)
of the normalized field need it too (`EigenResidual.SupNorms`). -/
theorem le_integral_inner_rawVelocity_of_rowChecks
    (hrows : ∀ j : Fin (2008 + 1), eigenRowCheckAt j = true) :
    4 * Real.pi * November.rawEigenfunction.scale ^ 3 * eigenMassBound ≤
      ∫ y, ⟪November.rawEigenfunction.cartesianVelocity y,
        November.rawEigenfunction.cartesianVelocity y⟫ :=
  le_integral_inner_cartesianVelocity_of_rowChecks November.rawEigenfunction
    November.profile (NB := 2008) (P := 1410) (weight := tables.weight) (ρ := 1 / 2 ^ 47)
    (x := eigenVars) (stored := eigenStored) (tol := eigenTol) (δ := 1 / 10 ^ 13)
    (κ := eigenKappa) (X := fun v ↦ (eigenNodeBound v : ℝ))
    (e := fun v ↦ (eigenNodeErr v : ℝ)) (wlo := eigenWeightLower) (Q := eigenMassBound)
    November.rawEigenfunction_scale (by omega) (by omega) (by omega) (by omega) (by norm_num)
    quarterSinWeight_le_tables_weight one_sub_mul_tables_weight_le
    (eigenRowCheck_eigenVars_of_rowChecks hrows) (by norm_num)
    eigenKappa_pos (fun j _ n hn v hv ↦ (abs_eigenExact_sub_eigenVars_le j hn hv).2)
    (fun j _ n hn v hv ↦ by
      rw [eigenExactVars_eq_eigenExact]
      exact (abs_eigenExact_sub_eigenVars_le j hn hv).1)
    massErr_eigenNode_le eigenWeightLower_le_quarterPeriodWeight le_eigenMassSum

-- The hypotheses on the sums carry the unit `968 · 2^55 · 2^674` of the row sums, with exponents
-- above 256, the default limit up to which a power of natural numbers is evaluated during
-- elaboration.
set_option exponentiation.threshold 2000 in
/-- **`RawResidualBound` from the row checks.** If the two-sided row check of the residual
program of the November eigenpair passes at each of the 2009 rows `β_j = j π / 4016`,
`j ≤ 2008`, then `‖E_raw‖_{L²(ℝ³)} ≤ ε_v = 4.81·10⁻⁶` for the residual `E_raw` of the normalized
eigenpair at the stored eigenvalue. The energy of the raw residual is at most
`4π 22³ · eigenEnergyBound`, the mass of the raw velocity is at least
`4π 22³ · eigenMassBound`, and `eigenEnergyBound ≤ ε_v² · eigenMassBound`. The conclusion gives
(4.66) and (4.67) by `November.eigenpair_residual_le_of_raw` and `eigenvalue_le_of_raw`. -/
theorem rawResidualBound_of_rowChecks
    (hrows : ∀ j : Fin (2008 + 1), eigenRowCheckAt j = true) : November.RawResidualBound := by
  have hrow := eigenRowCheck_eigenVars_of_rowChecks hrows
  have hE := integral_inner_rawResidual_le_of_rowChecks November.rawEigenfunction
    November.profile (Nβ := 2007) (Nθ := 1001) (NB := 2008) (P := 1410)
    (weight := tables.weight) (ρ := 1 / 2 ^ 47) (x := eigenVars) (stored := eigenStored)
    (tol := eigenTol) (δ := 2 / 10 ^ 15) (κ := eigenKappa)
    (X := fun v ↦ (eigenNodeBound v : ℝ)) (e := fun v ↦ (eigenNodeErr v : ℝ))
    (whi := eigenWeightUpper) (Q := eigenEnergyBound) November.rawEigenfunction_scale
    (November.profile_scale.trans November.rawEigenfunction_scale.symm) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by norm_num)
    quarterSinWeight_le_tables_weight one_sub_mul_tables_weight_le hrow (by norm_num)
    eigenKappa_pos
    (fun j _ n hn v hv ↦ by
      rw [eigenPick_eigenVars]
      exact (abs_eigenExact_sub_eigenVars_le j hn hv).2)
    (fun j _ n hn v hv ↦ by
      rw [eigenPick_eigenVars, eigenExactVars_eq_eigenExact]
      exact (abs_eigenExact_sub_eigenVars_le j hn hv).1)
    comboErr_eigenNode_le quarterPeriodWeight_le_eigenWeightUpper eigenEnergySum_le
  have hM := le_integral_inner_rawVelocity_of_rowChecks hrows
  have hs0 : 0 < 4 * Real.pi * November.rawEigenfunction.scale ^ 3 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos November.rawEigenfunction_scale_pos 3)
  refine November.rawResidualBound_of_integrals (mul_pos hs0 eigenBounds_compare.1) hM ?_
  rw [November.rawEigenvalue_eq]
  refine (hE.trans (mul_le_mul_of_nonneg_left eigenBounds_compare.2 hs0.le)).trans
    (le_of_eq ?_)
  rw [epsV]
  ring

end NavierStokes.Nonuniqueness.Exact.EigenResidual
