/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Certificates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The scalar inequalities are consistent

## Motivation

Can the thirteen scalar inequalities of Part I, Appendix D.1 hold together, with the weights and
scales fixed as in the paper (question `bb-assumed` of the site)? They are hypotheses of the
blowup theorems. If they contradicted each other, the theorems would be true and empty.

## The idea

The scalar inequalities see a profile only through eight numbers (`ScalarData`): three rates, two
mixed derivatives of the profile at the origin and three jets of its residual. So their
consistency is a finite computation. We take the two rates that Part I prints for the computed
profile, `c̄_l ≈ 3.00649798` and `c̄_ω ≈ -1.02942517`, the stability rate `λ = 1/100`, small
residual jets, and budgets with room to spare, and check every inequality with rational
arithmetic.

## Main results

* `scalarWitness`, `scalarWitnessBudget`: the numbers and the budgets (one example).
* `scalarInequalities_scalarWitness`: the thirteen inequalities hold for them (one example).
* `exists_scalarInequalities`: so the system has a solution (an existence statement).

## Relations

`ScalarCertificates P rate strainDamping b` is `ScalarInequalities P.scalarData rate strainDamping
b`, a field of `NumericalBounds`. This module does not show that the numbers of a profile satisfy
the inequalities: the mixed derivatives, the residual jets and the strain budgets of the witness
are chosen, not computed from a profile.

## What stays open

The inequalities for the numbers of the profile of Chen and Hou: they are hypotheses of the
theorems. The four strain inequalities also involve budgets that rest on the approximate
space-time solutions.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- Eight numbers for the consistency check: the rates `c̄_l = 3.00649798` and
`c̄_ω = c̄_ω^N = -1.02942517` printed in Part I, mixed derivatives `1/10` and residual jets
`10⁻⁹`. The last five are chosen, not computed from a profile. -/
def scalarWitness : ScalarData where
  spatialRate := 300649798 / 100000000
  vorticityRate := -(102942517 / 100000000)
  numericalVorticityRate := -(102942517 / 100000000)
  vorticityMixed := 1 / 10
  etaMixed := 1 / 10
  residualOmega := 1 / 1000000000
  residualEta := 1 / 1000000000
  residualXi := 1 / 1000000000

/-- Budgets for the consistency check: every strain budget equal to `E_*`, the couplings
`(47, 30)` and the coefficients `(1/400, 1/200, 1/200)` of the nonlinear modes. -/
def scalarWitnessBudget : ScalarBudget where
  strainLinear := fun _ ↦ 5 / 1000000
  strainNonlinear := fun _ ↦ 5 / 1000000
  strainFiniteRank := 5 / 1000000
  strainCoupling := ![47, 30]
  nonlinearMode := ![1 / 400, 1 / 200, 1 / 200]

/-- **The scalar inequalities hold for the witness**, at the stability rate `λ = 1/100` and the
strain damping `-1`: a finite computation with rational numbers. It shows that the thirteen
inequalities of Part I, Appendix D.1 do not contradict each other for the printed rates. -/
theorem scalarInequalities_scalarWitness :
    ScalarInequalities scalarWitness (1 / 100) (-1) scalarWitnessBudget where
  rate_pos := by norm_num
  vorticityRate_add_lt := by norm_num [scalarWitness, energyThreshold]
  taylor_omega := by norm_num [scalarWitness, energyThreshold, scalarScale]
  taylor_theta := by norm_num [scalarWitness, energyThreshold, scalarScale]
  nonlinearMode_omega := by
    norm_num [scalarWitness, scalarWitnessBudget, energyThreshold, scalarScale]
  nonlinearMode_theta := by
    norm_num [scalarWitness, scalarWitnessBudget, energyThreshold, scalarScale]
  nonlinearMode_xi := by
    norm_num [scalarWitness, scalarWitnessBudget, energyThreshold, scalarScale]
  nonlinearMode_le k := by
    fin_cases k <;> norm_num [scalarWitnessBudget, scalarScale]
  strain_omega_cutoff := by
    norm_num [scalarWitness, scalarWitnessBudget, energyThreshold, scalarScale]
  strain_eta_cutoff := by
    norm_num [scalarWitness, scalarWitnessBudget, energyThreshold, scalarScale]
  strain_eta := by norm_num [scalarWitness, scalarWitnessBudget, energyThreshold, scalarScale]
  strain_omega := by norm_num [scalarWitness, scalarWitnessBudget, energyThreshold, scalarScale]
  coupling := by norm_num [scalarWitness, scalarWitnessBudget, scalarScale]

/-- **The scalar inequalities are consistent**: some numbers, rate, strain damping and budgets
satisfy all of them. -/
theorem exists_scalarInequalities :
    ∃ (n : ScalarData) (rate strainDamping : ℝ) (b : ScalarBudget),
      ScalarInequalities n rate strainDamping b :=
  ⟨_, _, _, _, scalarInequalities_scalarWitness⟩

end Boussinesq.BoundaryBlowup
