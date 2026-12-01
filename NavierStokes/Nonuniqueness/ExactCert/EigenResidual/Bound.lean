/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Final
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Rows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupBound
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradBound
public import NavierStokes.Nonuniqueness.Exact.Candidates.Certified

/-!
# (4.66) to (4.69) of Hou, Wang and Yang for the November eigenpair

## Motivation

(4.66) to (4.69) of arXiv:2509.25116v3 (p. 42) say `‖E^v‖_{L²(ℝ³)} ≤ ε_v = 4.81·10⁻⁶`,
`λ̄ ≤ -0.1131`, `‖v̄‖_∞ ≤ 0.0319` and `‖∇v̄‖_∞ ≤ 0.0432` for the approximate eigenpair of
Assumption 1. Are they true for the eigenpair of the authors' November file, 300 radial by 150
angular modes, at the November profile?

## The idea

Yes, once the kernel has run the row program at the 2009 rows of the rule. `EigenResidual.Final`
proves the bound of the raw residual from the statement that every row check passes, and
`EigenResidual.Rows` is that statement: one kernel computation for each row `β_j`. (4.66) and
(4.67) follow from the bound of the raw residual: the corrected residual is the raw one without
its component along `v̄`, and the correction of the eigenvalue is at most `ε_v`. The row checks
also bound the mass of the stored field from below, which is the one hypothesis of the
certificates of (4.68) and (4.69) (`norm_vbar_le_of_rows`, `norm_grad_vbar_le_of_rows`); their own
node tests are the modules `SupRows*` and `GradRows*`.

## Main results

All for one example, the November eigenpair.

* `rawResidualBound`: `‖E_raw‖_{L²} ≤ ε_v` for the raw residual of the normalized eigenpair,
  with no hypothesis.
* `eigenpair_residual_le`, `eigenvalue_le`: the statements `November.EigenpairResidualLe` and
  `November.EigenvalueLe`.
* `norm_vbar_le`, `norm_grad_vbar_le`: the statements `November.NormVbarLe` and
  `November.NormGradVbarLe`, with no hypothesis.
* `approximateSolution`: Assumption 1 (pp. 5-6) for the November tuple `(Ū, P̄, v̄, q̄, λ̄)` with
  `ε_U = 4.97·10⁻⁶` and `ε_v = 4.81·10⁻⁶`, with no hypothesis.

## Relations

`rawResidualBound_of_rowChecks` (`EigenResidual.Final`) with `eigenRows_check`
(`EigenResidual.Rows`); `November.eigenpair_residual_le_of_raw`, `November.eigenvalue_le_of_raw`
(`Exact/Candidates/Correction.lean`); `November.approximateSolution_of_raw`
(`Exact/Candidates/Certified.lean`), which uses the certificate of (4.65),
`Residual.profile_residual_le`; `norm_vbar_le_of_rows` (`EigenResidual.SupBound`);
`norm_grad_vbar_le_of_rows` (`EigenResidual.GradBound`).

## What stays open

Nothing for the four statements once this module is built. It is built only with all 402
modules of the row checks of (4.66), 17 hours of kernel time, which it imports; through
`EigenResidual.SupBound` and `EigenResidual.GradBound` it imports the 127 modules `SupRows*` of
the node tests of (4.68), 1.7 hours, and the 127 modules `GradRows*` of the node tests of
(4.69), 3.3 to 3.8 hours. Every other module of the family except `Rows` builds without the
402.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open NavierStokes.Nonuniqueness.Exact.November

/-- **The raw residual of the November eigenpair**: `‖E_raw‖_{L²(ℝ³)} ≤ ε_v = 4.81·10⁻⁶` for
the residual of the normalized stored eigenfunction at the stored eigenvalue. The proof applies
`rawResidualBound_of_rowChecks` to `eigenRows_check`: the kernel checks the 2009 rows of the
rule when the modules `Rows*` are built. -/
theorem rawResidualBound : RawResidualBound :=
  rawResidualBound_of_rowChecks eigenRows_check

/-- **(4.66), p. 42, for the November data**: `‖E^v‖_{L²(ℝ³)} ≤ ε_v = 4.81·10⁻⁶` for the
residual of the normalized eigenpair of `up_eig.mat` at the corrected eigenvalue `λ̄`. -/
theorem eigenpair_residual_le : EigenpairResidualLe :=
  eigenpair_residual_le_of_raw rawResidualBound

/-- **(4.67), p. 42, for the November data**: `λ̄ ≤ -0.1131`. -/
theorem eigenvalue_le : EigenvalueLe :=
  eigenvalue_le_of_raw rawResidualBound

/-- **(4.68), p. 42, for the November data**: `‖v̄‖_∞ ≤ 0.0319` for the normalized
eigenfunction of `up_eig.mat`. The proof applies `norm_vbar_le_of_rows` to `eigenRows_check`: the
row checks give the lower bound of the mass, and the node tests of the size of the stored
field, their soundness and the two moment bounds are theorems of the modules `Sup*`. -/
theorem norm_vbar_le : NormVbarLe :=
  norm_vbar_le_of_rows eigenRows_check

/-- **(4.69), p. 42, for the November data**: `‖∇v̄‖_∞ ≤ 0.0432` in the Frobenius norm, away
from the origin, for the normalized eigenfunction of `up_eig.mat`. The proof applies
`norm_grad_vbar_le_of_rows` to `eigenRows_check`: the row checks give the lower bound of the mass,
and the node tests of the gradient of the stored field for both combinations of its two parts,
their soundness and the grid bound (7.2) are theorems of the modules `Grad*`. -/
theorem norm_grad_vbar_le : NormGradVbarLe :=
  norm_grad_vbar_le_of_rows eigenRows_check

/-- **Assumption 1 (pp. 5-6) for the November data**: the tuple `(Ū, P̄, v̄, q̄, λ̄)` satisfies
Assumption 1 of arXiv:2509.25116v3 with `ε_U = 4.97·10⁻⁶` and `ε_v = 4.81·10⁻⁶`. The two
residual bounds are the certificates of (4.65) and of (4.66). -/
theorem approximateSolution :
    ApproximateSolution Ubar Pbar vbar qbar lambdaBar profile.stationaryResidual
      (eigenResidual vbar qbar lambdaBar) epsU epsV datum :=
  approximateSolution_of_raw rawResidualBound

end NavierStokes.Nonuniqueness.Exact.EigenResidual
