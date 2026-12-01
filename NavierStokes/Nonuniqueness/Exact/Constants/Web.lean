/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Constants.Propagate
public import NavierStokes.Nonuniqueness.Exact.Candidates.FiniteRank
public import NavierStokes.Nonuniqueness.Exact.Cert.Tail
public import NavierStokes.Nonuniqueness.Exact.Constants.Eigenpair
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Final
public import NavierStokes.Nonuniqueness.ExactCert.Compensation.Instance
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Bound
public import NavierStokes.Nonuniqueness.ExactCert.EvenQGram.Bound
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.EvenForcingBound
public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Final
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Final
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.Enclosures
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.GradientTest
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.MassTest
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.OddFamilyBounds
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.EvenResidualBound
public import NavierStokes.Nonuniqueness.ExactCert.Residual.Energy
public import NavierStokes.Nonuniqueness.ExactCert.Strain.InnerFinal
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.Bound
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradBound
import FloatLib.Tactic.Interval

/-!
# The numbers of Section 4.5 of Hou, Wang and Yang in the web of constants

## Motivation

Section 4.5 of arXiv:2509.25116v3 (pp. 42-47) closes Propositions 1 and 2 with numbers. Section
4.5.1 lists the bounds (4.65) to (4.87) that a computation certifies for the candidate fields.
Sections 4.5.2 and 4.5.3 choose the coefficients, weights and radii and derive the rest by
arithmetic: `M₁`, `M₂`, `M₃`, `M₄`, `R_U`, the joint bounds `J`, the eigenvalue feedback, `ã`, and
the two bounded mapping assumptions. Which of these numbers does Lean prove, for which object,
and what depends on what? This module registers them in the web of constants of `Constants.Web`
for the paper's own proof in `Exact/`. The existing proof of level 8 has its own web, with the
ids `hwy.*`; the ids here begin with `hwyx.`.

## The idea

A constant means the statement of the level in which its number appears, with the number as the
variable. The numbers of Section 4.5 are of three kinds.

* **Inputs.** The bounds of Section 4.5.1 are statements about the authors' data of November
  2026, the objects of `Candidates/` and `Ball/`. For instance `hwyx.U.K6.holds k` is (4.74) with
  `k` in the place of `0.449`. The value that v3 prints is printed for these objects, so it is a
  source with a value, and never a proof. Lean proves these inputs at the printed values: the
  residual (4.65), the four numbers (4.66) to (4.69) of the eigenpair, the weight `η₁` of
  (4.71), the bound (4.72) of `Q`, the tail (4.73) and the rate `K₅ ≤ 4.47 · 0.1024` in both
  sectors, `K₆` of (4.74) and (4.75), the four numbers of (4.76), `Θ_rᵁ` of (4.77), `Θ_φᵁ` of
  (4.79), `Θ_∇φᵁ` of (4.80), `Θ_φᵛ` of (4.81), `Θ_∇φᵛ` of (4.82), `Θ_Fᵁ` of (4.83), `Θ_Qᵁ` of
  (4.84), the aggregates (4.85) and (4.86), `Θ_rᵛ` of (4.78), `M₅ᵛ` of (4.87) and `Θ_sᵛ`. So
  every input has a proved value.
* **Chosen numbers.** `η₂`, `a^U`, `b^U`, `c^U`, `η_v`, `R_v`, `a^v`, `b^v` and `c^v` are
  definitions in Lean, and their printed value is the paper's choice.
* **Derived numbers.** They are functions of the certified values. Lean has no record of the
  values of the November data: `K₆` is a supremum, which the level reads as a bound. What the
  level proves is Sections 4.5.2 and 4.5.3 for all inputs within the printed bounds
  (`ProfileInputs.Certified`, `EigenpairInputs.Certified`), with the quantities of the analysis
  as real variables below the printed number of the display that produces them. So
  `hwyx.U.M1.holds m` says that `M₁ ≤ m` for all such inputs, and each display of the paper is a
  proved value of its constant. The paper derives each display from the printed bounds of the
  inputs alone, so its number is printed for this statement. These constants are registered
  `assuming` that the November data are within the bounds, so the record says next to each value
  which bounds of the data it rests on. Lean proves all of them.

The relations are of three kinds. Seven links are theorems for all values of their inputs, each
a short corollary of a theorem of the level: `M₂` from `M₁` in both families, `M₄` from `M₃`,
`R_U` from `M₄`, `ε̂` from the joint bound of the forcing, `ã` from the linear feedback, and the
capacity of the eigenpair ball from the two factors of (4.59). Twelve conditions are closed by
theorems whose last hypothesis is the inequality that the paper checks: the three choices of
each family, Assumptions 6 and 7, the invariance of the profile ball, the ellipticity of (4.42),
the output inside the eigenpair ball and the sign of the eigenvalue. The dependence of the
derived numbers on the inputs and on the chosen numbers is recorded with printed relations: the
formulas of the paper, which are the functions of `Constants/Defs.lean`. They give the values
that follow from other inputs and are never certified.

## Main results

* The 29 inputs of Section 4.5.1 (scope: one example, the November data), with the display of v3
  that prints each: `hwyx.epsU` (4.65), `hwyx.epsV` (4.66), `hwyx.lambdaBar` (4.67), `hwyx.vSup`
  (4.68), `hwyx.dvSup` (4.69), `hwyx.eta1` (4.71), `hwyx.lamQ` (4.72), `hwyx.U.tail` and
  `hwyx.v.tail` (4.73), `hwyx.U.K5` and `hwyx.v.K5` ((4.17), in (4.88) and (4.104)), `hwyx.U.K6`
  (4.74), `hwyx.v.K6` (4.75), `hwyx.U.eps3`, `hwyx.U.eps4`, `hwyx.v.eps3` and `hwyx.v.eps4`
  (4.76), `hwyx.U.ThetaR` (4.77), `hwyx.v.ThetaR` (4.78), `hwyx.U.ThetaPhi` (4.79),
  `hwyx.U.ThetaDPhi` (4.80), `hwyx.v.ThetaPhi` (4.81), `hwyx.v.ThetaDPhi` (4.82), `hwyx.U.ThetaF`
  (4.83), `hwyx.U.ThetaQ` (4.84), `hwyx.U.interaction` (4.85), `hwyx.U.gradients` (4.86),
  `hwyx.v.M5` (4.87) and `hwyx.v.ThetaS` (p. 46). Proved values: `4.97·10⁻⁶` for `hwyx.epsU`
  (`U_residual_le`, which is `Residual.profile_residual_le`), `4.81·10⁻⁶`, `-0.1131`, `0.0319` and
  `0.0432` for `hwyx.epsV`, `hwyx.lambdaBar`, `hwyx.vSup` and `hwyx.dvSup` (`v_residual_le`,
  `lambdaBar_le`, `vSup_le`, `dvSup_le`, which are `EigenResidual.eigenpair_residual_le` to
  `norm_grad_vbar_le`), `0.1909` for `hwyx.eta1` (`eta1_le`, which is
  `November.strain_compensation`), `4.47` for `hwyx.lamQ` (`lamQ_le`, which is
  `November.compensation_le`), `0.1024` for the two tails (`spectralTail_le_even`,
  `spectralTail_le_odd`),
  `4.47 · 0.1024` for `hwyx.U.K5` and `hwyx.v.K5`
  (`November.evenSetting_isApproximationRate`, `oddSetting_isApproximationRate`), `0.449` and
  `0.445` for `hwyx.U.K6` and `hwyx.v.K6` (`U_K6_le`, `v_K6_le`, from `November.even_capture_le` and
  `odd_capture_le`), `2.8·10⁻⁷` for the four numbers of (4.76) (`U_eps3_le`, `U_eps4_le`,
  `v_eps3_le`, `v_eps4_le`, from `November.gram_errors_le`), `4.54·10⁻⁴` for `hwyx.U.ThetaR`
  (`U_ThetaR_le`, which is `November.even_residual_le`), `4.29` for `hwyx.U.ThetaPhi`
  (`U_ThetaPhi_le`, from `November.even_amplification_le`), `4.8` for `hwyx.U.ThetaDPhi`
  (`U_ThetaDPhi_le`, from `November.even_grad_amplification_le`), `52.1` for `hwyx.v.ThetaPhi`
  (`v_ThetaPhi_le`, from `OddMatrix.amplification_le`), `45.6` for `hwyx.v.ThetaDPhi`
  (`v_ThetaDPhi_le`, from `OddMatrix.grad_amplification_le`), `0.0638` for `hwyx.U.ThetaF`
  (`U_ThetaF_le`, from `November.even_forcing_le`), `5.25` for `hwyx.U.ThetaQ` (`U_ThetaQ_le`, which
  is `November.even_coefficients_le`), `0.68` for `hwyx.U.interaction` (`U_interaction_le`, which is
  `Interaction.aggregate_le`), `0.37` for `hwyx.U.gradients` (`U_gradients_le`, which is
  `Gradient.aggregate_le`), `0.027` for `hwyx.v.ThetaR` (`v_ThetaR_le`, which is
  `OddMatrix.residual_le`), `15` for `hwyx.v.M5` (`v_M5_le`, which is
  `OddMatrix.eigenvalue_functional_le`) and `33.6` for `hwyx.v.ThetaS` (`v_ThetaS_le`, from
  `OddMatrix.thetaSBound`).
* The chosen numbers `hwyx.eta2`, `hwyx.U.a`, `hwyx.U.b`, `hwyx.U.c`, `hwyx.v.eta`, `hwyx.v.R`,
  `hwyx.v.a`, `hwyx.v.b`, `hwyx.v.c`, and the constant `hwyx.K4` of Lemma 6. `hwyx.K4` has no
  meaning in Lean: the level keeps `K₄` as a variable with `0 ≤ K₄ ≤ 2/(3^{3/4} π)`.
* The 27 derived numbers (scope: all inputs within the printed bounds), each with the number
  of its display as a proved value. For the profile: `hwyx.U.M1` (`0.9068`, and `0.906728…`
  without the rounding), `hwyx.U.M2` (`0.005`), `hwyx.U.M3` (`4.42`), `hwyx.U.M4` (`0.00283`),
  `hwyx.U.R` (`7.06·10⁻⁵`), `hwyx.U.cLower` (`0.00037`), `hwyx.U.discriminant` (`0.0201`),
  `hwyx.U.norm` (`0.000487`), `hwyx.U.grad` (`0.000445`). For the eigenpair: `hwyx.v.p` (`0.107`),
  `hwyx.v.Jforcing` (`10⁻⁵`), `hwyx.v.epsHat` (`1.49·10⁻⁵`), `hwyx.v.lcon` (`0.0000142`),
  `hwyx.v.pFeedback` (`20.3`), `hwyx.v.qFeedback` (`1.7`), `hwyx.v.eps5` (`0.00188`),
  `hwyx.v.llin` (`0.00241`), `hwyx.v.lambda` (`0.00243`), `hwyx.v.M1` (`0.9028`, and `0.902728…`),
  `hwyx.v.M2` (`0.0316`), `hwyx.v.aTilde` (`0.059`), `hwyx.v.cLower` (`0.007`), `hwyx.v.factor1`
  (`0.0364`), `hwyx.v.factor2` (`0.0898`), `hwyx.v.capacity` (`1.82·10⁻⁵`), `hwyx.v.output`
  (`0.000131`). And `hwyx.eigenvalue` (`-0.1106`).
* The links (scope: all values of their inputs): `U_M2_of_M1`, `U_M4_of_M3`, `U_R_of_M4`,
  `v_M2_of_M1`, `v_epsHat_of_Jforcing`, `v_aTilde_of_llin`, `v_capacity_of_factors`.
* The conditions (scope: all values of their inputs), each closed by the theorem whose name is
  the id without `hwyx.` and with `_` for the dots, as `U_choice_a`: `hwyx.U.choice.a`,
  `hwyx.U.choice.b`, `hwyx.U.choice.c`, `hwyx.U.assumption6`, `hwyx.U.invariance`,
  `hwyx.U.elliptic`, `hwyx.v.choice.a`, `hwyx.v.choice.b`, `hwyx.v.choice.c`,
  `hwyx.v.assumption7`, `hwyx.v.inside`, `hwyx.unstable`.

`propagate_constants` at the end of the module proves, in
`NavierStokes.Nonuniqueness.Exact.Constants.certified`, the values `M₂ᵁ ≤ 0.00498889286`,
`M₄ᵁ ≥ 0.0028389404`, `R_U ≤ 7.05255942·10⁻⁵`, `ε̂ ≤ 1.481·10⁻⁵`, `M₂ᵛ ≤ 0.0315148929`,
`ã ≥ 0.059024` and the capacity `≥ 1.82952706·10⁻⁵`, and the twelve conditions, with the margins
`1.11·10⁻⁵` and `7.17·10⁻⁵` for `a^U` and `b^U`, `0.00284` for Assumption 6, `5.2·10⁻⁹` for the
invariance, `0.0201` for the ellipticity, `1.67·10⁻⁴` and `1.31·10⁻⁴` for `a^v` and `b^v`,
`3.49·10⁻⁶` for Assumption 7, `2.9·10⁻⁵` for the output, `0.1106` for the eigenvalue, and `0`
for `c^U` and `c^v`. These are the messages of the command in the build of this module.

## Relations

The inputs are the statements `November.ProfileResidualLe` to `EigenvalueFunctionalLe` and
`November.ThetaSBound` of `Candidates/` and `Ball/NovemberSetting.lean`, with the bound as the
variable. The derived numbers are the statements of `Constants/Profile.lean` and
`Constants/Eigenpair.lean`, and the formulas of the printed relations are `M1`, `M2`, `M3`, `M4`,
`RU`, `cLower`, `J` and `aTilde` of `Constants/Defs.lean`. The proved inputs are
`spectralTail_le_even` and `spectralTail_le_odd` (`Cert/Tail.lean`),
`November.evenSetting_isApproximationRate` and `November.oddSetting_isApproximationRate`
(`Ball/NovemberSetting.lean`), `Residual.profile_residual_le` (`ExactCert/Residual/Energy.lean`),
`EigenResidual.eigenpair_residual_le` to `norm_grad_vbar_le` (`ExactCert/EigenResidual/Bound.lean`),
`November.strain_compensation` (`ExactCert/Strain/InnerFinal.lean`),
`November.compensation_le` (`ExactCert/Compensation/Instance.lean`), `November.even_capture_le`,
`odd_capture_le` and `gram_errors_le` (`ExactCert/Capture/Final.lean`), `November.even_residual_le`
(`ExactCert/OperatorRows/EvenResidualBound.lean`), `November.even_amplification_le`
(`ExactCert/TrialGram/Bound.lean`), `November.even_grad_amplification_le`
(`ExactCert/TrialGram/GradBound.lean`), `OddMatrix.amplification_le`
(`ExactCert/OddMatrix/MassTest.lean`), `OddMatrix.grad_amplification_le`
(`ExactCert/OddMatrix/GradientTest.lean`), `November.even_forcing_le`
(`ExactCert/ForcingGram/EvenForcingBound.lean`),
`November.even_coefficients_le` (`ExactCert/EvenQGram/Bound.lean`), `Interaction.aggregate_le`
(`ExactCert/Interaction/Final.lean`), `Gradient.aggregate_le` (`ExactCert/Gradient/Final.lean`),
`OddMatrix.residual_le` and `OddMatrix.eigenvalue_functional_le`
(`ExactCert/OddMatrix/OddFamilyBounds.lean`) and `OddMatrix.thetaSBound`
(`ExactCert/OddMatrix/Enclosures.lean`).
Level 8 registers the numbers of its own route in `NavierStokes/Nonuniqueness/Constants.lean`,
for other objects: its own candidate, 19 even fields and two radii. No module of the library
imports this one.

## What stays open

* The proved values of the derived numbers and of the conditions hold for inputs within the
  printed bounds. Lean proves every one of these bounds for the November data, (4.65) to (4.87)
  and the bound of `Θ_s`, so nothing of the two chains is conditional. What stays is the form:
  a derived number is proved for all inputs within the bounds, not as a function of the data.
* The theorems of the level bind a record of inputs, and a tag reads real binders only. So the
  dependence of a derived number on the inputs is a printed relation, and a better input gives
  no certified better value. A proved value of a derived number is a bound at the printed bounds
  of the inputs; the value that a printed relation derives from a better input is the paper's
  formula at that input, and it can be smaller. The formulas are monotone (`M1_le_M1`,
  `M2_le_M2`, `M3_le_M3`, `RU_le`, `cLower_le_cLower`, `J_le_J`): the displays stated with the
  bounds of the inputs as variables would make the chain certified from the inputs.
* `hwyx.U.cLower` and `hwyx.v.cLower` are proved at `c^U` and `c^v` only, so the conditions on
  `c^U` and `c^v` close with margin `0`. The formulas give about `2.9·10⁻⁷` and `5.3·10⁻⁶` at the
  printed bounds.
* Not registered: `η_U = a^U / b^U`, a quotient of two registered numbers with no direction; the
  positivity (4.70) of `Q`, which has no number; the constant `1/(2π√3)` of (4.54), which the
  relations write out; Step 3 of Section 4.5.2 and Step 5 of Section 4.5.3, which are the fixed
  points of Sections 4.3 and 4.4.
* The direction of `hwyx.eta2`, `hwyx.v.eta` and `hwyx.v.R` is a convention: they are chosen
  parameters, and other numbers move both ways with them.
* `hwyx.v.M5` means (4.87) at the mass weight `0.23187` of the certificate. The arithmetic uses
  `M₅` at `η_v = 0.232`; the passage between the two weights is
  `Eigenpair.abs_le_mul_sqrt_of_weight_le`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.Constants

open MeasureTheory Real PDE.Fluid.Stokes.Ball NavierStokes.Nonuniqueness.Ball
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

set_option linter.missingDocs true

/-! ## Section 4.5.1: residuals and the approximate eigenpair, (4.65) to (4.69)

The constants of Section 4.5.1 mean statements about the fields of the authors' data of November
2026 (`Candidates/`, `Ball/`), with the bound as the variable. The value in each source is the
bound that v3 prints for these fields. -/

register_constant hwyx.epsU "ε_U: a bound of the L² norm on ℝ³ of the residual E^U of the \
  November profile in the profile equation of Assumption 1" upper
  mono (fun _ _ hv hvw ↦ le_trans hv (ENNReal.ofReal_le_ofReal hvw))
  := fun v ↦ eLpNorm November.profile.stationaryResidual 2 volume ≤ ENNReal.ofReal v

register_constant hwyx.epsV "ε_v: a bound of the L² norm on ℝ³ of the residual E^v of the \
  November eigenpair in the eigenpair equation of Assumption 1, at the corrected eigenvalue λ̄"
  upper
  mono (fun _ _ hv hvw ↦ le_trans hv (ENNReal.ofReal_le_ofReal hvw))
  := fun v ↦ eLpNorm (November.eigenResidual November.vbar November.qbar November.lambdaBar) 2
    volume ≤ ENNReal.ofReal v

register_constant hwyx.lambdaBar "λ̄: the approximate eigenvalue of the November eigenpair, with \
  the correction that makes E^v orthogonal to v̄" upper := November.lambdaBar

register_constant hwyx.vSup "‖v̄‖_∞: a bound of |v̄(x)| at every point x, for the normalized \
  November eigenfunction v̄" upper
  mono (fun _ _ hv hvw x ↦ le_trans (hv x) hvw)
  := fun v ↦ ∀ x : ℝ^3, ‖November.vbar x‖ ≤ v

register_constant hwyx.dvSup "‖∇v̄‖_∞: a bound of the Frobenius norm of ∇v̄(x) at every point \
  x ≠ 0, for the normalized November eigenfunction v̄" upper
  mono (fun _ _ hv hvw x hx ↦ le_trans (hv x hx) hvw)
  := fun v ↦ ∀ x : ℝ^3, x ≠ 0 →
    √(∑ i : Fin 3, ‖fderiv ℝ November.vbar x (EuclideanSpace.single i 1)‖ ^ 2) ≤ v

constant_source hwyx.epsU "Hou, Wang and Yang, arXiv:2509.25116v3, (4.65), p. 42: \
  ‖E^U‖_{L²} ≤ ε_U = 4.97·10⁻⁶" printed := 4.97e-6
constant_source hwyx.epsV "Hou, Wang and Yang, (4.66), p. 42: ‖E^v‖_{L²} ≤ ε_v = 4.81·10⁻⁶"
  printed := 4.81e-6
constant_source hwyx.lambdaBar "Hou, Wang and Yang, (4.67), p. 42: λ̄ ≤ -0.1131"
  printed := -0.1131
constant_source hwyx.vSup "Hou, Wang and Yang, (4.68), p. 42: ‖v̄‖_{L^∞} ≤ 0.0319"
  printed := 0.0319
constant_source hwyx.dvSup "Hou, Wang and Yang, (4.69), p. 42: ‖∇v̄‖_{L^∞} ≤ 0.0432"
  printed := 0.0432

/-- **(4.65) for the November data**: `‖E^U‖_{L²(ℝ³)} ≤ 4.97·10⁻⁶`. This is
`Residual.profile_residual_le`, whose 1411 row checks the kernel runs. -/
@[bounds hwyx.epsU] theorem U_residual_le : hwyx.epsU.holds (497 / 10 ^ 8) :=
  Residual.profile_residual_le

/-- **(4.66) for the November data**: `‖E^v‖_{L²(ℝ³)} ≤ 4.81·10⁻⁶`. This is
`EigenResidual.eigenpair_residual_le`, whose 2009 row checks the kernel runs. -/
@[bounds hwyx.epsV] theorem v_residual_le : hwyx.epsV.holds (481 / 10 ^ 8) :=
  EigenResidual.eigenpair_residual_le

/-- **(4.67) for the November data**: `λ̄ ≤ -0.1131`. This is `EigenResidual.eigenvalue_le`. -/
@[bounds hwyx.lambdaBar] theorem lambdaBar_le : hwyx.lambdaBar.holds (-(1131 / 10000)) :=
  EigenResidual.eigenvalue_le

/-- **(4.68) for the November data**: `|v̄(x)| ≤ 0.0319` at every point. This is
`EigenResidual.norm_vbar_le`: the row checks of (4.66) and the node tests of the stored field. -/
@[bounds hwyx.vSup] theorem vSup_le : hwyx.vSup.holds (319 / 10000) :=
  EigenResidual.norm_vbar_le

/-- **(4.69) for the November data**: the Frobenius norm of `∇v̄(x)` is at most `0.0432` at
every `x ≠ 0`. This is `EigenResidual.norm_grad_vbar_le`: the row checks of (4.66) and the node
tests of the gradient of the stored field. -/
@[bounds hwyx.dvSup] theorem dvSup_le : hwyx.dvSup.holds (432 / 10000) :=
  EigenResidual.norm_grad_vbar_le

/-! ## Compensation, (4.71) and (4.72)

(4.70), the positivity of `Q`, has no number and is not registered. -/

register_constant hwyx.eta1 "η₁: the weight of the compensation inequality \
  ⟨(∇Ū(x) + Q(x)) v, v⟩ ≥ -η₁ |v|² at every x ≠ 0, for the November profile Ū and matrix Q" upper
  mono (fun _ _ hv hvw x hx v ↦
    le_trans (neg_le_neg (mul_le_mul_of_nonneg_right hvw (sq_nonneg ‖v‖))) (hv x hx v))
  := fun η ↦ ∀ x : ℝ^3, x ≠ 0 → ∀ v : ℝ^3, -(η * ‖v‖ ^ 2) ≤
    ⟪fderiv ℝ November.profile.cartesianVelocity x v + November.Q x v, v⟫

register_constant hwyx.lamQ "‖λ_max(Q)‖_∞: a bound of the quadratic form of the November matrix \
  Q, ⟨Q(x) v, v⟩ ≤ λ |v|² at every point x" upper
  mono (fun _ _ hv hvw x v ↦ le_trans (hv x v) (mul_le_mul_of_nonneg_right hvw (sq_nonneg ‖v‖)))
  := fun l ↦ ∀ x v : ℝ^3, ⟪November.Q x v, v⟫ ≤ l * ‖v‖ ^ 2

constant_source hwyx.eta1 "Hou, Wang and Yang, (4.71), p. 42: the paper chooses η₁ = 0.1909 and \
  certifies the inequality" printed := 0.1909
constant_source hwyx.lamQ "Hou, Wang and Yang, (4.72), p. 42: ‖λ_max(Q)‖_{L^∞} ≤ 4.47"
  printed := 4.47

/-- **(4.71) for the November data**: `⟨(∇Ū(x) + Q(x)) v, v⟩ ≥ -0.1909 |v|²` at every point
`x ≠ 0`, the compensation inequality with the paper's weight `η₁ = 0.1909`. This is
`November.strain_compensation`: outside the ball of `Q` from the node tests of the strain of the
profile, inside it from tests of a quadratic model of `∇Ū` plus `Q` on the mesh, all run by the
kernel. -/
@[bounds hwyx.eta1] theorem eta1_le : hwyx.eta1.holds (1909 / 10000) :=
  November.strain_compensation

/-- **(4.72) for the November data**: `⟨Q(x) v, v⟩ ≤ 4.47 |v|²` at every point `x`. This is
`November.compensation_le`, whose tests on 32 radial bands the kernel runs. -/
@[bounds hwyx.lamQ] theorem lamQ_le : hwyx.lamQ.holds (447 / 100) :=
  November.compensation_le

/-! ## Spectral tail and retained eigensystem, (4.73) to (4.76)

The settings of Section 4.2.1 for the November data are built from proofs of (4.70) and (4.72),
so the constants that mean a statement about a setting quantify over these proofs. Both are
theorems (`November.compensation_nonneg`, `November.compensation_le`), so these statements are not
empty. -/

register_constant hwyx.U.tail "the tail ratio of (4.73) for U: ‖f‖² ≤ t ‖f‖²_{H¹(Ω),η₂} on \
  Ω = B(0, 32), for every divergence-free even axisymmetric f in H¹(Ω)³ that is L²-orthogonal to \
  the 1257 even trial functions" upper
  mono (fun _ _ hv hvw f hf ↦ le_trans (hv f hf) (mul_le_mul_of_nonneg_right hvw
    (add_nonneg (sq_nonneg _) (mul_nonneg (by rw [eta2]; interval) (sq_nonneg _)))))
  := fun t ↦ ∀ f : sectorSubmodule 32 false,
    (∀ i, ⟪ballValueCLM 32 f, ballValueCLM 32 (evenBasisField i)⟫ = 0) →
      ‖ballValueCLM 32 f‖ ^ 2 ≤
        t * (‖ballGradientCLM 32 f‖ ^ 2 + eta2 * ‖ballValueCLM 32 f‖ ^ 2)

register_constant hwyx.v.tail "the tail ratio of (4.73) for v: ‖f‖² ≤ t ‖f‖²_{H¹(Ω),η₂} on \
  Ω = B(0, 32), for every divergence-free odd axisymmetric f in H¹(Ω)³ that is L²-orthogonal to \
  the 1260 odd trial functions" upper
  mono (fun _ _ hv hvw f hf ↦ le_trans (hv f hf) (mul_le_mul_of_nonneg_right hvw
    (add_nonneg (sq_nonneg _) (mul_nonneg (by rw [eta2]; interval) (sq_nonneg _)))))
  := fun t ↦ ∀ f : sectorSubmodule 32 true,
    (∀ i, ⟪ballValueCLM 32 f, ballValueCLM 32 (oddBasisField i)⟫ = 0) →
      ‖ballValueCLM 32 f‖ ^ 2 ≤
        t * (‖ballGradientCLM 32 f‖ ^ 2 + eta2 * ‖ballValueCLM 32 f‖ ^ 2)

register_constant hwyx.U.K5 "K₅ᵁ: a bound of the approximation rate (4.17) of the even trial \
  space V_N, 4.47 ‖u‖² ≤ K₅ ‖u‖²_{H¹(Ω),η₂} for every u of the even sector space that is \
  L²-orthogonal to V_N, in the setting of Section 4.2.1 for U" upper
  mono (fun _ _ hv hvw h70 h72 u hu ↦ le_trans (hv h70 h72 u hu)
    (mul_le_mul_of_nonneg_right hvw ((November.evenSetting h70 h72).energy_nonneg u)))
  := fun k ↦ ∀ (h70 : November.CompensationNonneg) (h72 : November.CompensationLe),
    (November.evenSetting h70 h72).IsApproximationRate k

register_constant hwyx.v.K5 "K₅ᵛ: a bound of the approximation rate (4.17) of the odd trial \
  space V_N, 4.47 ‖u‖² ≤ K₅ ‖u‖²_{H¹(Ω),η₂} for every u of the odd sector space that is \
  L²-orthogonal to V_N, in the setting of Section 4.2.1 for v" upper
  mono (fun _ _ hv hvw h70 h72 u hu ↦ le_trans (hv h70 h72 u hu)
    (mul_le_mul_of_nonneg_right hvw ((November.oddSetting h70 h72).energy_nonneg u)))
  := fun k ↦ ∀ (h70 : November.CompensationNonneg) (h72 : November.CompensationLe),
    (November.oddSetting h70 h72).IsApproximationRate k

register_constant hwyx.U.K6 "K₆ᵁ: a bound of the Rayleigh quotient (4.19) of Q in the energy on \
  the Q-orthogonal complement of the 18 retained even modes in V_N" upper
  mono (fun _ _ hv hvw h70 h72 u hu ho ↦ le_trans (hv h70 h72 u hu ho)
    (mul_le_mul_of_nonneg_right hvw ((November.evenSetting h70 h72).energy_nonneg u)))
  := fun k ↦ ∀ (h70 : November.CompensationNonneg) (h72 : November.CompensationLe),
    (November.evenSetting h70 h72).IsK6 k

register_constant hwyx.v.K6 "K₆ᵛ: a bound of the Rayleigh quotient (4.19) of Q in the energy on \
  the Q-orthogonal complement of the 25 retained odd modes in V_N" upper
  mono (fun _ _ hv hvw h70 h72 u hu ho ↦ le_trans (hv h70 h72 u hu ho)
    (mul_le_mul_of_nonneg_right hvw ((November.oddSetting h70 h72).energy_nonneg u)))
  := fun k ↦ ∀ (h70 : November.CompensationNonneg) (h72 : November.CompensationLe),
    (November.oddSetting h70 h72).IsK6 k

register_constant hwyx.U.eps3 "ε₃ᵁ of (4.16): the defect of the Q-Gram matrix of the 18 retained \
  even modes from their eigenvalues" upper
  mono (fun _ _ hv hvw h70 h72 ↦ le_trans (hv h70 h72) hvw)
  := fun e ↦ ∀ (h70 : November.CompensationNonneg) (h72 : November.CompensationLe),
    (November.evenSetting h70 h72).ε₃ ≤ e

register_constant hwyx.U.eps4 "ε₄ᵁ of Lemma 2: the angle between the 18 retained even modes and \
  their Q-orthogonal complement in the energy, with ‖I - G_E‖_F < 1" upper
  mono (fun _ _ hv hvw h70 h72 ↦ ⟨(hv h70 h72).1, le_trans (hv h70 h72).2 hvw⟩)
  := fun e ↦ ∀ (h70 : November.CompensationNonneg) (h72 : November.CompensationLe),
    (November.evenSetting h70 h72).gramDefect < 1 ∧ (November.evenSetting h70 h72).ε₄ ≤ e

register_constant hwyx.v.eps3 "ε₃ᵛ of (4.16): the defect of the Q-Gram matrix of the 25 retained \
  odd modes from their eigenvalues" upper
  mono (fun _ _ hv hvw h70 h72 ↦ le_trans (hv h70 h72) hvw)
  := fun e ↦ ∀ (h70 : November.CompensationNonneg) (h72 : November.CompensationLe),
    (November.oddSetting h70 h72).ε₃ ≤ e

register_constant hwyx.v.eps4 "ε₄ᵛ of Lemma 2: the angle between the 25 retained odd modes and \
  their Q-orthogonal complement in the energy, with ‖I - G_E‖_F < 1" upper
  mono (fun _ _ hv hvw h70 h72 ↦ ⟨(hv h70 h72).1, le_trans (hv h70 h72).2 hvw⟩)
  := fun e ↦ ∀ (h70 : November.CompensationNonneg) (h72 : November.CompensationLe),
    (November.oddSetting h70 h72).gramDefect < 1 ∧ (November.oddSetting h70 h72).ε₄ ≤ e

constant_source hwyx.U.tail "Hou, Wang and Yang, (4.73), p. 43, for i = U: the ratio is at most \
  0.1024" printed := 0.1024
constant_source hwyx.v.tail "Hou, Wang and Yang, (4.73), p. 43, for i = v: the ratio is at most \
  0.1024" printed := 0.1024
constant_source hwyx.U.K5 "Hou, Wang and Yang, (4.88), p. 44: K₅ᵁ ≤ 4.47 × 0.1024, from (4.17), \
  (4.72) and (4.73); p. 63 has K₅ ≤ 4.47/(0.005 + (100/32)²)" printed := 4.47 * 0.1024
constant_source hwyx.v.K5 "Hou, Wang and Yang, (4.104), p. 46: K₅ᵛ ≤ 4.47 × 0.1024, from (4.17), \
  (4.72) and (4.73)" printed := 4.47 * 0.1024
constant_source hwyx.U.K6 "Hou, Wang and Yang, (4.74), p. 43: K₆ᵁ ≤ 0.449" printed := 0.449
constant_source hwyx.v.K6 "Hou, Wang and Yang, (4.75), p. 43: K₆ᵛ ≤ 0.445" printed := 0.445
constant_source hwyx.U.eps3 "Hou, Wang and Yang, (4.76), p. 43: ε₃ᵁ ≤ 2.8·10⁻⁷"
  printed := 2.8e-7
constant_source hwyx.U.eps4 "Hou, Wang and Yang, (4.76), p. 43: ε₄ᵁ ≤ 2.8·10⁻⁷"
  printed := 2.8e-7
constant_source hwyx.v.eps3 "Hou, Wang and Yang, (4.76), p. 43: ε₃ᵛ ≤ 2.8·10⁻⁷"
  printed := 2.8e-7
constant_source hwyx.v.eps4 "Hou, Wang and Yang, (4.76), p. 43: ε₄ᵛ ≤ 2.8·10⁻⁷"
  printed := 2.8e-7

attribute [bounds hwyx.U.tail] spectralTail_le_even
attribute [bounds hwyx.v.tail] spectralTail_le_odd
attribute [bounds hwyx.U.K5] November.evenSetting_isApproximationRate
attribute [bounds hwyx.v.K5] November.oddSetting_isApproximationRate

/-- **(4.74) for the November data**: `K₆ᵁ ≤ 0.449`. This is `November.even_capture_le`, the capture
certificate of the even sector. -/
@[bounds hwyx.U.K6] theorem U_K6_le : hwyx.U.K6.holds (449 / 1000) :=
  fun h70 h72 ↦ November.even_capture_le h70 h72

/-- **(4.75) for the November data**: `K₆ᵛ ≤ 0.445`. This is `November.odd_capture_le`, the capture
certificate of the odd sector. -/
@[bounds hwyx.v.K6] theorem v_K6_le : hwyx.v.K6.holds (445 / 1000) :=
  fun h70 h72 ↦ November.odd_capture_le h70 h72

/-- **(4.76) for the November data, `ε₃ᵁ`**: at most `2.8·10⁻⁷`. A part of
`November.gram_errors_le`, from the Gram sums and the residue sums of the stored eigenvectors, which
the kernel checks. -/
@[bounds hwyx.U.eps3] theorem U_eps3_le : hwyx.U.eps3.holds (28 / 10 ^ 8) :=
  fun h70 h72 ↦ (November.gram_errors_le h70 h72).1.1

/-- **(4.76) for the November data, `ε₄ᵁ`**: `‖I - G_E‖_F < 1` and `ε₄ᵁ ≤ 2.8·10⁻⁷`. A part of
`November.gram_errors_le`, from the Gram sums and the residue sums of the stored eigenvectors. -/
@[bounds hwyx.U.eps4] theorem U_eps4_le : hwyx.U.eps4.holds (28 / 10 ^ 8) :=
  fun h70 h72 ↦ (November.gram_errors_le h70 h72).1.2

/-- **(4.76) for the November data, `ε₃ᵛ`**: at most `2.8·10⁻⁷`. A part of
`November.gram_errors_le`, from the Gram sums and the residue sums of the stored eigenvectors, which
the kernel checks. -/
@[bounds hwyx.v.eps3] theorem v_eps3_le : hwyx.v.eps3.holds (28 / 10 ^ 8) :=
  fun h70 h72 ↦ (November.gram_errors_le h70 h72).2.1

/-- **(4.76) for the November data, `ε₄ᵛ`**: `‖I - G_E‖_F < 1` and `ε₄ᵛ ≤ 2.8·10⁻⁷`. A part of
`November.gram_errors_le`, from the Gram sums and the residue sums of the stored eigenvectors. -/
@[bounds hwyx.v.eps4] theorem v_eps4_le : hwyx.v.eps4.holds (28 / 10 ^ 8) :=
  fun h70 h72 ↦ (November.gram_errors_le h70 h72).2.2

printed_derivation hwyx.U.K5 "Hou, Wang and Yang, (4.17), p. 32: K₅ is ‖λ_max(Q)‖_∞ times the \
  tail ratio of (4.73)" (l : hwyx.lamQ) (t : hwyx.U.tail) := l * t
printed_derivation hwyx.v.K5 "Hou, Wang and Yang, (4.17), p. 32: K₅ is ‖λ_max(Q)‖_∞ times the \
  tail ratio of (4.73)" (l : hwyx.lamQ) (t : hwyx.v.tail) := l * t

/-! ## Finite-rank inverse corrections, (4.77) to (4.87), and `Θ_s` -/

register_constant hwyx.U.ThetaR "Θ_rᵁ of Lemma 3: |∑ⱼ cⱼ(f) ⟨rⱼᵁ, f⟩| ≤ Θ_r ‖f‖² for every \
  divergence-free f in L²(ℝ³) of the even axisymmetric class, with cⱼ(f) = (λ̄ⱼ)⁻¹ ⟨f, Q ψ̄ⱼ⟩_Ω \
  and rⱼᵁ the residuals of the 18 even solves (4.13)" upper
  mono (fun _ _ hv hvw f hf hd hs ↦ le_trans (hv f hf hd hs)
    (mul_le_mul_of_nonneg_right hvw (integral_nonneg fun _ ↦ sq_nonneg _)))
  := fun θ ↦ ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    IncompressibleFlow.DistributionallyDivergenceFree f → IsEvenAxisymmetric f →
      |∑ j, November.coordEven f j * ∫ x, ⟪November.residualEven j x, f x⟫| ≤
        θ * ∫ x, ‖f x‖ ^ 2

register_constant hwyx.v.ThetaR "Θ_rᵛ of Lemma 3: |∑ⱼ cⱼ(f) ⟨rⱼᵛ, f⟩| ≤ Θ_r ‖f‖² for every \
  divergence-free f in L²(ℝ³) of the odd axisymmetric class orthogonal to v̄, with rⱼᵛ the \
  residuals of the 25 odd solves" upper
  mono (fun _ _ hv hvw f hf hd hs ho ↦ le_trans (hv f hf hd hs ho)
    (mul_le_mul_of_nonneg_right hvw (integral_nonneg fun _ ↦ sq_nonneg _)))
  := fun θ ↦ ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    IncompressibleFlow.DistributionallyDivergenceFree f → IsOddAxisymmetric f →
    ∫ x, ⟪f x, November.vbar x⟫ = 0 →
      |∑ j, November.coordOdd f j * ∫ x, ⟪November.residualOdd j x, f x⟫| ≤
        θ * ∫ x, ‖f x‖ ^ 2

register_constant hwyx.U.ThetaPhi "Θ_φᵁ = ‖Gᵁ‖ of (4.21): ‖Gᵁ f‖ ≤ Θ ‖f‖ in L²(ℝ³) for every f, \
  with Θ ≥ 0, for the finite-rank map Gᵁ of the 18 even inverse fields" upper
  mono (fun _ _ hv hvw ↦ ⟨le_trans hv.1 hvw, fun f hf ↦ le_trans (hv.2 f hf)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.1 hvw 2)
      (integral_nonneg fun _ ↦ sq_nonneg _))⟩)
  := fun θ ↦ 0 ≤ θ ∧ ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    ∫ x, ‖November.GEven f x‖ ^ 2 ≤ θ ^ 2 * ∫ x, ‖f x‖ ^ 2

register_constant hwyx.U.ThetaDPhi "Θ_∇φᵁ = ‖∇Gᵁ‖ of (4.21): ‖∇(Gᵁ f)‖ ≤ Θ ‖f‖ in L²(ℝ³) for \
  every f, with Θ ≥ 0 and the Frobenius norm of the matrix" upper
  mono (fun _ _ hv hvw ↦ ⟨le_trans hv.1 hvw, fun f hf ↦ le_trans (hv.2 f hf)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.1 hvw 2)
      (integral_nonneg fun _ ↦ sq_nonneg _))⟩)
  := fun θ ↦ 0 ≤ θ ∧ ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    ∫ x, ∑ i : Fin 3, ‖fderiv ℝ (November.GEven f) x (EuclideanSpace.single i 1)‖ ^ 2 ≤
      θ ^ 2 * ∫ x, ‖f x‖ ^ 2

register_constant hwyx.v.ThetaPhi "Θ_φᵛ = ‖Gᵛ‖ of (4.21): ‖Gᵛ f‖ ≤ Θ ‖f‖ in L²(ℝ³) for every f, \
  with Θ ≥ 0, for the finite-rank map Gᵛ of the 25 odd inverse fields" upper
  mono (fun _ _ hv hvw ↦ ⟨le_trans hv.1 hvw, fun f hf ↦ le_trans (hv.2 f hf)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.1 hvw 2)
      (integral_nonneg fun _ ↦ sq_nonneg _))⟩)
  := fun θ ↦ 0 ≤ θ ∧ ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    ∫ x, ‖November.GOdd f x‖ ^ 2 ≤ θ ^ 2 * ∫ x, ‖f x‖ ^ 2

register_constant hwyx.v.ThetaDPhi "Θ_∇φᵛ = ‖∇Gᵛ‖ of (4.21): ‖∇(Gᵛ f)‖ ≤ Θ ‖f‖ in L²(ℝ³) for \
  every f, with Θ ≥ 0 and the Frobenius norm of the matrix" upper
  mono (fun _ _ hv hvw ↦ ⟨le_trans hv.1 hvw, fun f hf ↦ le_trans (hv.2 f hf)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.1 hvw 2)
      (integral_nonneg fun _ ↦ sq_nonneg _))⟩)
  := fun θ ↦ 0 ≤ θ ∧ ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    ∫ x, ∑ i : Fin 3, ‖fderiv ℝ (November.GOdd f) x (EuclideanSpace.single i 1)‖ ^ 2 ≤
      θ ^ 2 * ∫ x, ‖f x‖ ^ 2

register_constant hwyx.U.ThetaF "Θ_Fᵁ of (4.57): ‖∑ⱼ cⱼ(f) Fⱼᵁ‖ ≤ Θ ‖f‖ in L²(ℝ³) for every f, \
  with Θ ≥ 0 and Fⱼᵁ = (φⱼᵁ · ∇) v̄ + (v̄ · ∇) φⱼᵁ" upper
  mono (fun _ _ hv hvw ↦ ⟨le_trans hv.1 hvw, fun f hf ↦ le_trans (hv.2 f hf)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.1 hvw 2)
      (integral_nonneg fun _ ↦ sq_nonneg _))⟩)
  := fun θ ↦ 0 ≤ θ ∧ ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    ∫ x, ‖∑ j, November.coordEven f j • November.forcingEven j x‖ ^ 2 ≤
      θ ^ 2 * ∫ x, ‖f x‖ ^ 2

register_constant hwyx.U.ThetaQ "Θ_Qᵁ of (4.32): ∑ⱼ cⱼ(f)² ≤ Θ ‖f‖² for every f in L²(ℝ³), with \
  cⱼ(f) = (λ̄ⱼ)⁻¹ ⟨f, Q ψ̄ⱼ⟩_Ω for the 18 retained even modes" upper
  mono (fun _ _ hv hvw f hf ↦ le_trans (hv f hf)
    (mul_le_mul_of_nonneg_right hvw (integral_nonneg fun _ ↦ sq_nonneg _)))
  := fun θ ↦ ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    ∑ j, November.coordEven f j ^ 2 ≤ θ * ∫ x, ‖f x‖ ^ 2

register_constant hwyx.U.interaction "the aggregate of (4.85): (∑ᵢⱼ ‖φᵢᵁ · ∇φⱼᵁ‖²)^{1/2} in \
  L²(ℝ³), for the 18 even inverse fields" upper
  := √(∑ i, ∑ j, ∫ x, ‖fderiv ℝ (November.phiEven j) x (November.phiEven i x)‖ ^ 2)

register_constant hwyx.U.gradients "the aggregate of (4.86): (∑ⱼ ρⱼ²)^{1/2} for bounds ρⱼ of the \
  Frobenius norm of ∇φⱼᵁ off the origin, for the 18 even inverse fields" upper
  mono (fun _ _ hv hvw ↦ hv.imp fun _ h ↦ ⟨h.1, le_trans h.2 hvw⟩)
  := fun g ↦ ∃ ρ : Fin 18 → ℝ, (∀ j, ∀ x : ℝ^3, x ≠ 0 →
      √(∑ i : Fin 3, ‖fderiv ℝ (November.phiEven j) x (EuclideanSpace.single i 1)‖ ^ 2) ≤ ρ j) ∧
    √(∑ j, ρ j ^ 2) ≤ g

register_constant hwyx.v.M5 "M₅ᵛ of (4.51) at the mass weight 0.23187: |⟨g₀, f⟩| ≤ M₅ (0.23187 \
  ‖f‖² + ‖∇f‖²)^{1/2} for every divergence-free f in H¹(ℝ³)³ of the odd axisymmetric class \
  orthogonal to v̄" upper
  mono (fun _ _ hv hvw w hs hd ho ↦ le_trans (hv w hs hd ho)
    (mul_le_mul_of_nonneg_right hvw (Real.sqrt_nonneg _)))
  := fun m ↦ ∀ w : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)), w ∈ oddSectorH1 →
    Stationary.divergenceCLM w = 0 →
    ∫ x, ⟪Stationary.representative w x, November.vbar x⟫ = 0 →
      |∫ x, ⟪November.g0 x, Stationary.representative w x⟫| ≤
        m * √(23187 / 100000 * ‖Stationary.massCLM w‖ ^ 2 + ‖Stationary.gradientCLM w‖ ^ 2)

register_constant hwyx.v.ThetaS "Θ_sᵛ = 1 + ‖(Gᵛ + (Gᵛ)*)/2‖ of p. 40: |⟨Gᵛ f, f⟩| ≤ (Θ_s - 1) \
  ‖f‖² for every f in L²(ℝ³)" upper
  mono (fun _ _ hv hvw f hf ↦ le_trans (hv f hf) (mul_le_mul_of_nonneg_right
    (sub_le_sub_right hvw 1) (integral_nonneg fun _ ↦ sq_nonneg _)))
  := fun θ ↦ ∀ f : ℝ^3 → ℝ^3, MemLp f 2 volume →
    |∫ x, ⟪November.GOdd f x, f x⟫| ≤ (θ - 1) * ∫ x, ‖f x‖ ^ 2

constant_source hwyx.U.ThetaR "Hou, Wang and Yang, (4.77), p. 43: Θ_rᵁ ≤ 4.54·10⁻⁴"
  printed := 4.54e-4
constant_source hwyx.v.ThetaR "Hou, Wang and Yang, (4.78), p. 43: Θ_rᵛ ≤ 0.027" printed := 0.027
constant_source hwyx.U.ThetaPhi "Hou, Wang and Yang, (4.79), p. 43: Θ_φᵁ ≤ 4.29" printed := 4.29
constant_source hwyx.U.ThetaDPhi "Hou, Wang and Yang, (4.80), p. 43: Θ_∇φᵁ ≤ 4.8" printed := 4.8
constant_source hwyx.v.ThetaPhi "Hou, Wang and Yang, (4.81), p. 43: Θ_φᵛ ≤ 52.1" printed := 52.1
constant_source hwyx.v.ThetaDPhi "Hou, Wang and Yang, (4.82), p. 43: Θ_∇φᵛ ≤ 45.6"
  printed := 45.6
constant_source hwyx.U.ThetaF "Hou, Wang and Yang, (4.83), p. 43: Θ_Fᵁ ≤ 0.0638"
  printed := 0.0638
constant_source hwyx.U.ThetaQ "Hou, Wang and Yang, (4.84), p. 43: Θ_Qᵁ ≤ 5.25" printed := 5.25
constant_source hwyx.U.interaction "Hou, Wang and Yang, (4.85), p. 43: the aggregate is at most \
  0.68" printed := 0.68
constant_source hwyx.U.gradients "Hou, Wang and Yang, (4.86), p. 43: the aggregate is at most \
  0.37" printed := 0.37
constant_source hwyx.v.M5 "Hou, Wang and Yang, (4.87), p. 43: M₅ᵛ ≤ 15, certified at the mass \
  weight 0.23187" printed := 15
constant_source hwyx.v.ThetaS "Hou, Wang and Yang, Step 3 of Section 4.5.3, p. 46: Θ_sᵛ ≤ 33.6"
  printed := 33.6

/-- **(4.85) for the November data**: the aggregate of the 18 even inverse fields is at most
`0.68`. This is `Interaction.aggregate_le`, whose 607 row checks the kernel runs. -/
@[bounds hwyx.U.interaction] theorem U_interaction_le : hwyx.U.interaction.holds (68 / 100) :=
  Interaction.aggregate_le

/-- **(4.77) for the November data**: `Θ_rᵁ ≤ 4.54·10⁻⁴`. This is `November.even_residual_le`: the
residuals of the 18 even solves against a stored table outside the ball and by node tests
inside it, and the operator of the solves applied to the stored fields by a row program at the
1411 mesh rows, all checked by the kernel. -/
@[bounds hwyx.U.ThetaR] theorem U_ThetaR_le : hwyx.U.ThetaR.holds (454 / 10 ^ 6) :=
  November.even_residual_le

/-- **(4.78) for the November data**: `Θ_rᵛ ≤ 0.027`. This is `OddMatrix.residual_le`: the
integrals over the ball of radius `32` of the 25 raw residual columns against each other and
against the fields `qⱼᵛ` by node tests at the 2048 nodes of the rule on the ball, their norms
off the ball and the norm of the stored eigenfunction by node tests on the mesh `2008`, all
checked by the kernel. -/
@[bounds hwyx.v.ThetaR] theorem v_ThetaR_le : hwyx.v.ThetaR.holds (27 / 1000) :=
  OddMatrix.residual_le

/-- **(4.79) for the November data**: `Θ_φᵁ = ‖Gᵁ‖ ≤ 4.29`. This is
`November.even_amplification_le`, a matrix test on upper matrices of the Gram matrices of the fields
`qⱼᵁ` and `φⱼᵁ`, which the kernel runs. -/
@[bounds hwyx.U.ThetaPhi] theorem U_ThetaPhi_le : hwyx.U.ThetaPhi.holds (429 / 100) :=
  ⟨by norm_num, November.even_amplification_le⟩

/-- **(4.80) for the November data**: `Θ_∇φᵁ = ‖∇Gᵁ‖ ≤ 4.8`. This is
`November.even_grad_amplification_le`, the same matrix test with the Gram matrix of the gradients
`∇φⱼᵁ`, which the kernel runs. -/
@[bounds hwyx.U.ThetaDPhi] theorem U_ThetaDPhi_le : hwyx.U.ThetaDPhi.holds (48 / 10) :=
  ⟨by norm_num, November.even_grad_amplification_le⟩

/-- **(4.81) for the November data**: `Θ_φᵛ = ‖Gᵛ‖ ≤ 52.1`. This is `OddMatrix.amplification_le`,
the matrix test with the Gram matrices of the odd fields `qⱼᵛ` and of the 25 odd inverse fields,
which the kernel runs. -/
@[bounds hwyx.v.ThetaPhi] theorem v_ThetaPhi_le : hwyx.v.ThetaPhi.holds (521 / 10) :=
  ⟨by norm_num, OddMatrix.amplification_le⟩

/-- **(4.82) for the November data**: `Θ_∇φᵛ = ‖∇Gᵛ‖ ≤ 45.6`. This is
`OddMatrix.grad_amplification_le`: the gradient form of the 25 odd inverse fields below a stored
matrix, Young's inequality for the late projection, and a dense test on integers, which the kernel
runs. -/
@[bounds hwyx.v.ThetaDPhi] theorem v_ThetaDPhi_le : hwyx.v.ThetaDPhi.holds (456 / 10) :=
  ⟨by norm_num, OddMatrix.grad_amplification_le⟩

/-- **(4.83) for the November data**: `Θ_Fᵁ ≤ 0.0638`. This is `November.even_forcing_le`, a matrix
test on the Gram matrix of the fields `Fⱼᵁ`, whose 1,211 row checks the kernel runs, with the mass
of the stored eigenfunction from the row checks of (4.66). -/
@[bounds hwyx.U.ThetaF] theorem U_ThetaF_le : hwyx.U.ThetaF.holds (638 / 10 ^ 4) :=
  ⟨by norm_num, November.even_forcing_le⟩

/-- **(4.84) for the November data**: `Θ_Qᵁ ≤ 5.25`. This is `November.even_coefficients_le`, a
matrix test on the Gram matrix of the fields `Q ψ̄ⱼ / λ̄ⱼ`, which the kernel runs. -/
@[bounds hwyx.U.ThetaQ] theorem U_ThetaQ_le : hwyx.U.ThetaQ.holds (525 / 100) :=
  November.even_coefficients_le

/-- **(4.86) for the November data**: the aggregate of the gradients of the 18 even inverse
fields is at most `0.37`. This is `Gradient.aggregate_le`, whose node tests the kernel runs. -/
@[bounds hwyx.U.gradients] theorem U_gradients_le : hwyx.U.gradients.holds (37 / 100) :=
  Gradient.aggregate_le

/-- **(4.87) for the November data**: `M₅ᵛ ≤ 15` at the mass weight `0.23187`. This is
`OddMatrix.eigenvalue_functional_le`: the residual of the solve of the trial and the 25 pairings
of the raw residual columns with the eigenfunction, by node tests on the ball of radius `32` and
on the mesh `2008`, all checked by the kernel. -/
@[bounds hwyx.v.M5] theorem v_M5_le : hwyx.v.M5.holds 15 :=
  OddMatrix.eigenvalue_functional_le

/-- **`Θ_sᵛ ≤ 33.6` for the November data** (p. 46): `|⟨Gᵛ f, f⟩| ≤ 32.6 ‖f‖²` for every `f` in
`L²(ℝ³)`. This is `OddMatrix.thetaSBound`, a matrix test with the enclosures of the Gram
matrices `GQ`, `X` and `H` of the odd family, which the kernel runs. -/
@[bounds hwyx.v.ThetaS] theorem v_ThetaS_le : hwyx.v.ThetaS.holds (336 / 10) := fun f hf ↦
  (OddMatrix.thetaSBound f hf).trans_eq (by norm_num)

/-! ## The chosen numbers

`η₂`, `a^U`, `b^U`, `c^U`, `η_v`, `R_v`, `a^v`, `b^v` and `c^v` are chosen by the paper and are
definitions in Lean; the value in each source is the choice. `K₄` is the constant of Lemma 6,
which the level keeps as a variable with `0 ≤ K₄ ≤ 2/(3^{3/4} π)`, so it has no meaning here. -/

register_constant hwyx.eta2 "η₂ = 0.005: the weight of the energy norm ‖u‖²_{H¹(Ω),η₂} = ‖∇u‖² + \
  η₂ ‖u‖² on the ball, a chosen parameter" upper := eta2
register_constant hwyx.K4 "K₄ = 2/(3^{3/4} π): the constant of the Sobolev estimate (A.1) of \
  Lemma 6" upper
register_constant hwyx.U.a "a^U = 0.0541: the chosen mass coefficient of the profile estimate, a \
  lower bound of 1/4 - η₁ - M₂ᵁ" lower := aU
register_constant hwyx.U.b "b^U = 0.0932: the chosen gradient coefficient of the profile \
  estimate, a lower bound of 1 - M₁ᵁ" lower := bU
register_constant hwyx.U.c "c^U = 0.00037: the chosen mixed coefficient of the refined estimate \
  (4.42), an upper bound of the right side of (4.41)" upper := cU
register_constant hwyx.v.eta "η_v = 0.232: the chosen weight of the energy norm of the eigenpair \
  ball (4.60)" lower := etaV
register_constant hwyx.v.R "R_v = 0.00016: the chosen radius of the eigenpair ball (4.60)" upper
  := RV
register_constant hwyx.v.a "a^v = 0.14: the chosen mass coefficient of the eigenpair form, a \
  lower bound of the first line of (4.56)" lower := aV
register_constant hwyx.v.b "b^v = 0.0971: the chosen gradient coefficient of the eigenpair form, \
  a lower bound of 1 - M₁ᵛ - ‖∇U‖₂/(2π√3)" lower := bV
register_constant hwyx.v.c "c^v = 0.007: the chosen mixed coefficient of the eigenpair form, an \
  upper bound of the last expression of (4.56)" upper := cV

constant_source hwyx.eta2 "Hou, Wang and Yang, (4.12), p. 31, and Section 4.5.1, p. 42: the \
  paper chooses η₂ = 0.005" printed := 0.005
constant_source hwyx.K4 "Hou, Wang and Yang, Lemma 6, (A.1), p. 70: K₄ = 2/(3^{3/4} π)"
  printed := 2 / (3 ^ (3 / 4 : ℝ) * π)
constant_source hwyx.U.a "Hou, Wang and Yang, (4.90), p. 44: the paper chooses a^U = 0.0541"
  printed := 0.0541
constant_source hwyx.U.b "Hou, Wang and Yang, (4.90), p. 44: the paper chooses b^U = 0.0932"
  printed := 0.0932
constant_source hwyx.U.c "Hou, Wang and Yang, (4.94), p. 45: the paper chooses c^U = 0.00037"
  printed := 0.00037
constant_source hwyx.v.eta "Hou, Wang and Yang, (4.101), p. 46: the paper chooses η_v = 0.232"
  printed := 0.232
constant_source hwyx.v.R "Hou, Wang and Yang, (4.101), p. 46: the paper chooses R_v = 0.00016"
  printed := 0.00016
constant_source hwyx.v.a "Hou, Wang and Yang, (4.106), p. 46: the paper chooses a^v = 0.14"
  printed := 0.14
constant_source hwyx.v.b "Hou, Wang and Yang, (4.107), p. 47: the paper chooses b^v = 0.0971"
  printed := 0.0971
constant_source hwyx.v.c "Hou, Wang and Yang, (4.108), p. 47: the paper chooses c^v = 0.007"
  printed := 0.007

/-! ## Section 4.5.2: the profile, (4.88) to (4.96)

The constants of this section mean the statements of `Constants/Profile.lean`: bounds for all
inputs whose values are within the printed bounds of Section 4.5.1 (`ProfileInputs.Certified`),
with the chosen numbers at their values. -/

register_constant hwyx.U.M1 "M₁ᵁ = K₅ᵁ + K₆ᵁ/(1 - ε₄ᵁ)²: the gradient constant of Lemma 3 for U \
  ((4.20)), for all inputs within the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1 for the profile, (4.72) \
    to (4.74), (4.76), (4.77), (4.79), (4.80) and (4.84) to (4.86), all of which Lean proves"
  mono (fun _ _ hv hvw s h ↦ le_trans (hv s h) hvw)
  := fun m ↦ ∀ s : ProfileInputs, s.Certified → s.M1 ≤ m

register_constant hwyx.U.M2 "M₂ᵁ = η₂ M₁ᵁ + ε₃ᵁ ‖λ_max(Q)‖_∞ + Θ_rᵁ: the mass constant of Lemma 3 \
  for U ((4.20)), for all inputs within the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1 for the profile, (4.72) \
    to (4.74), (4.76), (4.77), (4.79), (4.80) and (4.84) to (4.86), all of which Lean proves"
  mono (fun _ _ hv hvw s h ↦ le_trans (hv s h) hvw)
  := fun m ↦ ∀ s : ProfileInputs, s.Certified → s.M2 ≤ m

register_constant hwyx.U.M3 "M₃ᵁ = √Θ_Qᵁ G + Θ_Qᵁ I: the constant of the nonlinear term of the \
  profile map ((4.33)), with the aggregates G of (4.86) and I of (4.85), for all inputs within \
  the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1 for the profile, (4.72) \
    to (4.74), (4.76), (4.77), (4.79), (4.80) and (4.84) to (4.86), all of which Lean proves"
  mono (fun _ _ hv hvw s h ↦ le_trans (hv s h) hvw)
  := fun m ↦ ∀ s : ProfileInputs, s.Certified → s.M3 ≤ m

register_constant hwyx.U.M4 "M₄ᵁ = (a^U)² - 4 M₃ᵁ ε_U: the discriminant of Assumption 6 ((4.34)) \
  at the chosen a^U and ε_U, for all inputs within the bounds of Section 4.5.1" lower
  assuming "the November data are within the bounds of Section 4.5.1 for the profile, (4.72) \
    to (4.74), (4.76), (4.77), (4.79), (4.80) and (4.84) to (4.86), all of which Lean proves"
  mono (fun _ _ hv hwv s h ↦ le_trans hwv (hv s h))
  := fun v ↦ ∀ s : ProfileInputs, s.Certified → v ≤ s.M4

register_constant hwyx.U.R "R_U = 2 √η_U ε_U/(a^U + √M₄ᵁ): the radius of the profile ball \
  ((4.35)) at the chosen a^U, b^U and ε_U, for all inputs within the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1 for the profile, (4.72) \
    to (4.74), (4.76), (4.77), (4.79), (4.80) and (4.84) to (4.86), all of which Lean proves"
  mono (fun _ _ hv hvw s h ↦ le_trans (hv s h) hvw)
  := fun r ↦ ∀ s : ProfileInputs, s.Certified → s.R ≤ r

register_constant hwyx.U.cLower "the right side of (4.41) for the profile, which c^U has to \
  dominate, for every constant 0 ≤ K₄ ≤ 2/(3^{3/4} π) of Lemma 6 and all inputs within the bounds \
  of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1 for the profile, (4.72) \
    to (4.74), (4.76), (4.77), (4.79), (4.80) and (4.84) to (4.86), all of which Lean proves"
  mono (fun _ _ hv hvw s h K₄ h0 h1 ↦ le_trans (hv s h K₄ h0 h1) hvw)
  := fun c ↦ ∀ s : ProfileInputs, s.Certified → ∀ K₄ : ℝ, 0 ≤ K₄ →
    K₄ ≤ 2 / (3 ^ (3 / 4 : ℝ) * π) → cLower K₄ s.R etaU s.Θφ s.Θdφ ≤ c

register_constant hwyx.U.discriminant "4 a^U b^U - (c^U)²: the discriminant of the refined \
  estimate (4.42) at the chosen coefficients" lower := 4 * aU * bU - cU ^ 2

register_constant hwyx.U.norm "J(a^U, b^U, c^U, ε_U; 1 + Θ_φᵁ, 0): the bound of ‖U‖₂ from (4.43) \
  and (4.44), for all inputs within the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1 for the profile, (4.72) \
    to (4.74), (4.76), (4.77), (4.79), (4.80) and (4.84) to (4.86), all of which Lean proves"
  mono (fun _ _ hv hvw s h ↦ le_trans (hv s h) hvw)
  := fun v ↦ ∀ s : ProfileInputs, s.Certified → JU (1 + s.Θφ) 0 ≤ v

register_constant hwyx.U.grad "J(a^U, b^U, c^U, ε_U; Θ_∇φᵁ, 1): the bound of ‖∇U‖₂ from (4.43) \
  and (4.44), for all inputs within the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1 for the profile, (4.72) \
    to (4.74), (4.76), (4.77), (4.79), (4.80) and (4.84) to (4.86), all of which Lean proves"
  mono (fun _ _ hv hvw s h ↦ le_trans (hv s h) hvw)
  := fun v ↦ ∀ s : ProfileInputs, s.Certified → JU s.Θdφ 1 ≤ v

constant_source hwyx.U.M1 "Hou, Wang and Yang, (4.88), p. 44: M₁ᵁ < 0.9068" printed := 0.9068
constant_source hwyx.U.M2 "Hou, Wang and Yang, (4.89), p. 44: M₂ᵁ < 0.005" printed := 0.005
constant_source hwyx.U.M3 "Hou, Wang and Yang, (4.91), p. 44: M₃ᵁ < 4.42" printed := 4.42
constant_source hwyx.U.M4 "Hou, Wang and Yang, (4.92), p. 44: M₄ᵁ > 0.00283" printed := 0.00283
constant_source hwyx.U.R "Hou, Wang and Yang, (4.93), p. 44: R_U < 7.06·10⁻⁵" printed := 7.06e-5
constant_source hwyx.U.cLower "Hou, Wang and Yang, (4.94), p. 45: the right side of (4.41) is \
  below 0.00037" printed := 0.00037
constant_source hwyx.U.discriminant "Hou, Wang and Yang, Step 4 of Section 4.5.2, p. 45: \
  4 a^U b^U - (c^U)² > 0.0201" printed := 0.0201
constant_source hwyx.U.norm "Hou, Wang and Yang, (4.95), p. 45: ‖U‖₂ < 0.000487"
  printed := 0.000487
constant_source hwyx.U.grad "Hou, Wang and Yang, (4.96), p. 45: ‖∇U‖₂ < 0.000445"
  printed := 0.000445

/-- **(4.88)**: `M₁ᵁ ≤ 0.9068` for all inputs within the bounds (`profile_M1_lt`). -/
@[bounds hwyx.U.M1] theorem U_M1_le : hwyx.U.M1.holds (9068 / 10000) :=
  fun _ h ↦ (profile_M1_lt h).le

/-- The first step of (4.88), without the rounding:
`M₁ᵁ ≤ 4.47 · 0.1024 + 0.449 / (1 - 2.8·10⁻⁷)²` for all inputs within the bounds
(`FamilyInputs.Certified.M1_le`). The web takes this value, so that `b^U ≤ 1 - M₁ᵁ` has room. -/
@[bounds hwyx.U.M1] theorem U_M1_le_unrounded :
    hwyx.U.M1.holds (447 / 100 * (1024 / 10000) + 449 / 1000 / (1 - 28 / 10 ^ 8) ^ 2) :=
  fun _ h ↦ h.M1_le (by interval)

/-- **(4.89)**: `M₂ᵁ ≤ 0.005` for all inputs within the bounds (`profile_M2_lt`). -/
@[bounds hwyx.U.M2] theorem U_M2_le : hwyx.U.M2.holds (5 / 1000) :=
  fun _ h ↦ (profile_M2_lt h).le

/-- **`M₂ᵁ` from `M₁ᵁ`**, for all values: if `M₁ ≤ m` for all inputs within the bounds, then
`M₂ ≤ 0.005 m + 2.8·10⁻⁷ · 4.47 + 0.000454` for all such inputs. This is the first step of (4.89),
`FamilyInputs.Certified.M2_le`. -/
@[derives hwyx.U.M2] theorem U_M2_of_M1 (m : ℝ) (hm : hwyx.U.M1.holds m) :
    hwyx.U.M2.holds (5 / 1000 * m + 28 / 10 ^ 8 * (447 / 100) + 454 / 10 ^ 6) :=
  fun s h ↦ h.M2_le (hm s h)

/-- **(4.91)**: `M₃ᵁ ≤ 4.42` for all inputs within the bounds (`profile_M3_lt`). -/
@[bounds hwyx.U.M3] theorem U_M3_le : hwyx.U.M3.holds (442 / 100) :=
  fun _ h ↦ (profile_M3_lt h).le

/-- **(4.92)**: `M₄ᵁ ≥ 0.00283` for all inputs within the bounds (`profile_M4_gt`). -/
@[bounds hwyx.U.M4] theorem U_M4_ge : hwyx.U.M4.holds (283 / 10 ^ 5) :=
  fun _ h ↦ (profile_M4_gt h).le

/-- **`M₄ᵁ` from `M₃ᵁ`**, for all values: if `M₃ ≤ m` for all inputs within the bounds, then
`M₄ ≥ 0.0541² - 4 m · 4.97·10⁻⁶` for all such inputs. This is the first step of (4.92). -/
@[derives hwyx.U.M4] theorem U_M4_of_M3 (m : ℝ) (hm : hwyx.U.M3.holds m) :
    hwyx.U.M4.holds ((541 / 10000) ^ 2 - 4 * m * (497 / 10 ^ 8)) := fun s h ↦ by
  have h1 := hm s h
  rw [ProfileInputs.M4, Exact.M4, aU, epsU]
  linarith

/-- **(4.93)**: `R_U ≤ 7.06·10⁻⁵` for all inputs within the bounds (`profile_R_lt`). -/
@[bounds hwyx.U.R] theorem U_R_le : hwyx.U.R.holds (706 / 10 ^ 7) :=
  fun _ h ↦ (profile_R_lt h).le

/-- **`R_U` from `M₄ᵁ`**, for all values: if `M₄ ≥ m` for all inputs within the bounds, then
`R_U ≤ 2 √(0.0541/0.0932) · 4.97·10⁻⁶ / (0.0541 + √m)` for all such inputs. This is the first
step of (4.93), `RU_le`. -/
@[derives hwyx.U.R] theorem U_R_of_M4 (m : ℝ) (hm : hwyx.U.M4.holds m) :
    hwyx.U.R.holds
      (2 * √(541 / 10000 / (932 / 10000)) * (497 / 10 ^ 8) / (541 / 10000 + √m)) :=
  fun s h ↦ (RU_le (by rw [aU]; interval) (by rw [epsU]; interval) (hm s h)).trans_eq
    (by rw [aU, bU, epsU])

/-- **(4.94)**: the right side of (4.41) is at most `c^U = 0.00037`, for every constant `K₄` of
Lemma 6 with `0 ≤ K₄ ≤ 2/(3^{3/4} π)` and all inputs within the bounds (`cLower_lt_cU`). -/
@[bounds hwyx.U.cLower] theorem U_cLower_le : hwyx.U.cLower.holds (37 / 100000) :=
  fun _ h _ h0 h1 ↦ le_of_le_of_eq (cLower_lt_cU h h0 h1).le (by rw [cU])

/-- **The discriminant of the refined estimate** (p. 45): `4 a^U b^U - (c^U)² ≥ 0.0201`
(`discriminant_gt`). -/
@[bounds hwyx.U.discriminant] theorem U_discriminant_ge :
    hwyx.U.discriminant.holds (201 / 10 ^ 4) :=
  discriminant_gt.le

/-- **(4.95)**: `J(a^U, b^U, c^U, ε_U; 1 + Θ_φᵁ, 0) ≤ 0.000487` for all inputs within the bounds
(`JU_correction_lt`). -/
@[bounds hwyx.U.norm] theorem U_norm_le : hwyx.U.norm.holds (487 / 10 ^ 6) :=
  fun _ h ↦ (JU_correction_lt h).le

/-- **(4.96)**: `J(a^U, b^U, c^U, ε_U; Θ_∇φᵁ, 1) ≤ 0.000445` for all inputs within the bounds
(`JU_correction_grad_lt`). -/
@[bounds hwyx.U.grad] theorem U_grad_le : hwyx.U.grad.holds (445 / 10 ^ 6) :=
  fun _ h ↦ (JU_correction_grad_lt h).le

/-! ### The conditions of the profile -/

register_condition hwyx.U.choice.a "the choice a^U = 0.0541 is admissible in Assumption 6: \
  a^U ≤ 1/4 - η₁ - M₂ᵁ, for all inputs within the bounds of Section 4.5.1"
  assuming "the November data are within the bounds of Section 4.5.1 for the profile, (4.72) \
    to (4.74), (4.76), (4.77), (4.79), (4.80) and (4.84) to (4.86), all of which Lean proves"
  := ∀ s : ProfileInputs, s.Certified → aU ≤ 1 / 4 - eta1 - s.M2

register_condition hwyx.U.choice.b "the choice b^U = 0.0932 is admissible in Assumption 6: \
  b^U ≤ 1 - M₁ᵁ, for all inputs within the bounds of Section 4.5.1"
  assuming "the November data are within the bounds of Section 4.5.1 for the profile, (4.72) \
    to (4.74), (4.76), (4.77), (4.79), (4.80) and (4.84) to (4.86), all of which Lean proves"
  := ∀ s : ProfileInputs, s.Certified → bU ≤ 1 - s.M1

register_condition hwyx.U.choice.c "the choice c^U = 0.00037 is admissible in (4.41): it is at \
  least the right side of (4.41), for every constant 0 ≤ K₄ ≤ 2/(3^{3/4} π) of Lemma 6 and all \
  inputs within the bounds of Section 4.5.1"
  assuming "the November data are within the bounds of Section 4.5.1 for the profile, (4.72) \
    to (4.74), (4.76), (4.77), (4.79), (4.80) and (4.84) to (4.86), all of which Lean proves"
  := ∀ s : ProfileInputs, s.Certified → ∀ K₄ : ℝ, 0 ≤ K₄ →
    K₄ ≤ 2 / (3 ^ (3 / 4 : ℝ) * π) → cLower K₄ s.R etaU s.Θφ s.Θdφ ≤ cU

register_condition hwyx.U.assumption6 "Assumption 6 holds at the chosen a^U, b^U and ε_U: the \
  two coefficients are admissible and M₄ᵁ > 0 ((4.34)), for all inputs within the bounds of \
  Section 4.5.1"
  assuming "the November data are within the bounds of Section 4.5.1 for the profile, (4.72) \
    to (4.74), (4.76), (4.77), (4.79), (4.80) and (4.84) to (4.86), all of which Lean proves"
  := ∀ s : ProfileInputs, s.Certified → ProfileBoundedMapping eta1 s.M1 s.M2 s.M3 epsU aU bU

register_condition hwyx.U.invariance "the profile ball is invariant at the rounded radius \
  R = 7.06·10⁻⁵: ε_U + (M₃ᵁ/η_U) R² < b^U √η_U R with η_U = a^U/b^U, for all inputs within the \
  bounds of Section 4.5.1"
  assuming "the November data are within the bounds of Section 4.5.1 for the profile, (4.72) \
    to (4.74), (4.76), (4.77), (4.79), (4.80) and (4.84) to (4.86), all of which Lean proves"
  := ∀ s : ProfileInputs, s.Certified →
    epsU + s.M3 / etaU * (706 / 10 ^ 7) ^ 2 < bU * √etaU * (706 / 10 ^ 7)

register_condition hwyx.U.elliptic "the refined estimate (4.42) is an elliptic constraint on \
  the two norms: 4 a^U b^U - (c^U)² > 0" := 0 < 4 * aU * bU - cU ^ 2

/-- **The choice of `a^U`** ((4.90), p. 44): if `M₂ ≤ m` for all inputs within the bounds and
`0.0541 ≤ 1/4 - 0.1909 - m`, then `a^U ≤ 1/4 - η₁ - M₂` for all such inputs. -/
@[closes hwyx.U.choice.a] theorem U_choice_a (m : ℝ) (hm : hwyx.U.M2.holds m)
    (h : 541 / 10000 ≤ 1 / 4 - 1909 / 10000 - m) : hwyx.U.choice.a.holds := fun s hs ↦ by
  have h1 := hm s hs
  rw [aU, eta1]
  linarith

/-- **The choice of `b^U`** ((4.90), p. 44): if `M₁ ≤ m` for all inputs within the bounds and
`0.0932 ≤ 1 - m`, then `b^U ≤ 1 - M₁` for all such inputs. -/
@[closes hwyx.U.choice.b] theorem U_choice_b (m : ℝ) (hm : hwyx.U.M1.holds m)
    (h : 932 / 10000 ≤ 1 - m) : hwyx.U.choice.b.holds := fun s hs ↦ by
  have h1 := hm s hs
  rw [bU]
  linarith

/-- **The choice of `c^U`** ((4.94), p. 45): if the right side of (4.41) is at most `c` for all
inputs within the bounds and `c ≤ 0.00037`, then it is at most `c^U`. -/
@[closes hwyx.U.choice.c] theorem U_choice_c (c : ℝ) (hc : hwyx.U.cLower.holds c)
    (h : c ≤ 37 / 100000) : hwyx.U.choice.c.holds := fun s hs K₄ h0 h1 ↦
  le_trans (hc s hs K₄ h0 h1) (le_of_le_of_eq h (by rw [cU]))

/-- **Assumption 6** (p. 44, "Assumption 6 therefore holds"): if `M₁ ≤ m₁`, `M₂ ≤ m₂` and
`M₄ ≥ m₄` for all inputs within the bounds, the two choices of (4.90) are admissible at `m₁` and
`m₂`, and `m₄ > 0`, then Assumption 6 holds for all such inputs. The last hypothesis is (4.92),
and its margin is the lower bound of `M₄`. -/
@[closes hwyx.U.assumption6] theorem U_boundedMapping (m₁ m₂ m₄ : ℝ) (h₁ : hwyx.U.M1.holds m₁)
    (h₂ : hwyx.U.M2.holds m₂) (h₄ : hwyx.U.M4.holds m₄)
    (ha : 541 / 10000 ≤ 1 / 4 - 1909 / 10000 - m₂) (hb : 932 / 10000 ≤ 1 - m₁) (hM : 0 < m₄) :
    hwyx.U.assumption6.holds := fun s hs ↦
  { a_pos := by rw [aU]; interval
    b_pos := by rw [bU]; interval
    a_le := U_choice_a m₂ h₂ ha s hs
    b_le := U_choice_b m₁ h₁ hb s hs
    M4_pos := lt_of_lt_of_le hM (h₄ s hs) }

/-- **The invariance of the profile ball at the rounded radius** (p. 44): if `M₃ ≤ m` for all
inputs within the bounds and the invariance inequality holds at `m` and `R = 7.06·10⁻⁵`, then it
holds for all such inputs. At `m = 4.42` the margin is the `5.2·10⁻⁹` of the paper
(`invariance_slack`). The exact radius `R_U` is the smaller root of the quadratic, where the
inequality is an equality (`RU_root`, `RU_le_of_invariant`). -/
@[closes hwyx.U.invariance] theorem U_invariance (m : ℝ) (hm : hwyx.U.M3.holds m)
    (h : 497 / 10 ^ 8 + m / (541 / 10000 / (932 / 10000)) * (706 / 10 ^ 7) ^ 2 <
      932 / 10000 * √(541 / 10000 / (932 / 10000)) * (706 / 10 ^ 7)) :
    hwyx.U.invariance.holds := fun s hs ↦ by
  have h1 : s.M3 / etaU * (706 / 10 ^ 7) ^ 2 ≤ m / etaU * (706 / 10 ^ 7) ^ 2 := by
    have : (0 : ℝ) ≤ etaU := by rw [etaU, aU, bU]; interval
    have := hm s hs
    gcongr
  have h2 : epsU + m / etaU * (706 / 10 ^ 7) ^ 2 < bU * √etaU * (706 / 10 ^ 7) := by
    rw [etaU, aU, bU, epsU]
    exact h
  linarith

/-- **The ellipticity of (4.42)** (p. 45): a positive lower bound of `4 a^U b^U - (c^U)²`. -/
@[closes hwyx.U.elliptic] theorem U_elliptic (d : ℝ) (hd : hwyx.U.discriminant.holds d)
    (h : 0 < d) : hwyx.U.elliptic.holds :=
  lt_of_lt_of_le h hd

/-! ### The formulas of the profile

The theorems of `Constants/Profile.lean` bind a record `s : ProfileInputs`. The tags `derives`
and `closes` read real binders and hypotheses only, so these theorems are not links of the web.
The dependence of the numbers above on the inputs of Section 4.5.1 and on the chosen numbers is
recorded with the formulas that the paper prints. The level proves each formula monotone in its
inputs and proves its display for all inputs within the printed bounds; the citations name both.
The values of these relations are never certified. -/

printed_derivation hwyx.U.M1 "Hou, Wang and Yang, (4.20), p. 33: M₁ = K₅ + K₆/(1 - ε₄)²; in Lean \
  the formula M1, monotone by M1_le_M1; the display (4.88) is profile_M1_lt"
  (k : hwyx.U.K5) (x : hwyx.U.K6) (e : hwyx.U.eps4) := k + x / (1 - e) ^ 2

printed_derivation hwyx.U.M2 "Hou, Wang and Yang, (4.20), p. 33: M₂ = η₂ M₁ + ε₃ ‖λ_max(Q)‖_∞ + \
  Θ_r; in Lean the formula M2, monotone by M2_le_M2; the display (4.89) is profile_M2_lt"
  (η : hwyx.eta2) (m : hwyx.U.M1) (e : hwyx.U.eps3) (l : hwyx.lamQ) (θ : hwyx.U.ThetaR) :=
  η * m + e * l + θ

printed_derivation hwyx.U.M3 "Hou, Wang and Yang, (4.33), p. 35: M₃ = √Θ_Q G + Θ_Q I; in Lean the \
  formula M3, monotone by M3_le_M3; the display (4.91) is profile_M3_lt"
  (θ : hwyx.U.ThetaQ) (g : hwyx.U.gradients) (i : hwyx.U.interaction) := √θ * g + θ * i

printed_derivation hwyx.U.M4 "Hou, Wang and Yang, (4.34), p. 35: M₄ = a² - 4 M₃ ε_U; in Lean the \
  formula M4; the display (4.92) is profile_M4_gt"
  (a : hwyx.U.a) (m : hwyx.U.M3) (ε : hwyx.epsU) := a ^ 2 - 4 * m * ε

printed_derivation hwyx.U.R "Hou, Wang and Yang, (4.35), p. 36: R_U = 2 √η_U ε_U/(a + √M₄) with \
  η_U = a/b; in Lean the formula RU, with RU_le; the display (4.93) is profile_R_lt"
  (a : hwyx.U.a) (b : hwyx.U.b) (ε : hwyx.epsU) (m : hwyx.U.M4) := 2 * √(a / b) * ε / (a + √m)

printed_derivation hwyx.U.cLower "Hou, Wang and Yang, (4.41), p. 37, with K₄ of (A.1) and \
  η_U = a/b; in Lean the formula cLower, monotone by cLower_le_cLower; the display (4.94) is \
  cLower_lt_cU" (k : hwyx.K4) (r : hwyx.U.R) (a : hwyx.U.a) (b : hwyx.U.b) (θ : hwyx.U.ThetaPhi)
  (d : hwyx.U.ThetaDPhi) :=
  k * r / √(3 * (a / b)) * (√θ * d ^ (3 / 2 : ℝ) + (a / b) ^ (1 / 4 : ℝ) / √2 * d)

printed_derivation hwyx.U.discriminant "Hou, Wang and Yang, Step 4 of Section 4.5.2, p. 45: \
  4 a^U b^U - (c^U)²" (a : hwyx.U.a) (b : hwyx.U.b) (c : hwyx.U.c) := 4 * a * b - c ^ 2

printed_derivation hwyx.U.norm "Hou, Wang and Yang, (4.43) and (4.44), p. 37: ‖U‖₂ ≤ J(a, b, c, \
  ε_U; 1 + Θ_φ, 0); in Lean the formula J, monotone by J_le_J; the display (4.95) is \
  JU_correction_lt"
  (a : hwyx.U.a) (b : hwyx.U.b) (c : hwyx.U.c) (ε : hwyx.epsU) (θ : hwyx.U.ThetaPhi) :=
  2 * ε / (4 * a * b - c ^ 2) * (b * (1 + θ) + √(b * (b * (1 + θ) ^ 2)))

printed_derivation hwyx.U.grad "Hou, Wang and Yang, (4.43) and (4.44), p. 37: ‖∇U‖₂ ≤ J(a, b, c, \
  ε_U; Θ_∇φ, 1); in Lean the formula J, monotone by J_le_J; the display (4.96) is \
  JU_correction_grad_lt"
  (a : hwyx.U.a) (b : hwyx.U.b) (c : hwyx.U.c) (ε : hwyx.epsU) (d : hwyx.U.ThetaDPhi) :=
  2 * ε / (4 * a * b - c ^ 2) * (b * d + c / 2 + √(b * (b * d ^ 2 + c * d + a)))

printed_condition hwyx.U.choice.a "Hou, Wang and Yang, Assumption 6, p. 35, and (4.90), p. 44: \
  a^U ≤ 1/4 - η₁ - M₂ᵁ; in Lean aU_le_and_bU_le" (a : hwyx.U.a) (η : hwyx.eta1) (m : hwyx.U.M2) :
  a ≤ 1 / 4 - η - m

printed_condition hwyx.U.choice.b "Hou, Wang and Yang, Assumption 6, p. 35, and (4.90), p. 44: \
  b^U ≤ 1 - M₁ᵁ; in Lean aU_le_and_bU_le" (b : hwyx.U.b) (m : hwyx.U.M1) : b ≤ 1 - m

printed_condition hwyx.U.choice.c "Hou, Wang and Yang, (4.41), p. 37, and (4.94), p. 45: c^U is \
  at least the right side of (4.41); in Lean \
  cLower_lt_cU" (c : hwyx.U.c) (x : hwyx.U.cLower) : x ≤ c

/-! ## Section 4.5.3: the eigenpair, (4.97) to (4.110) and (4.64)

The constants of this section mean the statements of `Constants/Eigenpair.lean`. A quantity of
the analysis (`‖∇U‖₂`, `λ_con`, `λ_lin`, `ε₅`, `ε̂`, `ã`) is a real variable there, below the
printed number of the display that produces it, and so it is in the meanings here. -/

register_constant hwyx.v.p "p = ‖∇v̄‖_∞ + Θ_Fᵁ: the coefficient of ‖U₁‖₂ in the forcing bound \
  (4.58), for all inputs within the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  mono (fun _ _ hv hvw t ht ↦ le_trans (hv t ht) hvw)
  := fun v ↦ ∀ t : EigenpairInputs, t.Certified → t.dvSup + t.ΘF ≤ v

register_constant hwyx.v.Jforcing "J(a^U, b^U, c^U, ε_U; p, q) with p = ‖∇v̄‖_∞ + Θ_Fᵁ and \
  q = ‖v̄‖_∞: the joint bound (4.43) of the profile correction in the forcing (4.58), for all \
  inputs within the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  mono (fun _ _ hv hvw t ht ↦ le_trans (hv t ht) hvw)
  := fun v ↦ ∀ t : EigenpairInputs, t.Certified → JU (t.dvSup + t.ΘF) t.vSup ≤ v

register_constant hwyx.v.epsHat "ε̂ = ε_v + J(a^U, b^U, c^U, ε_U; p, q): the bound (4.58) of the \
  forcing of the eigenpair problem at the exact profile, for all inputs within the bounds of \
  Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  mono (fun _ _ hv hvw t ht ↦ le_trans (hv t ht) hvw)
  := fun v ↦ ∀ t : EigenpairInputs, t.Certified → t.epsHat ≤ v

register_constant hwyx.v.lcon "a bound of |λ_con| whenever |λ_con| ≤ ‖v̄‖_∞ ‖∇U‖₂ ((4.54)) and \
  ‖∇U‖₂ < 0.000445 ((4.96)), for all inputs within the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  mono (fun _ _ hv hvw t ht lcon g h54 hg ↦ le_trans (hv t ht lcon g h54 hg) hvw)
  := fun v ↦ ∀ t : EigenpairInputs, t.Certified → ∀ lcon g : ℝ, |lcon| ≤ t.vSup * g →
    g < 445 / 10 ^ 6 → |lcon| ≤ v

register_constant hwyx.v.pFeedback "(1 + Θ_φᵛ)(‖∇v̄‖_∞ (1 + Θ_φᵁ) + ‖v̄‖_∞ Θ_∇φᵁ): the coefficient \
  of ‖U₁‖₂ in the bound of ε₅ from (4.52) and (4.44), for all inputs within the bounds of Section \
  4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  mono (fun _ _ hv hvw s t hs ht ↦ le_trans (hv s t hs ht) hvw)
  := fun v ↦ ∀ (s : ProfileInputs) (t : EigenpairInputs), s.Certified → t.Certified →
    t.pFeedback s ≤ v

register_constant hwyx.v.qFeedback "(1 + Θ_φᵛ) ‖v̄‖_∞: the coefficient of ‖∇U₁‖₂ in the bound of \
  ε₅ from (4.52) and (4.44), for all inputs within the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  mono (fun _ _ hv hvw t ht ↦ le_trans (hv t ht) hvw)
  := fun v ↦ ∀ t : EigenpairInputs, t.Certified → t.qFeedback ≤ v

register_constant hwyx.v.eps5 "J(a^U, b^U, c^U, ε_U; p, q) at the two coefficients of the \
  feedback: the bound (4.100) of ε₅ᵛ, for all inputs within the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  mono (fun _ _ hv hvw s t hs ht ↦ le_trans (hv s t hs ht) hvw)
  := fun v ↦ ∀ (s : ProfileInputs) (t : EigenpairInputs), s.Certified → t.Certified →
    JU (t.pFeedback s) t.qFeedback ≤ v

register_constant hwyx.v.llin "(M₅ᵛ + ε₅/√η_v) R_v: the bound (4.61) of |λ_lin| on the eigenpair \
  ball, whenever ε₅ < 0.00188 ((4.100)), for all inputs within the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  mono (fun _ _ hv hvw t ht e he ↦ le_trans (hv t ht e he) hvw)
  := fun v ↦ ∀ t : EigenpairInputs, t.Certified → ∀ ε₅ : ℝ, ε₅ < 188 / 10 ^ 5 →
    (t.M₅ + ε₅ / √etaV) * RV ≤ v

register_constant hwyx.v.lambda "a bound of |λ| = |λ_con + λ_lin| ((4.103)), whenever \
  |λ_con| < 0.0000142 and |λ_lin| < 0.00241" upper
  mono (fun _ _ hv hvw a b ha hb ↦ le_trans (hv a b ha hb) hvw)
  := fun v ↦ ∀ lcon llin : ℝ, |lcon| < 142 / 10 ^ 7 → |llin| < 241 / 10 ^ 5 →
    |lcon + llin| ≤ v

register_constant hwyx.v.M1 "M₁ᵛ = K₅ᵛ + K₆ᵛ/(1 - ε₄ᵛ)²: the gradient constant of Lemma 3 for v \
  ((4.20)), for all inputs within the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  mono (fun _ _ hv hvw t ht ↦ le_trans (hv t ht) hvw)
  := fun m ↦ ∀ t : EigenpairInputs, t.Certified → t.M1 ≤ m

register_constant hwyx.v.M2 "M₂ᵛ = η₂ M₁ᵛ + ε₃ᵛ ‖λ_max(Q)‖_∞ + Θ_rᵛ: the mass constant of Lemma 3 \
  for v ((4.20)), for all inputs within the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  mono (fun _ _ hv hvw t ht ↦ le_trans (hv t ht) hvw)
  := fun m ↦ ∀ t : EigenpairInputs, t.Certified → t.M2 ≤ m

register_constant hwyx.v.aTilde "ã = a^v - Θ_sᵛ (M₅ᵛ + ε₅/√η_v) R_v of Assumption 7: the mass \
  coefficient after the linear feedback, whenever ε₅ < 0.00188, for all inputs within the bounds \
  of Section 4.5.1" lower
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  mono (fun _ _ hv hwv t ht e he ↦ le_trans hwv (hv t ht e he))
  := fun v ↦ ∀ t : EigenpairInputs, t.Certified → ∀ ε₅ : ℝ, ε₅ < 188 / 10 ^ 5 →
    v ≤ aTilde aV t.Θs t.M₅ ε₅ etaV RV

register_constant hwyx.v.cLower "the last expression of (4.56), (2 K₄/√3) ‖∇U‖₂ √(Θ_φᵛ Θ_∇φᵛ), \
  which c^v has to dominate, whenever ‖∇U‖₂ < 0.000445, for every constant 0 ≤ K₄ ≤ 2/(3^{3/4} π) \
  of Lemma 6 and all inputs within the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  mono (fun _ _ hv hvw t ht K₄ g h0 h1 hg0 hg ↦ le_trans (hv t ht K₄ g h0 h1 hg0 hg) hvw)
  := fun c ↦ ∀ t : EigenpairInputs, t.Certified → ∀ K₄ g : ℝ, 0 ≤ K₄ →
    K₄ ≤ 2 / (3 ^ (3 / 4 : ℝ) * π) → 0 ≤ g → g < 445 / 10 ^ 6 →
      2 / √3 * K₄ * g * √(t.Θφ * t.Θdφ) ≤ c

register_constant hwyx.v.factor1 "ã - η_v b^v: the first factor of (4.59), whenever ã > 0.059 \
  ((4.106))" lower
  mono (fun _ _ hv hwv a ha ↦ le_trans hwv (hv a ha))
  := fun v ↦ ∀ a : ℝ, 59 / 1000 < a → v ≤ a - etaV * bV

register_constant hwyx.v.factor2 "b^v - c^v/(2 √η_v): the second factor of (4.59), at the chosen \
  numbers" lower := bV - cV / (2 * √etaV)

register_constant hwyx.v.capacity "2 R_v ((ã - η_v b^v)(b^v - c^v/(2 √η_v)))^{1/2}: the capacity \
  of the eigenpair ball in (4.110), whenever ã > 0.059" lower
  mono (fun _ _ hv hwv a ha ↦ le_trans hwv (hv a ha))
  := fun v ↦ ∀ a : ℝ, 59 / 1000 < a →
    v ≤ 2 * RV * √((a - etaV * bV) * (bV - cV / (2 * √etaV)))

register_constant hwyx.v.output "ε̂/(2 ((ã - η_v b^v)(b^v - c^v/(2 √η_v)))^{1/2}): the bound of \
  the output of the eigenpair map in the energy norm, whenever ã > 0.059 and ε̂ < 1.49·10⁻⁵" upper
  mono (fun _ _ hv hvw a e ha he ↦ le_trans (hv a e ha he) hvw)
  := fun v ↦ ∀ a εh : ℝ, 59 / 1000 < a → εh < 149 / 10 ^ 7 →
    εh / (2 * √((a - etaV * bV) * (bV - cV / (2 * √etaV)))) ≤ v

register_constant hwyx.eigenvalue "λ̃ = λ̄ + λ: a bound of the exact eigenvalue ((4.64)), \
  whenever |λ| < 0.00243 ((4.103)), for all inputs within the bounds of Section 4.5.1" upper
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  mono (fun _ _ hv hvw t ht l hl ↦ le_trans (hv t ht l hl) hvw)
  := fun v ↦ ∀ t : EigenpairInputs, t.Certified → ∀ l : ℝ, |l| < 243 / 10 ^ 5 → t.lam + l ≤ v

constant_source hwyx.v.p "Hou, Wang and Yang, (4.97), p. 45: ‖∇v̄‖_∞ + Θ_Fᵁ ≤ 0.107 =: p"
  printed := 0.107
constant_source hwyx.v.Jforcing "Hou, Wang and Yang, Step 1 of Section 4.5.3, p. 45: \
  J(a^U, b^U, c^U, ε_U; p, q) < 10⁻⁵" printed := 1e-5
constant_source hwyx.v.epsHat "Hou, Wang and Yang, (4.98), p. 45: ε̂ < 1.49·10⁻⁵"
  printed := 1.49e-5
constant_source hwyx.v.lcon "Hou, Wang and Yang, (4.99), p. 46: |λ_con| < 0.0000142"
  printed := 0.0000142
constant_source hwyx.v.pFeedback "Hou, Wang and Yang, Step 2 of Section 4.5.3, p. 46: the first \
  coefficient of (4.100) is below 20.3 =: p" printed := 20.3
constant_source hwyx.v.qFeedback "Hou, Wang and Yang, Step 2 of Section 4.5.3, p. 46: the second \
  coefficient of (4.100) is below 1.7 =: q" printed := 1.7
constant_source hwyx.v.eps5 "Hou, Wang and Yang, (4.100), p. 46: ε₅ᵛ < 0.00188"
  printed := 0.00188
constant_source hwyx.v.llin "Hou, Wang and Yang, (4.102), p. 46: |λ_lin| < 0.00241"
  printed := 0.00241
constant_source hwyx.v.lambda "Hou, Wang and Yang, (4.103), p. 46: |λ| < 0.00243"
  printed := 0.00243
constant_source hwyx.v.M1 "Hou, Wang and Yang, (4.104), p. 46: M₁ᵛ < 0.9028" printed := 0.9028
constant_source hwyx.v.M2 "Hou, Wang and Yang, (4.105), p. 46: M₂ᵛ < 0.0316" printed := 0.0316
constant_source hwyx.v.aTilde "Hou, Wang and Yang, (4.106), second line, p. 46: ã > 0.059"
  printed := 0.059
constant_source hwyx.v.cLower "Hou, Wang and Yang, (4.108), p. 47: the expression is below 0.007"
  printed := 0.007
constant_source hwyx.v.factor1 "Hou, Wang and Yang, (4.109), p. 47: ã - η_v b^v > 0.0364"
  printed := 0.0364
constant_source hwyx.v.factor2 "Hou, Wang and Yang, (4.109), p. 47: b^v - c^v/(2 √η_v) > 0.0898"
  printed := 0.0898
constant_source hwyx.v.capacity "Hou, Wang and Yang, (4.110), p. 47: the capacity is above \
  1.82·10⁻⁵" printed := 1.82e-5
constant_source hwyx.v.output "Hou, Wang and Yang, Step 4 of Section 4.5.3, p. 47: the output is \
  below 0.000131" printed := 0.000131
constant_source hwyx.eigenvalue "Hou, Wang and Yang, Step 6 of Section 4.5.3, p. 47, and (4.64), \
  p. 42: λ̃ < -0.1106" printed := -0.1106

/-- **(4.97)**: `‖∇v̄‖_∞ + Θ_F ≤ 0.107` for all inputs within the bounds
(`forcing_coefficients_le`). -/
@[bounds hwyx.v.p] theorem v_p_le : hwyx.v.p.holds (107 / 1000) :=
  fun _ ht ↦ (forcing_coefficients_le ht).1

/-- **The joint bound of the forcing** (p. 45): `J(a^U, b^U, c^U, ε_U; p, q) ≤ 10⁻⁵` at the
coefficients of all inputs within the bounds, by the monotonicity of `J`, (4.97) and
`JU_forcing_lt`. -/
@[bounds hwyx.v.Jforcing] theorem v_Jforcing_le : hwyx.v.Jforcing.holds (1 / 10 ^ 5) :=
  fun _ ht ↦ le_trans
      (JU_le_JU (add_nonneg ht.dvSup_nonneg ht.ΘF_nonneg) (forcing_coefficients_le ht).1
    ht.vSup_nonneg (forcing_coefficients_le ht).2) JU_forcing_lt.le

/-- **(4.98)**: `ε̂ ≤ 1.49·10⁻⁵` for all inputs within the bounds (`epsHat_lt`). -/
@[bounds hwyx.v.epsHat] theorem v_epsHat_le : hwyx.v.epsHat.holds (149 / 10 ^ 7) :=
  fun _ ht ↦ (epsHat_lt ht).le

/-- **`ε̂` from the joint bound of the forcing**, for all values: if `J ≤ j` at the coefficients
of all inputs within the bounds, then `ε̂ ≤ 4.81·10⁻⁶ + j` for all such inputs. This is (4.58),
the definition `EigenpairInputs.epsHat`. -/
@[derives hwyx.v.epsHat] theorem v_epsHat_of_Jforcing (j : ℝ) (hj : hwyx.v.Jforcing.holds j) :
    hwyx.v.epsHat.holds (481 / 10 ^ 8 + j) := fun t ht ↦ by
  have h1 := hj t ht
  rw [EigenpairInputs.epsHat, epsV]
  linarith

/-- **(4.99)**: `|λ_con| ≤ 0.0000142` whenever `|λ_con| ≤ ‖v̄‖_∞ ‖∇U‖₂` and `‖∇U‖₂ < 0.000445`,
for all inputs within the bounds (`abs_lamCon_lt`). -/
@[bounds hwyx.v.lcon] theorem v_lcon_le : hwyx.v.lcon.holds (142 / 10 ^ 7) :=
  fun _ ht _ _ h54 hg ↦ (abs_lamCon_lt ht h54 hg).le

/-- **The first coefficient of (4.100)**: at most `20.3` for all inputs within the bounds
(`pFeedback_lt`). -/
@[bounds hwyx.v.pFeedback] theorem v_pFeedback_le : hwyx.v.pFeedback.holds (203 / 10) :=
  fun _ _ hs ht ↦ (pFeedback_lt hs ht).le

/-- **The second coefficient of (4.100)**: at most `1.7` for all inputs within the bounds
(`qFeedback_lt`). -/
@[bounds hwyx.v.qFeedback] theorem v_qFeedback_le : hwyx.v.qFeedback.holds (17 / 10) :=
  fun _ ht ↦ (qFeedback_lt ht).le

/-- **(4.100)**: `J(a^U, b^U, c^U, ε_U; p, q) ≤ 0.00188` at the two coefficients of the feedback,
for all inputs within the bounds (`JU_pFeedback_qFeedback_lt`). -/
@[bounds hwyx.v.eps5] theorem v_eps5_le : hwyx.v.eps5.holds (188 / 10 ^ 5) :=
  fun _ _ hs ht ↦ (JU_pFeedback_qFeedback_lt hs ht).le

/-- **(4.102)**: `(M₅ + ε₅/√η_v) R_v ≤ 0.00241` whenever `ε₅ < 0.00188`, for all inputs within
the bounds (`feedback_lt`). -/
@[bounds hwyx.v.llin] theorem v_llin_le : hwyx.v.llin.holds (241 / 10 ^ 5) :=
  fun _ ht _ hε ↦ (feedback_lt ht hε).le

/-- **(4.103)**: `|λ_con + λ_lin| ≤ 0.00243` whenever `|λ_con| < 0.0000142` and
`|λ_lin| < 0.00241` (`abs_lamCon_add_lamLin_lt`). -/
@[bounds hwyx.v.lambda] theorem v_lambda_le : hwyx.v.lambda.holds (243 / 10 ^ 5) :=
  fun _ _ h1 h2 ↦ (abs_lamCon_add_lamLin_lt h1 h2).le

/-- **(4.104)**: `M₁ᵛ ≤ 0.9028` for all inputs within the bounds (`eigenpair_M1_lt`). -/
@[bounds hwyx.v.M1] theorem v_M1_le : hwyx.v.M1.holds (9028 / 10000) :=
  fun _ ht ↦ (eigenpair_M1_lt ht).le

/-- The first step of (4.104), without the rounding:
`M₁ᵛ ≤ 4.47 · 0.1024 + 0.445 / (1 - 2.8·10⁻⁷)²` for all inputs within the bounds
(`FamilyInputs.Certified.M1_le`). -/
@[bounds hwyx.v.M1] theorem v_M1_le_unrounded :
    hwyx.v.M1.holds (447 / 100 * (1024 / 10000) + 445 / 1000 / (1 - 28 / 10 ^ 8) ^ 2) :=
  fun _ ht ↦ ht.M1_le (by interval)

/-- **(4.105)**: `M₂ᵛ ≤ 0.0316` for all inputs within the bounds (`eigenpair_M2_lt`). -/
@[bounds hwyx.v.M2] theorem v_M2_le : hwyx.v.M2.holds (316 / 10 ^ 4) :=
  fun _ ht ↦ (eigenpair_M2_lt ht).le

/-- **`M₂ᵛ` from `M₁ᵛ`**, for all values: if `M₁ ≤ m` for all inputs within the bounds, then
`M₂ ≤ 0.005 m + 2.8·10⁻⁷ · 4.47 + 0.027` for all such inputs. This is the first step of (4.105),
`FamilyInputs.Certified.M2_le`. -/
@[derives hwyx.v.M2] theorem v_M2_of_M1 (m : ℝ) (hm : hwyx.v.M1.holds m) :
    hwyx.v.M2.holds (5 / 1000 * m + 28 / 10 ^ 8 * (447 / 100) + 27 / 1000) :=
  fun t ht ↦ ht.M2_le (hm t ht)

/-- **(4.106), second line**: `ã ≥ 0.059` whenever `ε₅ < 0.00188`, for all inputs within the
bounds (`aTilde_gt`). -/
@[bounds hwyx.v.aTilde] theorem v_aTilde_ge : hwyx.v.aTilde.holds (59 / 1000) :=
  fun _ ht _ hε ↦ (aTilde_gt ht hε).le

/-- **`ã` from the linear feedback**, for all values: if `(M₅ + ε₅/√η_v) R_v ≤ l` whenever
`ε₅ < 0.00188`, for all inputs within the bounds, and `l ≥ 0`, then `ã ≥ 0.14 - 33.6 l` for all
such inputs. This is the first step of the second line of (4.106). -/
@[derives hwyx.v.aTilde] theorem v_aTilde_of_llin (l : ℝ) (hl : hwyx.v.llin.holds l)
    (hl0 : 0 ≤ l) : hwyx.v.aTilde.holds (14 / 100 - 336 / 10 * l) := fun t ht ε₅ hε ↦ by
  have h1 : t.Θs * ((t.M₅ + ε₅ / √etaV) * RV) ≤ 336 / 10 * l :=
    le_trans (mul_le_mul_of_nonneg_left (hl t ht ε₅ hε) ht.Θs_nonneg)
      (mul_le_mul_of_nonneg_right ht.Θs_le hl0)
  rw [aTilde, aV]
  linarith

/-- **(4.108)**: the last expression of (4.56) is at most `c^v = 0.007` whenever
`‖∇U‖₂ < 0.000445`, for every constant `K₄` of Lemma 6 with `0 ≤ K₄ ≤ 2/(3^{3/4} π)` and all
inputs within the bounds (`lt_cV`). -/
@[bounds hwyx.v.cLower] theorem v_cLower_le : hwyx.v.cLower.holds (7 / 1000) :=
  fun _ ht _ _ h0 h1 hg0 hg ↦ le_of_le_of_eq (lt_cV ht h0 h1 hg0 hg).le (by rw [cV])

/-- **(4.109), first factor**: `ã - η_v b^v ≥ 0.0364` whenever `ã > 0.059`
(`capacity_factors_gt`). -/
@[bounds hwyx.v.factor1] theorem v_factor1_ge : hwyx.v.factor1.holds (364 / 10 ^ 4) :=
  fun _ ha ↦ (capacity_factors_gt ha).1.le

/-- **(4.109), second factor**: `b^v - c^v/(2 √η_v) ≥ 0.0898` (`capacity_factors_gt`). -/
@[bounds hwyx.v.factor2] theorem v_factor2_ge : hwyx.v.factor2.holds (898 / 10 ^ 4) :=
  (capacity_factors_gt (show (59 / 1000 : ℝ) < 1 by interval)).2.le

/-- **(4.110)**: the capacity of the eigenpair ball is at least `1.82·10⁻⁵` whenever `ã > 0.059`
(`capacity_gt`). -/
@[bounds hwyx.v.capacity] theorem v_capacity_ge : hwyx.v.capacity.holds (182 / 10 ^ 7) :=
  fun _ ha ↦ (capacity_gt ha).le

/-- **The capacity from the two factors of (4.59)**, for all values: if `ã - η_v b^v ≥ f`
whenever `ã > 0.059`, `b^v - c^v/(2 √η_v) ≥ g` and `f, g ≥ 0`, then the capacity is at least
`2 · 0.00016 · √(f g)`. This is the first step of (4.110). -/
@[derives hwyx.v.capacity] theorem v_capacity_of_factors (f g : ℝ)
    (hf : hwyx.v.factor1.holds f) (hg : hwyx.v.factor2.holds g) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) :
    hwyx.v.capacity.holds (2 * (16 / 100000) * √(f * g)) := fun a ha ↦ by
  have h3 : f * g ≤ (a - etaV * bV) * (bV - cV / (2 * √etaV)) :=
    mul_le_mul (hf a ha) hg hg0 (le_trans hf0 (hf a ha))
  rw [RV]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (by interval)

/-- **The output of the eigenpair map** (p. 47): its bound is at most `0.000131` whenever
`ã > 0.059` and `ε̂ < 1.49·10⁻⁵` (`output_lt`). -/
@[bounds hwyx.v.output] theorem v_output_le : hwyx.v.output.holds (131 / 10 ^ 6) :=
  fun _ _ ha he ↦ (output_lt ha he).1.le

/-- **(4.64) and Step 6**: `λ̄ + λ ≤ -0.1106` whenever `|λ| < 0.00243`, for all inputs within the
bounds (`lam_add_lt_and_neg`). -/
@[bounds hwyx.eigenvalue] theorem eigenvalue_le : hwyx.eigenvalue.holds (-(1106 / 10 ^ 4)) :=
  fun _ ht _ hl ↦ (lam_add_lt_and_neg ht hl).1.le

/-! ### The conditions of the eigenpair -/

register_condition hwyx.v.choice.a "the choice a^v = 0.14 is admissible in (4.56): a^v < 1/4 - \
  η₁ - λ̄ - M₂ᵛ - ‖∇U‖₂/(2π√3) - Θ_sᵛ |λ_con| whenever ‖∇U‖₂ < 0.000445 and |λ_con| < 0.0000142, \
  for all inputs within the bounds of Section 4.5.1"
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  := ∀ t : EigenpairInputs, t.Certified → ∀ g lcon : ℝ, 0 ≤ g → g < 445 / 10 ^ 6 →
    |lcon| < 142 / 10 ^ 7 →
      aV < 1 / 4 - eta1 - t.lam - t.M2 - g / (2 * π * √3) - t.Θs * |lcon|

register_condition hwyx.v.choice.b "the choice b^v = 0.0971 is admissible in (4.56): b^v < 1 - \
  M₁ᵛ - ‖∇U‖₂/(2π√3) whenever ‖∇U‖₂ < 0.000445, for all inputs within the bounds of Section 4.5.1"
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  := ∀ t : EigenpairInputs, t.Certified → ∀ g : ℝ, 0 ≤ g → g < 445 / 10 ^ 6 →
    bV < 1 - t.M1 - g / (2 * π * √3)

register_condition hwyx.v.choice.c "the choice c^v = 0.007 is admissible in (4.56): it is at \
  least (2 K₄/√3) ‖∇U‖₂ √(Θ_φᵛ Θ_∇φᵛ) whenever ‖∇U‖₂ < 0.000445, for every constant \
  0 ≤ K₄ ≤ 2/(3^{3/4} π) of Lemma 6 and all inputs within the bounds of Section 4.5.1"
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  := ∀ t : EigenpairInputs, t.Certified → ∀ K₄ g : ℝ, 0 ≤ K₄ →
    K₄ ≤ 2 / (3 ^ (3 / 4 : ℝ) * π) → 0 ≤ g → g < 445 / 10 ^ 6 →
      2 / √3 * K₄ * g * √(t.Θφ * t.Θdφ) ≤ cV

register_condition hwyx.v.assumption7 "Assumption 7 holds at the chosen η_v, R_v, a^v, b^v and \
  c^v, with the bound J of (4.100) in the place of ε₅ and ε̂ of (4.58): the two inequalities of \
  (4.59), for all inputs within the bounds of Section 4.5.1"
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  := ∀ (s : ProfileInputs) (t : EigenpairInputs), s.Certified → t.Certified →
    EigenpairBoundedMapping etaV RV aV bV cV t.Θs t.M₅ (JU (t.pFeedback s) t.qFeedback) t.epsHat

register_condition hwyx.v.inside "the output of the eigenpair map stays inside the ball: its \
  bound is below R_v = 0.00016, whenever ã > 0.059 and ε̂ < 1.49·10⁻⁵"
  := ∀ a εh : ℝ, 59 / 1000 < a → εh < 149 / 10 ^ 7 →
    εh / (2 * √((a - etaV * bV) * (bV - cV / (2 * √etaV)))) < RV

register_condition hwyx.unstable "the exact eigenvalue λ̃ = λ̄ + λ is negative ((4.64)), whenever \
  |λ| < 0.00243, for all inputs within the bounds of Section 4.5.1"
  assuming "the November data are within the bounds of Section 4.5.1, (4.65) to (4.87) and the \
    bound of Θ_sᵛ, all of which Lean proves"
  := ∀ t : EigenpairInputs, t.Certified → ∀ l : ℝ, |l| < 243 / 10 ^ 5 → t.lam + l < 0

/-- **The choice of `a^v`** ((4.106), first line, p. 46): if `M₂ᵛ ≤ m` for all inputs within the
bounds and `0.14 < 1/4 - 0.1909 + 0.1131 - m - 0.092 · 0.000445 - 33.6 · 0.0000142`, then `a^v`
is admissible in (4.56) for all such inputs. The proof is that of `aV_lt` with `m` in the
place of `0.0316`. -/
@[closes hwyx.v.choice.a] theorem v_choice_a (m : ℝ) (hm : hwyx.v.M2.holds m)
    (h : 14 / 100 < 1 / 4 - 1909 / 10000 + 1131 / 10000 - m - 92 / 1000 * (445 / 10 ^ 6) -
      336 / 10 * (142 / 10 ^ 7)) : hwyx.v.choice.a.holds := fun t ht g lcon hg0 hg hl ↦ by
  have h1 := hm t ht
  have h2 := div_two_pi_sqrt_three_le hg0 hg
  have h3 : t.Θs * |lcon| ≤ 336 / 10 * (142 / 10 ^ 7) :=
    mul_le_mul ht.Θs_le hl.le (abs_nonneg _) (by interval)
  have h4 := ht.lam_le
  rw [aV, eta1]
  linarith

/-- **The choice of `b^v`** ((4.107), p. 47): if `M₁ᵛ ≤ m` for all inputs within the bounds and
`0.0971 < 1 - m - 0.092 · 0.000445`, then `b^v` is admissible in (4.56) for all such inputs. The
proof is that of `bV_lt` with `m` in the place of `0.9028`. -/
@[closes hwyx.v.choice.b] theorem v_choice_b (m : ℝ) (hm : hwyx.v.M1.holds m)
    (h : 971 / 10000 < 1 - m - 92 / 1000 * (445 / 10 ^ 6)) : hwyx.v.choice.b.holds :=
  fun t ht g hg0 hg ↦ by
    have h1 := hm t ht
    have h2 := div_two_pi_sqrt_three_le hg0 hg
    rw [bV]
    linarith

/-- **The choice of `c^v`** ((4.108), p. 47): if the last expression of (4.56) is at most `c`
for all inputs within the bounds and `c ≤ 0.007`, then it is at most `c^v`. -/
@[closes hwyx.v.choice.c] theorem v_choice_c (c : ℝ) (hc : hwyx.v.cLower.holds c)
    (h : c ≤ 7 / 1000) : hwyx.v.choice.c.holds := fun t ht K₄ g h0 h1 hg0 hg ↦
  le_trans (hc t ht K₄ g h0 h1 hg0 hg) (le_of_le_of_eq h (by rw [cV]))

/-- **Assumption 7** (p. 47, "This verifies the bounded mapping conditions in Assumption 7"): if
`ε̂ ≤ e` for all inputs within the bounds, the capacity of the ball is at least `κ` whenever
`ã > 0.059`, and `e < κ`, then Assumption 7 holds for all such inputs. The last hypothesis is
(4.110), and its margin is the room of the forcing in the ball. The proof is that of
`eigenpairBoundedMapping_of_lt` with `e` and `κ` in the places of `1.49·10⁻⁵` and `1.82·10⁻⁵`. -/
@[closes hwyx.v.assumption7] theorem v_boundedMapping (e κ : ℝ) (he : hwyx.v.epsHat.holds e)
    (hκ : hwyx.v.capacity.holds κ) (h : e < κ) : hwyx.v.assumption7.holds := fun s t hs ht ↦
  { η_pos := by rw [etaV]; interval
    R_pos := by rw [RV]; interval
    lt_b := by linarith [(capacity_factors_gt (aTilde_gt ht (JU_pFeedback_qFeedback_lt hs ht))).2]
    capacity := by
      have ha := aTilde_gt ht (JU_pFeedback_qFeedback_lt hs ht)
      obtain ⟨h1, h2⟩ := capacity_factors_gt ha
      have h3 := hκ _ ha
      have hP : 0 ≤ (aTilde aV t.Θs t.M₅ (JU (t.pFeedback s) t.qFeedback) etaV RV - etaV * bV) *
          (bV - cV / (2 * √etaV)) := mul_nonneg (by linarith) (by linarith)
      have hR : (0 : ℝ) < RV := by rw [RV]; interval
      have h4 := pow_lt_pow_left₀ (lt_of_le_of_lt (he t ht) (lt_of_lt_of_le h h3))
        (epsHat_nonneg ht) two_ne_zero
      rw [mul_pow, mul_pow, Real.sq_sqrt hP] at h4
      rw [div_lt_iff₀ (by positivity)]
      linarith }

/-- **The output stays inside the ball** (p. 47): if the bound of the output is at most `o`
whenever `ã > 0.059` and `ε̂ < 1.49·10⁻⁵`, and `o < 0.00016`, then it is below `R_v`. -/
@[closes hwyx.v.inside] theorem v_inside (o : ℝ) (ho : hwyx.v.output.holds o)
    (h : o < 16 / 100000) : hwyx.v.inside.holds := fun a εh ha hεh ↦
  lt_of_le_of_lt (ho a εh ha hεh) (lt_of_lt_of_eq h (by rw [RV]))

/-- **The exact eigenvalue is negative** ((4.64), Step 6, p. 47): if `λ̄ + λ ≤ e` whenever
`|λ| < 0.00243`, for all inputs within the bounds, and `e < 0`, then `λ̄ + λ < 0`. -/
@[closes hwyx.unstable] theorem unstable (e : ℝ) (he : hwyx.eigenvalue.holds e) (h : e < 0) :
    hwyx.unstable.holds := fun t ht l hl ↦
  lt_of_le_of_lt (he t ht l hl) h

/-! ### The formulas of the eigenpair

As for the profile: the theorems of `Constants/Eigenpair.lean` bind the records `s` and `t`, or
are stated at the printed numbers of the displays before them, so the dependence on the inputs
and on the chosen numbers is recorded with the formulas that the paper prints. The values of
these relations are never certified. -/

printed_derivation hwyx.v.p "Hou, Wang and Yang, (4.58), p. 40, and (4.97), p. 45: \
  p = ‖∇v̄‖_∞ + Θ_F; in Lean forcing_coefficients_le" (d : hwyx.dvSup) (θ : hwyx.U.ThetaF) := d + θ

printed_derivation hwyx.v.Jforcing "Hou, Wang and Yang, (4.43), p. 37, at p of (4.97) and \
  q = ‖v̄‖_∞; in Lean the formula J, monotone by J_le_J, and JU_forcing_lt at the rounded p, q"
  (a : hwyx.U.a) (b : hwyx.U.b) (c : hwyx.U.c) (ε : hwyx.epsU) (p : hwyx.v.p) (q : hwyx.vSup) :=
  2 * ε / (4 * a * b - c ^ 2) * (b * p + c * q / 2 + √(b * (b * p ^ 2 + c * p * q + a * q ^ 2)))

printed_derivation hwyx.v.epsHat "Hou, Wang and Yang, (4.58), p. 40: ε̂ = ε_v + J; in Lean \
  EigenpairInputs.epsHat; the display (4.98) is epsHat_lt"
  (e : hwyx.epsV) (j : hwyx.v.Jforcing) := e + j

printed_derivation hwyx.v.lcon "Hou, Wang and Yang, (4.54), p. 39: |λ_con| ≤ ‖v̄‖_∞ ‖∇U‖₂; the \
  display (4.99) is abs_lamCon_lt" (q : hwyx.vSup) (g : hwyx.U.grad) := q * g

printed_derivation hwyx.v.pFeedback "Hou, Wang and Yang, (4.52), p. 39, with (4.44), p. 37, and \
  Step 2 of Section 4.5.3, p. 46; in Lean EigenpairInputs.pFeedback, pFeedback_lt"
  (x : hwyx.v.ThetaPhi) (d : hwyx.dvSup) (θ : hwyx.U.ThetaPhi) (q : hwyx.vSup)
  (y : hwyx.U.ThetaDPhi) := (1 + x) * (d * (1 + θ) + q * y)

printed_derivation hwyx.v.qFeedback "Hou, Wang and Yang, (4.52), p. 39, with (4.44), p. 37, and \
  Step 2 of Section 4.5.3, p. 46; in Lean EigenpairInputs.qFeedback, qFeedback_lt"
  (x : hwyx.v.ThetaPhi) (q : hwyx.vSup) := (1 + x) * q

printed_derivation hwyx.v.eps5 "Hou, Wang and Yang, (4.43), p. 37, at the two coefficients of \
  (4.100); in Lean the formula J, monotone by J_le_J; the display (4.100) is \
  JU_pFeedback_qFeedback_lt"
  (a : hwyx.U.a) (b : hwyx.U.b) (c : hwyx.U.c) (ε : hwyx.epsU) (p : hwyx.v.pFeedback)
  (q : hwyx.v.qFeedback) :=
  2 * ε / (4 * a * b - c ^ 2) * (b * p + c * q / 2 + √(b * (b * p ^ 2 + c * p * q + a * q ^ 2)))

printed_derivation hwyx.v.llin "Hou, Wang and Yang, (4.61), p. 41: |λ_lin| ≤ (M₅ + ε₅/√η_v) R_v; \
  the display (4.102) is feedback_lt and abs_lamLin_lt"
  (m : hwyx.v.M5) (e : hwyx.v.eps5) (η : hwyx.v.eta) (r : hwyx.v.R) := (m + e / √η) * r

printed_derivation hwyx.v.lambda "Hou, Wang and Yang, (4.103), p. 46: |λ| ≤ |λ_con| + |λ_lin|; \
  in Lean abs_lamCon_add_lamLin_lt" (x : hwyx.v.lcon) (y : hwyx.v.llin) := x + y

printed_derivation hwyx.v.M1 "Hou, Wang and Yang, (4.20), p. 33: M₁ = K₅ + K₆/(1 - ε₄)²; in Lean \
  the formula M1, monotone by M1_le_M1; the display (4.104) is eigenpair_M1_lt"
  (k : hwyx.v.K5) (x : hwyx.v.K6) (e : hwyx.v.eps4) := k + x / (1 - e) ^ 2

printed_derivation hwyx.v.M2 "Hou, Wang and Yang, (4.20), p. 33: M₂ = η₂ M₁ + ε₃ ‖λ_max(Q)‖_∞ + \
  Θ_r; in Lean the formula M2, monotone by M2_le_M2; the display (4.105) is eigenpair_M2_lt"
  (η : hwyx.eta2) (m : hwyx.v.M1) (e : hwyx.v.eps3) (l : hwyx.lamQ) (θ : hwyx.v.ThetaR) :=
  η * m + e * l + θ

printed_derivation hwyx.v.aTilde "Hou, Wang and Yang, Assumption 7, p. 41: ã = a^v - Θ_s (M₅ + \
  ε₅/√η_v) R_v; in Lean the formula aTilde; the display is aTilde_gt"
  (a : hwyx.v.a) (θ : hwyx.v.ThetaS) (l : hwyx.v.llin) := a - θ * l

printed_derivation hwyx.v.cLower "Hou, Wang and Yang, (4.56), p. 40, with K₄ of (A.1); the \
  display (4.108) is lt_cV"
  (k : hwyx.K4) (g : hwyx.U.grad) (x : hwyx.v.ThetaPhi) (y : hwyx.v.ThetaDPhi) :=
  2 / √3 * k * g * √(x * y)

printed_derivation hwyx.v.factor1 "Hou, Wang and Yang, (4.59), p. 41: ã - η_v b^v; the display \
  (4.109) is capacity_factors_gt" (a : hwyx.v.aTilde) (η : hwyx.v.eta) (b : hwyx.v.b) := a - η * b

printed_derivation hwyx.v.factor2 "Hou, Wang and Yang, (4.59), p. 41: b^v - c^v/(2 √η_v); the \
  display (4.109) is capacity_factors_gt" (b : hwyx.v.b) (c : hwyx.v.c) (η : hwyx.v.eta) :=
  b - c / (2 * √η)

printed_derivation hwyx.v.capacity "Hou, Wang and Yang, (4.110), p. 47: the capacity 2 R_v \
  ((ã - η_v b^v)(b^v - c^v/(2 √η_v)))^{1/2}; in Lean capacity_gt"
  (r : hwyx.v.R) (f : hwyx.v.factor1) (g : hwyx.v.factor2) := 2 * r * √(f * g)

printed_derivation hwyx.v.output "Hou, Wang and Yang, the display after (4.62), p. 41, and Step 4 \
  of Section 4.5.3, p. 47; in Lean EigenpairBoundedMapping.energy_le and output_lt"
  (e : hwyx.v.epsHat) (f : hwyx.v.factor1) (g : hwyx.v.factor2) := e / (2 * √(f * g))

printed_derivation hwyx.eigenvalue "Hou, Wang and Yang, (4.64), p. 42, and Step 6 of Section \
  4.5.3, p. 47: λ̃ = λ̄ + λ; in Lean \
  lam_add_lt_and_neg" (l : hwyx.lambdaBar) (m : hwyx.v.lambda) := l + m

printed_condition hwyx.v.choice.a "Hou, Wang and Yang, (4.56), p. 40, and (4.106), p. 46; in \
  Lean aV_lt" (a : hwyx.v.a) (η : hwyx.eta1) (l : hwyx.lambdaBar) (m : hwyx.v.M2)
  (g : hwyx.U.grad) (θ : hwyx.v.ThetaS) (c : hwyx.v.lcon) :
  a ≤ 1 / 4 - η - l - m - g / (2 * π * √3) - θ * c

printed_condition hwyx.v.choice.b "Hou, Wang and Yang, (4.56), p. 40, and (4.107), p. 47; in \
  Lean bV_lt" (b : hwyx.v.b) (m : hwyx.v.M1) (g : hwyx.U.grad) :
  b ≤ 1 - m - g / (2 * π * √3)

printed_condition hwyx.v.choice.c "Hou, Wang and Yang, (4.56), p. 40, and (4.108), p. 47; in \
  Lean lt_cV" (c : hwyx.v.c) (x : hwyx.v.cLower) : x ≤ c

printed_condition hwyx.v.inside "Hou, Wang and Yang, Step 4 of Section 4.5.3, p. 47: the output \
  is below 0.000131 < 0.00016 = R_v; in Lean output_lt" (o : hwyx.v.output) (r : hwyx.v.R) :
  o < r

propagate_constants

end NavierStokes.Nonuniqueness.Exact.Constants
