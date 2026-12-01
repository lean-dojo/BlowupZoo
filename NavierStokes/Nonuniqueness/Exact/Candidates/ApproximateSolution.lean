/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.Correction
public import NavierStokes.Nonuniqueness.Exact.Candidates.SecondOrder
public import NavierStokes.Nonuniqueness.Exact.Statement.CandidateProfile
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.LocalLipschitz
public import NavierStokes.Nonuniqueness.Profile.WholeSpaceVelocity
public import NavierStokes.Nonuniqueness.Profile.FarField
public import NavierStokes.Nonuniqueness.Profile.SobolevRegularity
public import NavierStokes.Nonuniqueness.Profile.Smoothness
public import NavierStokes.Nonuniqueness.Profile.WeakDivergence

/-!
# Assumption 1 for the November data: what holds by construction, and what is left

## Motivation

Assumption 1 of arXiv:2509.25116v3 (pp. 5-6) has many clauses about the tuple
`(Ū, P̄, v̄, q̄, λ̄)`. Which of them hold for the November data because of the way the fields are
built, before any number is certified?

## The idea

The clauses on the profile need no computation. A field that is a finite sum of the basis
functions of (5.15) and (5.17), with the polar coefficients from the divergence relation, is
smooth away from the origin, locally Lipschitz, divergence free in the sense of distributions,
and it differs from `|ξ|⁻¹ A(ξ/|ξ|)` by a symbol of order `-3`, where `A` is read off the
coefficients. Level 8 proves this for coefficient arrays of any size, so it holds for the
November profile. The two equations of Assumption 1 hold by the definition of the residuals
`E^U` and `E^v`, and the two pressures are differentiable away from the origin.

The clauses on `v̄` are those of `Candidates/Normalization.lean` and `Candidates/Correction.lean`:
`‖v̄‖_{L²} = 1`, smooth away from the origin, divergence free, `E^v ∈ L²` and `⟨E^v, v̄⟩ = 0`.
Both fields are in `H²_loc`: they are `C²` away from the origin with square integrable
classical second derivatives, and a point is removable for `W^{2,2}_loc` in dimension three.
What is left is two numbers: the bound (4.65) of `E^U`, which is the theorem
`Residual.profile_residual_le` (`ExactCert/Residual/Energy.lean`), and the bound of the raw residual
of the eigenpair, which gives (4.66) and `λ̄ < 0`. `approximateSolution_of_bounds` puts the clauses
together.

## Main results

* `November.profile_Ubar` (one example): the clauses of Assumption 1 on `Ū`, as
  Section 2.1 uses them, hold for the November profile, with the angular datum `November.datum`.
  It is `ApproximateSolution.Profile.of_candidate` (`Exact/Statement/CandidateProfile.lean`), which
  holds for every coefficient array with a positive scale.
* `November.profile_eq`, `November.eigen_eq` (one example): the two equations of Assumption 1,
  at every point.
* `November.differentiableAt_Pbar`, `November.differentiableAt_qbar`: the pressures are
  differentiable away from the origin.
* `November.locallyH2_Ubar`, `November.locallyH2_vbar` (one example): `Ū, v̄ ∈ H²_loc`.
* `November.supplement_vbar` (one example): the clauses on `v̄` that Section 4.4 and Theorem 2
  use beyond Assumption 1 (`ApproximateSolution.Supplement`): `v̄ ∈ H¹`, `ξ·∇v̄, Δv̄ ∈ L²`, `v̄` and
  `∇v̄` bounded.
* `November.approximateSolution_of_inputs` (one example): Assumption 1 holds for the November tuple
  `(Ū, P̄, v̄, q̄, λ̄)` with `ε_U = 4.97·10⁻⁶`, `ε_v = 4.81·10⁻⁶`, given (4.65), (4.66) and
  (4.67).
* `November.approximateSolution_of_bounds` (one example): the same from (4.65) and the bound of the
  raw residual of the eigenpair.

## Relations

Uses `ApproximateSolution.Profile.of_candidate`, which collects level 8's
`CandidateCoefficients.contDiffAt_cartesianVelocity`,
`isLocallyWkpOn_cartesianVelocity_component`, `distributionallyDivergenceFree_cartesianVelocity`,
`angularDatum_smul`, `contDiffAt_angularDatum` and
`hasSymbolDecay_cartesianVelocity_sub_farField`. Section 2.1 (Propositions 3 and 4)
starts from `ApproximateSolution.Profile`, so it applies to the November profile.

## What stays open

The two hypotheses of `approximateSolution_of_bounds` are not proved here: they are certificates.
(4.65), which is `November.ProfileResidualLe`, is `Residual.profile_residual_le`
(`ExactCert/Residual/Energy.lean`). The bound of the raw residual of the eigenpair,
`November.RawResidualBound`, is the subject of the family `ExactCert/EigenResidual`:
`EigenResidual.rawResidualBound_of_rowChecks` proves it from the 2009 row checks of that family.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact

open MeasureTheory SpectralProfile
open scoped ContDiff

namespace November

/-- The angular datum `A` of the far field of the November profile: `Ū(ξ) = |ξ|⁻¹ A(ξ/|ξ|) +
O(|ξ|⁻³)`, (1.14). -/
abbrev datum : ℝ^3 → ℝ^3 := profile.angularDatum

/-- The pressure `P̄` of the November profile, in the sign of Assumption 1. -/
abbrev Pbar : ℝ^3 → ℝ := profile.cartesianPaperPressure

/-- **The November profile satisfies the clauses of Assumption 1 on `Ū`**: smooth away from the
origin, `H¹_loc`, divergence free, with the far field (1.14) and (1.15). -/
theorem profile_Ubar : ApproximateSolution.Profile Ubar datum :=
  ApproximateSolution.Profile.of_candidate profile profile_scale_pos

/-- **The first equation of Assumption 1** for the November profile, at every point:
`-½ Ū - ½ ξ·∇Ū + Ū·∇Ū - ΔŪ + ∇P̄ = E^U`, by the definition of `E^U`. -/
theorem profile_eq (ξ : ℝ^3) :
    stationaryVelocityOperator Ubar ξ + gradient Pbar ξ = profile.stationaryResidual ξ :=
  rfl

/-- **The second equation of Assumption 1** for the November eigenpair, at every point:
`-½ v̄ - ½ ξ·∇v̄ + Ū·∇v̄ + v̄·∇Ū + ∇q̄ - Δv̄ = λ̄ v̄ + E^v`, by the definition of `E^v`. -/
theorem eigen_eq (ξ : ℝ^3) :
    stationaryVelocityLinearization Ubar vbar ξ + gradient qbar ξ =
      lambdaBar • vbar ξ + eigenResidual vbar qbar lambdaBar ξ := by
  simp only [eigenResidual, linearizedVelocityResidual]
  abel

/-- The pressure `P̄` of the November profile is differentiable away from the origin. -/
theorem differentiableAt_Pbar {ξ : ℝ^3} (hξ : ξ ≠ 0) : DifferentiableAt ℝ Pbar ξ :=
  ((profile.contDiffAt_cartesianPressure hξ).neg).differentiableAt (by simp)

/-- The pressure `q̄` of the November eigenpair is differentiable away from the origin. -/
theorem differentiableAt_qbar {ξ : ℝ^3} (hξ : ξ ≠ 0) : DifferentiableAt ℝ qbar ξ := by
  have h := (FiniteRank.OddCoefficients.contDiffAt_cartesianPressure
    (M := 300) (L := 150) ⟨(CAS.Numerics.binary64DyadicValue Data.Eigenpair.field.scale : ℚ),
      fun _ _ ↦ 0, fun _ _ ↦ 0, fun m l ↦ (Data.value Data.Eigenpair.field.p m l : ℚ)⟩
    hξ).differentiableAt (by simp)
  exact (h.const_mul rawNorm⁻¹).neg

/-- **"`Ū ∈ H²_loc`"**, Assumption 1, p. 6, componentwise: the November profile is `C²` away
from the origin with square integrable gradient and Hessian. -/
theorem locallyH2_Ubar (i : Fin 3) :
    SobolevSpace.GraphSpace.IsLocallyWkpOn 2 2 Set.univ fun ξ ↦ Ubar ξ i :=
  isLocallyWkpOn_two_component_of_hessian profile.continuous_cartesianVelocity
    (fun hx ↦ (profile.contDiffAt_cartesianVelocity hx).of_le (by simp))
    (profile.memLp_two_fderiv_cartesianVelocity profile_scale_pos)
    (profile.memLp_two_hessian_cartesianVelocity profile_scale_pos) i

/-- **"`v̄ ∈ H²_loc`"**, Assumption 1, p. 6, componentwise. -/
theorem locallyH2_vbar (i : Fin 3) :
    SobolevSpace.GraphSpace.IsLocallyWkpOn 2 2 Set.univ fun ξ ↦ vbar ξ i :=
  isLocallyWkpOn_two_component_of_hessian decayingFieldBounds_vbar.continuous
    (fun hx ↦ decayingFieldBounds_vbar.contDiffAt hx) decayingFieldBounds_vbar.memLp_two_fderiv
    decayingFieldBounds_vbar.memLp_two_hessian i

/-- **Assumption 1 for the November data, from its three printed numbers.** The tuple
`(Ū, P̄, v̄, q̄, λ̄)` of the November data, with the residuals `E^U`, `E^v` of the two equations,
`ε_U = 4.97·10⁻⁶`, `ε_v = 4.81·10⁻⁶` and the angular datum of `Ū`, satisfies Assumption 1 of
arXiv:2509.25116v3 (pp. 5-6) as soon as (4.65), (4.66) and (4.67) hold. Every other clause is
proved: the equations, the regularity away from the origin, `H²_loc`, the divergence,
`‖v̄‖_{L²} = 1`, the orthogonality, the far field and (1.8). -/
theorem approximateSolution_of_inputs (h65 : ProfileResidualLe) (h66 : EigenpairResidualLe)
    (h67 : EigenvalueLe) :
    ApproximateSolution Ubar Pbar vbar qbar lambdaBar profile.stationaryResidual
      (eigenResidual vbar qbar lambdaBar) epsU epsV datum where
  differentiableAt_Pbar _ hξ := differentiableAt_Pbar hξ
  differentiableAt_qbar _ hξ := differentiableAt_qbar hξ
  profile_eq ξ _ := profile_eq ξ
  eigen_eq ξ _ := eigen_eq ξ
  lambdabar_neg := lt_of_le_of_lt h67 (by norm_num)
  divergenceFree_Ubar := profile_Ubar.divergenceFree
  divergenceFree_vbar := divergenceFree_vbar
  memLp_vbar := memLp_vbar
  norm_vbar := eLpNorm_vbar
  memLp_Ev := memLp_eigenResidual lambdaBar
  orthogonal := orthogonal
  memLp_EU := memLp_stationaryResidual
  norm_EU_le := h65
  norm_Ev_le := h66
  contDiffOn_Ubar := profile_Ubar.contDiffOn
  contDiffOn_vbar := contDiffOn_vbar
  locallyH2_Ubar := locallyH2_Ubar
  locallyH2_vbar := locallyH2_vbar
  A_homogeneous := profile_Ubar.A_homogeneous
  A_contDiffAt := profile_Ubar.A_contDiffAt
  farField := profile_Ubar.farField
  datum_divergenceFree := profile.distributionallyDivergenceFree_farField profile_scale_pos

/-- **Assumption 1 for the November data, from two bounds**: (4.65) and the bound `ε_v` of the
raw residual of the eigenpair, which gives (4.66) and (4.67). This is the form that a
computation certifies: Step 2 of the authors integrates the residual at the raw eigenvalue. -/
theorem approximateSolution_of_bounds (h65 : ProfileResidualLe) (hraw : RawResidualBound) :
    ApproximateSolution Ubar Pbar vbar qbar lambdaBar profile.stationaryResidual
      (eigenResidual vbar qbar lambdaBar) epsU epsV datum :=
  approximateSolution_of_inputs h65 (eigenpair_residual_le_of_raw hraw) (eigenvalue_le_of_raw hraw)

/-- **What the paper uses of `v̄` beyond Assumption 1** holds for the November `v̄`: it is the
representative of an element of `H¹(ℝ³)³`, `ξ·∇v̄` and `Δv̄` are in `L²`, and `v̄` and `∇v̄` are
bounded. All of it comes from the decay of the fields of this basis. -/
theorem supplement_vbar : ApproximateSolution.Supplement vbar where
  memH1 := by
    have hlip : LocallyLipschitz vbar :=
      (lipschitzWith_smul rawNorm⁻¹).locallyLipschitz.comp
        rawEigenfunction.locallyLipschitz_cartesianVelocity
    obtain ⟨w, -, hw, -⟩ := exists_solenoidal_velocityH1_of_locallyLipschitz hlip
      (fun hx ↦ (decayingFieldBounds_vbar.contDiffAt hx).differentiableAt (by norm_num))
      (fun {x} hx ↦ by
        rw [show vbar = fun y ↦ rawNorm⁻¹ • rawEigenfunction.cartesianVelocity y from rfl,
          PDE.divergence_const_smul, rawEigenfunction.divergence_cartesianVelocity hx, mul_zero])
      memLp_vbar decayingFieldBounds_vbar.memLp_two_fderiv
    exact ⟨w, hw⟩
  memLp_drift :=
    memLp_fderiv_apply_self decayingFieldBounds_vbar.fderiv_bound (p := 2) (by norm_num)
  memLp_laplacian := decayingFieldBounds_vbar.memLp_two_laplacian
  bounded := exists_bound_vbar.imp fun _ h ξ _ ↦ h ξ
  bounded_gradient := exists_bound_fderiv_vbar.imp fun _ h ξ _ ↦ h ξ

end November

end NavierStokes.Nonuniqueness.Exact
