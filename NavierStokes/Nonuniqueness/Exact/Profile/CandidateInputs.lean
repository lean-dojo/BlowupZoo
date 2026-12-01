/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Profile.ProfilePerturbation
public import NavierStokes.Nonuniqueness.Profile.WeakResidual
public import NavierStokes.Nonuniqueness.Profile.CandidateSymmetry
public import NavierStokes.Nonuniqueness.Profile.ResidualNodes
public import PDE.Analysis.Lp.TwoNorm

/-!
# Two hypotheses of Proposition 1 that every profile of level 8's layout meets

## Motivation

`Profile.exists_profilePerturbation` asks that `Ū` satisfies its equation weakly with the residual
`E_U`, and that the load `g ↦ -⟨E_U, g⟩` on every ball is bounded by `ε_U ‖g‖_{L²}`. Which data give
these two hypotheses?

## The idea

Every coefficient array of level 8's profile layout gives the first: the field is continuous
and smooth away from the origin, and level 8 integrates the profile equation by parts against
divergence-free test fields. A bound of `E_U` in `L²(ℝ³)` gives the second, by the
Cauchy–Schwarz inequality on the ball.

## Main results

* `SpectralProfile.CandidateCoefficients.weakProfileResidual` (scope: all coefficient arrays of
  level 8's profile layout with a positive scale): the profile satisfies its equation weakly
  with its stationary residual.
* `Profile.BallProblems.abs_load_le` (scope: all data of Section 4.3, all residuals in `L²`):
  `‖E_U‖_{L²(ℝ³)} ≤ ε` gives `|load g| ≤ ε ‖g‖_{L²}` on every ball.

## Relations

From level 8 we use `CandidateCoefficients.integral_weakProfileDensity_cartesianVelocity`,
`locallyLipschitz_cartesianVelocity` and `abs_integral_inner_le_of_lintegral_sq_le`; from
PDEAtlas (staged) `PDE.Analysis.eLpNorm_two_le_ofReal_iff`. `Profile.weakProfileResidual_march`
and the step (4.65) of `Profile.exists_profilePerturbation_level`
(`Exact/Profile/MarchCandidate.lean`) are the two results for the candidate of level 8, proved there
separately.
`November.exists_profilePerturbation_of_bounds` (`Exact/Candidates/ProfilePerturbation.lean`) uses
both for the profile of November 2026.

## What stays open

Nothing here.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open NavierStokes.SpectralProfile PDE
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Matrix

namespace NavierStokes.Nonuniqueness.Exact

local notation "Vb" ρ => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := Metric.ball (0 : ℝ^3) ρ))

/-- **A profile of level 8's layout satisfies its equation weakly, with its residual**, for all
coefficient arrays with a positive scale: for every divergence-free test field `φ`, the weak
form of the profile equation of `Ū` is `∫ ⟨E_U, φ⟩`, where `E_U` is the stationary residual.
This is the first equation of Assumption 1 (pp. 5-6) in the form `WeakProfileResidual`. The
identity is level 8's `integral_weakProfileDensity_cartesianVelocity`; the density is
integrable because `Ū` is continuous. -/
theorem _root_.NavierStokes.SpectralProfile.CandidateCoefficients.weakProfileResidual
    {N K : ℕ} (B : CandidateCoefficients N K) (hscale : 0 < B.scale) :
    WeakProfileResidual B.cartesianVelocity B.stationaryResidual := by
  have hc : Continuous B.cartesianVelocity := B.locallyLipschitz_cartesianVelocity.continuous
  intro φ hφ
  refine ⟨?_, B.integral_weakProfileDensity_cartesianVelocity hscale hφ⟩
  have h := Symmetry.integrable_jetDensity (Symmetry.isLocallyIntegrableJet_profile
    hc.aestronglyMeasurable ((continuous_norm.comp hc).pow 2).locallyIntegrable) hφ.1 hφ.2.1
  exact h.congr (Filter.Eventually.of_forall fun x ↦
    (Symmetry.weakProfileDensity_eq_jetDensity B.cartesianVelocity φ x).symm)

/-- **The load of a residual that is small in `L²`**, for all data of Section 4.3: if
`‖E_U‖_{L²(ℝ³)} ≤ ε`, then `|⟨E_U, g⟩| ≤ ε ‖g‖_{L²}` for every field `g` of every ball, by the
Cauchy–Schwarz inequality on the ball. This is how the residual bound (4.65) enters the
fixed-point argument of Section 4.3. -/
theorem Profile.BallProblems.abs_load_le {F : Type*} [Fintype F] {Ubar EU : ℝ^3 → ℝ^3}
    {ρ₀ : ℝ} (P : Profile.BallProblems F Ubar EU ρ₀) (hE : MemLp EU 2 volume) {ε : ℝ}
    (hε : 0 ≤ ε) (h : eLpNorm EU 2 volume ≤ ENNReal.ofReal ε) {ρ : ℝ} (hρ : ρ₀ ≤ ρ)
    (v : Vb ρ) :
    |P.load ρ v| ≤
      ε * ‖ZeroBoundaryVectorSpace.toLp (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ := by
  rw [P.load_eq ρ hρ v, abs_neg]
  exact abs_integral_inner_le_of_lintegral_sq_le hE hε
    ((PDE.Analysis.eLpNorm_two_le_ofReal_iff hE.aestronglyMeasurable hε).1 h) _

end NavierStokes.Nonuniqueness.Exact
