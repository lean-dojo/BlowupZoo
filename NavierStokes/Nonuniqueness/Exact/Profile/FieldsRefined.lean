/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Profile.Restriction
public import NavierStokes.Nonuniqueness.Exact.Profile.Refined

/-!
# The correction of Proposition 1 with its refined bounds, from whole-space fields

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 4.3, (4.40) to (4.44)
(p. 37).

## Motivation

Section 4.4 does not use Proposition 1 as printed. It uses the correction `U₁` with the joint
bound (4.43) of `‖U₁‖₂` and `‖∇U₁‖₂`, and the splitting `U = U₁ + G^U U₁`. Which bounds on
whole-space fields give this correction?

## The idea

The same as for Proposition 1, with the two bounds (4.21) of `G^U` and the constant `c` of
(4.41). `Profile.exists_correction_refined_of_sobolev` proves the statement from bounds on every
ball. For data that are whole-space fields, restriction to a ball does not increase the bounds
(`Profile.Fields`), so the bounds in the whole space are enough.

## Main results

* `Fields.exists_correction_refined` (all whole-space data with the stated bounds): a
  divergence-free `U₁` in the even class of `H¹(ℝ³)³` in the weighted ball of radius `R_U`, with
  `p ‖U₁‖₂ + q ‖∇U₁‖₂ ≤ J(a, b, c, ε_U; p, q)` for all `p, q ≥ 0`, such that `U₁ + G^U U₁`
  satisfies (1.16).

## Relations

It is `Profile.exists_correction_refined_of_sobolev` (`Refined.lean`) for the ball problems
`Fields.ballProblems` (`Restriction.lean`), with the four lemmas of that module that pass the
bounds (4.65), (4.84), (4.86), (4.85) to the balls. `Fields.exists_profilePerturbation` is the same
passage for Proposition 1 as printed. The November instance is in
`Candidates/ProfilePerturbation.lean`.

## What stays open

Nothing here: the hypotheses are those of the two theorems it combines.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Matrix

namespace NavierStokes.Nonuniqueness.Exact.Profile.Fields

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

variable {F : Type*} [Fintype F] {Ubar EU : ℝ^3 → ℝ^3} {ρ₀ : ℝ}

/-- **The correction of Proposition 1 with the joint bound (4.43), from whole-space fields**,
p. 37. For the data `D`, under Assumption 6, with the weak residual equation of `Ū`, the
coercivity (4.23) on the balls, the bounds (4.65), (4.84), (4.86), (4.85) in the whole space,
the bounds `Θ_φ`, `Θ_∇φ` of `G^U` and `∇G^U` ((4.21)), and a constant `c` with `4 a b > c²` that
is at least the right side of (4.41) at `K₄ = 2 / (3^{3/4} π)`: there is a divergence-free `U₁`
in the even class with

`(a / b) ‖U₁‖₂² + ‖∇U₁‖₂² ≤ R_U²`,  `p ‖U₁‖₂ + q ‖∇U₁‖₂ ≤ J(a, b, c, ε_U; p, q)` for `p, q ≥ 0`,

such that `U₁ + G^U U₁` satisfies (1.16). The profile `Ū` is even axisymmetric (`hUbar`),
measurable (`hUbarm`) and locally square integrable (`hUbar2`); the residual `E_U` is square
integrable (`hEU`); and `ε_U`, `Θ_Q`, `G`, `I`, `Θ_φ`, `Θ_∇φ` are nonnegative. It is the form for
whole-space fields of `Profile.exists_correction_refined_of_sobolev`. -/
theorem exists_correction_refined (D : Fields F Ubar EU ρ₀) (hUbar : IsEvenAxisymmetric Ubar)
    (hUbarm : AEStronglyMeasurable Ubar volume)
    (hUbar2 : LocallyIntegrable (fun x ↦ ‖Ubar x‖ ^ 2) volume)
    (hres : WeakProfileResidual Ubar EU)
    {η₁ M₁ M₂ ΘQ G I εU a b c Θφ Θdφ : ℝ} (h6 : ProfileBoundedMapping η₁ M₁ M₂ (M3 ΘQ G I) εU a b)
    (hεU : 0 ≤ εU) (hΘQ : 0 ≤ ΘQ) (hG : 0 ≤ G) (hI : 0 ≤ I) (hc : c ^ 2 < 4 * a * b)
    (h423 : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ evenSector ρ,
      (1 / 4 - η₁ - M₂) *
          ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        (1 - M₁) *
          ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
            D.ballProblems.profileForm ρ u u)
    (hEU : MemLp EU 2 (volume : Measure (ℝ^3)))
    (h465 : (eLpNorm EU 2 (volume : Measure (ℝ^3))).toReal ≤ εU)
    (h484 : ∀ c : F → ℝ, c ⬝ᵥ (Matrix.gram ℝ D.q) *ᵥ c ≤ ΘQ * ∑ j, c j ^ 2)
    {A : F → ℝ} (hA : ∀ j, ∀ᵐ x ∂(volume : Measure (ℝ^3)),
      √(∑ k, ∑ i, Stationary.gradientRepresentative (D.Φ j) x k i ^ 2) ≤ A j)
    (h486 : ∑ j, A j ^ 2 ≤ G ^ 2)
    (h485 : ∑ i, ∑ j, ∫ x, ∑ k, (∑ l, Stationary.gradientRepresentative (D.Φ j) x k l *
      Stationary.representative (D.Φ i) x l) ^ 2 ≤ I ^ 2)
    (hΘφ : 0 ≤ Θφ) (hΘdφ : 0 ≤ Θdφ)
    (h421 : ∀ w : H, ‖Stationary.massCLM (finiteRankCorrection D.q D.Φ w)‖ ≤
      Θφ * ‖Stationary.massCLM w‖)
    (h421' : ∀ w : H, ‖Stationary.gradientCLM (finiteRankCorrection D.q D.Φ w)‖ ≤
      Θdφ * ‖Stationary.massCLM w‖)
    (h441 : cLower SobolevSpace.Inequalities.sobolevProductConstantThree
      (RU a b (M3 ΘQ G I) εU) (a / b) Θφ Θdφ ≤ c) :
    ∃ U₁ ∈ evenSectorH1,
      a / b * ‖Stationary.massCLM U₁‖ ^ 2 + ‖Stationary.gradientCLM U₁‖ ^ 2 ≤
        RU a b (M3 ΘQ G I) εU ^ 2 ∧
      (∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
        p * ‖Stationary.massCLM U₁‖ + q * ‖Stationary.gradientCLM U₁‖ ≤ J a b c εU p q) ∧
      Stationary.divergenceCLM U₁ = 0 ∧
      ProfilePerturbationEquation Ubar EU
          (Stationary.representative (U₁ + finiteRankCorrection D.q D.Φ U₁)) :=
  Profile.exists_correction_refined_of_sobolev D.ballProblems hUbar hUbarm hUbar2 hres h6 hεU
    hΘQ hG hI hc h423 (fun ρ _ v _ ↦ D.abs_ballProblems_load_le hEU h465 ρ v)
    (fun ρ _ c ↦ D.gram_ballProblems_qB_le h484 ρ c)
    (fun ρ _ ↦ (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (D.norm_l2MatrixTransport_gradTop_le ρ j (hA j)) 2).trans h486)
    (fun ρ _ ↦ (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      D.norm_sq_l2MatrixTransport_gradTop_φB_le ρ i j).trans h485)
    hΘφ hΘdφ h421 h421' h441

end NavierStokes.Nonuniqueness.Exact.Profile.Fields
