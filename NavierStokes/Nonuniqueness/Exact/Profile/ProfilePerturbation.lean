/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Statement.Perturbations
public import NavierStokes.Nonuniqueness.Exact.Constants.Defs
public import PDE.Fluid.NavierStokes.Nonuniqueness.WeightedBallProfile

/-!
# Proposition 1 of Hou, Wang and Yang: the exact self-similar profile

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Proposition 1 (p. 6) and its
proof in Section 4.3 (pp. 34-38). The proposition reads:

> **Proposition 1 (Exact self-similar profile)** If Assumptions 1 and 6 hold, then there exists
> a `U` satisfying the following equation in the distributional sense:
> `-½ U - ½ ξ·∇U - ΔU + Π(Ū·∇U + U·∇Ū + U·∇U) = -Π E_U`, `div U = 0` (1.16), so that
> `Ũ = Ū + U` (1.17) solves the first and third equations of (1.12). Moreover, the perturbation
> `U ∈ H¹` satisfies `‖U‖_{L²} ≲ ε_U`.

## Motivation

The approximate profile `Ū` solves the self-similar equation up to a residual `E_U` of size
`ε_U`. Is there an exact profile `Ũ = Ū + U` with `U` of size `ε_U`, and with which constant?

## The idea

Write `U = U₁ + U₂` with `U₂ = G^U U₁ = ∑ⱼ λ̄ⱼ⁻¹ ⟨U₁, Q ψ̄ⱼ⟩_Ω φ̄ⱼ` (4.26), where the `φ̄ⱼ` solve
`L^U φ̄ⱼ = Π(Q ψ̄ⱼ + rⱼ)` (4.13). Then `U₂` solves (4.25) exactly and `U₁` has to solve (4.24),
whose linear part `L₁^U + (L₂^U - L_ap^U)` is coercive by (4.23). On each ball `B_R(0)` the
semi-implicit map (4.27) is defined by the Lax–Milgram theorem, maps the weighted energy ball
`‖U₁‖_{H¹,η_U} ≤ R_U` to itself under Assumption 6, and is continuous in `L⁴`; Schauder's theorem
gives a fixed point (4.39). The radius `R_U` does not depend on `R`, so the fixed points have a
weak limit `U₁` in `H¹(ℝ³)`, which solves (4.24) against every test field. Since
`R_U / √η_U = 2 ε_U / (a + √M₄) ≤ 2 ε_U / a` and `‖U‖ ≤ (1 + Θ_φ) ‖U₁‖` by (4.44), the constant
of `‖U‖_{L²} ≲ ε_U` is `2 (1 + Θ_φ) / a`.

## Main results

* `BallProblems`: the finite-rank correction data of Section 4.3, in the whole space and on
  every ball `B_R(0)`, `R ≥ R₀`.
* `ProfilePerturbationEquation.of_weakProfileEquation` (all fields): (1.16) from the weak profile
  equation of `Ū + U` and the weak residual equation of `Ū`.
* `exists_correction` (all data with the stated bounds): the correction `U₁` in the weighted
  energy ball of radius `R_U`, with (1.16) for `U = U₁ + G^U U₁`, and with every bound that the
  fixed points on the balls share.
* `exists_profilePerturbation` (all data with the stated bounds): Proposition 1 with
  `C = 2 (1 + Θ_φ) / a`.

## Readings

* The hypotheses are those the proof uses. Of Assumption 1: the weak residual equation of `Ū`
  with `E_U` (`WeakProfileResidual`), the bound `‖E_U‖_{L²} ≤ ε_U` in the form in which the map
  uses it (the load of the residual on each ball), the even symmetry of `Ū`, and a locally
  Lipschitz `Ū` (its restriction to each ball is in `W^{1,∞}`). The last is more than the
  printed `H²_loc`; the bounded bilinear form (4.29) is built for such a background, and the
  candidate has it.
* (4.23) is a hypothesis here, with the printed coefficients `¼ - η₁ - M₂` and `1 - M₁`. It
  follows from the compensation (4.71), in the form (4.5), and from Lemma 3.
* The constants `Θ_Q`, `(∑ⱼ ‖∇φ̄ⱼ‖²_∞)^{1/2}`, `(∑ᵢⱼ ‖φ̄ᵢ·∇φ̄ⱼ‖²)^{1/2}` and `Θ_φ` enter as bounds:
  (4.84), (4.86), (4.85) and (4.79).
* The fixed points live on the solenoidal zero-boundary fields of the ball in the even
  sector. The paper's `H¹_R` is the closure in `H¹(ℝ³)` of the compactly supported fields of the
  class; the identification of the two is not proved here.
* The weak limit is taken with the nonlinear term in flux form, as `WeakProfileEquation` has
  it; on each ball it is the product form of (4.39).

## Relations

`exists_correction` is `NavierStokes.Nonuniqueness.exists_weakProfileEquation_of_weighted_ball`
with the radius `RU` of (4.35), whose invariance identity is `RU_root`. `exists_profilePerturbation`
produces the structure `ProfilePerturbation` of `Statement/Perturbations.lean`, which Theorem 2
consumes. The level's own Proposition 1 (`NavierStokes.Nonuniqueness.exactProfile_spec`) is for one
candidate, with a box of two radii.

## What stays open

The proposition with the printed regularity of `Ū` (`H²_loc`, in place of locally Lipschitz).
`Profile/Restriction.lean` builds `BallProblems` from whole-space fields
(`Fields.ballProblems`), with (4.65) and (4.84) on the balls from the whole space. Open for
given fields: (4.23) from (4.5) and Lemma 3, and the bounds (4.79), (4.85), (4.86). For the
November fields see `November.exists_profilePerturbation` (`Candidates/CertifiedBounds.lean`), which
has no hypothesis.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Matrix

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 univ)
local notation "Vb" ρ => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := Metric.ball (0 : ℝ^3) ρ))

/-- **(1.16) from the profile equation of `Ū + U`.** If `Ū` satisfies its equation weakly with
the residual `E_U`, and `Ū + U` is a weak solution of the profile equation, then `U` satisfies
(1.16). This is the converse of `ProfilePerturbationEquation.weakProfileEquation`: the density of
(1.16) is the difference of the two weak profile densities at every point. -/
theorem ProfilePerturbationEquation.of_weakProfileEquation {Ubar EU U : ℝ^3 → ℝ^3}
    (hres : WeakProfileResidual Ubar EU) (h : WeakProfileEquation (Ubar + U)) :
    ProfilePerturbationEquation Ubar EU U := fun φ hφ ↦ by
  obtain ⟨h1, h2⟩ := hres φ hφ
  obtain ⟨h3, h4⟩ := h φ hφ
  have hfun : profilePerturbationDensity Ubar U φ =
      fun x ↦ weakProfileDensity (Ubar + U) φ x - weakProfileDensity Ubar φ x :=
    funext fun x ↦ by
      rw [weakProfileDensity_add Ubar U φ x, profilePerturbationDensity]
      ring
  rw [hfun]
  exact ⟨h3.sub h1, by rw [integral_sub h3 h1, h4, h2, zero_sub]⟩

namespace Profile

/-- **The data of Section 4.3**: the finite-rank correction of the profile equation at `Ū`,
in the whole space and on every ball `B(0, ρ)`, `ρ ≥ ρ₀` ("We require `R` sufficiently large so
that `Ω ⊂ B_R(0)`", p. 34).

The whole-space part is the family `qⱼ = λ̄ⱼ⁻¹ Q ψ̄ⱼ 1_Ω`, the fields `φ̄ⱼ` and the right sides
`fⱼ = Q ψ̄ⱼ + rⱼ` of (4.13). The ball part is what the map (4.27) needs on `H¹_R`: the restriction
of `Ū`, the compact inclusion into `L⁴`, the restrictions of `qⱼ`, `φ̄ⱼ`, `∇φ̄ⱼ`, `fⱼ`, the maps
`w ↦ w + G^U w` and `w ↦ ∇(G^U w)`, the bilinear form (4.29) without its transport term, and
the load of the residual `E_U`. -/
structure BallProblems (F : Type*) [Fintype F] (Ubar EU : ℝ^3 → ℝ^3) (ρ₀ : ℝ) where
  /-- The fields `qⱼ = λ̄ⱼ⁻¹ Q ψ̄ⱼ`, extended by zero from `Ω`, in `L²(ℝ³)³`. -/
  q : F → M
  /-- The fields `φ̄ⱼ ∈ H¹(ℝ³)³` of (4.13). -/
  Φ : F → H
  /-- The right sides `Q ψ̄ⱼ + rⱼ` of (4.13). -/
  f : F → ℝ^3 → ℝ^3
  /-- "By construction, `φ̄ⱼ` and thus `U₂` are divergence-free" (p. 34). -/
  divergenceFree : ∀ j, Stationary.divergenceCLM (Φ j) = 0
  /-- The fields `φ̄ⱼ` are in the even axisymmetric class. -/
  even : ∀ j, Φ j ∈ evenSectorH1
  /-- **(4.13)**: `L^U φ̄ⱼ = Π(Q ψ̄ⱼ + rⱼ)`, tested with the even divergence-free test fields. -/
  inverseField_eq : ∀ j φ, IsSolenoidalTestField φ → IsEvenAxisymmetric φ →
    ∫ x, ⟪Stationary.representative (Φ j) x, profileAdjoint Ubar φ x⟫ = ∫ x, ⟪f j x, φ x⟫
  /-- The restriction of `Ū` to the ball, in `W^{1,∞}`. -/
  background : ∀ ρ : ℝ, Fin 3 → W^{1,∞}(Metric.ball (0 : ℝ^3) ρ)
  /-- The restriction represents `Ū`. -/
  background_ae : ∀ ρ, ρ₀ ≤ ρ → ∀ i,
    (((background ρ i : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ))
      (baseIndex 3 1) : DerivLp 3 ∞ (Metric.ball (0 : ℝ^3) ρ)) : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
        (Metric.ball (0 : ℝ^3) ρ)] fun x ↦ Ubar x i
  /-- `div Ū = 0` on the ball. -/
  background_div : ∀ ρ, ρ₀ ≤ ρ →
    ∑ i, (background ρ i : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ))
      (singleDerivIndex 3 i) = 0
  /-- The inclusion of `H¹₀` of the ball into `L⁴`. -/
  inclusion : ∀ ρ : ℝ,
    H¹₀(Metric.ball (0 : ℝ^3) ρ) →L[ℝ] DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ)
  /-- The inclusion does not change the function. -/
  inclusion_ae : ∀ ρ, ρ₀ ≤ ρ → ∀ u,
    (inclusion ρ u : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ)]
      (baseCoordCLM u : ℝ^3 → ℝ)
  /-- The inclusion is injective. -/
  inclusion_injective : ∀ ρ, ρ₀ ≤ ρ → Function.Injective (inclusion ρ)
  /-- The inclusion is compact (Rellich–Kondrachov). -/
  inclusion_compact : ∀ ρ, ρ₀ ≤ ρ → IsCompactOperator (inclusion ρ)
  /-- The map `w ↦ w + G^U w` on the `L⁴` fields of the ball. -/
  reconstruction : ∀ ρ : ℝ, PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ)) →L[ℝ]
    PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ))
  /-- The map `w ↦ ∇(G^U w)` from the `L⁴` fields of the ball to `L²` matrices. -/
  correctionGradient : ∀ ρ : ℝ,
    PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 4 (Metric.ball (0 : ℝ^3) ρ)) →L[ℝ]
      PiLp 2 (fun _ : Fin 3 × Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ))
  /-- The bilinear form `⟨L₁^U f + (L₂^U - L_ap^U) f, g⟩` of (4.29) on the ball. -/
  profileForm : ∀ ρ : ℝ, (Vb ρ) →L[ℝ] StrongDual ℝ (Vb ρ)
  /-- The restrictions of the `qⱼ` to the ball. -/
  qB : ∀ ρ : ℝ, F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ))
  /-- The restrictions of the `φ̄ⱼ` to the ball. -/
  φB : ∀ ρ : ℝ, F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ))
  /-- The restrictions of the `fⱼ` to the ball. -/
  fB : ∀ ρ : ℝ, F → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ))
  /-- The restrictions of the `∇φ̄ⱼ` to the ball, in `L²`. -/
  gradB : ∀ ρ : ℝ, F → PiLp 2 (fun _ : Fin 3 × Fin 3 ↦ DerivLp 3 2 (Metric.ball (0 : ℝ^3) ρ))
  /-- The restrictions of the `∇φ̄ⱼ` to the ball, in `L^∞`. -/
  gradTop : ∀ ρ : ℝ, F →
    PiLp 2 (fun _ : Fin 3 × Fin 3 ↦ DerivLp 3 ∞ (Metric.ball (0 : ℝ^3) ρ))
  /-- `qB` represents `q`. -/
  qB_ae : ∀ ρ, ρ₀ ≤ ρ → ∀ j i, (qB ρ j i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
    (Metric.ball (0 : ℝ^3) ρ)] (q j i : ℝ^3 → ℝ)
  /-- `φB` represents `φ̄`. -/
  φB_ae : ∀ ρ, ρ₀ ≤ ρ → ∀ j i, (φB ρ j i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
    (Metric.ball (0 : ℝ^3) ρ)] fun x ↦ Stationary.representative (Φ j) x i
  /-- `gradB` represents `∇φ̄`. -/
  gradB_ae : ∀ ρ, ρ₀ ≤ ρ → ∀ j k i, (gradB ρ j (k, i) : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
    (Metric.ball (0 : ℝ^3) ρ)] fun x ↦ Stationary.gradientRepresentative (Φ j) x k i
  /-- `fB` represents `f`. -/
  fB_ae : ∀ ρ, ρ₀ ≤ ρ → ∀ j i, (fB ρ j i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
    (Metric.ball (0 : ℝ^3) ρ)] fun x ↦ f j x i
  /-- `gradTop` and `gradB` are the same functions. -/
  gradTop_ae : ∀ ρ, ρ₀ ≤ ρ → ∀ j ki, (gradB ρ j ki : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
    (Metric.ball (0 : ℝ^3) ρ)] gradTop ρ j ki
  /-- **(4.26)** on the ball: the reconstruction of a field of the class is `U₁ + G^U U₁`. -/
  reconstruction_ae : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ evenSector ρ, ∀ i,
    (reconstruction ρ (solenoidalL4Embedding (inclusion ρ) u) i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
      (Metric.ball (0 : ℝ^3) ρ)] ((solenoidalMassCoordinates u +
        ∑ j, ⟪qB ρ j, solenoidalMassCoordinates u⟫ • φB ρ j) i : ℝ^3 → ℝ)
  /-- The gradient of the correction of a field of the class is `∇(G^U U₁)`. -/
  correctionGradient_eq : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ evenSector ρ,
    correctionGradient ρ (solenoidalL4Embedding (inclusion ρ) u) =
      ∑ j, ⟪qB ρ j, solenoidalMassCoordinates u⟫ • gradB ρ j
  /-- **(4.22)** and (4.29): the form is `⟨L^U f, g⟩ - ⟨L_ap^U f, g⟩`, with
  `-⟨L_ap^U f, g⟩ = ∑ⱼ λ̄ⱼ⁻¹ ⟨f, Q ψ̄ⱼ⟩_Ω ⟨Q ψ̄ⱼ + rⱼ, g⟩`. -/
  profileForm_eq : ∀ ρ, ρ₀ ≤ ρ → ∀ u v, profileForm ρ u v =
    similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball (background ρ) 0
      (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
      ∑ j, ⟪qB ρ j, solenoidalMassCoordinates u⟫ * ⟪fB ρ j, solenoidalMassCoordinates v⟫
  /-- The advecting field `U₁ + G^U U₁` as an `H¹` field of the ball. -/
  advecting : ∀ ρ : ℝ, (Vb ρ) → Fin 3 → H¹(Metric.ball (0 : ℝ^3) ρ)
  /-- The advecting field is the reconstruction. -/
  advecting_ae : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ evenSector ρ, ∀ i,
    (reconstruction ρ (solenoidalL4Embedding (inclusion ρ) u) i : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
      (Metric.ball (0 : ℝ^3) ρ)] (wkpBaseCoordinateCLM (advecting ρ u i) : ℝ^3 → ℝ)
  /-- The advecting field is divergence-free, which gives the cancellation (4.28). -/
  advecting_div : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ evenSector ρ, negativeDivergence (advecting ρ u) = 0
  /-- The load `g ↦ -⟨E_U, g⟩` of the residual on the ball. -/
  load : ∀ ρ : ℝ, StrongDual ℝ (Vb ρ)
  /-- The load is the integral of `-E_U · g` over the ball. -/
  load_eq : ∀ ρ, ρ₀ ≤ ρ → ∀ v : Vb ρ, load ρ v =
    -∫ x in Metric.ball (0 : ℝ^3) ρ, ⟪EU x, (ZeroBoundaryVectorSpace.toLp
      (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) : ℝ^3 → ℝ^3) x⟫

variable {F : Type*} [Fintype F] {Ubar EU : ℝ^3 → ℝ^3} {ρ₀ : ℝ}

/-- **The map `G^U`** of (4.26): `G^U U₁ = ∑ⱼ λ̄ⱼ⁻¹ ⟨U₁, Q ψ̄ⱼ⟩_Ω φ̄ⱼ`, on `H¹(ℝ³)³`. -/
def BallProblems.G (P : BallProblems F Ubar EU ρ₀) : H →L[ℝ] H :=
  finiteRankCorrection P.q P.Φ

/-- **The correction `U₁` of Proposition 1** (Section 4.3, (4.39) and "Taking weak limits").
Under Assumption 6, with the coercivity (4.23), the residual bound (4.65) and the bounds (4.84)
to (4.86) on every ball, there is an even divergence-free `U₁ ∈ H¹(ℝ³)³` in the weighted energy
ball `η_U ‖U₁‖² + ‖∇U₁‖² ≤ R_U²`, with `η_U = a / b` and `R_U` of (4.35), such that
`U = U₁ + G^U U₁` satisfies (1.16). Every bound of `p ‖u‖ + q ‖∇u‖`, `p, q ≥ 0`, that the fixed
points (4.39) on the balls share holds for `U₁`. -/
theorem exists_correction (P : BallProblems F Ubar EU ρ₀) (hUbar : IsEvenAxisymmetric Ubar)
    (hUbarm : AEStronglyMeasurable Ubar volume)
    (hUbar2 : LocallyIntegrable (fun x ↦ ‖Ubar x‖ ^ 2) volume)
    (hres : WeakProfileResidual Ubar EU)
    {η₁ M₁ M₂ ΘQ G I εU a b : ℝ} (h6 : ProfileBoundedMapping η₁ M₁ M₂ (M3 ΘQ G I) εU a b)
    (hεU : 0 ≤ εU) (hΘQ : 0 ≤ ΘQ) (hG : 0 ≤ G) (hI : 0 ≤ I)
    (h423 : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ evenSector ρ,
      (1 / 4 - η₁ - M₂) *
          ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        (1 - M₁) *
          ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
            P.profileForm ρ u u)
    (h465 : ∀ ρ, ρ₀ ≤ ρ → ∀ v ∈ evenSector ρ, |P.load ρ v| ≤
      εU * ‖ZeroBoundaryVectorSpace.toLp (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖)
    (h484 : ∀ ρ, ρ₀ ≤ ρ → ∀ c : F → ℝ,
      c ⬝ᵥ (Matrix.gram ℝ (P.qB ρ)) *ᵥ c ≤ ΘQ * ∑ j, c j ^ 2)
    (h486 : ∀ ρ, ρ₀ ≤ ρ →
      ∑ j, ‖ContinuousLinearMap.l2MatrixTransport (P.gradTop ρ j)‖ ^ 2 ≤ G ^ 2)
    (h485 : ∀ ρ, ρ₀ ≤ ρ → ∑ i, ∑ j,
      ‖ContinuousLinearMap.l2MatrixTransport (P.gradTop ρ j) (P.φB ρ i)‖ ^ 2 ≤ I ^ 2) :
    ∃ U₁ ∈ evenSectorH1,
      a / b * ‖Stationary.massCLM U₁‖ ^ 2 + ‖Stationary.gradientCLM U₁‖ ^ 2 ≤
        RU a b (M3 ΘQ G I) εU ^ 2 ∧
      (∀ bound : ℝ → ℝ → ℝ,
        (∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ evenSector ρ,
          a / b * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
            ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
              RU a b (M3 ΘQ G I) εU ^ 2 →
          (∀ v ∈ evenSector ρ, P.profileForm ρ u v +
            IncompressibleFlow.l4Convection (P.inclusion ρ)
              (P.reconstruction ρ (solenoidalL4Embedding (P.inclusion ρ) u))
              (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
            ContinuousLinearMap.transportPairing
              (P.reconstruction ρ (solenoidalL4Embedding (P.inclusion ρ) u))
              (P.correctionGradient ρ (solenoidalL4Embedding (P.inclusion ρ) u))
              (solenoidalL4Embedding (P.inclusion ρ) v) =
            -∫ x in Metric.ball (0 : ℝ^3) ρ, ⟪EU x, (ZeroBoundaryVectorSpace.toLp
              (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) : ℝ^3 → ℝ^3) x⟫) →
          ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
            p * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ +
              q * ‖ZeroBoundaryVectorSpace.gradient
                (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ≤ bound p q) →
        ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
          p * ‖Stationary.massCLM U₁‖ + q * ‖Stationary.gradientCLM U₁‖ ≤ bound p q) ∧
      Stationary.divergenceCLM U₁ = 0 ∧
      ProfilePerturbationEquation Ubar EU (Stationary.representative (U₁ + P.G U₁)) := by
  have ha := h6.a_pos
  have hb := h6.b_pos
  have hη : 0 < a / b := div_pos ha hb
  obtain ⟨w, hwS, hwball, hwfam, hwdiv, -, hweq⟩ :=
    exists_weakProfileEquation_of_weighted_ball hUbar hUbarm hUbar2
      (fun φ hφ _ ↦ (hres φ hφ).2) P.q P.Φ P.f P.divergenceFree P.even P.inverseField_eq ρ₀
      P.background P.background_ae P.background_div P.inclusion P.inclusion_ae P.reconstruction
      P.correctionGradient P.profileForm P.qB P.φB P.fB P.gradB P.qB_ae P.φB_ae P.gradB_ae
      P.fB_ae P.reconstruction_ae P.correctionGradient_eq P.profileForm_eq
      P.inclusion_injective P.inclusion_compact P.advecting P.advecting_ae P.advecting_div
      P.gradTop P.gradTop_ae P.load P.load_eq ha hb hη (le_of_eq (div_mul_cancel₀ a hb.ne'))
      (RU_nonneg ha.le hεU) hΘQ hG hI h484 h486 h485
      (fun ρ hρ u hu ↦ le_trans (add_le_add
        (mul_le_mul_of_nonneg_right h6.a_le (sq_nonneg _))
        (mul_le_mul_of_nonneg_right h6.b_le (sq_nonneg _))) (h423 ρ hρ u hu))
      h465 (le_of_eq (RU_root ha hb h6.M4_pos.le))
  exact ⟨w, hwS, hwball, hwfam, hwdiv, ProfilePerturbationEquation.of_weakProfileEquation hres hweq⟩

/-- **Proposition 1 (Exact self-similar profile)**, p. 6, with the constant
`C = 2 (1 + Θ_φ) / a` of "`‖U‖_{L²} ≲ ε_U`". Under Assumption 6, with the weak residual equation
of `Ū`, the coercivity (4.23), the residual bound (4.65), the bounds (4.84) to (4.86) and a
bound `Θ_φ` of the map `G^U` in `L²` ((4.21), (4.79)), there is a divergence-free `U ∈ H¹(ℝ³)³`
that satisfies (1.16), with `‖U‖_{L²} ≤ 2 (1 + Θ_φ) / a · ε_U`.

`U = U₁ + G^U U₁` for the correction of `exists_correction`. The weighted ball gives
`‖U₁‖ ≤ R_U / √η_U = 2 ε_U / (a + √M₄) ≤ 2 ε_U / a`, and `‖U‖ ≤ (1 + Θ_φ) ‖U₁‖` is the first
bound of (4.44).

The data `P` carry a restriction of `Ū` to every ball in `W^{1,∞}`, so `Ū` is locally
Lipschitz. This is stronger than the `H²_loc` that Assumption 1 prints, at the origin only; the
candidates satisfy it (`exists_profilePerturbation_level` is the instance for one of them). -/
theorem exists_profilePerturbation (P : BallProblems F Ubar EU ρ₀) (hUbar : IsEvenAxisymmetric Ubar)
    (hUbarm : AEStronglyMeasurable Ubar volume)
    (hUbar2 : LocallyIntegrable (fun x ↦ ‖Ubar x‖ ^ 2) volume)
    (hres : WeakProfileResidual Ubar EU)
    {η₁ M₁ M₂ ΘQ G I εU a b Θφ : ℝ} (h6 : ProfileBoundedMapping η₁ M₁ M₂ (M3 ΘQ G I) εU a b)
    (hεU : 0 ≤ εU) (hΘQ : 0 ≤ ΘQ) (hG : 0 ≤ G) (hI : 0 ≤ I)
    (h423 : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ evenSector ρ,
      (1 / 4 - η₁ - M₂) *
          ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        (1 - M₁) *
          ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
            P.profileForm ρ u u)
    (h465 : ∀ ρ, ρ₀ ≤ ρ → ∀ v ∈ evenSector ρ, |P.load ρ v| ≤
      εU * ‖ZeroBoundaryVectorSpace.toLp (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖)
    (h484 : ∀ ρ, ρ₀ ≤ ρ → ∀ c : F → ℝ,
      c ⬝ᵥ (Matrix.gram ℝ (P.qB ρ)) *ᵥ c ≤ ΘQ * ∑ j, c j ^ 2)
    (h486 : ∀ ρ, ρ₀ ≤ ρ →
      ∑ j, ‖ContinuousLinearMap.l2MatrixTransport (P.gradTop ρ j)‖ ^ 2 ≤ G ^ 2)
    (h485 : ∀ ρ, ρ₀ ≤ ρ → ∑ i, ∑ j,
      ‖ContinuousLinearMap.l2MatrixTransport (P.gradTop ρ j) (P.φB ρ i)‖ ^ 2 ≤ I ^ 2)
    (hΘφ : 0 ≤ Θφ)
    (h479 : ∀ w : H, ‖Stationary.massCLM (P.G w)‖ ≤ Θφ * ‖Stationary.massCLM w‖) :
    ∃ U : H, ProfilePerturbation Ubar EU εU (2 * (1 + Θφ) / a) U := by
  have ha := h6.a_pos
  have hb := h6.b_pos
  have hη : 0 < a / b := div_pos ha hb
  obtain ⟨U₁, -, hball, -, hdiv, heq⟩ := exists_correction P hUbar hUbarm hUbar2 hres h6 hεU
    hΘQ hG hI h423 h465 h484 h486 h485
  refine ⟨U₁ + P.G U₁, ?_, heq, ?_⟩
  · rw [map_add, hdiv, zero_add]
    exact divergenceCLM_finiteRankCorrection P.divergenceFree U₁
  · -- `‖U₁‖ ≤ R_U / √η_U ≤ 2 ε_U / a`.
    have hsη : 0 < √(a / b) := Real.sqrt_pos.mpr hη
    have hs : 0 ≤ √(M4 a (M3 ΘQ G I) εU) := Real.sqrt_nonneg _
    have hRU : 0 ≤ RU a b (M3 ΘQ G I) εU := RU_nonneg ha.le hεU
    have hm : ‖Stationary.massCLM U₁‖ ≤ RU a b (M3 ΘQ G I) εU / √(a / b) := by
      rw [le_div_iff₀ hsη]
      refine abs_le_of_sq_le_sq' ?_ hRU |>.2
      rw [mul_pow, Real.sq_sqrt hη.le]
      nlinarith [sq_nonneg ‖Stationary.gradientCLM U₁‖]
    have hRUle : RU a b (M3 ΘQ G I) εU / √(a / b) ≤ 2 * εU / a := by
      have hrw : RU a b (M3 ΘQ G I) εU / √(a / b) =
          2 * εU / (a + √(M4 a (M3 ΘQ G I) εU)) := by
        unfold RU
        field_simp
      rw [hrw]
      exact div_le_div_of_nonneg_left (by positivity) ha (by linarith)
    have hΘφ0 : 0 ≤ 1 + Θφ := by linarith
    calc
      ‖Stationary.massCLM (U₁ + P.G U₁)‖ ≤
          ‖Stationary.massCLM U₁‖ + ‖Stationary.massCLM (P.G U₁)‖ := by
        rw [map_add]
        exact norm_add_le _ _
      _ ≤ (1 + Θφ) * ‖Stationary.massCLM U₁‖ := by linarith [h479 U₁]
      _ ≤ (1 + Θφ) * (2 * εU / a) := mul_le_mul_of_nonneg_left (hm.trans hRUle) hΘφ0
      _ = 2 * (1 + Θφ) / a * εU := by ring

end Profile

end NavierStokes.Nonuniqueness.Exact
