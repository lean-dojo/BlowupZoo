/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.FiniteRank.Lemmas
public import PDE.Fluid.NavierStokes.CompensatedCapture

/-!
# The linear estimate (4.23) of Hou, Wang and Yang

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, p. 34:

> By Lemma 3 and the coercivity of `L₁^U` in (4.5), we have the linear estimate:
> `⟨L₁^U U₁ + (L₂^U - L_ap^U) U₁, U₁⟩ ⩾ (¼ - η₁ - M₂^U) ‖U₁‖²_{L²} + (1 - M₁^U) ‖∇U₁‖²_{L²}` (4.23).
> This verifies (3.20).

## Motivation

The bilinear form of the profile map is `L₁^U + (L₂^U - L_ap^U)`. Which coercivity does it keep
once the compact part is replaced by its finite-rank approximation?

## The idea

`L₁^U + L₂^U` is the linearization at `Ū` without compensation, and `-L_ap^U` is the finite-rank
term `∑ⱼ λ̄ⱼ⁻¹ ⟨·, Q ψ̄ⱼ⟩_Ω ⟨Q ψ̄ⱼ + rⱼ, ·⟩`. Adding and subtracting `⟨Q U₁, U₁⟩`, the form is the
compensated form `⟨L₁^U U₁, U₁⟩`, at least `(¼ - η₁) ‖U₁‖² + ‖∇U₁‖²` by (4.5), minus
`I₁ + I₂ + I₃ = -⟨(L₂^U - L_ap^U) U₁, U₁⟩`, which Lemma 3 bounds by `M₁ ‖∇U₁‖² + M₂ ‖U₁‖²`.

## Main results

* `Profile.le_finiteRankForm` (all settings of Section 4.2, all bounded open sets, all backgrounds):
  (4.23) for a zero-boundary divergence-free field `u`, given the field `g` over `Ω` that represents
  it in the setting of Lemma 3.

## Readings

* The field `u` lives on a bounded open set that contains `Ω`, and `g` is its restriction to
  `Ω` as an element of the space of the setting. The four hypotheses `hQ`, `hq`, `hf`, `hgrad`,
  `hmass` say that the forms of the setting compute the pairings of `u`: this is what "the
  fields `Q ψ̄ⱼ` are extended by zero from `Ω`" amounts to.
* (4.71) is the hypothesis `h471`, pointwise almost everywhere: the quadratic form of
  `∇Ū + Q` is at least `-η₁`.

## Relations

Combines `FiniteRank.Setting.abs_capture_sub_residual_le` with
`NavierStokes.similarityPrincipalForm_zero_add_finiteRank_ge`, which is (4.5) of PDEAtlas
(`similarityPrincipalForm_lower_bound`) after the capture. The result is the hypothesis `h423`
of `Profile.exists_correction` and `Profile.exists_profilePerturbation`.

## What stays open

The identification of the forms of the setting with the pairings on the ball, for the fields of
the November data.
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal RealInnerProductSpace Sobolev

namespace NavierStokes.Nonuniqueness.Exact.Profile

set_option linter.missingDocs true

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] {N m : ℕ}
  {D : Set (ℝ^3)}

local notation "Vσ" => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := D))

/-- **The linear estimate (4.23)**, p. 34. In a setting of Section 4.2 with the constants
`K₅`, `K₆`, `Θ_r` of Lemma 3, let `Ū` be divergence-free with the compensation (4.71) on a
bounded open set `D`, and let `u` be a divergence-free zero-boundary field on `D` that the field
`g` of the setting represents. Then

`(¼ - η₁ - M₂) ‖u‖² + (1 - M₁) ‖∇u‖² ≤ ⟨L^U u, u⟩ - ⟨L_ap^U u, u⟩`,

where `⟨L^U u, u⟩` is the similarity form at `Ū` without compensation and
`-⟨L_ap^U u, u⟩ = ∑ⱼ ⟪qⱼ, u⟫ ⟪fⱼ, u⟫` with `qⱼ = λ̄ⱼ⁻¹ Q ψ̄ⱼ`, `fⱼ = Q ψ̄ⱼ + rⱼ`. The compensated
form is bounded below by (4.5), and what the finite-rank term does not capture of `⟨Q u, u⟩`
is `I₁ + I₂ + I₃`, bounded by Lemma 3. -/
theorem le_finiteRankForm (S : FiniteRank.Setting X N m) (hG : S.gramDefect < 1) (hε₄ : S.ε₄ < 1)
    (hη₂ : 0 ≤ S.η₂) {K₅ K₆ Θr η₁ : ℝ} (hK₅ : S.IsApproximationRate K₅) (hK₆ : S.IsK6 K₆)
    (hK₅0 : 0 ≤ K₅) (hK₆0 : 0 ≤ K₆) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b : Fin 3 → W^{1,∞}(D)) (Q : Fin 3 → Fin 3 → DerivLp 3 ∞ D)
    (hdiv : ∑ i, (b i : WkpAmbientOn 3 1 ∞ D) (singleDerivIndex 3 i) = 0)
    (h471 : ∀ᵐ x ∂domainMeasure 3 D, ∀ v : Fin 3 → ℝ,
      -η₁ * (∑ k, (v k) ^ 2) ≤
        ∑ k, ∑ j, ((b k : WkpAmbientOn 3 1 ∞ D) (singleDerivIndex 3 j) + Q k j) x * v j * v k)
    (q f : Fin m → PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 D)) (u : Vσ) (g : X) (ρ : Fin m → ℝ)
    (hQ : (∑ k, ∑ j, ⟪Q k j • baseCoordCLM ((u : H¹₀(D; ℝ^3)) j),
      baseCoordCLM ((u : H¹₀(D; ℝ^3)) k)⟫) = S.Q g g)
    (hq : ∀ j, ⟪q j, solenoidalMassCoordinates u⟫ = S.Q g (S.mode j) / S.eigenvalue j)
    (hf : ∀ j, ⟪f j, solenoidalMassCoordinates u⟫ = S.Q g (S.mode j) + ρ j)
    (hgrad : S.dirichlet g g ≤ ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(D; ℝ^3))‖ ^ 2)
    (hmass : S.mass g g ≤ ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(D; ℝ^3))‖ ^ 2)
    (hΘ : |∑ j, S.Q g (S.mode j) * ρ j / S.eigenvalue j| ≤
      Θr * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(D; ℝ^3))‖ ^ 2) :
    (1 / 4 - η₁ - M2 S.η₂ (M1 K₅ K₆ S.ε₄) S.ε₃ S.lamQ Θr) *
        ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(D; ℝ^3))‖ ^ 2 +
      (1 - M1 K₅ K₆ S.ε₄) * ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(D; ℝ^3))‖ ^ 2 ≤
      similarityPrincipalForm hD hDb b 0 (u : H¹₀(D; ℝ^3)) (u : H¹₀(D; ℝ^3)) +
        ∑ j, ⟪q j, solenoidalMassCoordinates u⟫ * ⟪f j, solenoidalMassCoordinates u⟫ := by
  have h3 := S.abs_capture_sub_residual_le hG hε₄ hη₂ hK₅ hK₆ hK₅0 hK₆0 g ρ hgrad hmass hΘ
  -- The finite-rank term in the forms of the setting.
  have hsum : ∑ j, ⟪q j, solenoidalMassCoordinates u⟫ * ⟪f j, solenoidalMassCoordinates u⟫ =
      ∑ j, S.Q g (S.mode j) ^ 2 / S.eigenvalue j +
        ∑ j, S.Q g (S.mode j) * ρ j / S.eigenvalue j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hq j, hf j]; ring
  have h := similarityPrincipalForm_zero_add_finiteRank_ge hD hDb b Q η₁ hdiv h471 q f
    (M₁ := M1 K₅ K₆ S.ε₄) (M₂ := M2 S.η₂ (M1 K₅ K₆ S.ε₄) S.ε₃ S.lamQ Θr) u (by
      rw [hQ, hsum]
      linarith [(abs_le.mp h3).2])
  norm_num at h ⊢
  linarith

end NavierStokes.Nonuniqueness.Exact.Profile
