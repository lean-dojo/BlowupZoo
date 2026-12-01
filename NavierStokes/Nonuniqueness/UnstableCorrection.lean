/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.Incompressible.Operators
public import PDE.Fluid.NavierStokes.Nonuniqueness.Symmetry
public import PDE.Fluid.NavierStokes.Nonuniqueness.WeakEquations
public import PDE.Spaces.Sobolev.GraphSpace.Local.Definitions

/-!
# The statement of Theorem 2 of Hou, Wang and Yang

Theorem 2 of arXiv:2509.25116v3 asserts a weak solution `(Ũ, ṽ, λ̃)` of the system (1.12),

`-½ Ũ - ½ ξ·∇Ũ + Π(Ũ·∇Ũ) - ΔŨ = 0`,
`-½ ṽ - ½ ξ·∇ṽ + Π(Ũ·∇ṽ + ṽ·∇Ũ) - Δṽ = λ̃ ṽ`, `λ̃ < 0`,
`div Ũ = 0`, `div ṽ = 0`,

with `Ũ ∈ H¹_loc` and `ṽ ∈ H¹`. `HasUnstableCorrection Ubar r₀ r₁ s₀ s₁ s₂` states it in the
quantitative form of Proposition 1, around a candidate profile `Ubar`: the exact profile is
`Ũ = Ubar + w₁ + w₂` with divergence-free `w₁, w₂ ∈ H¹(ℝ^3; ℝ^3)`, split as in (4.26) of the
paper, where `w₁` is the fixed point of Section 4.3 and `w₂ = G w₁` its finite-rank
reconstruction. The part `w₁` has mass and gradient norms at most `r₀` and `r₁`; the part `w₂`
has `L²` norm at most `s₀` and, almost everywhere, pointwise norm at most `s₁` and pointwise
Frobenius norm of the gradient at most `s₂`. The radii `r₀`, `r₁` bound `w₁` only. The profile
is even axisymmetric and the eigenfunction odd axisymmetric, as in Section 1.3 of the paper. The
eigenvalue appears as `μ = -λ̃ > 0`, and the Leray projections are removed by testing with
divergence-free fields (`Nonuniqueness.WeakProfileEquation`, `Nonuniqueness.WeakEigenEquation`).

The statement asserts an unstable eigenvalue without the closeness estimate
`‖v‖ + |λ| ≲ εᵛ` of Proposition 2, so it does not refer to the published approximate
eigenpair.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Theorem 2 and equation (1.12), with the bounds of Proposition 1.
-/

@[expose] public section

open MeasureTheory
open scoped Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness

set_option linter.missingDocs true

/-- Theorem 2 of Hou, Wang and Yang (arXiv:2509.25116v3) with the bounds of Proposition 1,
around the candidate `Ubar`.

There are divergence-free `w₁, w₂ ∈ H¹(ℝ^3; ℝ^3)` with `‖w₁‖_{L²} ≤ r₀`, `‖∇w₁‖_{L²} ≤ r₁`,
`‖w₂‖_{L²} ≤ s₀`, `|w₂| ≤ s₁` and `|∇w₂| ≤ s₂` almost everywhere (the gradient in the pointwise
Frobenius norm), such that `Ũ = Ubar + w₁ + w₂` is distributionally divergence-free, lies in
`H¹_loc`, is even axisymmetric and weakly solves the profile equation (the first and third lines
of (1.12)), and there are `μ > 0` and a nonzero divergence-free odd axisymmetric
`v ∈ H¹(ℝ^3; ℝ^3)` solving the weak eigenvalue equation `L_Ũ v = μ v` (the second and fourth
lines of (1.12), with `λ̃ = -μ < 0`).

The divergence and `H¹_loc` conditions on `Ũ` are part of the theorem because the candidate
`Ubar` is a parameter: they are the equation `div Ũ = 0` of (1.12) and the regularity
`Ũ ∈ H¹_loc` that Theorem 2 asserts. -/
def HasUnstableCorrection (Ubar : ℝ^3 → ℝ^3) (r₀ r₁ s₀ s₁ s₂ : ℝ) : Prop :=
  ∃ w₁ w₂ : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)),
    Stationary.divergenceCLM w₁ = 0 ∧ Stationary.divergenceCLM w₂ = 0 ∧
    ‖Stationary.massCLM w₁‖ ≤ r₀ ∧ ‖Stationary.gradientCLM w₁‖ ≤ r₁ ∧
    ‖Stationary.massCLM w₂‖ ≤ s₀ ∧
    (∀ᵐ x ∂volume, ‖Stationary.representative w₂ x‖ ≤ s₁) ∧
    (∀ᵐ x ∂volume, √(∑ i, ∑ j, Stationary.gradientRepresentative w₂ x i j ^ 2) ≤ s₂) ∧
    Nonuniqueness.IsEvenAxisymmetric (Ubar + Stationary.representative (w₁ + w₂)) ∧
    Nonuniqueness.WeakProfileEquation (Ubar + Stationary.representative (w₁ + w₂)) ∧
    IncompressibleFlow.DistributionallyDivergenceFree
      (Ubar + Stationary.representative (w₁ + w₂)) ∧
    (∀ i : Fin 3, SobolevSpace.GraphSpace.IsLocallyWkpOn 1 2 Set.univ
      (fun x ↦ (Ubar + Stationary.representative (w₁ + w₂)) x i)) ∧
    ∃ μ : ℝ, 0 < μ ∧ ∃ v : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)), v ≠ 0 ∧
      Stationary.divergenceCLM v = 0 ∧
      Nonuniqueness.IsOddAxisymmetric (Stationary.representative v) ∧
      Nonuniqueness.WeakEigenEquation (Ubar + Stationary.representative (w₁ + w₂)) μ v

/-- `HasUnstableCorrection` from its analytic parts. The divergence and local `H¹` conditions on
`Ubar + w₁ + w₂` follow from those of the candidate `Ubar` and from `div w₁ = div w₂ = 0`, so
the remaining inputs are the bounds of the two parts, the symmetry and weak equation of the
profile, and the unstable eigenvalue. -/
theorem HasUnstableCorrection.of_correction {Ubar : ℝ^3 → ℝ^3} {r₀ r₁ s₀ s₁ s₂ : ℝ}
    (hdiv : IncompressibleFlow.DistributionallyDivergenceFree Ubar)
    (hloc : ∀ i : Fin 3, SobolevSpace.GraphSpace.IsLocallyWkpOn 1 2 Set.univ
      (fun x ↦ Ubar x i))
    (w₁ w₂ : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))) (hw₁ : Stationary.divergenceCLM w₁ = 0)
    (hw₂ : Stationary.divergenceCLM w₂ = 0)
    (hmass : ‖Stationary.massCLM w₁‖ ≤ r₀) (hgradient : ‖Stationary.gradientCLM w₁‖ ≤ r₁)
    (hmass₂ : ‖Stationary.massCLM w₂‖ ≤ s₀)
    (hsup₂ : ∀ᵐ x ∂volume, ‖Stationary.representative w₂ x‖ ≤ s₁)
    (hgradient₂ : ∀ᵐ x ∂volume,
      √(∑ i, ∑ j, Stationary.gradientRepresentative w₂ x i j ^ 2) ≤ s₂)
    (heven : Nonuniqueness.IsEvenAxisymmetric (Ubar + Stationary.representative (w₁ + w₂)))
    (hprofile : Nonuniqueness.WeakProfileEquation (Ubar + Stationary.representative (w₁ + w₂)))
    (heigen : ∃ μ : ℝ, 0 < μ ∧ ∃ v : PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3)), v ≠ 0 ∧
      Stationary.divergenceCLM v = 0 ∧
      Nonuniqueness.IsOddAxisymmetric (Stationary.representative v) ∧
      Nonuniqueness.WeakEigenEquation (Ubar + Stationary.representative (w₁ + w₂)) μ v) :
    HasUnstableCorrection Ubar r₀ r₁ s₀ s₁ s₂ := by
  have hw : Stationary.divergenceCLM (w₁ + w₂) = 0 := by rw [map_add, hw₁, hw₂, add_zero]
  exact ⟨w₁, w₂, hw₁, hw₂, hmass, hgradient, hmass₂, hsup₂, hgradient₂, heven, hprofile,
    hdiv.add (Stationary.distributionallyDivergenceFree_representative hw),
    fun i ↦ (hloc i).add (Stationary.isLocallyWkpOn_representative (w₁ + w₂) i), heigen⟩

end NavierStokes.Nonuniqueness
