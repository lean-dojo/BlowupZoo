/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Localized.Hessian
public import PDE.Fluid.Incompressible.HalfPlane.WeightedHessianDecay
public import BoussinesqBlowup.Boundary.Interfaces.Perturbation
public import BoussinesqBlowup.Boundary.Interfaces.Norms
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets

/-!
# The mixed derivative at the origin (Part I, (6.43) and Lemma 6.11)

## Motivation

The strain `u_x(0)` of a planar velocity is, up to the sign, the mixed second derivative of its
stream function at the origin. The stream function of an `X₁` source is only `C²` off the
boundary. In which sense does this derivative exist at the origin, and which integral of the
source is it? (step 2 of the Euler outline, the elliptic estimates, Part I, Lemma 6.11; question
`bb-steps`)

## The idea

The Boussinesq interfaces take the jet of a field at the origin as a limit from the open upper
half-plane: `mixedDerivAtOrigin g` is the limit of `∂₀∂₁g` at `0` within `{0 < x₁}`. The
quadrant potential of an `X₁` source is only `C²` off the boundary, so this is the convention
that applies to it. For a source of the weighted Hölder class of Lemma 6.11 the interior limit
of `∂₀∂₁Ψ` is the coefficient `c = (4/π) ∫_Q K₁ f` (`mixedCoefficient`), the quantity `Ψ_xy(0)`
of Part I (6.43) and Lemma 6.11, and the strain functional of the Boussinesq energy is
`c_ω(f) = -c`: the two sides are the same integral.

## Main results

* `mixedDerivAtOrigin_quadrantPotential`: for a source `f` of the weighted Hölder class of
  Lemma 6.11, `mixedDerivAtOrigin Ψ = mixedCoefficient f` for `Ψ = quadrantPotential f`, and
  `c_ω(f) = -mixedDerivAtOrigin Ψ` (all such sources and exponents).
* `strainAtOrigin_eq_neg_mixedCoefficient`: `c_ω(f) = -mixedCoefficient f`, with no
  integrability hypothesis (all functions `f`).
* `originLimit_eq_of_tendsto`: the interior limit at the origin of a function with a limit
  there; `upperHalfPlane_eq_setOf`, `Boussinesq.neBot_upperHalfPlane`: the open upper half-plane
  of the Boussinesq interfaces and its limit point `0`.

## Relations

The interior limits `originLimit`, `mixedDerivAtOrigin` and the strain functional
`strainAtOrigin` are defined in the Boussinesq interfaces
(`BoussinesqBlowup/Boundary/Interfaces/Perturbation.lean`,
`BoussinesqBlowup/Boundary/Interfaces/Norms.lean`); the limit of the Hessian of the quadrant
potential is a general estimate of PDEAtlas. `HessianExpansion.lean` applies
`mixedDerivAtOrigin_quadrantPotential` to `X₁` sources
(`IsSource.mixedDerivAtOrigin_quadrantPotential`), `StrainComparison.lean` uses the identity of
the strain, and `Stability/JetScalars.lean` and `Stability/RemainderJets.lean` use
`originLimit_eq_of_tendsto`.

## What stays open

Nothing in this module.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.67), (6.30), (6.43), Lemma 6.11.
-/

@[expose] public noncomputable section

open Set Filter GreenFunction PotentialTheory.Planar Boussinesq.BoundaryBlowup
open scoped Topology

open PDE (contDiffAt_partialDeriv)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-- The open upper half-plane of the Boussinesq interfaces is `{x | 0 < x₁}`. -/
theorem upperHalfPlane_eq_setOf : Boussinesq.upperHalfPlane = {x : ℝ^2 | 0 < x 1} := by
  rw [Boussinesq.upperHalfPlane_eq_halfSpaceUpper]
  rfl

/-- The interior limit at the origin of a function with a limit there. -/
theorem originLimit_eq_of_tendsto {g : ℝ^2 → ℝ} {v : ℝ}
    (h : Tendsto g (𝓝[{x : ℝ^2 | 0 < x 1}] 0) (𝓝 v)) : originLimit g = v := by
  have := Boussinesq.neBot_upperHalfPlane
  rw [← upperHalfPlane_eq_setOf] at h
  exact h.limUnder_eq

variable {c S : ℝ} {ω φ : ℝ^2 → ℝ}

/-- **The strain functional is minus the mixed coefficient**: `c_ω(f) = -(4/π) ∫_Q K₁ f =
-mixedCoefficient f`, for every `f` (the two sides are the same Bochner integral). -/
theorem strainAtOrigin_eq_neg_mixedCoefficient (f : ℝ^2 → ℝ) :
    strainAtOrigin f = -IncompressibleFlow.mixedCoefficient f := by
  unfold strainAtOrigin IncompressibleFlow.mixedCoefficient
  have : (∫ y in Boussinesq.BoundaryBlowup.quadrant, strainKernel y * f y) =
      ∫ y in GreenFunction.quadrant, hessianKernel 0 1 y * f y := by
    congr 1
    funext y
    rw [strainKernel, hessianKernel_zero_one]
  rw [this]
  ring

/-- **The interior mixed derivative of the quadrant potential** (Part I, Lemma 6.11 and (6.43)):
for a source `f` of the weighted Hölder class of Lemma 6.11 (`|f(y)| ≤ M min(|y|^a, |y|^{-b})`,
`2 < a < 4`, `b > 0`, and the local Hölder bound with exponent `α`), `∂₀∂₁Ψ` has the limit
`c = mixedCoefficient f` at the origin from the open upper half-plane, so
`mixedDerivAtOrigin Ψ = c` and the strain `u_x(0) = c_ω(f) = -c`. -/
theorem mixedDerivAtOrigin_quadrantPotential {α a b γ ε M : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (ha : 2 < a) (ha4 : a < 4) (hb : 0 < b) (hγ : 0 ≤ γ) {f : ℝ^2 → ℝ}
    (hf : IncompressibleFlow.IsHolderVorticity α f)
    (hS : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ M * min (‖y‖ ^ a) (‖y‖ ^ (-b)))
    (hH : ∀ x : ℝ^2, x ≠ 0 → ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → ‖x - y‖ ≤ ‖x‖ / 2 →
      ‖x - z‖ ≤ ‖x‖ / 2 → |f y - f z| ≤ M * min (‖x‖ ^ γ) (‖x‖ ^ ε) * ‖y - z‖ ^ α) :
    mixedDerivAtOrigin (quadrantPotential f) = IncompressibleFlow.mixedCoefficient f ∧
      strainAtOrigin f = -mixedDerivAtOrigin (quadrantPotential f) := by
  have h := IncompressibleFlow.tendsto_hessian_quadrantPotential hα hα1 ha ha4 hb hγ hf hS hH 1 0
  simp only [one_ne_zero, ite_false, mul_one] at h
  have hm : mixedDerivAtOrigin (quadrantPotential f) = IncompressibleFlow.mixedCoefficient f :=
    originLimit_eq_of_tendsto h
  exact ⟨hm, by rw [hm, strainAtOrigin_eq_neg_mixedCoefficient]⟩

end Euler.BoundaryBlowup
