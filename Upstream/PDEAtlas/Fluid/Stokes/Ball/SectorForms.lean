/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Fluid.Stokes.Ball.BasisSector
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.OperatorMultiplication

/-!
# The mass form and the form of a matrix field on the sector spaces of a ball

## Motivation

The finite-rank approximation of Hou, Wang and Yang works with three forms on the fields over a
ball: the energy `⟨∇u, ∇v⟩ + η ⟨u, v⟩`, the mass `⟨u, v⟩` and `⟨u, Q v⟩` for a bounded symmetric
matrix field `Q`. `TailBound` has the first. What are the other two on the sector subspaces of
`H¹(B(0, R))³`, as continuous bilinear forms?

## The idea

The value map of the sector subspace into `L²(B(0, R); ℝ³)` is continuous, so the `L²` inner
product pulls back to the mass form. For a field `K` in `L∞` the multiplication `mulL2 K` is
continuous on `L²`, and `⟪K u, v⟫` pulls back in the same way. Symmetry and the bounds
`c M ≤ ⟨K ·, ·⟩ ≤ C M` come from the pointwise statements about `K`.

## Main results

All of them hold for every radius, both sectors and every `K ∈ L∞` (scope: all).

* `sectorMassForm`, `sectorMassForm_apply`, `sectorEnergyForm_eq_add_mass`,
  `sectorEnergyForm_self_nonneg`.
* `sectorOperatorForm`, `sectorOperatorForm_apply`, `sectorOperatorForm_eq_integral`,
  `sectorOperatorForm_symm`, `le_sectorOperatorForm_self`, `sectorOperatorForm_self_le`.
* `sectorValue_smoothSectorField_ae`, `sectorOperatorForm_smoothSectorField`: on smooth sector
  fields the form of `K` is the integral of `⟪K(x) ψ(x), ψ'(x)⟫` over the ball.

## Relations

Level 8 of BlowupZoo has the same constructions at `R = 32` with `K` the published compensation
matrix, `ballMassForm` and `ballCompensationForm`
(`NavierStokes/Nonuniqueness/Ball/SectorCapture.lean`). The equality with them is not stated.
`NavierStokes.Nonuniqueness.Exact.Ball.EigenTable.setting` builds the setting of Section 4.2.1
of arXiv:2509.25116v3 from the forms of this module.

## What stays open

Nothing.
-/

@[expose] public noncomputable section

open MeasureTheory PDE.Analysis
open scoped ENNReal RealInnerProductSpace

namespace PDE.Fluid.Stokes.Ball

variable {R : ℝ} {odd : Bool}

/-- The mass form `M(u, v) = ∫_{B(0,R)} ⟪u, v⟫` on the sector subspace. -/
def sectorMassForm (R : ℝ) (odd : Bool) :
    sectorSubmodule R odd →L[ℝ] StrongDual ℝ (sectorSubmodule R odd) :=
  (innerSL ℝ).bilinearComp (sectorValue R odd) (sectorValue R odd)

/-- The mass form is the `L²` inner product of the values. -/
theorem sectorMassForm_apply (u v : sectorSubmodule R odd) :
    sectorMassForm R odd u v = ⟪sectorValue R odd u, sectorValue R odd v⟫ := by
  simp [sectorMassForm]

/-- The energy form is the gradient form plus `η` times the mass form. -/
theorem sectorEnergyForm_eq_add_mass (η : ℝ) (u v : sectorSubmodule R odd) :
    sectorEnergyForm R η odd u v = sectorEnergyForm R 0 odd u v + η * sectorMassForm R odd u v := by
  rw [sectorEnergyForm_eq_zero_add, sectorMassForm_apply]

/-- The energy form with a nonnegative weight is positive semidefinite. -/
theorem sectorEnergyForm_self_nonneg {η : ℝ} (hη : 0 ≤ η) (u : sectorSubmodule R odd) :
    0 ≤ sectorEnergyForm R η odd u u := by
  rw [sectorEnergyForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  positivity

/-- The form `⟨K u, v⟩ = ∫_{B(0,R)} ⟪K(x) u(x), v(x)⟫ dx` of an essentially bounded operator
field `K` on the sector subspace. -/
def sectorOperatorForm (R : ℝ) (odd : Bool)
    (K : Lp (ℝ^3 →L[ℝ] ℝ^3) ∞ (volume.restrict (Metric.ball (0 : ℝ^3) R))) :
    sectorSubmodule R odd →L[ℝ] StrongDual ℝ (sectorSubmodule R odd) :=
  (innerSL ℝ).bilinearComp ((mulL2 K).comp (sectorValue R odd)) (sectorValue R odd)

variable {K : Lp (ℝ^3 →L[ℝ] ℝ^3) ∞ (volume.restrict (Metric.ball (0 : ℝ^3) R))}

/-- The form of `K` pairs the product `K u` with `v` in `L²`. -/
theorem sectorOperatorForm_apply (u v : sectorSubmodule R odd) :
    sectorOperatorForm R odd K u v = ⟪mulL2 K (sectorValue R odd u), sectorValue R odd v⟫ := by
  simp [sectorOperatorForm]

/-- The form of `K` as an integral over the ball. -/
theorem sectorOperatorForm_eq_integral (u v : sectorSubmodule R odd) :
    sectorOperatorForm R odd K u v = ∫ x in Metric.ball (0 : ℝ^3) R,
      ⟪K x (sectorValue R odd u x), sectorValue R odd v x⟫ := by
  rw [sectorOperatorForm_apply, inner_mulL2_eq_integral]

/-- The form of a field that is self-adjoint almost everywhere is symmetric. -/
theorem sectorOperatorForm_symm
    (hK : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) R)), ∀ v w : ℝ^3,
      ⟪K x v, w⟫ = ⟪v, K x w⟫) (u v : sectorSubmodule R odd) :
    sectorOperatorForm R odd K u v = sectorOperatorForm R odd K v u := by
  rw [sectorOperatorForm_apply, sectorOperatorForm_apply, inner_mulL2_comm hK, real_inner_comm]

/-- A field with `c |v|² ≤ ⟪K(x) v, v⟫` almost everywhere has `c M(u, u) ≤ ⟨K u, u⟩`. -/
theorem le_sectorOperatorForm_self {c : ℝ}
    (hK : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) R)), ∀ v : ℝ^3,
      c * ‖v‖ ^ 2 ≤ ⟪K x v, v⟫) (u : sectorSubmodule R odd) :
    c * sectorMassForm R odd u u ≤ sectorOperatorForm R odd K u u := by
  rw [sectorOperatorForm_apply, sectorMassForm_apply]
  exact le_inner_mulL2_self hK _

/-- A field with `⟪K(x) v, v⟫ ≤ C |v|²` almost everywhere has `⟨K u, u⟩ ≤ C M(u, u)`. -/
theorem sectorOperatorForm_self_le {C : ℝ}
    (hK : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) R)), ∀ v : ℝ^3,
      ⟪K x v, v⟫ ≤ C * ‖v‖ ^ 2) (u : sectorSubmodule R odd) :
    sectorOperatorForm R odd K u u ≤ C * sectorMassForm R odd u u := by
  rw [sectorOperatorForm_apply, sectorMassForm_apply]
  exact inner_mulL2_self_le hK _

section Smooth

open PDE.CoordinateSystems

/-- The `L²` value of a smooth sector field is the field, almost everywhere on the ball. -/
theorem sectorValue_smoothSectorField_ae {ψ : ℝ^3 → ℝ^3}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hdiv : ∀ x, PDE.divergence ψ x = 0) (heq : IsEquivariantUnderAxisRotation ψ)
    (hpar : ∀ x, ψ (equatorialReflection x) = sectorSign odd • equatorialReflection (ψ x)) :
    (sectorValue R odd (smoothSectorField R odd hψ hdiv heq hpar) : ℝ^3 → ℝ^3)
      =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) R)] ψ := by
  rw [sectorValue_apply, ballValueCLM_apply, ballFieldsCLM_smoothSectorField]
  exact vectorWkpValueCLM_smoothH1Field R hψ

/-- **The form of `K` on two smooth sector fields** is the integral of the pointwise pairing:
`⟨K ψ, ψ'⟩ = ∫_{B(0,R)} ⟪K(x) ψ(x), ψ'(x)⟫ dx`. -/
theorem sectorOperatorForm_smoothSectorField {ψ ψ' : ℝ^3 → ℝ^3}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hdiv : ∀ x, PDE.divergence ψ x = 0) (heq : IsEquivariantUnderAxisRotation ψ)
    (hpar : ∀ x, ψ (equatorialReflection x) = sectorSign odd • equatorialReflection (ψ x))
    (hψ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ') (hdiv' : ∀ x, PDE.divergence ψ' x = 0)
    (heq' : IsEquivariantUnderAxisRotation ψ')
    (hpar' : ∀ x, ψ' (equatorialReflection x) = sectorSign odd • equatorialReflection (ψ' x)) :
    sectorOperatorForm R odd K (smoothSectorField R odd hψ hdiv heq hpar)
        (smoothSectorField R odd hψ' hdiv' heq' hpar') =
      ∫ x in Metric.ball (0 : ℝ^3) R, ⟪K x (ψ x), ψ' x⟫ := by
  rw [sectorOperatorForm_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [sectorValue_smoothSectorField_ae hψ hdiv heq hpar,
    sectorValue_smoothSectorField_ae hψ' hdiv' heq' hpar'] with x hx hx'
  rw [hx, hx']

end Smooth

end PDE.Fluid.Stokes.Ball
