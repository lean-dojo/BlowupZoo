/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.Pressure
public import PDE.Spaces.Sobolev.Approximation.Mollification.Core
public import PDE.Analysis.Integration.ConvolutionDrift
public import PDE.FDeriv.PartialDeriv.Transport
import PDE.Analysis.MeasureTheory.Lp.EuclideanFields
import PDE.Elliptic.Regularity.Interior.Weyl.SecondOrder
import PDE.FDeriv.PartialDeriv.Transforms

/-!
# The mollified equation of the near field

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, p. 10:

> Fix a standard mollifier `ρ_ε` with `ε ∈ (0, 1)` and denote
> `u^ε = ρ_ε ∗ U_near`, `F^ε = ρ_ε ∗ F`. (2.8)
> We know that `u^ε ∈ H^∞` is divergence-free, and satisfies the pointwise equation
> `-½ u^ε - ½ ξ·∇u^ε - ½ [ρ_ε∗, ξ·∇]U_near + ρ_ε ∗ Π(Ũ·∇Ũ) - Δu^ε = F^ε`. (2.9)

## Motivation

The near field `U_near` is only in `H¹`, so its equation holds in distributions and cannot be
differentiated or paired with derivatives of `U_near`. Which equation does the smooth field
`ρ_ε ∗ U_near` solve at every point?

## The idea

Test the velocity–pressure form of (2.6) with `ψ(y) = ρ_ε(x - y)` times a coordinate vector.
Every term becomes an integral of `U_near`, `Ũ ⊗ Ũ`, `P` or `F` against `ρ_ε(x - ·)` or one of
its derivatives, that is, a mollification or a derivative of a mollification at `x`.

## Main results

* `nearField_weak_pressure_component` (scope: all `Ū` with the profile clauses of Assumption 1, all
  divergence-free `u ∈ H¹` with `U_far + u` a weak profile, all smooth compactly supported
  scalar tests `ψ`, all components `i`): the velocity–pressure form of (2.6) tested with
  `ψ eᵢ`.
* `nearField_mollified_integral` (the same scope, all smooth compactly supported kernels `ρ`, all
  points `x`): the mollified equation at `x`, with every term written as an integral against
  `ρ(x - ·)` and its derivatives.
* `nearField_mollified_component` (the same scope): (2.9) for each component, with the
  mollifications `uᵢ ∗ ρ`, `Fᵢ ∗ ρ`, `P ∗ ρ`, `(WᵢWⱼ) ∗ ρ` and the commutator `[ρ∗, ξ·∇]uᵢ`.

## Readings

`ρ_ε ∗ Π(Ũ·∇Ũ)` is read as `ρ_ε ∗ (Ũ·∇Ũ) + ∇(ρ_ε ∗ P)`, with the pressure `P` of (2.18): "the
pressure and the Leray projection formulations are interchangeable" (p. 3). The Leray projection
is bounded on `L²`, so bounds for the first form give the printed ones.

## Relations

Uses `nearField_weak_pressure`, `PDE.laplacian_smul_const`, `PDE.divergence_smul_single`,
`LaplacianEquation.laplacian_comp_const_sub` and `PDE.Analysis.mollified_similarity_eq`, the
mollified form of a tested self-similar equation, with the commutator
`PDE.Analysis.driftCommutator`.

## What stays open

Nothing in this module. The bounds (2.10) to (2.13), equation (2.15) and the induction are in
the module `Induction`. The difference-quotient step (2.14) is in the modules
`DifferenceQuotient` and `BaseCase`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open ContinuousLinearMap (mul)
open PDE.Analysis (driftCommutator mollified_similarity_eq)
open scoped ContDiff Topology InnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Convolution

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

variable {Ubar A : ℝ^3 → ℝ^3} (hP : ApproximateSolution.Profile Ubar A) {u : H}
  (hu : Stationary.divergenceCLM u = 0)
  (hweak : WeakProfileEquation (farField Ubar + Stationary.representative u))
include hP hu hweak

/-- **The velocity–pressure form of (2.6), tested with `ψ eᵢ`** (p. 11). For every smooth
compactly supported scalar function `ψ` and every component `i`,

`∫ (uᵢ ψ + ½ uᵢ (ξ·∇ψ) - uᵢ Δψ - Wᵢ (W·∇ψ)) = ∫ Fᵢ ψ + ∫ P ∂ᵢψ`,

with `u` the near field, `W = U_far + u`, `P` the Riesz pressure of `W` and `F` the forcing of
`U_far`. -/
theorem nearField_weak_pressure_component (i : Fin 3) {ψ : ℝ^3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ y, (Stationary.representative u y i * ψ y +
        (1 / 2 : ℝ) * (Stationary.representative u y i * fderiv ℝ ψ y y) -
        Stationary.representative u y i * PDE.laplacian ψ y -
        (farField Ubar + Stationary.representative u) y i *
          fderiv ℝ ψ y ((farField Ubar + Stationary.representative u) y)) =
      (∫ y, forcing (farField Ubar) y i * ψ y) +
        ∫ y, rieszPressure (farField Ubar + Stationary.representative u) y * ∂[i] ψ y := by
  have hφ : ContDiff ℝ ∞ (fun y ↦ ψ y • EuclideanSpace.single i (1 : ℝ)) :=
    hψ.smul contDiff_const
  have hφc : HasCompactSupport (fun y ↦ ψ y • EuclideanSpace.single i (1 : ℝ)) :=
    HasCompactSupport.intro hψc.isCompact fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have h := nearField_weak_pressure hP hu hweak hφ hφc
  have e1 : ∀ (v : ℝ^3) (c : ℝ), ⟪v, c • EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v i * c :=
    fun v c ↦ by
      rw [inner_smul_right, EuclideanSpace.inner_single_right]
      simp [mul_comm]
  have e2 : ∀ y h, fderiv ℝ (fun y ↦ ψ y • EuclideanSpace.single i (1 : ℝ)) y h =
      fderiv ℝ ψ y h • EuclideanSpace.single i (1 : ℝ) := fun y h ↦ by
    rw [fderiv_smul_const (hψ.differentiable (by simp) y)]
    rfl
  simp only [e2, e1, PDE.laplacian_smul_const (hψ.of_le (by simp)),
    PDE.divergence_smul_single] at h
  exact h

/-- **The mollified equation (2.9) at a point, as integrals** (p. 10). For every smooth
compactly supported kernel `ρ` and every point `x`, the velocity–pressure form of (2.6) tested
with `ρ(x - ·) eᵢ` reads

`∫ uᵢ(y) ρ(x-y) dy - ½ ∫ uᵢ(y) ∇ρ(x-y)·y dy - ∫ uᵢ(y) Δρ(x-y) dy + ∫ Wᵢ(y) ∇ρ(x-y)·W(y) dy
  = ∫ Fᵢ(y) ρ(x-y) dy - ∫ P(y) ∂ᵢρ(x-y) dy`.

The first, third and fifth integrals are `ρ ∗ uᵢ`, `Δ(ρ ∗ uᵢ)` and `ρ ∗ Fᵢ` at `x`; the fourth
is `Σⱼ ∂ⱼ(ρ ∗ (WᵢWⱼ))`, the last `∂ᵢ(ρ ∗ P)`, and the second contains `ξ·∇(ρ ∗ uᵢ)` and the
commutator. -/
theorem nearField_mollified_integral (i : Fin 3) {ρ : ℝ^3 → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (x : ℝ^3) :
    ∫ y, (Stationary.representative u y i * ρ (x - y) -
        (1 / 2 : ℝ) * (Stationary.representative u y i * fderiv ℝ ρ (x - y) y) -
        Stationary.representative u y i * PDE.laplacian ρ (x - y) +
        (farField Ubar + Stationary.representative u) y i *
          fderiv ℝ ρ (x - y) ((farField Ubar + Stationary.representative u) y)) =
      (∫ y, forcing (farField Ubar) y i * ρ (x - y)) -
        ∫ y, rieszPressure (farField Ubar + Stationary.representative u) y *
          ∂[i] ρ (x - y) := by
  have hψ : ContDiff ℝ ∞ (fun y ↦ ρ (x - y)) := hρ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport (fun y ↦ ρ (x - y)) :=
    hρc.comp_homeomorph (Homeomorph.subLeft x)
  have h := nearField_weak_pressure_component hP hu hweak i hψ hψc
  have hD : ∀ y h, fderiv ℝ (fun y ↦ ρ (x - y)) y h = -fderiv ℝ ρ (x - y) h := fun y h ↦ by
    have hc : HasFDerivAt (fun y : ℝ^3 ↦ x - y) (-ContinuousLinearMap.id ℝ (ℝ^3)) y :=
      (hasFDerivAt_id y).const_sub x
    have hfd : HasFDerivAt (fun y ↦ ρ (x - y))
        ((fderiv ℝ ρ (x - y)).comp (-ContinuousLinearMap.id ℝ (ℝ^3))) y :=
      (hρ.differentiable (by simp) (x - y)).hasFDerivAt.comp y hc
    rw [hfd.fderiv]
    simp
  have hpd : ∀ y, ∂[i] (fun y ↦ ρ (x - y)) y = -∂[i] ρ (x - y) := fun y ↦ hD y _
  simp only [hD, hpd, LaplacianEquation.laplacian_comp_const_sub hρ] at h
  have e : ∀ y, Stationary.representative u y i * ρ (x - y) -
      (1 / 2 : ℝ) * (Stationary.representative u y i * fderiv ℝ ρ (x - y) y) -
      Stationary.representative u y i * PDE.laplacian ρ (x - y) +
      (farField Ubar + Stationary.representative u) y i *
        fderiv ℝ ρ (x - y) ((farField Ubar + Stationary.representative u) y) =
      Stationary.representative u y i * ρ (x - y) +
      (1 / 2 : ℝ) * (Stationary.representative u y i * -fderiv ℝ ρ (x - y) y) -
      Stationary.representative u y i * PDE.laplacian ρ (x - y) -
      (farField Ubar + Stationary.representative u) y i *
        -fderiv ℝ ρ (x - y) ((farField Ubar + Stationary.representative u) y) := fun y ↦ by
    ring
  rw [integral_congr_ae (.of_forall e), h, sub_eq_add_neg, ← integral_neg]
  congr 1
  exact integral_congr_ae (.of_forall fun y ↦ by ring)

/-- **Equation (2.9)** (p. 10), for one component and a smooth compactly supported kernel `ρ`
in the place of `ρ_ε`: at every point `x`,

`-½ (uᵢ ∗ ρ) - ½ ξ·∇(uᵢ ∗ ρ) - ½ [ρ∗, ξ·∇]uᵢ - Δ(uᵢ ∗ ρ) + Σⱼ ∂ⱼ((WᵢWⱼ) ∗ ρ) + ∂ᵢ(P ∗ ρ)
  = Fᵢ ∗ ρ`,

with `u` the near field, `W = U_far + u`, `P` the Riesz pressure of `W` and `F` the forcing of
`U_far`. The terms `Σⱼ ∂ⱼ((WᵢWⱼ) ∗ ρ) + ∂ᵢ(P ∗ ρ)` are the `i`th component of
`ρ ∗ (W·∇W) + ∇(ρ ∗ P)`, which the paper writes `ρ ∗ Π(Ũ·∇Ũ)`. The commutator is
`PDE.Analysis.driftCommutator`. It is `PDE.Analysis.mollified_similarity_eq` for the tested
equation `nearField_weak_pressure_component`. -/
theorem nearField_mollified_component (i : Fin 3) {ρ : ℝ^3 → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (x : ℝ^3) :
    -(1 / 2 : ℝ) * ((fun y ↦ Stationary.representative u y i) ⋆[mul ℝ ℝ, volume] ρ) x -
        (1 / 2 : ℝ) *
          fderiv ℝ ((fun y ↦ Stationary.representative u y i) ⋆[mul ℝ ℝ, volume] ρ) x x -
        (1 / 2 : ℝ) * driftCommutator ρ (fun y ↦ Stationary.representative u y i) x -
        PDE.laplacian ((fun y ↦ Stationary.representative u y i) ⋆[mul ℝ ℝ, volume] ρ) x +
        (∑ j, ∂[j] ((fun y ↦ (farField Ubar + Stationary.representative u) y i *
          (farField Ubar + Stationary.representative u) y j) ⋆[mul ℝ ℝ, volume] ρ) x) +
        ∂[i] (rieszPressure (farField Ubar + Stationary.representative u) ⋆[mul ℝ ℝ, volume]
          ρ) x =
      ((fun y ↦ forcing (farField Ubar) y i) ⋆[mul ℝ ℝ, volume] ρ) x := by
  have hW4 := memLp_four_farField_add hP u
  have hui : LocallyIntegrable (fun y ↦ Stationary.representative u y i) volume :=
    ((Stationary.memLp_representative u).eval_piLp i).locallyIntegrable one_le_two
  have hN : ∀ j : Fin 3, LocallyIntegrable (fun y ↦
      (farField Ubar + Stationary.representative u) y i *
        (farField Ubar + Stationary.representative u) y j) volume := fun j ↦
    (memLp_two_mul_of_memLp_four hW4 i j).locallyIntegrable one_le_two
  have hPl : LocallyIntegrable (rieszPressure (farField Ubar + Stationary.representative u))
      volume := (memLp_two_rieszPressure _).locallyIntegrable one_le_two
  have h := mollified_similarity_eq (n := 3) i hui hPl hN (fun ψ hψ hψc ↦ by
    rw [← nearField_weak_pressure_component hP hu hweak i hψ hψc]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    beta_reduce
    rw [PDE.fderiv_apply_eq_sum_partialDeriv_mul ψ y
      ((farField Ubar + Stationary.representative u) y), Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring) hρ hρc x
  have e : (1 - ((3 : ℕ) : ℝ) / 2 : ℝ) = -(1 / 2) := by norm_num
  rw [e] at h
  exact h

end NavierStokes.Nonuniqueness.Exact
