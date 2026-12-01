/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.Defs
public import NavierStokes.Unforced.FracCert.FreeExists
public import NavierStokes.Unforced.Frac.OpExports
public import NavierStokes.Unforced.FracCell.GivenProfilePowerModulusBound

/-!
# A field with an `L²` modulus on its second derivative has a weak fractional Laplacian

## Motivation

The certificate needs the fractional power `(-Δ)^α` of the approximate profile as a field in
`L²`, defined by duality against test fields. This module proves a criterion for its
existence that the given profile satisfies: two derivatives in `L²` and an `L²` modulus of
continuity of order one half on the second derivative, for `1 < α < 5/4`. It serves the
analogue with fractional dissipation (question `unforced`), in the step from the cell system
to the cell certificate.

## The idea

Consider the linear functional `L(φ) = ∫ ⟨v, (-Δ)^α φ⟩` on smooth compactly supported fields.
By `NavierStokes.Unforced.FracCell.GivenProfilePowerModulusBound` it satisfies
`|L(φ)| ≤ K ‖φ‖_{L²}`. Test fields form a subspace of `L²`; a functional that is bounded for
the `L²` norm on a subspace extends to a bounded functional on `L²` (the theorem of Hahn and
Banach), and a bounded functional on the Hilbert space `L²` is the pairing with a field
`Q ∈ L²`. Then `∫ ⟨Q, φ⟩ = L(φ)` for all test fields, which is the definition of a weak
fractional power.

## Main results

* **general lemma** `Breakdown.FracInternal.ProfilePower.weakPower_of_secondModulus`: for
  `1 < α < 5/4`, a field `v` that is `C¹` and in `L⁶`, with a weak second derivative `H` of
  its gradient, `H ∈ L²` and `∫ ‖H (y + h) - H y‖² ≤ C ‖h‖` for `‖h‖ ≤ 1`, has a field `Q`
  with `IsWeakFractionalPower α v Q`.

The module has 5 private lemmas: the representation of a bounded functional on test fields,
and additivity and homogeneity of `fractionalPowerAt` on test fields.

## Relations

The module uses `Breakdown.FracInternal.ProfilePower.pairing_bound_of_secondModulus` of
`NavierStokes.Unforced.FracCell.GivenProfilePowerModulusBound`, the operator
`Breakdown.fractionalPowerAt` with its linearity from `NavierStokes.Unforced.Frac.OpExports`,
and integrability lemmas of `NavierStokes.Unforced.FracCert.FreeExists`.
`NavierStokes.Unforced.FracCell.GivenProfilePower` applies the lemma to chart fields.

## What stays open

Nothing: the criterion is proved for every field as stated. The field `Q` is obtained by an
existence theorem and is not given by a formula.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace Breakdown

namespace FracInternal

namespace ProfilePower

open SteadyCert

private theorem represent_of_bound (L : (Space → Space) → ℝ)
    (hadd : ∀ φ ψ, IsTestVectorField φ → IsTestVectorField ψ → L (φ + ψ) = L φ + L ψ)
    (hsmul : ∀ (c : ℝ) φ, IsTestVectorField φ → L (c • φ) = c * L φ) (K : ℝ)
    (hbd : ∀ φ, IsTestVectorField φ → |L φ| ≤ K * Real.sqrt (∫ y, ‖φ y‖ ^ 2)) :
    ∃ Q : Space → Space, MemLp Q 2 volume ∧
      ∀ φ, IsTestVectorField φ → ∫ y, inner ℝ (Q y) (φ y) = L φ := by
  classical
  let T : Submodule ℝ (Space → Space) :=
    { carrier := {φ | IsTestVectorField φ}
      add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.add hb.2⟩
      zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
      smul_mem' := fun c _ hφ => ⟨hφ.1.const_smul c, hφ.2.smul_left (f := fun _ => c)⟩ }
  let j : T →ₗ[ℝ] Lp Space 2 (volume : Measure Space) :=
    { toFun := fun φ => (SteadyCert.testVectorField_memLp φ.2).toLp _
      map_add' := fun φ ψ => MemLp.toLp_add (SteadyCert.testVectorField_memLp φ.2) (SteadyCert.testVectorField_memLp ψ.2)
      map_smul' := fun c φ => MemLp.toLp_const_smul c (SteadyCert.testVectorField_memLp φ.2) }
  let L' : T →ₗ[ℝ] ℝ :=
    { toFun := fun φ => L φ.1
      map_add' := fun φ ψ => hadd φ.1 ψ.1 φ.2 ψ.2
      map_smul' := fun c φ => hsmul c φ.1 φ.2 }
  have hj : ∀ φ : T, ‖j φ‖ = Real.sqrt (∫ y, ‖φ.1 y‖ ^ 2) := fun φ =>
    (SteadyCert.l2Norm_eq (SteadyCert.testVectorField_memLp φ.2)).symm
  have hker : LinearMap.ker j ≤ LinearMap.ker L' := by
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ ⊢
    have h := hbd φ.1 φ.2
    rw [← hj, hφ, norm_zero, mul_zero] at h
    exact abs_nonpos_iff.1 h
  let ℓ₀ : LinearMap.range j →ₗ[ℝ] ℝ :=
    ((LinearMap.ker j).liftQ L' hker).comp j.quotKerEquivRange.symm.toLinearMap
  have hℓ₀ : ∀ φ : T, ℓ₀ ⟨j φ, LinearMap.mem_range_self j φ⟩ = L φ.1 := by
    intro φ
    simp only [ℓ₀, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
    rfl
  have hℓ₀b : ∀ x : LinearMap.range j, ‖ℓ₀ x‖ ≤ K * ‖x‖ := by
    rintro ⟨_, φ, rfl⟩
    rw [hℓ₀ φ, Real.norm_eq_abs]
    refine (hbd φ.1 φ.2).trans_eq ?_
    rw [← hj]
    rfl
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (LinearMap.range j) (ℓ₀.mkContinuous K hℓ₀b)
  let Q₀ := (InnerProductSpace.toDual ℝ (Lp Space 2 (volume : Measure Space))).symm g
  refine ⟨Q₀, Lp.memLp Q₀, fun φ hφ => ?_⟩
  have key : inner ℝ Q₀ (j ⟨φ, hφ⟩) = L φ := by
    rw [InnerProductSpace.toDual_symm_apply,
      hg (⟨j ⟨φ, hφ⟩, LinearMap.mem_range_self j _⟩ : LinearMap.range j),
      LinearMap.mkContinuous_apply, hℓ₀]
  rw [← key, L2.inner_def]
  refine integral_congr_ae ?_
  have hc : (j ⟨φ, hφ⟩ : Space → Space) =ᵐ[volume] φ := (SteadyCert.testVectorField_memLp hφ).coeFn_toLp
  filter_upwards [hc] with y hy
  rw [hy]

private theorem power_add_test {α : ℝ} (h1 : 1 < α) (h2 : α < 3 / 2) {φ ψ : Space → Space}
    (hφ : IsTestVectorField φ) (hψ : IsTestVectorField ψ) (y : Space) :
    fractionalPowerAt α (φ + ψ) y = fractionalPowerAt α φ y + fractionalPowerAt α ψ y :=
  additivity α φ ψ y (remainderIntegrable α h1 h2 φ hφ.1 (Or.inl (SteadyCert.testVectorField_memLp hφ)) y)
    (remainderIntegrable α h1 h2 ψ hψ.1 (Or.inl (SteadyCert.testVectorField_memLp hψ)) y)
    (hφ.1.differentiable (by simp) y) (hψ.1.differentiable (by simp) y)
    (show ContDiff ℝ 2 φ from hφ.1.of_le (by norm_cast)).contDiffAt
    (show ContDiff ℝ 2 ψ from hψ.1.of_le (by norm_cast)).contDiffAt

private theorem power_smul_test {α : ℝ} {φ : Space → Space} (hφ : IsTestVectorField φ) (c : ℝ)
    (y : Space) : fractionalPowerAt α (c • φ) y = c • fractionalPowerAt α φ y :=
  (covariance α φ (hφ.1.of_le (by norm_cast))).2.1 c y

theorem weakPower_of_secondModulus {α : ℝ} (h1 : 1 < α) (h2 : α < 5 / 4) {v : Space → Space}
    {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hv : ContDiff ℝ 1 v) (hv6 : MemLp v 6 volume)
    (hH : IsWeakSecondDerivOf (fun y => fderiv ℝ v y) H) (hH2 : MemLp H 2 volume)
    (hmod : ∃ C : ℝ, ∀ h : Space, ‖h‖ ≤ 1 → ∫ y, ‖H (y + h) - H y‖ ^ 2 ≤ C * ‖h‖) :
    ∃ Q : Space → Space, IsWeakFractionalPower α v Q := by
  have h3 : α < 3 / 2 := by linarith
  obtain ⟨K, hK⟩ := pairing_bound_of_secondModulus h1 h2 hv hv6 hH hH2 hmod
  obtain ⟨Q, hQ, hQφ⟩ := represent_of_bound (fun φ => ∫ y, inner ℝ (v y) (fractionalPowerAt α φ y))
    (fun φ ψ hφ hψ => by
      simp only [power_add_test h1 h3 hφ hψ, inner_add_right]
      exact integral_add (FreeExistsInternal.pair_integrable h1 h3 hφ hv6)
        (FreeExistsInternal.pair_integrable h1 h3 hψ hv6))
    (fun c φ hφ => by
      simp only [power_smul_test hφ c, real_inner_smul_right]
      exact integral_const_mul c _)
    K hK
  exact ⟨Q, hQ, fun φ hφ => hQφ φ hφ⟩

end ProfilePower

end FracInternal

end Breakdown
