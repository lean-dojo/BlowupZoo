/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.Forcing
public import NavierStokes.Nonuniqueness.Exact.Regularity.NearField
public import NavierStokes.Nonuniqueness.Exact.Statement.ApproximateSolution
public import PDE.Fluid.NavierStokes.Nonuniqueness.ClassicalProfile
public import PDE.Fluid.NavierStokes.RieszPressure.Sobolev
public import PDE.Fluid.NavierStokes.Stationary.PressureIdentification
import PDE.Analysis.Integration.InnerProductByParts
import PDE.FDeriv.Laplacian.Continuity
import PDE.Analysis.MeasureTheory.Lp.SymbolDecay
import PDE.Spaces.Sobolev.Inequalities.Ladyzhenskaya.WholeSpace

/-!
# The velocity–pressure form of the equation of the near field

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, p. 11:

> Define the pressure by `P = Σᵢⱼ RᵢRⱼ(WᵢWⱼ)`, where `Rⱼ = ∂ⱼ(-Δ)^{-1/2}`. The `L²` boundedness
> of the Riesz transforms yields `‖P‖_{L²} ≲ ‖W‖²_{L⁴}`. Thus (2.6) can be written in
> velocity–pressure form as `-½ u - ½ ξ·∇u - Δu + W·∇W + ∇P = F` in `D'(ℝ³)`.

Here `u = U_near`, `b = U_far` and `W = Ũ = u + b`.

## Motivation

The weak equation of the profile is tested with divergence-free fields only. The proof that
`U_near ∈ H²` tests it with fields that are not divergence-free. Which pressure makes the
equation hold against every test field?

## The idea

The pressure is the Riesz pressure of `W`, which is in `L²` because `W ∈ L⁴`: `U_far ∈ L⁴` by
its decay and `U_near ∈ H¹(ℝ³) ⊂ L⁴(ℝ³)`. That the weak profile equation of `W = U_far + u`
holds with this pressure against every smooth compactly supported field is
`NavierStokes.Stationary.profile_pressure_eq_riesz`: the difference of the two sides is a
gradient that is harmonic and small at infinity, hence zero. The paper does not write this
step. Moving the terms that are linear in `U_far` to the right, where they are `-∫ F·φ`, gives
the display of p. 11.

## Main results

All for `Ū` with the profile clauses of Assumption 1 and a divergence-free `u ∈ H¹(ℝ³)³` such
that `U_far + u` is a weak solution of the profile equation.

* `exists_nearField_weak` (scope: all such `Ū` and all divergence-free `U ∈ H¹` with `Ū + U` a
  weak profile): the near field `u` exists and `U_far + u` is a weak profile.
* `memLp_four_farField_add` (all such `u`): "`W ∈ L⁴`".
* `toReal_eLpNorm_rieszPressure_farField_add_le` (all such `u`): `‖P‖_{L²} ≤ 9 ‖W‖²_{L⁴}`.
* `integral_weakProfileDensity_eq_pressure` (all such `u`, all smooth compactly supported
  `φ`): the profile equation of `W` with the pressure `P`, in distributions.
* `nearField_weak_pressure` (the same scope): the velocity–pressure form of (2.6) in distributions,
  `∫ (u·(φ + ½ Dφ ξ - Δφ) - W·(Dφ W)) = ∫ F·φ + ∫ P div φ`.

## Readings

"In `D'(ℝ³)`" is: tested with every smooth compactly supported vector field, with all
derivatives on the test field. `W·∇W` is tested in flux form, `-∫ W·(Dφ W)`, which is the same
for a divergence-free `W`.

## Relations

Uses `NavierStokes.Stationary.profile_pressure_eq_riesz`,
`NavierStokes.toReal_eLpNorm_rieszPressure_le`, `forcing_eq`, and the identity of PDEAtlas
between the weak profile density of a smooth field and the pairing with its stationary
operator (`integral_weakProfileDensity_eq_integral_inner_stationaryVelocityOperator`). The
strong form of the same equation for the smooth profile is `nearField_strong_pressure`.

## What stays open

Nothing here. The same equation tested with compactly supported `H¹` fields, with one
derivative on `u`, is `nearField_tested` in the module `TestedEquation`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open IncompressibleFlow (DistributionallyDivergenceFree)
open PDE.Analysis (HasSymbolDecay)
open SobolevSpace SobolevSpace.GraphSpace
open scoped ContDiff Topology InnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

variable {Ubar A : ℝ^3 → ℝ^3}

/-- **The near field of a weak profile** (p. 10, (2.4)): if `Ū` has the profile clauses of
Assumption 1 and `U ∈ H¹` is divergence-free with `Ū + U` a weak solution of the profile
equation, then `Ū + U` is almost everywhere `U_far + u` for a divergence-free `u ∈ H¹`, and
`U_far + u` is a weak solution of the profile equation. -/
theorem exists_nearField_weak (hP : ApproximateSolution.Profile Ubar A) (U : H)
    (hUdiv : Stationary.divergenceCLM U = 0)
    (hweak : WeakProfileEquation (Ubar + Stationary.representative U)) :
    ∃ u : H, Stationary.divergenceCLM u = 0 ∧
      Ubar + Stationary.representative U =ᵐ[volume] farField Ubar + Stationary.representative u ∧
      WeakProfileEquation (farField Ubar + Stationary.representative u) := by
  obtain ⟨u, hu, hae⟩ := exists_nearField hP.contDiffOn hP.locallyH1 hP.divergenceFree U hUdiv
  exact ⟨u, hu, hae, hweak.congr_ae hae⟩

section NearField

variable (hP : ApproximateSolution.Profile Ubar A) {u : H} (hu : Stationary.divergenceCLM u = 0)
  (hweak : WeakProfileEquation (farField Ubar + Stationary.representative u))

include hP in
/-- The decay of the far field in the form `|DᵏU_far(ξ)| ≤ C (1 + |ξ|)^{-1-k}`. -/
theorem exists_norm_iteratedFDeriv_farField_le (k : ℕ) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ k (farField Ubar) x‖ ≤ C / (1 + ‖x‖) ^ (k + 1) := by
  obtain ⟨C, -, hC⟩ := (hasSymbolDecay_farField hP.contDiffOn hP.divergenceFree
    hP.A_homogeneous hP.A_contDiffAt hP.farField).exists_bound_one_add_norm
    (contDiff_farField hP.contDiffOn) (k := k) (by linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)])
  have e : ((k : ℤ) - -1).toNat = k + 1 := by omega
  exact ⟨C, fun x ↦ by rw [← e]; exact hC x⟩

include hP in
/-- "`u ∈ L⁴` by interpolation and hence `W ∈ L⁴`" (p. 11): `U_far ∈ L⁴` by its decay and
`H¹(ℝ³) ⊂ L⁴(ℝ³)`. -/
theorem memLp_four_farField_add (u : H) :
    MemLp (farField Ubar + Stationary.representative u) 4 volume := by
  have hb : MemLp (farField Ubar) 4 volume :=
    (farField_integrability hP.contDiffOn hP.divergenceFree hP.A_homogeneous hP.A_contDiffAt
      hP.farField).2.2.2.2
  have hrep : MemLp (Stationary.representative u) 4 volume :=
    MemLp.of_eval_piLp fun i ↦ SobolevSpace.Inequalities.memLp_four_H1 (u i)
  exact hb.add hrep

include hP in
/-- "`‖P‖_{L²} ≲ ‖W‖²_{L⁴}`" (p. 11), with the constant: `‖P‖_{L²} ≤ 9 ‖W‖²_{L⁴}` for the
pressure `P = Σᵢⱼ RᵢRⱼ(WᵢWⱼ)` of `W = U_far + u`. -/
theorem toReal_eLpNorm_rieszPressure_farField_add_le (u : H) :
    (eLpNorm (rieszPressure (farField Ubar + Stationary.representative u)) 2 volume).toReal ≤
      9 * (eLpNorm (farField Ubar + Stationary.representative u) 4 volume).toReal ^ 2 := by
  have h := toReal_eLpNorm_rieszPressure_le (memLp_four_farField_add hP u)
  norm_num at h
  exact h

include hP hu hweak in
/-- **The profile equation with the pressure, in distributions** (p. 11). For every smooth
compactly supported field `φ`, divergence-free or not, the weak profile density of
`W = U_far + u` against `φ` integrates to `∫ P div φ`, with `P = Σᵢⱼ RᵢRⱼ(WᵢWⱼ)`. This is
`-½ W - ½ ξ·∇W + W·∇W - ΔW + ∇P = 0` in `D'(ℝ³)`. -/
theorem integral_weakProfileDensity_eq_pressure {φ : ℝ^3 → ℝ^3} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Integrable (weakProfileDensity (farField Ubar + Stationary.representative u) φ) ∧
      Integrable (fun x ↦ rieszPressure (farField Ubar + Stationary.representative u) x *
        PDE.divergence φ x) ∧
      ∫ x, weakProfileDensity (farField Ubar + Stationary.representative u) φ x =
        ∫ x, rieszPressure (farField Ubar + Stationary.representative u) x *
          PDE.divergence φ x :=
  Stationary.profile_pressure_eq_riesz (contDiff_farField hP.contDiffOn)
    (divergence_farField hP.contDiffOn hP.divergenceFree)
    (fun k _ ↦ exists_norm_iteratedFDeriv_farField_le hP k) hu hweak hφ hc

include hP hu hweak in
/-- **The velocity–pressure form of (2.6), in distributions** (p. 11):
"`-½ u - ½ ξ·∇u - Δu + W·∇W + ∇P = F` in `D'(ℝ³)`". For every smooth compactly supported field
`φ`,

`∫ (u·φ + ½ u·(Dφ ξ) - u·Δφ - W·(Dφ W)) = ∫ F·φ + ∫ P div φ`,

with `u` the near field, `W = U_far + u`, `P` the Riesz pressure of `W` and `F` the forcing of
`U_far`. It is the profile equation of `W` with the terms linear in `U_far` moved to the
right. -/
theorem nearField_weak_pressure {φ : ℝ^3 → ℝ^3} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, (⟪Stationary.representative u x, φ x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪Stationary.representative u x, fderiv ℝ φ x x⟫_ℝ -
        ⟪Stationary.representative u x, PDE.laplacian φ x⟫_ℝ -
        ⟪(farField Ubar + Stationary.representative u) x,
          fderiv ℝ φ x ((farField Ubar + Stationary.representative u) x)⟫_ℝ) =
      (∫ x, ⟪forcing (farField Ubar) x, φ x⟫_ℝ) +
        ∫ x, rieszPressure (farField Ubar + Stationary.representative u) x *
          PDE.divergence φ x := by
  have hb : ContDiff ℝ ∞ (farField Ubar) := contDiff_farField hP.contDiffOn
  have hbdiv := divergence_farField hP.contDiffOn hP.divergenceFree
  obtain ⟨hi1, -, heq⟩ := integral_weakProfileDensity_eq_pressure hP hu hweak hφ hc
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hDφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hDb : Continuous (fderiv ℝ (farField Ubar)) := hb.continuous_fderiv (by simp)
  -- The weak profile density of the far field is the pairing with its stationary operator.
  have hcomp : ∀ i : Fin 3, ContDiff ℝ ∞ fun x ↦ farField Ubar x i := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hb
  have hbweak := integral_weakProfileDensity_eq_integral_inner_stationaryVelocityOperator
    (U := farField Ubar) hb.continuous (fun x _ ↦ (hb.of_le (by simp)).contDiffAt)
    (fun x _ ↦ hbdiv x)
    (fun i j ↦ ((hcomp i).of_le (m := 1) (by simp)).continuous_partialDeriv j
      |>.locallyIntegrable)
    (fun i j ↦ (ContDiff.partialDeriv (k := 1) (ContDiff.partialDeriv (k := ∞) (hcomp i) j) j
      ).continuous.locallyIntegrable) hφ hc
  -- The convection term of the far field in flux form.
  have hflux : ∫ x, (⟪fderiv ℝ (farField Ubar) x (farField Ubar x), φ x⟫_ℝ +
      ⟪farField Ubar x, fderiv ℝ φ x (farField Ubar x)⟫_ℝ) = 0 := by
    have hg : ContDiff ℝ 1 fun x ↦ ⟪farField Ubar x, φ x⟫_ℝ := (hb.of_le (by simp)).inner ℝ hφ1
    have hgc : HasCompactSupport fun x ↦ ⟪farField Ubar x, φ x⟫_ℝ :=
      hc.mono fun x hx hφx ↦ hx (by simp [hφx])
    have h := PDE.Analysis.integral_inner_gradient_eq_neg_integral_mul_divergence hg
      (hb.of_le (by simp)) hgc
    simp only [hbdiv, mul_zero, integral_zero, neg_zero] at h
    rw [← h]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    beta_reduce
    rw [inner_gradient_left, fderiv_inner_apply ℝ (hb.differentiable (by simp) x)
      (hφ.differentiable (by simp) x), add_comm]
  -- Continuous functions that vanish off the support of `φ` are integrable.
  have hcompact : ∀ {g : ℝ^3 → ℝ}, Continuous g → (∀ x, x ∉ tsupport φ → g x = 0) →
      Integrable g := fun {g} hg h0 ↦
    hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hc.isCompact h0)
  have hφ0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hDφ0 : ∀ x, x ∉ tsupport φ → fderiv ℝ φ x = 0 := fun x hx ↦
    fderiv_of_notMem_tsupport ℝ hx
  have hΔφ0 : ∀ x, x ∉ tsupport φ → PDE.laplacian φ x = 0 := fun x hx ↦
    EuclideanLaplacian.laplacian_eq_zero_of_notMem_tsupport hx
  have hiA : Integrable fun x ↦ ⟪fderiv ℝ (farField Ubar) x (farField Ubar x), φ x⟫_ℝ :=
    hcompact ((hDb.clm_apply hb.continuous).inner hφ.continuous)
      fun x hx ↦ by rw [hφ0 x hx, inner_zero_right]
  have hiB : Integrable fun x ↦ ⟪farField Ubar x, fderiv ℝ φ x (farField Ubar x)⟫_ℝ :=
    hcompact (hb.continuous.inner (hDφ.clm_apply hb.continuous))
      fun x hx ↦ by rw [hDφ0 x hx, zero_apply, inner_zero_right]
  have hiF : Integrable fun x ↦ ⟪forcing (farField Ubar) x, φ x⟫_ℝ :=
    hcompact ((contDiff_forcing hb).continuous.inner hφ.continuous)
      fun x hx ↦ by rw [hφ0 x hx, inner_zero_right]
  have hib : Integrable (weakProfileDensity (farField Ubar) φ) := by
    refine hcompact ?_ fun x hx ↦ ?_
    · unfold weakProfileDensity
      exact (((hb.continuous.inner hφ.continuous).add (continuous_const.mul
        (hb.continuous.inner (hDφ.clm_apply continuous_id)))).sub
        (hb.continuous.inner (hDφ.clm_apply hb.continuous))).sub
        (hb.continuous.inner (ContDiff.continuous_coordinate_laplacian
          (hφ.of_le (by simp))))
    · simp only [weakProfileDensity, hφ0 x hx, hDφ0 x hx, hΔφ0 x hx, zero_apply,
        inner_zero_right, mul_zero, add_zero, sub_zero]
  -- The stationary operator of the far field is its convection term minus the forcing.
  have hS : ∫ x, weakProfileDensity (farField Ubar) φ x =
      (∫ x, ⟪fderiv ℝ (farField Ubar) x (farField Ubar x), φ x⟫_ℝ) -
        ∫ x, ⟪forcing (farField Ubar) x, φ x⟫_ℝ := by
    rw [hbweak, ← integral_sub hiA hiF]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    beta_reduce
    rw [forcing_eq, PDE.advectiveDerivative, ← inner_sub_left]
    congr 1
    abel
  have hfl : (∫ x, ⟪fderiv ℝ (farField Ubar) x (farField Ubar x), φ x⟫_ℝ) +
      ∫ x, ⟪farField Ubar x, fderiv ℝ φ x (farField Ubar x)⟫_ℝ = 0 := by
    rw [← integral_add hiA hiB]
    exact hflux
  -- The left side is the density of `W` minus that of `U_far` minus the flux of `U_far`.
  have hpt : ∀ x, ⟪Stationary.representative u x, φ x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪Stationary.representative u x, fderiv ℝ φ x x⟫_ℝ -
      ⟪Stationary.representative u x, PDE.laplacian φ x⟫_ℝ -
      ⟪(farField Ubar + Stationary.representative u) x,
        fderiv ℝ φ x ((farField Ubar + Stationary.representative u) x)⟫_ℝ =
      weakProfileDensity (farField Ubar + Stationary.representative u) φ x -
        weakProfileDensity (farField Ubar) φ x -
        ⟪farField Ubar x, fderiv ℝ φ x (farField Ubar x)⟫_ℝ := fun x ↦ by
    simp only [weakProfileDensity, Pi.add_apply, inner_add_left]
    ring
  have hd : Integrable fun x ↦
      weakProfileDensity (farField Ubar + Stationary.representative u) φ x -
        weakProfileDensity (farField Ubar) φ x := hi1.sub hib
  rw [integral_congr_ae (.of_forall hpt), integral_sub hd hiB, integral_sub hi1 hib, heq, hS]
  linarith

end NearField

end NavierStokes.Nonuniqueness.Exact
