/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.JetIdentity
public import PDE.Fluid.HalfPlaneSystem.BiotSavartLaw
public import PDE.FDeriv.PartialDeriv.Norm
public import PDE.Analysis.Calculus.HolderInterpolation
public import EulerBlowup.Boundary.Stability.FiniteRankSpan
public import EulerBlowup.Boundary.Velocity.RescaledVelocityIncrement
public import EulerBlowup.Boundary.Stability.InnerComparisons
public import EulerBlowup.Boundary.Stability.ResidualJets
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The velocities of the finite-rank part near the origin

## Motivation

Near the origin the weights of the energy are singular, so the comparison of the 3D velocity of
`Ŵ₂` with its planar velocity must be exact to second order: the difference must be a strain
flow plus a known quadratic term, up to a cubic error. Does the finite-rank part have this
expansion, with an error of size `δ`? (step 4 of the Euler outline, the operators of `Ŵ₂` in
Part I, Section 6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

The second-order expansion of the 3D velocity against the planar velocity near the origin
(`exists_rescaledVelocity_sub_planarStreamVelocity_expansion`) needs the second derivatives and
the second-order Taylor bounds of the planar stream; bounded third derivatives give the latter
(`IsJetStream.abs_partialDeriv_sub_le`). For a vorticity of class `C^{1,1/2}` on the closed upper
half-plane, odd in `x₀` and vanishing there beyond a fixed radius `R₀`, the half-plane
Biot-Savart law (`HalfPlaneSystem.isVelocityLaw_halfPlaneVelocity`) bounds the derivatives of the
velocity through order two by `C N`, `N` the `C^{1,1/2}` norm of the datum, with `C` depending
only on `R₀`. The vorticity `ω̂₂` of the finite-rank part has such a norm, uniformly in the
history and the time, and the difference `Ω(ω̂₂) - ω̂₂` of the main source and `ω̂₂` is `O(δ)` in
`X₁`. So at the times of the bootstrap premise, on `{x₁ > 0, |x| < 1/2}`, with
`s = -φ₂,xy(0) - c_ω(ψ₂)` and `m = φ₂,xy(0)`, the difference
`u(φ₂) - ∇^⊥ψ₂ - s (x₀, -x₁) - (0, (C_l m/2) x₁²)` is at most `K δ |x|³`, with gradient at most
`K δ |x|²`.

## Main results

* `exists_finiteRankVelocity_expansion`: the expansion above, with `|s| ≤ K δ`, `|C_l m| ≤ K δ`,
  the bound `K δ |x₀| |x|²` of the horizontal component and the Hölder increments of the
  gradient (all profiles with `P.Spec`, all data and budgets with the bundle and the vorticity
  budgets of the modes, all cutoffs and histories; `K` and the threshold are chosen before `ν`,
  `δ`, the history and the time).
* `IsHalfPlaneStream.exists_abs_partialDeriv_le`: for `R₀ > 0` there is `C` such that the second
  and third derivatives of every half-plane stream of a `C²` vorticity, odd in `x₀`, vanishing
  on the closed upper half-plane beyond `R₀` and with `C^{1,1/2}` norm `N` there, are at most
  `C N` on the open upper half-plane (all such vorticities and streams).
* `norm_fderiv_sub_le_of_iteratedFDeriv_le`: bounds `K` of `f`, `Df` and `D²f` on the closed
  upper half-plane make `Df` Hölder of exponent `1/2` with the constant `2 K` (all `C²`
  functions).
* `abs_horizontalVelocityRemainder_le`: for odd streams the horizontal velocities vanish on the
  vertical axis, so a bound `A |z|²` of the horizontal derivative of `u_E,0 - u_2D,0 - s x₀`
  gives the bound `A |x₀| |x|²` of the difference (all such streams).

## Relations

The expansion of a rescaled stream against a half-plane stream and its increments are in
`Velocity/RescaledVelocityExpansion.lean` and `Velocity/RescaledVelocityIncrement.lean`; the
Biot-Savart law in `PDE/Fluid/HalfPlaneSystem/BiotSavartLaw.lean`. The bounds of `Ŵ₂` are
`SplitHistory.exists_finiteRankPart_iteratedFDeriv_le` and
`SplitHistory.exists_finiteRankPart_omega_le` (`FiniteRankSpan.lean`), its weighted class
`finiteRankVorticityBound_of_certificates` (`FiniteRankVorticity.lean`), and the strain
difference `exists_abs_modeStrain_sub_le` (`ResidualJets.lean`).

`exists_finiteRankVelocity_expansion` is used by `FiniteRankNonlocalVelocity.lean` (the near
bounds of the centred velocity difference), `FiniteRankVelocityStrain.lean` and
`FiniteRankVelocityNear.lean` (the velocity terms of `Ŵ₂` near the origin).
`FiniteRankTailStream.lean` uses `IsHalfPlaneStream.exists_abs_partialDeriv_le` and
`norm_fderiv_sub_le_of_iteratedFDeriv_le` for the mode stream.

## What stays open

The vorticity budgets of the modes (`ModeVorticityCertificates`) are a hypothesis of the
expansion, with `P.Spec` and the bundle. The constants are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.92), Section 6.4.9.
-/

@[expose] public noncomputable section

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology

open PDE (partialDeriv_congr_nhds partialDeriv_const_smul partialDeriv_sub)

open PDE (norm_iteratedPartialDeriv_le_norm_iteratedFDeriv partialDeriv_coord)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-- **The derivatives of the half-plane stream of a `C^{1,1/2}` vorticity**: for `R₀ > 0` there is
`C` such that for every vorticity `ω` of class `C²`, odd in `x₀`, vanishing on the closed upper
half-plane beyond `R₀`, with `|ω| ≤ N`, `‖Dω‖ ≤ N` and `‖Dω(y) - Dω(z)‖ ≤ N |y - z|^{1/2}` there,
and every half-plane stream `ψ` of `ω`, the second and third derivatives of `ψ` are at most `C N`
on the open upper half-plane: they are derivatives of order one and two of the Biot-Savart
velocity of the compactly supported cutoff of `ω`. It gives the Taylor bounds of the planar
stream that the velocity expansion needs. -/
theorem _root_.Boussinesq.BoundaryBlowup.IsHalfPlaneStream.exists_abs_partialDeriv_le {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃ω ψ : ℝ^2 → ℝ⦄ ⦃N : ℝ⦄, IsHalfPlaneStream ω ψ → ContDiff ℝ 2 ω →
      IsTangentiallyOdd ω → (∀ x : ℝ^2, 0 ≤ x 1 → R₀ < ‖x‖ → ω x = 0) →
      (∀ y : ℝ^2, 0 ≤ y 1 → |ω y| ≤ N) → (∀ y : ℝ^2, 0 ≤ y 1 → ‖fderiv ℝ ω y‖ ≤ N) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
        ‖fderiv ℝ ω y - fderiv ℝ ω z‖ ≤ N * ‖y - z‖ ^ (1 / 2 : ℝ)) →
      ∀ y : ℝ^2, 0 < y 1 →
        (∀ k l : Fin 2, |(∂[l] (∂[k] ψ)) y| ≤ C * N) ∧
          ∀ j k l : Fin 2, |(∂[j] (∂[l] (∂[k] ψ))) y| ≤ C * N := by
  set C := HalfPlaneSystem.biotSavartConst R₀ 1 (1 / 2) with hCdef
  have hC : 0 ≤ C := HalfPlaneSystem.biotSavartConst_nonneg R₀ 1 (1 / 2)
  have hU := HalfPlaneSystem.isVelocityLaw_halfPlaneVelocity R₀
  refine ⟨C, hC, fun ω ψ N hψ hω hodd hsupp h0 h1 hh y hy ↦ ?_⟩
  obtain ⟨ω', hω'c, hω's, hodd', heq⟩ := exists_hasCompactSupport_eqOn_of_eq_zero hω hodd hR₀ hsupp
  have hu : UniqueDiffOn ℝ H̄ := uniqueDiffOn_closedUpper
  have heqOn : EqOn ω' ω H̄ := fun w hw ↦ heq w hw
  -- the within derivatives of `ω'` on the closed half-plane are those of `ω`
  have hwe : ∀ j : ℕ, j ≤ 2 → ∀ z ∈ H̄,
      iteratedFDerivWithin ℝ j ω' H̄ z = iteratedFDeriv ℝ j ω z := by
    intro j hj z hz
    rw [iteratedFDerivWithin_congr heqOn hz,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hω.contDiffAt.of_le (by exact_mod_cast hj)) hz]
  have hN : ∀ j ≤ 1, ∀ z : ℝ^2, 0 ≤ z 1 → ‖iteratedFDerivWithin ℝ j ω' H̄ z‖ ≤ N := by
    intro j hj z hz
    rw [hwe j (by omega) z hz]
    interval_cases j
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact h0 z hz
    · rw [norm_iteratedFDeriv_one]; exact h1 z hz
  have hH : ∀ z w : ℝ^2, 0 ≤ z 1 → 0 ≤ w 1 →
      ‖iteratedFDerivWithin ℝ 1 ω' H̄ z - iteratedFDerivWithin ℝ 1 ω' H̄ w‖ ≤
        N * ‖z - w‖ ^ (1 / 2 : ℝ) := by
    intro z w hz hw
    rw [IncompressibleFlow.norm_iteratedFDerivWithin_one_sub ω' hz hw,
      fderivWithin_congr' heqOn hz, fderivWithin_congr' heqOn hw,
      fderivWithin_eq_fderiv (hu z hz) ((hω.differentiable (by norm_num)) z),
      fderivWithin_eq_fderiv (hu w hw) ((hω.differentiable (by norm_num)) w)]
    exact hh z w hz hw
  have hω'C : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) ω' H̄ :=
    (hω'c.of_le (by norm_num)).contDiffOn
  have hs : ∀ z : ℝ^2, 0 ≤ z 1 → R₀ < ‖z‖ → ω' z = 0 := fun z hz hzR ↦ by
    rw [heq z hz]; exact hsupp z hz hzR
  set U := halfPlaneVelocity ω' with hUdef
  have hUC : ContDiffOn ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) U H̄ :=
    hU.contDiffOn_succ le_rfl (by norm_num) (by norm_num) le_rfl hω'C hs hN hH
  have hUb : ∀ j ≤ 1 + 1, ∀ z : ℝ^2, 0 ≤ z 1 → ‖iteratedFDerivWithin ℝ j U H̄ z‖ ≤ C * N :=
    hU.norm_iteratedFDerivWithin_le le_rfl (by norm_num) (by norm_num) le_rfl hω'C hs hN hH
  -- at the interior point `y` the stream is the Green potential of `ω'`
  have hψ' : IsHalfPlaneStream ω' ψ := hψ.congr_vorticity fun x hx ↦ heq x (le_of_lt hx)
  have hev : ψ =ᶠ[𝓝 y] GreenFunction.halfSpaceGreenPotential ω' :=
    hψ'.eventuallyEq_halfSpaceGreenPotential (hω'c.of_le (by norm_num)) hω's hodd' hy
  set G := GreenFunction.halfSpaceGreenPotential ω' with hGdef
  have hG0 : ∂[(0 : Fin 2)] G = fun z ↦ U z 1 := (halfPlaneVelocity_one ω').symm
  have hG1 : ∂[(1 : Fin 2)] G = fun z ↦ -U z 0 := by
    have h := halfPlaneVelocity_zero ω'
    funext z
    have := congrFun h z
    simp only [Pi.neg_apply] at this
    linarith
  have hyH : H̄ ∈ 𝓝 y := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  have hUy : ContDiffAt ℝ 2 U y := hUC.contDiffAt hyH
  have hcomp : ∀ i : Fin 2, ∀ n ≤ 2,
      ‖iteratedFDeriv ℝ n (fun z ↦ U z i) y‖ ≤ C * N := by
    intro i n hn
    have hL := (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).norm_iteratedFDeriv_comp_left (f := U)
      (hUy.of_le (by exact_mod_cast hn)) (le_refl (n : WithTop ℕ∞))
    have hp : ‖(EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      simpa using PiLp.norm_apply_le v i
    have hw : ‖iteratedFDeriv ℝ n U y‖ ≤ C * N := by
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv hu (hUy.of_le (by exact_mod_cast hn))
        (le_of_lt hy : 0 ≤ y 1)]
      exact hUb n (by omega) y (le_of_lt hy)
    calc ‖iteratedFDeriv ℝ n (fun z ↦ U z i) y‖ ≤
          ‖(EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ)‖ * ‖iteratedFDeriv ℝ n U y‖ := hL
      _ ≤ 1 * (C * N) := mul_le_mul hp hw (norm_nonneg _) zero_le_one
      _ = C * N := one_mul _
  have hci : ∀ i : Fin 2, ContDiffAt ℝ 2 (fun z ↦ U z i) y := fun i ↦
    (EuclideanSpace.proj i : ℝ^2 →L[ℝ] ℝ).contDiff.contDiffAt.comp y hUy
  -- the derivatives of `ψ` near `y` are those of the components of `U`
  have hk : ∀ k : Fin 2, ∃ (i : Fin 2) (a : ℝ), |a| = 1 ∧
      ∂[k] ψ =ᶠ[𝓝 y] fun z ↦ a * U z i := by
    intro k
    fin_cases k
    · refine ⟨1, 1, by simp, ?_⟩
      have := hev.partialDeriv (0 : Fin 2)
      rw [hG0] at this
      simpa using this
    · refine ⟨0, -1, by simp, ?_⟩
      have := hev.partialDeriv (1 : Fin 2)
      rw [hG1] at this
      simpa using this
  refine ⟨fun k l ↦ ?_, fun j k l ↦ ?_⟩
  · obtain ⟨i, a, ha, hka⟩ := hk k
    rw [partialDeriv_congr_nhds l hka, partialDeriv_const_mul_apply, abs_mul, ha, one_mul]
    have h := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [l] (f := fun z ↦ U z i)
      ((hci i).of_le (by norm_num))
    rw [Real.norm_eq_abs] at h
    exact h.trans (hcomp i 1 (by norm_num))
  · obtain ⟨i, a, ha, hka⟩ := hk k
    rw [partialDeriv_congr_nhds j (hka.partialDeriv l)]
    have e : ∂[l] (fun z ↦ a * U z i) = fun z ↦ a * (∂[l] fun z ↦ U z i) z := by
      funext z; exact partialDeriv_const_smul a (f := fun z ↦ U z i)
    rw [e, partialDeriv_const_mul_apply, abs_mul, ha, one_mul]
    have h := norm_iteratedPartialDeriv_le_norm_iteratedFDeriv [j, l] (f := fun z ↦ U z i)
      (hci i)
    rw [Real.norm_eq_abs] at h
    exact h.trans (hcomp i 2 le_rfl)

/-- **The `C^{1,1/2}` norm from the `C²` bounds**: if `|f|`, `‖Df‖` and `‖D²f‖` are at most `K` on
the closed upper half-plane, then `Df` is `2 K`-Hölder of exponent `1/2` there. -/
theorem norm_fderiv_sub_le_of_iteratedFDeriv_le {f : ℝ^2 → ℝ} (hf : ContDiff ℝ 2 f)
    {K : ℝ} (hK : ∀ k ≤ 2, ∀ x : ℝ^2, 0 ≤ x 1 → ‖iteratedFDeriv ℝ k f x‖ ≤ K)
    {y z : ℝ^2} (hy : 0 ≤ y 1) (hz : 0 ≤ z 1) :
    ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ 2 * K * ‖y - z‖ ^ (1 / 2 : ℝ) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by norm_num) y hy)
  have hd : ∀ x ∈ {x : ℝ^2 | 0 ≤ x 1}, DifferentiableAt ℝ (fderiv ℝ f) x := fun x _ ↦
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hb : ∀ x ∈ {x : ℝ^2 | 0 ≤ x 1}, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ K := fun x hx ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hK 2 le_rfl x hx
  have hlip := (PDE.Analysis.convex_closedUpperHalfPlane).norm_image_sub_le_of_norm_fderiv_le hd hb
    (show z ∈ {x : ℝ^2 | 0 ≤ x 1} from hz) (show y ∈ {x : ℝ^2 | 0 ≤ x 1} from hy)
  have h1 : ∀ x : ℝ^2, 0 ≤ x 1 → ‖fderiv ℝ f x‖ ≤ K := fun x hx ↦ by
    rw [← norm_iteratedFDeriv_one]; exact hK 1 (by norm_num) x hx
  set h := ‖y - z‖ with hh
  have hh0 : 0 ≤ h := norm_nonneg _
  rcases le_or_gt h 1 with h1' | h1'
  · have : h ≤ h ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh0).symm
        _ ≤ 1 * Real.sqrt h := mul_le_mul_of_nonneg_right
            (Real.sqrt_le_one.mpr h1') (Real.sqrt_nonneg _)
        _ = Real.sqrt h := one_mul _
    calc ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ K * h := hlip
      _ ≤ K * h ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left this hK0
      _ ≤ 2 * K * h ^ (1 / 2 : ℝ) := by
          have : 0 ≤ K * h ^ (1 / 2 : ℝ) := mul_nonneg hK0 (Real.rpow_nonneg hh0 _)
          linarith
  · have : 1 ≤ h ^ (1 / 2 : ℝ) := Real.one_le_rpow h1'.le (by norm_num)
    calc ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ ‖fderiv ℝ f y‖ + ‖fderiv ℝ f z‖ := norm_sub_le _ _
      _ ≤ 2 * K * 1 := by linarith [h1 y hy, h1 z hz]
      _ ≤ 2 * K * h ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left this (by positivity)

/-- **The axis factor of the horizontal velocity remainder**: if `φ` is a rescaled stream and `ψ` a
half-plane stream, both odd in `x₀`, the horizontal velocities vanish on the vertical axis, so a
bound `A |z|²` of the horizontal derivative of `u_E,0 - u_2D,0 - s x₀` on `{x₁ > 0, |x| < 1/2}`
gives `|u_E,0 - u_2D,0 - s x₀| ≤ A |x₀| |x|²` there. -/
theorem abs_horizontalVelocityRemainder_le {c s A : ℝ} {ω ω' φ ψ : ℝ^2 → ℝ}
    (hφ : IsRescaledStream c ω φ) (hψ : IsHalfPlaneStream ω' ψ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hA : 0 ≤ A)
    (hd : ∀ z : ℝ^2, 0 < z 1 → ‖z‖ < 1 / 2 →
      |(∂[(0 : Fin 2)] fun w ↦ rescaledVelocity c φ w 0) z -
        (∂[(0 : Fin 2)] fun w ↦ planarStreamVelocity ψ w 0) z - s| ≤ A * ‖z‖ ^ 2)
    {y : ℝ^2} (hy1 : 0 < y 1) (hy : ‖y‖ < 1 / 2) :
    |rescaledVelocity c φ y 0 - planarStreamVelocity ψ y 0 - s * y 0| ≤ A * |y 0| * ‖y‖ ^ 2 := by
  have hwall : ∀ z : ℝ^2, ‖z‖ < 1 / 2 → radius c z ≠ 0 := fun z hz ↦ by
    have hz1 : |z 1| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z 1
    have := abs_le.1 (hz1.trans hz.le)
    have : c * z 1 < 1 := by nlinarith
    rw [radius]
    linarith
  have hψax : ∀ x ∈ upperHalfPlane, x 0 = 0 → ψ x = 0 := fun x hx hx0 ↦
    hψ.odd.apply_eq_zero hx0 (le_of_lt (show (0 : ℝ) < x 1 from hx))
  have hψc : ∀ z : ℝ^2, 0 < z 1 → ContDiffAt ℝ 2 ψ z := fun z hz ↦
    hψ.contDiffOn.contDiffAt (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hz)
  have hdu : ∀ z : ℝ^2, 0 < z 1 → ‖z‖ < 1 / 2 →
      DifferentiableAt ℝ (fun w ↦ rescaledVelocity c φ w 0) z := fun z _ hz ↦
    differentiableAt_rescaledVelocity_apply_zero hφ.contDiff (hwall z hz)
  have hdv : ∀ z : ℝ^2, 0 < z 1 → DifferentiableAt ℝ (fun w ↦ planarStreamVelocity ψ w 0) z :=
    fun z hz ↦ by
      have e : (fun w ↦ planarStreamVelocity ψ w 0) = fun w ↦ -(∂[(1 : Fin 2)] ψ) w :=
        funext fun w ↦ planarStreamVelocity_apply_zero _ w
      rw [e]
      exact (((hψc z hz).partialDeriv 1
        (by norm_num : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)).neg
  have hdl : ∀ z : ℝ^2, DifferentiableAt ℝ (fun w : ℝ^2 ↦ s * w 0) z := fun z ↦
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z 0).differentiableAt.const_mul s
  have hax := PDE.Analysis.abs_le_mul_abs_pow_mul_pow_of_partialDeriv_zero_le
    (g := fun z ↦ rescaledVelocity c φ z 0 - planarStreamVelocity ψ z 0 - s * z 0) (r := 1 / 2)
    (a := 0) (m := 2) hA (fun z hz1 hz ↦ ((hdu z hz1 hz).sub (hdv z hz1)).sub (hdl z))
    (fun z hz0 hz1 _ ↦ by
      have h1 : rescaledVelocity c φ z 0 = 0 :=
        rescaledVelocity_apply_zero_eq_zero hφ.odd (hφ.contDiff.differentiable (by norm_num) z)
          hz0 hz1.le
      have h2 : planarStreamVelocity ψ z 0 = 0 := by
        rw [planarStreamVelocity_apply_zero,
          PDE.Common.partialDeriv_eq_zero_of_eqOn_hyperplane (i := 0) (j := 1) (by decide)
            isOpen_upperHalfPlane hψax hz1 hz0 ((hψc z hz1).differentiableAt (by norm_num)),
          neg_zero]
      simp [h1, h2, hz0])
    (fun z hz1 hz ↦ by
      rw [partialDeriv_sub
          (f := fun w ↦ rescaledVelocity c φ w 0 - planarStreamVelocity ψ w 0)
          (g := fun w ↦ s * w 0) ((hdu z hz1 hz).sub (hdv z hz1)) (hdl z),
        partialDeriv_sub (f := fun w ↦ rescaledVelocity c φ w 0)
          (g := fun w ↦ planarStreamVelocity ψ w 0) (hdu z hz1 hz) (hdv z hz1),
        partialDeriv_const_mul_apply, partialDeriv_coord]
      simpa using hd z hz1 hz) hy1 hy
  simpa using hax

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- The weighted class of a source `f` that agrees with `ω₂` on the closed upper half-plane, from
the bounds of `ω₂`: `‖x‖²/(1 + ‖x‖²) f` has source norm at most `M = max(C_V, 0)`, `|f| ≤ M |x|`
and `x₁ f` has source norm at most `C₁ M`. -/
private theorem weightedClass_of_eqOn {ω₂ f : ℝ^2 → ℝ} {CV C₁ : ℝ}
    (h₂ : ∀ y : ℝ^2, 0 ≤ y 1 → f y = ω₂ y)
    (hV₁ : sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω₂ x) ≤ ENNReal.ofReal CV)
    (hV₂ : ∀ y : ℝ^2, 0 < y 1 → |ω₂ y| ≤ CV * ‖y‖)
    (hU : (∀ y : ℝ^2, 0 < y 1 → |ω₂ y| ≤ max CV 0 * ‖y‖) →
      sourceNorm (fun x ↦ x 1 * ω₂ x) ≤ ENNReal.ofReal (C₁ * max CV 0)) :
    sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal (max CV 0) ∧
      (∀ y : ℝ^2, 0 < y 1 → |f y| ≤ max CV 0 * ‖y‖) ∧
      sourceNorm (fun x ↦ x 1 * f x) ≤ ENNReal.ofReal (C₁ * max CV 0) := by
  have hlinM : ∀ y : ℝ^2, 0 < y 1 → |ω₂ y| ≤ max CV 0 * ‖y‖ := fun y hy ↦
    (hV₂ y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hw : EqOn (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω₂ x)
      (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) quadrant := fun y hy ↦ by
    simp only [h₂ y hy.2.le]
  have hq : EqOn (fun x ↦ x 1 * ω₂ x) (fun x ↦ x 1 * f x) quadrant := fun y hy ↦ by
    simp only [h₂ y hy.2.le]
  refine ⟨?_, fun y hy ↦ ?_, ?_⟩
  · rw [← sourceNorm_congr hw]
    exact hV₁.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · rw [h₂ y hy.le]
    exact hlinM y hy
  · rw [← sourceNorm_congr hq]
    exact hU hlinM

/-- The scale and the error constant: `c (1 + S) < A δ` with `c > 0` and `S ≥ 1` gives `c ≤ A δ`
and `C_w c (S M + C₁ M) ≤ C_w A (M + C₁ M) δ`. -/
private theorem scale_le_and_error_le {c S A δ Cw C₁ M : ℝ} (hc : 0 < c) (hS1 : 1 ≤ S)
    (hcS : c * (1 + S) < A * δ) (hCw : 0 ≤ Cw) (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M) :
    c ≤ A * δ ∧ Cw * c * (S * M + C₁ * M) ≤ Cw * A * (M + C₁ * M) * δ := by
  have hcS' : c * S ≤ A * δ := by
    have : c * S ≤ c * (1 + S) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith
  have hc1 : c ≤ A * δ := by
    have : c ≤ c * S := le_mul_of_one_le_right hc.le hS1
    linarith
  refine ⟨hc1, ?_⟩
  calc Cw * c * (S * M + C₁ * M) = Cw * ((c * S) * M + c * (C₁ * M)) := by ring
    _ ≤ Cw * ((A * δ) * M + (A * δ) * (C₁ * M)) := by
        have : 0 ≤ C₁ * M := by positivity
        gcongr
    _ = Cw * A * (M + C₁ * M) * δ := by ring

/-- The strain coefficient times the scale: from `|-m - σ| ≤ K_s δ` and `|σ| ≤ K'`,
`|c m| ≤ A (K_s + K') δ` for `0 < c ≤ A δ` and `δ ≤ 1`. -/
private theorem abs_mul_le_of_strain {c m σ Ks K' A δ : ℝ} (hc : 0 < c) (hc1 : c ≤ A * δ)
    (hKs : 0 ≤ Ks) (hδ1 : δ ≤ 1) (hs : |-m - σ| ≤ Ks * δ) (hσ : |σ| ≤ K') :
    |c * m| ≤ A * (Ks + K') * δ := by
  have : Ks * δ ≤ Ks := mul_le_of_le_one_right hKs hδ1
  have hm : |m| ≤ Ks + K' := by
    obtain ⟨a1, a2⟩ := abs_le.1 hs
    obtain ⟨b1, b2⟩ := abs_le.1 hσ
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos hc]
  calc c * |m| ≤ (A * δ) * (Ks + K') :=
        mul_le_mul hc1 hm (abs_nonneg _) (by linarith [abs_nonneg m])
    _ = A * (Ks + K') * δ := by ring

/-- The value and gradient bounds `|ω| ≤ 2K₄` and `‖Dω‖ ≤ 2K₄` on the closed upper half-plane
from the bounds `K₄` of the derivatives of order at most two there. -/
private theorem abs_and_norm_fderiv_le_of_iteratedFDeriv {ω : ℝ^2 → ℝ} {K₄ : ℝ}
    (hb : ∀ k ≤ 2, ∀ x : ℝ^2, 0 ≤ x 1 → ‖iteratedFDeriv ℝ k ω x‖ ≤ K₄) :
    (∀ y : ℝ^2, 0 ≤ y 1 → |ω y| ≤ 2 * K₄) ∧ ∀ y : ℝ^2, 0 ≤ y 1 → ‖fderiv ℝ ω y‖ ≤ 2 * K₄ := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have := hb 0 (by norm_num) y hy
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    linarith [abs_nonneg (ω y)]
  · have := hb 1 (by norm_num) y hy
    rw [norm_iteratedFDeriv_one] at this
    linarith [norm_nonneg (fderiv ℝ ω y)]

/-- The Taylor bounds of a jet stream `ψ` near the origin from a bound `K` of its second and third
derivatives on the open upper half-plane: `|streamStrain ψ| ≤ K`, and for every `M₃ ≥ K` the
Hessian is within `2 M₃ |y|` of its value at the origin and the gradient within `4 M₃ |y|²` of
its linear part, for `|y| < 1`. -/
private theorem jetStream_hessian_bounds {ψ : ℝ^2 → ℝ} (hψj : IsJetStream ψ) {K : ℝ}
    (hK : 0 ≤ K) (hSch : ∀ y : ℝ^2, 0 < y 1 → (∀ k l : Fin 2, |(∂[l] (∂[k] ψ)) y| ≤ K) ∧
      ∀ j k l : Fin 2, |(∂[j] (∂[l] (∂[k] ψ))) y| ≤ K) {M₃ : ℝ} (hM₃ : K ≤ M₃) :
    |streamStrain ψ| ≤ K ∧
      (∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k l : Fin 2,
        |(∂[l] (∂[k] ψ)) y - (if k = l then 0 else mixedDerivAtOrigin ψ)| ≤ 2 * M₃ * ‖y‖) ∧
      ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k : Fin 2,
        |(∂[k] ψ) y - mixedDerivAtOrigin ψ * (if k = 0 then y 1 else y 0)| ≤
          4 * M₃ * ‖y‖ ^ 2 := by
  have h3S : ∀ w : ℝ^2, 0 < w 1 → ‖w‖ < 1 → ∀ j k l : Fin 2,
      |(∂[j] (∂[l] (∂[k] ψ))) w| ≤ K := fun w hw1 _ j k l ↦ (hSch w hw1).2 j k l
  refine ⟨?_, fun w hw1 hw k l ↦ ((hψj.abs_partialDeriv_sub_le hK h3S hw1 hw).1 k l).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)),
    fun w hw1 hw k ↦ ((hψj.abs_partialDeriv_sub_le hK h3S hw1 hw).2 k).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  rw [streamStrain, abs_neg]
  have hlim := tendsto_originLimit (hψj.exists_tendsto [0, 1] (by norm_num))
  have := neBot_upperHalfPlane
  exact le_of_tendsto hlim.abs (eventually_nhdsWithin_of_forall fun z hz ↦ (hSch z hz).1 1 0)

/-- The error constant of the expansions: `C (MD + c (X + MD)) ≤ C (MD0 + A (X + MD0)) δ` when
`0 ≤ MD ≤ MD0 δ`, `0 ≤ c ≤ A δ`, `δ ≤ 1` and `C, MD0, X ≥ 0`. -/
private theorem error_constant_le {C MD MD0 c A δ X : ℝ} (hC : 0 ≤ C) (hMD : 0 ≤ MD)
    (hMDb : MD ≤ MD0 * δ) (hMD0 : 0 ≤ MD0) (hδ1 : δ ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ A * δ)
    (hX : 0 ≤ X) : C * (MD + c * (X + MD)) ≤ C * (MD0 + A * (X + MD0)) * δ := by
  have h1 : c * (X + MD) ≤ A * δ * (X + MD0) := by
    have : X + MD ≤ X + MD0 := by
      have : MD0 * δ ≤ MD0 := mul_le_of_le_one_right hMD0 hδ1
      linarith
    exact mul_le_mul hc1 this (by linarith) (by linarith)
  calc C * (MD + c * (X + MD)) ≤ C * (MD0 * δ + A * δ * (X + MD0)) := by gcongr
    _ = C * (MD0 + A * (X + MD0)) * δ := by ring

/-- The Hölder increments of the second derivatives of a jet stream near the origin from a bound
`K` of its third derivatives on the open upper half-plane:
`|∂ₗ∂ₖψ(x) - ∂ₗ∂ₖψ(z)| ≤ 2K |x|^{1/2} |x - z|^{1/2}` for `|x| < 1` and `32 |x - z| ≤ |x|`. -/
private theorem abs_hessian_sub_le_of_third {ψ : ℝ^2 → ℝ} (hψj : IsJetStream ψ) {K : ℝ}
    (hK : 0 ≤ K) (h3 : ∀ y : ℝ^2, 0 < y 1 → ∀ j k l : Fin 2, |(∂[j] (∂[l] (∂[k] ψ))) y| ≤ K) :
    ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → ‖x‖ < 1 → 32 * ‖x - z‖ ≤ ‖x‖ → ∀ k l : Fin 2,
      |(∂[l] (∂[k] ψ)) x - (∂[l] (∂[k] ψ)) z| ≤
        (2 * K) * ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  intro x z hx1 hz1 hx hxz k l
  have hzx : ‖z‖ < 2 := by
    have := norm_le_norm_add_norm_sub' z x
    rw [norm_sub_rev] at this
    linarith
  have hd : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 → DifferentiableAt ℝ (∂[l] (∂[k] ψ)) y :=
    fun y hy1 _ ↦ hψj.differentiableAt [l, k] (by norm_num) hy1
  have h := PDE.Analysis.abs_sub_le_mul_norm_sub_of_partialDeriv_le hd
    (K := 2 * K) (fun y hy1 _ ↦ by
      linarith [h3 y hy1 0 k l, h3 y hy1 1 k l]) hx1 (by linarith) hz1 hzx
  refine h.trans ?_
  have ht0 := norm_nonneg (x - z)
  have htx : ‖x - z‖ ≤ ‖x‖ := by linarith
  have e : ‖x - z‖ = ‖x - z‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add' ht0 (by norm_num)]; norm_num
  have h3 : ‖x - z‖ ^ (1 / 2 : ℝ) ≤ ‖x‖ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow ht0 htx (by norm_num)
  calc 2 * K * ‖x - z‖ = 2 * K * (‖x - z‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) := by rw [← e]
    _ ≤ 2 * K * (‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) := by gcongr
    _ = _ := by ring

/-- The mode stream at a time of a supported history: `ψ₂` is a half-plane stream of `ω̂₂`, which
is odd in `x₀` and vanishes on the closed upper half-plane beyond the radius `2L + 1`, and `ψ₂` is
a jet stream. -/
private theorem modeStream_facts (C : Certificates P D B) {χ : ℝ → ℝ} {ν ν₂ δ t : ℝ}
    {S : SplitHistory} (hS : S.IsSupportedHistory P D χ ν ν₂ δ) (ht : t ∈ Icc 0 S.horizon) :
    IsHalfPlaneStream (S.finiteRankPart P D χ ν t).omega (S.modeStream t) ∧
      IsTangentiallyOdd (S.finiteRankPart P D χ ν t).omega ∧
      (∀ x : ℝ^2, 0 ≤ x 1 → 2 * max B.spaceTime.support 0 + 1 < ‖x‖ →
        (S.finiteRankPart P D χ ν t).omega x = 0) ∧ IsJetStream (S.modeStream t) := by
  have hcoef := hS.split.continuousOn_coefficient_Icc ht
  have hW₂ : S.perturbation P χ ν t - S.remainder t = S.finiteRankPart P D χ ν t := by
    rw [hS.split.eq_sub t ht, sub_sub_cancel]
  have hψF : IsHalfPlaneStream (S.finiteRankPart P D χ ν t).omega (S.modeStream t) := by
    have := hS.split.modeStream t ht
    rw [hW₂] at this
    exact this
  have hreg3 : ContDiff ℝ 3 (S.finiteRankPart P D χ ν t).omega :=
    C.contDiff_duhamelSum_component ht.1 hcoef 0
  have hodd : IsTangentiallyOdd (S.finiteRankPart P D χ ν t).omega :=
    FiniteRankData.isTangentiallyOdd_duhamelSum_omega ht.1 fun m τ hτ ↦
      (C.spaceTime.odd m τ hτ).1
  have hR : (0 : ℝ) < 2 * max B.spaceTime.support 0 + 1 := by positivity
  have hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → 2 * max B.spaceTime.support 0 + 1 < ‖x‖ →
      (S.finiteRankPart P D χ ν t).omega x = 0 :=
    fun x hx hxL ↦ C.duhamelSum_component_eq_zero_of_lt_norm ht.1 0 hx hxL
  exact ⟨hψF, hodd, hsupp, hψF.isJetStream_of_eq_zero hreg3 hodd hR hsupp⟩

/-- **The second-order expansion of the velocities of the finite-rank part near the origin**,
Part I, Section 6.4.9: from `P.Spec`, the certificate bundle and the vorticity budgets of the modes
there are `K ≥ 0` and `ν₁ ≥ 1` such that for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹` and every time of the bootstrap
premise, the 3D velocity `u` of `φ₂ = φ - φ₁` and the planar velocity `u_2D` of `ψ₂` satisfy, at
every `x` with `x₁ > 0` and `|x| < 1/2`, with `s = -φ₂,xy(0) - c_ω(ψ₂)` and `m = φ₂,xy(0)`:
the gradient of `u - u_2D - s (x₀, -x₁) - (0, (C_l m/2) x₁²)` is at most `K δ |x|²` and the
difference itself at most `K δ |x|³`, its horizontal component at most `K δ |x₀| |x|²` (it vanishes
on the axis); moreover `|s| ≤ K δ` (`exists_abs_modeStrain_sub_le`) and `|C_l m| ≤ K δ`. The error
source `Ω(ω̂₂) - ω̂₂` is `O(δ)` in `X₁` (the
estimate of the field `modeSource`), and the planar stream of `ω̂₂` has uniformly bounded second
and third derivatives (`IsHalfPlaneStream.exists_abs_partialDeriv_le` with the uniform `C^{4,1}`
bounds of `Ŵ₂`). The comparisons of `Ŵ₂` near the origin, where the weights are singular, rest on
this expansion. -/
theorem exists_finiteRankVelocity_expansion (hP : P.Spec) (C : Certificates P D B)
    {b : D.Mode → ℝ} (hV : ModeVorticityCertificates D b) {χ : ℝ → ℝ} {ν₂ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t →
      |-(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (fun w ↦ S.stream t w - S.remainderStream t w))) 0 -
          streamStrain (S.modeStream t)| ≤ K * δ ∧
      |S.scale t * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
          (fun w ↦ S.stream t w - S.remainderStream t w))) 0| ≤ K * δ ∧
      (∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 / 2 →
        (∀ k : Fin 2,
          |(∂[k] fun z ↦ rescaledVelocity (S.scale t)
                (fun w ↦ S.stream t w - S.remainderStream t w) z 0) y -
            (∂[k] fun z ↦ planarStreamVelocity (S.modeStream t) z 0) y -
            (if k = 0 then -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
                (fun w ↦ S.stream t w - S.remainderStream t w))) 0 -
              streamStrain (S.modeStream t) else 0)| ≤ K * δ * ‖y‖ ^ 2) ∧
        (∀ k : Fin 2,
          |(∂[k] fun z ↦ rescaledVelocity (S.scale t)
                (fun w ↦ S.stream t w - S.remainderStream t w) z 1) y -
            (∂[k] fun z ↦ planarStreamVelocity (S.modeStream t) z 1) y -
            (if k = 0 then 0 else -(-(∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
                (fun w ↦ S.stream t w - S.remainderStream t w))) 0 -
              streamStrain (S.modeStream t)) + S.scale t * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
                (fun w ↦ S.stream t w - S.remainderStream t w))) 0 * y 1)| ≤
            K * δ * ‖y‖ ^ 2) ∧
        |rescaledVelocity (S.scale t) (fun w ↦ S.stream t w - S.remainderStream t w) y 0 -
            planarStreamVelocity (S.modeStream t) y 0 -
            (-(∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
                (fun w ↦ S.stream t w - S.remainderStream t w))) 0 -
              streamStrain (S.modeStream t)) * y 0| ≤ K * δ * ‖y‖ ^ 3 ∧
        |rescaledVelocity (S.scale t) (fun w ↦ S.stream t w - S.remainderStream t w) y 1 -
            planarStreamVelocity (S.modeStream t) y 1 +
            (-(∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
                (fun w ↦ S.stream t w - S.remainderStream t w))) 0 -
              streamStrain (S.modeStream t)) * y 1 -
            S.scale t * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
                (fun w ↦ S.stream t w - S.remainderStream t w))) 0 / 2 * y 1 ^ 2| ≤
          K * δ * ‖y‖ ^ 3 ∧
        |rescaledVelocity (S.scale t) (fun w ↦ S.stream t w - S.remainderStream t w) y 0 -
            planarStreamVelocity (S.modeStream t) y 0 -
            (-(∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
                (fun w ↦ S.stream t w - S.remainderStream t w))) 0 -
              streamStrain (S.modeStream t)) * y 0| ≤ K * δ * |y 0| * ‖y‖ ^ 2) ∧
      ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → ‖x‖ < 1 / 4 → 32 * ‖x - z‖ ≤ ‖x‖ → ∀ k : Fin 2,
        |((∂[k] fun y ↦ rescaledVelocity (S.scale t)
                (fun w ↦ S.stream t w - S.remainderStream t w) y 0) x -
              (∂[k] fun y ↦ planarStreamVelocity (S.modeStream t) y 0) x) -
            ((∂[k] fun y ↦ rescaledVelocity (S.scale t)
                (fun w ↦ S.stream t w - S.remainderStream t w) y 0) z -
              (∂[k] fun y ↦ planarStreamVelocity (S.modeStream t) y 0) z)| ≤
          K * δ * ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) ∧
        |((∂[k] fun y ↦ rescaledVelocity (S.scale t)
                (fun w ↦ S.stream t w - S.remainderStream t w) y 1) x -
              (∂[k] fun y ↦ planarStreamVelocity (S.modeStream t) y 1) x -
              (if k = 0 then 0 else S.scale t * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
                (fun w ↦ S.stream t w - S.remainderStream t w))) 0 * x 1)) -
            ((∂[k] fun y ↦ rescaledVelocity (S.scale t)
                (fun w ↦ S.stream t w - S.remainderStream t w) y 1) z -
              (∂[k] fun y ↦ planarStreamVelocity (S.modeStream t) y 1) z -
              (if k = 0 then 0 else S.scale t * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
                (fun w ↦ S.stream t w - S.remainderStream t w))) 0 * z 1))| ≤
          K * δ * ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨νE, CE, hνE, hCE, hE⟩ := exists_rescaledVelocity_sub_planarStreamVelocity_expansion
  obtain ⟨νI, CI, hνI, hCI, hInc⟩ := exists_rescaledVelocity_sub_planarStreamVelocity_increment
  obtain ⟨νw, Cw, hνw, -, hCw, hJ⟩ := exists_sourceNorm_mainSource_sub_le_of_height
  obtain ⟨C₁, Lh, hC₁, -, hU⟩ := SplitHistory.exists_finiteRankPart_omega_le C
  set L := max B.spaceTime.support 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  obtain ⟨CS, hCS, hSb⟩ := IsHalfPlaneStream.exists_abs_partialDeriv_le
    (R₀ := 2 * L + 1) (by positivity)
  obtain ⟨CV, ν₀, hν₀, hFV⟩ := finiteRankVorticityBound_of_certificates hP C hV (χ := χ)
    (ν₂ := ν₂) (ν₁ := max 1 (2 * (1 + L) / min (min νw νE) (min νI 1))) (le_max_left _ _)
  have hν₀1 : 1 ≤ ν₀ := (le_max_left _ _).trans hν₀
  obtain ⟨K₄, ν₁, hK₄, hν₀₁, hreg4⟩ := SplitHistory.exists_finiteRankPart_iteratedFDeriv_le
    (χ := χ) (ν₂ := ν₂) hP C hν₀1
  have hν₁1 : 1 ≤ ν₁ := hν₀1.trans hν₀₁
  obtain ⟨Ks, νs, hKs, hν₁s, hstrain⟩ :=
    exists_abs_modeStrain_sub_le hP C hV (χ := χ) (ν₂ := ν₂) hν₁1
  set M := max CV 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  set N := 2 * K₄ with hNdef
  have hN0 : 0 ≤ N := by positivity
  set A := 2 * (1 + L) with hA
  have hA0 : 0 < A := by positivity
  set MD0 := Cw * A * (M + C₁ * M) with hMD0
  set K := CE * (MD0 + A * (2 * (CS * N) + MD0)) with hKdef
  set KI := CI * (MD0 + A * (3 * (CS * N) + MD0)) with hKIdef
  have hMD00 : 0 ≤ MD0 := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hKI0 : 0 ≤ KI := by positivity
  set Kt := K + Ks + A * (Ks + CS * N) + KI with hKtdef
  refine ⟨Kt, νs, by positivity, hν₁1.trans hν₁s,
    fun ν hν' δ hδ' S t ht ↦ ?_⟩
  have hν : ν₁ ≤ ν := hν₁s.trans hν'
  have hδ : δ ≤ ν₁⁻¹ := hδ'.trans (inv_anti₀ (by positivity) hν₁s)
  have hν1 : 1 ≤ ν := hν₁1.trans hν
  have hν0 : 0 < ν := zero_lt_one.trans_le hν1
  have hν₀ν : ν₀ ≤ ν := hν₀₁.trans hν
  have hδ₀ : δ ≤ ν₀⁻¹ := hδ.trans (inv_anti₀ (by positivity) hν₀₁)
  have hS := ht.history.toIsSupportedHistory
  have hδ0 : 0 < δ := hS.delta_pos
  have hδ1 : δ ≤ 1 := hδ.trans (inv_le_one_of_one_le₀ hν₁1)
  have hδA : A * δ ≤ min (min νw νE) (min νI 1) := by
    have h := hδ₀.trans (inv_anti₀ (by positivity) ((le_max_right _ _).trans hν₀))
    rw [inv_div, le_div_iff₀ (by positivity)] at h
    rw [hA]; linarith
  obtain ⟨hEt, hV₁, hV₂⟩ := ht.finiteRankPart_omega_le C hFV hν₀ν hδ₀
  obtain ⟨-, -, -, hcS', -, -, -⟩ := hS.remainder_omega_mem_weighted hP C hν0 ht.mem hEt
  obtain ⟨hIS₂, h₂⟩ := hS.isSupportedRescaledStream_finiteRankPart hP C hν0 ht.mem hEt
  set c := S.scale t with hcdef
  set S' := 2 * S.support t + 2 * L + 1 with hS'def
  set ω₂ := (S.finiteRankPart P D χ ν t).omega with hω₂def
  set f := fun y ↦ PDE.Analysis.evenReflection (S.perturbation P χ ν t).omega y -
    PDE.Analysis.evenReflection (S.remainder t).omega y with hfdef
  set φ₂ : ℝ^2 → ℝ := fun y ↦ S.stream t y - S.remainderStream t y with hφ₂def
  -- the weighted class of `f`
  obtain ⟨hn, hlin, hheight⟩ := weightedClass_of_eqOn (f := f) h₂ hV₁ hV₂
    fun h ↦ (hU χ ν ν₂ δ S hS t ht.mem M h).1
  have hcS : c * (1 + S') < A * δ := hcS'
  have hdiff := hJ hIS₂ (hcS.trans_le (hδA.trans ((min_le_left _ _).trans (min_le_left _ _))))
    hn hlin (by positivity) hheight
  set MD := Cw * c * (S' * M + C₁ * M) with hMDdef
  have hc : 0 < c := hIS₂.scale_pos
  have hS1 : 1 ≤ S' := hIS₂.one_le
  obtain ⟨hc1, hMDb⟩ := scale_le_and_error_le hc hS1 hcS hCw hC₁ hM0
  have hMDnn : 0 ≤ MD := by positivity
  -- the error source
  have hsrc : IsSource (fun z ↦ mainSource c f φ₂ z - f z) MD :=
    ⟨hMDnn, ((continuous_mainSource hIS₂).sub hIS₂.continuous).continuousOn,
      fun y hy ↦ by simp only [mainSource_coordinateReflection hIS₂ hy, hIS₂.odd y hy]; ring,
      hdiff⟩
  -- the streams
  obtain ⟨hψF, hodd, hsupp, hψj⟩ := modeStream_facts C hS ht.mem
  have hψf : IsHalfPlaneStream f (S.modeStream t) :=
    hψF.congr_vorticity fun x hx ↦ h₂ x (le_of_lt hx)
  -- the second and third derivatives of `ψ₂`
  have hmode : ∀ s ∈ Ico 0 t, ∀ k, |S.nonlinearCoefficient P χ ν k s| < nonlinearModeBound k := by
    intro s hs k
    refine (ht.nonlinear_lt s (Ico_subset_Icc_self hs) k).trans_le ?_
    have hE0 : (0 : ℝ) ≤ energyThreshold := by norm_num [energyThreshold]
    have h := mul_le_mul_of_nonneg_right (C.scalar.nonlinearMode_le k) hE0
    simpa [nonlinearModeBound] using h
  obtain ⟨hC4, hbd4, -⟩ := hreg4 ν hν δ hδ S hS t ht.mem ht.energy_lt hmode 0
  have hb2 : ∀ k ≤ 2, ∀ x : ℝ^2, 0 ≤ x 1 → ‖iteratedFDeriv ℝ k ω₂ x‖ ≤ K₄ :=
    fun k hk x hx ↦ hbd4 k (by omega) x hx
  obtain ⟨hω0, hω1⟩ := abs_and_norm_fderiv_le_of_iteratedFDeriv hb2
  have hSch := hSb hψF (hC4.of_le (by norm_num)) hodd hsupp hω0 hω1
    (fun z w hz hw ↦ norm_fderiv_sub_le_of_iteratedFDeriv_le (hC4.of_le (by norm_num)) hb2 hz hw)
  -- the expansion
  have hcE : c * (1 + S') < νE :=
    hcS.trans_le (hδA.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hCSN : 0 ≤ CS * N := by positivity
  have hEK : CE * (MD + c * (CS * N + CS * N + MD)) ≤ K * δ := by
    rw [hKdef, show CS * N + CS * N = 2 * (CS * N) by ring]
    exact error_constant_le hCE hMDnn hMDb hMD00 hδ1 hc.le hc1 (by positivity)
  obtain ⟨hKt, hKIt, hKst, hAt⟩ : K * δ ≤ Kt * δ ∧ KI * δ ≤ Kt * δ ∧ Ks * δ ≤ Kt * δ ∧
      A * (Ks + CS * N) * δ ≤ Kt * δ := by
    have := mul_nonneg hA0.le (add_nonneg hKs hCSN)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact mul_le_mul_of_nonneg_right (by linarith) hδ0.le
  obtain ⟨hψs, hT2, hT1⟩ := jetStream_hessian_bounds hψj hCSN hSch le_rfl
  have hexp := fun (z : ℝ^2) (hz1 : 0 < z 1) (hz : ‖z‖ < 1 / 2) ↦
    (hE hIS₂ hcE hM0 hn hlin hsrc hψf hCSN hCSN (fun w hw1 _ k l ↦ (hSch w hw1).1 k l)
      hT2 hT1).2 z hz1 hz
  -- the strain coefficients
  have hφ₂ : IsRescaledStream c f φ₂ := hIS₂.stream
  have hs : |-(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ₂)) 0 - streamStrain (S.modeStream t)| ≤
      Ks * δ := by
    rw [← partialDeriv_rescaledVelocity_zero_zero hφ₂]
    exact hstrain ν hν' δ hδ' S hS t ht.mem ht.energy_lt hmode
  have hcm : |c * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ₂)) 0| ≤ A * (Ks + CS * N) * δ :=
    abs_mul_le_of_strain hc hc1 hKs hδ1 hs hψs
  refine ⟨hs.trans hKst, hcm.trans hAt, fun y hy1 hy ↦ ?_, fun x z hx1 hz1 hx hxz k ↦ ?_⟩
  swap
  · -- the increments
    have hcI : c * (1 + S') < νI :=
      hcS.trans_le (hδA.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hH3 := abs_hessian_sub_le_of_third hψj hCSN fun y hy1 ↦ (hSch y hy1).2
    have hinc := hInc hIS₂ hcI hM0 hn hlin hsrc hψf hCSN (by positivity : 0 ≤ 2 * (CS * N))
      (fun w hw1 _ k l ↦ (hSch w hw1).1 k l)
      (jetStream_hessian_bounds hψj hCSN hSch (by linarith)).2.1
      (jetStream_hessian_bounds hψj hCSN hSch (by linarith)).2.2 hH3 x z hx1 hz1 hx hxz k
    have hEI : CI * (MD + c * (CS * N + 2 * (CS * N) + MD)) ≤ KI * δ := by
      rw [hKIdef, show CS * N + 2 * (CS * N) = 3 * (CS * N) by ring]
      exact error_constant_le hCI hMDnn hMDb hMD00 hδ1 hc.le hc1 (by positivity)
    have hW0 : 0 ≤ ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
    have hfin : CI * (MD + c * (CS * N + 2 * (CS * N) + MD)) * ‖x‖ ^ (3 / 2 : ℝ) *
        ‖x - z‖ ^ (1 / 2 : ℝ) ≤ Kt * δ * ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
      rw [mul_assoc, mul_assoc (Kt * δ)]
      exact mul_le_mul_of_nonneg_right (hEI.trans hKIt) hW0
    exact ⟨hinc.1.trans hfin, hinc.2.trans hfin⟩
  obtain ⟨g0, g1, g2, g3⟩ := hexp y hy1 hy
  have hn2 : 0 ≤ ‖y‖ ^ 2 := by positivity
  have hn3 : 0 ≤ ‖y‖ ^ 3 := by positivity
  have hE2 := mul_le_mul_of_nonneg_right (hEK.trans hKt) hn2
  have hE3 := mul_le_mul_of_nonneg_right (hEK.trans hKt) hn3
  refine ⟨fun k ↦ (g0 k).trans hE2, fun k ↦ (g1 k).trans hE2, g2.trans hE3, g3.trans hE3, ?_⟩
  -- the axis factor of the horizontal remainder
  have hc1' : c ≤ 1 := hc1.trans (hδA.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine abs_horizontalVelocityRemainder_le hφ₂ hψF hc hc1' (by positivity) (fun z hz1 hz ↦ ?_)
    hy1 hy
  have h := ((hexp z hz1 hz).1 0).trans
    (mul_le_mul_of_nonneg_right (hEK.trans hKt) (by positivity : (0 : ℝ) ≤ ‖z‖ ^ 2))
  simpa using h

end Euler.BoundaryBlowup
