/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import PDE.Hyperbolic.ConservationLaw.Scalar.Characteristics.Breakdown
public import PDE.Solution.Singularity.FiniteTime.NonlinearHeat.ConstantBlowUp
import CAS.ExactTactic

/-!
# Gradient blowup for Burgers' equation

Burgers' equation `u_t + u u_x = 0` carries each value of the datum at its own speed: `u` is
constant on the line `x = ξ + t u₀ (ξ)`. Where the datum decreases, faster values start behind
slower ones, the lines cross, and the slope of `u` becomes infinite when the first two meet.
`Burgers.gradient_blowup` says that for a bounded `C¹` datum whose slope has a negative minimum
`m = u₀' (ξ₀)` the characteristic solution has shock time `T = -1 / m`. It takes the datum at
`t = 0`, is `C¹` and solves the equation on `(0, T)`, it stays within the bound of the datum, and
its slope on the line from `ξ₀` tends to infinity in absolute value as `t` increases to `T`. The
theorem does not say that the solution is continuous at `t = 0`. For `T' > T` no function that is
`C¹` near every point of the closed strip `[0, T'] × ℝ` solves the equation on that strip and takes
the datum at `t = 0`.

This is level 1 of the blowup ladder, after `PowerODE.Blowup`. On the line from `ξ₀` the slope is
`m / (1 + m t)`, which is `-w (t)` for the level-0 solution `w = NonlinearHeat.odeSolution 2 (-m)`
of `w' = w ^ 2`, and `T` is its blowup time. The next level, `Heat.Blowup`, adds diffusion, which
can not stop a quadratic source. Certified data with computed shock times are in `Burgers.Data`.

## How it works

LeanPDE solves every scalar law `u_t + a (u) u_x = 0` by characteristics. Its shock time is the
infimum of the times `t ≥ 0` at which `1 + t a' (u₀ ξ) u₀' (ξ)` vanishes for some `ξ`; below it
the characteristic solution is classical, no classical solution outlives it, and the slope blows
up along a line where the infimum is attained. LeanPDE's `conservationShockTime_eq_of_isGLB`
computes it: when `a' (u₀) u₀'` has infimum `m < 0` the shock time is `-1 / m`. For Burgers `a`
is the identity and the product is `u₀'`.

## Main results

* `Burgers.gradient_blowup`: the exact lifespan `-1 / min u₀'` of the classical solution of
  Burgers' equation and the blowup of its slope.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §3.4.1. <https://doi.org/10.1090/gsm/019>
-/

@[expose] public noncomputable section

open Filter Set Topology PDE.Common
open PDE.Solution.Singularity.FiniteTime

namespace Burgers

open PDE.Hyperbolic.ConservationLaw.Scalar

variable {u₀ : ℝ → ℝ} {M ξ₀ : ℝ}

/-- **Gradient blowup for Burgers' equation.** Let `u₀` be a bounded `C¹` datum whose slope has a
negative minimum `m = u₀' (ξ₀)`, and let `T = -1 / m`. The characteristic solution `u` of
`u_t + u u_x = 0` from `u₀`:
* has shock time `T`, the blowup time of the level-0 solution of `w' = w ^ 2` from `-m`;
* takes the datum at `t = 0`, is `C¹` and solves the equation on `0 < t < T`, and is bounded by
  the bound of the datum; the theorem does not say that `u` is continuous at `t = 0`;
* has slope `-w (t)` on the line `x = ξ₀ + t u₀ (ξ₀)`, with
  `w = NonlinearHeat.odeSolution 2 (-m)`, so the slope there tends to infinity in absolute value
  as `t` increases to `T`;
* cannot be continued: for `T' > T` no `v` that is `C¹` near every point `p` with
  `0 ≤ p 0 ≤ T'` solves the equation at those points and takes the datum at `t = 0`. -/
theorem gradient_blowup (hu₀ : ContDiff ℝ 1 u₀) (hM : ∀ x, |u₀ x| ≤ M)
    (hmin : ∀ x, deriv u₀ ξ₀ ≤ deriv u₀ x) (hneg : deriv u₀ ξ₀ < 0) :
    let T := -1 / deriv u₀ ξ₀
    let u := conservationClassicalSolution id u₀
    conservationShockTime id u₀ = (T : WithTop ℝ) ∧
      T = NonlinearHeat.odeBlowUpTime 2 (-deriv u₀ ξ₀) ∧
      (∀ x, u !₂[0, x] = u₀ x) ∧
      (∀ p : ℝ^2, p 0 ∈ Ioo 0 T →
        ContDiffAt ℝ 1 u p ∧ (∂[(0 : Fin 2)] u) p + u p * (∂[(1 : Fin 2)] u) p = 0) ∧
      (∀ p, |u p| ≤ M) ∧
      (∀ t ∈ Ioo 0 T,
        (∂[(1 : Fin 2)] u) !₂[t, ξ₀ + t * u₀ ξ₀] = -NonlinearHeat.odeSolution 2 (-deriv u₀ ξ₀) t) ∧
      Tendsto (fun t ↦ ‖(∂[(1 : Fin 2)] u) !₂[t, ξ₀ + t * u₀ ξ₀]‖) (𝓝[<] T) atTop ∧
      ∀ T' > T, ¬ ∃ v : ℝ^2 → ℝ, (∀ p : ℝ^2, p 0 ∈ Icc 0 T' → ContDiffAt ℝ 1 v p) ∧
        (∀ p : ℝ^2, p 0 ∈ Icc 0 T' → (∂[(0 : Fin 2)] v) p + v p * (∂[(1 : Fin 2)] v) p = 0) ∧
        ∀ x, v !₂[0, x] = u₀ x := by
  intro T u
  have hm := hneg.ne
  have hid : ∀ y : ℝ, deriv id y = 1 := deriv_id
  have hslope : (fun ξ ↦ deriv id (u₀ ξ) * deriv u₀ ξ) = deriv u₀ := by
    funext ξ
    rw [hid, one_mul]
  have hshock : conservationShockTime id u₀ = (T : WithTop ℝ) := by
    refine conservationShockTime_eq_of_isGLB ?_ hneg
    rw [hslope]
    exact IsLeast.isGLB ⟨⟨ξ₀, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hmin x⟩
  have hlt : ∀ {t : ℝ}, t < T → (t : WithTop ℝ) < conservationShockTime id u₀ := fun ht ↦ by
    rw [hshock]
    exact WithTop.coe_lt_coe.mpr ht
  refine ⟨hshock, ?_, conservationClassicalSolution_initial id u₀, fun p hp ↦ ?_, fun p ↦ hM _,
    fun t ht ↦ ?_, ?_, ?_⟩
  · rw [NonlinearHeat.odeBlowUpTime_two]
    cas using [hm]
  · exact ⟨contDiffAt_conservationClassicalSolution contDiff_id hu₀ hp.1 (hlt hp.2),
      conservationClassicalSolution_satisfies_pde contDiff_id hu₀ hp.1 (hlt hp.2)⟩
  · have h := partialDeriv_space_conservationClassicalSolution_characteristic contDiff_id hu₀
      ht.1 (hlt ht.2) ξ₀
    rw [hid, mul_one] at h
    change (∂[(1 : Fin 2)] u) !₂[t, ξ₀ + t * u₀ ξ₀] = _ at h
    have hd : 1 + t * deriv u₀ ξ₀ ≠ 0 := by
      have := ht.2
      rw [lt_div_iff_of_neg hneg] at this
      linarith
    rw [h, NonlinearHeat.odeSolution_two]
    cas using [hm, hd]
  · have hzero : 1 + T * deriv id (u₀ ξ₀) * deriv u₀ ξ₀ = 0 := by
      rw [hid, mul_one]
      cas using [hm]
    exact tendsto_norm_partialDeriv_space_at_shock contDiff_id hu₀ hshock ξ₀ hzero
  · rintro T' hT' ⟨v, hv, hpde, hinit⟩
    have h := classical_lifespan_le_conservationShockTime contDiff_id hu₀.differentiable_one hv
      hpde hinit
    rw [hshock] at h
    exact (WithTop.coe_le_coe.mp h).not_gt hT'

end Burgers
