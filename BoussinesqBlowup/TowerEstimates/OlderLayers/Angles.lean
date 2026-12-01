/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain
import PDE.Analysis.ODE.Flow.Estimates

/-!
# Angles and the closed stage condition

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `scalar_comparison`: Scalar comparison on `[a, b]` for a continuous `f` differentiable inside.
* `angle_continuity_aux_zc`: The complex wave vector `zc m` is continuous where the wave vector `xiN
  m` is.
* `RInputs.angles_aux_trig`: For `0 ≤ x`, `0 ≤ d` and `x + d ≤ π/2`: `sin(x + d)^2 - sin x^2 ≤ 2 (x
  + d) d` and `sin d^2 ≤ d^2`.
* `RInputs.closed_aux_limle`: An upper bound on `[a, t)` passes to `t` for a function continuous
  from the left at `t`.
-/

public section

noncomputable section
open Real Set MeasureTheory Finset

namespace BoussinesqBlowup
namespace TowerEstimates

open Layer Tower

/-- The Gronwall bound is continuous in its initial value and its time. -/
private theorem scalar_comparison_aux_gb_cont (K c : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ gronwallBound p.1 K c p.2) := by
  by_cases hK : K = 0
  · subst hK
    simp only [gronwallBound_K0]
    fun_prop
  · simp only [gronwallBound_of_K_ne_0 hK]
    fun_prop

/-- Gronwall's inequality on `[a, b]`: if `f' ≤ K f + c` on `(a, b)`, then `f` stays below the
Gronwall bound started at `f a`. -/
private theorem scalar_comparison_aux_core (f : ℝ → ℝ) (a b K c : ℝ)
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ u ∈ Ioo a b, DifferentiableAt ℝ f u)
    (hbound : ∀ u ∈ Ioo a b, deriv f u ≤ K * f u + c) :
    ∀ u ∈ Icc a b, f u ≤ gronwallBound (f a) K c (u - a) := by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with hau | hau
  · subst hau; rw [sub_self, gronwallBound_x0]
  have hstep : ∀ a' ∈ Ioo a u, f u ≤ gronwallBound (f a') K c (u - a') := by
    intro a' ha'
    have hsub : Icc a' u ⊆ Icc a b := Icc_subset_Icc ha'.1.le hu.2
    refine le_gronwallBound_of_liminf_deriv_right_le (f' := deriv f)
        (hcont.mono hsub) ?_ le_rfl ?_ u
      ⟨ha'.2.le, le_rfl⟩
    · intro x hx r hr
      have hxo : x ∈ Ioo a b := ⟨ha'.1.trans_le hx.1, hx.2.trans_le hu.2⟩
      have hd : HasDerivWithinAt f (deriv f x) (Ici x) x :=
        (hdiff x hxo).hasDerivAt.hasDerivWithinAt
      exact hd.liminf_right_slope_le hr
    · intro x hx
      exact hbound x ⟨ha'.1.trans_le hx.1, hx.2.trans_le hu.2⟩
  have : (nhdsWithin a (Ioo a u)).NeBot := left_nhdsWithin_Ioo_neBot hau
  have hfa : Filter.Tendsto f (nhdsWithin a (Ioo a u)) (nhds (f a)) :=
    (hcont a ⟨le_rfl, hu.1.trans hu.2⟩).mono_left
      (nhdsWithin_mono a (fun x hx ↦ ⟨hx.1.le, hx.2.le.trans hu.2⟩))
  have hxa : Filter.Tendsto (fun a' : ℝ ↦ u - a') (nhdsWithin a (Ioo a u)) (nhds (u - a)) :=
    ((continuous_const.sub continuous_id).tendsto a).mono_left nhdsWithin_le_nhds
  have hT : Filter.Tendsto (fun a' ↦ gronwallBound (f a') K c (u - a')) (nhdsWithin a (Ioo a u))
      (nhds (gronwallBound (f a) K c (u - a))) :=
    ((scalar_comparison_aux_gb_cont K c).continuousAt.tendsto).comp (hfa.prodMk_nhds hxa)
  exact ge_of_tendsto hT (eventually_nhdsWithin_of_forall hstep)

/-- Scalar comparison on `[a, b]` for a continuous `f` differentiable inside. An upper rate bound
`f' ≤ K f + c` with `f ≥ 0` gives the Gronwall upper bound, and a lower rate bound gives
`f a e^{-L(u - a)} - c (u - a) ≤ f u`. -/
theorem scalar_comparison (f : ℝ → ℝ) (a b : ℝ) (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ u ∈ Ioo a b, DifferentiableAt ℝ f u) :
    (∀ K c : ℝ, 0 ≤ K → 0 ≤ c → (∀ u ∈ Icc a b, 0 ≤ f u) →
      (∀ u ∈ Ioo a b, deriv f u ≤ K * f u + c) →
      ∀ u ∈ Icc a b, f u ≤ (f a + c * (u - a)) * Real.exp (K * (u - a))) ∧
    (∀ L c : ℝ, 0 ≤ L → 0 ≤ c → (∀ u ∈ Ioo a b, -(L * f u) - c ≤ deriv f u) →
      ∀ u ∈ Icc a b, f a * Real.exp (-(L * (u - a))) - c * (u - a) ≤ f u) := by
  constructor
  · intro K c hK hc _ hbound u hu
    have h := scalar_comparison_aux_core f a b K c hcont hdiff hbound u hu
    refine h.trans ?_
    set x := u - a with hx
    have hx0 : 0 ≤ x := by rw [hx]; linarith [hu.1]
    rcases eq_or_lt_of_le hK with hK0 | hKpos
    · rw [← hK0, gronwallBound_K0, zero_mul, Real.exp_zero, mul_one]
    · rw [gronwallBound_of_K_ne_0 hKpos.ne']
      dsimp only
      have he := PDE.Analysis.ODE.exp_sub_one_le_mul_exp (K * x)
      have h1 : c / K * (Real.exp (K * x) - 1) ≤ c * x * Real.exp (K * x) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
        nlinarith
      nlinarith
  · intro L c hL hc hbound u hu
    have hdiff' : ∀ u ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ -f y) u := fun u hu ↦ (hdiff u hu).neg
    have hbound' : ∀ u ∈ Ioo a b, deriv (fun y ↦ -f y) u ≤ (-L) * (-f u) + c := by
      intro u hu; rw [show (fun y ↦ -f y) = -f from rfl, deriv.neg]; have := hbound u hu; linarith
    have h := scalar_comparison_aux_core (fun y ↦ -f y) a b (-L) c hcont.neg hdiff' hbound' u hu
    set x := u - a with hx
    have hx0 : 0 ≤ x := by rw [hx]; linarith [hu.1]
    rcases eq_or_lt_of_le hL with hL0 | hLpos
    · rw [← hL0, neg_zero, gronwallBound_K0] at h
      dsimp only at h
      rw [← hL0, zero_mul, neg_zero, Real.exp_zero, mul_one]
      linarith
    · rw [gronwallBound_of_K_ne_0 (neg_ne_zero.2 hLpos.ne')] at h
      dsimp only at h
      simp only [neg_mul] at h
      have h2 : 1 - Real.exp (-(L * x)) ≤ L * x := by linarith [Real.add_one_le_exp (-(L * x))]
      have h1 : c / -L * (Real.exp (-(L * x)) - 1) ≤ c * x := by
        rw [div_neg, neg_mul, ← mul_neg, neg_sub, div_mul_eq_mul_div, div_le_iff₀ hLpos]
        nlinarith [mul_le_mul_of_nonneg_left h2 hc]
      linarith

namespace TowerData
open Tower.TowerData

variable {κ : ℝ} {Pr : Profiles}

/-- The complex wave vector `zc m` is continuous where the wave vector `xiN m` is. -/
theorem angle_continuity_aux_zc (T : Tower.TowerData κ Pr) (m : ℕ) (J : Set ℝ)
    (hc : ContinuousOn (T.xiN m) J) :
    ContinuousOn (T.zc m) J := by
  have hfun : T.zc m = fun u ↦ ((T.xiN m u 0 : ℝ) : ℂ) + ((T.xiN m u 1 : ℝ) : ℂ) * Complex.I := by
    funext u; exact Complex.mk_eq_add_mul_I _ _
  rw [hfun]
  have h0 : ContinuousOn (fun u ↦ T.xiN m u 0) J :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn hc
  have h1 : ContinuousOn (fun u ↦ T.xiN m u 1) J :=
    (PiLp.continuous_apply 2 _ 1).comp_continuousOn hc
  exact (Complex.continuous_ofReal.comp_continuousOn h0).add
    ((Complex.continuous_ofReal.comp_continuousOn h1).mul continuousOn_const)

end TowerData

namespace TowerData
open Tower.TowerData

variable {κ : ℝ} {Pr : Profiles}

/-- For `0 ≤ x`, `0 ≤ d` and `x + d ≤ π/2`: `sin(x + d)^2 - sin x^2 ≤ 2 (x + d) d` and
`sin d^2 ≤ d^2`. -/
theorem RInputs.angles_aux_trig (x d : ℝ) (hx : 0 ≤ x) (hd : 0 ≤ d) (hxd : x + d ≤ Real.pi / 2) :
    Real.sin (x + d) ^ 2 - Real.sin x ^ 2 ≤ 2 * (x + d) * d ∧ Real.sin d ^ 2 ≤ d * d := by
  have hpi : -(Real.pi / 2) ≤ x := by linarith [Real.pi_pos]
  have hmono : Real.sin x ≤ Real.sin (x + d) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two hpi hxd (by linarith)
  have hlip : Real.sin (x + d) - Real.sin x ≤ d := by
    have h := Real.abs_sin_sub_sin_le (x + d) x
    rw [show x + d - x = d by ring, abs_of_nonneg hd] at h
    exact (le_abs_self _).trans h
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])
  have hs1 : Real.sin (x + d) ≤ x + d := Real.sin_le (by linarith)
  have hsd : Real.sin d ≤ d := Real.sin_le hd
  have hsd0 : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd (by linarith [Real.pi_pos])
  constructor
  · have e1 : Real.sin (x + d) ^ 2 - Real.sin x ^ 2
        = (Real.sin (x + d) - Real.sin x) * (Real.sin (x + d) + Real.sin x) := by ring
    rw [e1]
    have h2 : Real.sin (x + d) + Real.sin x ≤ 2 * (x + d) := by linarith
    calc (Real.sin (x + d) - Real.sin x) * (Real.sin (x + d) + Real.sin x)
        ≤ d * (2 * (x + d)) := mul_le_mul hlip h2 (by linarith) hd
      _ = 2 * (x + d) * d := by ring
  · rw [sq]; exact mul_le_mul hsd hsd hsd0 hd

/-- An upper bound on `[a, t)` passes to `t` for a function continuous from the left at `t`. -/
theorem RInputs.closed_aux_limle (f : ℝ → ℝ) (a t hi : ℝ) (hat : a < t)
    (hf : ContinuousWithinAt f (Ico a t) t) (h : ∀ u ∈ Ico a t, f u ≤ hi) : f t ≤ hi := by
  have : (nhdsWithin t (Ico a t)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hat.ne]; exact ⟨hat.le, le_rfl⟩
  exact le_of_tendsto hf (eventually_nhdsWithin_of_forall h)

end TowerData
end TowerEstimates
end BoussinesqBlowup
