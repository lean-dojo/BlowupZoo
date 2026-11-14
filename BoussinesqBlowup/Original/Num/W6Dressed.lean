/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Kit.ODE
import BoussinesqBlowup.Original.ReducedSystem.Prufer

public import BoussinesqBlowup.Original.ReducedSystem.LandingWindows
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The Riccati variable on the first half of the ramp, dressed

Bounds `r = V / Θ` on `[0, 1/2]` for a dressed run, where the certificates cannot divide by
`ψ₀² + C²`: `0 ≤ r ≤ 0.075`. The dressed phase B certificates start from this box, and the bound is
part of W6 for dressed stages.
-/

public section

noncomputable section

open Real Set

namespace BoussinesqBlowup.Num

open ReducedSystem

/-- For a dressing in the additive box `|εᵢ| ≤ 0.0015`, `|η| ≤ 0.002` and a run with `s_v ≥ 1/2`,
`0 ≤ r ≤ 0.075` on `[0, 1/2]`. -/
theorem r_half_barrier_additive (ψ₀ c₀ Θ₀ w : ℝ) (hbox : InBox ψ₀ c₀ w) (hΘ : 0 < Θ₀) (d : Dressing)
    (hb : d.InAdditiveBox 0.0015 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) (hsv : (1 / 2 : ℝ) ≤ R.sv) :
    ∀ s ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ (R.x s).V / (R.x s).Θ ∧ (R.x s).V / (R.x s).Θ ≤ 0.075 := by
  obtain ⟨hxc, hxd⟩ := R.solves
  have hψ := hbox.ψ₀_pos
  have hψle := hbox.ψ₀_le
  obtain ⟨hc₀0, hc₀1⟩ := hbox.c₀_mem
  obtain ⟨hw0, hw1⟩ := hbox.w_mem
  have henv := flat_E1c_C_half_dressed_env_aux hψ hψle hb R hsv
  have hsub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 R.sv := Icc_subset_Icc le_rfl hsv
  have hsub' : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 R.sv := Ioo_subset_Ioo le_rfl hsv
  have hΘc : ContinuousOn (fun s ↦ (R.x s).Θ) (Icc 0 (1 / 2)) :=
    ((continuous_apply 2).comp_continuousOn hxc).mono hsub
  have hVc : ContinuousOn (fun s ↦ (R.x s).V) (Icc 0 (1 / 2)) :=
    ((continuous_apply 3).comp_continuousOn hxc).mono hsub
  have hΘd : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun s ↦ (R.x s).Θ)
      ((1 + d.ε₂ s) * ((R.x s).V / feedDen ψ₀ (R.x s).C)) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s (hsub' hs))) 2
    simpa [dressedRsField, St.Θ] using this
  have hVd : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun s ↦ (R.x s).V)
      ((1 + d.ε₃ s) * (torque ψ₀ (flatControl s) (R.x s).C * (R.x s).Θ)) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hxd s (hsub' hs))) 3
    simpa [dressedRsField, St.V] using this
  have hΘ0 : (R.x 0).Θ = Θ₀ := by rw [R.init]; simp [rsInit, St.Θ]
  have hV0 : (R.x 0).V = ψ₀ * (w * Θ₀) := by rw [R.init]; simp [rsInit, St.V]
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := left_mem_Icc.mpr (by norm_num)
  have hε₂ : ∀ s, -0.0015 ≤ d.ε₂ s ∧ d.ε₂ s ≤ 0.0015 := fun s ↦ abs_le.mp (hb.eps2 s)
  have hε₃ : ∀ s, -0.0015 ≤ d.ε₃ s ∧ d.ε₃ s ≤ 0.0015 := fun s ↦ abs_le.mp (hb.eps3 s)
  have hp : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), 0 ≤ ψ₀ * flatControl s ∧ ψ₀ * flatControl s < π / 2 ∧
      0 ≤ sin (ψ₀ * flatControl s) / ψ₀ ∧ sin (ψ₀ * flatControl s) / ψ₀ ≤ 1 / 2 := by
    intro s hs
    obtain ⟨hH0, hH1⟩ := flatRealizedControl_smooth_step_aux s
    have hHs : flatStep s ≤ 1 / 2 := by
      have h1 := flatStep_monotone.1 hs.2.le
      have h2 := flatStep_symm (1 / 2)
      norm_num at h2; linarith
    have harg : 0 ≤ ψ₀ * flatStep s := mul_nonneg hψ.le hH0
    have hlt : ψ₀ * flatStep s < π / 2 := by nlinarith [Real.pi_gt_three]
    have hsin0 : 0 ≤ sin (ψ₀ * flatStep s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi harg (by nlinarith [Real.pi_gt_three])
    have hsin1 : sin (ψ₀ * flatStep s) ≤ ψ₀ * flatStep s := Real.sin_le harg
    refine ⟨harg, hlt, div_nonneg hsin0 hψ.le, ?_⟩
    change sin (ψ₀ * flatStep s) / ψ₀ ≤ 1 / 2
    rw [div_le_iff₀ hψ]; nlinarith
  have hq : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      0 < torque ψ₀ (flatControl s) (R.x s).C ∧ torque ψ₀ (flatControl s) (R.x s).C ≤ 1.0005 := by
    intro s hs
    obtain ⟨h0, h1, hS0, hS1⟩ := hp s hs
    refine ⟨torque_pos hψ h0 h1 (R.before s ⟨hs.1.le, lt_of_lt_of_le hs.2 hsv⟩), ?_⟩
    obtain ⟨-, -, hClo, -⟩ := henv s ⟨hs.1.le, hs.2.le⟩
    have hCl : -0.001 ≤ (R.x s).C := by norm_num at hClo ⊢; nlinarith [hs.2]
    unfold torque
    rw [show (R.x s).C * sin (ψ₀ * flatControl s) / ψ₀ = (R.x s).C * (sin (ψ₀ * flatControl s) / ψ₀)
      by ring]
    have h := Real.cos_le_one (ψ₀ * flatControl s)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (R.x s).C + 0.001) hS0]
  have hmpos : ∀ s, 0 < feedDen ψ₀ (R.x s).C := fun s ↦
    add_pos_of_pos_of_nonneg (pow_pos hψ 2) (sq_nonneg _)
  have hPm : MonotoneOn (fun s ↦ (R.x s).Θ * (R.x s).V) (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivAt_nonneg (hΘc.mul hVc) (fun s hs ↦ (hΘd s hs).mul (hVd s hs)) ?_
    intro s hs
    have h1 : 0 ≤ (1 + d.ε₂ s) * ((R.x s).V / feedDen ψ₀ (R.x s).C) * (R.x s).V := by
      rw [mul_assoc, div_mul_eq_mul_div]
      exact mul_nonneg (by linarith [(hε₂ s).1]) (div_nonneg (mul_self_nonneg _) (hmpos s).le)
    have h2 : 0 ≤ (R.x s).Θ *
        ((1 + d.ε₃ s) * (torque ψ₀ (flatControl s) (R.x s).C * (R.x s).Θ)) := by
      have := mul_nonneg (by linarith [(hε₃ s).1] : (0 : ℝ) ≤ 1 + d.ε₃ s) (hq s hs).1.le
      nlinarith [mul_self_nonneg ((R.x s).Θ)]
    linarith
  have hPnn : ∀ s ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ (R.x s).Θ * (R.x s).V := by
    intro s hs
    have := hPm h0I hs hs.1
    simp only [hΘ0, hV0] at this
    have h0 : 0 ≤ Θ₀ * (ψ₀ * (w * Θ₀)) := by positivity
    linarith
  have hQm : MonotoneOn (fun s ↦ (R.x s).Θ ^ 2) (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivAt_nonneg (hΘc.pow 2) (fun s hs ↦ (hΘd s hs).pow 2) ?_
    intro s hs
    change 0 ≤ ((2 : ℕ) : ℝ) * (R.x s).Θ ^ (2 - 1) *
        ((1 + d.ε₂ s) * ((R.x s).V / feedDen ψ₀ (R.x s).C))
    rw [show ((2 : ℕ) : ℝ) * (R.x s).Θ ^ (2 - 1) *
        ((1 + d.ε₂ s) * ((R.x s).V / feedDen ψ₀ (R.x s).C))
      = 2 * (1 + d.ε₂ s) * ((R.x s).Θ * (R.x s).V) / feedDen ψ₀ (R.x s).C by norm_num; ring]
    refine div_nonneg (mul_nonneg (by linarith [(hε₂ s).1]) (hPnn s ⟨hs.1.le, hs.2.le⟩))
        (hmpos s).le
  have hΘpos : ∀ s ∈ Icc (0 : ℝ) (1 / 2), 0 < (R.x s).Θ := by
    intro s hs
    by_contra hneg
    push Not at hneg
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hs.1 (hΘc.mono (Icc_subset_Icc le_rfl hs.2))
      ⟨hneg, by rw [hΘ0]; exact hΘ.le⟩
    have hcI : c ∈ Icc (0 : ℝ) (1 / 2) := ⟨hc.1, hc.2.trans hs.2⟩
    have := hQm h0I hcI hc.1
    have hc0' : (R.x c).Θ = 0 := by simpa using hc0
    simp only [hΘ0] at this
    rw [hc0'] at this
    nlinarith
  have hVnn : ∀ s ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ (R.x s).V := by
    intro s hs
    by_contra hneg
    push Not at hneg
    nlinarith [hPnn s hs, mul_pos (hΘpos s hs) (neg_pos.mpr hneg)]
  have hrd : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun s ↦ (R.x s).V / (R.x s).Θ)
      (((1 + d.ε₃ s) * (torque ψ₀ (flatControl s) (R.x s).C * (R.x s).Θ) * (R.x s).Θ
        - (R.x s).V * ((1 + d.ε₂ s) * ((R.x s).V / feedDen ψ₀ (R.x s).C))) / (R.x s).Θ ^ 2) s :=
    fun s hs ↦ (hVd s hs).div (hΘd s hs) (hΘpos s ⟨hs.1.le, hs.2.le⟩).ne'
  have hrc : ContinuousOn (fun s ↦ (R.x s).V / (R.x s).Θ) (Icc 0 (1 / 2)) :=
    hVc.div hΘc (fun s hs ↦ (hΘpos s hs).ne')
  have hbar : ∀ t ∈ Icc (0 : ℝ) (1 / 2), (R.x t).V / (R.x t).Θ - 0.075 ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux
      (P' := fun s ↦ ((1 + d.ε₃ s) * (torque ψ₀ (flatControl s) (R.x s).C * (R.x s).Θ) * (R.x s).Θ
        - (R.x s).V * ((1 + d.ε₂ s) * ((R.x s).V / feedDen ψ₀ (R.x s).C))) / (R.x s).Θ ^ 2)
      one_pos (hrc.sub continuousOn_const) ?_ ?_
    · rw [hV0, hΘ0, show ψ₀ * (w * Θ₀) / Θ₀ = ψ₀ * w by field_simp]
      nlinarith
    · intro t ht hP _
      refine ⟨(hrd t ht).sub_const _, ?_⟩
      have htI : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2.le⟩
      have hΘt := hΘpos t htI
      obtain ⟨-, -, hClo, hChi⟩ := henv t htI
      have hC1 : -0.001 ≤ (R.x t).C := by norm_num at hClo ⊢; nlinarith [ht.2]
      have hC2 : (R.x t).C ≤ 0.0736 := by norm_num at hChi ⊢; nlinarith [ht.2, ht.1]
      set r := (R.x t).V / (R.x t).Θ with hr
      have hVeq : (R.x t).V = r * (R.x t).Θ := by rw [hr]; field_simp
      have hmq := hmpos t
      have hm : feedDen ψ₀ (R.x t).C ≤ 0.00551696 := by
        unfold feedDen; nlinarith
      have hr2 : 0.005625 ≤ r ^ 2 := by nlinarith
      have hratio : 0.005625 / 0.00551696 ≤ r ^ 2 / feedDen ψ₀ (R.x t).C :=
        calc (0.005625 : ℝ) / 0.00551696 ≤ 0.005625 / feedDen ψ₀ (R.x t).C :=
              div_le_div_of_nonneg_left (by norm_num) hmq hm
          _ ≤ r ^ 2 / feedDen ψ₀ (R.x t).C := div_le_div_of_nonneg_right hr2 hmq.le
      obtain ⟨hq0, hq1⟩ := hq t ht
      have hA : (1 + d.ε₃ t) * torque ψ₀ (flatControl t) (R.x t).C ≤ 1.0015 * 1.0005 :=
        mul_le_mul (by linarith [(hε₃ t).2]) hq1 hq0.le (by norm_num)
      have hB : 0.9985 * (r ^ 2 / feedDen ψ₀ (R.x t).C)
          ≤ (1 + d.ε₂ t) * (r ^ 2 / feedDen ψ₀ (R.x t).C) :=
        mul_le_mul_of_nonneg_right (by linarith [(hε₂ t).1]) (div_nonneg (sq_nonneg _) hmq.le)
      have key : ((1 + d.ε₃ t) * (torque ψ₀ (flatControl t) (R.x t).C * (R.x t).Θ) * (R.x t).Θ
          - (R.x t).V * ((1 + d.ε₂ t) * ((R.x t).V / feedDen ψ₀ (R.x t).C))) / (R.x t).Θ ^ 2
          = (1 + d.ε₃ t) * torque ψ₀ (flatControl t) (R.x t).C
            - (1 + d.ε₂ t) * (r ^ 2 / feedDen ψ₀ (R.x t).C) := by
        rw [hVeq]; field_simp
      change ((1 + d.ε₃ t) * (torque ψ₀ (flatControl t) (R.x t).C * (R.x t).Θ) * (R.x t).Θ
          - (R.x t).V * ((1 + d.ε₂ t) * ((R.x t).V / feedDen ψ₀ (R.x t).C))) / (R.x t).Θ ^ 2 ≤ 0
      rw [key]
      nlinarith
  intro t ht
  exact ⟨div_nonneg (hVnn t ht) (hΘpos t ht).le, by linarith [hbar t ht]⟩

/-- For a `C^1` dressing with small perturbations and `6 Λb + ηb ≤ 0.002`, the crossing comes after
`1/2` and `0 ≤ r ≤ 0.075` on `[0, 1/2]`. -/
theorem r_half_barrier_master {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (d : Dressing) (hd : d.IsC1)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (Λb ηb : ℝ) (hΛb : ∀ s, |d.Λ s| ≤ Λb) (hηb : ∀ s, |d.ηadd s| ≤ ηb) (hsum : Λb * 6 + ηb ≤ 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    (1 / 2 : ℝ) < R.sv ∧ ∀ s ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ (R.x s).V / (R.x s).Θ ∧
    (R.x s).V / (R.x s).Θ ≤ 0.075 := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  obtain ⟨hsv1, -, hΘv, -, -, hσ, hCv0, -⟩ := stretch_bound_run_aux ⟨hB, hΘ₀⟩ d hd heps hΛ hη R
  have hhalf : (1 / 2 : ℝ) < R.sv := by linarith
  refine ⟨hhalf, ?_⟩
  obtain ⟨Y, -, hY⟩ :=
    flatOverTilt_endState_continuous ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d hd
    (R.x R.sv) hB.ψ₀_pos (by linarith [hB.ψ₀_le]) hCv0 hσ
  obtain ⟨y, hy, -⟩ := hY 1 one_pos
  obtain ⟨-, -, Cfun, hC1, hCb, -, hCeq, -⟩ :=
    stretch_bound ψ₀ c₀ Θ₀ w ⟨hB, hΘ₀⟩ d hd heps hΛ hη R 1 ⟨one_pos, by unfold rbD2; norm_num⟩ y hy
  obtain ⟨-, hbox', -⟩ := fold_mem_box d hd 0.0015 Λb ηb 6 0.002 heps hΛb hηb Cfun hC1 hCb hsum
  obtain ⟨R', hx, hsv⟩ := (fold_trajectories ψ₀ c₀ Θ₀ w d Cfun).1 R hCeq
  have h := r_half_barrier_additive ψ₀ c₀ Θ₀ w hB hΘ₀ (d.fold Cfun) hbox' R'
      (by rw [hsv]; exact hhalf.le)
  rw [hx] at h
  exact h

end BoussinesqBlowup.Num
