/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.ReducedSystem.Prufer

import BoussinesqBlowup.Kit.ODE
public import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed
import EulerBlowup.StageStep.GrowthTail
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Growth between slow time 8/5 and the crossing

`preCross_tail` bounds the growth of a dressed reduced run under the flat control between slow time
`8/5` and a time `T ≤ 1.91` before the crossing: `log Θ` rises by at most `27/100`, and `Θ` stays at
least its value at `8/5`. With `overTilt_tail` it gives the bound of `9/20` on the late growth of a
ring stage.
-/

public section

noncomputable section
open Real Set

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
/-- Lower bound `sin(ψ₀ h)/ψ₀ ≥ (1 - ψ₀²/6) h` with `h = flatStep t`, from `sin x ≥ x - x³/6`. -/
private theorem sinH_lower {ψ₀ : ℝ} (hψ : 0 < ψ₀) (t : ℝ) : (1 - ψ₀ ^ 2 / 6) * flatStep t ≤
    Real.sin (ψ₀ * flatStep t) / ψ₀ := by
  obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux t
  have h := Real.sin_ge_sub_cube (x := ψ₀ * flatStep t) (mul_nonneg hψ.le h0)
  rw [le_div_iff₀ hψ]
  have hH3 : flatStep t ^ 3 ≤ flatStep t := by nlinarith [mul_nonneg h0 h0]
  nlinarith [mul_nonneg (sq_nonneg ψ₀) (sub_nonneg.2 hH3), hψ]

/-- Lower bound of the phase: `Φ(s) ≥ 0.998 ∫₀ˢ H` on `[0, T]`, `H = flatStep`, from `Φ(0) = 0`
and `Φ' = (1 + ε₁) sin(ψ₀ H)/ψ₀` with `|ε₁| ≤ 0.0015` and `0 < ψ₀ ≤ 1/100`. -/
private theorem phase_lower {ψ₀ T : ℝ} (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) (hT0 : 0 < T)
    {Φ ε₁ : ℝ → ℝ} (hε : ∀ s, |ε₁ s| ≤ 0.0015) (hΦc : ContinuousOn Φ (Icc 0 T))
    (hΦd : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt Φ ((1 + ε₁ t) * (Real.sin (ψ₀ * flatStep t) / ψ₀)) t)
    (hΦ0 : Φ 0 = 0) : ∀ s ∈ Icc (0 : ℝ) T, 0.998 * (∫ x in (0 : ℝ)..s, flatStep x) ≤ Φ s := by
  set F : ℝ → ℝ := fun s ↦ ∫ x in (0 : ℝ)..s, flatStep x with hF
  have hHc : Continuous flatStep := ReducedSystem.flatStep_contDiff.continuous
  have hFd : ∀ s, HasDerivAt F (flatStep s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hHc.intervalIntegrable _ _)
      (hHc.stronglyMeasurableAtFilter _ _) hHc.continuousAt
  have hF0 : F 0 = 0 := by simp [hF]
  have hKc : ContinuousOn (fun s ↦ Φ s - 0.998 * F s) (Icc 0 T) :=
    hΦc.sub (continuousOn_const.mul fun s _ ↦ (hFd s).continuousAt.continuousWithinAt)
  have hKmono : MonotoneOn (fun s ↦ Φ s - 0.998 * F s) (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hKc ?_ ?_
    · rw [interior_Icc]; intro t ht
      exact ((hΦd t ht).sub ((hFd t).const_mul _)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht
      have hd : HasDerivAt (fun s ↦ Φ s - 0.998 * F s)
          ((1 + ε₁ t) * (Real.sin (ψ₀ * flatStep t) / ψ₀) - 0.998 * flatStep t) t :=
        (hΦd t ht).sub ((hFd t).const_mul _)
      rw [hd.deriv]
      have hs := sinH_lower hψ t
      obtain ⟨h0, -⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux t
      have h1 : 0.9985 ≤ 1 + ε₁ t := by linarith [neg_abs_le (ε₁ t), hε t]
      have h2 : 0.9996 ≤ 1 - ψ₀ ^ 2 / 6 := by nlinarith
      have h3 : 0 ≤ Real.sin (ψ₀ * flatStep t) / ψ₀ := le_trans (mul_nonneg (by linarith) h0) hs
      nlinarith [mul_le_mul h1 (le_trans (mul_le_mul_of_nonneg_right h2 h0) hs)
          (by positivity) (by linarith)]
  intro s hs
  have := hKmono (left_mem_Icc.2 hT0.le) hs hs.1
  simp only [hΦ0, hF0, mul_zero, sub_zero] at this; linarith

/-- Growth tail before the crossing: a dressed reduced run under the flat control, started at
`rsInit ψ₀ c₀ Θ₀ (w Θ₀)` with dressing in the realized box, staying under tilt, with `Θ > 0` and
`V/Θ ≤ 0.32` on `[0, T]` where `8/5 ≤ T ≤ 1.91`, satisfies `log Θ(s) ≤ log Θ(8/5) + 27/100` and
`Θ(8/5) ≤ Θ(s)` for `s ∈ [8/5, T]`. -/
theorem preCross_tail (ψ₀ c₀ Θ₀ w T : ℝ) (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) (hc₀ : 0 ≤ c₀ ∧ c₀ ≤ 1)
    (hΘ₀ : 0 < Θ₀) (hw : 0 ≤ w)
    (d : ReducedSystem.Dressing)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (hT : 8 / 5 ≤ T) (hT' : T ≤ 1.91)
    (g : ℝ → St) (hg0 : g 0 = rsInit ψ₀ c₀ Θ₀ (w * Θ₀)) (hgc : ContinuousOn g (Icc 0 T))
    (hgd : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt g (ReducedSystem.dressedRsField ψ₀ d t (flatControl t) (g t)) t)
    (hβ : ∀ t ∈ Ioo (0 : ℝ) T, overTilt ψ₀ (flatControl t) (g t).C < 1)
    (hΘpos : ∀ t ∈ Icc (0 : ℝ) T, 0 < (g t).Θ)
    (hr : ∀ t ∈ Icc (0 : ℝ) T, (g t).V / (g t).Θ ≤ 0.32) :
    ∀ s ∈ Icc (8 / 5 : ℝ) T, Real.log (g s).Θ ≤ Real.log (g (8 / 5)).Θ + 27 / 100 ∧
    (g (8 / 5)).Θ ≤ (g s).Θ := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hc₀' : 0 ≤ ψ₀ * c₀ ∧ ψ₀ * c₀ ≤ 1 / 100 := ⟨mul_nonneg hψ.le hc₀.1, by nlinarith [hc₀.2]⟩
  obtain ⟨hΦmono, hΦ0, hC0, henv⟩ :=
    ReducedSystem.flat_preCrossingRun_exists_dressed_core_aux hψ hψ' hc₀' heps hΛ hη hT0
        (by linarith) hg0 hgc hgd
  have hCc : ContinuousOn (fun s ↦ (g s).C) (Icc 0 T) := (continuous_apply 0).comp_continuousOn hgc
  have hΦc : ContinuousOn (fun s ↦ (g s).Φ) (Icc 0 T) := (continuous_apply 1).comp_continuousOn hgc
  have hΘc : ContinuousOn (fun s ↦ (g s).Θ) (Icc 0 T) := (continuous_apply 2).comp_continuousOn hgc
  have hVc : ContinuousOn (fun s ↦ (g s).V) (Icc 0 T) := (continuous_apply 3).comp_continuousOn hgc
  have hCd : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun s ↦ (g s).C) ((g t).Φ + (d.Λ t * (g t).C + d.ηadd t)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t ht)) 0).congr_deriv
      (ReducedSystem.flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).1
  have hΦd : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun s ↦ (g s).Φ) ((1 + d.ε₁ t) * (Real.sin (ψ₀ * flatStep t) / ψ₀)) t :=
    fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t ht)) 1).congr_deriv
      (ReducedSystem.flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.1
  have hΘd : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun s ↦ (g s).Θ) ((1 + d.ε₂ t) * ((g t).V / feedDen ψ₀ (g t).C)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t ht)) 2).congr_deriv
      (ReducedSystem.flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.2.1
  have hVd : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun s ↦ (g s).V) ((1 + d.ε₃ t) * (torque ψ₀ (flatStep t) (g t).C * (g t).Θ)) t :=
    fun t ht ↦
    ((hasDerivAt_pi.1 (hgd t ht)) 3).congr_deriv
      (ReducedSystem.flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.2.2
  have hV0 : 0 ≤ (g 0).V := by
    rw [hg0]; simp only [St.V, rsInit, Fin.isValue, Matrix.cons_val]; positivity
  have hVmono : MonotoneOn (fun s ↦ (g s).V) (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hVc ?_ ?_
    · rw [interior_Icc]; intro t ht; exact (hVd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hVd t ht).deriv]
      obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux t
      have htq : 0 < torque ψ₀ (flatStep t) (g t).C :=
        ReducedSystem.torque_pos hψ (mul_nonneg hψ.le h0) (by nlinarith [Real.pi_gt_three])
          (by simpa [flatControl] using hβ t ht)
      exact mul_nonneg (by linarith [neg_abs_le (d.ε₃ t), (heps t).2.2])
          (mul_nonneg htq.le (hΘpos t (Ioo_subset_Icc_self ht)).le)
  have hVnn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ (g t).V :=
    fun t ht ↦ hV0.trans (hVmono (left_mem_Icc.2 hT0.le) ht ht.1)
  have hΘmono : MonotoneOn (fun s ↦ (g s).Θ) (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hΘc ?_ ?_
    · rw [interior_Icc]; intro t ht; exact (hΘd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hΘd t ht).deriv]
      refine mul_nonneg (by linarith [neg_abs_le (d.ε₂ t), (heps t).2.1])
          (div_nonneg (hVnn t (Ioo_subset_Icc_self ht)) ?_)
      simp only [feedDen]; positivity
  have hΦF := phase_lower hψ hψ' hT0 (fun s ↦ (heps s).1) hΦc hΦd hΦ0
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) T := ⟨zero_le_one, by linarith⟩
  have hΦ1 : 0.499 ≤ (g 1).Φ := by
    have := hΦF 1 h1I; rw [ReducedSystem.flatStep_integral] at this; linarith
  have hC1 : -0.005 ≤ (g 1).C := by
    have hKc : ContinuousOn (fun s ↦ (g s).C + 0.005 * s) (Icc 0 1) :=
      (hCc.mono (Icc_subset_Icc_right h1I.2)).add (continuousOn_const.mul continuousOn_id)
    have hKmono : MonotoneOn (fun s ↦ (g s).C + 0.005 * s) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hKc ?_ ?_
      · rw [interior_Icc]; intro t ht
        exact ((hCd t ⟨ht.1, lt_of_lt_of_le ht.2 h1I.2⟩).add
            ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro t ht
        have htT : t ∈ Ioo (0 : ℝ) T := ⟨ht.1, lt_of_lt_of_le ht.2 h1I.2⟩
        have hd : HasDerivAt (fun s ↦ (g s).C + 0.005 * s)
            (((g t).Φ + (d.Λ t * (g t).C + d.ηadd t)) + 0.005 * 1) t :=
          (hCd t htT).add ((hasDerivAt_id' t).const_mul _)
        rw [hd.deriv]
        obtain ⟨hΦnn, -, hClo, hChi⟩ := henv t (Ioo_subset_Icc_self htT)
        have hCabs : |(g t).C| ≤ 0.53 := by
          rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, hc₀'.1, hc₀'.2]
        have hprod : |d.Λ t * (g t).C| ≤ 0.00032 * 0.53 := by
          rw [abs_mul]; exact mul_le_mul (hΛ t) hCabs (abs_nonneg _) (by norm_num)
        have := neg_abs_le (d.Λ t * (g t).C); have := neg_abs_le (d.ηadd t); have := hη t
        linarith
    have := hKmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    simp only [mul_zero, add_zero, mul_one] at this
    rw [hC0] at this; linarith [hc₀'.1]
  have hsub1 : Icc 1 T ⊆ Icc 0 T := Icc_subset_Icc_left zero_le_one
  have hsub1o : Ioo 1 T ⊆ Ioo 0 T := Ioo_subset_Ioo_left zero_le_one
  have hcoast := coast_C_lower_envelope (fun s ↦ (g s).C) (fun s ↦ (g s).Φ) (fun s ↦
      d.Λ s * (g s).C + d.ηadd s)
    (fun s ↦ (1 + d.ε₁ s) * (Real.sin (ψ₀ * flatStep s) / ψ₀)) 1 T 0.998 0.006 (hCc.mono hsub1)
      (hΦc.mono hsub1)
    (fun s hs ↦ hCd s (hsub1o hs)) (fun s hs ↦ hΦd s (hsub1o hs)) ?_ ?_
  rotate_left
  · intro s hs
    have hs1 : 1 ≤ s := hs.1.le
    rw [ReducedSystem.flatStep_of_one_le s hs1, mul_one]
    have h1 : 0.9985 ≤ 1 + d.ε₁ s := by linarith [neg_abs_le (d.ε₁ s), (heps s).1]
    have h2 : 1 - ψ₀ ^ 2 / 6 ≤ Real.sin ψ₀ / ψ₀ := by
      have :=
        sinH_lower hψ s; rwa [ReducedSystem.flatStep_of_one_le s hs1, mul_one, mul_one] at this
    have h3 : 0.9996 ≤ 1 - ψ₀ ^ 2 / 6 := by nlinarith
    nlinarith
  · intro s hs
    obtain ⟨-, -, hClo, hChi⟩ := henv s (Ioo_subset_Icc_self (hsub1o hs))
    have hCabs : |(g s).C| ≤ 12 := by
      rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2, hc₀'.1, hc₀'.2]
    calc |d.Λ s * (g s).C + d.ηadd s| ≤ |d.Λ s * (g s).C| + |d.ηadd s| := abs_add_le _ _
      _ ≤ 0.00032 * 12 + 0.002 := by
        rw [abs_mul]; exact add_le_add (mul_le_mul (hΛ s) hCabs (abs_nonneg _) (by norm_num)) (hη s)
      _ ≤ 0.006 := by norm_num
  have h85 : (8/5 : ℝ) ∈ Icc 1 T := ⟨by norm_num, hT⟩
  obtain ⟨hΦ85, hC85⟩ := hcoast (8/5) h85
  have hsub2 : Icc (8/5) T ⊆ Icc 0 T := Icc_subset_Icc_left (by norm_num)
  have hsub2o : Ioo (8/5) T ⊆ Ioo 0 T := Ioo_subset_Ioo_left (by norm_num)
  have hCenv : ∀ s ∈ Icc (8/5 : ℝ) T, 0.47 + 1.091 * (s - 8/5) ≤ (g s).C := by
    have hKc : ContinuousOn (fun s ↦ (g s).C - (0.47 + 1.091 * (s - 8/5))) (Icc (8/5) T) :=
      (hCc.mono hsub2).sub (continuousOn_const.add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    have hLd : ∀ s, HasDerivAt (fun s : ℝ ↦ 0.47 + 1.091 * (s - 8/5)) (1.091) s := fun s ↦ by cas
    have hKmono : MonotoneOn (fun s ↦ (g s).C - (0.47 + 1.091 * (s - 8/5))) (Icc (8/5) T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hKc ?_ ?_
      · rw [interior_Icc]; intro t ht;
            exact ((hCd t (hsub2o ht)).sub (hLd t)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro t ht
        have hd : HasDerivAt (fun s ↦ (g s).C - (0.47 + 1.091 * (s - 8/5)))
            (((g t).Φ + (d.Λ t * (g t).C + d.ηadd t)) - 1.091) t :=
          (hCd t (hsub2o ht)).sub (hLd t)
        rw [hd.deriv]
        have hΦt : (g (8/5)).Φ ≤ (g t).Φ :=
          hΦmono (hsub2 (left_mem_Icc.2 hT)) (hsub2 (Ioo_subset_Icc_self ht)) ht.1.le
        obtain ⟨-, -, hClo, hChi⟩ := henv t (hsub2 (Ioo_subset_Icc_self ht))
        have hCabs : |(g t).C| ≤ 12 := by
          rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2, hc₀'.1, hc₀'.2]
        have hprod : |d.Λ t * (g t).C| ≤ 0.00032 * 12 := by
          rw [abs_mul]; exact mul_le_mul (hΛ t) hCabs (abs_nonneg _) (by norm_num)
        have := neg_abs_le (d.Λ t * (g t).C); have := neg_abs_le (d.ηadd t); have := hη t
        linarith
    intro s hs
    have := hKmono (left_mem_Icc.2 hT) hs hs.1
    simp only [sub_self, mul_zero, add_zero] at this; linarith
  set G : ℝ → ℝ := fun s ↦ Real.log (g s).Θ
  have hGc : ContinuousOn G (Icc (8/5) T) := (hΘc.mono hsub2).log fun t ht ↦
      (hΘpos t (hsub2 ht)).ne'
  set m : ℝ → ℝ := fun t ↦ feedDen ψ₀ (g t).C with hm
  have hGd : ∀ t ∈ Ioo (8/5 : ℝ) T, HasDerivAt G ((1 + d.ε₂ t) * ((g t).V / (g t).Θ) / m t) t := by
    intro t ht
    have hΘt := hΘpos t (hsub2 (Ioo_subset_Icc_self ht))
    have := (hΘd t (hsub2o ht)).log hΘt.ne'
    refine this.congr_deriv ?_
    simp only [hm]; field_simp
  have henv2 := logGrowth_le_of_envelope G (fun t ↦ (g t).V / (g t).Θ) m (fun t ↦ d.ε₂ t) (8/5) T
      0.32 0.0015 0.47 1.091
    hGc hGd (fun t ht ↦ hr t (hsub2 (Ioo_subset_Icc_self ht))) (by norm_num)
      (fun t _ ↦ (heps t).2.1) (by norm_num) (by norm_num) (by norm_num) ?_
  swap
  · intro t ht
    have h1 := hCenv t (Ioo_subset_Icc_self ht)
    have h0 : 0 ≤ 0.47 + 1.091 * (t - 8/5) := by nlinarith [ht.1]
    have : (0.47 + 1.091 * (t - 8/5)) ^ 2 ≤ (g t).C ^ 2 := pow_le_pow_left₀ h0 h1 2
    simp only [hm, feedDen]
    nlinarith [sq_nonneg ψ₀]
  intro s hs
  refine ⟨?_, hΘmono (hsub2 (left_mem_Icc.2 hT)) (hsub2 hs) hs.1⟩
  have h := henv2 s hs
  have hds : s - 8/5 ≤ 0.31 := by linarith [hs.2]
  have hdenpos : 0 < 0.47 + 1.091 * (s - 8/5) := by nlinarith [hs.1]
  have hinv : (0.47 + 1.091 * (0.31 : ℝ))⁻¹ ≤ (0.47 + 1.091 * (s - 8/5))⁻¹ := by
    rw [inv_le_inv₀ (by norm_num) hdenpos]; nlinarith
  change G s ≤ G (8/5) + 27 / 100
  linarith

end EulerBlowup.Ring.Tower
