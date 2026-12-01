/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.OverTiltProfile

import BoussinesqBlowup.Kit.ODE
public import BoussinesqBlowup.ReducedSystem.Dressed.Manoeuvre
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
import Mathlib.Data.Rat.Cast.OfScientific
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
# Growth after the crossing in an over-tilt run

`overTilt_tail` bounds the growth of a dressed reduced run after its crossing time `s_v`: along an
over-tilt trajectory with dressing in the realized box, the logarithm of the growth `Θ` rises by at
most `17/100` over the next segment of length at most `8/5`, and `Θ` does not drop below its value
at the crossing while `V ≥ 0`. Together with `preCross_tail` it gives the growth tail bound of the
ring stage.
-/

public section

noncomputable section
open Real Set

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

/-- For `0 < ψ₀ ≤ 1/100`, the crossing value `ψ₀ / tan ψ₀` lies in `[0.9999, 1)`. -/
theorem crossC_bounds (ψ₀ : ℝ) (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) :
    0.9999 ≤ ψ₀ / Real.tan ψ₀ ∧ ψ₀ / Real.tan ψ₀ < 1 := by
  have hpi2 : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  have hsin : 0 < Real.sin ψ₀ := Real.sin_pos_of_pos_of_lt_pi hψ (by linarith [Real.pi_gt_three])
  have hcos : 0 < Real.cos ψ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi2⟩
  have htan : 0 < Real.tan ψ₀ := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin hcos
  refine ⟨?_, ?_⟩
  · have h1 : Real.sin ψ₀ ≤ ψ₀ := Real.sin_le hψ.le
    have h2 : 1 - ψ₀ ^ 2 / 2 ≤ Real.cos ψ₀ := Real.one_sub_sq_div_two_le_cos
    have h3 : Real.cos ψ₀ ≤ ψ₀ / Real.tan ψ₀ := by
      rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div, le_div_iff₀ hsin]
      nlinarith
    have h4 : (0.9999 : ℝ) ≤ 1 - ψ₀ ^ 2 / 2 := by nlinarith
    linarith
  · have h := Real.lt_tan hψ hpi2
    rw [div_lt_one htan]; exact h

/-- Growth tail after the crossing: for a dressed over-tilt trajectory with `|ε_i| ≤ 0.0015`,
`|Λ| ≤ 0.00032`, `|η| ≤ 0.002`, started at the crossing state with `C = ψ₀ / tan ψ₀`, `Φ ≥ 1.39` and
`V/Θ ≤ 0.32`, and with `Θ > 0` on `[s_v, S]` where `S ≤ s_v + D` and `D ≤ 8/5`: `log Θ` rises by at
most `17/100` on `[s_v, S]`, and `Θ(s) ≥ Θ(s_v)` whenever `V ≥ 0` up to `s`. -/
theorem overTilt_tail (ψ₀ σv D sv S : ℝ) (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) (hσ : 0 ≤ σv)
    (hD' : D ≤ 8 / 5)
    (d : ReducedSystem.Dressing)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (xv : St) (hCv : xv.C = ψ₀ / Real.tan ψ₀) (hΦv : 1.39 ≤ xv.Φ) (hrv : xv.V / xv.Θ ≤ 0.32)
    (y : ℝ → St) (hy : ReducedSystem.IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y)
    (hS : S ∈ Icc sv (sv + D)) (hΘpos : ∀ s ∈ Icc sv S, 0 < (y s).Θ) :
    (∀ s ∈ Icc sv S, Real.log (y s).Θ ≤ Real.log (y sv).Θ + 17 / 100) ∧
    (∀ s ∈ Icc sv S, (∀ u ∈ Icc sv s, 0 ≤ (y u).V) → (y sv).Θ ≤ (y s).Θ) := by
  obtain ⟨hC0, hC1⟩ := crossC_bounds ψ₀ hψ hψ'
  rw [← hCv] at hC0 hC1
  have hsvS : sv ≤ S := hS.1
  have hsubI : Icc sv S ⊆ Icc sv (sv + D) := Icc_subset_Icc_right hS.2
  have hsubO : Ioo sv S ⊆ Ioo sv (sv + D) := Ioo_subset_Ioo_right hS.2
  have hmono := ReducedSystem.flatOverTilt_C_Phi_monotone ψ₀ σv D sv hψ (by linarith) hσ
      d heps hΛ hη xv
      (by linarith) hC1.le
    (by linarith) y hy
  obtain ⟨hy0, hyc, hyd⟩ := hy
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv S) :=
    ((continuous_apply 0).comp_continuousOn hyc).mono hsubI
  have hΘc : ContinuousOn (fun s ↦ (y s).Θ) (Icc sv S) :=
    ((continuous_apply 2).comp_continuousOn hyc).mono hsubI
  have hVc : ContinuousOn (fun s ↦ (y s).V) (Icc sv S) :=
    ((continuous_apply 3).comp_continuousOn hyc).mono hsubI
  have hCd : ∀ t ∈ Ioo sv S, HasDerivAt (fun s ↦ (y s).C) ((y t).Φ + d.η t (y t).C) t :=
    fun t ht ↦ (hasDerivAt_pi.mp (hyd t (hsubO ht))) 0
  have hΘd : ∀ t ∈ Ioo sv S,
      HasDerivAt (fun s ↦ (y s).Θ) ((1 + d.ε₂ t) * ((y t).V / feedDen ψ₀ (y t).C)) t := by
    intro t ht
    have := (hasDerivAt_pi.mp (hyd t (hsubO ht))) 2
    simpa [ReducedSystem.flatOverTiltField, St.Θ, St.V, St.C] using this
  have hVd : ∀ t ∈ Ioo sv S, HasDerivAt (fun s ↦ (y s).V)
      ((1 + d.ε₃ t) * (((y t).C * (1 - ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C) /
        otDen ψ₀ (ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C) * (y t).Θ)) t := by
    intro t ht
    have := (hasDerivAt_pi.mp (hyd t (hsubO ht))) 3
    simpa [ReducedSystem.flatOverTiltField, St.Θ, St.V, St.C] using this
  have hbeta : ∀ t ∈ Ioo sv S, 1 ≤ ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C := by
    intro t ht
    obtain ⟨hCt, -⟩ := hmono t (hsubI (Ioo_subset_Icc_self ht))
    have hpi2 : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
    have htan : 0 < Real.tan ψ₀ := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hψ (by linarith [Real.pi_gt_three]))
          (Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi2⟩)
    have hcoast : 1 ≤ (y t).C * Real.tan ψ₀ / ψ₀ := by
      rw [le_div_iff₀ hψ]
      have : xv.C * Real.tan ψ₀ = ψ₀ := by rw [hCv]; field_simp
      nlinarith [mul_le_mul_of_nonneg_right hCt htan.le]
    obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux
        ((t - sv) / ReducedSystem.u0)
    obtain ⟨_, h1'⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux
        ((t - sv - D + ReducedSystem.u0) / ReducedSystem.u0)
    have hhump : 0 ≤ ReducedSystem.flatHump σv D (t - sv) := by
      unfold ReducedSystem.flatHump
      exact mul_nonneg (bProfile_nonneg hσ (by linarith [ht.1])) (by linarith)
    unfold ReducedSystem.flatBeta
    nlinarith [mul_nonneg (sub_nonneg.2 hcoast) (sub_nonneg.2 h1), mul_nonneg hhump h0]
  have htorque : ∀ t ∈ Ioo sv S, (y t).C * (1 - ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C) /
      otDen ψ₀ (ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C ≤ 0 := by
    intro t ht
    have hCt : 0 ≤ (y t).C := by linarith [(hmono t (hsubI (Ioo_subset_Icc_self ht))).1]
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonneg_of_nonpos hCt (by linarith [hbeta t ht])
    · unfold otDen; exact Real.sqrt_nonneg _
  set q : ℝ → ℝ := fun t ↦ (1 + d.ε₃ t) *
      ((y t).C * (1 - ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C) /
        otDen ψ₀ (ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C) with hq
  have hq0 : ∀ t ∈ Ioo sv S, q t ≤ 0 := fun t ht ↦
    mul_nonpos_of_nonneg_of_nonpos (by linarith [neg_abs_le (d.ε₃ t), (heps t).2.2]) (htorque t ht)
  have hVd' : ∀ t ∈ Ioo sv S, HasDerivAt (fun s ↦ (y s).V) (q t * (y t).Θ) t :=
    fun t ht ↦ (hVd t ht).congr_deriv (by simp only [hq]; ring)
  have hVanti : AntitoneOn (fun s ↦ (y s).V) (Icc sv S) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc sv S) hVc ?_ ?_
    · rw [interior_Icc]; intro t ht; exact (hVd' t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hVd' t ht).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (hq0 t ht) (hΘpos t (Ioo_subset_Icc_self ht)).le
  set m : ℝ → ℝ := fun t ↦ feedDen ψ₀ (y t).C with hm
  have hmpos : ∀ t ∈ Ioo sv S, 0 < m t := fun t _ ↦ by
    simp only [hm, feedDen]; positivity
  have hΘd' : ∀ t ∈ Ioo sv S, HasDerivAt (fun s ↦ (y s).Θ) ((1 + d.ε₂ t) * (y t).V / m t) t :=
    fun t ht ↦ (hΘd t ht).congr_deriv (by simp only [hm]; ring)
  have h1e2 : ∀ t ∈ Ioo sv S, 0 ≤ 1 + d.ε₂ t := fun t _ ↦ by
    linarith [neg_abs_le (d.ε₂ t), (heps t).2.1]
  have hmonoΘ : ∀ s ∈ Icc sv S, (∀ u ∈ Icc sv s, 0 ≤ (y u).V) →
      (y sv).Θ ≤ (y s).Θ ∧ (y s).V / (y s).Θ ≤ (y sv).V / (y sv).Θ := by
    intro s hs hV
    have hsub1 : Icc sv s ⊆ Icc sv S := Icc_subset_Icc_right hs.2
    have hsub2 : Ioo sv s ⊆ Ioo sv S := Ioo_subset_Ioo_right hs.2
    have h := overTilt_monotone (fun t ↦ (y t).Θ) (fun t ↦ (y t).V) q (fun t ↦ d.ε₂ t) m sv s
      (hΘc.mono hsub1) (hVc.mono hsub1) (fun t ht ↦ hΘd' t (hsub2 ht))
        (fun t ht ↦ hVd' t (hsub2 ht))
      (fun t ht ↦ hq0 t (hsub2 ht)) (fun t ht ↦ hmpos t (hsub2 ht)) (fun t ht ↦ h1e2 t (hsub2 ht))
      (fun t ht ↦ hΘpos t (hsub1 ht)) hV s (right_mem_Icc.2 hs.1)
    exact ⟨h.2.1, h.2.2⟩
  have hr : ∀ s ∈ Ioo sv S, (y s).V / (y s).Θ ≤ 0.32 := by
    intro s hs
    rcases le_or_gt 0 ((y s).V) with hVs | hVs
    · have hV : ∀ u ∈ Icc sv s, 0 ≤ (y u).V := fun u hu ↦
        hVs.trans (hVanti ⟨hu.1, hu.2.trans hs.2.le⟩ (Ioo_subset_Icc_self hs) hu.2)
      have := (hmonoΘ s (Ioo_subset_Icc_self hs) hV).2
      rw [hy0] at this
      exact this.trans hrv
    · exact (div_neg_of_neg_of_pos hVs (hΘpos s (Ioo_subset_Icc_self hs))).le.trans (by norm_num)
  refine ⟨?_, fun s hs hV ↦ (hmonoΘ s hs hV).1⟩
  set L : ℝ → ℝ := fun t ↦ 0.9999 + 1.38 * (t - sv) with hL
  have hLd : ∀ t, HasDerivAt L (1.38) t := fun t ↦ by cas
  have hCL : ∀ t ∈ Icc sv S, L t ≤ (y t).C := by
    have hPc : ContinuousOn (fun t ↦ L t - (y t).C) (Icc sv S) :=
      (fun t _ ↦ (hLd t).continuousAt.continuousWithinAt) |> fun h ↦ (ContinuousOn.sub h hCc)
    have hPa : L sv - (y sv).C ≤ 0 := by
      simp only [hL, sub_self, mul_zero, add_zero]; rw [hy0]; linarith
    have hP := Kit.scalar_comparison_barrier_aux (ε := 1) (P := fun t ↦ L t - (y t).C)
      (P' := fun t ↦ 1.38 - ((y t).Φ + d.η t (y t).C)) one_pos hPc hPa ?_
    · intro t ht; have h' : L t - (y t).C ≤ 0 := hP t ht; linarith
    intro t ht hpos _
    refine ⟨(hLd t).sub (hCd t ht), ?_⟩
    obtain ⟨hCt, hΦt⟩ := hmono t (hsubI (Ioo_subset_Icc_self ht))
    have hLt : L t ≤ 3.21 := by
      have hts : t - sv ≤ 8 / 5 := by linarith only [ht.2, hS.2, hD']
      simp only [hL]; linarith only [hts]
    have hCup : (y t).C ≤ 3.21 := by have : 0 < L t - (y t).C := hpos; linarith
    have hCnn : 0 ≤ (y t).C := by linarith
    have hη' : |d.η t (y t).C| ≤ 0.00032 * 3.21 + 0.002 := by
      unfold ReducedSystem.Dressing.η
      calc |d.Λ t * (y t).C + d.ηadd t| ≤ |d.Λ t * (y t).C| + |d.ηadd t| := abs_add_le _ _
        _ = |d.Λ t| * (y t).C + |d.ηadd t| := by rw [abs_mul, abs_of_nonneg hCnn]
        _ ≤ 0.00032 * 3.21 + 0.002 := add_le_add (mul_le_mul (hΛ t) hCup hCnn (by norm_num)) (hη t)
    change 1.38 - ((y t).Φ + d.η t (y t).C) ≤ 0
    linarith [neg_abs_le (d.η t (y t).C)]
  set g : ℝ → ℝ := fun t ↦ Real.log (y t).Θ
  have hgc : ContinuousOn g (Icc sv S) := hΘc.log fun t ht ↦ (hΘpos t ht).ne'
  have hgd : ∀ t ∈ Ioo sv S, HasDerivAt g ((1 + d.ε₂ t) * ((y t).V / (y t).Θ) / m t) t := by
    intro t ht
    have hΘt := hΘpos t (Ioo_subset_Icc_self ht)
    have := (hΘd' t ht).log hΘt.ne'
    refine this.congr_deriv ?_
    field_simp
  have henv := logGrowth_le_of_envelope g (fun t ↦ (y t).V / (y t).Θ) m (fun t ↦ d.ε₂ t) sv S 0.32
      0.0015 0.9999 1.38
    hgc hgd hr (by norm_num) (fun t _ ↦ (heps t).2.1) (by norm_num) (by norm_num) (by norm_num) ?_
  swap
  · intro t ht
    have h1 : L t ≤ (y t).C := hCL t (Ioo_subset_Icc_self ht)
    have h0 : 0 ≤ L t := by simp only [hL]; nlinarith [ht.1]
    have : L t ^ 2 ≤ (y t).C ^ 2 := pow_le_pow_left₀ h0 h1 2
    simp only [hm, feedDen, hL] at this ⊢
    nlinarith [sq_nonneg ψ₀]
  intro s hs
  have h := henv s hs
  have hds : s - sv ≤ 8 / 5 := by linarith [hs.2, hS.2]
  have hden : 0.9999 + 1.38 * (s - sv) ≤ 0.9999 + 1.38 * (8 / 5) := by nlinarith
  have hdenpos : 0 < 0.9999 + 1.38 * (s - sv) := by nlinarith [hs.1]
  have hinv : (0.9999 + 1.38 * (8 / 5 : ℝ))⁻¹ ≤ (0.9999 + 1.38 * (s - sv))⁻¹ := by
    rw [inv_le_inv₀ (by norm_num) hdenpos]; exact hden
  change g s ≤ g sv + 17 / 100
  linarith

end EulerBlowup.Ring.Tower
