/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.OverTiltProfile
import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import PDE.FDeriv.PartialDeriv.Energy
import PDE.FDeriv.PartialDeriv.Regularity

import EulerBlowup.StageStep.OverTiltTail
public import EulerBlowup.Evolution.StageLaws.Laws
import CAS.CEGA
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The floor of the over-tilt dip

During the over-tilt the tilt decreases while the flat factor `flatBeta` stays between 1 and 1.33
(`overTilt_dip_floor`), and at the crossing `Phi` is at least 1.39 (`crossing_Phi_ge`). We also
prove kinematic lemmas that the step records read.
-/

public section

noncomputable section
open Real Set

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

variable {g : RingGeom}

/-- At a dressed crossing with `C = ψ₀ / tan ψ₀` and coast rate at least `1.3965`, the variable `Φ`
is at least `1.39`, for `|Λ| ≤ 0.00032` and `|η| ≤ 0.002`. -/
theorem crossing_Phi_ge {ψ₀ : ℝ} (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100) {d : ReducedSystem.Dressing}
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032)
    (hη : ∀ s, |d.ηadd s| ≤ 0.002) {sv : ℝ} {x : St} (hC : x.C = ψ₀ / Real.tan ψ₀)
    (hσ : 1.3965 ≤ ReducedSystem.dressedCoastSigma ψ₀ d sv x) : 1.39 ≤ x.Φ := by
  obtain ⟨hC0, hC1⟩ := crossC_bounds ψ₀ hψ hψ1
  have htan : 0 < Real.tan ψ₀ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hψ (by linarith [Real.pi_gt_three]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)
  have hσ' : 1.3965 ≤ (x.Φ + d.η sv x.C) * Real.tan ψ₀ / ψ₀ := hσ
  have hratio : Real.tan ψ₀ / ψ₀ ≤ 1 / 0.9999 := by
    rw [div_le_div_iff₀ hψ (by norm_num), one_mul]
    have := hC0
    rw [le_div_iff₀ htan] at this
    linarith
  have hηv : |d.η sv x.C| ≤ 0.00032 * 1 + 0.002 := by
    unfold ReducedSystem.Dressing.η
    have hCle : |x.C| ≤ 1 := by rw [hC, abs_of_nonneg (by linarith)]; exact hC1.le
    calc |d.Λ sv * x.C + d.ηadd sv| ≤ |d.Λ sv * x.C| + |d.ηadd sv| := abs_add_le _ _
      _ ≤ 0.00032 * 1 + 0.002 := by
        rw [abs_mul]; exact add_le_add (mul_le_mul (hΛ _) hCle (abs_nonneg _) (by norm_num)) (hη _)
  have hpos : 0 < Real.tan ψ₀ / ψ₀ := div_pos htan hψ
  have h2 : x.Φ + d.η sv x.C ≥ 1.3965 * 0.9999 := by
    by_contra hcon; push Not at hcon
    have : (x.Φ + d.η sv x.C) * (Real.tan ψ₀ / ψ₀) < 1.3965 * 0.9999 * (1 / 0.9999) := by nlinarith
    have : 1.3965 ≤ (x.Φ + d.η sv x.C) * (Real.tan ψ₀ / ψ₀) := by rwa [← mul_div_assoc]
    linarith
  linarith [le_abs_self (d.η sv x.C)]

set_option maxHeartbeats 800000 in
-- 521849 heartbeats: 60 `linarith`, 13 `nlinarith`, 12 `simp`; 379-line proof, 14-line statement
/-- The floor of the over-tilt dip. For a dressed pre-crossing run in the realized big box, followed
by a flat over-tilt trajectory of length `D ≤ rbD2` from the crossing, `V` decreases, the flat
factor `flatBeta` stays in `[1, 1.33]`, and `Θ` never drops by more than the factor `1 - 0.43`
between two times of the segment. -/
theorem overTilt_dip_floor (hW : LandingWindowsW) (ψ₀ X Θ₀ w : ℝ) (hbox : IsBoxPoint ψ₀ X Θ₀ w)
    (d : ReducedSystem.Dressing) (hd : d.IsC1) (hRB : d.InRealizedBigBox)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ X Θ₀ w flatControl d) (D : ℝ)
    (hD : D ∈ Ioc 0 rbD2) (y : ℝ → St)
    (hy : ReducedSystem.IsFlatOverTiltTrajectory ψ₀
      (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      D R.sv d (R.x R.sv) y) :
    (AntitoneOn (fun s ↦ (y s).V) (Icc R.sv (R.sv + D))) ∧
    (∀ s ∈ Icc R.sv (R.sv + D), 1 ≤
      ReducedSystem.flatBeta ψ₀ (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D
      (s - R.sv) (y s).C ∧
      ReducedSystem.flatBeta ψ₀ (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D (s - R.sv)
        (y s).C ≤ 1.33) ∧
    (∀ s' u : ℝ, R.sv ≤ s' → s' ≤ u → u ≤ R.sv + D → (1 - 0.43) * (y s').Θ ≤ (y u).Θ) := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ : 0 < ψ₀ := hB.ψ₀_pos
  have hψ1 : ψ₀ ≤ 1 / 100 := hB.ψ₀_le
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hRB.eps1 s, hRB.eps2 s, hRB.eps3 s⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := hRB.lam
  have hη : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hRB.eta s).trans (by norm_num)
  set sv := R.sv with hsvdef
  set σv := ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv) with hσvdef
  set xv := R.x R.sv with hxvdef
  have hD0 : 0 < D := hD.1
  have hD2 : D ≤ rbD2 := hD.2
  have hD16 : D ≤ 1.558 := hD2.trans (by unfold rbD2; norm_num)
  obtain ⟨⟨hsv1, _⟩, ⟨hσ1, hσ2⟩, ⟨hrv1, _⟩, -⟩ :=
    hW.realizedBig.crossing ψ₀ X Θ₀ w ⟨hB, hΘ₀⟩ d hd hRB R
  have hσpos : 0 < σv := by rw [hσvdef]; linarith
  have htan : 0 < Real.tan ψ₀ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hψ (by linarith [Real.pi_gt_three]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)
  obtain ⟨hC0, hC1⟩ := crossC_bounds ψ₀ hψ hψ1
  have hflat1 : flatControl sv = 1 := by
    change flatStep sv = 1; exact ReducedSystem.flatStep_of_one_le sv (by linarith)
  have hCsv : xv.C = ψ₀ / Real.tan ψ₀ := by
    have h := R.crossing
    rw [← hsvdef, hflat1] at h
    unfold BoussinesqBlowup.overTilt at h
    rw [mul_one] at h
    have h2 : (R.x sv).C * Real.tan ψ₀ = ψ₀ := (div_eq_one_iff_eq hψ.ne').1 h
    rw [hxvdef, eq_div_iff htan.ne']; exact h2
  have hΦsv : 1.39 ≤ xv.Φ := crossing_Phi_ge hψ hψ1 hΛ hη hCsv hσ1
  have hratio : Real.tan ψ₀ / ψ₀ ≤ 1 / 0.9999 := by
    rw [div_le_div_iff₀ hψ (by norm_num), one_mul]
    have := hC0
    rw [le_div_iff₀ htan] at this
    linarith
  have hΦsv_le : xv.Φ ≤ 1.414 := by
    have hσ : (xv.Φ + d.η sv xv.C) * Real.tan ψ₀ / ψ₀ ≤ 1.4112 := hσ2
    have hτ1 : 1 ≤ Real.tan ψ₀ / ψ₀ := by
      rw [le_div_iff₀ hψ, one_mul]; exact (Real.lt_tan hψ (by linarith [Real.pi_gt_three])).le
    have hηv : |d.η sv xv.C| ≤ 0.00032 * 1 + 0.002 := by
      unfold ReducedSystem.Dressing.η
      have hCle : |xv.C| ≤ 1 := by rw [hCsv, abs_of_nonneg (by linarith)]; exact hC1.le
      calc |d.Λ sv * xv.C + d.ηadd sv| ≤ |d.Λ sv * xv.C| + |d.ηadd sv| := abs_add_le _ _
        _ ≤ 0.00032 * 1 + 0.002 := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul (hΛ _) hCle (abs_nonneg _) (by norm_num)) (hη _)
    have hsum : xv.Φ + d.η sv xv.C ≥ 1.39 - 0.0024 := by linarith [neg_abs_le (d.η sv xv.C)]
    have h1 : (xv.Φ + d.η sv xv.C) * (Real.tan ψ₀ / ψ₀) ≤ 1.4112 := by rwa [← mul_div_assoc]
    have h2 : (xv.Φ + d.η sv xv.C) * 1 ≤ (xv.Φ + d.η sv xv.C) * (Real.tan ψ₀ / ψ₀) :=
      mul_le_mul_of_nonneg_left hτ1 (by linarith)
    linarith [neg_abs_le (d.η sv xv.C)]
  obtain ⟨hy0, hyc, hyd⟩ := hy
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv (sv + D)) :=
    (continuous_apply 0).comp_continuousOn hyc
  have hΦc : ContinuousOn (fun s ↦ (y s).Φ) (Icc sv (sv + D)) :=
    (continuous_apply 1).comp_continuousOn hyc
  have hΘc : ContinuousOn (fun s ↦ (y s).Θ) (Icc sv (sv + D)) :=
    (continuous_apply 2).comp_continuousOn hyc
  have hVc : ContinuousOn (fun s ↦ (y s).V) (Icc sv (sv + D)) :=
    (continuous_apply 3).comp_continuousOn hyc
  have hCd : ∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).C) ((y t).Φ + d.η t (y t).C) t :=
    fun t ht ↦ (hasDerivAt_pi.mp (hyd t ht)) 0
  have hΦd : ∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).Φ)
      ((1 + d.ε₁ t) * (ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C /
        otDen ψ₀ (ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C)) t :=
    fun t ht ↦ (hasDerivAt_pi.mp (hyd t ht)) 1
  have hΘd : ∀ t ∈ Ioo sv (sv + D),
      HasDerivAt (fun s ↦ (y s).Θ) ((1 + d.ε₂ t) * ((y t).V / feedDen ψ₀ (y t).C)) t := by
    intro t ht
    have := (hasDerivAt_pi.mp (hyd t ht)) 2
    simpa [ReducedSystem.flatOverTiltField, St.Θ, St.V, St.C] using this
  have hVd : ∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).V)
      ((1 + d.ε₃ t) * (((y t).C * (1 - ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C) /
        otDen ψ₀ (ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C) * (y t).Θ)) t := by
    intro t ht
    have := (hasDerivAt_pi.mp (hyd t ht)) 3
    simpa [ReducedSystem.flatOverTiltField, St.Θ, St.V, St.C] using this
  have hmono := ReducedSystem.flatOverTilt_C_Phi_monotone ψ₀ σv D sv hψ (by linarith) hσpos.le
      d heps hΛ hη xv
    (by rw [hCsv]; linarith) (by rw [hCsv]; exact hC1.le) (by linarith) y ⟨hy0, hyc, hyd⟩
  have hΘpos : ∀ s ∈ Icc sv (sv + D), 0 < (y s).Θ :=
    (realized_firstRoot_exists_transfer_aux hW.dressedBig ⟨hB, hΘ₀⟩ hd hRB R hD ⟨hy0, hyc, hyd⟩).1
  obtain ⟨-, hC544, -⟩ := stretch_bound ψ₀ X Θ₀ w ⟨hB, hΘ₀⟩ d hd heps hΛ hη R D hD y ⟨hy0, hyc, hyd⟩
  obtain ⟨hden, -, -⟩ := ReducedSystem.flatOverTiltField_lipschitz ψ₀ σv D sv d hd hψ
      (by linarith [Real.pi_gt_three]) hσpos.le hD0
  have hCpos : ∀ s ∈ Icc sv (sv + D), 0.9999 ≤ (y s).C := fun s hs ↦ by grind
  have hhump : 4 * σv * D / 27 ≤ 0.326 := by
    have := mul_le_mul hσ2 hD16 hD0.le (by norm_num); nlinarith
  have hβfacts : ∀ s ∈ Icc sv (sv + D),
      1 ≤ ReducedSystem.flatBeta ψ₀ σv D (s - sv) (y s).C ∧
      ReducedSystem.flatBeta ψ₀ σv D (s - sv) (y s).C ≤
        max ((y s).C * (Real.tan ψ₀ / ψ₀)) (1 + 4 * σv * D / 27) ∧
      (ReducedSystem.u0 ≤ s - sv →
        ReducedSystem.flatBeta ψ₀ σv D (s - sv) (y s).C ≤ 1 + 4 * σv * D / 27) := by
    intro s hs
    have hCs : 0 ≤ (y s).C := by linarith [hCpos s hs]
    obtain ⟨-, h2, h3⟩ := stretch_bound_beta_aux (u := s - sv)
        (C := (y s).C) hψ hψ1 hσpos.le hD0 (by linarith [hs.1]) (by linarith [hs.2]) hCs
    have hCt : xv.C ≤ (y s).C := (hmono s hs).1
    have hcoast : 1 ≤ (y s).C * Real.tan ψ₀ / ψ₀ := by
      rw [le_div_iff₀ hψ]
      have : xv.C * Real.tan ψ₀ = ψ₀ := by rw [hCsv]; field_simp
      nlinarith [mul_le_mul_of_nonneg_right hCt htan.le]
    obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux
        ((s - sv) / ReducedSystem.u0)
    obtain ⟨_, h1'⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux
        ((s - sv - D + ReducedSystem.u0) / ReducedSystem.u0)
    have hhmp : 0 ≤ ReducedSystem.flatHump σv D (s - sv) := by
      unfold ReducedSystem.flatHump
      exact mul_nonneg (bProfile_nonneg hσpos.le (by linarith [hs.1])) (by linarith)
    refine ⟨?_, h2, fun hu ↦ (h3 hu).1⟩
    unfold ReducedSystem.flatBeta
    nlinarith [mul_nonneg (sub_nonneg.2 hcoast) (sub_nonneg.2 h1), mul_nonneg hhmp h0]
  have hΦup : ∀ s ∈ Icc sv (sv + D), (y s).Φ ≤ xv.Φ + 1.33 * (s - sv) := by
    have hKc : ContinuousOn (fun s ↦ (y s).Φ - 1.33 * (s - sv)) (Icc sv (sv + D)) :=
      hΦc.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hLd : ∀ s, HasDerivAt (fun s : ℝ ↦ 1.33 * (s - sv)) (1.33) s := fun s ↦ by cas
    have hKanti : AntitoneOn (fun s ↦ (y s).Φ - 1.33 * (s - sv)) (Icc sv (sv + D)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hKc ?_ ?_
      · rw [interior_Icc]; intro t
            ht; exact ((hΦd t ht).sub (hLd t)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro t ht
        have hdd : HasDerivAt (fun s ↦ (y s).Φ - 1.33 * (s - sv))
            ((1 + d.ε₁ t) * (ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C /
              otDen ψ₀ (ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C) - 1.33) t :=
          (hΦd t ht).sub (hLd t)
        rw [hdd.deriv]
        have htI := Ioo_subset_Icc_self ht
        obtain ⟨hβ1, hβ2, -⟩ := hβfacts t htI
        have hCt := hCpos t htI
        set β := ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C with hβdef
        have hdenC : (y t).C ≤ otDen ψ₀ (β - 1) (y t).C := (le_abs_self _).trans (hden _ _)
        have hdenpos : 0 < otDen ψ₀ (β - 1) (y t).C := lt_of_lt_of_le (by linarith) hdenC
        have hβC : β ≤ 1.3262 * (y t).C := by
          rcases le_total ((y t).C * (Real.tan ψ₀ / ψ₀)) (1 + 4 * σv * D / 27) with h | h
          · rw [max_eq_right h] at hβ2
            have : 1 + 4 * σv * D / 27 ≤ 1.3262 * (y t).C := by linarith
            exact hβ2.trans this
          · rw [max_eq_left h] at hβ2
            have h1 : (y t).C * (Real.tan ψ₀ / ψ₀) ≤ (y t).C * (1 / 0.9999) :=
              mul_le_mul_of_nonneg_left hratio (by linarith)
            have h2 : (y t).C * (1 / 0.9999) ≤ 1.3262 * (y t).C := by linarith
            exact hβ2.trans (h1.trans h2)
        have hq : β / otDen ψ₀ (β - 1) (y t).C ≤ 1.3262 := by
          rw [div_le_iff₀ hdenpos]
          exact hβC.trans
              (by linarith [mul_le_mul_of_nonneg_left hdenC (by norm_num : (0 : ℝ) ≤ 1.3262)])
        have h1e : 0 ≤ 1 + d.ε₁ t ∧ 1 + d.ε₁ t ≤ 1.0015 := by
          constructor <;> linarith [neg_abs_le (d.ε₁ t), le_abs_self (d.ε₁ t), (heps t).1]
        have hqnn : 0 ≤ β / otDen ψ₀ (β - 1) (y t).C := div_nonneg (by linarith) hdenpos.le
        have hprod : (1 + d.ε₁ t) * (β / otDen ψ₀ (β - 1) (y t).C) ≤ 1.0015 * 1.3262 :=
          mul_le_mul h1e.2 hq hqnn (by norm_num)
        linarith
    intro s hs
    have := hKanti (left_mem_Icc.2 (by linarith)) hs hs.1
    simp only [sub_self, mul_zero, sub_zero] at this
    rw [hy0] at this; linarith
  have hCup : ∀ s ∈ Icc sv (sv + D), s - sv ≤ ReducedSystem.u0 → (y s).C ≤ 1.32 := by
    have hKc : ContinuousOn (fun s ↦ (y s).C - (1.418 * (s - sv) + 0.665 * (s - sv) ^ 2))
        (Icc sv (sv + D)) :=
      hCc.sub ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)))
    have hLd : ∀ s, HasDerivAt (fun s : ℝ ↦ 1.418 * (s - sv) + 0.665 * (s - sv) ^ 2)
        (1.418 + 0.665 * (2 * (s - sv))) s := fun s ↦ by
      cas
    set e := min D ReducedSystem.u0 with hedef
    have he0 : 0 < e := lt_min hD0 (by unfold ReducedSystem.u0; norm_num)
    have heD : e ≤ D := min_le_left _ _
    have hKanti : AntitoneOn (fun s ↦ (y s).C - (1.418 * (s - sv) + 0.665 * (s - sv) ^ 2))
        (Icc sv (sv + e)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (hKc.mono (Icc_subset_Icc_right (by linarith))) ?_ ?_
      · rw [interior_Icc]; intro t ht
        exact ((hCd t ⟨ht.1, by linarith [ht.2]⟩).sub
            (hLd t)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro t ht
        have ht' : t ∈ Ioo sv (sv + D) := ⟨ht.1, by linarith [ht.2]⟩
        have hdd : HasDerivAt (fun s ↦ (y s).C - (1.418 * (s - sv) + 0.665 * (s - sv) ^ 2))
            (((y t).Φ + d.η t (y t).C) - (1.418 + 0.665 * (2 * (t - sv)))) t :=
              (hCd t ht').sub (hLd t)
        rw [hdd.deriv]
        have hΦt := hΦup t (Ioo_subset_Icc_self ht')
        have hCabs := hC544 t (Ioo_subset_Icc_self ht')
        have hηt : |d.η t (y t).C| ≤ 0.00032 * 5.44 + 0.002 := by
          unfold ReducedSystem.Dressing.η
          calc |d.Λ t * (y t).C + d.ηadd t| ≤ |d.Λ t * (y t).C| + |d.ηadd t| := abs_add_le _ _
            _ ≤ 0.00032 * 5.44 + 0.002 := by
              rw [abs_mul]
              exact add_le_add (mul_le_mul (hΛ t) hCabs (abs_nonneg _) (by norm_num)) (hη t)
        linarith [le_abs_self (d.η t (y t).C)]
    intro s hs hsu
    have hse : s ∈ Icc sv (sv + e) := ⟨hs.1, by
      rcases le_total D ReducedSystem.u0 with h | h
      · rw [hedef, min_eq_left h]; exact hs.2
      · rw [hedef, min_eq_right h]; linarith⟩
    have hK := hKanti (left_mem_Icc.2 (by linarith)) hse hse.1
    simp only [sub_self, mul_zero] at hK
    norm_num at hK
    rw [hy0] at hK
    have hsu' : s - sv ≤ 0.2 := by unfold ReducedSystem.u0 at hsu; linarith
    have hs0 : 0 ≤ s - sv := by linarith [hs.1]
    have hsq : (s - sv) ^ 2 ≤ 0.04 := by nlinarith
    nlinarith
  have hβband : ∀ s ∈ Icc sv (sv + D), 1 ≤ ReducedSystem.flatBeta ψ₀ σv D (s - sv) (y s).C ∧
      ReducedSystem.flatBeta ψ₀ σv D (s - sv) (y s).C ≤ 1.33 := by
    intro s hs
    obtain ⟨hβ1, hβ2, hβ3⟩ := hβfacts s hs
    refine ⟨hβ1, ?_⟩
    rcases le_or_gt ReducedSystem.u0 (s - sv) with hu | hu
    · linarith [hβ3 hu]
    · have hC := hCup s hs hu.le
      have hCτ : (y s).C * (Real.tan ψ₀ / ψ₀) ≤ 1.32 * (1 / 0.9999) :=
        (mul_le_mul_of_nonneg_left hratio (by linarith [hCpos s hs])).trans
          (mul_le_mul_of_nonneg_right hC (by norm_num))
      calc ReducedSystem.flatBeta ψ₀ σv D (s - sv) (y s).C ≤
            max ((y s).C * (Real.tan ψ₀ / ψ₀)) (1 + 4 * σv * D / 27) := hβ2
        _ ≤ 1.33 := max_le (by linarith) (by linarith)
  set q : ℝ → ℝ := fun t ↦ (1 + d.ε₃ t) *
      ((y t).C * (1 - ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C) /
      otDen ψ₀ (ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C) with hqdef
  have hqband : ∀ t ∈ Icc sv (sv + D), -0.331 ≤ q t ∧ q t ≤ 0 := by
    intro t ht
    obtain ⟨hβ1, hβ2⟩ := hβband t ht
    have hCt : 0 < (y t).C := by linarith [hCpos t ht]
    set β := ReducedSystem.flatBeta ψ₀ σv D (t - sv) (y t).C
    have hdenC : (y t).C ≤ otDen ψ₀ (β - 1) (y t).C := (le_abs_self _).trans (hden _ _)
    have hdenpos : 0 < otDen ψ₀ (β - 1) (y t).C := hCt.trans_le hdenC
    have hfrac : (y t).C / otDen ψ₀ (β - 1) (y t).C ≤ 1 := by rw [div_le_one hdenpos]; exact hdenC
    have hfrac0 : 0 ≤ (y t).C / otDen ψ₀ (β - 1) (y t).C := div_nonneg hCt.le hdenpos.le
    have hcore : (y t).C * (1 - β) / otDen ψ₀ (β - 1) (y t).C =
        (y t).C / otDen ψ₀ (β - 1) (y t).C * (1 - β) := by ring
    have h3 : 0.9985 ≤ 1 + d.ε₃ t ∧ 1 + d.ε₃ t ≤ 1.0015 := by
      constructor <;> linarith [neg_abs_le (d.ε₃ t), le_abs_self (d.ε₃ t), (heps t).2.2]
    set X := (y t).C * (1 - β) / otDen ψ₀ (β - 1) (y t).C
    have hX0 : X ≤ 0 := by
      rw [hcore]; exact mul_nonpos_of_nonneg_of_nonpos hfrac0 (by linarith)
    have hX1 : -0.33 ≤ X := by
      rw [hcore]
      nlinarith [mul_le_mul_of_nonpos_right hfrac (by linarith : 1 - β ≤ 0)]
    have hq_eq : q t = (1 + d.ε₃ t) * X := rfl
    rw [hq_eq]
    constructor
    · nlinarith
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hX0
  have hVd' : ∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).V) (q t * (y t).Θ) t :=
    fun t ht ↦ (hVd t ht).congr_deriv (by simp only [hqdef]; ring)
  have hVanti : AntitoneOn (fun s ↦ (y s).V) (Icc sv (sv + D)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hVc ?_ ?_
    · rw [interior_Icc]; intro t ht; exact (hVd' t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hVd' t ht).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (hqband t (Ioo_subset_Icc_self ht)).2
          (hΘpos t (Ioo_subset_Icc_self ht)).le
  refine ⟨hVanti, hβband, ?_⟩
  intro s' u hs' hsu huD
  have hs'I : s' ∈ Icc sv (sv + D) := ⟨hs', hsu.trans huD⟩
  have huI : u ∈ Icc sv (sv + D) := ⟨hs'.trans hsu, huD⟩
  have hΘmono_of_V : ∀ a b : ℝ, sv ≤ a → b ≤ sv + D → (∀ t ∈ Icc a b, 0 ≤ (y t).V) →
      MonotoneOn (fun s ↦ (y s).Θ) (Icc a b) := by
    intro a b ha hb hV
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (hΘc.mono (Icc_subset_Icc ha hb)) ?_ ?_
    · rw [interior_Icc]; intro t
          ht; exact (hΘd t ⟨lt_of_le_of_lt ha ht.1,
            lt_of_lt_of_le ht.2 hb⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht
      rw [(hΘd t ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩).deriv]
      refine mul_nonneg (by linarith [neg_abs_le (d.ε₂ t), (heps t).2.1])
          (div_nonneg (hV t (Ioo_subset_Icc_self ht)) ?_)
      simp only [feedDen]; positivity
  have hΘanti_of_V : ∀ a b : ℝ, sv ≤ a → b ≤ sv + D → (∀ t ∈ Icc a b, (y t).V ≤ 0) →
      AntitoneOn (fun s ↦ (y s).Θ) (Icc a b) := by
    intro a b ha hb hV
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (hΘc.mono (Icc_subset_Icc ha hb)) ?_ ?_
    · rw [interior_Icc]; intro t
          ht; exact (hΘd t ⟨lt_of_le_of_lt ha ht.1,
            lt_of_lt_of_le ht.2 hb⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht
      rw [(hΘd t ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (by linarith [neg_abs_le (d.ε₂ t), (heps t).2.1])
          (div_nonpos_of_nonpos_of_nonneg (hV t (Ioo_subset_Icc_self ht)) ?_)
      simp only [feedDen]; positivity
  have hΘs'pos := hΘpos s' hs'I
  rcases le_or_gt 0 ((y u).V) with hVu | hVu
  · have hV : ∀ t ∈ Icc sv u, 0 ≤ (y t).V :=
      fun t ht ↦ hVu.trans (hVanti ⟨ht.1, ht.2.trans huD⟩ huI ht.2)
    have := hΘmono_of_V sv u le_rfl huD hV ⟨hs', hsu⟩ ⟨hs'.trans hsu, le_rfl⟩ hsu
    nlinarith
  · have hΘxv : 0 < xv.Θ := by have := hΘpos sv ⟨le_rfl, by linarith⟩; rwa [hy0] at this
    have hVsv : 0 ≤ (y sv).V := by
      rw [hy0]
      have hr : 0 ≤ xv.V / xv.Θ := by rw [hxvdef]; linarith [hrv1]
      exact (div_nonneg_iff.1 hr).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le.2 hΘxv))
    obtain ⟨t₀, ht₀, hVt₀⟩ : ∃ t₀ ∈ Icc sv u, (y t₀).V = 0 := by
      have hcon : ContinuousOn (fun s ↦ (y s).V) (Icc sv u) := hVc.mono (Icc_subset_Icc_right huD)
      have := intermediate_value_Icc' (hs'.trans hsu) hcon
      exact this ⟨hVu.le, hVsv⟩
    have hVpre : ∀ t ∈ Icc sv t₀, 0 ≤ (y t).V := fun t ht ↦ by
      have h := hVanti ⟨ht.1, ht.2.trans (ht₀.2.trans huD)⟩ ⟨ht₀.1, ht₀.2.trans huD⟩ ht.2
      simp only at h; rw [hVt₀] at h; exact h
    have hVpost : ∀ t ∈ Icc t₀ (sv + D), (y t).V ≤ 0 := fun t ht ↦ by
      have h := hVanti ⟨ht₀.1, ht₀.2.trans huD⟩ ⟨ht₀.1.trans ht.1, ht.2⟩ ht.1
      simp only at h; rw [hVt₀] at h; exact h
    have hmono1 := hΘmono_of_V sv t₀ le_rfl (ht₀.2.trans huD) hVpre
    have hanti2 := hΘanti_of_V t₀ (sv + D) ht₀.1 le_rfl hVpost
    have hΘmax : ∀ t ∈ Icc t₀ (sv + D), (y t).Θ ≤ (y t₀).Θ :=
      fun t ht ↦ hanti2 ⟨le_rfl, ht₀.2.trans huD⟩ ht ht.1
    have hΘs' : (y s').Θ ≤ (y t₀).Θ := by
      rcases le_or_gt s' t₀ with h | h
      · exact hmono1 ⟨hs', h⟩ ⟨ht₀.1, le_rfl⟩ h
      · exact hΘmax s' ⟨h.le, hs'I.2⟩
    have hΘt₀pos : 0 < (y t₀).Θ := hΘpos t₀ ⟨ht₀.1, ht₀.2.trans huD⟩
    set M := (y t₀).Θ
    have hVlow : ∀ t ∈ Icc t₀ (sv + D), -0.331 * M * (t - t₀) ≤ (y t).V := by
      have hKc : ContinuousOn (fun s ↦ (y s).V + 0.331 * M * (s - t₀)) (Icc t₀ (sv + D)) :=
        (hVc.mono (Icc_subset_Icc_left ht₀.1)).add
          (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
      have hLd : ∀ s, HasDerivAt (fun s : ℝ ↦ 0.331 * M * (s - t₀)) (0.331 * M) s := fun s ↦ by
        cas
      have hKmono : MonotoneOn (fun s ↦ (y s).V + 0.331 * M * (s - t₀)) (Icc t₀ (sv + D)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hKc ?_ ?_
        · rw [interior_Icc]; intro t
              ht; exact ((hVd' t ⟨lt_of_le_of_lt ht₀.1 ht.1, ht.2⟩).add
                (hLd t)).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro t ht
          have ht' : t ∈ Ioo sv (sv + D) := ⟨lt_of_le_of_lt ht₀.1 ht.1, ht.2⟩
          have hdd : HasDerivAt (fun s ↦ (y s).V + 0.331 * M * (s - t₀)) (q t * (y t).Θ + 0.331 * M)
              t := (hVd' t ht').add (hLd t)
          rw [hdd.deriv]
          have hq := (hqband t (Ioo_subset_Icc_self ht')).1
          have hΘle := hΘmax t ⟨ht.1.le, ht.2.le⟩
          have hΘnn := (hΘpos t (Ioo_subset_Icc_self ht')).le
          nlinarith
      intro t ht
      have := hKmono (left_mem_Icc.2 (ht₀.2.trans huD)) ht ht.1
      simp only [sub_self, mul_zero, add_zero, hVt₀] at this; linarith
    have hΘlow : (y u).Θ ≥ M - 0.166 * M * (u - t₀) ^ 2 := by
      have hKc : ContinuousOn (fun s ↦ (y s).Θ + 0.166 * M * (s - t₀) ^ 2) (Icc t₀ (sv + D)) :=
        (hΘc.mono (Icc_subset_Icc_left ht₀.1)).add
          (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
      have hLd : ∀ s, HasDerivAt (fun s : ℝ ↦ 0.166 * M * (s - t₀) ^ 2) (0.166 * M * (2 * (s - t₀)))
          s := fun s ↦ by
        cas
      have hKmono : MonotoneOn (fun s ↦ (y s).Θ + 0.166 * M * (s - t₀) ^ 2) (Icc t₀ (sv + D)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hKc ?_ ?_
        · rw [interior_Icc]; intro t
              ht; exact ((hΘd t ⟨lt_of_le_of_lt ht₀.1 ht.1, ht.2⟩).add
                (hLd t)).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro t ht
          have ht' : t ∈ Ioo sv (sv + D) := ⟨lt_of_le_of_lt ht₀.1 ht.1, ht.2⟩
          have hdd : HasDerivAt (fun s ↦ (y s).Θ + 0.166 * M * (s - t₀) ^ 2)
              ((1 + d.ε₂ t) * ((y t).V / feedDen ψ₀ (y t).C) + 0.166 * M * (2 * (t - t₀))) t :=
                (hΘd t ht').add (hLd t)
          rw [hdd.deriv]
          have hV := hVlow t ⟨ht.1.le, ht.2.le⟩
          have hVnp := hVpost t ⟨ht.1.le, ht.2.le⟩
          have hCt := hCpos t (Ioo_subset_Icc_self ht')
          have hm : 0.9998 ≤ feedDen ψ₀ (y t).C := by simp only [feedDen]; nlinarith [sq_nonneg ψ₀]
          have hmpos : 0 < feedDen ψ₀ (y t).C := by linarith
          have h2 : 0 ≤ 1 + d.ε₂ t ∧ 1 + d.ε₂ t ≤ 1.0015 := by
            constructor <;> linarith [neg_abs_le (d.ε₂ t), le_abs_self (d.ε₂ t), (heps t).2.1]
          have hMt : 0 ≤ M * (t - t₀) := mul_nonneg hΘt₀pos.le (by linarith [ht.1])
          have hfrac : (y t).V / feedDen ψ₀ (y t).C ≥ -0.3311 * M * (t - t₀) := by
            rw [ge_iff_le, le_div_iff₀ hmpos]
            nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ feedDen ψ₀ (y t).C - 0.9998) hMt]
          have hfrac0 : (y t).V / feedDen ψ₀ (y t).C ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hVnp hmpos.le
          nlinarith [mul_le_mul_of_nonneg_left h2.2
              (by linarith : (0 : ℝ) ≤ -((y t).V / feedDen ψ₀ (y t).C))]
      have hK := hKmono (left_mem_Icc.2 (ht₀.2.trans huD)) ⟨ht₀.2, huD⟩ ht₀.2
      dsimp only at hK
      simp only [sub_self, mul_zero, add_zero, zero_pow (two_ne_zero)] at hK
      norm_num at hK
      linarith
    have hut₀ : (u - t₀) ^ 2 ≤ 1.558 ^ 2 := by
      have h1 : 0 ≤ u - t₀ := by linarith [ht₀.2]
      have h2 : u - t₀ ≤ 1.558 := by linarith [ht₀.1, huD]
      exact pow_le_pow_left₀ h1 h2 2
    nlinarith [hΘt₀pos.le, mul_le_mul_of_nonneg_left hut₀ (by positivity : (0 : ℝ) ≤ 0.166 * M)]

section

open MeasureTheory Filter Topology Metric PDE
open scoped ContDiff

/-- The ring amplitude generator `ampGenRing a b μ` has norm at most `|a| + |b| + |μ|`. -/
theorem sfR_kin_s_for_2_aux_gen (a b μ : ℝ) : ‖Layer.ampGenRing a b μ‖ ≤ |a| + |b| + |μ| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  obtain ⟨e0, e1⟩ := Layer.ampGenRing_apply a b μ v
  have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  calc ‖Layer.ampGenRing a b μ v‖ ≤ |Layer.ampGenRing a b μ v 0| + |Layer.ampGenRing a b μ v 1| :=
        norm_le_abs_add_abs _
    _ = |a * v 1| + |b * v 0 + μ * v 1| := by rw [e0, e1]
    _ ≤ |a| * |v 1| + (|b| * |v 0| + |μ| * |v 1|) := by
        rw [abs_mul]
        exact add_le_add le_rfl ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul]))
    _ ≤ |a| * ‖v‖ + (|b| * ‖v‖ + |μ| * ‖v‖) := by
        gcongr
    _ = (|a| + |b| + |μ|) * ‖v‖ := by ring

/-- The derivative at 0 of a map `R2 → R2` whose partial derivatives are at most `J` has norm at
most `4 J`. -/
theorem sfR_kin_s_tr_5_aux_Dnorm (f : R2 → R2)
    (hdq : ∀ q : Fin 2, DifferentiableAt ℝ (fun x ↦ f x q) 0)
    (J : ℝ) (hJ : ∀ (q i : Fin 2), |pd i (fun x ↦ f x q) 0| ≤ J) : ‖fderiv ℝ f 0‖ ≤ 4 * J := by
  have hd : DifferentiableAt ℝ f 0 := differentiableAt_euclidean.2 hdq
  have hcomp : ∀ q : Fin 2, fderiv ℝ (fun x ↦ f x q) 0 =
      (EuclideanSpace.proj q).comp (fderiv ℝ f 0) := by
    intro q
    have h2 : HasFDerivAt ((EuclideanSpace.proj q : R2 →L[ℝ] ℝ) ∘ f)
        ((EuclideanSpace.proj q).comp (fderiv ℝ f 0)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) q).hasFDerivAt.comp (0 : R2) hd.hasFDerivAt
    exact h2.fderiv
  have hentry : ∀ (q i : Fin 2), |fderiv ℝ f 0 (e i) q| ≤ J := by
    intro q i
    have : fderiv ℝ f 0 (e i) q = pd i (fun x ↦ f x q) 0 := by
      change _ = fderiv ℝ (fun x ↦ f x q) 0 (e i)
      rw [hcomp q]; rfl
    rw [this]; exact hJ q i
  have hcol : ∀ i : Fin 2, ‖fderiv ℝ f 0 (e i)‖ ≤ 2 * J := fun i ↦
    (BoussinesqBlowup.norm_le_abs_add_abs _).trans (by linarith [hentry 0 i, hentry 1 i])
  calc ‖fderiv ℝ f 0‖ ≤ ‖fderiv ℝ f 0 (e 0)‖ + ‖fderiv ℝ f 0 (e 1)‖ :=
        (fderiv ℝ f 0).norm_le_sum_norm_apply_single.trans_eq (Fin.sum_univ_two _)
    _ ≤ 4 * J := by linarith [hcol 0, hcol 1]

/-- Bounds on the leading recipe coefficients of a node recipe: with `‖G‖ ≤ KG`, `A_flat ≥ 1` and
the wave vector staying within `e^(±KD Tlen)` of its initial length,
`|a₀| ≤ KG e^(2 KD Tlen) / |ξ(t_in)|` and `|b₀| ≤ e^(KD Tlen) |ξ(t_in)|`. -/
theorem sfR_kin_s_tr_5_aux_a0 {κ : ℝ} {M : ℕ} {g : RingGeom} {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (KG KD Tlen : ℝ)
    (hGb : ∀ τ ∈ Icc B.tIn B.τ, ‖B.G τ‖ ≤ KG) (hAf : 1 ≤ B.Aflat) (hd0 : 0 < ‖Layer.xiN R.Xt B.tIn‖)
    (hxi : ∀ τ ∈ Icc B.tIn B.τ, Real.exp (-(KD * Tlen)) * ‖Layer.xiN R.Xt B.tIn‖ ≤
      ‖Layer.xiN R.Xt τ‖ ∧
      ‖Layer.xiN R.Xt τ‖ ≤ Real.exp (KD * Tlen) * ‖Layer.xiN R.Xt B.tIn‖) :
    ∀ τ ∈ Icc B.tIn B.τ, |R.a0 τ| ≤ KG * Real.exp (2 * (KD * Tlen)) / ‖Layer.xiN R.Xt B.tIn‖ ∧
      |R.b0 τ| ≤ Real.exp (KD * Tlen) * ‖Layer.xiN R.Xt B.tIn‖ := by
  intro τ hτ
  have hKG : 0 ≤ KG := (norm_nonneg _).trans (hGb τ hτ)
  have hE1 : 0 < Real.exp (KD * Tlen) := Real.exp_pos _
  obtain ⟨hξlo, hξhi⟩ := hxi τ hτ
  have hξpos : 0 < ‖Layer.xiN R.Xt τ‖ := lt_of_lt_of_le (by positivity) hξlo
  have hEone : 1 ≤ Real.exp (KD * Tlen) := le_of_mul_le_mul_right
    (by rw [one_mul]; exact (hxi B.tIn ⟨le_rfl, hτ.1.trans hτ.2⟩).2) hd0
  have hq : ‖Layer.xiN R.Xt B.tIn‖ ≤ Real.exp (KD * Tlen) * ‖Layer.xiN R.Xt τ‖ := by
    have h := hξlo
    rw [Real.exp_neg, inv_mul_le_iff₀ hE1] at h
    exact h
  constructor
  · change |Layer.aCoef B.toBackground R.Xt τ| ≤ _
    unfold Layer.aCoef
    rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖Layer.xiN R.Xt τ‖),
      abs_of_nonneg (zero_le_one.trans hAf)]
    have hden : 0 < ‖Layer.xiN R.Xt τ‖ ^ 2 * B.Aflat := by positivity
    rw [div_le_iff₀ hden, div_mul_eq_mul_div, le_div_iff₀ hd0]
    calc |inner ℝ (perp (Layer.xiN R.Xt τ)) (B.G τ)| * ‖Layer.xiN R.Xt B.tIn‖
        ≤ (‖perp (Layer.xiN R.Xt τ)‖ * ‖B.G τ‖) * ‖Layer.xiN R.Xt B.tIn‖ := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ = ‖Layer.xiN R.Xt τ‖ * ‖B.G τ‖ * ‖Layer.xiN R.Xt B.tIn‖ := by
        rw [(Evolution.aFun_lipschitz_aux_perp _ 0).1]
      _ ≤ ‖Layer.xiN R.Xt τ‖ * KG * (Real.exp (KD * Tlen) * ‖Layer.xiN R.Xt τ‖) := by
        gcongr; exact hGb τ hτ
      _ = KG * Real.exp (KD * Tlen) * ‖Layer.xiN R.Xt τ‖ ^ 2 * 1 * 1 := by ring
      _ ≤ KG * Real.exp (KD * Tlen) * ‖Layer.xiN R.Xt τ‖ ^ 2 * Real.exp (KD * Tlen) *
          B.Aflat := by gcongr
      _ = KG * Real.exp (2 * (KD * Tlen)) * (‖Layer.xiN R.Xt τ‖ ^ 2 * B.Aflat) := by
          rw [show 2 * (KD * Tlen) = KD * Tlen + KD * Tlen by ring, Real.exp_add]; ring
  · change |Layer.bCoef R.Xt τ| ≤ _
    unfold Layer.bCoef
    exact ((BoussinesqBlowup.Evolution.coord_sub_le (Layer.xiN R.Xt τ)
        (Layer.xiN R.Xt τ) 0).2).trans hξhi

/-- Grönwall bound for the phase jet `Xt` of a node recipe: with background velocity jets at most
`KU`, `‖Xt t‖ ≤ exp(2 (M+1)² (M!)² KU Tlen) ‖Xt u‖` for `t ≥ u` within `Tlen`. -/
theorem sfR_kin_s_tr_5_aux_Xt {κ : ℝ} {M : ℕ} {g : RingGeom} {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (KU Tlen u : ℝ) (hKU0 : 0 ≤ KU) (hu : u ∈ Icc B.tIn B.τ)
    (hKU : ∀ t ∈ Icc B.tIn B.τ, ∀ (q : Fin 2) (a b : ℕ), a + b ≤ M →
      |Analysis.mixedPartial a b (fun x ↦ B.U t x q) 0| ≤ KU)
    (hlen : B.τ - u ≤ Tlen) :
    ∀ t ∈ Icc u B.τ,
      ‖R.Xt t‖ ≤ Real.exp (2 * ((M : ℝ) + 1) ^ 2 * (M.factorial : ℝ) ^ 2 * KU * Tlen) *
          ‖R.Xt u‖ := by
  intro t ht
  set Kop : ℝ := 2 * ((M : ℝ) + 1) ^ 2 * (M.factorial : ℝ) ^ 2 * KU with hKop
  have hKop0 : 0 ≤ Kop := by positivity
  have hsub : Icc u B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left hu.1
  have hcont : ContinuousOn R.Xt (Icc u B.τ) :=
    fun s hs ↦ ((R.phase.solves s (hsub hs)).continuousWithinAt).mono hsub
  have hder : ∀ x ∈ Ico u B.τ,
      HasDerivWithinAt R.Xt (Analysis.truncField M M B.U x (R.Xt x)) (Ici x) x := by
    intro x hx
    have h := R.phase.solves x ⟨hu.1.trans hx.1, hx.2.le⟩
    refine h.mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left (hu.1.trans hx.1))
  have hbound : ∀ x ∈ Ico u B.τ, ‖Analysis.truncField M M B.U x (R.Xt x)‖ ≤ Kop * ‖R.Xt x‖ + 0 := by
    intro x hx
    rw [add_zero]
    exact Tower.child_Xt_bound_aux_op M B.U x KU hKU0 (hKU x ⟨hu.1.trans hx.1, hx.2.le⟩) (R.Xt x)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder le_rfl hbound t ht
  rw [gronwallBound_ε0] at hg
  refine hg.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  calc Kop * (t - u) ≤ Kop * Tlen := by cas
    _ = 2 * ((M : ℝ) + 1) ^ 2 * (M.factorial : ℝ) ^ 2 * KU * Tlen := by simp only [hKop]

/-- The diagonal map `diag(1, c)` on `R2` has norm at most `max 1 |c|`. -/
theorem sfR_kin_s_for_2_aux_diag_norm (c : ℝ) :
    ‖(EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (c • e 1)‖
      ≤ max 1 |c| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h0 : ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (c • e 1)) v 0 = v 0 := by
    simp [e]
  have h1 : ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (c • e 1)) v 1 = c * v 1 := by
    simp [e]; ring
  have hm0 : (1 : ℝ) ≤ max 1 |c| := le_max_left _ _
  have hm1 : |c| ≤ max 1 |c| := le_max_right _ _
  have hM : 0 ≤ max 1 |c| := by positivity
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq v, Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
  simp only [Real.norm_eq_abs, abs_mul]
  rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have ha := sq_nonneg (v 0); have hb := sq_nonneg (v 1)
  have e1 : |v 0| ^ 2 ≤ (max 1 |c|) ^ 2 * |v 0| ^ 2 := by
    have h1sq : (1 : ℝ) ≤ (max 1 |c|) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (|v 0|)]
  have e2 : (|c| * |v 1|) ^ 2 ≤ (max 1 |c|) ^ 2 * |v 1| ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg c) hm1 2) (sq_nonneg _)
  nlinarith

/-- The child and parent wave-vector reads of a frame are `2`-Lipschitz in the frame state. -/
theorem sfR_reads_s_tr_1_aux_reads_lip {g : RingGeom} (F : Evolution.Frame g)
    (z z' : Evolution.E F) :
    ‖Evolution.childXi F z - Evolution.childXi F z'‖ ≤ 2 * ‖z - z'‖ ∧
    ‖Evolution.parentXi F z - Evolution.parentXi F z'‖ ≤
      2 * ‖z - z'‖ := by
  have hs6 : ‖(z - z').2.2.2.2.2‖ ≤ ‖z - z'‖ :=
    (norm_snd_le _).trans ((norm_snd_le _).trans
      ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le _))))
  have hcomp : ∀ i : Fin (F.k + 1), ‖(z.2.2.2.2.2 i).1 - (z'.2.2.2.2.2 i).1‖ ≤ ‖z - z'‖ := fun i ↦
    calc ‖(z.2.2.2.2.2 i).1 - (z'.2.2.2.2.2 i).1‖ = ‖((z - z').2.2.2.2.2 i).1‖ := rfl
      _ ≤ ‖(z - z').2.2.2.2.2 i‖ := norm_fst_le _
      _ ≤ ‖(z - z').2.2.2.2.2‖ := norm_le_pi_norm _ i
      _ ≤ ‖z - z'‖ := hs6
  have hlin : ∀ i : Fin (F.k + 1), ‖Analysis.Poly.linVec (z.2.2.2.2.2 i).1 -
      Analysis.Poly.linVec (z'.2.2.2.2.2 i).1‖ ≤ 2 * ‖z - z'‖ :=
    fun i ↦ (Evolution.linVec_sub_le _ _).1.trans (by linarith [hcomp i])
  refine ⟨hlin _, ?_⟩
  unfold Evolution.parentXi
  split
  · have h1 : |z.1 - z'.1| ≤ ‖z - z'‖ := by
      calc |z.1 - z'.1| = ‖(z - z').1‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖z - z'‖ := norm_fst_le _
    have h2 : ‖frameE2 z.1 - frameE2 z'.1‖ ≤ |Real.sin z.1 - Real.sin z'.1| + |Real.cos z.1 -
        Real.cos z'.1| := by
      have hv : frameE2 z.1 - frameE2 z'.1 =
          (-(Real.sin z.1 - Real.sin z'.1)) • e 0 + (Real.cos z.1 - Real.cos z'.1) • e 1 := by
        simp only [frameE2, sub_smul, neg_smul, neg_sub]; abel
      rw [hv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      simp [e]
    have hs := Real.abs_sin_sub_sin_le z.1 z'.1
    have hc := Real.abs_cos_sub_cos_le z.1 z'.1
    linarith
  · exact hlin _

/-- Near a frame state `h`, within `r ≤ 1`, the level and the pairing of child and parent wave
vectors move by at most `2 r (B_C + B_P + 2)`. -/
theorem sfR_reads_s_tr_1_aux_level_ball {g : RingGeom} (F : Evolution.Frame g)
    (h z : Evolution.E F) {r BC BP : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hBC : 0 ≤ BC)
    (hbC : ‖Evolution.childXi F h‖ ≤ BC) (hbP : ‖Evolution.parentXi F h‖ ≤ BP) (hzr : ‖z - h‖ ≤ r) :
    |Evolution.level F z - Evolution.level F h| ≤ 2 * r * (BC + BP + 2) ∧
    |inner ℝ (Evolution.childXi F z) (Evolution.parentXi F z) -
        inner ℝ (Evolution.childXi F h) (Evolution.parentXi F h)| ≤
        2 * r * (BC + BP + 2) := by
  obtain ⟨hperp, hpn⟩ := stepFacts_suppliers_aux_perp_facts
  obtain ⟨hlc, hlp⟩ := sfR_reads_s_tr_1_aux_reads_lip F z h
  have hpz : ‖Evolution.parentXi F z‖ ≤ BP + 2 * r := by
    have := norm_sub_norm_le (Evolution.parentXi F z) (Evolution.parentXi F h); linarith
  have hmove : ‖Evolution.childXi F z - Evolution.childXi F h‖ * ‖Evolution.parentXi F z‖ +
      ‖Evolution.childXi F h‖ * ‖Evolution.parentXi F z - Evolution.parentXi F h‖ ≤
        2 * r * (BC + BP + 2) := by
    have e1 : ‖Evolution.childXi F z - Evolution.childXi F h‖ * ‖Evolution.parentXi F z‖ ≤
        (2 * r) * (BP + 2 * r) :=
      mul_le_mul (hlc.trans (by linarith)) hpz (norm_nonneg _) (by positivity)
    have e2 : ‖Evolution.childXi F h‖ * ‖Evolution.parentXi F z - Evolution.parentXi F h‖ ≤
        BC * (2 * r) :=
      mul_le_mul hbC (hlp.trans (by linarith)) (norm_nonneg _) hBC
    nlinarith [e1, e2, hr, hr1]
  refine ⟨?_, (abs_inner_sub_inner_le _ _ _ _).trans hmove⟩
  unfold Evolution.level
  refine (abs_inner_sub_inner_le _ _ _ _).trans ?_
  rw [hperp, hpn, hpn]; exact hmove

/-- If the crossing coefficient `Cof` lies in `[3/4, 7]` at a frame state `h` and the levels stay at
least `ℓ`, then at every state within a small enough `r` of `h` it lies in `[1/2, 8]`. -/
theorem sfR_reads_s_tr_1_aux_reads_core {g : RingGeom} (F : Evolution.Frame g) (h z : Evolution.E F)
    {ψ₀ ℓ r BC BP : ℝ} (hℓ : 0 < ℓ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hBC : 0 ≤ BC) (hBP : 0 ≤ BP) (hψ : 0 < ψ₀ ∧ ψ₀ ≤ 1)
    (hbC : ‖Evolution.childXi F h‖ ≤ BC) (hbP : ‖Evolution.parentXi F h‖ ≤ BP)
    (hDz : ℓ ≤ Evolution.level F z) (hDh : ℓ ≤ Evolution.level F h) (hzr : ‖z - h‖ ≤ r)
    (hC : 3 / 4 ≤ Evolution.Cof F ψ₀ h ∧ Evolution.Cof F ψ₀ h ≤ 7)
    (hδ1 : 2 * r * (BC + BP + 2) ≤ ℓ / 8) (hδ2 : BC * BP * (2 * r * (BC + BP + 2)) ≤ ℓ ^ 2 / 8) :
    1 / 2 ≤ Evolution.Cof F ψ₀ z ∧ Evolution.Cof F ψ₀ z ≤ 8 := by
  obtain ⟨hD, hN⟩ := sfR_reads_s_tr_1_aux_level_ball F h z hr hr1 hBC hbC hbP hzr
  have hδ0 : 0 ≤ 2 * r * (BC + BP + 2) := by positivity
  have hNh : |inner ℝ (Evolution.childXi F h) (Evolution.parentXi F h)| ≤ BC * BP :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hbC hbP (norm_nonneg _) hBC)
  have hq := stepFacts_suppliers_aux_quot hℓ hDz hDh hN hD hNh (by positivity) hδ1 hδ2
  unfold Evolution.Cof at hC ⊢
  rw [mul_div_assoc] at hC ⊢
  have hψq : |ψ₀ * (inner ℝ (Evolution.childXi F z)
      (Evolution.parentXi F z) / Evolution.level F z) -
      ψ₀ * (inner ℝ (Evolution.childXi F h) (Evolution.parentXi F h) / Evolution.level F h)| ≤
        1 / 4 := by
    rw [← mul_sub, abs_mul, abs_of_pos hψ.1]
    calc ψ₀ * _ ≤ 1 * (1 / 4) := mul_le_mul hψ.2 hq (abs_nonneg _) zero_le_one
      _ = 1 / 4 := one_mul _
  obtain ⟨q1, q2⟩ := abs_sub_le_iff.1 hψq
  constructor <;> linarith [hC.1, hC.2]

/-- Margin around the good region of frame states: there is `ρ > 0` such that every state whose
coordinates satisfy the half-size bounds (scalars at most `R/2`, centre and nodes within `R₀/4`,
invertible propagators, gradients bounded below by `2c`) has its closed `r`-ball inside the region
for `r ≤ ρ`. -/
theorem sfR_region_slit32_aux_margin {g : RingGeom} (F : Evolution.Frame g) {R c : ℝ}
    (r₀ : Fin (F.k + 1) → ℝ)
    (hR : 0 < R) (hc : 0 < c) (hγL : ∀ i, 0 < Evolution.γL F r₀ i) :
    ∃ ρm : ℝ, 0 < ρm ∧ ∀ γ : ℝ, (∀ i, Evolution.γL F r₀ i ≤ γ) → ∀ z₀ : Evolution.E F,
      (|z₀.1| ≤ R / 2 ∧ |z₀.2.1| ≤ R / 2 ∧ |z₀.2.2.1| ≤ R / 2 ∧ ‖z₀.2.2.2.1‖ ≤ g.R₀ / 4 ∧
        (∀ j : Fin (F.k + 2), ‖z₀.2.2.2.2.1 j‖ ≤ g.R₀ / 4) ∧
        ∀ i : Fin (F.k + 1),
          ‖(z₀.2.2.2.2.2 i).1‖ ≤ R / 2 ∧ IsUnit (z₀.2.2.2.2.2 i).2.1 ∧ ‖(z₀.2.2.2.2.2 i).2.1‖ ≤
            Evolution.γL F r₀ i / 2 ∧
          ‖Ring.inverse (z₀.2.2.2.2.2 i).2.1‖ ≤ Evolution.γL F r₀ i / 2 ∧
          IsUnit (z₀.2.2.2.2.2 i).2.2 ∧ ‖(z₀.2.2.2.2.2 i).2.2‖ ≤ R / 2 ∧
          ‖Ring.inverse (z₀.2.2.2.2.2 i).2.2‖ ≤ R / 2 ∧
          (∀ x ∈ ball (0 : R2) (r₀ i), 2 * c ≤ gradSq (Analysis.Poly.eval (z₀.2.2.2.2.2 i).1) x) ∧
          2 * c ≤ ‖Analysis.Poly.linVec (z₀.2.2.2.2.2 i).1‖) →
      ∀ r, 0 < r → r ≤ ρm → closedBall z₀ r ⊆ Evolution.Region F R γ c r₀ := by
  classical
  have hR₀ := g.R₀_pos
  choose Cp hCp0 hCp using fun i : Fin (F.k + 1) ↦
      stepFacts_suppliers_aux_pd_poly (F.P (i.val + 1)).M (r₀ i)
  set ρL : Fin (F.k + 1) → ℝ :=
    fun i ↦ min (Evolution.γL F r₀ i / 2)
      (min (1 / Evolution.γL F r₀ i) (Real.sqrt c / (5 * (Cp i + 1))))
    with hρL
  have hρL0 : ∀ i, 0 < ρL i := fun i ↦ by
    rw [hρL]
    exact lt_min (by linarith [hγL i]) (lt_min (by have := hγL i; positivity)
      (by have := hCp0 i; positivity))
  set ρm : ℝ := min (min (min (R / 2) (min (1 / R) (c / 2))) (g.R₀ / 4))
      (Finset.univ.inf' Finset.univ_nonempty ρL) with hρ
  have hρ0 : 0 < ρm := by
    rw [hρ]
    refine lt_min (lt_min (lt_min (by linarith) (lt_min (by positivity) (by linarith)))
      (by positivity)) ?_
    exact (Finset.lt_inf'_iff _).2 fun i _ ↦ hρL0 i
  refine ⟨ρm, hρ0, fun γ hγ z₀ hz₀ r hr hrρ z hz ↦ ?_⟩
  have hzr : ‖z - z₀‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hz
  have hρR : ρm ≤ R / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρR' : ρm ≤ 1 / R :=
    (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρc : ρm ≤ c / 2 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρN : ρm ≤ g.R₀ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hρi : ∀ i, ρm ≤ ρL i :=
    fun i ↦ (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
  obtain ⟨h1, h2, h3, h4, h5, hl⟩ := hz₀
  have hc1 : |z.1 - z₀.1| ≤ ‖z - z₀‖ := by
    calc |z.1 - z₀.1| = ‖(z - z₀).1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖z - z₀‖ := norm_fst_le _
  have hs2 : ‖(z - z₀).2‖ ≤ ‖z - z₀‖ := norm_snd_le _
  have hs3 : ‖(z - z₀).2.2‖ ≤ ‖z - z₀‖ := (norm_snd_le _).trans hs2
  have hs4 : ‖(z - z₀).2.2.2‖ ≤ ‖z - z₀‖ := (norm_snd_le _).trans hs3
  have hs5 : ‖(z - z₀).2.2.2.2‖ ≤ ‖z - z₀‖ := (norm_snd_le _).trans hs4
  have hs6 : ‖(z - z₀).2.2.2.2.2‖ ≤ ‖z - z₀‖ := (norm_snd_le _).trans hs5
  have hc2 : |z.2.1 - z₀.2.1| ≤ ‖z - z₀‖ := by
    calc |z.2.1 - z₀.2.1| = ‖(z - z₀).2.1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(z - z₀).2‖ := norm_fst_le _
      _ ≤ ‖z - z₀‖ := hs2
  have hc3 : |z.2.2.1 - z₀.2.2.1| ≤ ‖z - z₀‖ := by
    calc |z.2.2.1 - z₀.2.2.1| = ‖(z - z₀).2.2.1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(z - z₀).2.2‖ := norm_fst_le _
      _ ≤ ‖z - z₀‖ := hs3
  have hc4 : ‖z.2.2.2.1 - z₀.2.2.2.1‖ ≤ ‖z - z₀‖ := by
    calc ‖z.2.2.2.1 - z₀.2.2.2.1‖ = ‖(z - z₀).2.2.2.1‖ := rfl
      _ ≤ ‖(z - z₀).2.2.2‖ := norm_fst_le _
      _ ≤ ‖z - z₀‖ := hs4
  have hc5 : ∀ j, ‖z.2.2.2.2.1 j - z₀.2.2.2.2.1 j‖ ≤ ‖z - z₀‖ := fun j ↦ by
    calc ‖z.2.2.2.2.1 j - z₀.2.2.2.2.1 j‖ = ‖(z - z₀).2.2.2.2.1 j‖ := rfl
      _ ≤ ‖(z - z₀).2.2.2.2.1‖ := norm_le_pi_norm _ j
      _ ≤ ‖(z - z₀).2.2.2.2‖ := norm_fst_le _
      _ ≤ ‖z - z₀‖ := hs5
  refine ⟨?_, ?_, ?_, ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · have := abs_sub_abs_le_abs_sub z.1 z₀.1; linarith
  · have := abs_sub_abs_le_abs_sub z.2.1 z₀.2.1; linarith
  · have := abs_sub_abs_le_abs_sub z.2.2.1 z₀.2.2.1; linarith
  · change ‖z.2.2.2.1‖ ≤ g.R₀ / 2
    have := norm_sub_norm_le z.2.2.2.1 z₀.2.2.2.1; linarith [hrρ.trans hρN]
  · change ‖z.2.2.2.2.1 j‖ ≤ g.R₀ / 2
    have := norm_sub_norm_le (z.2.2.2.2.1 j) (z₀.2.2.2.2.1 j); linarith [hrρ.trans hρN, hc5 j, h5 j]
  obtain ⟨hX, hYu, hY, hYi, hYRu, hYR, hYRi, hgrad, hlin⟩ := hl i
  have hri : r ≤ ρL i := hrρ.trans (hρi i)
  have hr1 : r ≤ Evolution.γL F r₀ i / 2 := hri.trans (min_le_left _ _)
  have hr2 : r ≤ 1 / Evolution.γL F r₀ i := hri.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : r ≤ Real.sqrt c / (5 * (Cp i + 1)) :=
    hri.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdX : ‖(z.2.2.2.2.2 i).1 - (z₀.2.2.2.2.2 i).1‖ ≤ r := by
    calc ‖(z.2.2.2.2.2 i).1 - (z₀.2.2.2.2.2 i).1‖ = ‖((z - z₀).2.2.2.2.2 i).1‖ := rfl
      _ ≤ ‖(z - z₀).2.2.2.2.2 i‖ := norm_fst_le _
      _ ≤ ‖(z - z₀).2.2.2.2.2‖ := norm_le_pi_norm _ i
      _ ≤ ‖z - z₀‖ := hs6
      _ ≤ r := hzr
  have hdY : ‖(z.2.2.2.2.2 i).2.1 - (z₀.2.2.2.2.2 i).2.1‖ ≤ r := by
    calc ‖(z.2.2.2.2.2 i).2.1 - (z₀.2.2.2.2.2 i).2.1‖ = ‖((z - z₀).2.2.2.2.2 i).2.1‖ := rfl
      _ ≤ ‖((z - z₀).2.2.2.2.2 i).2‖ := norm_fst_le _
      _ ≤ ‖(z - z₀).2.2.2.2.2 i‖ := norm_snd_le _
      _ ≤ ‖(z - z₀).2.2.2.2.2‖ := norm_le_pi_norm _ i
      _ ≤ ‖z - z₀‖ := hs6
      _ ≤ r := hzr
  have hdYR : ‖(z.2.2.2.2.2 i).2.2 - (z₀.2.2.2.2.2 i).2.2‖ ≤ r := by
    calc ‖(z.2.2.2.2.2 i).2.2 - (z₀.2.2.2.2.2 i).2.2‖ = ‖((z - z₀).2.2.2.2.2 i).2.2‖ := rfl
      _ ≤ ‖((z - z₀).2.2.2.2.2 i).2‖ := norm_snd_le _
      _ ≤ ‖(z - z₀).2.2.2.2.2 i‖ := norm_snd_le _
      _ ≤ ‖(z - z₀).2.2.2.2.2‖ := norm_le_pi_norm _ i
      _ ≤ ‖z - z₀‖ := hs6
      _ ≤ r := hzr
  have hγi := hγL i
  obtain ⟨hYu', hYi'⟩ := Evolution.inverse_of_near (z₀.2.2.2.2.2 i).2.1 (z.2.2.2.2.2 i).2.1
      (Evolution.γL F r₀ i / 2) (by linarith) hYu hYi
    (hdY.trans
      (by rw [show 1 / (2 * (Evolution.γL F r₀ i / 2)) =
           1 / Evolution.γL F r₀ i by ring]; exact hr2))
  obtain ⟨hYRu', hYRi'⟩ := Evolution.inverse_of_near (z₀.2.2.2.2.2 i).2.2
      (z.2.2.2.2.2 i).2.2 (R / 2)
      (by linarith) hYRu hYRi
    (hdYR.trans (by rw [show 1 / (2 * (R / 2)) = 1 / R by ring]; exact hrρ.trans hρR'))
  have hnX : ‖(z.2.2.2.2.2 i).1‖ ≤ R := by
    have := norm_sub_norm_le (z.2.2.2.2.2 i).1 (z₀.2.2.2.2.2 i).1; linarith [hrρ.trans hρR]
  have hnY : ‖(z.2.2.2.2.2 i).2.1‖ ≤ Evolution.γL F r₀ i := by
    have := norm_sub_norm_le (z.2.2.2.2.2 i).2.1 (z₀.2.2.2.2.2 i).2.1; linarith
  have hnYR : ‖(z.2.2.2.2.2 i).2.2‖ ≤ R := by
    have := norm_sub_norm_le (z.2.2.2.2.2 i).2.2 (z₀.2.2.2.2.2 i).2.2; linarith [hrρ.trans hρR]
  refine ⟨hnX, hYu', hnY.trans (hγ i),
      (by linarith [hYi', hγ i] : ‖Ring.inverse (z.2.2.2.2.2 i).2.1‖ ≤ γ), hYRu', hnYR,
    by linarith [hYRi'], fun x hx ↦ ?_, ?_, hnY, by linarith [hYi']⟩
  · refine stepFacts_suppliers_aux_grad_pert (hCp i) _ _ x hx hc (hgrad x hx) ?_
    calc 5 * (Cp i + 1) * ‖(z.2.2.2.2.2 i).1 - (z₀.2.2.2.2.2 i).1‖ ≤ 5 * (Cp i + 1) * r :=
          mul_le_mul_of_nonneg_left hdX (by have := hCp0 i; positivity)
      _ ≤ Real.sqrt c := by rwa [le_div_iff₀ (by have := hCp0 i; positivity), mul_comm] at hr3
  · have := (Evolution.linVec_sub_le (z.2.2.2.2.2 i).1 (z₀.2.2.2.2.2 i).1).1
    have h2 := norm_sub_norm_le (Analysis.Poly.linVec (z₀.2.2.2.2.2 i).1)
        (Analysis.Poly.linVec (z.2.2.2.2.2 i).1)
    rw [norm_sub_rev] at h2
    linarith [hrρ.trans hρc]

/-- On a ball of radius `ρ`, the partial derivatives of a polynomial `G` of degree `M` differ from
their values at 0 by at most `2 C ‖G‖ ‖x‖`, for one constant `C`. -/
theorem sfR_kin_s_for_2_aux_grad_ball (M : ℕ) (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Analysis.Poly M) (j : Fin 2), ∀ x ∈ ball (0 : R2) ρ,
      |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * C * ‖G‖ * ‖x‖ := by
  obtain ⟨C, hC0, hC⟩ := Evolution.cnormOn_polyEval_le M 2 ρ
  refine ⟨C, hC0, fun G j x hx ↦ ?_⟩
  have hsm : ContDiff ℝ ∞ (Analysis.Poly.eval G) := Analysis.D3_2_equiv_aux2 G
  set f : R2 → ℝ := pd j (Analysis.Poly.eval G)
  have hfs : ContDiff ℝ ∞ f := by
    have := ContDiffOn.partialDeriv (k := ∞) hsm.contDiffOn j isOpen_univ le_rfl
    exact contDiffOn_univ.1 this
  have h2 : ∀ (i : Fin 2), ∀ y ∈ ball (0 : R2) ρ, |pd i f y| ≤ C * ‖G‖ := by
    intro i y hy
    have h := Evolution.abs_iterPartial_le_of_cnormOn (by positivity) (hC G) [i, j] (by simp) y hy
    have hpd : pd i f y = iteratedPartialDeriv [i, j] (Analysis.Poly.eval G) y := rfl
    rw [hpd]; exact h
  have hder : ∀ y ∈ ball (0 : R2) ρ, ‖fderiv ℝ f y‖ ≤ 2 * C * ‖G‖ := by
    intro y hy
    have hn : ‖fderiv ℝ f y‖ ≤ |pd 0 f y| + |pd 1 f y| :=
      (fderiv ℝ f y).norm_le_sum_norm_apply_single.trans_eq (Fin.sum_univ_two _)
    linarith [h2 0 y hy, h2 1 y hy]
  have hρ0 : (0 : R2) ∈ ball (0 : R2) ρ := by
    refine mem_ball_self ?_
    have := mem_ball.1 hx; rw [dist_zero_right] at this; linarith [norm_nonneg x]
  have hmv := (convex_ball (0 : R2) ρ).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hfs.differentiable (by simp)).differentiableAt) hder hρ0 hx
  rw [sub_zero] at hmv
  rw [← Real.norm_eq_abs]; exact hmv

/-- The partial derivatives at 0 of a polynomial of degree at least 1 are its linear
coefficients. -/
private theorem sfR_kin_s_for_2_aux_pd_zero {M : ℕ} (hM : 1 ≤ M) (G : Analysis.Poly M) (j : Fin 2) :
    pd j (Analysis.Poly.eval G) 0 = Analysis.Poly.linVec G j := by
  have hJ := Analysis.D3_1_jet_eval M G
  fin_cases j
  · have h10 : Analysis.mixedPartial 1 0 (Analysis.Poly.eval G) 0 = G.coeff 1 0 := by
      have := congrFun hJ ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by change 1 + 0 ≤ M; omega⟩
      simp only [Analysis.jet] at this
      rw [Analysis.Poly.coeff, dite_eq_left (by omega : 1 + 0 ≤ M)]
      exact this
    change pd 0 (Analysis.Poly.eval G) 0 = Analysis.Poly.linVec G 0
    have : pd 0 (Analysis.Poly.eval G) 0 = Analysis.mixedPartial 1 0 (Analysis.Poly.eval G) 0 := rfl
    rw [this, h10]; simp [Analysis.Poly.linVec]
  · have h01 : Analysis.mixedPartial 0 1 (Analysis.Poly.eval G) 0 = G.coeff 0 1 := by
      have := congrFun hJ ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change 0 + 1 ≤ M; omega⟩
      simp only [Analysis.jet] at this
      rw [Analysis.Poly.coeff, dite_eq_left (by omega : 0 + 1 ≤ M)]
      exact this
    change pd 1 (Analysis.Poly.eval G) 0 = Analysis.Poly.linVec G 1
    have : pd 1 (Analysis.Poly.eval G) 0 = Analysis.mixedPartial 0 1 (Analysis.Poly.eval G) 0 := rfl
    rw [this, h01]; simp [Analysis.Poly.linVec]

/-- A polynomial with `‖G‖ ≤ K_X` and linear part of length at least `2^(-1/2)` has `|∇G|² ≥ 1/8` on
a small ball around 0. -/
theorem sfR_kin_s_for_2_aux_gradSq_ball {M : ℕ} (hM : 1 ≤ M) {C KX ρ ρ₁ : ℝ}
    (hC0 : 0 ≤ C) (hKX : 0 ≤ KX)
    (hC : ∀ (G : Analysis.Poly M) (j : Fin 2), ∀ x ∈ ball (0 : R2) ρ,
      |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * C * ‖G‖ * ‖x‖)
    (hρ₁ : ρ₁ ≤ ρ) (hsmall : KX * (2 * C * KX * ρ₁) ≤ 1 / 32) (G : Analysis.Poly M) (hG : ‖G‖ ≤ KX)
    (hlin : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec G‖) :
    ∀ x ∈ ball (0 : R2) ρ₁, 1 / 8 ≤ gradSq (Analysis.Poly.eval G) x := by
  intro x hx
  have hxρ : x ∈ ball (0 : R2) ρ := ball_subset_ball hρ₁ hx
  have hxn : ‖x‖ ≤ ρ₁ := by rw [mem_ball, dist_zero_right] at hx; exact hx.le
  set δ : ℝ := 2 * C * KX * ρ₁
  have hδ0 : 0 ≤ δ := by
    have : 0 ≤ ρ₁ := (norm_nonneg x).trans hxn
    positivity
  have hd : ∀ j : Fin 2, |pd j (Analysis.Poly.eval G) x - Analysis.Poly.linVec G j| ≤ δ := by
    intro j
    rw [← sfR_kin_s_for_2_aux_pd_zero hM G j]
    refine (hC G j x hxρ).trans ?_
    calc 2 * C * ‖G‖ * ‖x‖ ≤ 2 * C * KX * ρ₁ := by gcongr
      _ = δ := rfl
  have hsq : (1 : ℝ) / 2 ≤ ‖Analysis.Poly.linVec G‖ ^ 2 := by
    have h2 : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by cas
    rw [← h2]; exact pow_le_pow_left₀ (by positivity) hlin 2
  have hn2 : ‖Analysis.Poly.linVec G‖ ^ 2 = Analysis.Poly.linVec G 0 ^ 2 +
      Analysis.Poly.linVec G 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
  have hlinle : ‖Analysis.Poly.linVec G‖ ≤ 2 * KX := by
    have h := (Evolution.linVec_sub_le G 0).1
    have hz : Analysis.Poly.linVec (0 : Analysis.Poly M) = 0 := by
      ext i; fin_cases i <;> simp [Analysis.Poly.linVec, Analysis.Poly.coeff]
    rw [hz, sub_zero, sub_zero] at h
    exact h.trans (by linarith)
  have hl : ∀ j : Fin 2, |Analysis.Poly.linVec G j| ≤ 2 * KX := fun j ↦ by
    have := PiLp.norm_apply_le (Analysis.Poly.linVec G) j
    rw [Real.norm_eq_abs] at this
    exact this.trans hlinle
  have key : ∀ (a l : ℝ), |a - l| ≤ δ → |l| ≤ 2 * KX → l ^ 2 - 2 * (2 * KX) * δ ≤ a ^ 2 := by
    intro a l had hlK
    have h2 : -(|l| * δ) ≤ l * (a - l) := by
      have := neg_abs_le (l * (a - l))
      rw [abs_mul] at this
      nlinarith [abs_nonneg l, abs_nonneg (a - l)]
    nlinarith [sq_nonneg (a - l)]
  have k0 := key _ _ (hd 0) (hl 0)
  have k1 := key _ _ (hd 1) (hl 1)
  simp only [gradSq]
  nlinarith [hsmall]

end
end EulerBlowup.Ring.Tower
