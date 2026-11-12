/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Elementary
import BoussinesqBlowup.Original.ReducedSystem.Dressed.Parking

public import BoussinesqBlowup.Original.Num.OverTilt
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Very short humps in the undressed window

For hump lengths `D ≤ 0.0005` the over-tilt certificates are not needed: the Prüfer angle barely
moves, so it stays positive (`shooting_pos_smallD`) and so does `Θ` (`theta_pos_smallD`). The
crossing ranges `Φ ≤ 3/2` and `r ∈ [0.2924, 0.32]` are all that is used.
-/

public section

noncomputable section
open Real Set Filter Topology

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- For `D ≤ 0.0005` and a crossing state with `C = ψ₀ / tan ψ₀`, `Φ ≤ 3/2` and
`r ∈ [0.2924, 0.32]`, the Prüfer angle at the end of the window is positive. -/
theorem shooting_pos_smallD {ψ₀ sv D : ℝ} {xv : St} {y : ℝ → St} {ϑ : ℝ → ℝ} (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 100)
    (hC : xv.C = ψ₀ / tan ψ₀) (hΦ : 0 ≤ xv.Φ) (hΦ' : xv.Φ ≤ 3 / 2) (hΘ : 0 < xv.Θ) (hV : 0 < xv.V)
    (hrv : (0.2924 : ℝ) ≤ xv.V / xv.Θ) (hrv' : xv.V / xv.Θ ≤ 0.32) (hD : D ∈ Ioc (0 : ℝ) 0.0005)
    (hy : IsFlatOverTiltTrajectory ψ₀ (coastSigma ψ₀ xv) D sv Dressing.trivial xv y)
    (hϑ : IsFlatPruferAngle ψ₀ (coastSigma ψ₀ xv) D sv Dressing.trivial y ϑ) : 0 < ϑ (sv + D) := by
  obtain ⟨htan0, hT1, hT2⟩ := flat_E1g_smallD_tau_aux hψ hψ'
  have hTpos : 0 < tan ψ₀ / ψ₀ := by linarith
  have hCv_eq : ψ₀ / tan ψ₀ = 1 / (tan ψ₀ / ψ₀) := by
    field_simp
  have hCv9 : 9 / 10 ≤ ψ₀ / tan ψ₀ := by
    rw [hCv_eq, le_div_iff₀ hTpos]
    linarith
  have hCvpos : 0 < ψ₀ / tan ψ₀ := by linarith
  have hσ0 : 0 ≤ coastSigma ψ₀ xv := by
    unfold coastSigma
    rw [mul_div_assoc]
    exact mul_nonneg hΦ hTpos.le
  have hσle : coastSigma ψ₀ xv ≤ 3 / 2 * (10 / 9) := by
    unfold coastSigma
    rw [mul_div_assoc]
    exact mul_le_mul hΦ' hT2 hTpos.le (by norm_num)
  have hgval : FlatShootingValue ψ₀ (coastSigma ψ₀ xv) sv Dressing.trivial xv D (ϑ (sv + D)) :=
    ⟨y, ϑ, hy, hϑ, rfl⟩
  have hsmall := flat_E1g_smallD ψ₀ sv xv hψ hψ' hC hΦ hΦ' hΘ hV
  dsimp only at hsmall
  have hrv0 : 0 ≤ xv.V / xv.Θ := by linarith
  have hatan : 0.2924 - 0.32 ^ 3 / 3 ≤ arctan (xv.V / xv.Θ) := by
    have h1 := BoussinesqBlowup.self_sub_cube_le_arctan hrv0
    have h2 : (xv.V / xv.Θ) ^ 3 ≤ 0.32 ^ 3 := by
      have := hrv'
      nlinarith [mul_nonneg hrv0 hrv0, mul_nonneg hrv0 (mul_nonneg hrv0 hrv0)]
    linarith
  have hlbpos : ∀ D' ∈ Ioc (0 : ℝ) D, 0 < arctan (xv.V / xv.Θ)
      - tan ψ₀ / ψ₀ * (xv.Φ + 2 * D' / (ψ₀ / tan ψ₀)) * D' ^ 2 / 2
      - D' * (4 * coastSigma ψ₀ xv * D' / 27 + (xv.V / xv.Θ) ^ 2 / (ψ₀ / tan ψ₀) ^ 2) := by
    intro D' hD'
    have hD'0 : 0 ≤ D' := hD'.1.le
    have hD'1 : D' ≤ 0.0005 := hD'.2.trans hD.2
    have h1 : 2 * D' / (ψ₀ / tan ψ₀) ≤ 1 / 900 := by
      rw [div_le_iff₀ hCvpos]
      linarith
    have h1' : 0 ≤ 2 * D' / (ψ₀ / tan ψ₀) := div_nonneg (by linarith) hCvpos.le
    have h2 : D' ^ 2 ≤ 0.0005 ^ 2 := by nlinarith
    have hA : tan ψ₀ / ψ₀ * (xv.Φ + 2 * D' / (ψ₀ / tan ψ₀)) * D' ^ 2 / 2
        ≤ 10 / 9 * (3 / 2 + 1 / 900) * 0.0005 ^ 2 / 2 := by
      have h := mul_le_mul (mul_le_mul hT2 (add_le_add hΦ' h1) (add_nonneg hΦ h1') (by norm_num))
        h2 (sq_nonneg D') (by positivity)
      linarith
    have h3 : (xv.V / xv.Θ) ^ 2 / (ψ₀ / tan ψ₀) ^ 2 ≤ 0.13 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hrv', hrv0, hCv9]
    have h3' : 0 ≤ (xv.V / xv.Θ) ^ 2 / (ψ₀ / tan ψ₀) ^ 2 := by positivity
    have h4 : 4 * coastSigma ψ₀ xv * D' / 27 ≤ 4 * (3 / 2 * (10 / 9)) * 0.0005 / 27 := by
      have := mul_le_mul hσle hD'1 hD'0 (by norm_num)
      linarith
    have h4' : 0 ≤ 4 * coastSigma ψ₀ xv * D' / 27 := by positivity
    have hB : D' * (4 * coastSigma ψ₀ xv * D' / 27 + (xv.V / xv.Θ) ^ 2 / (ψ₀ / tan ψ₀) ^ 2)
        ≤ 0.0005 * (4 * (3 / 2 * (10 / 9)) * 0.0005 / 27 + 0.13) := by
      exact mul_le_mul hD'1 (add_le_add h4 h3) (add_nonneg h4' h3') (by norm_num)
    norm_num at hatan hA hB ⊢
    linarith
  have hlbD := hsmall D ⟨hD.1, by linarith [hD.2]⟩ hlbpos (ϑ (sv + D)) hgval
  exact lt_of_lt_of_le (hlbpos D ⟨hD.1, le_rfl⟩) hlbD

/-- For `D ≤ 0.0005` and the same crossing state, `Θ` stays positive along every over-tilt
trajectory of the window. -/
theorem theta_pos_smallD {ψ₀ σv sv D : ℝ} {xv : St} (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100)
    (hC : xv.C = ψ₀ / tan ψ₀) (hΦ : 0 ≤ xv.Φ) (hΦ' : xv.Φ ≤ 3 / 2) (hΘ : 0 < xv.Θ) (hV : 0 < xv.V)
    (hσ : σv = coastSigma ψ₀ xv) (hrv : (0.2924 : ℝ) ≤ xv.V / xv.Θ) (hrv' : xv.V / xv.Θ ≤ 0.32)
    (hD : D ∈ Ioc (0 : ℝ) 0.0005) :
    ∀ y, IsFlatOverTiltTrajectory ψ₀ σv D sv Dressing.trivial xv y → ∀ s ∈ Icc sv (sv + D),
      0 < (y s).Θ := by
  intro y hy s hs
  subst hσ
  have hψ2 : ψ₀ ≤ 1 / 2 := by linarith
  obtain ⟨htan0, hT1, _⟩ := flat_E1g_smallD_tau_aux hψ hψ'
  have hTpos : 0 < tan ψ₀ / ψ₀ := by linarith
  have hCvpos : 0 < ψ₀ / tan ψ₀ := div_pos hψ htan0
  have hτ : ψ₀ / tan ψ₀ * (tan ψ₀ / ψ₀) = 1 := by
    field_simp
  have hσ0 : 0 ≤ coastSigma ψ₀ xv := by
    unfold coastSigma
    rw [mul_div_assoc]
    exact mul_nonneg hΦ hTpos.le
  obtain ⟨⟨ϑ, hϑ⟩, -, hpolar⟩ := flat_parking_exists_angle_aux hψ hψ2 hCvpos hσ0 hD.1 hC hΦ hΘ hy
  obtain ⟨hy0, hyc, -⟩ := id hy
  obtain ⟨hϑ0, -, -⟩ := id hϑ
  have hsvD : sv ≤ sv + D := by linarith [hD.1]
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv (sv + D)) :=
    (continuous_apply 0).comp_continuousOn hyc
  obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hsvD) hCc
  have hfac : 0 ≤ 1 + 4 * coastSigma ψ₀ xv * D / 27 := by
    have := hD.1
    positivity
  have hK : ∀ t ∈ Icc sv (sv + D),
      (y t).C * (tan ψ₀ / ψ₀) * (1 + 4 * coastSigma ψ₀ xv * D / 27) - 1 ≤
      (y s₀).C * (tan ψ₀ / ψ₀) * (1 + 4 * coastSigma ψ₀ xv * D / 27) - 1 := by
    intro t ht
    have h1 : (y t).C ≤ (y s₀).C := hmax ht
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hTpos.le) hfac
    linarith
  obtain ⟨hanti, -, -⟩ := flat_parking_exists_angle_props_aux hψ hψ2 hCvpos hτ hσ0
      hD.1 hC hΦ hy hϑ hK
  have hgpos : 0 < ϑ (sv + D) := shooting_pos_smallD hψ hψ' hC hΦ hΦ' hΘ hV hrv hrv' hD hy hϑ
  have heI : sv + D ∈ Icc sv (sv + D) := right_mem_Icc.2 hsvD
  have hsvI : sv ∈ Icc sv (sv + D) := left_mem_Icc.2 hsvD
  have h1 : ϑ (sv + D) ≤ ϑ s := hanti hs heI hs.2
  have h2 : ϑ s ≤ ϑ sv := hanti hsvI hs hs.1
  have hϑsv : ϑ sv = arctan (xv.V / xv.Θ) := by rw [hϑ0, hy0]
  have h3 : ϑ sv < π / 2 := by
    rw [hϑsv]
    exact Real.arctan_lt_pi_div_two _
  have hcos : 0 < cos (ϑ s) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  obtain ⟨hΘeq, -, hR⟩ := hpolar ϑ hϑ s hs
  rw [hΘeq]
  exact mul_pos hR hcos

end BoussinesqBlowup.Num
