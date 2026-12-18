/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Elementary
import BoussinesqBlowup.Kit.ODE
import BoussinesqBlowup.ReducedSystem.Prufer

public import BoussinesqBlowup.Num.OverTilt
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Short humps in the dressed window

Short humps of a dressed stage, with hump lengths `D ≤ 0.27`, which is where the dressed
certificate covers start. `dressed_angle` gives a Prüfer angle that decreases,
`dressed_angle_barrier` bounds how fast it can fall, and `theta_pos_smallD_dressed` and
`slope_pos_smallD_dressed` conclude that `Θ` and the landing slope stay positive for short humps.
-/

public section

noncomputable section
open Real Set Filter Topology

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- For a dressed over-tilt trajectory with small perturbations, a crossing state with
`C = ψ₀ / tan ψ₀`, `Φ ≥ 1`, `Θ > 0` and `σ ≥ 0`: a Prüfer angle exists, `C` and `Φ` do not drop
below their crossing values, and every Prüfer angle decreases and gives `Θ`, `V` in polar form with
positive radius. -/
theorem dressed_angle {ψ₀ σv D sv : ℝ} {d : Dressing} {xv : St} {y : ℝ → St} (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 100)
    (hd : d.IsC1) (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002) (hσ : 0 ≤ σv) (hD : 0 < D)
    (hC : xv.C = ψ₀ / tan ψ₀) (hΦ : 1 ≤ xv.Φ) (hΘ : 0 < xv.Θ)
    (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y) :
    (∃ ϑ, IsFlatPruferAngle ψ₀ σv D sv d y ϑ) ∧
    (∀ s ∈ Icc sv (sv + D), xv.C ≤ (y s).C ∧ xv.Φ ≤ (y s).Φ) ∧
    (∀ ϑ, IsFlatPruferAngle ψ₀ σv D sv d y ϑ →
      AntitoneOn ϑ (Icc sv (sv + D)) ∧
      ∀ s ∈ Icc sv (sv + D),
        (y s).Θ = Real.sqrt ((y s).Θ ^ 2 + (y s).V ^ 2) * cos (ϑ s) ∧
        (y s).V = Real.sqrt ((y s).Θ ^ 2 + (y s).V ^ 2) * sin (ϑ s) ∧
        0 < Real.sqrt ((y s).Θ ^ 2 + (y s).V ^ 2)) := by
  have hψ2 : ψ₀ ≤ 1 / 2 := by linarith
  obtain ⟨htan0, hT1, _⟩ := flat_E1g_smallD_tau_aux hψ hψ'
  have hTpos : 0 < tan ψ₀ / ψ₀ := by linarith
  have hCvpos : 0 < ψ₀ / tan ψ₀ := div_pos hψ htan0
  have hτ : ψ₀ / tan ψ₀ * (tan ψ₀ / ψ₀) = 1 := by
    field_simp
  have hCv1 : ψ₀ / tan ψ₀ ≤ 1 := by
    have e : ψ₀ / tan ψ₀ = 1 / (tan ψ₀ / ψ₀) := by field_simp
    rw [e, div_le_iff₀ hTpos]
    linarith
  have hxC0 : 0 < xv.C := by rw [hC]; exact hCvpos
  have hxC1 : xv.C ≤ 1 := by rw [hC]; exact hCv1
  have hmon := flatOverTilt_C_Phi_monotone ψ₀ σv D sv hψ hψ2 hσ d heps hΛ hη xv hxC0 hxC1 hΦ y hy
  obtain ⟨hy0, hyc, hyd⟩ := id hy
  obtain ⟨-, hε₂c1, hε₃c1, -, -⟩ := id hd
  have hsvD : sv ≤ sv + D := by linarith
  set A : ℝ → ℝ := fun s ↦ (1 + d.ε₂ s) * pruferAlpha ψ₀ (y s).C with hA_def
  set G : ℝ → ℝ := fun s ↦ (1 + d.ε₃ s) *
    flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C) (y s).C with hG_def
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv (sv + D)) :=
    (continuous_apply 0).comp_continuousOn hyc
  have hΘc : ContinuousOn (fun s ↦ (y s).Θ) (Icc sv (sv + D)) :=
    (continuous_apply 2).comp_continuousOn hyc
  have hVc : ContinuousOn (fun s ↦ (y s).V) (Icc sv (sv + D)) :=
    (continuous_apply 3).comp_continuousOn hyc
  have hβc : ContinuousOn (fun s ↦ flatBeta ψ₀ σv D (s - sv) (y s).C) (Icc sv (sv + D)) := by
    have e : (fun s ↦ flatBeta ψ₀ σv D (s - sv) (y s).C) = fun s ↦
        ((y s).C * tan ψ₀ / ψ₀) * (1 - flatStep ((s - sv) / u0))
        + (1 + flatHump σv D (s - sv)) * flatStep ((s - sv) / u0) := by
      funext s; unfold flatBeta; ring
    rw [e]
    have hH : Continuous flatStep := flatStep_contDiff.continuous
    have h2 : Continuous fun s : ℝ ↦ (1 + flatHump σv D (s - sv)) * flatStep ((s - sv) / u0) := by
      unfold flatHump bProfile; fun_prop
    exact (((hCc.mul continuousOn_const).div_const _).mul (by fun_prop)).add h2.continuousOn
  have hdenc : ContinuousOn (fun s ↦ otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C - 1) (y s).C)
      (Icc sv (sv + D)) := by
    unfold otDen
    exact ((hCc.pow 2).add (continuousOn_const.mul
      ((continuousOn_const.add (hβc.sub continuousOn_const)).pow 2))).sqrt
  have hCpos : ∀ s ∈ Icc sv (sv + D), 0 < (y s).C := fun s hs ↦ lt_of_lt_of_le hxC0 (hmon s hs).1
  have hden0 : ∀ s ∈ Icc sv (sv + D),
      otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C - 1) (y s).C ≠ 0 := by
    intro s hs
    have hCs := hCpos s hs
    exact (lt_of_lt_of_le (by rw [abs_of_pos hCs]; exact hCs)
      (flatOverTiltField_lipschitz_absC_aux ψ₀ _ (y s).C)).ne'
  have hε₂c : ContinuousOn (fun s ↦ 1 + d.ε₂ s) (Icc sv (sv + D)) :=
    (continuous_const.add hε₂c1.continuous).continuousOn
  have hε₃c : ContinuousOn (fun s ↦ 1 + d.ε₃ s) (Icc sv (sv + D)) :=
    (continuous_const.add hε₃c1.continuous).continuousOn
  have hAc : ContinuousOn A (Icc sv (sv + D)) := by
    simp only [hA_def]
    unfold pruferAlpha feedDen
    exact hε₂c.mul (continuousOn_const.div (continuousOn_const.add (hCc.pow 2))
      (fun s _ ↦ (add_pos_of_pos_of_nonneg (pow_pos hψ 2) (sq_nonneg _)).ne'))
  have hGc : ContinuousOn G (Icc sv (sv + D)) := by
    simp only [hG_def]
    unfold flatPruferGamma
    exact hε₃c.mul ((hCc.mul (hβc.sub continuousOn_const)).div hdenc hden0)
  have hΘd : ∀ s ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).Θ) (A s * (y s).V) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hyd s hs)) 2
    refine (by simpa [flatOverTiltField, St.Θ] using this : HasDerivAt (fun s ↦ (y s).Θ)
      ((1 + d.ε₂ s) * ((y s).V / feedDen ψ₀ (y s).C)) s).congr_deriv ?_
    simp only [hA_def, pruferAlpha]; ring
  have hVd : ∀ s ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).V) (-(G s * (y s).Θ)) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hyd s hs)) 3
    refine (by simpa [flatOverTiltField, St.V] using this : HasDerivAt (fun s ↦ (y s).V)
      ((1 + d.ε₃ s) * ((y s).C * (1 - flatBeta ψ₀ σv D (s - sv) (y s).C) /
        otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C - 1) (y s).C * (y s).Θ)) s).congr_deriv ?_
    simp only [hG_def, flatPruferGamma]; ring
  have hiff : ∀ ϑ, IsFlatPruferAngle ψ₀ σv D sv d y ϑ ↔
      IsPruferAngleAbs sv (sv + D) A G (arctan ((y sv).V / (y sv).Θ)) ϑ := by
    intro ϑ
    simp only [IsFlatPruferAngle, IsPruferAngleAbs, hA_def, hG_def]
  have hP : PruferSystem sv (sv + D) A G (fun s ↦ (y s).Θ) (fun s ↦ (y s).V) :=
    { α_cont := hAc
      γ_cont := hGc
      x_cont := hΘc
      y_cont := hVc
      x_deriv := hΘd
      y_deriv := hVd }
  have hΘsv : 0 < (y sv).Θ := by rw [hy0]; exact hΘ
  have hA0 : ∀ s ∈ Ioo sv (sv + D), 0 ≤ A s := by
    intro s _
    have h1 : 0 ≤ 1 + d.ε₂ s := by have := (abs_le.1 (heps s).2.1).1; linarith
    have h2 : 0 ≤ pruferAlpha ψ₀ (y s).C := by unfold pruferAlpha feedDen; positivity
    exact mul_nonneg h1 h2
  have hG0 : ∀ s ∈ Ioo sv (sv + D), 0 ≤ G s := by
    intro s hs
    have hsI : s ∈ Icc sv (sv + D) := ⟨hs.1.le, hs.2.le⟩
    have h1 : 0 ≤ 1 + d.ε₃ s := by have := (abs_le.1 (heps s).2.2).1; linarith
    have hCv : ψ₀ / tan ψ₀ ≤ (y s).C := by rw [← hC]; exact (hmon s hsI).1
    have hβ1 := (flat_E1g_smallD_beta_aux (ψ₀ := ψ₀) (σv := σv) (D := D)
        (u := s - sv) (C := (y s).C)
      hτ hTpos.le hσ hD hCv).1
    have h2 : 0 ≤ flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C) (y s).C := by
      unfold flatPruferGamma
      exact div_nonneg (mul_nonneg (hCpos s hsI).le (by linarith))
          (by unfold otDen; exact Real.sqrt_nonneg _)
    exact mul_nonneg h1 h2
  refine ⟨?_, hmon, ?_⟩
  · obtain ⟨ϑ, hϑ⟩ := prufer_exists hsvD hAc hGc (arctan ((y sv).V / (y sv).Θ))
    exact ⟨ϑ, (hiff ϑ).mpr hϑ⟩
  · intro ϑ hϑ
    have hϑ' := (hiff ϑ).mp hϑ
    exact ⟨prufer_antitone hϑ' hA0 hG0, prufer_polar hP hΘsv hϑ'⟩

/-- `sin² ϑ ≤ r²` for `0 < ϑ ≤ arctan r`, a step of `dressed_angle_barrier`. -/
private theorem sin_sq_le_of_le_arctan {ϑ r : ℝ} (hr : 0 < r) (hϑpos : 0 < ϑ)
    (hϑub : ϑ ≤ arctan r) : sin ϑ ^ 2 ≤ r ^ 2 := by
  have hsin0 : 0 ≤ sin ϑ := Real.sin_nonneg_of_nonneg_of_le_pi hϑpos.le
    (by linarith only [hϑub, Real.arctan_lt_pi_div_two r, Real.pi_pos])
  have hsin1 : sin ϑ ≤ r := by
    have h1 : sin ϑ ≤ sin (arctan r) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hϑpos, Real.pi_pos])
        (Real.arctan_lt_pi_div_two r).le hϑub
    have h2 : sin (arctan r) ≤ r := by
      rw [Real.sin_arctan]
      have hs : 1 ≤ Real.sqrt (1 + r ^ 2) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + r ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg r))
      exact div_le_self hr.le hs
    linarith only [h1, h2]
  exact pow_le_pow_left₀ hsin0 hsin1 2

/-- A lower barrier for the Prüfer angle in the dressed window: it starts at `arctan r(s_v)` and
falls at most quadratically in `s - s_v`, with constants from the additive box, `σ` and `D`, as long
as the barrier is positive at the end of the window. -/
theorem dressed_angle_barrier {ψ₀ σv D sv εbar ηbar : ℝ} {d : Dressing} {xv : St}
    {y : ℝ → St} {ϑ : ℝ → ℝ}
    (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) (hd : d.IsC1) (hbox : d.InAdditiveBox εbar ηbar)
    (hε : εbar ≤ 0.0015) (hηb : ηbar ≤ 0.002) (hσ : 0 ≤ σv) (hσD : 4 * σv * D / 27 ≤ 1) (hD : 0 < D)
    (hC : xv.C = ψ₀ / tan ψ₀) (hΦ : 1 ≤ xv.Φ) (hΘ : 0 < xv.Θ) (hV : 0 < xv.V)
    (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y) (hϑ : IsFlatPruferAngle ψ₀ σv D sv d y ϑ)
    (hlb : 0 < arctan (xv.V / xv.Θ) - (1 + εbar) *
      ((tan ψ₀ / ψ₀) * (xv.Φ + 2 * (tan ψ₀ / ψ₀) * (1 + εbar) * D + ηbar) * D ^ 2 / 2 +
        (4 * σv * D / 27 + (xv.V / xv.Θ) ^ 2 * (tan ψ₀ / ψ₀) ^ 2) * D)) :
    ∀ s ∈ Icc sv (sv + D),
      arctan (xv.V / xv.Θ) - (1 + εbar) *
        ((tan ψ₀ / ψ₀) * (xv.Φ + 2 * (tan ψ₀ / ψ₀) * (1 + εbar) * D + ηbar) * (s - sv) ^ 2 / 2 +
          (4 * σv * D / 27 + (xv.V / xv.Θ) ^ 2 * (tan ψ₀ / ψ₀) ^ 2) * (s - sv)) ≤ ϑ s ∧
      ϑ s ≤ arctan (xv.V / xv.Θ) := by
  obtain ⟨htan, hτ1, hτ2⟩ := flat_E1g_smallD_tau_aux hψ hψ'
  obtain ⟨τ, hτ_def⟩ : ∃ τ : ℝ, τ = tan ψ₀ / ψ₀ := ⟨_, rfl⟩
  obtain ⟨rv, hrv⟩ : ∃ r : ℝ, r = xv.V / xv.Θ := ⟨_, rfl⟩
  rw [← hτ_def] at hτ1 hτ2
  rw [← hτ_def, ← hrv] at hlb ⊢
  obtain ⟨K₁, hK₁⟩ : ∃ K : ℝ, K = τ * (xv.Φ + 2 * τ * (1 + εbar) * D + ηbar) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K : ℝ, K = 4 * σv * D / 27 + rv ^ 2 * τ ^ 2 := ⟨_, rfl⟩
  rw [← hK₁, ← hK₂] at hlb ⊢
  have hε0 : 0 ≤ εbar := (abs_nonneg _).trans (hbox.eps1 sv)
  have hη0 : 0 ≤ ηbar := (abs_nonneg _).trans (hbox.eta sv)
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 := fun s ↦
    ⟨(hbox.eps1 s).trans hε, (hbox.eps2 s).trans hε, (hbox.eps3 s).trans hε⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := fun s ↦ by rw [hbox.lam s]; norm_num
  have hη : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hbox.eta s).trans hηb
  have hτ0 : 0 ≤ τ := by linarith
  set Cv := ψ₀ / tan ψ₀ with hCv
  have hCvτ : Cv * τ = 1 := by rw [hCv, hτ_def]; field_simp
  have hCv0 : 0 < Cv := by rw [hCv]; exact div_pos hψ htan
  have hinvCv : 1 / Cv = τ := by rw [div_eq_iff hCv0.ne']; linarith [hCvτ]
  have hrv0 : 0 < rv := by rw [hrv]; exact div_pos hV hΘ
  have hsvD : sv ≤ sv + D := by linarith
  obtain ⟨-, hmon, hprops⟩ := dressed_angle hψ hψ' hd heps hΛ hη hσ hD hC hΦ hΘ hy
  obtain ⟨hanti, -⟩ := hprops ϑ hϑ
  obtain ⟨hy0, hyc, hyd⟩ := id hy
  obtain ⟨hϑ0, hϑc, hϑd⟩ := id hϑ
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv (sv + D)) :=
    (continuous_apply 0).comp_continuousOn hyc
  have hΦc : ContinuousOn (fun s ↦ (y s).Φ) (Icc sv (sv + D)) :=
    (continuous_apply 1).comp_continuousOn hyc
  have hCd : ∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).C) ((y t).Φ + d.ηadd t) t := by
    intro t ht
    have h := (hasDerivAt_pi.mp (hyd t ht)) 0
    refine (by simpa [flatOverTiltField, St.C] using h : HasDerivAt (fun s ↦ (y s).C)
      ((y t).Φ + d.η t (y t).C) t).congr_deriv ?_
    simp only [Dressing.η, hbox.lam t, zero_mul, zero_add]
  have hΦd : ∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).Φ)
      ((1 + d.ε₁ t) * (flatBeta ψ₀ σv D (t - sv) (y t).C /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C)) t :=
    fun t ht ↦ by
      have h := (hasDerivAt_pi.mp (hyd t ht)) 1
      simpa [flatOverTiltField, St.Φ] using h
  have hysvC : (y sv).C = Cv := by rw [hy0, hCv]; exact hC
  have hysvΦ : (y sv).Φ = xv.Φ := by rw [hy0]
  have hϑsv : ϑ sv = arctan rv := by rw [hϑ0, hy0, hrv]
  have hpt : ∀ t ∈ Ioo sv (sv + D),
      1 ≤ flatBeta ψ₀ σv D (t - sv) (y t).C ∧
      flatBeta ψ₀ σv D (t - sv) (y t).C - 1 ≤ τ * ((y t).C - Cv) + 4 * σv * D / 27 ∧
      flatBeta ψ₀ σv D (t - sv) (y t).C /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C ≤ 2 * τ ∧
      0 ≤ flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C) (y t).C ∧
      flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C) (y t).C
        ≤ flatBeta ψ₀ σv D (t - sv) (y t).C - 1 ∧
      0 ≤ pruferAlpha ψ₀ (y t).C ∧ pruferAlpha ψ₀ (y t).C ≤ τ ^ 2 := fun t ht ↦
    flat_E1g_smallD_point_aux hτ_def hCvτ hτ0 hCv0 hinvCv hσ hσD hD
      (by have h := (hmon t ⟨ht.1.le, ht.2.le⟩).1; rw [hC] at h; exact h)
  have hg₁ : MonotoneOn (fun s ↦ xv.Φ + 2 * τ * (1 + εbar) * (s - sv) - (y s).Φ)
      (Icc sv (sv + D)) :=
    monotoneOn_of_hasDerivAt_nonneg ((continuousOn_const.add (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const))).sub hΦc)
      (fun s hs ↦
        (((hasDerivAt_id s).sub_const sv).const_mul (2 * τ * (1 + εbar)) |>.const_add xv.Φ).sub
        (hΦd s hs))
      (fun s hs ↦ by
        obtain ⟨hβ1, -, hq, -⟩ := hpt s hs
        have he2 : 1 + d.ε₁ s ≤ 1 + εbar := by have := (abs_le.1 (hbox.eps1 s)).2; linarith
        have hq0 : 0 ≤ flatBeta ψ₀ σv D (s - sv) (y s).C /
            otDen ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C - 1) (y s).C :=
          div_nonneg (by linarith) (by unfold otDen; exact Real.sqrt_nonneg _)
        have := mul_le_mul he2 hq hq0 (by linarith)
        simp only [mul_one]
        linarith)
  have hΦub : ∀ s ∈ Icc sv (sv + D), (y s).Φ ≤ xv.Φ + 2 * τ * (1 + εbar) * (s - sv) := by
    intro s hs
    have := hg₁ (left_mem_Icc.mpr hsvD) hs hs.1
    simp only [sub_self, mul_zero, add_zero, hysvΦ] at this
    linarith
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    have : 0 ≤ 2 * τ * (1 + εbar) * D := by positivity
    exact mul_nonneg hτ0 (by linarith)
  have hg₂ : MonotoneOn (fun s ↦ Cv + (xv.Φ + 2 * τ * (1 + εbar) * D + ηbar) * (s - sv) - (y s).C)
      (Icc sv (sv + D)) :=
    monotoneOn_of_hasDerivAt_nonneg ((continuousOn_const.add (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const))).sub hCc)
      (fun s hs ↦ (((hasDerivAt_id s).sub_const sv).const_mul (xv.Φ + 2 * τ * (1 + εbar) * D + ηbar)
        |>.const_add Cv).sub (hCd s hs))
      (fun s hs ↦ by
        have := hΦub s ⟨hs.1.le, hs.2.le⟩
        have h2 : 2 * τ * (1 + εbar) * (s - sv) ≤ 2 * τ * (1 + εbar) * D :=
          mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)
        have h3 : d.ηadd s ≤ ηbar := (abs_le.1 (hbox.eta s)).2
        simp only [mul_one]
        linarith)
  have hCub : ∀ s ∈ Icc sv (sv + D), (y s).C ≤
      Cv + (xv.Φ + 2 * τ * (1 + εbar) * D + ηbar) * (s - sv) := by
    intro s hs
    have := hg₂ (left_mem_Icc.mpr hsvD) hs hs.1
    simp only [sub_self, mul_zero, add_zero, hysvC] at this
    linarith
  have hϑle : ∀ s ∈ Icc sv (sv + D), ϑ s ≤ arctan rv := by
    intro s hs
    rw [← hϑsv]
    exact hanti (left_mem_Icc.mpr hsvD) hs hs.1
  have h427 : 0 ≤ 4 * σv * D / 27 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hσ) hD.le) (by norm_num)
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]; exact add_nonneg h427 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hε1 : 0 ≤ 1 + εbar := by linarith
  have hFmono : ∀ u, 0 ≤ u → u ≤ D →
      arctan rv - (1 + εbar) * (K₁ * D ^ 2 / 2 + K₂ * D) ≤
        arctan rv - (1 + εbar) * (K₁ * u ^ 2 / 2 + K₂ * u) := by
    intro u hu0 huD
    have h1 : u ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hu0 huD 2
    have h2 := mul_le_mul_of_nonneg_left h1 hK₁0
    have h3 := mul_le_mul_of_nonneg_left huD hK₂0
    have h4 : (1 + εbar) * (K₁ * u ^ 2 / 2 + K₂ * u) ≤ (1 + εbar) * (K₁ * D ^ 2 / 2 + K₂ * D) :=
      mul_le_mul_of_nonneg_left (by linarith) hε1
    linarith only [h4]
  have hbar : ∀ s ∈ Icc sv (sv + D),
      (arctan rv - (1 + εbar) * (K₁ * (s - sv) ^ 2 / 2 + K₂ * (s - sv))) - ϑ s ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux
      (P' := fun s ↦ -((1 + εbar) * (K₁ * (s - sv) + K₂))
        - -((1 + d.ε₃ s) * flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C)
          (y s).C * cos (ϑ s) ^ 2
          + (1 + d.ε₂ s) * pruferAlpha ψ₀ (y s).C * sin (ϑ s) ^ 2))
      (ε := arctan rv - (1 + εbar) * (K₁ * D ^ 2 / 2 + K₂ * D)) hlb ?_ ?_ ?_
    · exact (continuousOn_const.sub (continuousOn_const.mul (((continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).pow 2)).div_const 2).add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))))).sub hϑc
    · have h0 : (arctan rv - (1 + εbar) * (K₁ * (sv - sv) ^ 2 / 2 + K₂ * (sv - sv)))
          - ϑ sv = 0 := by
        rw [hϑsv]; ring
      exact h0.le
    · intro t ht hP hPε
      refine ⟨?_, ?_⟩
      · have hF : HasDerivAt (fun s ↦
            arctan rv - (1 + εbar) * (K₁ * (s - sv) ^ 2 / 2 + K₂ * (s - sv)))
            (-((1 + εbar) * (K₁ * (t - sv) + K₂))) t := by
          have h := ((((hasDerivAt_id t).sub_const sv).pow 2).const_mul K₁).div_const 2
          have h2 := ((hasDerivAt_id t).sub_const sv).const_mul K₂
          refine ((hasDerivAt_const t (arctan rv)).sub
              ((h.add h2).const_mul (1 + εbar))).congr_deriv ?_
          simp only [Nat.cast_ofNat, id]; ring
        exact hF.sub (hϑd t ht)
      · have htI : t ∈ Icc sv (sv + D) := ⟨ht.1.le, ht.2.le⟩
        obtain ⟨_, hβ2, -, hγ0, hγ1, hα0, hα1⟩ := hpt t ht
        have hu0 : 0 ≤ t - sv := by linarith only [ht.1]
        have huD : t - sv ≤ D := by linarith only [ht.2]
        have hϑpos : 0 < ϑ t := by
          have := hFmono (t - sv) hu0 huD
          linarith only [this, hP, hPε]
        have hϑub := hϑle t htI
        have hsin2 : sin (ϑ t) ^ 2 ≤ rv ^ 2 := sin_sq_le_of_le_arctan hrv0 hϑpos hϑub
        have hcos2 : cos (ϑ t) ^ 2 ≤ 1 := Real.cos_sq_le_one (ϑ t)
        have hCt := hCub t htI
        have hγ : flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C) (y t).C
            ≤ K₁ * (t - sv) + 4 * σv * D / 27 := by
          have h3 : τ * ((y t).C - Cv) ≤ τ * ((xv.Φ + 2 * τ * (1 + εbar) * D + ηbar) * (t - sv)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hCt]) hτ0
          have h4 : τ * ((xv.Φ + 2 * τ * (1 + εbar) * D + ηbar) * (t - sv)) = K₁ * (t - sv) := by
            rw [hK₁]; ring
          linarith only [hγ1, hβ2, h3, h4]
        have he3b : 1 + d.ε₃ t ≤ 1 + εbar := by have := (abs_le.1 (hbox.eps3 t)).2; linarith
        have he2b : 1 + d.ε₂ t ≤ 1 + εbar := by have := (abs_le.1 (hbox.eps2 t)).2; linarith
        have e1 := mul_le_mul hγ hcos2 (sq_nonneg _) (add_nonneg (mul_nonneg hK₁0 hu0) h427)
        have e1' := mul_le_mul he3b e1 (mul_nonneg hγ0 (sq_nonneg _))  hε1
        have e2 := mul_le_mul hα1 hsin2 (sq_nonneg _) (sq_nonneg τ)
        have e2' := mul_le_mul he2b e2 (mul_nonneg hα0 (sq_nonneg _)) hε1
        change -((1 + εbar) * (K₁ * (t - sv) + K₂))
          - -((1 + d.ε₃ t) * flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C)
            (y t).C * cos (ϑ t) ^ 2
            + (1 + d.ε₂ t) * pruferAlpha ψ₀ (y t).C * sin (ϑ t) ^ 2) ≤ 0
        rw [hK₂]
        have e3 : (1 + d.ε₃ t) * flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C)
            (y t).C * cos (ϑ t) ^ 2
            = (1 + d.ε₃ t) * (flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C)
              (y t).C * cos (ϑ t) ^ 2) := by
          ring
        have e4 : (1 + d.ε₂ t) * pruferAlpha ψ₀ (y t).C * sin (ϑ t) ^ 2
            = (1 + d.ε₂ t) * (pruferAlpha ψ₀ (y t).C * sin (ϑ t) ^ 2) := by ring
        rw [e3, e4]
        nlinarith only [e1', e2', hε1, hK₁0, hu0, h427]
  intro s hs
  refine ⟨?_, hϑle s hs⟩
  have := hbar s hs
  linarith only [this]

/-- The arithmetic of the short-hump barrier: for `T ∈ [1, 10/9]`, `Φ ≤ 3/2`, `σ ≤ 5/3`,
`r ∈ [0.28, 0.32]` and `D ≤ 0.27`, the barrier at the end of the window is positive. -/
private theorem theta_pos_smallD_dressed_aux (T rv Φv σv D εbar ηbar : ℝ) (hT1 : 1 ≤ T)
    (hT2 : T ≤ 10 / 9)
    (hε0 : 0 ≤ εbar) (hε : εbar ≤ 0.0015) (hη0 : 0 ≤ ηbar) (hηb : ηbar ≤ 0.002) (hΦ0 : 0 ≤ Φv)
    (hΦ' : Φv ≤ 3 / 2)
    (hσ : 0 ≤ σv) (hσ' : σv ≤ 5 / 3) (hrv : (0.28 : ℝ) ≤ rv) (hrv' : rv ≤ 0.32) (hD0 : 0 < D)
    (hD1 : D ≤ 0.27) :
    0 < arctan rv - (1 + εbar) *
      (T * (Φv + 2 * T * (1 + εbar) * D + ηbar) * D ^ 2 / 2 +
        (4 * σv * D / 27 + rv ^ 2 * T ^ 2) * D) := by
  have hT0 : 0 ≤ T := by linarith
  have hrv0 : 0 ≤ rv := by linarith
  have hε1 : 0 ≤ 1 + εbar := by linarith
  have hεb : 1 + εbar ≤ 1.0015 := by linarith
  have hatan : 0.28 - 0.32 ^ 3 / 3 ≤ arctan rv := by
    have h1 := BoussinesqBlowup.self_sub_cube_le_arctan hrv0
    have h2 : rv ^ 3 ≤ 0.32 ^ 3 := pow_le_pow_left₀ hrv0 hrv' 3
    linarith
  have i1 : T * (1 + εbar) ≤ 10 / 9 * 1.0015 := mul_le_mul hT2 hεb hε1 (by norm_num)
  have i2 : T * (1 + εbar) * D ≤ 10 / 9 * 1.0015 * 0.27 :=
    mul_le_mul i1 hD1 hD0.le (by norm_num)
  have i2' : 0 ≤ T * (1 + εbar) * D := by positivity
  have hin : Φv + 2 * T * (1 + εbar) * D + ηbar ≤ 3 / 2 + 2 * (10 / 9 * 1.0015 * 0.27) + 0.002 := by
    nlinarith [i2]
  have hin0 : 0 ≤ Φv + 2 * T * (1 + εbar) * D + ηbar := by nlinarith [i2']
  have i3 : T * (Φv + 2 * T * (1 + εbar) * D + ηbar) ≤
      10 / 9 * (3 / 2 + 2 * (10 / 9 * 1.0015 * 0.27) + 0.002) :=
    mul_le_mul hT2 hin hin0 (by norm_num)
  have i4 : D ^ 2 ≤ 0.27 ^ 2 := pow_le_pow_left₀ hD0.le hD1 2
  have hA : T * (Φv + 2 * T * (1 + εbar) * D + ηbar) * D ^ 2 / 2 ≤
      10 / 9 * (3 / 2 + 2 * (10 / 9 * 1.0015 * 0.27) + 0.002) * 0.27 ^ 2 / 2 := by
    have := mul_le_mul i3 i4 (sq_nonneg D) (by norm_num)
    linarith
  have hA0 : 0 ≤ T * (Φv + 2 * T * (1 + εbar) * D + ηbar) * D ^ 2 / 2 := by positivity
  have j1 : σv * D ≤ 5 / 3 * 0.27 := mul_le_mul hσ' hD1 hD0.le (by norm_num)
  have j2 : rv ^ 2 ≤ 0.32 ^ 2 := pow_le_pow_left₀ hrv0 hrv' 2
  have j3 : T ^ 2 ≤ (10 / 9) ^ 2 := pow_le_pow_left₀ hT0 hT2 2
  have j4 : rv ^ 2 * T ^ 2 ≤ 0.32 ^ 2 * (10 / 9) ^ 2 := mul_le_mul j2 j3 (sq_nonneg T) (by norm_num)
  have hK2 : 4 * σv * D / 27 + rv ^ 2 * T ^ 2 ≤ 4 * (5 / 3 * 0.27) / 27 +
      0.32 ^ 2 * (10 / 9) ^ 2 := by
    linarith
  have hB : (4 * σv * D / 27 + rv ^ 2 * T ^ 2) * D ≤
      (4 * (5 / 3 * 0.27) / 27 + 0.32 ^ 2 * (10 / 9) ^ 2) * 0.27 :=
    mul_le_mul hK2 hD1 hD0.le (by norm_num)
  have hB0 : 0 ≤ (4 * σv * D / 27 + rv ^ 2 * T ^ 2) * D := by positivity
  have htot : (1 + εbar) * (T * (Φv + 2 * T * (1 + εbar) * D + ηbar) * D ^ 2 / 2 +
      (4 * σv * D / 27 + rv ^ 2 * T ^ 2) * D) ≤ 1.0015 *
      (10 / 9 * (3 / 2 + 2 * (10 / 9 * 1.0015 * 0.27) + 0.002) * 0.27 ^ 2 / 2 +
        (4 * (5 / 3 * 0.27) / 27 + 0.32 ^ 2 * (10 / 9) ^ 2) * 0.27) :=
    mul_le_mul hεb (add_le_add hA hB) (add_nonneg hA0 hB0) (by norm_num)
  norm_num at hatan htot ⊢
  linarith
/-- For `D ≤ 0.27` and a dressed crossing state in the stated ranges, the Prüfer angle at the end of
the window is positive. -/
private theorem theta_pos_smallD_dressed_aux2 {ψ₀ σv sv D εbar ηbar : ℝ} {d : Dressing} {xv : St}
    {y : ℝ → St} {ϑ : ℝ → ℝ}
    (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100)
    (hd : d.IsC1) (hbox : d.InAdditiveBox εbar ηbar) (hε : εbar ≤ 0.0015) (hηb : ηbar ≤ 0.002)
    (hC : xv.C = ψ₀ / tan ψ₀) (hΦ : 1 ≤ xv.Φ) (hΦ' : xv.Φ ≤ 3 / 2) (hΘ : 0 < xv.Θ) (hV : 0 < xv.V)
    (hσ : 0 ≤ σv) (hσ' : σv ≤ 5 / 3) (hrv : (0.28 : ℝ) ≤ xv.V / xv.Θ) (hrv' : xv.V / xv.Θ ≤ 0.32)
    (hD : D ∈ Ioc (0 : ℝ) 0.27) (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y)
    (hϑ : IsFlatPruferAngle ψ₀ σv D sv d y ϑ) : 0 < ϑ (sv + D) := by
  obtain ⟨_, hτ1, hτ2⟩ := flat_E1g_smallD_tau_aux hψ hψ'
  have hε0 : 0 ≤ εbar := (abs_nonneg _).trans (hbox.eps1 sv)
  have hη0 : 0 ≤ ηbar := (abs_nonneg _).trans (hbox.eta sv)
  have hσD : 4 * σv * D / 27 ≤ 1 := by
    have := mul_le_mul hσ' hD.2 hD.1.le (by norm_num)
    linarith
  have hlb := theta_pos_smallD_dressed_aux (tan ψ₀ / ψ₀) (xv.V / xv.Θ) xv.Φ σv D εbar
      ηbar hτ1 hτ2 hε0 hε
    hη0 hηb (by linarith) hΦ' hσ hσ' hrv hrv' hD.1 hD.2
  have hsvD : sv ≤ sv + D := by linarith [hD.1]
  have hb := (dressed_angle_barrier hψ hψ' hd hbox hε hηb hσ hσD hD.1 hC hΦ hΘ hV hy hϑ hlb (sv + D)
    (right_mem_Icc.2 hsvD)).1
  simp only [add_sub_cancel_left] at hb
  linarith
/-- For `D ≤ 0.27` and a dressed crossing state in the stated ranges, `Θ` stays positive along every
dressed over-tilt trajectory of the window. -/
theorem theta_pos_smallD_dressed {ψ₀ σv sv D εbar ηbar : ℝ} {d : Dressing} {xv : St} (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 100)
    (hd : d.IsC1) (hbox : d.InAdditiveBox εbar ηbar) (hε : εbar ≤ 0.0015) (hηb : ηbar ≤ 0.002)
    (hC : xv.C = ψ₀ / tan ψ₀) (hΦ : 1 ≤ xv.Φ) (hΦ' : xv.Φ ≤ 3 / 2) (hΘ : 0 < xv.Θ) (hV : 0 < xv.V)
    (hσ : 0 ≤ σv) (hσ' : σv ≤ 5 / 3) (hrv : (0.28 : ℝ) ≤ xv.V / xv.Θ) (hrv' : xv.V / xv.Θ ≤ 0.32)
    (hD : D ∈ Ioc (0 : ℝ) 0.27) :
    ∀ y, IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y → ∀ s ∈ Icc sv (sv + D), 0 < (y s).Θ := by
  intro y hy s hs
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 := fun s ↦
    ⟨(hbox.eps1 s).trans hε, (hbox.eps2 s).trans hε, (hbox.eps3 s).trans hε⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := fun s ↦ by rw [hbox.lam s]; norm_num
  have hη : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hbox.eta s).trans hηb
  obtain ⟨⟨ϑ, hϑ⟩, -, hprops⟩ := dressed_angle hψ hψ' hd heps hΛ hη hσ hD.1 hC hΦ hΘ hy
  obtain ⟨hanti, hpolar⟩ := hprops ϑ hϑ
  have hgpos : 0 < ϑ (sv + D) :=
    theta_pos_smallD_dressed_aux2 hψ hψ' hd hbox hε hηb hC hΦ hΦ' hΘ hV hσ hσ' hrv hrv' hD hy hϑ
  obtain ⟨hy0, -, -⟩ := id hy
  obtain ⟨hϑ0, -, -⟩ := id hϑ
  have hsvD : sv ≤ sv + D := by linarith [hD.1]
  have h1 : ϑ (sv + D) ≤ ϑ s := hanti hs (right_mem_Icc.2 hsvD) hs.2
  have h2 : ϑ s ≤ ϑ sv := hanti (left_mem_Icc.2 hsvD) hs hs.1
  have hϑsv : ϑ sv = arctan (xv.V / xv.Θ) := by rw [hϑ0, hy0]
  have h3 : ϑ sv < π / 2 := by
    rw [hϑsv]
    exact Real.arctan_lt_pi_div_two _
  have hcos : 0 < cos (ϑ s) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  obtain ⟨hΘeq, -, hR⟩ := hpolar s hs
  rw [hΘeq]
  exact mul_pos hR hcos

/-- For `D ≤ 0.27` and a dressed crossing state in the stated ranges, the landing slope is positive.
-/
theorem slope_pos_smallD_dressed {ψ₀ σv sv D εbar ηbar r : ℝ} {d : Dressing} {xv : St} (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 100)
    (hd : d.IsC1) (hbox : d.InAdditiveBox εbar ηbar) (hε : εbar ≤ 0.0015) (hηb : ηbar ≤ 0.002)
    (hC : xv.C = ψ₀ / tan ψ₀) (hΦ : 1 ≤ xv.Φ) (hΦ' : xv.Φ ≤ 3 / 2) (hΘ : 0 < xv.Θ) (hV : 0 < xv.V)
    (hσ : 0 ≤ σv) (hσ' : σv ≤ 5 / 3) (hrv : (0.28 : ℝ) ≤ xv.V / xv.Θ) (hrv' : xv.V / xv.Θ ≤ 0.32)
    (hD : D ∈ Ioc (0 : ℝ) 0.27) (hr : FlatLandingSlope ψ₀ σv sv d xv D r) : 0 < r := by
  obtain ⟨y, hy, hry⟩ := hr
  have hpos := theta_pos_smallD_dressed hψ hψ' hd hbox hε hηb hC hΦ hΦ' hΘ hV hσ hσ'
      hrv hrv' hD y hy
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 := fun s ↦
    ⟨(hbox.eps1 s).trans hε, (hbox.eps2 s).trans hε, (hbox.eps3 s).trans hε⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := fun s ↦ by rw [hbox.lam s]; norm_num
  have hη : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hbox.eta s).trans hηb
  obtain ⟨⟨ϑ, hϑ⟩, -, -⟩ := dressed_angle hψ hψ' hd heps hΛ hη hσ hD.1 hC hΦ hΘ hy
  have hgpos : 0 < ϑ (sv + D) :=
    theta_pos_smallD_dressed_aux2 hψ hψ' hd hbox hε hηb hC hΦ hΦ' hΘ hV hσ hσ' hrv hrv' hD hy hϑ
  obtain ⟨hmem, htan⟩ := flat_E1f_angle_slope ψ₀ σv sv D d hd xv hψ hD.1 y ϑ hy hϑ hpos
  rw [hry, htan]
  exact Real.tan_pos_of_pos_of_lt_pi_div_two hgpos hmem.2

end BoussinesqBlowup.Num
