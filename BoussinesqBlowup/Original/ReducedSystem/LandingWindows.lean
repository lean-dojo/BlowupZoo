/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Kit.ODE
import BoussinesqBlowup.Original.OverTiltProfile
import BoussinesqBlowup.Original.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.Original.ReducedSystem.Prufer
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.ReducedSystem.LandingWindows.Basic

/-!
# Stretch bounds and landing roots of perturbed stages

`stretch_bound` shows that `C` stays below `5.44` along a perturbed run and its hump, matched on
both by one `C^1` curve bounded by `6` with slope at most `3`, so that folding along it transfers
the windows of the additive box to the realized boxes (`realized_overTilt_windows`).
`realized_firstRoot_exists` finds the landing root of a stage perturbed in the realized big box
strictly inside its bracket `(rbZlo, rbZhi)`, and the same transfer works for the small box, where
the first root is unique. The window structures, `fold` and `dressedRun_pos_unique` are in
`BoussinesqBlowup.ReducedSystem.LandingWindows.Basic`.
-/

public section

noncomputable section
open Real Set Filter Topology
namespace BoussinesqBlowup
open ReducedSystem

/-- `log 2.12834 ≤ 0.77`. -/
private theorem stretch_bound_num_aux : Real.log 2.12834 ≤ 0.77 := by cega

/-- Bounds on the over-tilt target: it is nonnegative, at most the larger of the coast value and
`1 + 4 σ D / 27`, and between `1` and `1 + 4 σ D / 27` after the blend. -/
theorem stretch_bound_beta_aux {ψ₀ σv D u C : ℝ} (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100) (hσ : 0 ≤ σv)
    (hD : 0 < D) (hu0 : 0 ≤ u) (huD : u ≤ D) (hC : 0 ≤ C) :
    0 ≤ flatBeta ψ₀ σv D u C ∧
    flatBeta ψ₀ σv D u C ≤ max (C * (tan ψ₀ / ψ₀)) (1 + 4 * σv * D / 27) ∧
    (u0 ≤ u → flatBeta ψ₀ σv D u C ≤ 1 + 4 * σv * D / 27 ∧ 1 ≤ flatBeta ψ₀ σv D u C) := by
  obtain ⟨h0, h1⟩ := flatRealizedControl_smooth_step_aux (u / u0)
  obtain ⟨h0', h1'⟩ := flatRealizedControl_smooth_step_aux ((u - D + u0) / u0)
  have hb0 : 0 ≤ bProfile σv D u := bProfile_nonneg hσ hu0
  have hb1 : bProfile σv D u ≤ 4 * σv * D / 27 := bProfile_le_bhat hσ hD hu0 huD
  obtain ⟨-, hτ1, -, -, -⟩ := flat_preCrossingRun_exists_num_aux hψ hψ1
  have hτ0 : 0 ≤ tan ψ₀ / ψ₀ := by linarith
  have hh0 : 0 ≤ flatHump σv D u := by unfold flatHump; exact mul_nonneg hb0 (by linarith)
  have hh1 : flatHump σv D u ≤ 4 * σv * D / 27 := by
    unfold flatHump
    calc bProfile σv D u * (1 - flatStep ((u - D + u0) / u0)) ≤ bProfile σv D u * 1 := by nlinarith
      _ ≤ _ := by rw [mul_one]; exact hb1
  set H := flatStep (u / u0) with hH
  set M := max (C * (tan ψ₀ / ψ₀)) (1 + 4 * σv * D / 27) with hM
  have hA : C * (tan ψ₀ / ψ₀) ≤ M := le_max_left _ _
  have hB : 1 + flatHump σv D u ≤ M :=
    (by linarith : 1 + flatHump σv D u ≤ 1 + 4 * σv * D / 27).trans (le_max_right _ _)
  have hCτ : 0 ≤ C * (tan ψ₀ / ψ₀) := mul_nonneg hC hτ0
  have e : flatBeta ψ₀ σv D u C = C * (tan ψ₀ / ψ₀) * (1 - H) + (1 + flatHump σv D u) * H := by
    unfold flatBeta; rw [hH]; ring
  refine ⟨?_, ?_, fun hu ↦ ?_⟩
  · rw [e]; exact add_nonneg (mul_nonneg hCτ (by linarith)) (mul_nonneg (by linarith) h0)
  · rw [e]
    calc C * (tan ψ₀ / ψ₀) * (1 - H) + (1 + flatHump σv D u) * H ≤ M * (1 - H) + M * H :=
          add_le_add (mul_le_mul_of_nonneg_right hA (by linarith))
            (mul_le_mul_of_nonneg_right hB h0)
      _ = M := by ring
  · have hH1 : H = 1 := by
      rw [hH]; apply flatStep_of_one_le
      rw [le_div_iff₀ (by unfold u0; norm_num)]; linarith
    rw [e, hH1]; constructor <;> nlinarith

/-- Bounds on the factor `(1 + e) β / otDen ψ₀ (β - 1) C` in the equation for `Φ` during the hump:
between `0` and `1.361`, and at most `1.36054 / C` after the blend. -/
private theorem stretch_bound_phider_aux {ψ₀ σv D u C e : ℝ} (hψ : 0 < ψ₀)
    (hψ1 : ψ₀ ≤ 1 / 100) (hσ : 0 ≤ σv)
    (hσ1 : σv ≤ 1.553) (hD : 0 < D) (hD1 : D ≤ 1.558) (hu0 : 0 ≤ u) (huD : u ≤ D) (hC : 0.9999 ≤ C)
    (he : |e| ≤ 0.0015) :
    let β := flatBeta ψ₀ σv D u C
    0 ≤ (1 + e) * (β / otDen ψ₀ (β - 1) C) ∧ (1 + e) * (β / otDen ψ₀ (β - 1) C) ≤ 1.361 ∧
    (u0 ≤ u → (1 + e) * (β / otDen ψ₀ (β - 1) C) ≤ 1.36054 / C) := by
  intro β
  have hC0 : 0 < C := by linarith
  obtain ⟨hβ0, hβmax, hβfine⟩ := stretch_bound_beta_aux hψ hψ1 hσ hD hu0 huD hC0.le
  obtain ⟨-, hden, -⟩ := flatOverTiltField_lipschitz_den_aux ψ₀ β C
  rw [abs_of_pos hC0] at hden
  have hden0 : 0 < otDen ψ₀ (β - 1) C := hC0.trans_le hden
  have he0 : 0 ≤ 1 + e := by linarith [(abs_le.1 he).1]
  have he1 : 1 + e ≤ 1.0015 := by linarith [(abs_le.1 he).2]
  obtain ⟨-, -, hτ2, -, -⟩ := flat_preCrossingRun_exists_num_aux hψ hψ1
  have hbh : 4 * σv * D / 27 ≤ 0.35846 := by nlinarith
  have hq0 : 0 ≤ β / otDen ψ₀ (β - 1) C := div_nonneg hβ0 hden0.le
  have hq1 : β / otDen ψ₀ (β - 1) C ≤ β / C := div_le_div_of_nonneg_left hβ0 hC0 hden
  refine ⟨mul_nonneg he0 hq0, ?_, fun hu ↦ ?_⟩
  · have hβC : β / C ≤ 1.3587 := by
      rw [div_le_iff₀ hC0]
      rcases le_total (C * (tan ψ₀ / ψ₀)) (1 + 4 * σv * D / 27) with h | h
      · rw [max_eq_right h] at hβmax; nlinarith
      · rw [max_eq_left h] at hβmax; nlinarith
    calc (1 + e) * (β / otDen ψ₀ (β - 1) C) ≤
          1.0015 * 1.3587 := mul_le_mul he1 (hq1.trans hβC) hq0 (by norm_num)
      _ ≤ 1.361 := by norm_num
  · obtain ⟨hβ1, -⟩ := hβfine hu
    have hβle : β ≤ 1.35846 := by linarith
    calc (1 + e) * (β / otDen ψ₀ (β - 1) C) ≤ 1.0015 * (1.35846 / C) := by
          apply mul_le_mul he1 (hq1.trans _) hq0 (by norm_num)
          exact div_le_div_of_nonneg_right hβle hC0.le
      _ = (1.0015 * 1.35846) / C := by ring
      _ ≤ 1.36054 / C := div_le_div_of_nonneg_right (by norm_num) hC0.le

/-- Growth bounds during the hump for a perturbed trajectory that starts the hump with `C ≈ 1` and
`1 ≤ Φ ≤ 1.55`: `Φ` grows at rate at most `1.361`, `C ≤ 5.1`, and `C` grows at rate at least
`0.9963`. -/
private theorem stretch_bound_clock1_aux {ψ₀ σv D sv : ℝ} {d : Dressing} {xv : St} {y : ℝ → St}
    (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (hσ : 0 ≤ σv) (hσ1 : σv ≤ 1.553) (hD : 0 < D) (hD1 : D ≤ 1.558)
    (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y) (hCv : 0.9999 ≤ xv.C) (hCv1 : xv.C ≤ 1)
    (hΦv1 : 1 ≤ xv.Φ) (hΦv : xv.Φ ≤ 1.55)
    (hmon : ∀ s ∈ Icc sv (sv + D), xv.C ≤ (y s).C ∧ xv.Φ ≤ (y s).Φ) :
    ∀ s ∈ Icc sv (sv + D), (y s).Φ ≤ xv.Φ + 1.361 * (s - sv) ∧ (y s).C ≤ 5.1 ∧
      xv.C + 0.9963 * (s - sv) ≤ (y s).C := by
  obtain ⟨hy0, hyc, hyd⟩ := hy
  have hsvD : sv ≤ sv + D := by linarith
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv (sv + D)) :=
    (continuous_apply 0).comp_continuousOn hyc
  have hΦc : ContinuousOn (fun s ↦ (y s).Φ) (Icc sv (sv + D)) :=
    (continuous_apply 1).comp_continuousOn hyc
  have hCd : ∀ t ∈ Ioo sv (sv + D),
      HasDerivAt (fun s ↦ (y s).C) ((y t).Φ + (d.Λ t * (y t).C + d.ηadd t)) t := fun t ht ↦ by
    have := (hasDerivAt_pi.1 (hyd t ht)) 0
    rwa [(flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d t (y t)).1] at this
  have hΦd : ∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).Φ) ((1 + d.ε₁ t) *
      (flatBeta ψ₀ σv D (t - sv) (y t).C /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C)) t := fun t ht ↦ by
    have := (hasDerivAt_pi.1 (hyd t ht)) 1
    rwa [(flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d t (y t)).2.1] at this
  have hrate : ∀ t ∈ Ioo sv (sv + D), 0 ≤ (1 + d.ε₁ t) *
      (flatBeta ψ₀ σv D (t - sv) (y t).C /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C) ∧
      (1 + d.ε₁ t) * (flatBeta ψ₀ σv D (t - sv) (y t).C /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C) ≤ 1.361 := by
    intro t ht
    have hC := (hmon t ⟨ht.1.le, ht.2.le⟩).1
    have h := stretch_bound_phider_aux (u := t - sv) (C := (y t).C) hψ hψ1 hσ hσ1 hD hD1
      (by linarith [ht.1]) (by linarith [ht.2]) (by linarith) (heps t).1
    exact ⟨h.1, h.2.1⟩
  have hΦ0 : (y sv).Φ = xv.Φ := by rw [hy0]
  have hC0 : (y sv).C = xv.C := by rw [hy0]
  have hclock : ∀ s ∈ Icc sv (sv + D), (y s).Φ ≤ xv.Φ + 1.361 * (s - sv) := by
    intro s hs
    have := (convex_Icc sv (sv + D)).image_sub_le_mul_sub_of_deriv_le hΦc
      (by rw [interior_Icc]; exact fun t ht ↦ (hΦd t ht).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro t ht; rw [(hΦd t ht).deriv]; exact (hrate t ht).2)
      sv (left_mem_Icc.2 hsvD) s hs hs.1
    have h2 : (y s).Φ - (y sv).Φ ≤ 1.361 * (s - sv) := this
    rw [hΦ0] at h2; linarith
  have hP : ∀ τ ∈ Icc sv (sv + D), (∀ s ∈ Ioo sv τ, (y s).C < 5.1) →
      (y τ).C ≤ xv.C + 1.5537 * (τ - sv) + 0.6805 * (τ - sv) ^ 2 := by
    intro τ hτ hlt
    have hsubI : Icc sv τ ⊆ Icc sv (sv + D) := Icc_subset_Icc le_rfl hτ.2
    have hsubO : Ioo sv τ ⊆ Ioo sv (sv + D) := fun t ht ↦ ⟨ht.1, ht.2.trans_le hτ.2⟩
    set F : ℝ → ℝ := fun s ↦ xv.C + 1.5537 * (s - sv) + 0.6805 * (s - sv) ^ 2 - (y s).C with hF
    have hFc : ContinuousOn F (Icc sv τ) := by
      apply ContinuousOn.sub _ (hCc.mono hsubI)
      exact (by fun_prop : Continuous fun s : ℝ ↦
        xv.C + 1.5537 * (s - sv) + 0.6805 * (s - sv) ^ 2).continuousOn
    have hFd : ∀ t ∈ Ioo sv τ, HasDerivAt F
        (1.5537 + 0.6805 * (2 * (t - sv)) - ((y t).Φ + (d.Λ t * (y t).C + d.ηadd t))) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ ↦ xv.C + 1.5537 * (s - sv) + 0.6805 * (s - sv) ^ 2)
          (1.5537 + 0.6805 * (2 * (t - sv))) t := by cas
      exact h1.sub (hCd t (hsubO ht))
    have hFm : MonotoneOn F (Icc sv τ) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc sv τ) hFc
      · rw [interior_Icc]; exact fun t ht ↦ (hFd t ht).hasDerivWithinAt
      · rw [interior_Icc]; intro t ht
        have ht' : t ∈ Icc sv (sv + D) := ⟨ht.1.le, (ht.2.trans_le hτ.2).le⟩
        have hCt0 : 0 ≤ (y t).C := by linarith [(hmon t ht').1]
        have hCt1 : (y t).C < 5.1 := hlt t ht
        have hΦt := hclock t ht'
        have hη1 : d.Λ t * (y t).C ≤ 0.00032 * 5.1 := by
          calc d.Λ t * (y t).C ≤ |d.Λ t * (y t).C| := le_abs_self _
            _ = |d.Λ t| * (y t).C := by rw [abs_mul, abs_of_nonneg hCt0]
            _ ≤ 0.00032 * 5.1 := mul_le_mul (hΛ t) hCt1.le hCt0 (by norm_num)
        have hη2 : d.ηadd t ≤ 0.002 := (le_abs_self _).trans (hη t)
        nlinarith
    have := hFm (left_mem_Icc.2 hτ.1) (right_mem_Icc.2 hτ.1) hτ.1
    simp only [hF, sub_self, mul_zero, zero_pow two_ne_zero, add_zero, hC0] at this
    linarith
  have hC51 : ∀ s ∈ Icc sv (sv + D), (y s).C < 5.1 := by
    by_contra hcon; push Not at hcon
    set T := {s ∈ Icc sv (sv + D) | 5.1 ≤ (y s).C} with hT
    have hTne : T.Nonempty := by obtain ⟨s, hs, h⟩ := hcon; exact ⟨s, hs, h⟩
    have hTbdd : BddBelow T := ⟨sv, fun t ht ↦ ht.1.1⟩
    have hTcl : IsClosed T := by
      have : T = Icc sv (sv + D) ∩ (fun s ↦ (y s).C) ⁻¹' (Ici 5.1) := by
        ext t; simp [hT, Set.mem_Ici]
      rw [this]; exact hCc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set t₁ := sInf T with ht₁
    have ht₁mem : t₁ ∈ T := hTcl.csInf_mem hTne hTbdd
    have ht₁le : ∀ t ∈ T, t₁ ≤ t := fun t ht ↦ csInf_le hTbdd ht
    have hbefore : ∀ s ∈ Ioo sv t₁, (y s).C < 5.1 := by
      intro s hs; by_contra h; push Not at h
      have : s ∈ T := ⟨⟨hs.1.le, hs.2.le.trans ht₁mem.1.2⟩, h⟩
      linarith [ht₁le s this, hs.2]
    have h1 := hP t₁ ht₁mem.1 hbefore
    have hu : t₁ - sv ≤ 1.558 := by linarith [ht₁mem.1.2]
    have hu0 : 0 ≤ t₁ - sv := by linarith [ht₁mem.1.1]
    have : (y t₁).C ≤ 5.0726 := by nlinarith
    linarith [ht₁mem.2]
  have hlow : ∀ s ∈ Icc sv (sv + D), xv.C + 0.9963 * (s - sv) ≤ (y s).C := by
    intro s hs
    have := (convex_Icc sv (sv + D)).mul_sub_le_image_sub_of_le_deriv hCc
      (by rw [interior_Icc]; exact fun t ht ↦ (hCd t ht).differentiableAt.differentiableWithinAt)
      (by
        rw [interior_Icc]; intro t ht; rw [(hCd t ht).deriv]
        have ht' : t ∈ Icc sv (sv + D) := ⟨ht.1.le, ht.2.le⟩
        have hCt0 : 0 ≤ (y t).C := by linarith [(hmon t ht').1]
        have hCt1 := hC51 t ht'
        have hΦt : 1 ≤ (y t).Φ := hΦv1.trans (hmon t ht').2
        have hη1 : -(0.00032 * 5.1) ≤ d.Λ t * (y t).C := by
          have : |d.Λ t * (y t).C| ≤ 0.00032 * 5.1 := by
            rw [abs_mul, abs_of_nonneg hCt0]; exact mul_le_mul (hΛ t) hCt1.le hCt0 (by norm_num)
          linarith [neg_abs_le (d.Λ t * (y t).C)]
        have hη2 : -0.002 ≤ d.ηadd t := (abs_le.1 (hη t)).1
        change (0.9963 : ℝ) ≤ _
        linarith)
      sv (left_mem_Icc.2 hsvD) s hs hs.1
    have h2 : 0.9963 * (s - sv) ≤ (y s).C - (y sv).C := this
    rw [hC0] at h2; linarith
  exact fun s hs ↦ ⟨hclock s hs, (hC51 s hs).le, hlow s hs⟩

/-- During the hump `Φ ≤ 2.874`. -/
private theorem stretch_bound_clock2_aux {ψ₀ σv D sv : ℝ} {d : Dressing} {xv : St} {y : ℝ → St}
    (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (hσ : 0 ≤ σv) (hσ1 : σv ≤ 1.553) (hD : 0 < D) (hD1 : D ≤ 1.558)
    (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y) (hCv : 0.9999 ≤ xv.C) (hCv1 : xv.C ≤ 1)
    (hΦv1 : 1 ≤ xv.Φ) (hΦv : xv.Φ ≤ 1.55)
    (hmon : ∀ s ∈ Icc sv (sv + D), xv.C ≤ (y s).C ∧ xv.Φ ≤ (y s).Φ) :
    ∀ s ∈ Icc sv (sv + D), (y s).Φ ≤ 2.874 := by
  have h1 := stretch_bound_clock1_aux hψ hψ1 heps hΛ hη hσ hσ1 hD hD1 hy hCv hCv1 hΦv1 hΦv hmon
  obtain ⟨hy0, hyc, hyd⟩ := hy
  have hΦc : ContinuousOn (fun s ↦ (y s).Φ) (Icc sv (sv + D)) :=
    (continuous_apply 1).comp_continuousOn hyc
  have hΦd : ∀ t ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).Φ) ((1 + d.ε₁ t) *
      (flatBeta ψ₀ σv D (t - sv) (y t).C /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C)) t := fun t ht ↦ by
    have := (hasDerivAt_pi.1 (hyd t ht)) 1
    rwa [(flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d t (y t)).2.1] at this
  intro s hs
  by_cases hs2 : s ≤ sv + 0.2
  · have := (h1 s hs).1; nlinarith [hs.1]
  · push Not at hs2
    have hpos : ∀ t, sv ≤ t → (0 : ℝ) < 0.9999 + 0.9963 * (t - sv) := fun t ht ↦ by nlinarith
    set G : ℝ → ℝ := fun t ↦ 1.3656 * Real.log (0.9999 + 0.9963 * (t - sv)) - (y t).Φ with hG
    have hsub : Icc (sv + 0.2) (sv + D) ⊆ Icc sv (sv + D) := Icc_subset_Icc (by linarith) le_rfl
    have hlogd : ∀ t, sv ≤ t →
        HasDerivAt (fun t ↦ (1.3656 : ℝ) * Real.log (0.9999 + 0.9963 * (t - sv)))
        (1.3656 * (0.9963 / (0.9999 + 0.9963 * (t - sv)))) t := by
      intro t ht
      have hin : HasDerivAt (fun t ↦ (0.9999 : ℝ) + 0.9963 * (t - sv)) 0.9963 t := by cas
      have := ((Real.hasDerivAt_log (hpos t ht).ne').comp t hin).const_mul (1.3656 : ℝ)
      simpa [div_eq_inv_mul] using this
    have hGc : ContinuousOn G (Icc (sv + 0.2) (sv + D)) := by
      apply ContinuousOn.sub _ (hΦc.mono hsub)
      intro t ht; exact (hlogd t (by linarith [ht.1])).continuousAt.continuousWithinAt
    have hGm : MonotoneOn G (Icc (sv + 0.2) (sv + D)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hGc
      · rw [interior_Icc]; intro t ht
        exact ((hlogd t (by linarith [ht.1])).sub
            (hΦd t ⟨by linarith [ht.1], ht.2⟩)).hasDerivWithinAt
      · rw [interior_Icc]; intro t ht
        have ht' : t ∈ Icc sv (sv + D) := ⟨by linarith [ht.1], ht.2.le⟩
        obtain ⟨-, -, hlow⟩ := h1 t ht'
        have hCt : 0.9999 ≤ (y t).C := hCv.trans (hmon t ht').1
        have hfine := (stretch_bound_phider_aux (u := t - sv) (C := (y t).C) hψ hψ1 hσ hσ1 hD hD1
          (by linarith [ht.1]) (by linarith [ht.2]) hCt (heps t).1).2.2
            (by unfold u0; linarith [ht.1])
        have hCt' : 0.9999 + 0.9963 * (t - sv) ≤ (y t).C := by linarith
        have hX := hpos t (by linarith [ht.1])
        have hq : 1.36054 / (y t).C ≤ 1.3656 * (0.9963 / (0.9999 + 0.9963 * (t - sv))) :=
          calc 1.36054 / (y t).C ≤ 1.36054 / (0.9999 + 0.9963 * (t - sv)) :=
                div_le_div_of_nonneg_left (by norm_num) hX hCt'
            _ ≤ (1.3656 * 0.9963) / (0.9999 + 0.9963 * (t - sv)) :=
                div_le_div_of_nonneg_right (by norm_num) hX.le
            _ = 1.3656 * (0.9963 / (0.9999 + 0.9963 * (t - sv))) := by ring
        linarith
    have hs' : s ∈ Icc (sv + 0.2) (sv + D) := ⟨hs2.le, hs.2⟩
    have h02 : sv + 0.2 ∈ Icc (sv + 0.2) (sv + D) := left_mem_Icc.2 (by linarith [hs.2])
    have hGle := hGm h02 hs' hs2.le
    simp only [hG] at hGle
    have hΦ02 : (y (sv + 0.2)).Φ ≤ 1.8222 := by
      have hb := (h1 (sv + 0.2) (hsub h02)).1
      linarith only [hb, hΦv]
    have hlog : Real.log (0.9999 + 0.9963 * (s - sv)) -
        Real.log (0.9999 + 0.9963 * (sv + 0.2 - sv)) ≤ 0.77 := by
      rw [← Real.log_div (hpos s hs.1).ne' (hpos _ (by linarith)).ne']
      have hratio : (0.9999 + 0.9963 * (s - sv)) / (0.9999 + 0.9963 * (sv + 0.2 - sv)) ≤
          2.12834 := by
        rw [div_le_iff₀ (hpos _ (by linarith))]
        nlinarith [hs.2]
      have hratio0 : 0 < (0.9999 + 0.9963 * (s - sv)) / (0.9999 + 0.9963 * (sv + 0.2 - sv)) :=
        div_pos (hpos s hs.1) (hpos _ (by linarith))
      exact (Real.log_le_log hratio0 hratio).trans stretch_bound_num_aux
    nlinarith [mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 1.3656)]

/-- A continuous function on `[a, b]` bounded by `Bg` has a `C^1` primitive on the whole line with
derivative bounded by `Bg` that stays within `δ Bg` of its values on `[a, b]`. -/
private theorem stretch_bound_extend_aux {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b))
    {Bg : ℝ} (hBg : ∀ s ∈ Icc a b, |g s| ≤ Bg) (c₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ (∀ s ∈ Icc a b, F s = c₀ + ∫ τ in a..s, g τ) ∧
      (∀ s, |deriv F s| ≤ Bg) ∧ ∀ s, ∃ s' ∈ Icc a b, |F s - F s'| ≤ δ * Bg := by
  have hBg0 : 0 ≤ Bg := (abs_nonneg _).trans (hBg a (left_mem_Icc.2 hab.le))
  set gE : ℝ → ℝ := IccExtend hab.le ((Icc a b).domRestrict g) with hgE
  have hgEc : Continuous gE :=
    (continuous_IccExtend_iff.2 (continuousOn_iff_continuous_domRestrict.1 hg))
  have hgEeq : ∀ s ∈ Icc a b, gE s = g s := fun s hs ↦ by
    simp only [hgE]; rw [IccExtend_of_mem _ _ hs]; rfl
  have hgEb : ∀ s, |gE s| ≤ Bg := by
    intro s
    simp only [hgE, IccExtend, Function.comp]
    exact hBg _ (projIcc a b hab.le s).2
  set ρ : ℝ → ℝ := fun s ↦ max 0 (min 1 (min (1 + (s - a) / δ) (1 + (b - s) / δ))) with hρ
  have hρc : Continuous ρ := by simp only [hρ]; fun_prop
  have hρ01 : ∀ s, 0 ≤ ρ s ∧ ρ s ≤ 1 := fun s ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hρ1 : ∀ s ∈ Icc a b, ρ s = 1 := by
    intro s hs
    have h1 : 1 ≤ 1 + (s - a) / δ := by have := div_nonneg (sub_nonneg.2 hs.1) hδ.le; linarith
    have h2 : 1 ≤ 1 + (b - s) / δ := by have := div_nonneg (sub_nonneg.2 hs.2) hδ.le; linarith
    simp only [hρ]; rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]
  have hρ0 : ∀ s, (s ≤ a - δ ∨ b + δ ≤ s) → ρ s = 0 := by
    intro s hs
    simp only [hρ]
    apply max_eq_left
    rcases hs with h | h
    · have : 1 + (s - a) / δ ≤ 0 := by
        have : (s - a) / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
        linarith
      exact (min_le_right _ _).trans ((min_le_left _ _).trans this)
    · have : 1 + (b - s) / δ ≤ 0 := by
        have : (b - s) / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
        linarith
      exact (min_le_right _ _).trans ((min_le_right _ _).trans this)
  set G : ℝ → ℝ := fun s ↦ gE s * ρ s with hG
  have hGc : Continuous G := hgEc.mul hρc
  have hGeq : ∀ s ∈ Icc a b, G s = g s := fun s hs ↦ by
    simp only [hG]; rw [hgEeq s hs, hρ1 s hs, mul_one]
  have hGb : ∀ s, |G s| ≤ Bg := fun s ↦ by
    simp only [hG]; rw [abs_mul, abs_of_nonneg (hρ01 s).1]
    calc |gE s| * ρ s ≤ Bg * 1 := mul_le_mul (hgEb s) (hρ01 s).2 (hρ01 s).1 hBg0
      _ = Bg := mul_one _
  have hG0 : ∀ s, (s ≤ a - δ ∨ b + δ ≤ s) → G s = 0 := fun s hs ↦ by
    simp only [hG]; rw [hρ0 s hs, mul_zero]
  set F : ℝ → ℝ := fun s ↦ c₀ + ∫ τ in a..s, G τ with hF
  have hFd : ∀ s, HasDerivAt F (G s) s := fun s ↦
    ((hGc.integral_hasStrictDerivAt a s).hasDerivAt).const_add c₀
  have hFderiv : deriv F = G := funext fun s ↦ (hFd s).deriv
  have hF1 : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_deriv, hFderiv]
    exact ⟨fun s ↦ (hFd s).differentiableAt, hGc⟩
  refine ⟨F, hF1, fun s hs ↦ ?_, fun s ↦ by rw [hFderiv]; exact hGb s, fun s ↦ ?_⟩
  · simp only [hF]
    congr 1
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [uIcc_of_le hs.1] at hτ
    exact hGeq τ ⟨hτ.1, hτ.2.trans hs.2⟩
  · have hMVT : ∀ u v : ℝ, |F u - F v| ≤ Bg * |u - v| := by
      intro u v
      have hlip : LipschitzWith (Real.toNNReal Bg) F := by
        apply lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hFd s).differentiableAt)
        intro s; rw [hFderiv]
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hBg0]
        exact hGb s
      have := hlip.dist_le_mul u v
      rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hBg0] at this
    have hconst : ∀ u v : ℝ, (∀ τ ∈ uIcc u v, G τ = 0) → F u = F v := by
      intro u v h0
      have h : ∫ τ in a..v, G τ = (∫ τ in a..u, G τ) + ∫ τ in u..v, G τ :=
        (intervalIntegral.integral_add_adjacent_intervals (hGc.intervalIntegrable _ _)
          (hGc.intervalIntegrable _ _)).symm
      have h0' : ∫ τ in u..v, G τ = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun τ hτ ↦ h0 τ hτ)]; simp
      simp only [hF]; rw [h, h0', add_zero]
    rcases le_or_gt s a with hsa | hsa
    · refine ⟨a, left_mem_Icc.2 hab.le, ?_⟩
      rcases le_or_gt s (a - δ) with h1 | h1
      · rw [hconst s (a - δ) (fun τ hτ ↦ hG0 τ (Or.inl (by
            rw [uIcc_of_le h1] at hτ; exact hτ.2)))]
        calc |F (a - δ) - F a| ≤ Bg * |a - δ - a| := hMVT _ _
          _ = δ * Bg := by rw [show a - δ - a = -δ by ring, abs_neg, abs_of_pos hδ]; ring
      · calc |F s - F a| ≤ Bg * |s - a| := hMVT _ _
          _ ≤ Bg * δ := by
            apply mul_le_mul_of_nonneg_left _ hBg0
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            linarith
          _ = δ * Bg := mul_comm _ _
    · rcases le_or_gt s b with hsb | hsb
      · exact ⟨s, ⟨hsa.le, hsb⟩, by simp [mul_nonneg hδ.le hBg0]⟩
      · refine ⟨b, right_mem_Icc.2 hab.le, ?_⟩
        rcases le_or_gt (b + δ) s with h1 | h1
        · rw [hconst s (b + δ) (fun τ hτ ↦ hG0 τ (Or.inr (by
              rw [uIcc_of_ge h1] at hτ; exact hτ.1)))]
          calc |F (b + δ) - F b| ≤ Bg * |b + δ - b| := hMVT _ _
            _ = δ * Bg := by rw [show b + δ - b = δ by ring, abs_of_pos hδ]; ring
        · calc |F s - F b| ≤ Bg * |s - b| := hMVT _ _
            _ ≤ Bg * δ := by
              apply mul_le_mul_of_nonneg_left _ hBg0; rw [abs_of_nonneg (by linarith)]; linarith
            _ = δ * Bg := mul_comm _ _

/-- Two perturbed pre-crossing runs from the same data agree up to the earlier of their crossing
times. -/
theorem stretch_bound_runeq_aux {ψ₀ c₀ Θ₀ w : ℝ} {d : Dressing} (hψ : 0 < ψ₀)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032)
    (R R₀ : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    EqOn R.x R₀.x (Icc 0 (min R.sv R₀.sv)) := by
  set T := min R.sv R₀.sv with hT
  have hT1 : T ≤ R.sv := min_le_left _ _
  have hT2 : T ≤ R₀.sv := min_le_right _ _
  have hc : ContinuousOn R.x (Icc 0 T) := R.solves.1.mono (Icc_subset_Icc le_rfl hT1)
  have hc₀ : ContinuousOn R₀.x (Icc 0 T) := R₀.solves.1.mono (Icc_subset_Icc le_rfl hT2)
  obtain ⟨r₁, hr₁⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.subset_closedBall 0
  obtain ⟨r₂, hr₂⟩ := (isCompact_Icc.image_of_continuousOn hc₀).isBounded.subset_closedBall 0
  set M := max (max r₁ r₂) 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hs₁ : ∀ t ∈ Ioo 0 T, R.x t ∈ {x : St | ‖x‖ ≤ M} := fun t ht ↦ by
    have := hr₁ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hs₂ : ∀ t ∈ Ioo 0 T, R₀.x t ∈ {x : St | ‖x‖ ≤ M} := fun t ht ↦ by
    have := hr₂ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  exact BoussinesqBlowup.Kit.ode_unique_of_eq_left (v := fun t x ↦
      dressedRsField ψ₀ d t (flatControl t) x)
    (s := fun _ ↦ {x : St | ‖x‖ ≤ M})
    (fun t _ ↦ flat_preCrossingRun_exists_lip_aux hψ hM0 (heps t).2.1 (heps t).2.2 (hΛ t))
    hc hc₀ (fun t ht ↦ R.solves.2 t ⟨ht.1, ht.2.trans_le hT1⟩)
    (fun t ht ↦ R₀.solves.2 t ⟨ht.1, ht.2.trans_le hT2⟩) hs₁ hs₂ (by rw [R.init, R₀.init])

/-- A perturbed pre-crossing run crosses after time one, with `C = ψ₀ / tan ψ₀`, positive `Θ`, `V`
and coast slope, `Φ ≥ 1` and `0 < C ≤ 1` at the crossing. -/
theorem stretch_bound_run_aux {ψ₀ c₀ Θ₀ w : ℝ} (hbox : InBox ψ₀ c₀ w ∧ 0 < Θ₀) (d : Dressing)
    (hd : d.IsC1) (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    1 < R.sv ∧ (R.x R.sv).C = ψ₀ / tan ψ₀ ∧ 0 < (R.x R.sv).Θ ∧ 0 < (R.x R.sv).V ∧
      1 ≤ (R.x R.sv).Φ ∧ 0 < dressedCoastSigma ψ₀ d R.sv (R.x R.sv) ∧
      0 < (R.x R.sv).C ∧ (R.x R.sv).C ≤ 1 := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  have hψ1 := hB.ψ₀_le
  obtain ⟨R₀, h1, h2, h3, h4, h5, h6⟩ :=
    flat_preCrossingRun_exists_dressed ψ₀ c₀ Θ₀ w hB hΘ₀ d hd heps hΛ hη
  have heq := stretch_bound_runeq_aux hψ heps hΛ R R₀
  have hsv : R.sv = R₀.sv := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have e : R.x R.sv = R₀.x R.sv := heq ⟨R.sv_pos.le, le_min le_rfl hlt.le⟩
      have := R₀.before R.sv ⟨R.sv_pos.le, hlt⟩
      rw [← e, R.crossing] at this
      exact lt_irrefl _ this
    · have e : R.x R₀.sv = R₀.x R₀.sv := heq ⟨R₀.sv_pos.le, le_min hgt.le le_rfl⟩
      have := R.before R₀.sv ⟨R₀.sv_pos.le, hgt⟩
      rw [e, R₀.crossing] at this
      exact lt_irrefl _ this
  have hx : R.x R.sv = R₀.x R₀.sv := by
    have := heq ⟨R.sv_pos.le, le_min le_rfl (le_of_eq hsv)⟩
    rw [this, hsv]
  have hσ : dressedCoastSigma ψ₀ d R.sv (R.x R.sv) = dressedCoastSigma ψ₀ d R₀.sv (R₀.x R₀.sv) := by
    grind
  have hpi : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  have htan : 0 < tan ψ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hψ hpi
  have htan' : ψ₀ ≤ tan ψ₀ := Real.le_tan hψ.le hpi
  have hCv0 : 0 < ψ₀ / tan ψ₀ := div_pos hψ htan
  have hCv1 : ψ₀ / tan ψ₀ ≤ 1 := (div_le_one htan).2 htan'
  refine ⟨hsv ▸ h1, hx ▸ h2, hx ▸ h3, hx ▸ h4, hx ▸ h5, hσ ▸ h6, ?_, ?_⟩
  · rw [hx, h2]; exact hCv0
  · rw [hx, h2]; exact hCv1

/-- The `C` component of the dressed field is `Φ + η s C`. -/
private theorem stretch_bound_field0_aux (ψ₀ s p : ℝ) (d : Dressing) (x : St) :
    dressedRsField ψ₀ d s p x 0 = x.Φ + d.η s x.C := by rfl

/-- `C` stays below `5.44` along a perturbed run and its hump, and it is matched on both by one
`C^1` curve bounded by `6` with slope at most `3`. -/
theorem stretch_bound (ψ₀ c₀ Θ₀ w : ℝ) (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (d : Dressing) (hd : d.IsC1)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) (D : ℝ) (hD : D ∈ Ioc 0 rbD2) (y : ℝ → St)
    (hy : IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      D R.sv d (R.x R.sv) y) :
    (∀ s ∈ Icc 0 R.sv, |(R.x s).C| ≤ 5.44) ∧ (∀ s ∈ Icc R.sv (R.sv + D), |(y s).C| ≤ 5.44) ∧
    ∃ Cfun : ℝ → ℝ, ContDiff ℝ 1 Cfun ∧ (∀ s, |Cfun s| ≤ 6) ∧ (∀ s, |deriv Cfun s| ≤ 3) ∧
      (∀ s ∈ Icc 0 R.sv, Cfun s = (R.x s).C) ∧ ∀ s ∈ Icc R.sv (R.sv + D), Cfun s = (y s).C := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  have hψ1 := hB.ψ₀_le
  have hψ2 : ψ₀ ≤ 1 / 2 := by linarith
  obtain ⟨-, hrun, hΦsv⟩ :=
    flat_preCrossingRun_exists_dressed_bounds_aux ψ₀ c₀ Θ₀ w hB d heps hΛ hη R
  obtain ⟨-, hCv, -, -, hΦv1, hσ, -, hCv1⟩ := stretch_bound_run_aux ⟨hB, hΘ₀⟩ d hd heps hΛ hη R
  obtain ⟨htan, hτ1, hτ2, -, -⟩ := flat_preCrossingRun_exists_num_aux hψ hψ1
  set σ := dressedCoastSigma ψ₀ d R.sv (R.x R.sv) with hσdef
  set xv := R.x R.sv with hxv
  set sv := R.sv with hsv
  have hD0 : 0 < D := hD.1
  have hD1 : D ≤ 1.558 := hD.2.trans (by unfold rbD2; norm_num)
  have hCv0 : 0.9999 ≤ xv.C := by
    rw [hCv]
    have e : ψ₀ / tan ψ₀ = 1 / (tan ψ₀ / ψ₀) := by field_simp
    rw [e]
    calc (0.9999 : ℝ) ≤ 1 / 1.0001 := by norm_num
      _ ≤ 1 / (tan ψ₀ / ψ₀) := one_div_le_one_div_of_le (by linarith) hτ2
  have hΦv : xv.Φ ≤ 1.55 := hΦsv
  have hσ1 : σ ≤ 1.553 := by
    have e : σ = (xv.Φ + (d.Λ sv * xv.C + d.ηadd sv)) * (tan ψ₀ / ψ₀) := by
      rw [hσdef]; unfold dressedCoastSigma Dressing.η; ring
    rw [e]
    have h1 : d.Λ sv * xv.C ≤ 0.00032 * 1 := by
      calc d.Λ sv * xv.C ≤ |d.Λ sv * xv.C| := le_abs_self _
        _ = |d.Λ sv| * xv.C := by rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ xv.C by linarith)]
        _ ≤ 0.00032 * 1 := mul_le_mul (hΛ sv) hCv1 (by linarith) (by norm_num)
    have h2 : d.ηadd sv ≤ 0.002 := (le_abs_self _).trans (hη sv)
    have h3 : xv.Φ + (d.Λ sv * xv.C + d.ηadd sv) ≤ 1.55232 := by linarith
    have h0 : 0 ≤ xv.Φ + (d.Λ sv * xv.C + d.ηadd sv) := by
      have : 0 < (xv.Φ + (d.Λ sv * xv.C + d.ηadd sv)) * (tan ψ₀ / ψ₀) := e ▸ hσ
      by_contra hneg; push Not at hneg
      have := mul_nonpos_of_nonpos_of_nonneg hneg.le (by linarith : (0 : ℝ) ≤ tan ψ₀ / ψ₀)
      linarith
    calc (xv.Φ + (d.Λ sv * xv.C + d.ηadd sv)) * (tan ψ₀ / ψ₀) ≤ 1.55232 * 1.0001 :=
          mul_le_mul h3 hτ2 (by linarith) (by norm_num)
      _ ≤ 1.553 := by norm_num
  have hmon := flatOverTilt_C_Phi_monotone ψ₀ σ D sv hψ hψ2 hσ.le d heps hΛ hη xv
    (by linarith) hCv1 hΦv1 y hy
  have h1 := stretch_bound_clock1_aux hψ hψ1 heps hΛ hη hσ.le hσ1 hD0 hD1 hy hCv0 hCv1 hΦv1 hΦv hmon
  have h2 := stretch_bound_clock2_aux hψ hψ1 heps hΛ hη hσ.le hσ1 hD0 hD1 hy hCv0 hCv1 hΦv1 hΦv hmon
  have hrunC : ∀ s ∈ Icc 0 sv, |(R.x s).C| ≤ 5.44 := fun s hs ↦ (hrun s hs).1.trans (by norm_num)
  have hotC : ∀ s ∈ Icc sv (sv + D), |(y s).C| ≤ 5.44 := by
    intro s hs
    have hup := (h1 s hs).2.1
    have hlo := (hmon s hs).1
    rw [abs_le]
    constructor <;> linarith only [hup, hlo, hCv0]
  refine ⟨hrunC, hotC, ?_⟩
  obtain ⟨hxc, hxd⟩ := R.solves
  obtain ⟨hy0, hyc, hyd⟩ := hy
  obtain ⟨-, -, -, hΛc1, hηc1⟩ := hd
  set S := sv + D with hS
  have hsv0 : 0 < sv := R.sv_pos
  have hsvS : sv < S := by rw [hS]; linarith
  set g : ℝ → ℝ :=
    fun s ↦ if s ≤ sv then (R.x s).Φ + d.η s (R.x s).C else (y s).Φ + d.η s (y s).C with hg
  set gR : ℝ → ℝ := fun s ↦ (R.x s).Φ + d.η s (R.x s).C with hgR
  set gy : ℝ → ℝ := fun s ↦ (y s).Φ + d.η s (y s).C with hgy
  have hηc : ∀ {f : ℝ → ℝ} {T : Set ℝ}, ContinuousOn f T →
      ContinuousOn (fun s ↦ d.η s (f s)) T := by
    intro f T hf
    unfold Dressing.η
    exact (hΛc1.continuous.continuousOn.mul hf).add hηc1.continuous.continuousOn
  have hgRc : ContinuousOn gR (Icc 0 sv) :=
    ((continuous_apply 1).comp_continuousOn hxc).add
      (hηc ((continuous_apply 0).comp_continuousOn hxc))
  have hgyc : ContinuousOn gy (Icc sv S) :=
    ((continuous_apply 1).comp_continuousOn hyc).add
      (hηc ((continuous_apply 0).comp_continuousOn hyc))
  have hg_run : ∀ s ∈ Icc 0 sv, g s = gR s := fun s hs ↦ by simp only [hg, hgR, ite_eq_left hs.2]
  have hg_ot : ∀ s ∈ Icc sv S, g s = gy s := by grind
  have hgc : ContinuousOn g (Icc 0 S) := by
    have e : Icc 0 S = Icc 0 sv ∪ Icc sv S := (Icc_union_Icc_eq_Icc hsv0.le hsvS.le).symm
    rw [e]
    exact (hgRc.congr hg_run).union_of_isClosed (hgyc.congr hg_ot) isClosed_Icc isClosed_Icc
  have hgb : ∀ s ∈ Icc 0 S, |g s| ≤ 2.88 := by
    intro s hs
    rcases le_or_gt s sv with h | h
    · rw [hg_run s ⟨hs.1, h⟩]; simp only [hgR]; unfold Dressing.η
      obtain ⟨hC1, hΦ0, hΦ1⟩ := hrun s ⟨hs.1, h⟩
      have e1 : |d.Λ s * (R.x s).C| ≤ 0.00032 * 1 := by
        rw [abs_mul]; exact mul_le_mul (hΛ s) hC1 (abs_nonneg _) (by norm_num)
      have e2 := hη s
      rw [abs_le] at e1 e2 ⊢
      constructor <;> linarith
    · have hs' : s ∈ Icc sv S := ⟨h.le, hs.2⟩
      rw [hg_ot s hs']; simp only [hgy]; unfold Dressing.η
      have hΦhi := h2 s hs'
      have hΦlo : 1 ≤ (y s).Φ := hΦv1.trans (hmon s hs').2
      have hClo : 0 ≤ (y s).C := by linarith [(hmon s hs').1]
      have hChi : (y s).C ≤ 5.1 := (h1 s hs').2.1
      have e1 : |d.Λ s * (y s).C| ≤ 0.00032 * 5.1 := by
        rw [abs_mul, abs_of_nonneg hClo]; exact mul_le_mul (hΛ s) hChi hClo (by norm_num)
      have e2 := hη s
      rw [abs_le] at e1 e2 ⊢
      constructor <;> linarith
  obtain ⟨F, hF1, hFint, hFd, hFnear⟩ :=
    stretch_bound_extend_aux (by linarith : (0 : ℝ) < S) hgc hgb ((R.x 0).C)
      (by norm_num : (0 : ℝ) < 0.3)
  have hCRd : ∀ t ∈ Ioo 0 sv, HasDerivAt (fun s ↦ (R.x s).C) (gR t) t := fun t ht ↦ by
    have := (hasDerivAt_pi.1 (hxd t ht)) 0
    rwa [stretch_bound_field0_aux] at this
  have hCyd : ∀ t ∈ Ioo sv S, HasDerivAt (fun s ↦ (y s).C) (gy t) t := fun t ht ↦ by
    have := (hasDerivAt_pi.1 (hyd t ht)) 0
    rw [(flatOverTiltField_lipschitz_apply_aux ψ₀ σ D sv d t (y t)).1] at this
    exact this
  have hCRc : ContinuousOn (fun s ↦ (R.x s).C) (Icc 0 sv) :=
    (continuous_apply 0).comp_continuousOn hxc
  have hCyc : ContinuousOn (fun s ↦ (y s).C) (Icc sv S) :=
    (continuous_apply 0).comp_continuousOn hyc
  have hFrun : ∀ s ∈ Icc 0 sv, F s = (R.x s).C := by
    intro s hs
    rw [hFint s ⟨hs.1, hs.2.trans hsvS.le⟩]
    have hint : ∫ τ in (0 : ℝ)..s, g τ = ∫ τ in (0 : ℝ)..s, gR τ := by
      apply intervalIntegral.integral_congr; intro τ hτ
      rw [uIcc_of_le hs.1] at hτ; exact hg_run τ ⟨hτ.1, hτ.2.trans hs.2⟩
    rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (hCRc.mono (Icc_subset_Icc le_rfl hs.2))
      (fun t ht ↦ hCRd t ⟨ht.1, ht.2.trans_le hs.2⟩)
      ((hgRc.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2)).intervalIntegrable)]
    ring
  have hFot : ∀ s ∈ Icc sv S, F s = (y s).C := by
    intro s hs
    rw [hFint s ⟨hsv0.le.trans hs.1, hs.2⟩]
    have hsplit : ∫ τ in (0 : ℝ)..s, g τ = (∫ τ in (0 : ℝ)..sv, g τ) + ∫ τ in sv..s, g τ :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hgc.mono
          (by rw [uIcc_of_le hsv0.le]; exact Icc_subset_Icc le_rfl hsvS.le)).intervalIntegrable)
        ((hgc.mono
          (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc hsv0.le hs.2)).intervalIntegrable)).symm
    have hrun' := hFrun sv ⟨hsv0.le, le_rfl⟩
    rw [hFint sv ⟨hsv0.le, hsvS.le⟩] at hrun'
    have hint2 : ∫ τ in sv..s, g τ = ∫ τ in sv..s, gy τ := by
      apply intervalIntegral.integral_congr; intro τ hτ
      rw [uIcc_of_le hs.1] at hτ; exact hg_ot τ ⟨hτ.1, hτ.2.trans hs.2⟩
    rw [hsplit, hint2, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hCyc.mono (Icc_subset_Icc le_rfl hs.2)) (fun t ht ↦ hCyd t ⟨ht.1, ht.2.trans_le hs.2⟩)
      ((hgyc.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2)).intervalIntegrable)]
    have : (y sv).C = (R.x sv).C := by rw [hy0]
    linarith
  refine ⟨F, hF1, fun s ↦ ?_, fun s ↦ (hFd s).trans (by norm_num), hFrun, hFot⟩
  obtain ⟨s', hs', hnear⟩ := hFnear s
  have hFs' : |F s'| ≤ 5.1 := by
    rcases le_or_gt s' sv with h | h
    · rw [hFrun s' ⟨hs'.1, h⟩]; exact (hrun s' ⟨hs'.1, h⟩).1.trans (by norm_num)
    · rw [hFot s' ⟨h.le, hs'.2⟩]
      have hlo : 0 ≤ (y s').C := by linarith [(hmon s' ⟨h.le, hs'.2⟩).1]
      rw [abs_of_nonneg hlo]; exact (h1 s' ⟨h.le, hs'.2⟩).2.1
  have := abs_sub_abs_le_abs_sub (F s) (F s')
  linarith

/-- The landing windows of the realized big box at every hump length in the bracket, transferred
from the additive box by folding. -/
theorem realized_overTilt_windows (hW : FlatWindowsDressedBig) (ψ₀ c₀ Θ₀ w : ℝ)
    (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (d : Dressing) (hd : d.IsC1) (hr : d.InRealizedBigBox)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) (D : ℝ)
    (hD : D ∈ Icc (rbZlo (ψ₀ * c₀)) (rbZhi (ψ₀ * c₀))) (y : ℝ → St)
    (hy : IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      D R.sv d (R.x R.sv) y) :
    (y (R.sv + D)).Φ ∈ Icc (2.12 : ℝ) 2.42 ∧ (y (R.sv + D)).C ∈ Icc (3.2 : ℝ) 5.7 ∧
    (y (R.sv + D)).C ∈ Icc (3.90 : ℝ) 4.10 ∧
    arctan (ψ₀ / (y (R.sv + D)).C) / ψ₀ ∈ Icc (0.175 : ℝ) 0.311 ∧
    (∀ s ∈ Icc R.sv (R.sv + D),
      flatBeta ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D (s - R.sv) (y s).C - 1 ≤ 0.35) ∧
    R.sv + D ≤ 3.8 ∧
    4 * dressedCoastSigma ψ₀ d R.sv (R.x R.sv) * D / 27 ∈ Icc (0.305 : ℝ) 0.3275 := by
  have hZlo0 : 0 < rbZlo (ψ₀ * c₀) := by unfold rbZlo; split_ifs <;> norm_num
  have hZhi2 : rbZhi (ψ₀ * c₀) ≤ rbD2 := by unfold rbZhi rbD2; split_ifs <;> norm_num
  have hD0 : D ∈ Ioc 0 rbD2 := ⟨hZlo0.trans_le hD.1, hD.2.trans hZhi2⟩
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hr.eps1 s, hr.eps2 s, hr.eps3 s⟩
  have hη2 : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hr.eta s).trans (by norm_num)
  obtain ⟨-, -, Cfun, hC1, hCb, -, hCR, hCy⟩ :=
    stretch_bound ψ₀ c₀ Θ₀ w hbox d hd heps hr.lam hη2 R D hD0 y hy
  obtain ⟨hfR, hfy, -⟩ := fold_trajectories ψ₀ c₀ Θ₀ w d Cfun
  obtain ⟨R', hx, hsv⟩ := hfR R hCR
  obtain ⟨hmem1, hmem2, -⟩ :=
    fold_mem_box d hd 0.0015 0.00032 1e-10 6 0.002 heps hr.lam hr.eta Cfun hC1 hCb
    (by norm_num)
  have hsv0 : R.sv ∈ Icc 0 R.sv := ⟨le_of_lt R.sv_pos, le_rfl⟩
  have hσ : dressedCoastSigma ψ₀ (d.fold Cfun) R'.sv (R'.x R'.sv) =
      dressedCoastSigma ψ₀ d R.sv (R.x R.sv) := by
    rw [hx, hsv]; exact ((fold_fields ψ₀ 0 0 0 R.sv 0 d Cfun (R.x R.sv) (hCR R.sv hsv0)).2.2).symm
  have hy' : IsFlatOverTiltTrajectory ψ₀
      (dressedCoastSigma ψ₀ (d.fold Cfun) R'.sv (R'.x R'.sv)) D R'.sv
      (d.fold Cfun) (R'.x R'.sv) y := by grind
  have h1 := hW.W1 ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hmem1 hmem2 R' D hD y hy'
  have h3 := hW.W3 ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hmem1 hmem2 R' D hD y hy'
  have hG := hW.GT_hull ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hmem1 hmem2 R' D hD y hy'
  have h2 := hW.W2 ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hmem1 hmem2 R' D hD y hy'
  have h9 := hW.W9 ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hmem1 hmem2 R' D hD y hy'
  have h4 := hW.W4 ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hmem1 hmem2 R' D hD
  have hb := hW.bhat ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hmem1 hmem2 R' D hD
  rw [hsv] at h1 h3 hG h2 h4
  rw [hσ, hsv] at h9
  rw [hσ] at hb
  exact ⟨h1, h3, hG, h2, h9, h4, hb⟩

/-- A continuous function positive at `a` and negative at `b` has a first zero in `(a, b)`, before
which it is positive. -/
private theorem realized_firstRoot_exists_zero_aux {ρ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn ρ (Icc a b))
    (ha : 0 < ρ a) (hb : ρ b < 0) :
    ∃ Dstar ∈ Ioo a b, ρ Dstar = 0 ∧ ∀ D ∈ Ico a Dstar, 0 < ρ D := by
  set Z := {D ∈ Icc a b | ρ D ≤ 0} with hZ
  have hZne : Z.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb.le⟩
  have hZbdd : BddBelow Z := ⟨a, fun D hD ↦ hD.1.1⟩
  have hZcl : IsClosed Z := by
    have : Z = Icc a b ∩ ρ ⁻¹' (Iic 0) := by ext D; simp [hZ, Set.mem_Iic]
    rw [this]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set Dstar := sInf Z with hD
  have hDmem : Dstar ∈ Z := hZcl.csInf_mem hZne hZbdd
  have hDle : ∀ D ∈ Z, Dstar ≤ D := fun D hD ↦ csInf_le hZbdd hD
  have hpos : ∀ D ∈ Ico a Dstar, 0 < ρ D := by
    intro D hD
    by_contra h; push Not at h
    have : D ∈ Z := ⟨⟨hD.1, (hD.2.le.trans hDmem.1.2)⟩, h⟩
    linarith [hDle D this, hD.2]
  have haD : a < Dstar := by grind
  have hzero : ρ Dstar = 0 := by
    rcases eq_or_lt_of_le hDmem.2 with h | h
    · exact h
    · exfalso
      have hcw : ContinuousWithinAt ρ (Icc a b) Dstar := hc Dstar hDmem.1
      have hev : ∀ᶠ D in 𝓝[Icc a b] Dstar, ρ D < 0 :=
        hcw (Iio_mem_nhds h)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨ε, hε, hε'⟩ := hev
      set D := max a (Dstar - ε / 2) with hDdef
      have hD1 : a ≤ D := le_max_left _ _
      have hD2 : D < Dstar := max_lt haD (by linarith)
      have hD3 : dist D Dstar < ε := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
        have : Dstar - ε / 2 ≤ D := le_max_right _ _
        linarith
      have := hε' hD3 ⟨hD1, hD2.le.trans hDmem.1.2⟩
      linarith [hpos D ⟨hD1, hD2⟩]
  have hDb : Dstar < b := by grind
  exact ⟨Dstar, ⟨haD, hDb⟩, hzero, hpos⟩

/-- A perturbed over-tilt trajectory with `C > 0` has a Prüfer angle. -/
private theorem realized_firstRoot_exists_angle_aux {ψ₀ σv D sv : ℝ} {d : Dressing}
    (hd : d.IsC1) {xv : St}
    {y : ℝ → St} (hD : 0 ≤ D) (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y)
    (hC : ∀ s ∈ Icc sv (sv + D), 0 < (y s).C) :
    ∃ ϑ, IsFlatPruferAngle ψ₀ σv D sv d y ϑ := by
  obtain ⟨-, hε₂c, hε₃c, -, -⟩ := hd
  have hyc := hy.2.1
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv (sv + D)) :=
    (continuous_apply 0).comp_continuousOn hyc
  set α : ℝ → ℝ := fun s ↦ (1 + d.ε₂ s) * pruferAlpha ψ₀ (y s).C with hα
  set γ : ℝ → ℝ := fun s ↦
    (1 + d.ε₃ s) * flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C) (y s).C with hγ
  have hαc : ContinuousOn α (Icc sv (sv + D)) := by
    apply (continuousOn_const.add hε₂c.continuous.continuousOn).mul
    unfold pruferAlpha feedDen
    apply continuousOn_const.div (continuousOn_const.add (hCc.pow 2))
    intro s hs
    have h1 := hC s hs
    change ψ₀ ^ 2 + (y s).C ^ 2 ≠ 0
    positivity
  have hβc : ContinuousOn (fun s ↦ flatBeta ψ₀ σv D (s - sv) (y s).C) (Icc sv (sv + D)) := by
    unfold flatBeta flatHump bProfile
    have hH : Continuous flatStep := flatStep_contDiff.continuous
    apply ContinuousOn.add
    · exact ((hCc.mul continuousOn_const).div_const _).mul
        (continuousOn_const.sub ((hH.comp (by fun_prop)).continuousOn))
    · apply ContinuousOn.mul _
          ((hH.comp (by fun_prop : Continuous fun s : ℝ ↦ (s - sv) / u0)).continuousOn)
      apply continuousOn_const.add
      apply ContinuousOn.mul
          (by fun_prop : Continuous fun s : ℝ ↦ σv * (s - sv) * (1 - (s - sv) / D) ^ 2).continuousOn
      exact continuousOn_const.sub
          ((hH.comp (by fun_prop : Continuous fun s : ℝ ↦ ((s - sv) - D + u0) / u0)).continuousOn)
  have hγc : ContinuousOn γ (Icc sv (sv + D)) := by
    apply (continuousOn_const.add hε₃c.continuous.continuousOn).mul
    unfold flatPruferGamma otDen
    apply (hCc.mul (hβc.sub continuousOn_const)).div
    · apply Real.continuous_sqrt.comp_continuousOn
      exact (hCc.pow 2).add (continuousOn_const.mul
          ((continuousOn_const.add (hβc.sub continuousOn_const)).pow 2))
    · intro s hs
      have hCs := hC s hs
      apply ne_of_gt
      apply Real.sqrt_pos.2
      nlinarith [sq_nonneg (ψ₀ * (1 + (flatBeta ψ₀ σv D (s - sv) (y s).C - 1)))]
  obtain ⟨ϑ, h0, hc, hder⟩ :=
    prufer_exists (by linarith : sv ≤ sv + D) hαc hγc (arctan ((y sv).V / (y sv).Θ))
  exact ⟨ϑ, h0, hc, fun s hs ↦ hder s hs⟩

/-- Folding a realized dressing gives a run and a hump of the folded additive dressing with the same
crossing state and coast slope. -/
theorem realized_firstRoot_exists_fold_aux {ψ₀ c₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) {d : Dressing}
    (hd : d.IsC1) {εbar lbar abar ηbar : ℝ}
    (heps : ∀ s, |d.ε₁ s| ≤ εbar ∧ |d.ε₂ s| ≤ εbar ∧ |d.ε₃ s| ≤ εbar) (hΛ : ∀ s, |d.Λ s| ≤ lbar)
    (hη : ∀ s, |d.ηadd s| ≤ abar) (hε15 : εbar ≤ 0.0015) (hl : lbar ≤ 0.00032) (ha : abar ≤ 0.002)
    (hsum : lbar * 6 + abar ≤ ηbar)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) {D : ℝ} (hD : D ∈ Ioc 0 rbD2) {y : ℝ → St}
    (hy : IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      D R.sv d (R.x R.sv) y) :
    ∃ Cfun : ℝ → ℝ, ∃ R' : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl (d.fold Cfun),
      R'.x = R.x ∧ R'.sv = R.sv ∧ (d.fold Cfun).IsC1 ∧ (d.fold Cfun).InAdditiveBox εbar ηbar ∧
      dressedCoastSigma ψ₀ (d.fold Cfun) R'.sv (R'.x R'.sv) =
        dressedCoastSigma ψ₀ d R.sv (R.x R.sv) ∧
      IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ (d.fold Cfun) R'.sv (R'.x R'.sv)) D R'.sv
        (d.fold Cfun) (R'.x R'.sv) y := by
  have heps' : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨(heps s).1.trans hε15, (heps s).2.1.trans hε15, (heps s).2.2.trans hε15⟩
  have hΛ' : ∀ s, |d.Λ s| ≤ 0.00032 := fun s ↦ (hΛ s).trans hl
  have hη' : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hη s).trans ha
  obtain ⟨-, -, Cfun, hC1, hCb, -, hCR, hCy⟩ :=
    stretch_bound ψ₀ c₀ Θ₀ w hbox d hd heps' hΛ' hη' R D hD y hy
  obtain ⟨hfR, hfy, -⟩ := fold_trajectories ψ₀ c₀ Θ₀ w d Cfun
  obtain ⟨R', hx, hsv⟩ := hfR R hCR
  obtain ⟨hmem1, hmem2, -⟩ := fold_mem_box d hd εbar lbar abar 6 ηbar heps hΛ hη Cfun hC1 hCb hsum
  have hsv0 : R.sv ∈ Icc 0 R.sv := ⟨le_of_lt R.sv_pos, le_rfl⟩
  have hσ : dressedCoastSigma ψ₀ (d.fold Cfun) R'.sv (R'.x R'.sv) =
      dressedCoastSigma ψ₀ d R.sv (R.x R.sv) := by
    rw [hx, hsv]; exact ((fold_fields ψ₀ 0 0 0 R.sv 0 d Cfun (R.x R.sv) (hCR R.sv hsv0)).2.2).symm
  have hy' : IsFlatOverTiltTrajectory ψ₀
      (dressedCoastSigma ψ₀ (d.fold Cfun) R'.sv (R'.x R'.sv)) D R'.sv
      (d.fold Cfun) (R'.x R'.sv) y := by grind
  exact ⟨Cfun, R', hx, hsv, hmem1, hmem2, hσ, hy'⟩

/-- The windows of the big additive box transferred to the realized big box: `Θ` stays positive and
the landing value is positive below the bracket and negative at its upper end. -/
theorem realized_firstRoot_exists_transfer_aux (hW : FlatWindowsDressedBig) {ψ₀ c₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) {d : Dressing} (hd : d.IsC1) (hr : d.InRealizedBigBox)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) {D : ℝ} (hD : D ∈ Ioc 0 rbD2) {y : ℝ → St}
    (hy : IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      D R.sv d (R.x R.sv) y) :
    (∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ) ∧
    (D ≤ rbZlo (ψ₀ * c₀) → 0 < (y (R.sv + D)).V / (y (R.sv + D)).Θ) ∧
    (D = rbZhi (ψ₀ * c₀) → (y (R.sv + D)).V / (y (R.sv + D)).Θ < 0) := by
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hr.eps1 s, hr.eps2 s, hr.eps3 s⟩
  obtain ⟨Cfun, R', hx, hsv, hm1, hm2, hσ, hy'⟩ :=
    realized_firstRoot_exists_fold_aux hbox hd heps hr.lam hr.eta
    le_rfl le_rfl (by norm_num) (by norm_num : (0.00032 : ℝ) * 6 + 1e-10 ≤ 0.002) R hD hy
  have ht := hW.thetaPos ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hD y hy'
  rw [hsv] at ht
  refine ⟨ht, fun hle ↦ ?_, fun heq ↦ ?_⟩
  · have hs := (hW.signs ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R').1 D ⟨hD.1, hle⟩ _ ⟨y, hy', rfl⟩
    rwa [hsv] at hs
  · subst heq
    have hs := (hW.signs ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R').2 _ ⟨y, hy', rfl⟩
    rwa [hsv] at hs

/-- An angle above `-π/2` with positive tangent is positive. -/
private theorem realized_firstRoot_exists_tanpos_aux {θ : ℝ} (h1 : -(π / 2) < θ) (ht : 0 < tan θ) :
    0 < θ := by
  by_contra hle; push Not at hle
  have : 0 ≤ tan (-θ) := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  rw [Real.tan_neg] at this; linarith

/-- The landing root of a stage perturbed by a dressing in the realized big box exists and lies
strictly inside the bracket `(rbZlo, rbZhi)`. -/
theorem realized_firstRoot_exists (hW : FlatWindowsDressedBig) (ψ₀ c₀ Θ₀ w : ℝ)
    (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (d : Dressing) (hd : d.IsC1) (hr : d.InRealizedBigBox)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) :
    ∃ Dstar ∈ Ioo (rbZlo (ψ₀ * c₀)) (rbZhi (ψ₀ * c₀)),
      IsFlatFirstRoot ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv) Dstar := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  have hψ1 := hB.ψ₀_le
  have hψ2 : ψ₀ ≤ 1 / 2 := by linarith
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hr.eps1 s, hr.eps2 s, hr.eps3 s⟩
  have hη2 : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hr.eta s).trans (by norm_num)
  obtain ⟨-, -, hΘv, hVv, hΦv, hσ, hCpos, hCle1⟩ :=
    stretch_bound_run_aux ⟨hB, hΘ₀⟩ d hd heps hr.lam hη2 R
  set σ := dressedCoastSigma ψ₀ d R.sv (R.x R.sv) with hσdef
  set Zlo := rbZlo (ψ₀ * c₀) with hZlo
  set Zhi := rbZhi (ψ₀ * c₀) with hZhi
  have hZlo0 : 0 < Zlo := by rw [hZlo]; unfold rbZlo; split_ifs <;> norm_num
  have hZZ : Zlo < Zhi := by rw [hZlo, hZhi]; unfold rbZlo rbZhi; split_ifs <;> norm_num
  have hZhi2 : Zhi ≤ rbD2 := by rw [hZhi]; unfold rbZhi rbD2; split_ifs <;> norm_num
  obtain ⟨Y, hYc, hY⟩ := flatOverTilt_endState_continuous ψ₀ σ R.sv d hd (R.x R.sv) hψ hψ2 hCpos hσ
  have hmono : ∀ D, 0 < D → ∀ y, IsFlatOverTiltTrajectory ψ₀ σ D R.sv d (R.x R.sv) y →
      ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).C := fun D hD y hy s hs ↦
    hCpos.trans_le (flatOverTilt_C_Phi_monotone ψ₀ σ D R.sv hψ hψ2 hσ.le d heps
      hr.lam hη2 (R.x R.sv)
      hCpos hCle1 hΦv y hy s hs).1
  have huniq := (dressedRun_pos_unique ψ₀ c₀ Θ₀ w ⟨hB, hΘ₀⟩ d hd heps hr.lam hη2).2
  set ρ : ℝ → ℝ := fun D ↦ (Y D).V / (Y D).Θ with hρ
  have key : ∀ D ∈ Ioc 0 rbD2, 0 < (Y D).Θ ∧ (D ≤ Zlo → 0 < ρ D) ∧ (D = Zhi → ρ D < 0) := by
    intro D hD
    obtain ⟨y, hy, hYD⟩ := hY D hD.1
    obtain ⟨ht, hp, hn⟩ := realized_firstRoot_exists_transfer_aux hW ⟨hB, hΘ₀⟩ hd hr R hD hy
    simp only [hρ]; rw [hYD]
    exact ⟨ht _ ⟨by linarith [hD.1], le_rfl⟩, hp, hn⟩
  have hρc : ContinuousOn ρ (Icc Zlo Zhi) := by
    have hsub : Icc Zlo Zhi ⊆ Ioi 0 := fun D hD ↦ hZlo0.trans_le hD.1
    apply ContinuousOn.div
    · exact ((continuous_apply 3).comp_continuousOn hYc).mono hsub
    · exact ((continuous_apply 2).comp_continuousOn hYc).mono hsub
    · intro D hD; exact (key D ⟨hZlo0.trans_le hD.1, hD.2.trans hZhi2⟩).1.ne'
  obtain ⟨Dstar, hDI, hzero, hposI⟩ := realized_firstRoot_exists_zero_aux hZZ.le hρc
    ((key Zlo ⟨hZlo0, hZZ.le.trans hZhi2⟩).2.1 le_rfl) ((key Zhi ⟨hZlo0.trans hZZ, hZhi2⟩).2.2 rfl)
  have hD0 : 0 < Dstar := hZlo0.trans hDI.1
  have hD2 : Dstar ≤ rbD2 := hDI.2.le.trans hZhi2
  refine ⟨Dstar, hDI, hD0, ?_, ?_⟩
  · obtain ⟨y, hy, hYD⟩ := hY Dstar hD0
    have hCy := hmono Dstar hD0 y hy
    obtain ⟨ϑ, hϑ⟩ := realized_firstRoot_exists_angle_aux hd hD0.le hy hCy
    have hposΘ := (realized_firstRoot_exists_transfer_aux hW ⟨hB, hΘ₀⟩ hd hr R ⟨hD0, hD2⟩ hy).1
    obtain ⟨hrange, htan⟩ := flat_E1f_angle_slope ψ₀ σ R.sv Dstar d hd (R.x R.sv) hψ hD0
        y ϑ hy hϑ hposΘ
    have ht0 : tan (ϑ (R.sv + Dstar)) = 0 := by grind
    have hϑ0 : ϑ (R.sv + Dstar) = 0 := by
      have h0mem : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact Real.injOn_tan hrange h0mem (by rw [ht0, Real.tan_zero])
    exact ⟨y, ϑ, hy, hϑ, hϑ0.symm⟩
  · intro D hD0' hDlt g hg
    obtain ⟨y', ϑ', hy', hϑ', hg⟩ := hg
    obtain ⟨y, hy, hYD⟩ := hY D hD0'
    have hCy := hmono D hD0' y hy
    have heq : ∀ s ∈ Icc R.sv (R.sv + D), y s = y' s :=
      huniq σ D R.sv (R.x R.sv) y y' hy hy' hσ.le hD0' hCy
    have hDr : D ∈ Ioc 0 rbD2 := ⟨hD0', (hDlt.le.trans hD2)⟩
    have hρpos : 0 < ρ D := by grind
    have hposΘ := (realized_firstRoot_exists_transfer_aux hW ⟨hB, hΘ₀⟩ hd hr R hDr hy).1
    have hposΘ' : ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y' s).Θ := fun s hs ↦ heq s hs ▸ hposΘ s hs
    obtain ⟨hrange, htan⟩ := flat_E1f_angle_slope ψ₀ σ R.sv D d hd (R.x R.sv) hψ hD0' y'
        ϑ' hy' hϑ' hposΘ'
    have hend : y' (R.sv + D) = Y D := by rw [hYD]; exact (heq _ ⟨by linarith, le_rfl⟩).symm
    have htpos : 0 < tan (ϑ' (R.sv + D)) := by grind
    rw [hg]
    exact realized_firstRoot_exists_tanpos_aux hrange.1 htpos

/-- A landing root exists in `(Zlo, Zhi)` when `Θ` stays positive and the landing value is positive
below `Zlo` and negative at `Zhi`. -/
theorem additive_firstRoot_exists_generic_aux {ψ₀ c₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) {d : Dressing}
    (hd : d.IsC1) (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) {Zlo Zhi Dmax : ℝ} (hZlo0 : 0 < Zlo)
    (hZZ : Zlo < Zhi) (hZD : Zhi ≤ Dmax)
    (hΘ : ∀ D ∈ Ioc 0 Dmax, ∀ y : ℝ → St,
      IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d (R.x R.sv) y →
        ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ)
    (hpos : ∀ D ∈ Ioc 0 Zlo, ∀ r,
      FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv) D r → 0 < r)
    (hneg : ∀ r, FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d
      (R.x R.sv) Zhi r → r < 0) :
    ∃ Dstar ∈ Ioo Zlo Zhi,
      IsFlatFirstRoot ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv) Dstar := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  have hψ1 := hB.ψ₀_le
  have hψ2 : ψ₀ ≤ 1 / 2 := by linarith
  obtain ⟨-, -, hΘv, hVv, hΦv, hσ, hCpos, hCle1⟩ :=
    stretch_bound_run_aux ⟨hB, hΘ₀⟩ d hd heps hΛ hη R
  set σ := dressedCoastSigma ψ₀ d R.sv (R.x R.sv) with hσdef
  obtain ⟨Y, hYc, hY⟩ := flatOverTilt_endState_continuous ψ₀ σ R.sv d hd (R.x R.sv) hψ hψ2 hCpos hσ
  have hmono : ∀ D, 0 < D → ∀ y, IsFlatOverTiltTrajectory ψ₀ σ D R.sv d (R.x R.sv) y →
      ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).C := fun D hD y hy s hs ↦
    hCpos.trans_le (flatOverTilt_C_Phi_monotone ψ₀ σ D R.sv hψ hψ2 hσ.le d heps hΛ hη (R.x R.sv)
      hCpos hCle1 hΦv y hy s hs).1
  have huniq := (dressedRun_pos_unique ψ₀ c₀ Θ₀ w ⟨hB, hΘ₀⟩ d hd heps hΛ hη).2
  set ρ : ℝ → ℝ := fun D ↦ (Y D).V / (Y D).Θ with hρ
  have key : ∀ D ∈ Ioc 0 Dmax, 0 < (Y D).Θ ∧ (D ≤ Zlo → 0 < ρ D) ∧ (D = Zhi → ρ D < 0) := by
    intro D hD
    obtain ⟨y, hy, hYD⟩ := hY D hD.1
    refine ⟨?_, fun hle ↦ ?_, fun heq ↦ ?_⟩
    · rw [hYD]; exact hΘ D hD y hy _ ⟨by linarith [hD.1], le_rfl⟩
    · exact hpos D ⟨hD.1, hle⟩ _ ⟨y, hy, by simp only [hρ]; rw [hYD]⟩
    · subst heq; exact hneg _ ⟨y, hy, by simp only [hρ]; rw [hYD]⟩
  have hρc : ContinuousOn ρ (Icc Zlo Zhi) := by
    have hsub : Icc Zlo Zhi ⊆ Ioi 0 := fun D hD ↦ hZlo0.trans_le hD.1
    apply ContinuousOn.div
    · exact ((continuous_apply 3).comp_continuousOn hYc).mono hsub
    · exact ((continuous_apply 2).comp_continuousOn hYc).mono hsub
    · intro D hD; exact (key D ⟨hZlo0.trans_le hD.1, hD.2.trans hZD⟩).1.ne'
  obtain ⟨Dstar, hDI, hzero, hposI⟩ := realized_firstRoot_exists_zero_aux hZZ.le hρc
    ((key Zlo ⟨hZlo0, hZZ.le.trans hZD⟩).2.1 le_rfl) ((key Zhi ⟨hZlo0.trans hZZ, hZD⟩).2.2 rfl)
  have hD0 : 0 < Dstar := hZlo0.trans hDI.1
  have hD2 : Dstar ≤ Dmax := hDI.2.le.trans hZD
  refine ⟨Dstar, hDI, hD0, ?_, ?_⟩
  · obtain ⟨y, hy, hYD⟩ := hY Dstar hD0
    have hCy := hmono Dstar hD0 y hy
    obtain ⟨ϑ, hϑ⟩ := realized_firstRoot_exists_angle_aux hd hD0.le hy hCy
    have hposΘ := hΘ Dstar ⟨hD0, hD2⟩ y hy
    obtain ⟨hrange, htan⟩ := flat_E1f_angle_slope ψ₀ σ R.sv Dstar d hd (R.x R.sv) hψ hD0
        y ϑ hy hϑ hposΘ
    have ht0 : tan (ϑ (R.sv + Dstar)) = 0 := by grind
    have hϑ0 : ϑ (R.sv + Dstar) = 0 := by
      have h0mem : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact Real.injOn_tan hrange h0mem (by rw [ht0, Real.tan_zero])
    exact ⟨y, ϑ, hy, hϑ, hϑ0.symm⟩
  · intro D hD0' hDlt g hg
    obtain ⟨y', ϑ', hy', hϑ', hg⟩ := hg
    obtain ⟨y, hy, hYD⟩ := hY D hD0'
    have hCy := hmono D hD0' y hy
    have heq : ∀ s ∈ Icc R.sv (R.sv + D), y s = y' s :=
      huniq σ D R.sv (R.x R.sv) y y' hy hy' hσ.le hD0' hCy
    have hDr : D ∈ Ioc 0 Dmax := ⟨hD0', (hDlt.le.trans hD2)⟩
    have hρpos : 0 < ρ D := by grind
    have hposΘ' := hΘ D hDr y' hy'
    obtain ⟨hrange, htan⟩ := flat_E1f_angle_slope ψ₀ σ R.sv D d hd (R.x R.sv) hψ hD0' y'
        ϑ' hy' hϑ' hposΘ'
    have hend : y' (R.sv + D) = Y D := by rw [hYD]; exact (heq _ ⟨by linarith, le_rfl⟩).symm
    have htpos : 0 < tan (ϑ' (R.sv + D)) := by grind
    rw [hg]
    exact realized_firstRoot_exists_tanpos_aux hrange.1 htpos

/-- The windows of the small additive box transferred to the realized small box. -/
theorem realized_firstRoot_exists_small_transfer_aux (hW' : FlatWindowsDressedSmall)
    {ψ₀ c₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) {d : Dressing} (hd : d.IsC1) (hr : d.InRealizedSmallBox)
    (R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) {D : ℝ} (hD : D ∈ Ioc 0 rsD2) {y : ℝ → St}
    (hy : IsFlatOverTiltTrajectory ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      D R.sv d (R.x R.sv) y) :
    (∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ) ∧
    (D ≤ rsZlo (ψ₀ * c₀) → 0 < (y (R.sv + D)).V / (y (R.sv + D)).Θ) ∧
    (D = rsZhi (ψ₀ * c₀) → (y (R.sv + D)).V / (y (R.sv + D)).Θ < 0) ∧
    (D ∈ Icc (rsZlo (ψ₀ * c₀)) (rsZhi (ψ₀ * c₀)) →
      (y (R.sv + D)).Φ ∈ Icc (2.12 : ℝ) 2.42 ∧ (y (R.sv + D)).C ∈ Icc (3.2 : ℝ) 5.7 ∧
        arctan (ψ₀ / (y (R.sv + D)).C) / ψ₀ ∈ Icc (0.175 : ℝ) 0.311 ∧
        (∀ s ∈ Icc R.sv (R.sv + D),
          flatBeta ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D (s - R.sv) (y s).C - 1 ≤ 0.35) ∧
        R.sv + D ≤ 3.8) := by
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0008 ∧ |d.ε₂ s| ≤ 0.0008 ∧ |d.ε₃ s| ≤ 0.0008 :=
    fun s ↦ ⟨hr.eps1 s, hr.eps2 s, hr.eps3 s⟩
  have hD2 : rsD2 ≤ rbD2 := by unfold rsD2 rbD2; norm_num
  have hD' : D ∈ Ioc 0 rbD2 := ⟨hD.1, hD.2.trans hD2⟩
  obtain ⟨Cfun, R', hx, hsv, hm1, hm2, hσ, hy'⟩ :=
    realized_firstRoot_exists_fold_aux hbox hd heps hr.lam hr.eta
    (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (4e-12 : ℝ) * 6 + 1e-10 ≤ 0.0002) R hD' hy
  have ht := hW'.thetaPos ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hD y hy'
  rw [hsv] at ht
  refine ⟨ht, fun hle ↦ ?_, fun heq ↦ ?_, fun hDI ↦ ?_⟩
  · have hs := (hW'.signs2 ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R').1 D ⟨hD.1, hle⟩ _ ⟨y, hy', rfl⟩
    rwa [hsv] at hs
  · subst heq
    have hs := (hW'.signs2 ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R').2 _ ⟨y, hy', rfl⟩
    rwa [hsv] at hs
  · have h1 := hW'.W1 ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hDI y hy'
    have h3 := hW'.W3 ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hDI y hy'
    have h2 := hW'.W2 ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hDI y hy'
    have h9 := hW'.W9 ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hDI y hy'
    have h4 := hW'.W4 ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hDI
    rw [hsv] at h1 h3 h2 h4
    rw [hσ, hsv] at h9
    exact ⟨h1, h3, h2, h9, h4⟩

/-- The first root of the landing value is unique. -/
theorem realized_landing_cost_small_root_unique_aux {ψ₀ σv sv : ℝ} {d : Dressing}
    {xv : St} {D₁ D₂ : ℝ}
    (h₁ : IsFlatFirstRoot ψ₀ σv sv d xv D₁) (h₂ : IsFlatFirstRoot ψ₀ σv sv d xv D₂) : D₁ = D₂ := by
  obtain ⟨h10, h1v, h1b⟩ := h₁
  obtain ⟨h20, h2v, h2b⟩ := h₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact lt_irrefl _ (h2b D₁ h10 h 0 h1v)
  · exact lt_irrefl _ (h1b D₂ h20 h 0 h2v)

end BoussinesqBlowup
