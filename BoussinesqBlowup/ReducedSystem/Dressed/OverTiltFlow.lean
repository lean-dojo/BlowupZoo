/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.ODE
import BoussinesqBlowup.ReducedSystem.Prufer
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.ReducedSystem.Dressed.OverTiltFlow.WindowField

/-!
# Continuity of the over-tilt flow and hold trajectories

The end state of the over-tilt window is Lipschitz in the hump length on `[Dlo, Dhi]`, so it
depends continuously on the hump length (`flatOverTilt_endState_continuous`). The dressed hold
field is Lipschitz and bounded on `{C ≥ c, ‖x‖ ≤ B}`, which with a priori bounds gives a hold
trajectory from every start for all later times (`holdTrajectory_exists`). The Prüfer angle at the
end of the window gives the landing slope (`flat_E1f_angle_slope`). The window field estimates and
the existence of window trajectories are in
`BoussinesqBlowup.ReducedSystem.Dressed.OverTiltFlow.WindowField`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff
namespace BoussinesqBlowup
namespace ReducedSystem

/-- A lower bound for the window denominator along a trajectory that keeps `C ≥ C(sv) / 2` up to
`sv + δs`. The bound is `min (C(sv) / 2) (ψ₀ flatStep (δs / u0) / √(1 + ψ₀ ^ 2 (tan ψ₀ / ψ₀) ^ 2))`,
from `C` before `sv + δs` and from the blend after it. -/
private theorem flatOverTilt_endState_continuous_denm_aux {ψ₀ σv D' sv δs t : ℝ}
    {xv : St} {y : ℝ → St}
    (hψ : 0 < ψ₀) (hτ0 : 0 ≤ tan ψ₀ / ψ₀) (hσ : 0 ≤ σv) (hδs : 0 < δs)
    (hc : t ≤ sv + δs → xv.C / 2 ≤ (y t).C) :
    min (xv.C / 2) (ψ₀ * flatStep (δs / u0) / Real.sqrt (1 + ψ₀ ^ 2 * (tan ψ₀ / ψ₀) ^ 2))
      ≤ otDen ψ₀ (flatBeta ψ₀ σv D' (t - sv) (y t).C - 1) (y t).C := by
  rcases le_or_gt t (sv + δs) with h | h
  · calc _ ≤ xv.C / 2 := min_le_left _ _
      _ ≤ (y t).C := hc h
      _ ≤ |(y t).C| := le_abs_self _
      _ ≤ _ := flatOverTiltField_lipschitz_absC_aux ψ₀ _ _
  · calc _ ≤ ψ₀ * flatStep (δs / u0) /
          Real.sqrt (1 + ψ₀ ^ 2 * (tan ψ₀ / ψ₀) ^ 2) := min_le_right _ _
      _ ≤ _ := flatOverTilt_endState_continuous_dengen_aux hψ hτ0 hσ hδs.le (by linarith) _

/-- The end state of the window is Lipschitz in the hump length on `[Dlo, Dhi]`. Some `Kbig` bounds
the distance between the end states of two trajectories by `Kbig * |D₁ - D₂|`. The trajectories must
be bounded by `Mtot` and keep `C ≥ C(sv) / 2` on `[sv, sv + δs]` with `δs ≤ Dlo`. -/
private theorem flatOverTilt_endState_continuous_locLip_aux {ψ₀ σv sv Dlo Dhi δs Mtot E Λb ηb : ℝ}
    {d : Dressing}
    {xv : St} (hd : d.IsC1) (hψ : 0 < ψ₀) (hψ' : ψ₀ < π / 2) (hτ0 : 0 ≤ tan ψ₀ / ψ₀) (hσ : 0 ≤ σv)
    (hC : 0 < xv.C) (hDlo : 0 < Dlo) (hDlohi : Dlo ≤ Dhi) (hδs : 0 < δs) (hδsD : δs ≤ Dlo)
    (hMtot : 0 ≤ Mtot)
    (hE : ∀ s ∈ Icc sv (sv + Dhi), |1 + d.ε₁ s| ≤ E ∧ |1 + d.ε₂ s| ≤ E ∧ |1 + d.ε₃ s| ≤ E ∧
      |d.Λ s| ≤ Λb ∧ |d.ηadd s| ≤ ηb) (hE0 : 0 ≤ E) (hΛb0 : 0 ≤ Λb) (hηb0 : 0 ≤ ηb) :
    ∃ Kbig : ℝ, ∀ D₁ D₂ : ℝ, ∀ y₁ y₂ : ℝ → St, Dlo ≤ D₁ → D₁ ≤ Dhi → Dlo ≤ D₂ → D₂ ≤ Dhi →
      IsFlatOverTiltTrajectory ψ₀ σv D₁ sv d xv y₁ → IsFlatOverTiltTrajectory ψ₀ σv D₂ sv d xv y₂ →
      (∀ s ∈ Icc sv (sv + D₁), ‖y₁ s‖ ≤ Mtot) → (∀ s ∈ Icc sv (sv + D₂), ‖y₂ s‖ ≤ Mtot) →
      (∀ s ∈ Icc sv (sv + δs), xv.C / 2 ≤ (y₁ s).C) →
          (∀ s ∈ Icc sv (sv + δs), xv.C / 2 ≤ (y₂ s).C) →
      dist (y₁ (sv + D₁)) (y₂ (sv + D₂)) ≤ Kbig * |D₁ - D₂| := by
  set τ := tan ψ₀ / ψ₀
  set m := min (xv.C / 2) (ψ₀ * flatStep (δs / u0) / Real.sqrt (1 + ψ₀ ^ 2 * τ ^ 2))
  have hmpos : 0 < m := by
    have h1 : 0 < flatStep (δs / u0) :=
      flatOverTiltField_lipschitz_step_pos_aux (div_pos hδs (by unfold u0; norm_num))
    exact lt_min (by linarith) (by positivity)
  set Kf : ℝ → ℝ := fun D ↦ (1 + Λb) + E * (2 / (m * ψ₀) * (1 + ψ₀ * τ))
    + E * (1 / ψ₀ ^ 2 + 2 * Mtot ^ 2 / ψ₀ ^ 4)
    + E * (2 / m * (1 + ψ₀ * τ) * (2 + τ * Mtot + 4 * σv * D / 27) * Mtot
      + τ * Mtot + (2 + τ * Mtot + 4 * σv * D / 27)) with hKf
  set Lf : ℝ → ℝ := fun D ↦ (Mtot + Λb * Mtot + ηb) + E / ψ₀ + E * Mtot / ψ₀ ^ 2
    + E * (2 + τ * Mtot + 4 * σv * D / 27) * Mtot with hLf
  set LD := E * (2 / m + 2 / m * ψ₀ * (2 + τ * Mtot + 4 * σv * Dhi / 27) * Mtot + Mtot)
    * (σv * Dhi * (2 * Dhi / Dlo ^ 2 + Real.exp (-4) / flatZ / u0)) with hLD
  have hKmono : ∀ D, 0 ≤ D → D ≤ Dhi → 0 ≤ Kf D ∧ Kf D ≤ Kf Dhi := by
    intro D hD0 hDD
    have hBm : 2 + τ * Mtot + 4 * σv * D / 27 ≤ 2 + τ * Mtot + 4 * σv * Dhi / 27 := by nlinarith
    constructor
    · simp only [hKf]; positivity
    · simp only [hKf]
      have h1 : 2 / m * (1 + ψ₀ * τ) * (2 + τ * Mtot + 4 * σv * D / 27) * Mtot
          ≤ 2 / m * (1 + ψ₀ * τ) * (2 + τ * Mtot + 4 * σv * Dhi / 27) * Mtot :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBm (by positivity)) hMtot
      nlinarith [mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add h1 (le_refl (τ * Mtot))) hBm) hE0]
  have hLmono : ∀ D, 0 ≤ D → D ≤ Dhi → 0 ≤ Lf D ∧ Lf D ≤ Lf Dhi := by
    intro D hD0 hDD
    have hBm : 2 + τ * Mtot + 4 * σv * D / 27 ≤ 2 + τ * Mtot + 4 * σv * Dhi / 27 := by nlinarith
    constructor
    · simp only [hLf]; positivity
    · simp only [hLf]
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBm hMtot) hE0]
  have hLD0 : 0 ≤ LD := by
    have := flatZ_pos; have : (0 : ℝ) < u0 := by unfold u0; norm_num
    have : 0 < Dhi := by linarith
    simp only [hLD]; positivity
  have hDhi0 : 0 < Dhi := by linarith
  refine ⟨(2 * Lf Dhi + LD * Dhi) * Real.exp (Kf Dhi * Dhi), ?_⟩
  intro D₁ D₂ y₁ y₂ hD₁ hD₁' hD₂ hD₂' hy₁ hy₂ hb₁ hb₂ hc₁ hc₂
  obtain ⟨hy₁0, hy₁c, hy₁d⟩ := hy₁
  obtain ⟨hy₂0, hy₂c, hy₂d⟩ := hy₂
  have hD₁pos : 0 < D₁ := by linarith
  have hD₂pos : 0 < D₂ := by linarith
  obtain ⟨-, -, hlip₁⟩ := flatOverTiltField_lipschitz ψ₀ σv D₁ sv d hd hψ hψ' hσ hD₁pos
  obtain ⟨-, -, hlip₂⟩ := flatOverTiltField_lipschitz ψ₀ σv D₂ sv d hd hψ hψ' hσ hD₂pos
  have hden₁ : ∀ D', ∀ t ∈ Icc sv (sv + D₁), m ≤
      otDen ψ₀ (flatBeta ψ₀ σv D' (t - sv) (y₁ t).C - 1) (y₁ t).C :=
    fun D' t ht ↦ flatOverTilt_endState_continuous_denm_aux hψ hτ0 hσ hδs
      (fun h ↦ hc₁ t ⟨ht.1, h⟩)
  have hden₂ : ∀ D', ∀ t ∈ Icc sv (sv + D₂), m ≤
      otDen ψ₀ (flatBeta ψ₀ σv D' (t - sv) (y₂ t).C - 1) (y₂ t).C :=
    fun D' t ht ↦ flatOverTilt_endState_continuous_denm_aux hψ hτ0 hσ hδs
      (fun h ↦ hc₂ t ⟨ht.1, h⟩)
  have hv₁ : ∀ t ∈ Icc sv (sv + D₁), LipschitzOnWith (Real.toNNReal (Kf D₁))
      (flatOverTiltField ψ₀ σv D₁ sv d t)
      {x : St | ‖x‖ ≤ Mtot ∧ m ≤ otDen ψ₀ (flatBeta ψ₀ σv D₁ (t - sv) x.C - 1) x.C} := by
    intro t ht
    have htI : t ∈ Icc sv (sv + Dhi) := ⟨ht.1, by linarith [ht.2]⟩
    exact (hlip₁ t ht Mtot m E Λb ηb hMtot hmpos (hE t htI).1 (hE t htI).2.1 (hE t htI).2.2.1
      (hE t htI).2.2.2.1 (hE t htI).2.2.2.2 _ (fun x hx ↦ hx)).1
  have hv₂ : ∀ t ∈ Icc sv (sv + D₂), LipschitzOnWith (Real.toNNReal (Kf D₂))
      (flatOverTiltField ψ₀ σv D₂ sv d t)
      {x : St | ‖x‖ ≤ Mtot ∧ m ≤ otDen ψ₀ (flatBeta ψ₀ σv D₂ (t - sv) x.C - 1) x.C} := by
    intro t ht
    have htI : t ∈ Icc sv (sv + Dhi) := ⟨ht.1, by linarith [ht.2]⟩
    exact (hlip₂ t ht Mtot m E Λb ηb hMtot hmpos (hE t htI).1 (hE t htI).2.1 (hE t htI).2.2.1
      (hE t htI).2.2.2.1 (hE t htI).2.2.2.2 _ (fun x hx ↦ hx)).1
  have hbd₁ : ∀ t ∈ Icc sv (sv + D₁), ∀ x : St, ‖x‖ ≤ Mtot →
      m ≤ otDen ψ₀ (flatBeta ψ₀ σv D₁ (t - sv) x.C - 1) x.C →
      ‖flatOverTiltField ψ₀ σv D₁ sv d t x‖ ≤ Lf D₁ := by
    intro t ht x hx1 hx2
    have htI : t ∈ Icc sv (sv + Dhi) := ⟨ht.1, by linarith [ht.2]⟩
    exact (hlip₁ t ht Mtot m E Λb ηb hMtot hmpos (hE t htI).1 (hE t htI).2.1 (hE t htI).2.2.1
      (hE t htI).2.2.2.1 (hE t htI).2.2.2.2
      {x : St | ‖x‖ ≤ Mtot ∧ m ≤ otDen ψ₀ (flatBeta ψ₀ σv D₁ (t - sv) x.C - 1) x.C}
      (fun x hx ↦ hx)).2 x ⟨hx1, hx2⟩
  have hbd₂ : ∀ t ∈ Icc sv (sv + D₂), ∀ x : St, ‖x‖ ≤ Mtot →
      m ≤ otDen ψ₀ (flatBeta ψ₀ σv D₂ (t - sv) x.C - 1) x.C →
      ‖flatOverTiltField ψ₀ σv D₂ sv d t x‖ ≤ Lf D₂ := by
    intro t ht x hx1 hx2
    have htI : t ∈ Icc sv (sv + Dhi) := ⟨ht.1, by linarith [ht.2]⟩
    exact (hlip₂ t ht Mtot m E Λb ηb hMtot hmpos (hE t htI).1 (hE t htI).2.1 (hE t htI).2.2.1
      (hE t htI).2.2.2.1 (hE t htI).2.2.2.2
      {x : St | ‖x‖ ≤ Mtot ∧ m ≤ otDen ψ₀ (flatBeta ψ₀ σv D₂ (t - sv) x.C - 1) x.C}
      (fun x hx ↦ hx)).2 x ⟨hx1, hx2⟩
  obtain ⟨hK₁0, hK₁m⟩ := hKmono D₁ hD₁pos.le hD₁'
  have hexp : ∀ K x : ℝ, 0 ≤ K → K ≤ Kf Dhi → 0 ≤ x → x ≤ Dhi →
      Real.exp (K * x) ≤ Real.exp (Kf Dhi * Dhi) := fun K x hK0 hKm hx0 hxm ↦
    Real.exp_le_exp.mpr (mul_le_mul hKm hxm hx0 (hK0.trans hKm))
  set Dm := min D₁ D₂ with hDm
  have hDm₁ : Dm ≤ D₁ := min_le_left _ _
  have hDm₂ : Dm ≤ D₂ := min_le_right _ _
  have hDmlo : Dlo ≤ Dm := le_min hD₁ hD₂
  have hDmpos : 0 < Dm := by linarith
  have hgap : dist (y₁ (sv + Dm)) (y₂ (sv + Dm)) ≤
      LD * |D₁ - D₂| * Dhi * Real.exp (Kf Dhi * Dhi) := by
    have h := BoussinesqBlowup.Kit.dist_le_of_fields
      (v := fun t x ↦ flatOverTiltField ψ₀ σv D₁ sv d t x)
      (w := fun t x ↦ flatOverTiltField ψ₀ σv D₂ sv d t x)
      (s := fun t ↦ {x : St | ‖x‖ ≤ Mtot ∧ m ≤ otDen ψ₀ (flatBeta ψ₀ σv D₁ (t - sv) x.C - 1) x.C})
      (K := Real.toNNReal (Kf D₁)) (δ := LD * |D₁ - D₂|) (f := y₁) (g := y₂)
        (a := sv) (b := sv + Dm)
      (fun t ht ↦ hv₁ t ⟨ht.1.le, by linarith [ht.2]⟩)
      (hy₁c.mono (Icc_subset_Icc le_rfl (by linarith)))
        (hy₂c.mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun t ht ↦ hy₁d t ⟨ht.1, by linarith [ht.2]⟩) (fun t ht ↦ hy₂d t ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht ↦ ⟨hb₁ t ⟨ht.1.le, by linarith [ht.2]⟩, hden₁ D₁ t ⟨ht.1.le, by linarith [ht.2]⟩⟩)
      (fun t ht ↦ ⟨hb₂ t ⟨ht.1.le, by linarith [ht.2]⟩, hden₂ D₁ t ⟨ht.1.le, by linarith [ht.2]⟩⟩)
      (fun t ht ↦ by
        have htI : t ∈ Icc sv (sv + Dhi) := ⟨ht.1.le, by linarith [ht.2]⟩
        exact flatOverTilt_endState_continuous_fieldD_aux (Dlo := Dlo)
            (Dup := Dhi) hψ hτ0 hσ hDlo hD₁ hD₂
          hD₁' hD₂' hMtot hmpos ht.1.le (by linarith [ht.2]) (by linarith [ht.2]) (hE t htI).1
          (hE t htI).2.2.1 (hb₂ t ⟨ht.1.le, by linarith [ht.2]⟩)
            (hden₂ D₁ t ⟨ht.1.le, by linarith [ht.2]⟩)
          (hden₂ D₂ t ⟨ht.1.le, by linarith [ht.2]⟩))
      (sv + Dm) (right_mem_Icc.mpr (by linarith))
    rw [hy₁0, hy₂0, dist_self, add_sub_cancel_left, Real.coe_toNNReal _ hK₁0] at h
    refine h.trans ((PDE.Analysis.ODE.gronwallBound_le_add_mul_exp hK₁0 (by positivity)).trans ?_)
    rw [zero_add]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (hexp _ _ hK₁0 hK₁m hDmpos.le (by linarith)) (Real.exp_pos _).le (by positivity)
  have htail : ∀ D : ℝ, ∀ y : ℝ → St, 0 < D → D ≤ Dhi → Dm ≤ D → D - Dm ≤ abs (D₁ - D₂) →
      ContinuousOn y (Icc sv (sv + D)) →
      (∀ t ∈ Ioo sv (sv + D), HasDerivAt y (flatOverTiltField ψ₀ σv D sv d t (y t)) t) →
      (∀ s ∈ Icc sv (sv + D), ‖y s‖ ≤ Mtot) →
      (∀ t ∈ Icc sv (sv + D), LipschitzOnWith (Real.toNNReal (Kf D))
        (flatOverTiltField ψ₀ σv D sv d t)
        {x : St | ‖x‖ ≤ Mtot ∧ m ≤ otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) x.C - 1) x.C}) →
      (∀ t ∈ Icc sv (sv + D), ∀ x : St, ‖x‖ ≤ Mtot →
        m ≤ otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) x.C - 1) x.C →
        ‖flatOverTiltField ψ₀ σv D sv d t x‖ ≤ Lf D) →
      (∀ D', ∀ t ∈ Icc sv (sv + D), m ≤ otDen ψ₀ (flatBeta ψ₀ σv D' (t - sv) (y t).C - 1) (y t).C) →
      dist (y (sv + D)) (y (sv + Dm)) ≤ Lf Dhi * |D₁ - D₂| * Real.exp (Kf Dhi * Dhi) := by
    intro D y hD0 hDhi' hDmD hDD hyc hyd hb hv hbd hdn
    obtain ⟨hK0, hKm⟩ := hKmono D hD0.le hDhi'
    obtain ⟨hL0, hLm⟩ := hLmono D hD0.le hDhi'
    have hdenc : ∀ t ∈ Icc (sv + Dm) (sv + D),
        m ≤ otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y (sv + Dm)).C - 1) (y (sv + Dm)).C := by
      intro t ht
      calc m ≤ ψ₀ * flatStep (δs / u0) / Real.sqrt (1 + ψ₀ ^ 2 * τ ^ 2) := min_le_right _ _
        _ ≤ _ := flatOverTilt_endState_continuous_dengen_aux hψ hτ0 hσ hδs.le (by linarith [ht.1]) _
    have h := BoussinesqBlowup.Kit.dist_le_of_fields
      (v := fun t x ↦ flatOverTiltField ψ₀ σv D sv d t x) (w := fun _ _ ↦ (0 : St))
      (s := fun t ↦ {x : St | ‖x‖ ≤ Mtot ∧ m ≤ otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) x.C - 1) x.C})
      (K := Real.toNNReal (Kf D)) (δ := Lf D) (f := y) (g := fun _ ↦ y (sv + Dm))
        (a := sv + Dm) (b := sv + D)
      (fun t ht ↦ hv t ⟨by linarith [ht.1], ht.2.le⟩)
      (hyc.mono (Icc_subset_Icc (by linarith) le_rfl)) continuousOn_const
      (fun t ht ↦ hyd t ⟨by linarith [ht.1], ht.2⟩) (fun t _ ↦ hasDerivAt_const t _)
      (fun t ht ↦ ⟨hb t ⟨by linarith [ht.1], ht.2.le⟩, hdn D t ⟨by linarith [ht.1], ht.2.le⟩⟩)
      (fun t ht ↦ ⟨hb (sv + Dm) ⟨by linarith, by linarith⟩, hdenc t ⟨ht.1.le, ht.2.le⟩⟩)
      (fun t ht ↦ by
        rw [sub_zero]
        exact hbd t ⟨by linarith [ht.1], ht.2.le⟩ _ (hb (sv + Dm) ⟨by linarith, by linarith⟩)
          (hdenc t ⟨ht.1.le, ht.2.le⟩))
      (sv + D) (right_mem_Icc.mpr (by linarith))
    rw [dist_self, Real.coe_toNNReal _ hK0, show sv + D - (sv + Dm) = D - Dm by ring] at h
    refine h.trans ((PDE.Analysis.ODE.gronwallBound_le_add_mul_exp hK0 hL0).trans ?_)
    rw [zero_add]
    exact mul_le_mul (mul_le_mul hLm hDD (by linarith) (hL0.trans hLm))
      (hexp _ _ hK0 hKm (by linarith) (by linarith)) (Real.exp_pos _).le (by positivity)
  have hDD₁ : D₁ - Dm ≤ |D₁ - D₂| := by
    rcases le_total D₁ D₂ with h12 | h12
    · rw [hDm, min_eq_left h12, sub_self]; exact abs_nonneg _
    · rw [hDm, min_eq_right h12]; exact le_abs_self _
  have hDD₂ : D₂ - Dm ≤ |D₁ - D₂| := by
    rcases le_total D₁ D₂ with h12 | h12
    · rw [hDm, min_eq_left h12, abs_sub_comm]; exact le_abs_self _
    · rw [hDm, min_eq_right h12, sub_self]; exact abs_nonneg _
  have ht₁ := htail D₁ y₁ hD₁pos hD₁' hDm₁ hDD₁ hy₁c hy₁d hb₁ hv₁ hbd₁ hden₁
  have ht₂ := htail D₂ y₂ hD₂pos hD₂' hDm₂ hDD₂ hy₂c hy₂d hb₂ hv₂ hbd₂ hden₂
  calc dist (y₁ (sv + D₁)) (y₂ (sv + D₂))
      ≤ dist (y₁ (sv + D₁)) (y₁ (sv + Dm)) + dist (y₁ (sv + Dm)) (y₂ (sv + Dm))
        + dist (y₂ (sv + Dm)) (y₂ (sv + D₂)) := dist_triangle4 _ _ _ _
    _ ≤ Lf Dhi * |D₁ - D₂| * Real.exp (Kf Dhi * Dhi) + LD * |D₁ -
        D₂| * Dhi * Real.exp (Kf Dhi * Dhi)
        + Lf Dhi * |D₁ - D₂| * Real.exp (Kf Dhi * Dhi) := by
          rw [dist_comm (y₂ (sv + Dm))]; exact add_le_add (add_le_add ht₁ hgap) ht₂
    _ = (2 * Lf Dhi + LD * Dhi) * Real.exp (Kf Dhi * Dhi) * |D₁ - D₂| := by ring

/-- The end state of the over-tilt window depends continuously on the hump length. For a `C^1`
dressing, `0 < ψ₀ ≤ 1 / 2`, a crossing state with `C > 0` and `σv > 0`, some `Y` continuous on
`(0, ∞)` has the following property. For every `D > 0` there is a window trajectory `y` of length
`D` with `Y D = y (sv + D)`.

The landing root comes from this continuity by the intermediate value theorem. -/
theorem flatOverTilt_endState_continuous (ψ₀ σv sv : ℝ) (d : Dressing) (hd : d.IsC1) (xv : St)
    (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 2) (hC : 0 < xv.C) (hσ : 0 < σv) :
    ∃ Y : ℝ → St, ContinuousOn Y (Ioi 0) ∧
      ∀ D, 0 < D → ∃ y, IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y ∧ Y D = y (sv + D) := by
  have hψpi : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  have hτ0 : 0 ≤ tan ψ₀ / ψ₀ :=
    div_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hψ.le hψpi.le) hψ.le
  have hbd : ∀ T : ℝ, ∃ E Λb ηb : ℝ, 0 ≤ E ∧ 0 ≤ Λb ∧ 0 ≤ ηb ∧ ∀ s ∈ Icc sv (sv + T),
      |1 + d.ε₁ s| ≤ E ∧ |1 + d.ε₂ s| ≤ E ∧ |1 + d.ε₃ s| ≤ E ∧ |d.Λ s| ≤ Λb ∧ |d.ηadd s| ≤ ηb := by
    intro T
    obtain ⟨h1c, h2c, h3c, h4c, h5c⟩ := hd
    obtain ⟨E₁, hE₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_const.add h1c.continuous).continuousOn (s := Icc sv (sv + T)) : ContinuousOn
        (fun s ↦ (1 : ℝ) + d.ε₁ s) _)
    obtain ⟨E₂, hE₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_const.add h2c.continuous).continuousOn (s := Icc sv (sv + T)) : ContinuousOn
        (fun s ↦ (1 : ℝ) + d.ε₂ s) _)
    obtain ⟨E₃, hE₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_const.add h3c.continuous).continuousOn (s := Icc sv (sv + T)) : ContinuousOn
        (fun s ↦ (1 : ℝ) + d.ε₃ s) _)
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (h4c.continuous.continuousOn (s := Icc sv (sv + T)))
    obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (h5c.continuous.continuousOn (s := Icc sv (sv + T)))
    refine ⟨|E₁| + |E₂| + |E₃|, |L|, |H|, by positivity, abs_nonneg _, abs_nonneg _, fun s hs ↦
        ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · have h := hE₁ s hs; simp only [Pi.add_apply, Real.norm_eq_abs] at h
      linarith [le_abs_self E₁, abs_nonneg E₂, abs_nonneg E₃]
    · have h := hE₂ s hs; simp only [Pi.add_apply, Real.norm_eq_abs] at h
      linarith [le_abs_self E₂, abs_nonneg E₁, abs_nonneg E₃]
    · have h := hE₃ s hs; simp only [Pi.add_apply, Real.norm_eq_abs] at h
      linarith [le_abs_self E₃, abs_nonneg E₁, abs_nonneg E₂]
    · have := hL s hs; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
    · have := hH s hs; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
  have hpk : ∀ Dhi : ℝ, 0 < Dhi → ∃ δ Mtot E Λb ηb : ℝ, 0 < δ ∧ 0 ≤ Mtot ∧ 0 ≤ E ∧ 0 ≤ Λb ∧ 0 ≤ ηb ∧
      (∀ s ∈ Icc sv (sv + Dhi), |1 + d.ε₁ s| ≤ E ∧ |1 + d.ε₂ s| ≤ E ∧ |1 + d.ε₃ s| ≤ E ∧
        |d.Λ s| ≤ Λb ∧ |d.ηadd s| ≤ ηb) ∧
      ∀ D ∈ Ioc 0 Dhi, ∃ y : ℝ → St, IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y ∧
        (∀ s ∈ Icc sv (sv + D), ‖y s‖ ≤ Mtot) ∧ ∀ s ∈ Icc sv (sv + min δ D),
            xv.C / 2 ≤ (y s).C := by
    intro Dhi hDhi
    obtain ⟨E, Λb, ηb, hE0, hΛb0, hηb0, hE⟩ := hbd Dhi
    obtain ⟨δ, hδ, Mtot, hM⟩ :=
      flatOverTilt_endState_continuous_exists_aux hd hψ hψpi hτ0 hσ.le hC hDhi
      hE hE0 hΛb0 hηb0
    obtain ⟨y, -, hyb, -⟩ := hM Dhi ⟨hDhi, le_rfl⟩
    exact ⟨δ, Mtot, E, Λb, ηb, hδ, (norm_nonneg _).trans (hyb sv (left_mem_Icc.mpr (by linarith))),
      hE0, hΛb0, hηb0, hE, hM⟩
  choose δf Mf Ef Λf ηf hpk' using hpk
  have htraj : ∀ (Dhi : ℝ) (h : 0 < Dhi) (D : ℝ), D ∈ Ioc 0 Dhi → ∃ y : ℝ → St,
      IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y ∧ (∀ s ∈ Icc sv (sv + D), ‖y s‖ ≤ Mf Dhi h) ∧
      ∀ s ∈ Icc sv (sv + min (δf Dhi h) D), xv.C / 2 ≤ (y s).C :=
    fun Dhi h D hD ↦ (hpk' Dhi h).2.2.2.2.2.2 D hD
  choose yf hyf using htraj
  have key : ∀ (D₁ : ℝ) (h₁ : 0 < D₁) (D₂ : ℝ) (h₂ : 0 < D₂) (D : ℝ) (hD : 0 < D) (hD₁ : D ≤ D₁)
      (hD₂ : D ≤ D₂),
      EqOn (yf D₁ h₁ D ⟨hD, hD₁⟩) (yf D₂ h₂ D ⟨hD, hD₂⟩) (Icc sv (sv + D)) := by
    intro D₁ h₁ D₂ h₂ D hD hD₁ hD₂
    obtain ⟨⟨hA0, hAc, hAd⟩, hAb, hAC⟩ := hyf D₁ h₁ D ⟨hD, hD₁⟩
    obtain ⟨⟨hB0, hBc, hBd⟩, hBb, hBC⟩ := hyf D₂ h₂ D ⟨hD, hD₂⟩
    obtain ⟨hδ₁, hM₁, _, _, _, hE₁, -⟩ := hpk' D₁ h₁
    obtain ⟨hδ₂, hM₂, -, -, -, -, -⟩ := hpk' D₂ h₂
    set δc := min (min (δf D₁ h₁) D) (min (δf D₂ h₂) D)
    have hδc0 : 0 < δc := lt_min (lt_min hδ₁ hD) (lt_min hδ₂ hD)
    have hm :
        0 < min (xv.C / 2) (ψ₀ * flatStep (δc / u0) /
          Real.sqrt (1 + ψ₀ ^ 2 * (tan ψ₀ / ψ₀) ^ 2)) := by
      have h1 : 0 < flatStep (δc / u0) :=
        flatOverTiltField_lipschitz_step_pos_aux (div_pos hδc0 (by unfold u0; norm_num))
      exact lt_min (by linarith) (by positivity)
    exact flatOverTilt_endState_continuous_uniq_aux (M := Mf D₁ h₁ + Mf D₂ h₂) hψ hψpi
        hσ.le hD le_rfl
      le_rfl hm (fun s hs ↦ hE₁ s ⟨hs.1, by linarith [hs.2]⟩) hAc hBc hAd hBd
      (fun t ht ↦ ⟨(hAb t ⟨ht.1.le, ht.2.le⟩).trans (by linarith),
        flatOverTilt_endState_continuous_denm_aux hψ hτ0 hσ.le hδc0
          (fun h ↦
            hAC t ⟨ht.1.le,
              h.trans (by linarith [min_le_left (min (δf D₁ h₁) D) (min (δf D₂ h₂) D)])⟩)⟩)
      (fun t ht ↦ ⟨(hBb t ⟨ht.1.le, ht.2.le⟩).trans (by linarith),
        flatOverTilt_endState_continuous_denm_aux hψ hτ0 hσ.le hδc0
          (fun h ↦
            hBC t ⟨ht.1.le,
              h.trans (by linarith [min_le_right (min (δf D₁ h₁) D) (min (δf D₂ h₂) D)])⟩)⟩)
      (by rw [hA0, hB0])
  refine ⟨fun D ↦ if h : 0 < D then yf D h D ⟨h, le_rfl⟩ (sv + D) else 0, ?_, ?_⟩
  swap
  · intro D hD
    exact ⟨yf D hD D ⟨hD, le_rfl⟩, (hyf D hD D ⟨hD, le_rfl⟩).1, by simp only [dite_eq_left hD]⟩
  · intro D₀ hD₀
    have hD₀' : 0 < D₀ := hD₀
    apply ContinuousAt.continuousWithinAt
    have hDhi : 0 < 2 * D₀ := by linarith
    obtain ⟨hδ, hM0, hE0, hΛ0, hη0, hE, -⟩ := hpk' (2 * D₀) hDhi
    obtain ⟨Kbig, hK⟩ := flatOverTilt_endState_continuous_locLip_aux (Dlo := D₀ / 2) (Dhi := 2 * D₀)
      (δs := min (δf (2 * D₀) hDhi) (D₀ / 2)) (Mtot := Mf (2 * D₀) hDhi) hd hψ hψpi hτ0 hσ.le hC
      (by positivity) (by linarith) (lt_min hδ (by positivity)) (min_le_right _ _)
        hM0 hE hE0 hΛ0 hη0
    refine continuousAt_of_locally_lipschitz (r := D₀ / 2) (by positivity) Kbig ?_
    intro D hDd
    rw [Real.dist_eq] at hDd
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hDd
    have hDpos : 0 < D := by linarith
    have hDlo : D₀ / 2 ≤ D := by linarith
    have hDhi' : D ≤ 2 * D₀ := by linarith
    simp only [dite_eq_left hDpos, dite_eq_left hD₀']
    rw [key D hDpos (2 * D₀) hDhi D hDpos le_rfl hDhi' (right_mem_Icc.mpr (by linarith)),
      key D₀ hD₀' (2 * D₀) hDhi D₀ hD₀' le_rfl (by linarith) (right_mem_Icc.mpr (by linarith)),
        Real.dist_eq]
    obtain ⟨hy₁, hb₁, hc₁⟩ := hyf (2 * D₀) hDhi D ⟨hDpos, hDhi'⟩
    obtain ⟨hy₂, hb₂, hc₂⟩ := hyf (2 * D₀) hDhi D₀ ⟨hD₀', by linarith⟩
    exact hK D D₀ _ _ hDlo hDhi' (by linarith) (by linarith) hy₁ hy₂ hb₁ hb₂
      (fun s hs ↦ hc₁ s ⟨hs.1, hs.2.trans (by cas)⟩)
      (fun s hs ↦ hc₂ s ⟨hs.1, hs.2.trans (by
        have : min (δf (2 * D₀) hDhi) (D₀ / 2) ≤ min (δf (2 * D₀) hDhi) D₀ :=
          le_min (min_le_left _ _) ((min_le_right _ _).trans (by linarith))
        linarith)⟩)

/-- The four components of the dressed field under the hold control: `C' = Φ + Λ C + ηadd`,
`Φ' = (1 + ε₁) sin (arctan (ψ₀ / C)) / ψ₀`, `Θ' = (1 + ε₂) V / (ψ₀ ^ 2 + C ^ 2)` and
`V' = (1 + ε₃) τ Θ` with the torque of the hold control. -/
private theorem holdTrajectory_exists_field_aux (ψ₀ : ℝ) (d : Dressing) (t : ℝ) (x : St)
    (hψ : ψ₀ ≠ 0) :
    dressedRsField ψ₀ d t (holdControl ψ₀ x.C) x 0 = x.Φ + (d.Λ t * x.C + d.ηadd t) ∧
    dressedRsField ψ₀ d t (holdControl ψ₀ x.C) x 1 = (1 + d.ε₁ t) * (sin (arctan (ψ₀ / x.C)) / ψ₀) ∧
    dressedRsField ψ₀ d t (holdControl ψ₀ x.C) x 2 = (1 + d.ε₂ t) * (x.V / feedDen ψ₀ x.C) ∧
    dressedRsField ψ₀ d t (holdControl ψ₀ x.C) x 3 =
      (1 + d.ε₃ t) * (torque ψ₀ (holdControl ψ₀ x.C) x.C * x.Θ) := by
  refine ⟨by simp [dressedRsField, Dressing.η], ?_, by simp [dressedRsField],
      by simp [dressedRsField]⟩
  simp only [dressedRsField, holdControl, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [mul_div_cancel₀ _ hψ]

/-- For `C₁, C₂ ≥ c > 0`, `sin (arctan (ψ₀ / C))` moves by at most `ψ₀ / c ^ 2 * |C₁ - C₂|`. -/
private theorem holdTrajectory_exists_comp1_aux {ψ₀ c C₁ C₂ : ℝ} (hψ : 0 < ψ₀)
    (hc : 0 < c) (h1 : c ≤ C₁)
    (h2 : c ≤ C₂) : |sin (arctan (ψ₀ / C₁)) - sin (arctan (ψ₀ / C₂))| ≤ ψ₀ / c ^ 2 * |C₁ - C₂| := by
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hc h1
  have hC₂ : 0 < C₂ := lt_of_lt_of_le hc h2
  calc |sin (arctan (ψ₀ / C₁)) - sin (arctan (ψ₀ / C₂))|
      ≤ |arctan (ψ₀ / C₁) - arctan (ψ₀ / C₂)| := Real.abs_sin_sub_sin_le _ _
    _ ≤ |ψ₀ / C₁ - ψ₀ / C₂| := holdTrajectory_exists_arctan_aux _ _
    _ = ψ₀ * |C₁ - C₂| / (C₁ * C₂) := by
        rw [div_sub_div _ _ hC₁.ne' hC₂.ne', abs_div, abs_of_pos (mul_pos hC₁ hC₂),
          show ψ₀ * C₂ - C₁ * ψ₀ = -(ψ₀ * (C₁ - C₂)) by ring, abs_neg, abs_mul, abs_of_pos hψ]
    _ ≤ ψ₀ * |C₁ - C₂| / (c * c) := by
        apply div_le_div_of_nonneg_left (by positivity) (mul_pos hc hc)
        exact mul_le_mul h1 h2 hc.le hC₁.le
    _ = ψ₀ / c ^ 2 * |C₁ - C₂| := by ring

/-- At a time where `|ε₁|, |ε₂| ≤ 0.0015` and `|Λ| ≤ 0.00032`, the dressed hold field is Lipschitz
on `{C ≥ c, ‖x‖ ≤ B}` with constant
`1.00032 + 1.0015 / c ^ 2 + 1.0015 (1 / ψ₀ ^ 2 + 2 B ^ 2 / ψ₀ ^ 4)`. The torque term vanishes, so
`ε₃` does not enter. -/
private theorem holdTrajectory_exists_lip_aux {ψ₀ c B : ℝ} {d : Dressing} {t : ℝ}
    (hψ : 0 < ψ₀) (hc : 0 < c)
    (hε₁ : |d.ε₁ t| ≤ 0.0015) (hε₂ : |d.ε₂ t| ≤ 0.0015) (hΛ : |d.Λ t| ≤ 0.00032) :
    LipschitzOnWith (Real.toNNReal (1.00032 + 1.0015 / c ^ 2 +
      1.0015 * (1 / ψ₀ ^ 2 + 2 * B ^ 2 / ψ₀ ^ 4)))
      (fun x : St ↦ dressedRsField ψ₀ d t (holdControl ψ₀ x.C) x)
      {x : St | c ≤ x.C ∧ ‖x‖ ≤ B} := by
  set Kr := 1.00032 + 1.0015 / c ^ 2 + 1.0015 * (1 / ψ₀ ^ 2 + 2 * B ^ 2 / ψ₀ ^ 4) with hKr
  have p1 : (0 : ℝ) ≤ 1.0015 / c ^ 2 := by positivity
  have p2 : (0 : ℝ) ≤ 1.0015 * (1 / ψ₀ ^ 2 + 2 * B ^ 2 / ψ₀ ^ 4) := by positivity
  have hK0 : 0 ≤ Kr := by rw [hKr]; linarith
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  obtain ⟨hxc, hxB⟩ := hx
  obtain ⟨hyc, hyB⟩ := hy
  rw [Real.coe_toNNReal _ hK0]
  have hd0 : 0 ≤ dist x y := dist_nonneg
  have hcd : ∀ i, |x i - y i| ≤ dist x y := fun i ↦ dist_le_pi_dist x y i
  have xb : ∀ i, |x i| ≤ B := fun i ↦ (norm_le_pi_norm x i).trans hxB
  have yb : ∀ i, |y i| ≤ B := fun i ↦ (norm_le_pi_norm y i).trans hyB
  obtain ⟨f0, f1, f2, f3⟩ := holdTrajectory_exists_field_aux ψ₀ d t x hψ.ne'
  obtain ⟨g0, g1, g2, g3⟩ := holdTrajectory_exists_field_aux ψ₀ d t y hψ.ne'
  have e1 : |1 + d.ε₁ t| ≤ 1.0015 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have e2 : |1 + d.ε₂ t| ≤ 1.0015 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [f0, g0]
    simp only [St.Φ, St.C]
    rw [show x 1 + (d.Λ t * x 0 + d.ηadd t) - (y 1 + (d.Λ t * y 0 + d.ηadd t))
      = (x 1 - y 1) + d.Λ t * (x 0 - y 0) by ring]
    calc _ ≤ |x 1 - y 1| + |d.Λ t * (x 0 - y 0)| := abs_add_le _ _
      _ ≤ dist x y + 0.00032 * dist x y := by
          rw [abs_mul]; exact add_le_add (hcd 1)
              (mul_le_mul hΛ (hcd 0) (abs_nonneg _) (by norm_num))
      _ = 1.00032 * dist x y := by ring
      _ ≤ Kr * dist x y := mul_le_mul_of_nonneg_right (by rw [hKr]; linarith) hd0
  · simp only [Fin.mk_one]
    rw [f1, g1]
    simp only [St.C]
    have hx0 : c ≤ x 0 := hxc
    have hy0 : c ≤ y 0 := hyc
    rw [← mul_sub, abs_mul, ← sub_div, abs_div, abs_of_pos hψ]
    have := holdTrajectory_exists_comp1_aux hψ hc hx0 hy0
    calc |1 + d.ε₁ t| * (|sin (arctan (ψ₀ / x 0)) - sin (arctan (ψ₀ / y 0))| / ψ₀)
        ≤ 1.0015 * (ψ₀ / c ^ 2 * |x 0 - y 0| / ψ₀) := by gcongr
      _ = 1.0015 / c ^ 2 * |x 0 - y 0| := by field_simp
      _ ≤ 1.0015 / c ^ 2 * dist x y := mul_le_mul_of_nonneg_left (hcd 0) p1
      _ ≤ Kr * dist x y := mul_le_mul_of_nonneg_right (by rw [hKr]; linarith) hd0
  · simp only [Fin.reduceFinMk]
    rw [f2, g2]
    simp only [St.V, St.C]
    rw [← mul_sub, abs_mul]
    have := (flatOverTiltField_lipschitz_comp2_aux (V₂ := y 3) hψ (xb 0) (yb 0) (xb 3)).1
    calc |1 + d.ε₂ t| * |x 3 / feedDen ψ₀ (x 0) - y 3 / feedDen ψ₀ (y 0)|
        ≤ 1.0015 * ((1 / ψ₀ ^ 2 + 2 * B ^ 2 / ψ₀ ^ 4) * max |x 0 - y 0| |x 3 - y 3|) := by gcongr
      _ ≤ 1.0015 * ((1 / ψ₀ ^ 2 + 2 * B ^ 2 / ψ₀ ^ 4) * dist x y) := by
          gcongr; exact max_le (hcd 0) (hcd 3)
      _ = 1.0015 * (1 / ψ₀ ^ 2 + 2 * B ^ 2 / ψ₀ ^ 4) * dist x y := by ring
      _ ≤ Kr * dist x y := mul_le_mul_of_nonneg_right (by rw [hKr]; linarith) hd0
  · simp only [Fin.reduceFinMk]
    rw [f3, g3]
    simp only [St.Θ, St.C]
    have hx0 : (x 0) ≠ 0 := (lt_of_lt_of_le hc hxc).ne'
    have hy0 : (y 0) ≠ 0 := (lt_of_lt_of_le hc hyc).ne'
    rw [holdTrajectory_exists_torque_aux hψ.ne' hx0, holdTrajectory_exists_torque_aux hψ.ne' hy0]
    simp only [zero_mul, mul_zero, sub_self, abs_zero]
    exact mul_nonneg hK0 hd0

/-- On `{C ≥ c, ‖x‖ ≤ B}`, at a time where the dressing satisfies the Big bounds, the dressed hold
field has norm at most `1.00032 B + 0.002 + 1.0015 / ψ₀ + 1.0015 B / ψ₀ ^ 2`. -/
private theorem holdTrajectory_exists_bdd_aux {ψ₀ c B : ℝ} {d : Dressing} {t : ℝ}
    {x : St} (hψ : 0 < ψ₀)
    (hc : 0 < c) (hB : 0 ≤ B) (hε₁ : |d.ε₁ t| ≤ 0.0015) (hε₂ : |d.ε₂ t| ≤ 0.0015)
    (hΛ : |d.Λ t| ≤ 0.00032) (hη : |d.ηadd t| ≤ 0.002) (hx : x ∈ {x : St | c ≤ x.C ∧ ‖x‖ ≤ B}) :
    ‖dressedRsField ψ₀ d t (holdControl ψ₀ x.C) x‖ ≤
      1.00032 * B + 0.002 + 1.0015 / ψ₀ + 1.0015 * B / ψ₀ ^ 2 := by
  obtain ⟨hxc, hxB⟩ := hx
  have xb : ∀ i, |x i| ≤ B := fun i ↦ (norm_le_pi_norm x i).trans hxB
  obtain ⟨f0, f1, f2, f3⟩ := holdTrajectory_exists_field_aux ψ₀ d t x hψ.ne'
  have e1 : |1 + d.ε₁ t| ≤ 1.0015 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have e2 : |1 + d.ε₂ t| ≤ 1.0015 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have p1 : (0 : ℝ) ≤ 1.0015 / ψ₀ := by positivity
  have p2 : (0 : ℝ) ≤ 1.0015 * B / ψ₀ ^ 2 := by positivity
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [f0]
    simp only [St.Φ, St.C]
    calc |x 1 + (d.Λ t * x 0 + d.ηadd t)| ≤ |x 1| + (|d.Λ t * x 0| + |d.ηadd t|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ B + (0.00032 * B + 0.002) := by
          rw [abs_mul]
          exact add_le_add (xb 1) (add_le_add
              (mul_le_mul hΛ (xb 0) (abs_nonneg _) (by norm_num)) hη)
      _ = 1.00032 * B + 0.002 := by ring
      _ ≤ _ := by linarith
  · simp only [Fin.mk_one]
    rw [f1]
    simp only [St.C]
    rw [abs_mul, abs_div, abs_of_pos hψ]
    calc |1 + d.ε₁ t| * (|sin (arctan (ψ₀ / x 0))| / ψ₀) ≤ 1.0015 * (1 / ψ₀) := by
          gcongr; exact Real.abs_sin_le_one _
      _ = 1.0015 / ψ₀ := by ring
      _ ≤ _ := by linarith
  · simp only [Fin.reduceFinMk]
    rw [f2]
    simp only [St.V, St.C]
    rw [abs_mul]
    have := (flatOverTiltField_lipschitz_comp2_aux (C₂ := x 0)
        (V₂ := x 3) hψ (xb 0) (xb 0) (xb 3)).2
    calc |1 + d.ε₂ t| * |x 3 / feedDen ψ₀ (x 0)| ≤ 1.0015 * (|x 3| / ψ₀ ^ 2) := by gcongr
      _ ≤ 1.0015 * (B / ψ₀ ^ 2) := by gcongr; exact xb 3
      _ = 1.0015 * B / ψ₀ ^ 2 := by ring
      _ ≤ _ := by linarith
  · simp only [Fin.reduceFinMk]
    rw [f3, holdTrajectory_exists_torque_aux hψ.ne' (lt_of_lt_of_le hc hxc).ne']
    simp only [zero_mul, mul_zero, abs_zero]
    linarith

/-- For a `C^1` dressing and a fixed state, the dressed hold field is continuous in time. -/
private theorem holdTrajectory_exists_cont_aux {ψ₀ : ℝ} {d : Dressing} (hd : d.IsC1)
    (x : St) (a b : ℝ) :
    ContinuousOn (fun t ↦ dressedRsField ψ₀ d t (holdControl ψ₀ x.C) x) (Icc a b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  apply Continuous.continuousOn
  unfold dressedRsField Dressing.η
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    exact continuous_const.add ((h4.continuous.mul continuous_const).add h5.continuous)
  · simp only [Fin.mk_one, Matrix.cons_val_one]
    exact (continuous_const.add h1.continuous).mul continuous_const
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    exact (continuous_const.add h2.continuous).mul continuous_const
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    exact (continuous_const.add h3.continuous).mul continuous_const

/-- The bound on `Θ` in the hold, a step of `holdTrajectory_exists_apriori_aux`: with `V = V(S)`
along the solution, `|Θ - Θ(S)| ≤ 1.0015 |V(S)| (t - S) / ψ₀ ^ 2`. -/
private theorem holdTrajectory_exists_theta_aux {ψ₀ S c : ℝ} {d : Dressing} {xS : St}
    {f : ℝ → St} (hψ : 0 < ψ₀)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015) (hSc : S ≤ c)
    (hf0 : f S = xS) (hΘc : ContinuousOn (fun s ↦ (f s).Θ) (Icc S c))
    (hΘd : ∀ t ∈ Ioo S c, HasDerivAt (fun s ↦ (f s).Θ)
      ((1 + d.ε₂ t) * ((f t).V / feedDen ψ₀ (f t).C)) t)
    (step3 : ∀ t ∈ Icc S c, (f t).V = xS.V) :
    ∀ t ∈ Icc S c, |(f t).Θ - xS.Θ| ≤ 1.0015 * |xS.V| / ψ₀ ^ 2 * (t - S) := by
  have hfS : ∀ i, f S i = xS i := fun i ↦ by rw [hf0]
  have hrate : ∀ s ∈ Ioo S c, |(1 + d.ε₂ s) * ((f s).V / feedDen ψ₀ (f s).C)| ≤
      1.0015 * |xS.V| / ψ₀ ^ 2 := by
    intro s hs
    rw [step3 s ⟨hs.1.le, hs.2.le⟩, abs_mul]
    have ha : |1 + d.ε₂ s| ≤ 1.0015 :=
      (abs_add_le _ _).trans (by rw [abs_one]; linarith [(heps s).2.1])
    have hm : ψ₀ ^ 2 ≤ feedDen ψ₀ (f s).C := by unfold feedDen; nlinarith
    have hb : |xS.V / feedDen ψ₀ (f s).C| ≤ |xS.V| / ψ₀ ^ 2 := by
      rw [abs_div, abs_of_pos (lt_of_lt_of_le (pow_pos hψ 2) hm)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hψ 2) hm
    calc _ ≤ 1.0015 * (|xS.V| / ψ₀ ^ 2) := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hm1 : MonotoneOn (fun s ↦ xS.Θ + 1.0015 * |xS.V| / ψ₀ ^ 2 * (s - S) - (f s).Θ) (Icc S c) :=
    monotoneOn_of_hasDerivAt_nonneg ((continuousOn_const.add (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const))).sub hΘc)
      (fun s hs ↦ (((hasDerivAt_id s).sub_const S).const_mul (1.0015 * |xS.V| / ψ₀ ^ 2)
        |>.const_add xS.Θ).sub (hΘd s hs))
      (fun s hs ↦ by have := (abs_le.mp (hrate s hs)).2; simp only [mul_one]; linarith)
  have hm2 : MonotoneOn (fun s ↦ (f s).Θ + 1.0015 * |xS.V| / ψ₀ ^ 2 * (s - S) - xS.Θ) (Icc S c) :=
    monotoneOn_of_hasDerivAt_nonneg ((hΘc.add (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const))).sub continuousOn_const)
      (fun s hs ↦ ((hΘd s hs).add (((hasDerivAt_id s).sub_const S).const_mul
        (1.0015 * |xS.V| / ψ₀ ^ 2))).sub_const xS.Θ)
      (fun s hs ↦ by have := (abs_le.mp (hrate s hs)).1; simp only [mul_one]; linarith)
  intro t ht
  have h1 := hm1 (left_mem_Icc.mpr hSc) ht ht.1
  have h2 := hm2 (left_mem_Icc.mpr hSc) ht ht.1
  have h0 : (f S).Θ = xS.Θ := hfS 2
  simp only [sub_self, mul_zero, add_zero, h0] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- A priori bounds in the hold, for the Big bounds on the dressing and a start with `C > 0` and
`Φ ≥ 1`. Along a solution on `[S, c] ⊆ [S, S + T]`, `C` stays at least the smaller of `C(S)` and
`1`, `Φ(S) ≤ Φ ≤ Φ(S) + 1.0015 T / ψ₀` and `V = V(S)`. Also
`|Θ - Θ(S)| ≤ 1.0015 |V(S)| T / ψ₀ ^ 2` and `C ≤ (C(S) + Φ(S) + 1.0015 T / ψ₀ + 1) e ^ (2 T)`. -/
private theorem holdTrajectory_exists_apriori_aux {ψ₀ T S c : ℝ} {d : Dressing}
    {xS : St} {f : ℝ → St}
    (hψ : 0 < ψ₀) (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (hC : 0 < xS.C) (hΦ : 1 ≤ xS.Φ) (hT : 0 ≤ T) (hc : c ∈ Icc S (S + T)) (hf0 : f S = xS)
    (hfc : ContinuousOn f (Icc S c))
    (hfd : ∀ t ∈ Ioo S c, HasDerivAt f (dressedRsField ψ₀ d t (holdControl ψ₀ (f t).C) (f t)) t) :
    ∀ t ∈ Icc S c, min xS.C 1 ≤ (f t).C ∧ xS.Φ ≤ (f t).Φ ∧
      (f t).Φ ≤ xS.Φ + 1.0015 * T / ψ₀ ∧ (f t).V = xS.V ∧
      |(f t).Θ - xS.Θ| ≤ 1.0015 * |xS.V| * T / ψ₀ ^ 2 ∧
      (f t).C ≤ (xS.C + (xS.Φ + 1.0015 * T / ψ₀) + 1) * Real.exp (2 * T) := by
  have hSc : S ≤ c := hc.1
  set c₁ := min xS.C 1
  have hc₁pos : 0 < c₁ := lt_min hC one_pos
  have hc₁le : c₁ ≤ 1 := min_le_right _ _
  have hc₁C : c₁ ≤ xS.C := min_le_left _ _
  have hCc : ContinuousOn (fun s ↦ (f s).C) (Icc S c) := (continuous_apply 0).comp_continuousOn hfc
  have hΦc : ContinuousOn (fun s ↦ (f s).Φ) (Icc S c) := (continuous_apply 1).comp_continuousOn hfc
  have hΘc : ContinuousOn (fun s ↦ (f s).Θ) (Icc S c) := (continuous_apply 2).comp_continuousOn hfc
  have hVc : ContinuousOn (fun s ↦ (f s).V) (Icc S c) := (continuous_apply 3).comp_continuousOn hfc
  have hCd : ∀ t ∈ Ioo S c, HasDerivAt (fun s ↦ (f s).C)
      ((f t).Φ + (d.Λ t * (f t).C + d.ηadd t)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hfd t ht)) 0).congr_deriv
      (holdTrajectory_exists_field_aux ψ₀ d t (f t) hψ.ne').1
  have hΦd : ∀ t ∈ Ioo S c, HasDerivAt (fun s ↦ (f s).Φ)
      ((1 + d.ε₁ t) * (sin (arctan (ψ₀ / (f t).C)) / ψ₀)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hfd t ht)) 1).congr_deriv
      (holdTrajectory_exists_field_aux ψ₀ d t (f t) hψ.ne').2.1
  have hΘd : ∀ t ∈ Ioo S c, HasDerivAt (fun s ↦ (f s).Θ)
      ((1 + d.ε₂ t) * ((f t).V / feedDen ψ₀ (f t).C)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hfd t ht)) 2).congr_deriv
      (holdTrajectory_exists_field_aux ψ₀ d t (f t) hψ.ne').2.2.1
  have hVd : ∀ t ∈ Ioo S c, HasDerivAt (fun s ↦ (f s).V)
      ((1 + d.ε₃ t) * (torque ψ₀ (holdControl ψ₀ (f t).C) (f t).C * (f t).Θ)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hfd t ht)) 3).congr_deriv
      (holdTrajectory_exists_field_aux ψ₀ d t (f t) hψ.ne').2.2.2
  have hfS : ∀ i, f S i = xS i := fun i ↦ by rw [hf0]
  have hε₁ : ∀ s, -0.0015 ≤ d.ε₁ s ∧ d.ε₁ s ≤ 0.0015 := fun s ↦ abs_le.mp (heps s).1
  set S₁ : Set ℝ := {t | c₁ ≤ (f t).C ∧ xS.Φ ≤ (f t).Φ}
  have hclosed : IsClosed (S₁ ∩ Icc S c) := by
    have h1 := hCc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := c₁))
    have h2 := hΦc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := xS.Φ))
    have : S₁ ∩ Icc S c = (Icc S c ∩ (fun s ↦ (f s).C) ⁻¹' Ici c₁)
        ∩ (Icc S c ∩ (fun s ↦ (f s).Φ) ⁻¹' Ici xS.Φ) := by grind
    rw [this]; exact h1.inter h2
  have hS₁S : S ∈ S₁ := by grind
  have step1 : Icc S c ⊆ S₁ := by
    refine hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hS₁S ?_
    intro t ht hhist
    obtain ⟨hCt, hΦt⟩ := hhist (right_mem_Icc.mpr ht.1)
    have htI : t ∈ Icc S c := ⟨ht.1, ht.2.le⟩
    obtain ⟨δ, hδ, hδy⟩ := Metric.continuousWithinAt_iff.mp (hfc t htI) (1 / 2) (by norm_num)
    set δ' := min (δ / 2) ((c - t) / 2)
    have hδ'pos : 0 < δ' := lt_min (by linarith) (by linarith [ht.2])
    have hδ'1 : δ' ≤ δ / 2 := min_le_left _ _
    have hδ'2 : δ' ≤ (c - t) / 2 := min_le_right _ _
    have hsubI : Icc t (t + δ') ⊆ Icc S c := fun u hu ↦ ⟨ht.1.trans hu.1, by linarith [hu.2]⟩
    have hsubO : Ioo t (t + δ') ⊆ Ioo S c :=
      fun u hu ↦ ⟨lt_of_le_of_lt ht.1 hu.1, by linarith [hu.2]⟩
    have hnear : ∀ u ∈ Icc t (t + δ'), |(f u).C - (f t).C| < 1 / 2 ∧
        |(f u).Φ - (f t).Φ| < 1 / 2 := by
      intro u hu
      have hdist : dist (f u) (f t) < 1 / 2 := by
        refine hδy (hsubI hu) ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
      exact ⟨lt_of_le_of_lt (dist_le_pi_dist (f u) (f t) 0) hdist,
        lt_of_le_of_lt (dist_le_pi_dist (f u) (f t) 1) hdist⟩
    have hCge : ∀ u ∈ Icc t (t + δ'), c₁ ≤ (f u).C := by
      rcases le_or_gt ((f t).C) 2 with hsmall | hbig
      · have hmono : MonotoneOn (fun s ↦ (f s).C) (Icc t (t + δ')) := by
          refine monotoneOn_of_hasDerivAt_nonneg (hCc.mono hsubI) (fun u hu ↦ hCd u (hsubO hu)) ?_
          intro u hu
          obtain ⟨h1, h2⟩ := hnear u ⟨hu.1.le, hu.2.le⟩
          have hΦu : 1 / 2 ≤ (f u).Φ := by
            have := (abs_lt.mp h2).1; linarith
          have hCu : |(f u).C| ≤ 5 / 2 := by
            have := abs_lt.mp h1; rw [abs_le]; constructor <;> linarith
          have hprod : |d.Λ u * (f u).C| ≤ 0.00032 * (5 / 2) := by
            rw [abs_mul]; exact mul_le_mul (hΛ u) hCu (abs_nonneg _) (by norm_num)
          have := neg_abs_le (d.Λ u * (f u).C)
          have := neg_abs_le (d.ηadd u)
          have := hη u
          linarith
        intro u hu
        exact hCt.trans (hmono (left_mem_Icc.mpr (by linarith)) hu hu.1)
      · intro u hu
        have := (abs_lt.mp (hnear u hu).1).1
        linarith
    have hΦmono : MonotoneOn (fun s ↦ (f s).Φ) (Icc t (t + δ')) := by
      refine monotoneOn_of_hasDerivAt_nonneg (hΦc.mono hsubI) (fun u hu ↦ hΦd u (hsubO hu)) ?_
      intro u hu
      have hCu : 0 < (f u).C := lt_of_lt_of_le hc₁pos (hCge u ⟨hu.1.le, hu.2.le⟩)
      have hs : 0 ≤ sin (arctan (ψ₀ / (f u).C)) :=
        (Real.sin_arctan_pos.mpr (div_pos hψ hCu)).le
      exact mul_nonneg (by linarith [(hε₁ u).1]) (div_nonneg hs hψ.le)
    have hΦge : ∀ u ∈ Icc t (t + δ'), xS.Φ ≤ (f u).Φ := fun u hu ↦
      hΦt.trans (hΦmono (left_mem_Icc.mpr (by linarith)) hu hu.1)
    rw [mem_nhdsGT_iff_exists_Ioc_subset]
    exact ⟨t + δ', by simp only [mem_Ioi]; linarith,
      fun u hu ↦ ⟨hCge u ⟨hu.1.le, hu.2⟩, hΦge u ⟨hu.1.le, hu.2⟩⟩⟩
  have hCpos : ∀ t ∈ Icc S c, 0 < (f t).C := fun t ht ↦ lt_of_lt_of_le hc₁pos (step1 ht).1
  have step2 : ∀ t ∈ Icc S c, (f t).Φ ≤ xS.Φ + 1.0015 / ψ₀ * (t - S) := by
    have hg : MonotoneOn (fun s ↦ xS.Φ + 1.0015 / ψ₀ * (s - S) - (f s).Φ) (Icc S c) :=
      monotoneOn_of_hasDerivAt_nonneg ((continuousOn_const.add (continuousOn_const.mul
          (continuousOn_id.sub continuousOn_const))).sub hΦc)
        (fun s hs ↦ (((hasDerivAt_id s).sub_const S).const_mul (1.0015 / ψ₀) |>.const_add xS.Φ).sub
          (hΦd s hs))
        (fun s _ ↦ by
          have h1 : (1 + d.ε₁ s) * (sin (arctan (ψ₀ / (f s).C)) / ψ₀) ≤ 1.0015 * (1 / ψ₀) := by
            have ha : |1 + d.ε₁ s| ≤ 1.0015 :=
              (abs_add_le _ _).trans (by rw [abs_one]; linarith [(heps s).1])
            have hb : |sin (arctan (ψ₀ / (f s).C)) / ψ₀| ≤ 1 / ψ₀ := by
              rw [abs_div, abs_of_pos hψ]
              exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hψ.le
            calc _ ≤ |(1 + d.ε₁ s) * (sin (arctan (ψ₀ / (f s).C)) / ψ₀)| := le_abs_self _
              _ = |1 + d.ε₁ s| * |sin (arctan (ψ₀ / (f s).C)) / ψ₀| := abs_mul _ _
              _ ≤ 1.0015 * (1 / ψ₀) := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
          simp only [mul_one]
          have : 1.0015 * (1 / ψ₀) = 1.0015 / ψ₀ := by ring
          linarith)
    intro t ht
    have := hg (left_mem_Icc.mpr hSc) ht ht.1
    simp only [sub_self, mul_zero, add_zero] at this
    have h0 : (f S).Φ = xS.Φ := hfS 1
    linarith
  have step3 : ∀ t ∈ Icc S c, (f t).V = xS.V := by
    have hV0 : ∀ t ∈ Ioo S c,
        (1 + d.ε₃ t) * (torque ψ₀ (holdControl ψ₀ (f t).C) (f t).C * (f t).Θ) = 0 := by
      intro t ht
      rw [holdTrajectory_exists_torque_aux hψ.ne' (hCpos t ⟨ht.1.le, ht.2.le⟩).ne']; ring
    have hm1 : MonotoneOn (fun s ↦ (f s).V) (Icc S c) :=
      monotoneOn_of_hasDerivAt_nonneg hVc hVd (fun s hs ↦ (hV0 s hs).ge)
    have hm2 : MonotoneOn (fun s ↦ -(f s).V) (Icc S c) :=
      monotoneOn_of_hasDerivAt_nonneg hVc.neg (fun s hs ↦ (hVd s hs).neg)
        (fun s hs ↦ by rw [hV0 s hs, neg_zero])
    intro t ht
    have h1 := hm1 (left_mem_Icc.mpr hSc) ht ht.1
    have h2 := hm2 (left_mem_Icc.mpr hSc) ht ht.1
    have h0 : (f S).V = xS.V := hfS 3
    simp only at h1 h2
    linarith
  have step4 := holdTrajectory_exists_theta_aux hψ heps hSc hf0 hΘc hΘd step3
  set ΦT := xS.Φ + 1.0015 * T / ψ₀ with hΦT
  have hΦT0 : 0 ≤ ΦT := by positivity
  set A := xS.C + ΦT + 1 with hA
  have hApos : 0 < A := by positivity
  have step5 : ∀ t ∈ Icc S c, (f t).C - A * Real.exp (2 * (t - S)) ≤ 0 := by
    have hwc : ContinuousOn (fun s ↦ A * Real.exp (2 * (s - S))) (Icc S c) := by fun_prop
    have hwd : ∀ s, HasDerivAt (fun s ↦ A * Real.exp (2 * (s - S)))
        (A * (Real.exp (2 * (s - S)) * (2 * 1))) s := fun s ↦
      ((((hasDerivAt_id s).sub_const S).const_mul 2).exp).const_mul A
    refine Kit.scalar_comparison_barrier_aux
      (P' := fun s ↦ ((f s).Φ + (d.Λ s * (f s).C + d.ηadd s)) -
        A * (Real.exp (2 * (s - S)) * (2 * 1)))
      one_pos (hCc.sub hwc) ?_ ?_
    · have h0 : (f S).C = xS.C := hfS 0
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one, h0]
      rw [hA]; linarith
    · intro t ht hP hP1
      refine ⟨(hCd t ht).sub (hwd t), ?_⟩
      have htI : t ∈ Icc S c := ⟨ht.1.le, ht.2.le⟩
      set w := Real.exp (2 * (t - S))
      have hw1 : 1 ≤ w := Real.one_le_exp (by linarith [ht.1])
      have hCt : 0 < (f t).C := hCpos t htI
      have hΦt : (f t).Φ ≤ ΦT := by
        have := step2 t htI
        have : 1.0015 / ψ₀ * (t - S) ≤ 1.0015 * T / ψ₀ := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right
              (by nlinarith [ht.2, hc.2]) hψ.le
        linarith
      have hΛC : d.Λ t * (f t).C ≤ 0.00032 * (f t).C := by
        have := (abs_le.mp (hΛ t)).2; nlinarith
      have hηt := (abs_le.mp (hη t)).2
      change ((f t).Φ + (d.Λ t * (f t).C + d.ηadd t)) - A * (w * (2 * 1)) ≤ 0
      nlinarith
  intro t ht
  obtain ⟨h1, h2⟩ := step1 ht
  have htS : t - S ≤ T := by linarith [ht.2, hc.2]
  refine ⟨h1, h2, ?_, step3 t ht, ?_, ?_⟩
  · have := step2 t ht
    have : 1.0015 / ψ₀ * (t - S) ≤ 1.0015 * T / ψ₀ := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by nlinarith) hψ.le
    linarith
  · calc |(f t).Θ - xS.Θ| ≤ 1.0015 * |xS.V| / ψ₀ ^ 2 * (t - S) := step4 t ht
      _ ≤ 1.0015 * |xS.V| / ψ₀ ^ 2 * T := mul_le_mul_of_nonneg_left htS (by positivity)
      _ = 1.0015 * |xS.V| * T / ψ₀ ^ 2 := by ring
  · have := step5 t ht
    have hexp : Real.exp (2 * (t - S)) ≤ Real.exp (2 * T) := Real.exp_le_exp.mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hexp hApos.le]

/-- Turns the a priori bounds of the hold into a bound on the norm of the state:
`‖x‖ ≤ CT + ΦT + (|Θ(S)| + ΘT) + |V(S)|`. -/
private theorem holdTrajectory_exists_norm_aux {xS x : St} {c₁ CT ΦT ΘT : ℝ} (hc₁ : 0 < c₁)
    (hΦ : 1 ≤ xS.Φ) (h1 : c₁ ≤ x.C) (h2 : x.C ≤ CT) (h3 : xS.Φ ≤ x.Φ) (h4 : x.Φ ≤ ΦT)
    (h5 : |x.Θ - xS.Θ| ≤ ΘT) (h6 : x.V = xS.V) :
    ‖x‖ ≤ CT + ΦT + (|xS.Θ| + ΘT) + |xS.V| := by
  have hCT : 0 ≤ CT := by linarith
  have hΦT : 0 ≤ ΦT := by linarith
  have hΘT : 0 ≤ ΘT := (abs_nonneg _).trans h5
  have hΘ : |x.Θ| ≤ |xS.Θ| + ΘT := by grind
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |x.C| ≤ _
    rw [abs_of_pos (lt_of_lt_of_le hc₁ h1)]; linarith [abs_nonneg xS.Θ, abs_nonneg xS.V]
  · change |x.Φ| ≤ _
    rw [abs_of_pos (by linarith)]; linarith [abs_nonneg xS.Θ, abs_nonneg xS.V]
  · change |x.Θ| ≤ _
    linarith [abs_nonneg xS.V]
  · change |x.V| ≤ _
    rw [h6]; linarith [abs_nonneg xS.Θ]

/-- A hold solution from a start with `C > 0` and `Φ ≥ 1` exists on every finite interval
`[S, S + T]`, for a `C^1` dressing with the Big bounds. -/
private theorem holdTrajectory_exists_finite_aux {ψ₀ T S : ℝ} {d : Dressing} {xS : St} (hψ : 0 < ψ₀)
    (hd : d.IsC1) (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (hC : 0 < xS.C) (hΦ : 1 ≤ xS.Φ) (hT : 0 ≤ T) :
    ∃ f : ℝ → St, f S = xS ∧ ContinuousOn f (Icc S (S + T)) ∧
      ∀ t ∈ Ioo S (S + T), HasDerivAt f
        (dressedRsField ψ₀ d t (holdControl ψ₀ (f t).C) (f t)) t := by
  set c₁ := min xS.C 1
  have hc₁pos : 0 < c₁ := lt_min hC one_pos
  set ΦT := xS.Φ + 1.0015 * T / ψ₀ with hΦT
  set CT := (xS.C + ΦT + 1) * Real.exp (2 * T) with hCT
  set ΘT := 1.0015 * |xS.V| * T / ψ₀ ^ 2
  set B := CT + ΦT + (|xS.Θ| + ΘT) + |xS.V| + 1 with hB
  have hTψ : 0 ≤ 1.0015 * T / ψ₀ := by positivity
  have hΘT0 : 0 ≤ ΘT := by positivity
  have hCT0 : xS.C ≤ CT := by
    rw [hCT]
    have h1 : 1 ≤ Real.exp (2 * T) := Real.one_le_exp (by positivity)
    nlinarith
  have hB1 : 1 ≤ B := by grind
  set S₀ : Set St := {x | c₁ ≤ x.C ∧ x.C ≤ CT ∧ xS.Φ ≤ x.Φ ∧ x.Φ ≤ ΦT ∧
    |x.Θ - xS.Θ| ≤ ΘT ∧ x.V = xS.V}
  set S' : Set St := {x | c₁ / 2 ≤ x.C ∧ ‖x‖ ≤ B}
  set R := min (c₁ / 2) 1
  have hRpos : 0 < R := lt_min (by linarith) one_pos
  have hK0 : 0 ≤ 1.00032 * B + 0.002 + 1.0015 / ψ₀ + 1.0015 * B / ψ₀ ^ 2 := by positivity
  have hmargin : ∀ x ∈ S₀, Metric.closedBall x R ⊆ S' := by
    intro x hx z hz
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
    have hxn := holdTrajectory_exists_norm_aux hc₁pos hΦ h1 h2 h3 h4 h5 h6
    rw [Metric.mem_closedBall] at hz
    refine ⟨?_, ?_⟩
    · have : |z 0 - x 0| ≤ dist z x := dist_le_pi_dist z x 0
      have hR1 : R ≤ c₁ / 2 := min_le_left _ _
      change c₁ / 2 ≤ z 0
      have hx0 : c₁ ≤ x 0 := h1
      have := abs_le.mp (this.trans hz)
      linarith
    · have hR2 : R ≤ 1 := min_le_right _ _
      calc ‖z‖ = ‖x + (z - x)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
        _ = ‖x‖ + dist z x := by rw [dist_eq_norm]
        _ ≤ (CT + ΦT + (|xS.Θ| + ΘT) + |xS.V|) + 1 := add_le_add hxn (hz.trans hR2)
        _ = B := by rw [hB]
  have hapr : ∀ c ∈ Icc S (S + T), ∀ g : ℝ → St, g S = xS → ContinuousOn g (Icc S c) →
      (∀ t ∈ Ioo S c, HasDerivAt g (dressedRsField ψ₀ d t (holdControl ψ₀ (g t).C) (g t)) t) →
      ∀ t ∈ Icc S c, g t ∈ S₀ := by
    intro c hc g hg0 hgc hgd t ht
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      holdTrajectory_exists_apriori_aux hψ heps hΛ hη hC hΦ hT hc hg0 hgc hgd t ht
    exact ⟨h1, h6, h2, h3, h5, h4⟩
  obtain ⟨f, hf0, hfc, hfd, -⟩ := BoussinesqBlowup.Kit.ode_exists_global (E := St)
    (v := fun t x ↦ dressedRsField ψ₀ d t (holdControl ψ₀ x.C) x) (S := S') (S₀ := S₀)
    (K := Real.toNNReal (1.00032 + 1.0015 / (c₁ / 2) ^ 2 +
      1.0015 * (1 / ψ₀ ^ 2 + 2 * B ^ 2 / ψ₀ ^ 4)))
    (L := Real.toNNReal (1.00032 * B + 0.002 + 1.0015 / ψ₀ + 1.0015 * B / ψ₀ ^ 2))
    (R := R) (a := S) (b := S + T) (x₀ := xS) (by linarith) hRpos hmargin
    (fun t _ ↦ holdTrajectory_exists_lip_aux hψ (by linarith) (heps t).1 (heps t).2.1 (hΛ t))
    (fun x _ ↦ holdTrajectory_exists_cont_aux hd x S (S + T))
    (fun t _ x hx ↦ by
      rw [Real.coe_toNNReal _ hK0]
      exact holdTrajectory_exists_bdd_aux hψ (by linarith) (by linarith) (heps t).1
          (heps t).2.1 (hΛ t)
        (hη t) hx)
    hapr
  exact ⟨f, hf0, hfc, hfd⟩

/-- Two hold solutions from the same start with `C > 0` and `Φ ≥ 1` agree on `[S, c]`, for a
dressing with the Big bounds. -/
private theorem holdTrajectory_exists_unique_aux {ψ₀ T S c : ℝ} {d : Dressing}
    {xS : St} {f g : ℝ → St}
    (hψ : 0 < ψ₀) (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (hC : 0 < xS.C) (hΦ : 1 ≤ xS.Φ) (hT : 0 ≤ T) (hc : c ∈ Icc S (S + T))
    (hf0 : f S = xS) (hfc : ContinuousOn f (Icc S c))
    (hfd : ∀ t ∈ Ioo S c, HasDerivAt f (dressedRsField ψ₀ d t (holdControl ψ₀ (f t).C) (f t)) t)
    (hg0 : g S = xS) (hgc : ContinuousOn g (Icc S c))
    (hgd : ∀ t ∈ Ioo S c, HasDerivAt g (dressedRsField ψ₀ d t (holdControl ψ₀ (g t).C) (g t)) t) :
    EqOn f g (Icc S c) := by
  set c₁ := min xS.C 1 with hc₁
  have hc₁pos : 0 < c₁ := lt_min hC one_pos
  set ΦT := xS.Φ + 1.0015 * T / ψ₀ with hΦT
  set CT := (xS.C + ΦT + 1) * Real.exp (2 * T) with hCT
  set ΘT := 1.0015 * |xS.V| * T / ψ₀ ^ 2 with hΘT
  set B := CT + ΦT + (|xS.Θ| + ΘT) + |xS.V| + 1 with hB
  have hmem : ∀ (h : ℝ → St), h S = xS → ContinuousOn h (Icc S c) →
      (∀ t ∈ Ioo S c, HasDerivAt h (dressedRsField ψ₀ d t (holdControl ψ₀ (h t).C) (h t)) t) →
      ∀ t ∈ Ioo S c, h t ∈ {x : St | c₁ / 2 ≤ x.C ∧ ‖x‖ ≤ B} := by
    intro h hh0 hhc hhd t ht
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      holdTrajectory_exists_apriori_aux hψ heps hΛ hη hC hΦ hT hc hh0 hhc hhd t ⟨ht.1.le, ht.2.le⟩
    refine ⟨by linarith [hc₁], ?_⟩
    have := holdTrajectory_exists_norm_aux hc₁pos hΦ h1 h6 h2 h3 h5 h4
    rw [hB, hCT, hΘT, hΦT]; linarith
  exact BoussinesqBlowup.Kit.ode_unique_of_eq_left
    (v := fun t x ↦ dressedRsField ψ₀ d t (holdControl ψ₀ x.C) x)
    (s := fun _ ↦ {x : St | c₁ / 2 ≤ x.C ∧ ‖x‖ ≤ B})
    (K := Real.toNNReal (1.00032 + 1.0015 / (c₁ / 2) ^ 2 +
      1.0015 * (1 / ψ₀ ^ 2 + 2 * B ^ 2 / ψ₀ ^ 4)))
    (fun t _ ↦ holdTrajectory_exists_lip_aux hψ (by linarith) (heps t).1 (heps t).2.1 (hΛ t))
    hfc hgc hfd hgd (hmem f hf0 hfc hfd) (hmem g hg0 hgc hgd) (hf0.trans hg0.symm)

/-- A hold trajectory exists for all later times. For `0 < ψ₀ ≤ 1 / 2`, a `C^1` dressing with
`|εᵢ| ≤ 0.0015`, `|Λ| ≤ 0.00032` and `|ηadd| ≤ 0.002`, and a start with `C > 0` and `Φ ≥ 1`, there
is a hold trajectory from that start. It is glued from the solutions on `[S, S + n + 1]`, which
agree by uniqueness. -/
theorem holdTrajectory_exists (ψ₀ : ℝ) (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 2) (d : Dressing) (hd : d.IsC1)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (S : ℝ) (xS : St) (hC : 0 < xS.C) (hΦ : 1 ≤ xS.Φ) :
    ∃ h : ℝ → St, IsHoldTrajectory ψ₀ d S xS h := by
  have key := fun n : ℕ ↦ holdTrajectory_exists_finite_aux (S := S)
      (T := (n : ℝ) + 1) hψ hd heps hΛ hη
    hC hΦ (by positivity)
  choose f hf0 hfc hfd using key
  have hagree : ∀ n m : ℕ, n ≤ m → EqOn (f n) (f m) (Icc S (S + ((n : ℝ) + 1))) := by
    intro n m hnm
    have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    have hc : S + ((n : ℝ) + 1) ∈ Icc S (S + ((m : ℝ) + 1)) := ⟨by linarith, by linarith⟩
    exact holdTrajectory_exists_unique_aux hψ heps hΛ hη hC hΦ (by positivity) hc (hf0 n)
        (hfc n) (hfd n)
      (hf0 m) ((hfc m).mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun t ht ↦ hfd m t ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith)⟩)
  set N : ℝ → ℕ := fun t ↦ ⌊t - S⌋₊ + 1 with hN
  have hNt : ∀ t, t < S + (N t : ℝ) := by
    intro t
    have := Nat.lt_floor_add_one (t - S)
    simp only [hN]; push_cast; linarith
  have hloc : ∀ t₀ t, t ∈ Ico S (S + (N t₀ : ℝ)) → f (N t) t = f (N t₀) t := by
    intro t₀ t ht
    rcases le_total (N t) (N t₀) with h | h
    · exact hagree _ _ h ⟨ht.1, by linarith [hNt t]⟩
    · exact (hagree _ _ h ⟨ht.1, by linarith [ht.2]⟩).symm
  refine ⟨fun t ↦ f (N t) t, hf0 _, ?_, ?_⟩
  · intro t₀ ht₀
    have ht₀N := hNt t₀
    have hcw : ContinuousWithinAt (f (N t₀)) (Ici S) t₀ := by
      have h1 : ContinuousWithinAt (f (N t₀)) (Icc S (S + ((N t₀ : ℝ) + 1))) t₀ :=
        hfc (N t₀) t₀ ⟨ht₀, by linarith⟩
      refine h1.mono_of_mem_nhdsWithin ?_
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Iio (S + ((N t₀ : ℝ) + 1)),
        Iio_mem_nhds (by linarith), ?_⟩
      intro u hu; exact ⟨hu.2, le_of_lt hu.1⟩
    refine hcw.congr_of_eventuallyEq ?_ rfl
    refine Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin (Ici S) (Iio_mem_nhds ht₀N)) ?_
    intro t ht
    exact hloc t₀ t ⟨ht.1, ht.2⟩
  · intro t₀ ht₀
    have ht₀S : S < t₀ := ht₀
    have ht₀N := hNt t₀
    have hder : HasDerivAt (f (N t₀))
        (dressedRsField ψ₀ d t₀ (holdControl ψ₀ (f (N t₀) t₀).C) (f (N t₀) t₀)) t₀ :=
      hfd (N t₀) t₀ ⟨ht₀S, by linarith⟩
    refine hder.congr_of_eventuallyEq ?_
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht₀S ht₀N) ?_
    intro t ht
    exact hloc t₀ t ⟨ht.1.le, ht.2⟩

/-- The function `cos² x` is `1`-Lipschitz. -/
private theorem flat_E1f_angle_slope_cos_aux (x y : ℝ) : |cos x ^ 2 - cos y ^ 2| ≤ |x - y| := by
  rw [Real.cos_sq x, Real.cos_sq y]
  have h := Real.abs_cos_sub_cos_le (2 * x) (2 * y)
  rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_two] at h
  rw [show 1 / 2 + cos (2 * x) / 2 - (1 / 2 + cos (2 * y) / 2) =
      (cos (2 * x) - cos (2 * y)) / 2 by ring,
    abs_div, abs_two]
  linarith

/-- The function `sin² x` is `1`-Lipschitz. -/
private theorem flat_E1f_angle_slope_sin_aux (x y : ℝ) : |sin x ^ 2 - sin y ^ 2| ≤ |x - y| := by
  have : sin x ^ 2 - sin y ^ 2 = -(cos x ^ 2 - cos y ^ 2) := by cas
  rw [this, abs_neg]; exact flat_E1f_angle_slope_cos_aux x y

/-- The right side `-(G cos² x + A sin² x)` of the Prüfer equation is Lipschitz in the angle with
constant `KG + KA` when `|G| ≤ KG` and `|A| ≤ KA`. -/
theorem flat_E1f_angle_slope_lip_aux {G A KG KA x z : ℝ} (hG : |G| ≤ KG) (hA : |A| ≤ KA) :
    |(-(G * cos x ^ 2 + A * sin x ^ 2)) - (-(G * cos z ^ 2 + A * sin z ^ 2))| ≤
        (KG + KA) * |x - z| := by
  have e : (-(G * cos x ^ 2 + A * sin x ^ 2)) - (-(G * cos z ^ 2 + A * sin z ^ 2))
      = -(G * (cos x ^ 2 - cos z ^ 2)) - A * (sin x ^ 2 - sin z ^ 2) := by ring
  rw [e]
  have h1 : |G * (cos x ^ 2 - cos z ^ 2)| ≤ KG * |x - z| := by
    rw [abs_mul]
    exact mul_le_mul hG (flat_E1f_angle_slope_cos_aux x z) (abs_nonneg _)
      ((abs_nonneg _).trans hG)
  have h2 : |A * (sin x ^ 2 - sin z ^ 2)| ≤ KA * |x - z| := by
    rw [abs_mul]
    exact mul_le_mul hA (flat_E1f_angle_slope_sin_aux x z) (abs_nonneg _)
      ((abs_nonneg _).trans hA)
  have t := abs_sub (-(G * (cos x ^ 2 - cos z ^ 2))) (A * (sin x ^ 2 - sin z ^ 2))
  rw [abs_neg] at t
  linarith

/-- The Prüfer coefficient `γ` is at most `|β - 1|` in absolute value. -/
private theorem flat_E1f_angle_slope_gamma_aux (ψ₀ β C : ℝ) : |flatPruferGamma ψ₀ β C| ≤
    |β - 1| := by
  unfold flatPruferGamma otDen
  rcases eq_or_ne C 0 with hC | hC
  · simp [hC]
  · have hCpos : 0 < |C| := abs_pos.mpr hC
    have hden : |C| ≤ Real.sqrt (C ^ 2 + ψ₀ ^ 2 * (1 + (β - 1)) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ψ₀ * (1 + (β - 1)))])
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc |C| * |β - 1| / Real.sqrt (C ^ 2 + ψ₀ ^ 2 * (1 + (β - 1)) ^ 2)
        ≤ |C| * |β - 1| / |C| := div_le_div_of_nonneg_left (by positivity) hCpos hden
      _ = |β - 1| := by field_simp

/-- For `u ∈ [0, D]` the over-tilt target satisfies
`|flatBeta| ≤ |C| |tan ψ₀ / ψ₀| + 1 + |σv| D`. -/
private theorem flat_E1f_angle_slope_beta_aux {ψ₀ σv D u C : ℝ} (hD : 0 < D) (hu : 0 ≤ u)
    (huD : u ≤ D) :
    |flatBeta ψ₀ σv D u C| ≤ |C| * |tan ψ₀ / ψ₀| + (1 + |σv| * D) := by
  unfold flatBeta flatHump bProfile
  obtain ⟨h0, h1⟩ := flatRealizedControl_smooth_step_aux (u / u0)
  obtain ⟨h0', h1'⟩ := flatRealizedControl_smooth_step_aux ((u - D + u0) / u0)
  have hsq : (1 - u / D) ^ 2 ≤ 1 := by
    have : 0 ≤ u / D := div_nonneg hu hD.le
    have : u / D ≤ 1 := (div_le_one hD).mpr huD
    nlinarith
  have hb : |σv * u * (1 - u / D) ^ 2 * (1 - flatStep ((u - D + u0) / u0))| ≤ |σv| * D := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg (sq_nonneg (1 - u / D)),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - flatStep ((u - D + u0) / u0))]
    calc |σv| * u * (1 - u / D) ^ 2 * (1 - flatStep ((u - D + u0) / u0))
        ≤ |σv| * D * 1 * 1 := by
          apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left huD (abs_nonneg _)) hsq
            (sq_nonneg _) (by positivity)) (by linarith) (by linarith) (by positivity)
      _ = |σv| * D := by ring
  have t1 : |C * tan ψ₀ / ψ₀ * (1 - flatStep (u / u0))| ≤ |C| * |tan ψ₀ / ψ₀| := by
    rw [show C * tan ψ₀ / ψ₀ = C * (tan ψ₀ / ψ₀) by ring, abs_mul, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - flatStep (u / u0))]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have t2 : |(1 + σv * u * (1 - u / D) ^ 2 * (1 - flatStep ((u - D + u0) / u0))) *
      flatStep (u / u0)|
      ≤ 1 + |σv| * D := by
    rw [abs_mul, abs_of_nonneg h0]
    have := abs_add_le (1 : ℝ) (σv * u * (1 - u / D) ^ 2 * (1 - flatStep ((u - D + u0) / u0)))
    rw [abs_one] at this
    calc _ ≤ (1 + |σv| * D) * 1 := mul_le_mul (by linarith) h1 h0 (by positivity)
      _ = 1 + |σv| * D := mul_one _
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

/-- The Prüfer angle at the end of the window gives the landing slope. For a `C^1` dressing and a
window trajectory along which `Θ > 0`, the angle at `sv + D` lies in `(-π / 2, π / 2)` and
`V / Θ = tan ϑ` there. So the shooting value and the landing slope have the same sign.

The proof shows that `arctan (V / Θ)` solves the same angle equation and applies uniqueness. -/
theorem flat_E1f_angle_slope (ψ₀ σv sv D : ℝ) (d : Dressing) (hd : d.IsC1) (xv : St) (hψ : 0 < ψ₀)
    (hD : 0 < D)
    (y : ℝ → St) (ϑ : ℝ → ℝ)
    (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y) (hϑ : IsFlatPruferAngle ψ₀ σv D sv d y ϑ)
    (hpos : ∀ s ∈ Icc sv (sv + D), 0 < (y s).Θ) :
    ϑ (sv + D) ∈ Ioo (-(π / 2)) (π / 2) ∧ (y (sv + D)).V / (y (sv + D)).Θ = tan (ϑ (sv + D)) := by
  obtain ⟨_, hyc, hyd⟩ := hy
  obtain ⟨hϑ0, hϑc, hϑd⟩ := hϑ
  obtain ⟨-, hε₂c1, hε₃c1, -, -⟩ := hd
  have hsvD : sv ≤ sv + D := by linarith
  set G : ℝ → ℝ := fun s ↦ (1 + d.ε₃ s) *
    flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C) (y s).C with hG_def
  set A : ℝ → ℝ := fun s ↦ (1 + d.ε₂ s) * pruferAlpha ψ₀ (y s).C with hA_def
  have hΘc : ContinuousOn (fun s ↦ (y s).Θ) (Icc sv (sv + D)) :=
    (continuous_apply 2).comp_continuousOn hyc
  have hVc : ContinuousOn (fun s ↦ (y s).V) (Icc sv (sv + D)) :=
    (continuous_apply 3).comp_continuousOn hyc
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
  have hrc : ContinuousOn (fun s ↦ (y s).V / (y s).Θ) (Icc sv (sv + D)) :=
    hVc.div hΘc (fun s hs ↦ (hpos s hs).ne')
  have hrd : ∀ s ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ (y s).V / (y s).Θ)
      (-(G s + A s * ((y s).V / (y s).Θ) ^ 2)) s := by
    intro s hs
    have hΘs := (hpos s ⟨hs.1.le, hs.2.le⟩).ne'
    refine ((hVd s hs).div (hΘd s hs) hΘs).congr_deriv ?_
    field_simp
    ring
  have hφd : ∀ s ∈ Ioo sv (sv + D), HasDerivAt (fun s ↦ arctan ((y s).V / (y s).Θ))
      (-(G s * cos (arctan ((y s).V / (y s).Θ)) ^ 2
        + A s * sin (arctan ((y s).V / (y s).Θ)) ^ 2)) s := by
    intro s hs
    refine ((Real.hasDerivAt_arctan _).comp s (hrd s hs)).congr_deriv ?_
    set r := (y s).V / (y s).Θ
    have h1 : 0 < 1 + r ^ 2 := by positivity
    have h2 : (r / Real.sqrt (1 + r ^ 2)) ^ 2 = r ^ 2 / (1 + r ^ 2) := by grind
    rw [Real.cos_sq_arctan, Real.sin_arctan, h2]
    field_simp
  have hφc : ContinuousOn (fun s ↦ arctan ((y s).V / (y s).Θ)) (Icc sv (sv + D)) :=
    Real.continuous_arctan.comp_continuousOn hrc
  obtain ⟨Ky, hKy⟩ := isCompact_Icc.exists_bound_of_continuousOn hyc
  obtain ⟨E₂, hE₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hε₂c1.continuous.continuousOn (s := Icc sv (sv + D)))
  obtain ⟨E₃, hE₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hε₃c1.continuous.continuousOn (s := Icc sv (sv + D)))
  have hKy0 : 0 ≤ Ky := (norm_nonneg _).trans (hKy sv (left_mem_Icc.mpr hsvD))
  have hE₂0 : 0 ≤ E₂ := (norm_nonneg _).trans (hE₂ sv (left_mem_Icc.mpr hsvD))
  have hE₃0 : 0 ≤ E₃ := (norm_nonneg _).trans (hE₃ sv (left_mem_Icc.mpr hsvD))
  set KG : ℝ := (1 + E₃) * (Ky * |tan ψ₀ / ψ₀| + (1 + |σv| * D) + 1) with hKG
  set KA : ℝ := (1 + E₂) * (1 / ψ₀ ^ 2) with hKA
  have hGb : ∀ s ∈ Ioo sv (sv + D), |G s| ≤ KG := by
    intro s hs
    have hsI : s ∈ Icc sv (sv + D) := ⟨hs.1.le, hs.2.le⟩
    have hC : |(y s).C| ≤ Ky := by
      have := hKy s hsI
      exact le_trans (by simpa [Real.norm_eq_abs, St.C] using norm_le_pi_norm (y s) 0) this
    have hβ := flat_E1f_angle_slope_beta_aux (ψ₀ := ψ₀) (σv := σv) (C := (y s).C) hD
      (by linarith [hs.1] : (0 : ℝ) ≤ s - sv) (by linarith [hs.2] : s - sv ≤ D)
    have hγ := flat_E1f_angle_slope_gamma_aux ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C) (y s).C
    have hβ1 : |flatBeta ψ₀ σv D (s - sv) (y s).C - 1| ≤ Ky * |tan ψ₀ / ψ₀| +
        (1 + |σv| * D) + 1 := by
      have := abs_sub (flatBeta ψ₀ σv D (s - sv) (y s).C) 1
      rw [abs_one] at this
      nlinarith [abs_nonneg (tan ψ₀ / ψ₀)]
    have hε : |1 + d.ε₃ s| ≤ 1 + E₃ := by
      have := hE₃ s hsI; rw [Real.norm_eq_abs] at this
      exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    change |(1 + d.ε₃ s) * flatPruferGamma ψ₀ (flatBeta ψ₀ σv D (s - sv) (y s).C) (y s).C| ≤ KG
    rw [abs_mul, hKG]
    exact mul_le_mul hε (hγ.trans hβ1) (abs_nonneg _) (by positivity)
  have hAb : ∀ s ∈ Ioo sv (sv + D), |A s| ≤ KA := by
    intro s hs
    have hsI : s ∈ Icc sv (sv + D) := ⟨hs.1.le, hs.2.le⟩
    have hε : |1 + d.ε₂ s| ≤ 1 + E₂ := by
      have := hE₂ s hsI; rw [Real.norm_eq_abs] at this
      exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    have hα : |pruferAlpha ψ₀ (y s).C| ≤ 1 / ψ₀ ^ 2 := by
      unfold pruferAlpha feedDen
      have hm : 0 < ψ₀ ^ 2 + (y s).C ^ 2 := by positivity
      rw [abs_of_pos (div_pos one_pos hm)]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    change |(1 + d.ε₂ s) * pruferAlpha ψ₀ (y s).C| ≤ KA
    rw [abs_mul, hKA]
    exact mul_le_mul hε hα (abs_nonneg _) (by positivity)
  have hLip : ∀ t ∈ Ioo sv (sv + D), LipschitzOnWith (Real.toNNReal (KG + KA))
      (fun θ : ℝ ↦ -(G t * cos θ ^ 2 + A t * sin θ ^ 2)) Set.univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul fun x z ↦ ?_).lipschitzOnWith
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact flat_E1f_angle_slope_lip_aux (hGb t ht) (hAb t ht)
  have heq := BoussinesqBlowup.Kit.ode_unique_of_eq_left (s := fun _ ↦ Set.univ)
    (v := fun t θ ↦ -(G t * cos θ ^ 2 + A t * sin θ ^ 2)) hLip hϑc hφc hϑd hφd
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _) hϑ0
  have hend := heq (right_mem_Icc.mpr hsvD)
  simp only at hend
  rw [hend]
  exact ⟨⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩, (Real.tan_arctan _).symm⟩

end ReducedSystem
end BoussinesqBlowup
