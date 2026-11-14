/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence
import EulerBlowup.Evolution.PDE.Interface
import EulerBlowup.Tower.BaseRun.Reduced.DressedEquation
import EulerBlowup.Tower.BaseRun.Selection.Crossing
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Tower.BaseRun.Drive.CrossingWindow

/-!
# The base drive

Under the smallness budgets of the base stage, `base_drive_ring` proves the base drive
`Tower.BaseDrive` on a partial run and shows that the run ends before slow time 3.75. The main step
(`base_drive_ring_s_cyl_5_aux_main`) reads the inputs of the reduced equation along the run and
shows that the run crosses before slow time `2.1`. Along the run the level drifts at most linearly
(`base_level_along_ring`) and the steering rate stays small (`base_dpsi_of_small_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- `0.45/√2 · (10⁵)^(-1/3) ≤ 0.0069`. -/
private theorem base_drive_ring_s_cyl_5_aux_psi0_sharp :
    0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 0.0069 := by
  have ha : 0.45 / Real.sqrt 2 ≤ 0.3183 := by cega
  set x : ℝ := (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) with hx
  have hxpos : 0 < x := Real.rpow_pos_of_pos (by norm_num) _
  have hx3 : x ^ 3 = 1e-5 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hxle : x ≤ 0.0216 := by
    by_contra h
    push Not at h
    have : (0.0216 : ℝ) ^ 3 < x ^ 3 := by
      have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (3 : ℕ) ≠ 0); exact this
    rw [hx3] at this; norm_num at this
  calc 0.45 / Real.sqrt 2 * x ≤ 0.3183 * 0.0216 := mul_le_mul ha hxle hxpos.le (by norm_num)
    _ ≤ 0.0069 := by norm_num

/-- After the manoeuvre start the steering rate is at most `1/2`. -/
private theorem base_drive_ring_s_cyl_5_aux_rate {g : RingGeom} {Pr : Profiles} {Cg : ℝ → ℝ}
    {b : RingBaseParams g}
    (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b) (t₁ : ℝ)
    (F : ℝ → ℝ)
    (hψF : ∀ u ∈ Icc (T'.pl.manStart 1) t₁, T'.pl.ψ u = T'.pl.psi0 1 * F (T'.pl.slow 0 u))
    (hF : ∀ σ ∈ Icc 0 (T'.pl.slow 0 t₁), ∃ p' : ℝ, HasDerivAt F p' σ ∧ |p'| ≤ 25)
    (hdiff : ∀ s ∈ Icc 0 t₁, DifferentiableAt ℝ T'.pl.ψ s) :
    ∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 < u → |deriv T'.pl.ψ u| ≤ 1 / 2 := by
  intro u hu hmu
  obtain ⟨hψeq, hϖeq, -, -, _, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψpos : 0 < T'.pl.psi0 1 := by rw [hψeq]; positivity
  have hψ69 : T'.pl.psi0 1 ≤ 0.0069 := by rw [hψeq]; exact base_drive_ring_s_cyl_5_aux_psi0_sharp
  have hϖ : 0 < T'.pl.varpiS 0 := by rw [hϖeq]; positivity
  have hϖval : T'.pl.varpiS 0 = T'.pl.psi0 1 * Real.sqrt 1e5 := by rw [hϖeq, hψeq]
  have hslow_eq : ∀ t, T'.pl.slow 0 t = T'.pl.varpiS 0 * (t - T'.pl.manStart 1) := fun t ↦ rfl
  have hσI : T'.pl.slow 0 u ∈ Icc 0 (T'.pl.slow 0 t₁) :=
    ⟨mul_nonneg hϖ.le (by linarith), mul_le_mul_of_nonneg_left (by linarith [hu.2]) hϖ.le⟩
  obtain ⟨p', hFd, hp'⟩ := hF _ hσI
  have hslow_d : HasDerivAt (T'.pl.slow 0) (T'.pl.varpiS 0) u := by
    have h := ((hasDerivAt_id u).sub_const (T'.pl.manStart 1)).const_mul (T'.pl.varpiS 0)
    simp only [mul_one] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ hslow_eq t)
  have hcomp : HasDerivAt (fun v ↦ T'.pl.psi0 1 * F (T'.pl.slow 0 v))
      (T'.pl.psi0 1 * (p' * T'.pl.varpiS 0)) u :=
    (hFd.comp u hslow_d).const_mul _
  have hwithin : HasDerivWithinAt T'.pl.ψ (T'.pl.psi0 1 * (p' * T'.pl.varpiS 0))
      (Icc (T'.pl.manStart 1) t₁) u :=
    hcomp.hasDerivWithinAt.congr (fun v hv ↦ hψF v hv) (hψF u ⟨hmu.le, hu.2⟩)
  have huniq : UniqueDiffWithinAt ℝ (Icc (T'.pl.manStart 1) t₁) u :=
    uniqueDiffOn_Icc (hmu.trans_le hu.2) u ⟨hmu.le, hu.2⟩
  have hder : deriv T'.pl.ψ u = T'.pl.psi0 1 * (p' * T'.pl.varpiS 0) := by
    rw [← (hdiff u hu).hasDerivAt.hasDerivWithinAt.derivWithin huniq, hwithin.derivWithin huniq]
  rw [hder, hϖval]
  have hsq : Real.sqrt 1e5 ≤ 317 := by cega
  have hsq0 : 0 ≤ Real.sqrt 1e5 := Real.sqrt_nonneg _
  rw [show T'.pl.psi0 1 * (p' * (T'.pl.psi0 1 * Real.sqrt 1e5)) =
      p' * (T'.pl.psi0 1 ^ 2 * Real.sqrt 1e5) by ring,
    abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ T'.pl.psi0 1 ^ 2 * Real.sqrt 1e5 by positivity)]
  have hψ2 : T'.pl.psi0 1 ^ 2 ≤ 0.0069 ^ 2 := pow_le_pow_left₀ hψpos.le hψ69 2
  calc |p'| * (T'.pl.psi0 1 ^ 2 * Real.sqrt 1e5) ≤ 25 * (0.0069 ^ 2 * 317) :=
        mul_le_mul hp' (mul_le_mul hψ2 hsq hsq0 (by positivity)) (by positivity) (by norm_num)
    _ ≤ 1 / 2 := by norm_num

/-- At time 0 the level is 1. -/
private theorem base_drive_ring_s_cyl_5_aux_lev0 {g : RingGeom} {Pr : Profiles} {Cg : ℝ → ℝ}
    {b : RingBaseParams g}
    (T₀ T' : TowerData g b.kapC Pr) (hB₀ : T₀.BaseOKRing Cg b)
    (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (hfw₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧ T₀.pl.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1)
    (hms0 : 0 ≤ T₀.pl.manStart 1) :
    inner ℝ (perp (T'.pl.xiN 1 0)) (T'.pl.xiN 0 0) = 1 := by
  obtain ⟨-, -, hL⟩ := hfw₀ 0 ⟨le_rfl, hms0⟩
  have hψeq : T'.pl.ψ 0 = T₀.pl.ψ 0 := (hag.1.1 0 hms0).symm
  have htI0 : T₀.pl.tIn 1 = 0 := by change T₀.pl.t 0 = 0; exact hB₀.t_zero
  have hXeq : T'.pl.X 1 0 = T₀.pl.X 1 0 := by
    funext x
    exact ((hag.1.2.2.1 1 le_rfl le_rfl 0 ⟨by rw [htI0], hms0⟩).1 x).symm
  have hxi1 : T'.pl.xiN 1 0 = T₀.pl.xiN 1 0 := by
    unfold Tower.TowerData.xiN; rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero, hXeq]
  have hxi0 : T'.pl.xiN 0 0 = T₀.pl.xiN 0 0 := by
    unfold Tower.TowerData.xiN; rw [ite_eq_left rfl, ite_eq_left rfl, hψeq]
  rw [hxi1, hxi0]; exact hL

/-- Assembly of the base drive `Tower.BaseDrive` on `[0, t₁]` from the steering facts, the slope
bounds and the base shear bound. -/
private theorem base_drive_ring_s_cyl_5_aux_assembly {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hB₀ : T₀.BaseOKRing Cg b)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (hms : T₀.pl.manStart 1 ≤ t₁)
    (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (hfw₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧ T₀.pl.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1)
    (hov : ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20)
    (hlevel : ∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-3)
    (hcross : ∀ s ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ s →
      (∀ s' ∈ Icc 0 (T'.pl.slow 0 s),
        overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) < 1) →
      T'.pl.slow 0 s ≤ 2.1)
    (hfloor : ∀ s ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ s →
      (∃ s' ∈ Icc 0 (T'.pl.slow 0 s),
        overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
      T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 s)
    (hcap : ∀ s ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ s → -1 ≤ T'.pl.childC 0 s ∧ T'.pl.childC 0 s ≤ 7)
    (hcoast : ∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.slow 0 u ≤ 1 → T'.pl.childC 0 u ≤ 3 / 5)
    (hexc : ∀ s ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ s → 0 ≤ T'.pl.ψ s ∧ T'.pl.ψ s ≤ 1.35 * T'.pl.psi0 1 ∧
      |deriv T'.pl.ψ s| ≤ 1 / 2)
    (hΩ : ∀ s ∈ Icc 0 t₁, |T'.pl.Om0 s| ≤ 33 / 10 * Real.sqrt (b.kapC * T'.pl.base.A0)) :
    Tower.BaseDrive T₀.pl T'.pl t₁ := by
  have ht₀ : T₀.pl.t 0 = 0 := hB₀.t_zero
  obtain ⟨hψ₀', _, hψS', _, _, _⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψpos : 0 < T'.pl.psi0 1 := by rw [hψ₀']; positivity
  have hψsmall : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψ₀']; exact Tower.base_drive_aux_psi0_small
  have hψS : T'.pl.psi0Sched 1 = T'.pl.psi0 1 := by rw [hψS', hψ₀']
  obtain ⟨hwin, -⟩ := base_drive_window_ring Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB'
  rw [ht₀] at hwin
  have hdiff := base_drive_ring_s_cyl_5_aux_psiDiff Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB'
  have hlevne : ∀ t' ∈ Icc (T₀.pl.t 0) t₁,
      inner ℝ (perp (T'.pl.xiN 1 t')) (T'.pl.xiN 0 t') ≠ 0 := by
    intro t' ht' h0
    have := hlevel t' (by rw [ht₀] at ht'; exact ht')
    rw [h0] at this; norm_num at this
  have hhor : t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 := by
    have h := base_drive_ring_s_cyl_5_aux_horizon375 Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hB₀ hrun
        hB' hms hag hov
      hlevne hcross
    obtain ⟨-, hϖ', -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
    have := div_le_div_of_nonneg_right (show (3.75 : ℝ) ≤ 4 by norm_num) (show 0 ≤
        T'.pl.varpiS 0 by rw [hϖ']; positivity)
    linarith
  have hlow := base_drive_ring_s_cyl_5_aux_lowC_window T₀ T' t₁ hB₀ hB' hag hfw₀
  have hCabs : ∀ s ∈ Icc 0 t₁, |T'.pl.childC 0 s| ≤ 7 := by
    intro s hs
    rcases lt_or_ge s (T'.pl.manStart 1) with hlt | hge
    · rw [hlow s hs hlt, abs_zero]; norm_num
    · obtain ⟨h1, h2⟩ := hcap s hs hge
      rw [abs_le]; constructor <;> linarith
  refine ⟨fun s hs ↦ ⟨⟨?_, hcross s hs, hfloor s hs, ?_, fun h ↦ (hcap s hs h).2, ?_, ?_, ?_, ?_⟩,
      ?_, ⟨hdiff s hs, ?_⟩, hΩ s hs, ?_⟩, hhor⟩
  · intro h; omega
  · have := hlevel s hs; rw [abs_le] at this; linarith
  · intro h; omega
  · intro u hu
    have hu' : u ∈ Icc 0 t₁ := ⟨by rw [← ht₀]; exact hu.1, hu.2.trans hs.2⟩
    refine ⟨fun hlt ↦ ?_, fun hge ↦ (hcap u hu' hge).1⟩
    have : Tower.TowerData.entryXOf 1 = 0 := by unfold Tower.TowerData.entryXOf; simp
    rw [this, zero_mul, neg_zero, hlow u hu' hlt]
  · intro u hu; exact hcoast u ⟨by rw [← ht₀]; exact hu.1, hu.2.trans hs.2⟩
  · intro u hu
    have hu' : u ∈ Icc 0 t₁ := ⟨by rw [← ht₀]; exact hu.1, hu.2.trans hs.2⟩
    rcases lt_or_ge u (T'.pl.manStart 1) with hlt | hge
    · rw [(hwin u ⟨hu'.1, le_min hu'.2 hlt.le⟩).2, abs_zero]; norm_num
    · exact (hexc u hu' hge).2.2
  · rw [hψS]
    rcases lt_or_ge s (T'.pl.manStart 1) with hlt | hge
    · rw [(hwin s ⟨hs.1, le_min hs.2 hlt.le⟩).1, abs_zero]; positivity
    · obtain ⟨h1, h2, -⟩ := hexc s hs hge
      rw [abs_of_nonneg h1]; nlinarith
  · rcases lt_or_ge s (T'.pl.manStart 1) with hlt | hge
    · rw [(hwin s ⟨hs.1, le_min hs.2 hlt.le⟩).2, abs_zero]; exact zero_le_one
    · linarith [(hexc s hs hge).2.2, abs_nonneg (deriv T'.pl.ψ s)]
  · set Lv : ℝ := inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) with hLv
    have hLb := hlevel s hs
    rw [← hLv, abs_le] at hLb
    have hL0 : 0 < Lv := by linarith
    have hn0 : ‖T'.pl.xiN 0 s‖ = 1 := by
      unfold Tower.TowerData.xiN
      rw [ite_eq_left rfl]
      exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
    have hC := hCabs s hs
    have hCform : T'.pl.childC 0 s =
        T'.pl.psi0 1 * inner ℝ (T'.pl.xiN 1 s) (T'.pl.xiN 0 s) / Lv := by
      unfold Tower.TowerData.childC; rw [hn0, inv_one, one_smul]
    have hinner : inner ℝ (T'.pl.xiN 1 s) (T'.pl.xiN 0 s) =
        T'.pl.childC 0 s * Lv / T'.pl.psi0 1 := by
      rw [hCform]; field_simp
    have hsq : ‖T'.pl.xiN 1 s‖ ^ 2 = Lv ^ 2 * (1 + (T'.pl.childC 0 s / T'.pl.psi0 1) ^ 2) := by
      have h := Tower.base_drive_aux_norm_sq (T'.pl.xiN 1 s) (T'.pl.ψ s)
      have he : T'.pl.xiN 0 s = frameE2 (T'.pl.ψ s) := by
        unfold Tower.TowerData.xiN; rw [ite_eq_left rfl]
      rw [← he, hinner, ← hLv] at h
      rw [h]; field_simp; ring
    constructor
    · have h1 : Lv ≤ ‖T'.pl.xiN 1 s‖ := by
        have hsq2 : Lv ^ 2 ≤ ‖T'.pl.xiN 1 s‖ ^ 2 := by
          rw [hsq]
          exact le_mul_of_one_le_right (sq_nonneg Lv)
            (le_add_of_nonneg_right (sq_nonneg (T'.pl.childC 0 s / T'.pl.psi0 1)))
        exact (pow_le_pow_iff_left₀ hL0.le (norm_nonneg _) two_ne_zero).1 hsq2
      refine le_trans ?_ (le_trans (by linarith : (0.999 : ℝ) ≤ Lv) h1)
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
      rw [inv_le_comm₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num)]
      rw [show ((0.999 : ℝ))⁻¹ = Real.sqrt (((0.999 : ℝ))⁻¹ ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    · have hψ2 : T'.pl.psi0 1 ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hψpos.le hψsmall 2
      have hb8 : ‖T'.pl.xiN 1 s‖ ^ 2 ≤ (8 / T'.pl.psi0 1) ^ 2 := by
        rw [hsq, div_pow, div_pow]
        have hC2 : T'.pl.childC 0 s ^ 2 ≤ 7 ^ 2 := by cega
        have hL2 : Lv ^ 2 ≤ 1.001 ^ 2 := pow_le_pow_left₀ hL0.le (by linarith) 2
        have hψne : (0 : ℝ) < T'.pl.psi0 1 ^ 2 := by positivity
        rw [show Lv ^ 2 * (1 + T'.pl.childC 0 s ^ 2 / T'.pl.psi0 1 ^ 2) =
            Lv ^ 2 * (T'.pl.psi0 1 ^ 2 + T'.pl.childC 0 s ^ 2) / T'.pl.psi0 1 ^ 2 by field_simp,
          div_le_div_iff_of_pos_right hψne]
        calc Lv ^ 2 * (T'.pl.psi0 1 ^ 2 + T'.pl.childC 0 s ^ 2) ≤
              1.001 ^ 2 * ((1 / 100) ^ 2 + 7 ^ 2) :=
              mul_le_mul hL2 (add_le_add hψ2 hC2) (by positivity) (by positivity)
          _ ≤ 8 ^ 2 := by norm_num
      have h8 : 0 ≤ 8 / T'.pl.psi0 1 := by positivity
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) h8 two_ne_zero).1 hb8

/-- The effective buoyancy of the node background at time `s ≤ u ≤ τ'` does not depend on the
horizon. -/
theorem base_drive_ring_s_asm_1_aux_kappaC_clamp {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (m : ℕ) {τ' u s : ℝ}
    (hs : s ∈ Icc (T.pl.tIn m) u) (hu : u ≤ τ') :
    (T.nbg m u).kappaC s = (T.nbg m τ').kappaC s := by
  have hcl1 : max (min s u) (T.pl.tIn m) = s := by rw [min_eq_left hs.2, max_eq_left hs.1]
  have hcl2 : max (min s τ') (T.pl.tIn m) = s := by
    rw [min_eq_left (hs.2.trans hu), max_eq_left hs.1]
  change 2 * T.GamFlat m (min s u) (T.nodeRel m (max (min s u) (T.pl.tIn m)) + 0) /
      (g.r₀ + (T.node m (max (min s u) (T.pl.tIn m)) +
        (s - max (min s u) (T.pl.tIn m)) • _) 1) ^ 3 =
    2 * T.GamFlat m (min s τ') (T.nodeRel m (max (min s τ') (T.pl.tIn m)) + 0) /
      (g.r₀ + (T.node m (max (min s τ') (T.pl.tIn m)) +
        (s - max (min s τ') (T.pl.tIn m)) • _) 1) ^ 3
  rw [hcl1, hcl2, min_eq_left hs.2, min_eq_left (hs.2.trans hu), sub_self, zero_smul, zero_smul]

/-- The stretching rate of the node background does not depend on the horizon. -/
private theorem base_drive_ring_s_asm_1_aux_mu_clamp {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (m : ℕ) {τ' u : ℝ}
    (h0 : 0 ≤ T.pl.tIn m) (hτu : T.pl.tIn m < u) (hu : u ≤ τ')
    (hnode : ∀ t' ∈ Icc (T.pl.tIn m) τ',
      HasDerivWithinAt (T.node m) (T.Vlt m t' (T.nodeRel m t')) (Icc (T.pl.tIn m) τ') t') :
    ∀ s ∈ Icc (T.pl.tIn m) u, (T.nbg m u).mu s = (T.nbg m τ').mu s := by
  intro s hs
  have hτ : T.pl.tIn m < τ' := hτu.trans_le hu
  have hnode_u : ∀ t' ∈ Icc (T.pl.tIn m) u,
      HasDerivWithinAt (T.node m) (T.Vlt m t' (T.nodeRel m t')) (Icc (T.pl.tIn m) u) t' :=
    fun t' ht' ↦ (hnode t' ⟨ht'.1, ht'.2.trans hu⟩).mono (Icc_subset_Icc_right hu)
  have hvel : ∀ (b : ℝ) (_ : T.pl.tIn m < b)
      (_ : ∀ t' ∈ Icc (T.pl.tIn m) b,
        HasDerivWithinAt (T.node m) (T.Vlt m t' (T.nodeRel m t')) (Icc (T.pl.tIn m) b) t'),
      s ≤ b → nodeVel (T.nbg m b).xc s = T.Vlt m s (T.nodeRel m s) := by
    intro b hb hnb hsb
    have hd := TowerData.nbg_mu_eq_aux_clampExt (T.node m) (fun u ↦ T.Vlt m u (T.nodeRel m u))
        (T.pl.tIn m) b hb hnb s ⟨hs.1, hsb⟩
    change derivWithin (fun s' ↦ T.node m (max (min s' b) (T.pl.tIn m)) +
        (s' - max (min s' b) (T.pl.tIn m)) •
      derivWithin (T.node m) (Icc (T.pl.tIn m) b) (max (min s' b) (T.pl.tIn m))) (Ici 0) s = _
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s (Set.mem_Ici.2 (h0.trans hs.1)))
  have hrc : ∀ (b : ℝ), s ≤ b → g.rc (T.nbg m b).xc s = g.r₀ + (T.node m s) 1 := by
    intro b hsb
    change g.r₀ + (T.node m (max (min s b) (T.pl.tIn m)) +
        (s - max (min s b) (T.pl.tIn m)) • _) 1 = _
    rw [min_eq_left hsb, max_eq_left hs.1, sub_self, zero_smul, add_zero]
  change (nodeVel (T.nbg m u).xc s) 1 / g.rc (T.nbg m u).xc s =
      (nodeVel (T.nbg m τ').xc s) 1 / g.rc (T.nbg m τ').xc s
  rw [hvel u hτu hnode_u hs.2, hvel τ' hτ hnode (hs.2.trans hu), hrc u hs.2, hrc τ' (hs.2.trans hu)]

/-- The accumulated stretching of the node background does not depend on the horizon. -/
private theorem base_drive_ring_s_asm_1_aux_imu_clamp {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (m : ℕ) {τ' u : ℝ}
    (h0 : 0 ≤ T.pl.tIn m) (hτu : T.pl.tIn m < u) (hu : u ≤ τ')
    (hnode : ∀ t' ∈ Icc (T.pl.tIn m) τ',
      HasDerivWithinAt (T.node m) (T.Vlt m t' (T.nodeRel m t')) (Icc (T.pl.tIn m) τ') t') :
    ∀ s ∈ Icc (T.pl.tIn m) u, (T.nbg m u).imu s = (T.nbg m τ').imu s := by
  intro s hs
  change ∫ r in (T.nbg m u).tIn..s, (T.nbg m u).mu r = ∫ r in (T.nbg m τ').tIn..s, (T.nbg m τ').mu r
  have ht1 : (T.nbg m u).tIn = T.pl.tIn m := rfl
  have ht2 : (T.nbg m τ').tIn = T.pl.tIn m := rfl
  rw [ht1, ht2]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le hs.1] at hr
  exact base_drive_ring_s_asm_1_aux_mu_clamp T m h0 hτu hu hnode r ⟨hr.1, hr.2.trans hs.2⟩

/-- The inputs of the reduced equation at a time `u` of the run: stretching, buoyancy, gradient
error and swirl gradient bounds on `[0, u]`. -/
private theorem base_drive_ring_s_asm_1_aux_inputsAt {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ)
    (hB₀ : T₀.BaseOKRing Cg b)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁) (hB' : T'.BaseOKRing Cg b)
    (hreg : T'.RunRegular 0 t₁)
    (μbar κbar εD : ℝ) (hμ : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
      |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁)
    (hκr : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / b.kapC - 1| ≤ κbar)
    (hκC1 : ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁))
    (hE : ∀ s ∈ Icc 0 t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD)
    (κδ : ℝ)
    (hGnode : ∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ ∧ (T'.nbg 1 t₁).G s =
      (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s)
    (hμ0 : 0 ≤ μbar) (u : ℝ) (hu : u ∈ Icc 0 t₁) (hu0 : 0 < u) :
    T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80) (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev u ∧
    T'.RunRegular 0 u ∧
    (∀ t' ∈ Icc 0 u, |(T'.nbg 1 u).mu t'| ≤ μbar * t₁ / u ∧
      |(T'.nbg 1 u).imu t'| ≤ μbar * t₁ / u * u) ∧
    (∀ t' ∈ Icc 0 u, |(T'.nbg 1 u).kappaC t' / b.kapC - 1| ≤ κbar) ∧
    ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 u).kappaC s) (Icc 0 u) ∧
    (∀ s ∈ Icc 0 u,
      ‖(T'.nbg 1 u).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) ∧
    (∀ s ∈ Icc 0 u, ∃ cG : ℝ, |cG - 1| ≤ κδ ∧
      (T'.nbg 1 u).G s = (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s) := by
  have hA := hrun.1
  have ht0' : T'.pl.t 0 = T₀.pl.t 0 := (hA.pl.times 0 le_rfl).1
  have ht00 : T₀.pl.t 0 = 0 := by rw [← ht0']; exact hB'.t_zero
  have htIn : T'.pl.tIn 1 = 0 := by change T'.pl.t 0 = 0; exact hB'.t_zero
  have htIn0 : T₀.pl.tIn 1 = 0 := ht00
  have hdiffu : DifferentiableAt ℝ T'.pl.ψ u :=
    base_drive_ring_s_cyl_5_aux_psiDiff Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB' u hu
  have hβ : (T₀.pl.P 1).β = 1 / 80 := hB₀.beta1
  have hrun' : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (T₀.pl.P 1).β
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ := by
    grind
  have hru := Tower.isPartialRun_restrict K hK χ₀ hχ η T₀ T' b 0 c t₁ u hrun'
    (Set.subsingleton_of_forall_eq 0 (fun i hi ↦ Nat.le_zero.mp hi) |>.monotoneOn _) (by rw [htIn0])
    ⟨by rw [ht00]; exact hu.1, hu.2⟩ hdiffu
  rw [hβ] at hru
  refine ⟨hru, hreg.mono hu.2, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNK, -⟩ := id hrun
    have hnode : ∀ t' ∈ Icc (T'.pl.tIn 1) t₁,
        HasDerivWithinAt (T'.node 1) (T'.Vlt 1 t' (T'.nodeRel 1 t')) (Icc (T'.pl.tIn 1) t₁) t' :=
      fun t' ht' ↦ hNK.nodes 1 le_rfl t' ht' (by rw [htIn] at ht'; exact ht'.1)
    have htu : T'.pl.tIn 1 < u := by rw [htIn]; exact hu0
    intro t' ht'
    have ht'e : t' ∈ Icc (T'.pl.tIn 1) u := by rw [htIn]; exact ht'
    have hmu := base_drive_ring_s_asm_1_aux_mu_clamp T' 1 (by rw [htIn]) htu hu.2 hnode t' ht'e
    have himu := base_drive_ring_s_asm_1_aux_imu_clamp T' 1 (by rw [htIn]) htu hu.2 hnode t' ht'e
    obtain ⟨h1, h2⟩ := hμ t' ⟨ht'.1, ht'.2.trans hu.2⟩
    have hsc : μbar ≤ μbar * t₁ / u := by
      rw [le_div_iff₀ hu0]; exact mul_le_mul_of_nonneg_left hu.2 hμ0
    refine ⟨?_, ?_⟩
    · rw [hmu]; exact h1.trans hsc
    · rw [himu, div_mul_cancel₀ _ hu0.ne']; exact h2
  · intro t' ht'
    rw [base_drive_ring_s_asm_1_aux_kappaC_clamp T' 1 (by rw [htIn]; exact ht') hu.2]
    exact hκr t' ⟨ht'.1, ht'.2.trans hu.2⟩
  · exact (hκC1.mono (Icc_subset_Icc_right hu.2)).congr fun s hs ↦
        base_drive_ring_s_asm_1_aux_kappaC_clamp T' 1 (by rw [htIn]; exact hs) hu.2
  · intro s hs
    have e1 := (K0c_nbg_clamp T' 1 t₁ s (hs.2.trans hu.2)).1
    have e2 := (K0c_nbg_clamp T' 1 u s hs.2).1
    rw [e2, ← e1]; exact hE s ⟨hs.1, hs.2.trans hu.2⟩
  · intro s hs
    obtain ⟨cG, h1, h2⟩ := hGnode s ⟨hs.1, hs.2.trans hu.2⟩
    refine ⟨cG, h1, ?_⟩
    have e1 := (K0c_nbg_clamp T' 1 t₁ s (hs.2.trans hu.2)).2
    have e2 := (K0c_nbg_clamp T' 1 u s hs.2).2
    rw [e2, ← e1]; exact h2

/-- After the crossing: the dressed reduced run has `s_v ∈ [1.8994, 1.9084]`, coast rate in
`[1.3965, 1.4112]`, `C = ψ₀/tan ψ₀`, `1 ≤ Φ ≤ 1.55`, and before the crossing `|C| ≤ 1` and `Φ` below
its crossing value. -/
private theorem base_drive_ring_s_asm_1_aux_post {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme)
    (hW : LandingWindowsW) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁) (hB' : T'.BaseOKRing Cg b)
    (hms : T₀.pl.manStart 1 ≤ t₁) (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (hreg : T'.RunRegular 0 t₁)
    (εD Bξ εL : ℝ) (hεD : 0 ≤ εD) (hBξ : 1 ≤ Bξ) (hεL : 0 ≤ εL) (hεL2 : εL ≤ 1 / 2)
    (hE : ∀ s ∈ Icc 0 t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD)
    (hξ : ∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ Bξ)
    (hlev : ∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ εL)
    (κδ : ℝ) (hκδ : 0 ≤ κδ)
    (hGnode : ∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ ∧ (T'.nbg 1 t₁).G s =
      (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s)
    (μbar κbar : ℝ) (hμ : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
      |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁)
    (hκr : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / b.kapC - 1| ≤ κbar)
    (hκC1 : ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁))
    (hε : 4 * (μbar * t₁ + κbar) + 4 * εL + 4 * κδ ≤ 0.0008)
    (hηs : 24 * μbar * t₁ + 8 * Bξ * (1 + 2 * Bξ) * εD /
      Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002) :
    ∃ (dR : ReducedSystem.Dressing) (sv σv : ℝ), dR.IsC1 ∧
      (∀ r, |dR.ε₁ r| ≤ 0.0015 ∧ |dR.ε₂ r| ≤ 0.0015 ∧ |dR.ε₃ r| ≤ 0.0015) ∧
      (∀ r, |dR.Λ r| ≤ 0.00032) ∧ (∀ r, |dR.ηadd r| ≤ 0.002) ∧
      0 < sv ∧
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
          T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
        (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁) ∧
      T'.pl.zOf 0 0 = rsInit (T'.pl.psi0 1) 0 (T'.pl.growth 1 (T'.pl.manStart 1))
        (Real.tanh (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1) *
          T'.pl.growth 1 (T'.pl.manStart 1)) ∧
      0 < T'.pl.growth 1 (T'.pl.manStart 1) ∧
      (∀ sv' : ℝ, Evolution.Crossed T' 0 sv' → T'.pl.ofSlow 0 sv' ≤ t₁ →
          sv' ∈ Icc (1.8994 : ℝ) 1.9084) ∧
      (∀ σ ∈ Icc 0 (T'.pl.slow 0 t₁), T'.pl.ψ (T'.pl.ofSlow 0 σ) =
        T'.pl.psi0 1 * ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv (fun s' ↦
          T'.pl.childC 0 (T'.pl.ofSlow 0 s')) σ) ∧
      (∀ σ ∈ Icc 0 (min (T'.pl.slow 0 t₁) sv),
        T'.pl.ψ (T'.pl.ofSlow 0 σ) / T'.pl.psi0 1 = flatControl σ) ∧
      (∀ σ ∈ Ico 0 (min (T'.pl.slow 0 t₁) sv),
        overTilt (T'.pl.psi0 1) (flatControl σ) (T'.pl.childC 0 (T'.pl.ofSlow 0 σ)) < 1) ∧
      (sv ≤ T'.pl.slow 0 t₁ →
        (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
          (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) ∧
        overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 ∧
        sv ∈ Icc (1.8994 : ℝ) 1.9084 ∧ σv ∈ Icc (1.3965 : ℝ) 1.4112 ∧
        ReducedSystem.dressedCoastSigma (T'.pl.psi0 1) dR sv (T'.pl.zOf 0 sv) ∈
          Icc (1.3965 : ℝ) 1.4112 ∧
        (T'.pl.zOf 0 sv).C = T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ∧ 1 ≤ (T'.pl.zOf 0 sv).Φ ∧
        (T'.pl.zOf 0 sv).Φ ≤ 1.55 ∧
        (∀ s ∈ Icc 0 sv, |(T'.pl.zOf 0 s).C| ≤ 1 ∧ 0 ≤ (T'.pl.zOf 0 s).Φ ∧
          (T'.pl.zOf 0 s).Φ ≤ (T'.pl.zOf 0 sv).Φ)) := by
  obtain ⟨hψeq, hϖeq, -, -, hmsL, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψ₀pos : 0 < T'.pl.psi0 1 := by rw [hψeq]; positivity
  have hψ₀le : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψeq]; exact Tower.base_drive_aux_psi0_small
  have hϖ : 0 < T'.pl.varpiS 0 := by rw [hϖeq]; positivity
  have hmsEq : T₀.pl.manStart 1 = T'.pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have hms' : T'.pl.manStart 1 ≤ t₁ := by rw [← hmsEq]; exact hms
  have hslow : ∀ t, T'.pl.slow 0 t = T'.pl.varpiS 0 * (t - T'.pl.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ σ, T'.pl.ofSlow 0 σ = T'.pl.manStart 1 + σ / T'.pl.varpiS 0 := fun σ ↦ rfl
  obtain ⟨dR, hdR, hbox, hsol, hinit⟩ :=
    base_reduced_ring Cg b K hK χ₀ hχ η T₀ T' c t₁ hrun hB' hms hag hreg
    εD Bξ εL hεD hBξ hεL hεL2 hE hξ hlev κδ hκδ hGnode
    μbar κbar (4 * (μbar * t₁ + κbar) + 4 * εL + 4 * κδ) (24 * μbar * t₁ + 8 * Bξ * (1 + 2 * Bξ) *
      εD / Real.sqrt (b.kapC * T'.pl.base.A0))
    hμ hκr hκC1 le_rfl (by linarith) (le_of_eq (by ring))
  have heps : ∀ r, |dR.ε₁ r| ≤ 0.0015 ∧ |dR.ε₂ r| ≤ 0.0015 ∧ |dR.ε₃ r| ≤ 0.0015 := fun r ↦
    ⟨(hbox.eps1 r).trans (by linarith), (hbox.eps2 r).trans (by linarith),
      (hbox.eps3 r).trans (by linarith)⟩
  have hΛ : ∀ r, |dR.Λ r| ≤ 0.00032 := fun r ↦ by rw [hbox.lam r, abs_zero]; norm_num
  have hηd : ∀ r, |dR.ηadd r| ≤ 0.002 := fun r ↦ (hbox.eta r).trans (by linarith)
  have hms0 : 0 ≤ T'.pl.manStart 1 := by
    rw [hmsL]; exact div_nonneg T'.pl.base.firstFreeLength_pos.le (Real.sqrt_nonneg _)
  have hΘ₀ : 0 < T'.pl.growth 1 (T'.pl.manStart 1) := by
    rw [(hB'.free_growth _ ⟨hms0, le_rfl⟩).1]; exact Real.cosh_pos _
  have hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv := by
    intro sv hsv hbef hat hle
    have hw := base_sv_window_ring Cg b K hK χ₀ hχ η T₀ T' c hW t₁ hrun hB' hms hag hϖ hψ₀pos hψ₀le
        dR hdR _ _ hbox
      (by linarith) (by linarith) hsol hinit sv ⟨hsv, hbef, hat⟩ hle
    linarith [hw.1.1]
  obtain ⟨sv, σv, hsv, hctl, -, hflat, -, hbefU, hpost⟩ :=
    base_prefix_is_preCrossing_ring Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB'
    hϖ hψ₀pos hΘ₀ hsvc (by linarith) t₁ ⟨hms', le_rfl⟩ dR hdR hsol
  have hwinF : ∀ sv' : ℝ, Evolution.Crossed T' 0 sv' → T'.pl.ofSlow 0 sv' ≤ t₁ →
      sv' ∈ Icc (1.8994 : ℝ) 1.9084 := fun sv' hcr' hle' ↦
    (base_sv_window_ring Cg b K hK χ₀ hχ η T₀ T' c hW t₁ hrun hB' hms hag hϖ hψ₀pos hψ₀le
      dR hdR _ _ hbox
      (by linarith) (by linarith) hsol hinit sv' hcr' hle').1
  refine ⟨dR, sv, σv, hdR, heps, hΛ, hηd, hsv, hsol, hinit, hΘ₀, hwinF, fun σ hσ ↦
      ?_, hflat, fun σ hσ ↦ hbefU σ hσ, fun hsvS ↦ ?_⟩
  · rw [← hctl σ hσ, mul_div_cancel₀ _ hψ₀pos.ne']
  obtain ⟨hbef, hat, -, _, hσveq, -, -, -⟩ := hpost hsvS
  have hsvt : T'.pl.ofSlow 0 sv ≤ t₁ := by
    have : sv / T'.pl.varpiS 0 ≤ t₁ - T'.pl.manStart 1 := by
      rw [div_le_iff₀ hϖ]; have := hsvS; rw [hslow] at this; linarith
    rw [hofSlow]; linarith
  obtain ⟨hsvI, hσvI, -, -, -, hCsv, -, -, hΦsv⟩ :=
    base_sv_window_ring Cg b K hK χ₀ hχ η T₀ T' c hW t₁ hrun hB' hms hag
    hϖ hψ₀pos hψ₀le dR hdR _ _ hbox (by linarith) (by linarith) hsol hinit sv ⟨hsv, hbef, hat⟩ hsvt
  set w : ℝ := Real.tanh (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1) with hw
  have hw0 : 0 ≤ w := by
    rw [hw, Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg (Real.sqrt_nonneg _) hms0))
        (Real.cosh_pos _).le
  have hw1 : w ≤ 3 / 2 := by
    rw [hw, Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)]
    have := Real.sinh_lt_cosh (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1)
    linarith [Real.cosh_pos (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1)]
  have hboxI : InBox (T'.pl.psi0 1) 0 w :=
    ⟨hψ₀pos, hψ₀le, ⟨le_rfl, zero_le_one⟩, ⟨hw0, hw1⟩, by norm_num⟩
  have hctl' : ∀ s ∈ Icc 0 sv, T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1 =
      flatControl s := fun s hs ↦
    hflat s ⟨hs.1, le_min (hs.2.trans hsvS) hs.2⟩
  have hsolv : ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR flatControl (T'.pl.zOf 0) 0 sv := by
    refine ⟨hsol.1.mono (Icc_subset_Icc le_rfl hsvS), fun s hs ↦ ?_⟩
    have h := hsol.2 s ⟨hs.1, hs.2.trans_le hsvS⟩
    simp only [hctl' s ⟨hs.1.le, hs.2.le⟩] at h
    exact h
  have hbef' : ∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s) (T'.pl.zOf 0 s).C < 1 :=
    fun s hs ↦ hbef s hs
  have hcr' : overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.zOf 0 sv).C = 1 := hat
  let R : ReducedSystem.DressedPreCrossingRun (T'.pl.psi0 1) 0 (T'.pl.growth 1 (T'.pl.manStart 1)) w
       flatControl dR :=
    ⟨T'.pl.zOf 0, sv, hΘ₀, hsv, hsolv, hinit, hbef', hcr'⟩
  obtain ⟨-, hpre, hΦ155⟩ :=
    ReducedSystem.flat_preCrossingRun_exists_dressed_bounds_aux (T'.pl.psi0 1) 0 _ w hboxI dR
      heps hΛ hηd R
  exact ⟨hbef, hat, hsvI, by rw [hσveq]; exact hσvI, hσvI, hCsv, hΦsv, hΦ155, hpre⟩

/-- The base run crosses before slow time `2.1`: while it is under tilt its slow clock is at most
`2.1`. -/
private theorem base_drive_ring_s_asm_1_aux_cross {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme)
    (hW : LandingWindowsW) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁) (hB' : T'.BaseOKRing Cg b)
    (hms : T₀.pl.manStart 1 ≤ t₁) (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (hreg : T'.RunRegular 0 t₁)
    (εD Bξ εL : ℝ) (hεD : 0 ≤ εD) (hBξ : 1 ≤ Bξ) (hεL : 0 ≤ εL) (hεL2 : εL ≤ 1 / 2)
    (hE : ∀ s ∈ Icc 0 t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD)
    (hξ : ∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ Bξ)
    (hlev : ∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ εL)
    (κδ : ℝ) (hκδ : 0 ≤ κδ)
    (hGnode : ∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ ∧ (T'.nbg 1 t₁).G s =
      (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s)
    (μbar κbar : ℝ) (hμ : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
      |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁)
    (hκr : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / b.kapC - 1| ≤ κbar)
    (hκC1 : ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁))
    (hε : 4 * (μbar * t₁ + κbar) + 4 * εL + 4 * κδ ≤ 0.0008)
    (hηs : 24 * μbar * t₁ + 8 * Bξ * (1 + 2 * Bξ) * εD /
      Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002) :
    ∀ s ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ s →
      (∀ s' ∈ Icc 0 (T'.pl.slow 0 s),
        overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) < 1) →
      T'.pl.slow 0 s ≤ 2.1 := by
  intro s hs _ hunc
  obtain ⟨hψeq, hϖeq, -, -, hmsL, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψ₀pos : 0 < T'.pl.psi0 1 := by rw [hψeq]; positivity
  have hψ₀le : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψeq]; exact Tower.base_drive_aux_psi0_small
  have hϖ : 0 < T'.pl.varpiS 0 := by rw [hϖeq]; positivity
  have hmsEq : T₀.pl.manStart 1 = T'.pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have hms' : T'.pl.manStart 1 ≤ t₁ := by rw [← hmsEq]; exact hms
  have hslow : ∀ t, T'.pl.slow 0 t = T'.pl.varpiS 0 * (t - T'.pl.manStart 1) := fun t ↦ rfl
  have hslow_le : T'.pl.slow 0 s ≤ T'.pl.slow 0 t₁ := by
    rw [hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hϖ.le
  obtain ⟨dR, hdR, hbox, hsol, hinit⟩ :=
    base_reduced_ring Cg b K hK χ₀ hχ η T₀ T' c t₁ hrun hB' hms hag hreg
    εD Bξ εL hεD hBξ hεL hεL2 hE hξ hlev κδ hκδ hGnode
    μbar κbar (4 * (μbar * t₁ + κbar) + 4 * εL + 4 * κδ) (24 * μbar * t₁ + 8 * Bξ * (1 + 2 * Bξ) *
      εD / Real.sqrt (b.kapC * T'.pl.base.A0))
    hμ hκr hκC1 le_rfl (by linarith) (le_of_eq (by ring))
  have heps : ∀ r, |dR.ε₁ r| ≤ 0.0015 ∧ |dR.ε₂ r| ≤ 0.0015 ∧ |dR.ε₃ r| ≤ 0.0015 := fun r ↦
    ⟨(hbox.eps1 r).trans (by linarith), (hbox.eps2 r).trans (by linarith),
      (hbox.eps3 r).trans (by linarith)⟩
  have hΛ : ∀ r, |dR.Λ r| ≤ 0.00032 := fun r ↦ by rw [hbox.lam r, abs_zero]; norm_num
  have hηd : ∀ r, |dR.ηadd r| ≤ 0.002 := fun r ↦ (hbox.eta r).trans (by linarith)
  have hms0 : 0 ≤ T'.pl.manStart 1 := by
    rw [hmsL]; exact div_nonneg T'.pl.base.firstFreeLength_pos.le (Real.sqrt_nonneg _)
  have hΘ₀ : 0 < T'.pl.growth 1 (T'.pl.manStart 1) := by
    rw [(hB'.free_growth _ ⟨hms0, le_rfl⟩).1]; exact Real.cosh_pos _
  have hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv := by
    intro sv hsv hbef hat hle
    have hw := base_sv_window_ring Cg b K hK χ₀ hχ η T₀ T' c hW t₁ hrun hB' hms hag hϖ hψ₀pos hψ₀le
        dR hdR _ _ hbox
      (by linarith) (by linarith) hsol hinit sv ⟨hsv, hbef, hat⟩ hle
    linarith [hw.1.1]
  obtain ⟨sv, σv, hsv, -, -, hflat, -, -, hpost⟩ :=
    base_prefix_is_preCrossing_ring Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB'
    hϖ hψ₀pos hΘ₀ hsvc (by linarith) t₁ ⟨hms', le_rfl⟩ dR hdR hsol
  have hsvgt : T'.pl.slow 0 s < sv := by
    by_contra h; push Not at h
    obtain ⟨-, hat, -⟩ := hpost (h.trans hslow_le)
    have := hunc sv ⟨hsv.le, h⟩
    linarith
  have hgd : ∀ t ∈ Ioo (0 : ℝ) (T'.pl.slow 0 s), HasDerivAt (T'.pl.zOf 0)
      (ReducedSystem.dressedRsField (T'.pl.psi0 1) dR t (flatControl t) (T'.pl.zOf 0 t)) t := by
    intro t ht
    have h := hsol.2 t ⟨ht.1, ht.2.trans_le hslow_le⟩
    have hp : T'.pl.ψ (T'.pl.ofSlow 0 t) / T'.pl.psi0 1 = flatControl t :=
      hflat t ⟨ht.1.le, le_min (ht.2.le.trans hslow_le) (ht.2.trans hsvgt).le⟩
    simp only [hp] at h; exact h
  have hg0 : T'.pl.zOf 0 0 = rsInit (T'.pl.psi0 1) 0 (T'.pl.growth 1 (T'.pl.manStart 1))
      ((Real.tanh (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1) *
        T'.pl.growth 1 (T'.pl.manStart 1) /
        T'.pl.growth 1 (T'.pl.manStart 1)) * T'.pl.growth 1 (T'.pl.manStart 1)) := by
    rw [hinit, div_mul_cancel₀ _ hΘ₀.ne']
  exact Tower.dressed_prefix_cross21 hψ₀pos hψ₀le ⟨by simp, by rw [mul_zero]; norm_num⟩ hdR
      heps hΛ hηd hg0
    (hsol.1.mono (Icc_subset_Icc le_rfl hslow_le)) hgd (fun s' hs' ↦ hunc s' hs')

/-- While `|ξ₁| ≤ 8/ψ₀` the child slope stays at most 7 in size. -/
private theorem base_drive_ring_s_asm_1_aux_capAt {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme)
    (hW : LandingWindowsW)
    (t₁ : ℝ) (hB₀ : T₀.BaseOKRing Cg b)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁) (hB' : T'.BaseOKRing Cg b)
    (hreg : T'.RunRegular 0 t₁)
    (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (hfw₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧ T₀.pl.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1)
    (hov : ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20)
    (μbar κbar εD : ℝ) (hμ : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
      |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁)
    (hκr : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / b.kapC - 1| ≤ κbar)
    (hκC1 : ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁))
    (hE : ∀ s ∈ Icc 0 t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD)
    (κδ : ℝ) (hκδ : 0 ≤ κδ)
    (hGnode : ∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ ∧ (T'.nbg 1 t₁).G s =
      (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s)
    (hsmall : 0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧ 0 ≤ κδ ∧ κδ ≤ 1 ∧
      4 * (μbar * t₁ + κbar) + 4 * (εD * (8 / T'.pl.psi0 1) * t₁) + 4 * κδ ≤ 0.0008 ∧
      εD * (8 / T'.pl.psi0 1) * t₁ ≤ 1e-4 ∧
      24 * μbar * t₁ + 8 * (8 / T'.pl.psi0 1) * (1 + 16 / T'.pl.psi0 1) * εD /
        Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002 ∧
      εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-4 ∧
      εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6)
    (hwf : (T'.nbg 1 t₁).WellFormed)
    (hlev0 : inner ℝ (perp (T'.pl.xiN 1 (T₀.pl.t 0))) (T'.pl.xiN 0 (T₀.pl.t 0)) = 1) :
    ∀ u ∈ Icc 0 t₁, (∀ s ∈ Icc 0 u, ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1) →
    ∀ s ∈ Icc 0 u, |T'.pl.childC 0 s| ≤ 7 := by
  intro u hu hξu s hs
  obtain ⟨hμ0, _, hεD0, -, -, hε8, hεLev, hηs, _, -⟩ := hsmall
  obtain ⟨hψeq, hϖeq, -, -, hmsL, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψ₀pos : 0 < T'.pl.psi0 1 := by rw [hψeq]; positivity
  have hψ₀le : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψeq]; exact Tower.base_drive_aux_psi0_small
  have hϖ : 0 < T'.pl.varpiS 0 := by rw [hϖeq]; positivity
  have hmsEq : T₀.pl.manStart 1 = T'.pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have ht00 : T₀.pl.t 0 = 0 := by have h := (hrun.1.pl.times 0 le_rfl).1; rw [← h]; exact hB'.t_zero
  have hs1 : s ∈ Icc 0 t₁ := ⟨hs.1, hs.2.trans hu.2⟩
  by_cases hsm : s < T'.pl.manStart 1
  · rw [base_drive_ring_s_cyl_5_aux_lowC_window T₀ T' t₁ hB₀ hB' hag
        hfw₀ s hs1 hsm, abs_zero]; norm_num
  push Not at hsm
  have hms' : T'.pl.manStart 1 ≤ u := hsm.trans hs.2
  have hms0 : 0 < T'.pl.manStart 1 := by
    rw [hmsL]; exact div_pos (by linarith [T'.pl.base.firstFreeLength_pos])
        (Real.sqrt_pos.2 (by norm_num))
  have hu0 : 0 < u := hms0.trans_le hms'
  obtain ⟨hruu, hregu, hμu, hκru, hκC1u, hEu, hGu⟩ :=
    base_drive_ring_s_asm_1_aux_inputsAt Cg b K hK χ₀ hχ η T₀ T' c t₁ hB₀ hrun hB' hreg
    μbar κbar εD hμ hκr hκC1 hE κδ hGnode hμ0 u hu hu0
  have hE' : ∀ s ∈ Icc (T₀.pl.t 0) t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD := by
    rw [ht00]; exact hE
  have hlevu := base_drive_ring_s_cyl_5_aux_levelSub Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB'
      hwf hlev0 εD hE' u hu
    (8 / T'.pl.psi0 1) (by positivity) hξu
  set εL : ℝ := εD * (8 / T'.pl.psi0 1) * u
  have hεL0 : 0 ≤ εL := by positivity
  have hεL1 : εL ≤ 1e-4 := by
    have h1 : εL ≤ εD * (8 / T'.pl.psi0 1) * t₁ := mul_le_mul_of_nonneg_left hu.2 (by positivity)
    have h2 : εD * (8 / T'.pl.psi0 1) * t₁ ≤ 1e-4 := by linarith
    exact h1.trans h2
  have hlevu' : ∀ s ∈ Icc 0 u, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤
      εL := fun s' hs' ↦
    (hlevu s' hs').trans (mul_le_mul_of_nonneg_left hs'.2 (by positivity))
  have hBξ1 : 1 ≤ 8 / T'.pl.psi0 1 := by rw [le_div_iff₀ hψ₀pos]; linarith
  have hεu : 4 * (μbar * t₁ / u * u + κbar) + 4 * εL + 4 * κδ ≤ 0.0008 := by
    rw [div_mul_cancel₀ _ hu0.ne']
    linarith [hεL1, show εL ≤ εD * (8 / T'.pl.psi0 1) * t₁ from mul_le_mul_of_nonneg_left
      hu.2 (by positivity)]
  have hηsu : 24 * (μbar * t₁ / u) * u + 8 * (8 / T'.pl.psi0 1) *
      (1 + 2 * (8 / T'.pl.psi0 1)) * εD /
      Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002 := by
    have e1 : 24 * (μbar * t₁ / u) * u = 24 * μbar * t₁ := by field_simp
    have e2 : (1 + 2 * (8 / T'.pl.psi0 1)) = (1 + 16 / T'.pl.psi0 1) := by ring
    rw [e1, e2]; exact hηs
  have hmsu : T₀.pl.manStart 1 ≤ u := by rw [hmsEq]; exact hms'
  obtain ⟨dR, sv, σv, _, heps, hΛ, hηd, hsv, hsol, hinit, _, hwinF, hctl, hflat, hbefU, hpost⟩ :=
    base_drive_ring_s_asm_1_aux_post Cg b K hK χ₀ hχ η T₀ T' c hW u hruu hB' hmsu hag hregu εD
      (8 / T'.pl.psi0 1) εL hεD0 hBξ1 hεL0
      (by linarith) hEu hξu hlevu' κδ hκδ hGu (μbar * t₁ / u) κbar hμu hκru hκC1u hεu hηsu
  have hslow : ∀ t, T'.pl.slow 0 t = T'.pl.varpiS 0 * (t - T'.pl.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ σ, T'.pl.ofSlow 0 σ = T'.pl.manStart 1 + σ / T'.pl.varpiS 0 := fun σ ↦ rfl
  have hofs : ∀ t, T'.pl.ofSlow 0 (T'.pl.slow 0 t) = t := fun t ↦ by
    rw [hofSlow, hslow]; field_simp; ring
  set Su : ℝ := T'.pl.slow 0 u with hSu
  set σ : ℝ := T'.pl.slow 0 s with hσ
  have hσ0 : 0 ≤ σ := by rw [hσ, hslow]; exact mul_nonneg hϖ.le (by linarith)
  have hσS : σ ≤ Su := by
    rw [hσ, hSu, hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hϖ.le
  have hCs : T'.pl.childC 0 s = (T'.pl.zOf 0 σ).C := by
    change _ = T'.pl.childC 0 (T'.pl.ofSlow 0 σ); rw [hσ, hofs]
  have hSut : Su ≤ T'.pl.slow 0 t₁ := by
    rw [hSu, hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hϖ.le
  rw [hCs]
  rcases eq_or_lt_of_le hms' with hEq | hmsLt
  · have hSu0 : Su = 0 := by rw [hSu, hslow, ← hEq, sub_self, mul_zero]
    have hσ00 : σ = 0 := le_antisymm (hSu0 ▸ hσS) hσ0
    rw [hσ00, hinit]; simp [rsInit, St.C]
  have hSu0 : 0 < Su := by rw [hSu, hslow]; exact mul_pos hϖ (by linarith)
  have hmin21 : min Su sv ≤ 2.1 := by
    rcases le_or_gt sv Su with h | h
    · rw [min_eq_right h]; linarith [(hpost h).2.2.1.2]
    · rw [min_eq_left h.le]
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hman, -, -, -, -⟩ := id hruu
      obtain ⟨ψref, pe, Cc, SD, -, -, hexc, hCψ⟩ := hman (show T'.pl.manStart (0 + 1) ≤ u from hms')
      obtain ⟨sv'', σv'', hsv'', hbefore'', hcross'', -, -, -⟩ := hexc
      have hCc : ∀ r ∈ Icc 0 Su, Cc r = T'.pl.childC 0 (T'.pl.ofSlow 0 r) := by
        intro r hr
        have ht : T'.pl.ofSlow 0 r ∈ Icc (T'.pl.manStart (0 + 1)) u := by
          rw [hofSlow]; constructor
          · have := div_nonneg hr.1 hϖ.le; change T'.pl.manStart 1 ≤ _; linarith
          · have h2 : r / T'.pl.varpiS 0 ≤ u - T'.pl.manStart 1 := by
              rw [div_le_iff₀ hϖ]; have := hr.2; rw [hSu, hslow] at this; linarith
            linarith
        have h1 := (hCψ _ ht).1
        have hsl : T'.pl.slow 0 (T'.pl.ofSlow 0 r) = r := by rw [hslow, hofSlow]; field_simp; ring
        rw [hsl] at h1; exact h1
      rcases lt_or_ge Su sv'' with hlt | hge
      · have hunc : ∀ s' ∈ Icc 0 (T'.pl.slow 0 u),
            overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) < 1 := by
          intro s' hs'
          have := hbefore'' s' ⟨hs'.1, lt_of_le_of_lt hs'.2 hlt⟩
          rwa [hCc s' hs'] at this
        exact base_drive_ring_s_asm_1_aux_cross Cg b K hK χ₀ hχ η T₀ T' c hW u hruu hB' hmsu hag
            hregu εD (8 / T'.pl.psi0 1) εL hεD0
          hBξ1 hεL0 (by linarith) hEu hξu hlevu' κδ hκδ hGu (μbar * t₁ / u) κbar hμu hκru
            hκC1u hεu hηsu u
          ⟨hu0.le, le_rfl⟩ hms' hunc
      · have heq : sv'' = Su := by
          by_contra hne
          have hlt : sv'' < Su := lt_of_le_of_ne hge hne
          have := hbefU sv'' ⟨hsv''.le, lt_min hlt (hlt.trans h)⟩
          rw [← hCc sv'' ⟨hsv''.le, hge⟩] at this; linarith
        have hcr : Evolution.Crossed T' 0 Su := by
          refine ⟨hSu0, fun r hr ↦ ?_, ?_⟩
          · have := hbefore'' r ⟨hr.1, heq ▸ hr.2⟩; rwa [hCc r ⟨hr.1, hr.2.le⟩] at this
          · have := hcross''; rw [heq] at this; rwa [hCc Su ⟨hSu0.le, le_rfl⟩] at this
        have hw := hwinF Su hcr (by rw [hSu, hofs])
        linarith [hw.2]
  by_cases hσv : σ ≤ sv
  · have hT1 : 0 < min Su sv := lt_min hSu0 hsv
    have henv := base_drive_ring_s_cyl_5_aux_preEnv T' hB' u dR sv heps hΛ hηd hsol hflat hinit
        (min Su sv) hT1
      (hmin21.trans (by norm_num)) le_rfl σ ⟨hσ0, le_min hσS hσv⟩
    obtain ⟨-, hClo, hChi⟩ := henv
    have hσ21 : σ ≤ 2.1 := (le_min hσS hσv).trans hmin21
    have hup : 1.0015 * σ ^ 2 / 2 + 0.01 * σ ≤ 3 := by nlinarith [hσ0, hσ21]
    rw [abs_le]; constructor <;> linarith [hClo, hChi, hup, hσ0]
  · push Not at hσv
    have hsvS : sv ≤ Su := hσv.le.trans hσS
    obtain ⟨hbef, hat, _, hσvI, hσt, hCsv, hΦ1, -, -⟩ := hpost hsvS
    have hcr : Evolution.Crossed T' 0 sv := ⟨hsv, hbef, hat⟩
    have hΔ : Su - sv ≤ 1.65 := by
      have h1 := hov sv hcr
      have hD : c.D ≤ 1.60 := by have := c.le; simpa [Tower.flatScheme] using this
      linarith
    have hcap := zOf_post_bounds T' hψ₀pos hψ₀le c u dR sv σv heps hΛ hηd hsv hsol hctl
        hσvI hCsv hΦ1 hσt.2
      1.65 5.5 3.7 (by norm_num) (by norm_num) (by norm_num) hsvS hΔ
      σ ⟨hσv.le, hσS⟩
    have htanpos : 0 < Real.tan (T'.pl.psi0 1) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hψ₀pos (by linarith [Real.pi_gt_three])
    have hfl0 : 0 ≤ T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) := div_nonneg hψ₀pos.le htanpos.le
    rw [abs_le]; constructor <;> linarith [hcap.1.1, hcap.1.2]

/-- Main step of the base drive: the base drive holds, the run ends before `manStart + 3.75/ϖ₀`, and
after the manoeuvre start the child slope is at most `5.5`. -/
private theorem base_drive_ring_s_cyl_5_aux_main {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme)
    (hW : LandingWindowsW)
    (t₁ : ℝ) (hB₀ : T₀.BaseOKRing Cg b)
    (hψ₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.ψ t' = 0)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (hreg : T'.RunRegular 0 t₁)
    (hms : T₀.pl.manStart 1 ≤ t₁) (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (hfw₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧ T₀.pl.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1)
    (hov : ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20)
    (εD : ℝ) (hεD : 0 ≤ εD) (hεsmall : εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-4)
    (hE : ∀ s ∈ Icc 0 t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD)
    (hcapAtF : (T'.nbg 1 t₁).WellFormed →
      inner ℝ (perp (T'.pl.xiN 1 (T₀.pl.t 0))) (T'.pl.xiN 0 (T₀.pl.t 0)) = 1 →
      ∀ u ∈ Icc 0 t₁, (∀ s ∈ Icc 0 u, ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1) →
      ∀ s ∈ Icc 0 u, |T'.pl.childC 0 s| ≤ 7)
    (hpostF : (∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1) →
      (∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤
        εD * (8 / T'.pl.psi0 1) * t₁) →
      ∃ (dR : ReducedSystem.Dressing) (sv σv : ℝ), dR.IsC1 ∧
      (∀ r, |dR.ε₁ r| ≤ 0.0015 ∧ |dR.ε₂ r| ≤ 0.0015 ∧ |dR.ε₃ r| ≤ 0.0015) ∧
      (∀ r, |dR.Λ r| ≤ 0.00032) ∧ (∀ r, |dR.ηadd r| ≤ 0.002) ∧
      0 < sv ∧
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
        T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
        (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁) ∧
      T'.pl.zOf 0 0 = rsInit (T'.pl.psi0 1) 0 (T'.pl.growth 1 (T'.pl.manStart 1))
        (Real.tanh (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1) *
          T'.pl.growth 1 (T'.pl.manStart 1)) ∧
      0 < T'.pl.growth 1 (T'.pl.manStart 1) ∧
      (∀ sv' : ℝ, Evolution.Crossed T' 0 sv' → T'.pl.ofSlow 0 sv' ≤ t₁ →
        sv' ∈ Icc (1.8994 : ℝ) 1.9084) ∧
      (∀ σ ∈ Icc 0 (T'.pl.slow 0 t₁), T'.pl.ψ (T'.pl.ofSlow 0 σ) =
        T'.pl.psi0 1 * ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv (fun s' ↦
          T'.pl.childC 0 (T'.pl.ofSlow 0 s')) σ) ∧
      (∀ σ ∈ Icc 0 (min (T'.pl.slow 0 t₁) sv),
        T'.pl.ψ (T'.pl.ofSlow 0 σ) / T'.pl.psi0 1 = flatControl σ) ∧
      (∀ σ ∈ Ico 0 (min (T'.pl.slow 0 t₁) sv),
        overTilt (T'.pl.psi0 1) (flatControl σ) (T'.pl.childC 0 (T'.pl.ofSlow 0 σ)) < 1) ∧
      (sv ≤ T'.pl.slow 0 t₁ →
        (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
          (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) ∧
        overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 ∧
        sv ∈ Icc (1.8994 : ℝ) 1.9084 ∧ σv ∈ Icc (1.3965 : ℝ) 1.4112 ∧
        ReducedSystem.dressedCoastSigma (T'.pl.psi0 1) dR sv (T'.pl.zOf 0 sv) ∈
          Icc (1.3965 : ℝ) 1.4112 ∧
        (T'.pl.zOf 0 sv).C = T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ∧ 1 ≤ (T'.pl.zOf 0 sv).Φ ∧
        (T'.pl.zOf 0 sv).Φ ≤ 1.55 ∧
        (∀ s ∈ Icc 0 sv, |(T'.pl.zOf 0 s).C| ≤ 1 ∧ 0 ≤ (T'.pl.zOf 0 s).Φ ∧
          (T'.pl.zOf 0 s).Φ ≤ (T'.pl.zOf 0 sv).Φ)))
    (hcrossF : (∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1) →
      (∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤
        εD * (8 / T'.pl.psi0 1) * t₁) →
      ∀ s ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ s →
      (∀ s' ∈ Icc 0 (T'.pl.slow 0 s),
        overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) < 1) →
      T'.pl.slow 0 s ≤ 2.1) :
    Tower.BaseDrive T₀.pl T'.pl t₁ ∧ t₁ ≤ T'.pl.manStart 1 + 3.75 / T'.pl.varpiS 0 ∧
      (∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.childC 0 u ≤ 5.5) := by
  have ht₀ : T₀.pl.t 0 = 0 := hB₀.t_zero
  obtain ⟨hψ₀', hϖ', _, -, hms'0, htIn'⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψpos : 0 < T'.pl.psi0 1 := by rw [hψ₀']; positivity
  have hψsmall : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψ₀']; exact Tower.base_drive_aux_psi0_small
  have hϖ : 0 < T'.pl.varpiS 0 := by rw [hϖ']; positivity
  have hmsEq : T₀.pl.manStart 1 = T'.pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have hms' : T'.pl.manStart 1 ≤ t₁ := by rw [← hmsEq]; exact hms
  have hms_pos : 0 < T'.pl.manStart 1 := by
    rw [hms'0]; exact div_pos T'.pl.base.firstFreeLength_pos (Real.sqrt_pos.2 (by norm_num))
  have ht₁pos : 0 < t₁ := hms_pos.trans_le hms'
  have hD : 0 < c.D ∧ c.D ≤ 1.60 := ⟨c.pos, by have := c.le; simpa [Tower.flatScheme] using this⟩
  have hZ : 0.007029 ≤ flatZ := le_trans (by norm_num) hW.undressed.Z_mem.1
  obtain ⟨hwin, -⟩ := base_drive_window_ring Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB'
  rw [ht₀] at hwin
  have hdiff := base_drive_ring_s_cyl_5_aux_psiDiff Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB'
  have hlow := base_drive_ring_s_cyl_5_aux_lowC_window T₀ T' t₁ hB₀ hB' hag hfw₀
  have hslow_eq : ∀ u, T'.pl.slow 0 u = T'.pl.varpiS 0 * (u - T'.pl.manStart 1) := fun u ↦ rfl
  have hofSlow : ∀ σ, T'.pl.ofSlow 0 σ = T'.pl.manStart 1 + σ / T'.pl.varpiS 0 := fun σ ↦ rfl
  have hso : ∀ σ, T'.pl.slow 0 (T'.pl.ofSlow 0 σ) = σ := fun σ ↦ by
    rw [hslow_eq, hofSlow]; field_simp; ring
  have hos : ∀ u, T'.pl.ofSlow 0 (T'.pl.slow 0 u) = u := fun u ↦ by
    rw [hofSlow, hslow_eq]; field_simp; ring
  set S : ℝ := T'.pl.slow 0 t₁
  have hwf : (T'.nbg 1 t₁).WellFormed :=
    (nbg_regular_along_run g b.kapC Pr K hK χ₀ hχ η b T₀ T' 0 c (1 / 80) _ _ t₁ hrun hreg
      1 le_rfl le_rfl
      (by rw [htIn']; exact ht₁pos)).1
  have hlev0 : inner ℝ (perp (T'.pl.xiN 1 (T₀.pl.t 0))) (T'.pl.xiN 0 (T₀.pl.t 0)) = 1 := by
    rw [ht₀]
    exact base_drive_ring_s_cyl_5_aux_lev0 T₀ T' hB₀ hag hfw₀ (by rw [hmsEq]; exact hms_pos.le)
  have hLevB := base_drive_ring_s_cyl_5_aux_levelSub Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun
      hB' hwf hlev0 εD
    (by rw [ht₀]; exact hE)
  have hC0 : |T'.pl.childC 0 0| ≤ 7 := by
    rw [hlow 0 ⟨le_rfl, ht₁pos.le⟩ hms_pos, abs_zero]; norm_num
  have hboot := base_drive_ring_s_cyl_5_aux_stretchBoot Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun
      hB' εD hεD hεsmall hC0 (hcapAtF hwf hlev0) hLevB
  have HXI : ∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1 := fun s hs ↦ (hboot s hs).1
  have hεL : εD * (8 / T'.pl.psi0 1) * t₁ ≤ 1e-4 := by
    rw [show εD * (8 / T'.pl.psi0 1) * t₁ =
        (εD * t₁ * 8) / T'.pl.psi0 1 by ring, div_le_iff₀ hψpos]; linarith
  have HLEV : ∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤
      εD * (8 / T'.pl.psi0 1) * t₁ := by
    intro s hs
    refine (hboot s hs).2.trans ?_
    exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
  have hlevel : ∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-3 :=
    fun s hs ↦ (HLEV s hs).trans (hεL.trans (by norm_num))
  have hlevne : ∀ t' ∈ Icc (T₀.pl.t 0) t₁,
      inner ℝ (perp (T'.pl.xiN 1 t')) (T'.pl.xiN 0 t') ≠ 0 := by
    intro t' ht' h0
    have := hlevel t' (by rw [ht₀] at ht'; exact ht')
    rw [h0] at this; norm_num at this
  have hC7 : ∀ s ∈ Icc 0 t₁, |T'.pl.childC 0 s| ≤ 7 := hcapAtF hwf hlev0 t₁ ⟨ht₁pos.le, le_rfl⟩ HXI
  obtain ⟨dR, sv, σv, hdR, heps, hΛ, hηd, hsv, hsol, hinit, _, hsvwin, hctl, hflat, hbefU, hpost⟩ :=
    hpostF HXI HLEV
  have hcross := hcrossF HXI HLEV
  have hΔ : sv ≤ S → S - sv ≤ 1.65 := by
    intro hsvS
    obtain ⟨hbef, hat, -⟩ := hpost hsvS
    have := hov sv ⟨hsv, hbef, hat⟩
    linarith [hD.2]
  have hS21 : S < sv → S ≤ 2.1 := by
    intro hSlt
    have hψ' : T'.pl.psi0 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
    rcases base_cross_dichotomy_ring b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun (by rw [ht₀]) hψpos hψ'
        hϖ t₁ ⟨hms', le_rfl⟩
        hlevne with hall | ⟨sv', hsv', hsvt⟩
    · exact hcross t₁ ⟨ht₁pos.le, le_rfl⟩ hms' hall
    · have hsv'S : sv' ≤ S := by
        have := mul_le_mul_of_nonneg_left (show T'.pl.ofSlow 0 sv' - T'.pl.manStart 1 ≤
            t₁ - T'.pl.manStart 1 by linarith)
            hϖ.le; rw [← hslow_eq, ← hslow_eq, hso] at this; exact this
      rcases lt_or_eq_of_le hsv'S with hlt' | heq'
      · exact absurd hsv'.2.2 (ne_of_lt
            (hbefU sv' ⟨hsv'.1.le, by rw [min_eq_left hSlt.le]; exact hlt'⟩))
      · have := hsvwin sv' hsv' hsvt
        rw [heq'] at this; linarith [this.2]
  have hXcO : sv ≤ S → sv ∈ Icc (1.8994 : ℝ) 1.9084 ∧ (T'.pl.zOf 0 sv).C =
      T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ∧
      σv ∈ Icc (1.3965 : ℝ) 1.4112 ∧ 1 ≤ (T'.pl.zOf 0 sv).Φ ∧
      ReducedSystem.dressedCoastSigma (T'.pl.psi0 1) dR sv (T'.pl.zOf 0 sv) ≤ 1.4112 ∧
      S - sv ≤ 1.65 := by
    intro hsvS
    obtain ⟨-, -, hsvI, hσI, hσt, hCsv, hΦ1, -, -⟩ := hpost hsvS
    exact ⟨hsvI, hCsv, hσI, hΦ1, hσt.2, hΔ hsvS⟩
  have hΩ := base_drive_ring_s_cyl_5_aux_Om0 T₀ T' hB' c t₁ hψ₀ hag dR sv σv heps hΛ hηd hsv hsol
      hinit hctl hflat hXcO hS21
  have hcapΦ : sv ≤ S → ∀ s ∈ Icc sv S,
      (T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ (T'.pl.zOf 0 s).C ∧ (T'.pl.zOf 0 s).C ≤ 5.5) ∧
      (1 ≤ (T'.pl.zOf 0 s).Φ ∧ (T'.pl.zOf 0 s).Φ ≤ 3.7) := by
    intro hsvS
    obtain ⟨-, -, _, hσI, hσt, hCsv, hΦ1, -, -⟩ := hpost hsvS
    exact zOf_post_bounds T' hψpos hψsmall c t₁ dR sv σv heps hΛ hηd hsv hsol hctl
        hσI hCsv hΦ1 hσt.2
      1.65 5.5 3.7 (by norm_num) (by norm_num) (by norm_num) hsvS (hΔ hsvS)
  have hXcK : sv ≤ S → 1 ≤ sv ∧ (T'.pl.zOf 0 sv).C = T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ∧
      σv ∈ Icc (1.3965 : ℝ) 1.4112 ∧
      ∀ s ∈ Icc sv S, T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ (T'.pl.zOf 0 s).C ∧
      (T'.pl.zOf 0 s).C ≤ 5.5 ∧
        1 ≤ (T'.pl.zOf 0 s).Φ ∧ (T'.pl.zOf 0 s).Φ ≤ 3.7 := by
    intro hsvS
    obtain ⟨-, -, hsvI, hσI, -, hCsv, -, -, -⟩ := hpost hsvS
    exact ⟨by linarith [hsvI.1], hCsv, hσI, fun s hs ↦
        ⟨(hcapΦ hsvS s hs).1.1, (hcapΦ hsvS s hs).1.2, (hcapΦ hsvS s hs).2.1,
      (hcapΦ hsvS s hs).2.2⟩⟩
  set Cf : ℝ → ℝ := fun s' ↦ T'.pl.childC 0 (T'.pl.ofSlow 0 s') with hCf
  set gC : ℝ → ℝ := fun s ↦ (T'.pl.zOf 0 s).Φ + dR.η s (T'.pl.zOf 0 s).C with hgC
  set Cext : ℝ → ℝ := fun s ↦ if s ≤ T'.pl.slow 0 t₁ then Cf s else
      max (T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1)) (Cf (T'.pl.slow 0 t₁) + gC (T'.pl.slow 0 t₁) *
          (s - T'.pl.slow 0 t₁)) with hCext
  set σv' : ℝ := if T'.pl.slow 0 t₁ < sv then 0 else σv with hσv'
  obtain ⟨hagree, hkey⟩ := base_dpsi_of_small_ring_s_cyl_5_aux_key T' hψpos hψsmall c t₁ dR sv σv
      hdR hΛ hηd hsv hsol hZ
    (fun h ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hXcK h
      exact ⟨h1, h2, h3, fun s hs ↦
          ⟨(h4 s hs).1, (h4 s hs).2.1.trans (by norm_num), (h4 s hs).2.2.1,
        (h4 s hs).2.2.2.trans (by norm_num)⟩⟩)
    Cf gC Cext σv' hCf hgC hCext hσv'
  have hψF : ∀ u ∈ Icc (T'.pl.manStart 1) t₁, T'.pl.ψ u = T'.pl.psi0 1 *
      ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv' c.D sv Cext (T'.pl.slow 0 u) := by
    intro u hu
    have hσu : T'.pl.slow 0 u ∈ Icc 0 S :=
      ⟨mul_nonneg hϖ.le (by linarith [hu.1]), mul_le_mul_of_nonneg_left (by linarith [hu.2]) hϖ.le⟩
    rw [hagree _ hσu.2, hCf, ← hctl _ hσu, hos]
  have hσb : 0 ≤ σv' ∧ σv' ≤ 1.4112 := by
    rw [hσv']; split_ifs with h
    · exact ⟨le_rfl, by norm_num⟩
    · have := (hpost (not_lt.1 h)).2.2.2.1; exact ⟨by linarith [this.1], this.2⟩
  have hflC : ∀ s', sv ≤ s' → T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ Cext s' := by
    intro s' hs'
    by_cases h : s' ≤ T'.pl.slow 0 t₁
    · rw [hCext]; simp only [ite_eq_left h]
      exact (hcapΦ (hs'.trans h) s' ⟨hs', h⟩).1.1
    · rw [hCext]; simp only [ite_eq_right h]; exact le_max_left _ _
  have hexc : ∀ s ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ s → 0 ≤ T'.pl.ψ s ∧
      T'.pl.ψ s ≤ 1.35 * T'.pl.psi0 1 := by
    intro s hs hge
    rw [hψF s ⟨hge, hs.2⟩]
    exact Tower.excursion_le (T'.pl.psi0 1) c.D sv σv' hψpos (by linarith) hD Cext hσb hflC
        (T'.pl.slow 0 s)
      (mul_nonneg hϖ.le (by linarith))
  have hrate := base_drive_ring_s_cyl_5_aux_rate T' hB' t₁ _ hψF hkey hdiff
  have hcoast := base_drive_ring_s_cyl_5_aux_coast T' hB' t₁ dR sv heps hΛ hηd hsol hflat hinit
    (fun hsvS ↦ by linarith [((hpost hsvS).2.2.1).1])
  have htanpos : 0 < Real.tan (T'.pl.psi0 1) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hψpos (by linarith [Real.pi_gt_three])
  have hfloor : ∀ s ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ s →
      (∃ s' ∈ Icc 0 (T'.pl.slow 0 s),
        overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
      T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 s := by
    intro s hs hge ⟨s', hs', hβ⟩
    have hσ0 : 0 ≤ T'.pl.slow 0 s := mul_nonneg hϖ.le (by linarith)
    have hσS : T'.pl.slow 0 s ≤ S := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hϖ.le
    rcases le_or_gt sv (T'.pl.slow 0 s) with hsvσ | hσsv
    · have hsvS : sv ≤ S := hsvσ.trans hσS
      have h := (hcapΦ hsvS (T'.pl.slow 0 s) ⟨hsvσ, hσS⟩).1.1
      rwa [show (T'.pl.zOf 0 (T'.pl.slow 0 s)).C =
          T'.pl.childC 0 (T'.pl.ofSlow 0 (T'.pl.slow 0 s)) from rfl, hos] at h
    · rcases lt_or_ge s' (min S sv) with hlt | hge'
      · exact absurd hβ (ne_of_lt (hbefU s' ⟨hs'.1, hlt⟩))
      · have hSlt : S < sv := by
          by_contra h; push Not at h
          rw [min_eq_right h] at hge'; linarith [hs'.2]
        rw [min_eq_left hSlt.le] at hge'
        have hs'σ : s' = T'.pl.slow 0 s := le_antisymm hs'.2 (hσS.trans hge')
        rw [hs'σ, hos] at hβ
        unfold overTilt at hβ
        obtain ⟨hmono, -⟩ := ReducedSystem.flatStep_monotone
        have hfc1 : flatControl (T'.pl.slow 0 s) ≤ 1 := by
          unfold flatControl
          rw [← ReducedSystem.flatStep_of_one_le (max (T'.pl.slow 0 s) 1) (le_max_right _ _)]
          exact hmono (le_max_left _ _)
        have hfc0 : 0 ≤ flatControl (T'.pl.slow 0 s) := by
          unfold flatControl
          rw [← ReducedSystem.flatStep_of_nonpos (min (T'.pl.slow 0 s) 0) (min_le_right _ _)]
          exact hmono (min_le_left _ _)
        set H : ℝ := flatControl (T'.pl.slow 0 s)
        set Cv : ℝ := T'.pl.childC 0 s
        have hprod : Cv * Real.tan (T'.pl.psi0 1 * H) = T'.pl.psi0 1 := by
          have := hβ; field_simp at this; linarith
        have hψH1 : T'.pl.psi0 1 * H ≤ T'.pl.psi0 1 := mul_le_of_le_one_right hψpos.le hfc1
        have hψH0 : 0 ≤ T'.pl.psi0 1 * H := mul_nonneg hψpos.le hfc0
        have hπ := Real.pi_gt_three
        have htH0 : 0 ≤ Real.tan (T'.pl.psi0 1 * H) :=
          Real.tan_nonneg_of_nonneg_of_le_pi_div_two hψH0 (by linarith)
        have htHle : Real.tan (T'.pl.psi0 1 * H) ≤ Real.tan (T'.pl.psi0 1) := by
          apply Real.strictMonoOn_tan.monotoneOn
          · constructor <;> linarith
          · constructor <;> linarith
          · exact hψH1
        have hCpos : 0 < Cv := by
          by_contra h; push Not at h
          have : Cv * Real.tan (T'.pl.psi0 1 * H) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h htH0
          linarith
        rw [div_le_iff₀ htanpos]
        calc T'.pl.psi0 1 = Cv * Real.tan (T'.pl.psi0 1 * H) := hprod.symm
          _ ≤ Cv * Real.tan (T'.pl.psi0 1) := mul_le_mul_of_nonneg_left htHle hCpos.le
  have hzC : ∀ σ, (T'.pl.zOf 0 σ).C = T'.pl.childC 0 (T'.pl.ofSlow 0 σ) := fun σ ↦ rfl
  have hcap : ∀ s ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ s → -1 ≤ T'.pl.childC 0 s ∧
      T'.pl.childC 0 s ≤ 7 := by
    intro s hs hge
    refine ⟨?_, (abs_le.1 (hC7 s hs)).2⟩
    rw [← hos s, ← hzC]
    set σ : ℝ := T'.pl.slow 0 s
    have hσ0 : 0 ≤ σ := mul_nonneg hϖ.le (by linarith)
    have hσS : σ ≤ S := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hϖ.le
    rcases le_or_gt σ sv with hle | hgt
    · rcases eq_or_lt_of_le hσ0 with h0 | hpos
      · rw [← h0, hinit]; simp [rsInit, St.C]
      · have hσ4 : σ ≤ 4 := by
          rcases lt_or_ge S sv with hSlt | hSge
          · linarith [hS21 hSlt]
          · linarith [((hpost hSge).2.2.1).2]
        have henv := base_drive_ring_s_cyl_5_aux_preEnv T' hB' t₁ dR sv heps hΛ hηd hsol hflat hinit
            σ hpos hσ4 (le_min hσS hle)
          σ ⟨hσ0, le_rfl⟩
        linarith [henv.2.1]
    · have hsvS : sv ≤ S := hgt.le.trans hσS
      have h := (hcapΦ hsvS σ ⟨hgt.le, hσS⟩).1.1
      have htanpos : 0 < Real.tan (T'.pl.psi0 1) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two hψpos (by linarith [Real.pi_gt_three])
      linarith [div_pos hψpos htanpos]
  have hcap55 : ∀ s ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ s → T'.pl.childC 0 s ≤ 5.5 := by
    intro s hs hge
    rw [← hos s, ← hzC]
    set σ : ℝ := T'.pl.slow 0 s
    have hσ0 : 0 ≤ σ := mul_nonneg hϖ.le (by linarith)
    have hσS : σ ≤ S := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hϖ.le
    rcases le_or_gt σ sv with hle | hgt
    · rcases eq_or_lt_of_le hσ0 with h0 | hpos
      · rw [← h0, hinit]; simp [rsInit, St.C]; norm_num
      · have hσ4 : σ ≤ 2.1 := by
          rcases lt_or_ge S sv with hSlt | hSge
          · linarith [hS21 hSlt]
          · linarith [((hpost hSge).2.2.1).2]
        have henv := base_drive_ring_s_cyl_5_aux_preEnv T' hB' t₁ dR sv heps hΛ hηd hsol hflat hinit
            σ hpos (by linarith) (le_min hσS hle)
          σ ⟨hσ0, le_rfl⟩
        nlinarith [henv.2.2, hσ0, hσ4]
    · have hsvS : sv ≤ S := hgt.le.trans hσS
      exact (hcapΦ hsvS σ ⟨hgt.le, hσS⟩).1.2
  have hhor375 := base_drive_ring_s_cyl_5_aux_horizon375 Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hB₀
      hrun hB' hms hag hov hlevne hcross
  refine ⟨?_, hhor375, hcap55⟩
  refine base_drive_ring_s_cyl_5_aux_assembly Cg b K hK χ₀ hχ η T₀ T' c t₁ hB₀ hrun hB' hms hag hfw₀
      hov hlevel hcross hfloor
    hcap hcoast (fun s hs hge ↦ ⟨(hexc s hs hge).1,
    (hexc s hs hge).2, ?_⟩) hΩ
  rcases eq_or_lt_of_le hge with heq | hlt
  · rw [← heq, (hwin _ ⟨hms_pos.le, le_min hms' le_rfl⟩).2, abs_zero]; norm_num
  · exact hrate s hs hlt

/-- The base drive: under the smallness budgets of the base stage, a partial base run has the base
drive `Tower.BaseDrive`, ends before `manStart + 3.75/ϖ₀`, and keeps the child slope at most `5.5`
after the manoeuvre start. -/
theorem base_drive_ring {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme)
    (hW : LandingWindowsW)
    (t₁ : ℝ) (hB₀ : T₀.BaseOKRing Cg b)
    (hψ₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.ψ t' = 0)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁) (hB' : T'.BaseOKRing Cg b) (hreg : T'.RunRegular 0 t₁)
    (hms : T₀.pl.manStart 1 ≤ t₁) (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (hfw₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧ T₀.pl.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1)
    (hov : ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20)
    (μbar κbar εD : ℝ) (hμ : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
      |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁)
    (hκr : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / b.kapC - 1| ≤ κbar)
    (hκC1 : ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁))
    (hE : ∀ s ∈ Icc 0 t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD)
    (κδ : ℝ) (hκδ : 0 ≤ κδ)
    (hGnode : ∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ ∧ (T'.nbg 1 t₁).G s =
      (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s)
    (hsmall : 0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧ 0 ≤ κδ ∧ κδ ≤ 1 ∧
      4 * (μbar * t₁ + κbar) + 4 * (εD * (8 / T'.pl.psi0 1) * t₁) + 4 * κδ ≤ 0.0008 ∧
      εD * (8 / T'.pl.psi0 1) * t₁ ≤ 1e-4 ∧
      24 * μbar * t₁ + 8 * (8 / T'.pl.psi0 1) * (1 + 16 / T'.pl.psi0 1) * εD /
        Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002 ∧
      εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-4 ∧
      εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6) :
    Tower.BaseDrive T₀.pl T'.pl t₁ ∧ t₁ ≤ T'.pl.manStart 1 + 3.75 / T'.pl.varpiS 0 ∧
      (∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.childC 0 u ≤ 5.5) := by
  obtain ⟨_, _, hεD, -, -, hε8, _, _, hεs, -⟩ := id hsmall
  obtain ⟨hψ₀', -, -, -, hms'0, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψpos : 0 < T'.pl.psi0 1 := by rw [hψ₀']; positivity
  have hψsmall : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψ₀']; exact Tower.base_drive_aux_psi0_small
  have hmsEq : T₀.pl.manStart 1 = T'.pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have hms_pos : 0 < T'.pl.manStart 1 := by
    rw [hms'0]; exact div_pos T'.pl.base.firstFreeLength_pos (Real.sqrt_pos.2 (by norm_num))
  have ht₁pos : 0 < t₁ := hms_pos.trans_le (by rw [← hmsEq]; exact hms)
  have hBξ : (1 : ℝ) ≤ 8 / T'.pl.psi0 1 := by rw [le_div_iff₀ hψpos]; linarith
  have hεL0 : 0 ≤ εD * (8 / T'.pl.psi0 1) * t₁ := by positivity
  have hεL4 : εD * (8 / T'.pl.psi0 1) * t₁ ≤ 1e-4 := by linarith
  have hεL2 : εD * (8 / T'.pl.psi0 1) * t₁ ≤ 1 / 2 := hεL4.trans (by norm_num)
  have hε : 4 * (μbar * t₁ + κbar) + 4 * (εD * (8 / T'.pl.psi0 1) * t₁) + 4 * κδ ≤ 0.0008 := hε8
  have hηs' : 24 * μbar * t₁ + 8 * (8 / T'.pl.psi0 1) * (1 + 2 * (8 / T'.pl.psi0 1)) * εD /
      Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002 := by
    grind
  exact base_drive_ring_s_cyl_5_aux_main Cg b K hK χ₀ hχ η T₀ T' c hW t₁ hB₀ hψ₀ hrun hB' hreg hms
      hag hfw₀ hov εD hεD hεs hE
    (fun hwf hlev0 ↦ base_drive_ring_s_asm_1_aux_capAt Cg b K hK χ₀ hχ η T₀ T' c hW t₁ hB₀ hrun hB'
      hreg hag hfw₀ hov
      μbar κbar εD hμ hκr hκC1 hE κδ hκδ hGnode hsmall hwf hlev0)
    (fun HXI HLEV ↦ base_drive_ring_s_asm_1_aux_post Cg b K hK χ₀ hχ η T₀ T' c hW t₁ hrun
      hB' hms hag hreg
      εD (8 / T'.pl.psi0 1) (εD * (8 / T'.pl.psi0 1) * t₁) hεD hBξ hεL0 hεL2 hE HXI HLEV κδ hκδ
        hGnode μbar κbar hμ hκr hκC1
      hε hηs')
    (fun HXI HLEV ↦ base_drive_ring_s_asm_1_aux_cross Cg b K hK χ₀ hχ η T₀ T' c hW t₁ hrun
      hB' hms hag hreg
      εD (8 / T'.pl.psi0 1) (εD * (8 / T'.pl.psi0 1) * t₁) hεD hBξ hεL0 hεL2 hE HXI HLEV κδ hκδ
        hGnode μbar κbar hμ hκr hκC1
      hε hηs')

/-- Along a partial base run with the budgets, `|ξ₁| ≤ 8/ψ₀` and the level drifts by at most
`ε_D (8/ψ₀) s`. -/
theorem base_level_along_ring {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme)
    (hW : LandingWindowsW)
    (t₁ : ℝ) (hB₀ : T₀.BaseOKRing Cg b)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁) (hB' : T'.BaseOKRing Cg b) (hreg : T'.RunRegular 0 t₁)
    (hms : T₀.pl.manStart 1 ≤ t₁) (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (hfw₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧ T₀.pl.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1)
    (hov : ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20)
    (μbar κbar εD : ℝ) (hμ : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
      |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁)
    (hκr : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / b.kapC - 1| ≤ κbar)
    (hκC1 : ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁))
    (hE : ∀ s ∈ Icc 0 t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD)
    (κδ : ℝ) (hκδ : 0 ≤ κδ)
    (hGnode : ∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ ∧ (T'.nbg 1 t₁).G s =
      (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s)
    (hsmall : 0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧ 0 ≤ κδ ∧ κδ ≤ 1 ∧
      4 * (μbar * t₁ + κbar) + 4 * (εD * (8 / T'.pl.psi0 1) * t₁) + 4 * κδ ≤ 0.0008 ∧
      εD * (8 / T'.pl.psi0 1) * t₁ ≤ 1e-4 ∧
      24 * μbar * t₁ + 8 * (8 / T'.pl.psi0 1) * (1 + 16 / T'.pl.psi0 1) * εD /
        Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002 ∧
      εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-4 ∧
      εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6) :
    ∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1 ∧
      |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ εD * (8 / T'.pl.psi0 1) * s := by
  obtain ⟨_, -, -, -, hms'0, htIn'⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have ht₀ : T₀.pl.t 0 = 0 := hB₀.t_zero
  have hεD : 0 ≤ εD := hsmall.2.2.1
  have hεs : εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-4 := hsmall.2.2.2.2.2.2.2.2.1
  have hmsEq : T₀.pl.manStart 1 = T'.pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have hms_pos : 0 < T'.pl.manStart 1 := by
    rw [hms'0]; exact div_pos T'.pl.base.firstFreeLength_pos (Real.sqrt_pos.2 (by norm_num))
  have ht₁pos : 0 < t₁ := hms_pos.trans_le (by rw [← hmsEq]; exact hms)
  have hwf : (T'.nbg 1 t₁).WellFormed :=
    (nbg_regular_along_run g b.kapC Pr K hK χ₀ hχ η b T₀ T' 0 c (1 / 80) _ _ t₁ hrun hreg
      1 le_rfl le_rfl
      (by rw [htIn']; exact ht₁pos)).1
  have hlev0 : inner ℝ (perp (T'.pl.xiN 1 (T₀.pl.t 0))) (T'.pl.xiN 0 (T₀.pl.t 0)) = 1 := by
    rw [ht₀]
    exact base_drive_ring_s_cyl_5_aux_lev0 T₀ T' hB₀ hag hfw₀ (by rw [hmsEq]; exact hms_pos.le)
  have hLevB := base_drive_ring_s_cyl_5_aux_levelSub Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun
      hB' hwf hlev0 εD
    (by rw [ht₀]; exact hE)
  have hlow := base_drive_ring_s_cyl_5_aux_lowC_window T₀ T' t₁ hB₀ hB' hag hfw₀
  have hC0 : |T'.pl.childC 0 0| ≤ 7 := by
    rw [hlow 0 ⟨le_rfl, ht₁pos.le⟩ hms_pos, abs_zero]; norm_num
  exact base_drive_ring_s_cyl_5_aux_stretchBoot Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun
      hB' εD hεD hεs hC0
    (base_drive_ring_s_asm_1_aux_capAt Cg b K hK χ₀ hχ η T₀ T' c hW t₁ hB₀ hrun hB'
      hreg hag hfw₀ hov
      μbar κbar εD hμ hκr hκC1 hE κδ hκδ hGnode hsmall hwf hlev0) hLevB

/-- Along a partial base run with the budgets the steering rate stays below `10⁶ (1 + ϖ₀)/ψ₀²`. -/
theorem base_dpsi_of_small_ring {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme)
    (hW : LandingWindowsW)
    (t₁ : ℝ) (hB₀ : T₀.BaseOKRing Cg b)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (hreg : T'.RunRegular 0 t₁)
    (hhor : t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0)
    (hagm : T₀.pl.manStart 1 ≤ t₁ → Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (μbar κbar εD : ℝ) (hμ : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
      |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁)
    (hκr : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / b.kapC - 1| ≤ κbar)
    (hκC1 : ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁))
    (hE : ∀ s ∈ Icc 0 t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD)
    (Bξ εL : ℝ) (hBξ : 1 ≤ Bξ) (hεL : 0 ≤ εL) (hεL2 : εL ≤ 1 / 2)
    (hξ : ∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ Bξ)
    (hlev : ∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ εL)
    (κδ : ℝ) (hκδ : 0 ≤ κδ)
    (hGnode : ∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ ∧ (T'.nbg 1 t₁).G s =
      (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s)
    (hsmall : 0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧ 4 * (μbar * t₁ + κbar) + 4 * εL + 4 * κδ ≤ 0.0008 ∧
      24 * μbar * t₁ + 8 * Bξ * (1 + 2 * Bξ) * εD / Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002 ∧
      εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-3) :
    ∀ u ∈ Icc 0 t₁, |deriv T'.pl.ψ u| ≤ 10 ^ 6 * (1 + T'.pl.varpiS 0) / T'.pl.psi0 1 ^ 2 := by
  intro u hu
  obtain ⟨_, _, hεD0, hε, hηs, -⟩ := hsmall
  obtain ⟨hψeq, hϖeq, -, -, hmsL, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψ₀pos : 0 < T'.pl.psi0 1 := by rw [hψeq]; positivity
  have hψ₀le : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψeq]; exact Tower.base_drive_aux_psi0_small
  have hϖ : 0 < T'.pl.varpiS 0 := by rw [hϖeq]; positivity
  have hRHS : 50 * T'.pl.psi0 1 * T'.pl.varpiS 0 ≤
      10 ^ 6 * (1 + T'.pl.varpiS 0) / T'.pl.psi0 1 ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : T'.pl.psi0 1 ^ 3 ≤ 1 := by cega
    nlinarith [hϖ, hψ₀pos, h1, pow_nonneg hψ₀pos.le 3]
  have h0RHS : (0 : ℝ) ≤ 10 ^ 6 * (1 + T'.pl.varpiS 0) / T'.pl.psi0 1 ^ 2 := by positivity
  obtain ⟨hwin, -⟩ := base_drive_window_ring Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB'
  have ht00 : T₀.pl.t 0 = 0 := by
    have h := (hrun.1.pl.times 0 le_rfl).1; rw [← h]; exact hB'.t_zero
  by_cases hum : u ≤ T'.pl.manStart 1
  · have h := (hwin u ⟨by rw [ht00]; exact hu.1, le_min hu.2 hum⟩).2
    rw [h, abs_zero]; exact h0RHS
  push Not at hum
  have hmsEq0 : T₀.pl.manStart 1 = T'.pl.manStart 1 := by
    obtain ⟨-, -, -, -, hmsL0, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T₀ hB₀
    rw [hmsL0, hmsL, hrun.1.pl.base]
  have hms : T₀.pl.manStart 1 ≤ t₁ := by rw [hmsEq0]; exact hum.le.trans hu.2
  have hag := hagm hms
  obtain ⟨dR, sv, σv, hdR, heps, hΛ, hηd, hsv, hsol, _, _, -, hctl, hflat, hbefU, hpost⟩ :=
    base_drive_ring_s_asm_1_aux_post Cg b K hK χ₀ hχ η T₀ T' c hW t₁ hrun hB' hms hag hreg εD Bξ εL
      hεD0 hBξ hεL hεL2 hE hξ hlev κδ hκδ hGnode
      μbar κbar hμ hκr hκC1 hε hηs
  have hslow : ∀ t, T'.pl.slow 0 t = T'.pl.varpiS 0 * (t - T'.pl.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ σ, T'.pl.ofSlow 0 σ = T'.pl.manStart 1 + σ / T'.pl.varpiS 0 := fun σ ↦ rfl
  have hofs : ∀ t, T'.pl.ofSlow 0 (T'.pl.slow 0 t) = t := fun t ↦ by
    rw [hofSlow, hslow]; field_simp; ring
  set S : ℝ := T'.pl.slow 0 t₁ with hSdef
  have hS4 : S ≤ 4 := by
    rw [hSdef, hslow]
    have h1 : t₁ - T'.pl.manStart 1 ≤ 4 / T'.pl.varpiS 0 := by linarith
    calc T'.pl.varpiS 0 * (t₁ - T'.pl.manStart 1) ≤ T'.pl.varpiS 0 * (4 / T'.pl.varpiS 0) :=
          mul_le_mul_of_nonneg_left h1 hϖ.le
      _ = 4 := by field_simp
  set Cfun : ℝ → ℝ := fun s' ↦ T'.pl.childC 0 (T'.pl.ofSlow 0 s') with hCfun
  have hψrep : ∀ t ∈ Icc (T'.pl.manStart 1) t₁,
      T'.pl.ψ t = T'.pl.psi0 1 * ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv Cfun
        (T'.pl.slow 0 t) := by
    intro t ht
    have hσ : T'.pl.slow 0 t ∈ Icc 0 S := by
      rw [hSdef, hslow, hslow]
      exact ⟨mul_nonneg hϖ.le (by linarith [ht.1]),
          mul_le_mul_of_nonneg_left (by linarith [ht.2]) hϖ.le⟩
    have h := hctl _ hσ
    rwa [hofs] at h
  have hZ : 0.007029 ≤ flatZ := le_trans (by norm_num) hW.undressed.Z_mem.1
  have hXc : sv ≤ S → 1 ≤ sv ∧ (T'.pl.zOf 0 sv).C = T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ∧
      σv ∈ Icc (1.3965 : ℝ) 1.4112 ∧
      ∀ s ∈ Icc sv S, T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ (T'.pl.zOf 0 s).C ∧
      (T'.pl.zOf 0 s).C ≤ 6.97 ∧
        1 ≤ (T'.pl.zOf 0 s).Φ ∧ (T'.pl.zOf 0 s).Φ ≤ 4.3 := by
    intro hsvS
    obtain ⟨-, -, hsvI, hσvI, hσtI, hCsv, hΦ1, -, -⟩ := hpost hsvS
    have hcap := zOf_post_bounds T' hψ₀pos hψ₀le c t₁ dR sv σv heps hΛ hηd hsv hsol
        hctl hσvI hCsv hΦ1
      hσtI.2 2.1006 6.97 4.3 (by norm_num) (by norm_num) (by norm_num) hsvS (by linarith [hsvI.1])
    exact ⟨by linarith [hsvI.1], hCsv, hσvI, fun s hs ↦
        ⟨(hcap s hs).1.1, (hcap s hs).1.2, (hcap s hs).2.1, (hcap s hs).2.2⟩⟩
  set gC : ℝ → ℝ := fun s ↦ (T'.pl.zOf 0 s).Φ + dR.η s (T'.pl.zOf 0 s).C with hgC
  set Cext : ℝ → ℝ := fun s ↦ if s ≤ S then Cfun s else
      max (T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1)) (Cfun S + gC S * (s - S)) with hCext
  set σv' : ℝ := if S < sv then 0 else σv with hσv'
  obtain ⟨hfrcEq, hkey⟩ := base_dpsi_of_small_ring_s_cyl_5_aux_key T' hψ₀pos hψ₀le c t₁ dR sv σv hdR
      hΛ hηd hsv hsol hZ hXc
    Cfun gC Cext σv' hCfun hgC hCext hσv'
  have hlt : T'.pl.manStart 1 < t₁ := hum.trans_le hu.2
  have huI : u ∈ Icc (T'.pl.manStart 1) t₁ := ⟨hum.le, hu.2⟩
  have hσu : T'.pl.slow 0 u ∈ Icc 0 S := by
    rw [hSdef, hslow, hslow]
    exact ⟨mul_nonneg hϖ.le (by linarith [huI.1]),
        mul_le_mul_of_nonneg_left (by linarith [huI.2]) hϖ.le⟩
  obtain ⟨p', hp', hp'le⟩ := hkey _ hσu
  have hψrep' : ∀ t ∈ Icc (T'.pl.manStart 1) t₁,
      T'.pl.ψ t = T'.pl.psi0 1 * ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv' c.D sv Cext
        (T'.pl.slow 0 t) := by
    intro t ht
    have hσ : T'.pl.slow 0 t ≤ S := by
      rw [hSdef, hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hϖ.le
    rw [hfrcEq _ hσ]; exact hψrep t ht
  have hsl : HasDerivAt (fun t ↦ T'.pl.slow 0 t) (T'.pl.varpiS 0) u := by
    have h := ((hasDerivAt_id u).sub_const (T'.pl.manStart 1)).const_mul (T'.pl.varpiS 0)
    simp only [mul_one] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ hslow t)
  have hcomp : HasDerivAt (fun t ↦
      T'.pl.psi0 1 * ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv' c.D sv Cext
        (T'.pl.slow 0 t))
      (T'.pl.psi0 1 * (p' * T'.pl.varpiS 0)) u := (hp'.comp u hsl).const_mul _
  have hW : HasDerivWithinAt T'.pl.ψ (T'.pl.psi0 1 * (p' * T'.pl.varpiS 0))
      (Icc (T'.pl.manStart 1) t₁) u :=
    hcomp.hasDerivWithinAt.congr (fun t ht ↦ hψrep' t ht) (hψrep' u huI)
  have hdiffu : DifferentiableAt ℝ T'.pl.ψ u :=
    base_drive_ring_s_cyl_5_aux_psiDiff Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB' u hu
  have huniq : UniqueDiffWithinAt ℝ (Icc (T'.pl.manStart 1) t₁) u := uniqueDiffOn_Icc hlt u huI
  have hderiv : deriv T'.pl.ψ u = T'.pl.psi0 1 * (p' * T'.pl.varpiS 0) := by
    rw [← hdiffu.derivWithin huniq, hW.derivWithin huniq]
  rw [hderiv, abs_mul, abs_mul, abs_of_pos hψ₀pos, abs_of_pos hϖ]
  calc T'.pl.psi0 1 * (|p'| * T'.pl.varpiS 0) ≤ T'.pl.psi0 1 * (50 * T'.pl.varpiS 0) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hp'le.trans (by norm_num)) hϖ.le)
          hψ₀pos.le
    _ = 50 * T'.pl.psi0 1 * T'.pl.varpiS 0 := by ring
    _ ≤ _ := hRHS

/-- The stretching rate, buoyancy and velocity gradient of the node background of layer 1 do not
depend on the horizon. -/
theorem base_alongRun_ring_s_ba_2_aux_clamps {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) {τ' u : ℝ}
    (htIn : T'.pl.tIn 1 = 0) (hu0 : 0 < u) (hu : u ≤ τ')
    (hnode : ∀ t' ∈ Icc (T'.pl.tIn 1) τ',
      HasDerivWithinAt (T'.node 1) (T'.Vlt 1 t' (T'.nodeRel 1 t')) (Icc (T'.pl.tIn 1) τ') t') :
    ∀ s ∈ Icc 0 u, (T'.nbg 1 u).mu s = (T'.nbg 1 τ').mu s ∧ (T'.nbg 1 u).kappaC s =
      (T'.nbg 1 τ').kappaC s ∧
      (T'.nbg 1 u).D s = (T'.nbg 1 τ').D s := by
  intro s hs
  have hs' : s ∈ Icc (T'.pl.tIn 1) u := by rw [htIn]; exact hs
  refine ⟨base_drive_ring_s_asm_1_aux_mu_clamp T' 1 (by rw [htIn]) (by rw [htIn]; exact hu0)
      hu hnode s hs',
    base_drive_ring_s_asm_1_aux_kappaC_clamp T' 1 hs' hu, ?_⟩
  rw [(K0c_nbg_clamp T' 1 u s hs.2).1, (K0c_nbg_clamp T' 1 τ' s (hs.2.trans hu)).1]

/-- A path with zero derivative on `[0, τ]` is constant. -/
theorem base_alongRun_ring_s_ba_2_aux_frozen (f : ℝ → R2) (τ : ℝ)
    (hf : ∀ t ∈ Icc 0 τ, HasDerivWithinAt f 0 (Icc 0 τ) t) : ∀ t ∈ Icc 0 τ, f t = f 0 := by
  rcases le_or_gt τ 0 with h | _
  · intro t ht
    have : t = 0 := le_antisymm (ht.2.trans h) ht.1
    rw [this]
  · refine constant_of_has_deriv_right_zero (fun t ht ↦ (hf t ht).continuousWithinAt) ?_
    intro t ht
    exact (hf t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

/-- A path starting at 0 with speed at most `v` stays within `v u`. -/
theorem base_alongRun_ring_s_ba_2_aux_pathBound (x x' : ℝ → R2) (τ v : ℝ)
    (hd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt x (x' t) (Icc 0 τ) t) (h0 : x 0 = 0)
    (hv : ∀ t ∈ Icc 0 τ, ‖x' t‖ ≤ v) :
    ∀ u ∈ Icc 0 τ, ‖x u‖ ≤ v * u := by
  intro u hu
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd (fun t ht ↦ hv t ⟨ht.1, ht.2.le⟩) u hu
  rwa [h0, sub_zero, sub_zero] at h

end EulerBlowup.Ring.Tower
