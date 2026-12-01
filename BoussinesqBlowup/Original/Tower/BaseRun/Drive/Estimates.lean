/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.OverTiltProfile
import BoussinesqBlowup.Original.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.CovectorRates
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.Tower.BaseRun.Built
import CAS.CEGA

/-!
# The drive of the base stage

Proves the drive estimates `BaseDrive` along a partial run of the base stage, from the free window
through the crossing, the hump and the hold up to the horizon (`base_drive`). The steps bound the
reduced dynamics before the crossing (`base_drive_aux_dyn`), the slow time of the crossing
(`base_drive_aux_cross`), the child tilt after it (`base_drive_aux_floor`, `base_drive_aux_cap`),
the base vorticity (`base_drive_aux_Om0`) and the excursion of the stirrer
(`base_drive_aux_excursion`).
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- For `0 ≤ x ≤ 1/100`, `0 ≤ tan x ≤ 1.001 x`. -/
private theorem base_drive_aux_tan_small (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 100) : 0 ≤ Real.tan x ∧
    Real.tan x ≤ 1.001 * x := by
  have hcos : 0.9999 ≤ Real.cos x := by cas
  have hcpos : 0 < Real.cos x := by linarith
  have hsin : Real.sin x ≤ x := Real.sin_le h0
  have hsin0 : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_gt_three])
  rw [Real.tan_eq_sin_div_cos]
  refine ⟨div_nonneg hsin0 hcpos.le, ?_⟩
  rw [div_le_iff₀ hcpos]
  nlinarith

/-- On the base stage the reduced dynamics before the crossing: the parent's clock coordinate lies
in `[0, s]`, the child tilt in `[0, s^2 / 2]`, and the stirrer angle is `psi0 1 flatControl s`. -/
private theorem base_drive_aux_dyn {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁)
    (hB' : T'.BaseOK)
    (hms : T₀.manStart 1 ≤ t₁) (hag : RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1))
    (S : ℝ) (hS : S ≤ T'.slow 0 t₁)
    (hunc : ∀ s ∈ Ico 0 S, overTilt (T'.psi0 1) (flatControl s) (T'.childC 0 (T'.ofSlow 0 s)) < 1) :
    ∀ s ∈ Icc 0 S, (0 ≤ T'.zOf 0 s 1 ∧ T'.zOf 0 s 1 ≤ s) ∧
      (0 ≤ T'.childC 0 (T'.ofSlow 0 s) ∧ T'.childC 0 (T'.ofSlow 0 s) ≤ s ^ 2 / 2) ∧
      T'.ψ (T'.ofSlow 0 s) = T'.psi0 1 * flatControl s := by
  obtain ⟨hsol, hinit⟩ := base_reduced T₀ T' hB₀ c t₁ hrun hB' hms hag
  obtain ⟨_, -, -, _, _, -, -, -, -, -, -, -, hman, -⟩ := id hrun
  have hmsEq : T₀.manStart 1 = T'.manStart 1 := hag.2.2.2 (Or.inl le_rfl)
  have hms' : T'.manStart 1 ≤ t₁ := by rw [← hmsEq]; exact hms
  obtain ⟨hψeq, hϖeq, -, -, -, -⟩ := base_drive_aux_scalars T' hB'
  set ψ₀ : ℝ := T'.psi0 1
  have hψ₀pos : 0 < ψ₀ := by rw [hψeq]; positivity
  have hψ₀le : ψ₀ ≤ 1 / 100 := by rw [hψeq]; exact base_drive_aux_psi0_small
  have hϖ : 0 < T'.varpiS 0 := by rw [hϖeq]; positivity
  have hslow_eq : ∀ t, T'.slow 0 t = T'.varpiS 0 * (t - T'.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T'.ofSlow 0 s = T'.manStart 1 + s / T'.varpiS 0 := fun s ↦ rfl
  obtain ⟨-, ψref, pe, C, SD, hrinit, hrefder, hexc, hCψ⟩ := hman hms'
  obtain ⟨sv', σv', hsv', _, hcross', -, hpe, -⟩ := hexc
  obtain ⟨-, hrefzero⟩ := base_drive_window T₀ T' c (1 / 80) t₁ hrun hB'
  have hCs : ∀ s ∈ Icc 0 (T'.slow 0 t₁), C s = T'.childC 0 (T'.ofSlow 0 s) ∧
      T'.ψ (T'.ofSlow 0 s) = ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv' c.D sv' C s := by
    intro s hs
    have ht : T'.ofSlow 0 s ∈ Icc (T'.manStart 1) t₁ := by
      rw [hofSlow]; constructor
      · have := div_nonneg hs.1 hϖ.le; linarith
      · have h2 : s / T'.varpiS 0 ≤ t₁ - T'.manStart 1 := by
          rw [div_le_iff₀ hϖ]; rw [hslow_eq] at hs; linarith [hs.2]
        linarith
    have hsl : T'.slow 0 (T'.ofSlow 0 s) = s := by rw [hslow_eq, hofSlow]; field_simp; ring
    obtain ⟨h1, h2⟩ := hCψ _ ht
    rw [hsl] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2, hrefzero hms' ψref hrinit hrefder _ ht, zero_add, hpe s hs.1]
  have hSsv : S ≤ sv' := by grind
  have hctl : ∀ s ∈ Icc 0 S, T'.ψ (T'.ofSlow 0 s) = ψ₀ * flatControl s := by
    intro s hs
    rw [(hCs s ⟨hs.1, hs.2.trans hS⟩).2]
    unfold ReducedSystem.flatRealizedControl; rw [ite_eq_left (hs.2.trans hSsv)]
  have hfc : ∀ s, 0 ≤ flatControl s ∧ flatControl s ≤ 1 := by
    intro s
    obtain ⟨hmono, -⟩ := ReducedSystem.flatStep_monotone
    unfold flatControl
    constructor
    · rw [← ReducedSystem.flatStep_of_nonpos (min s 0) (min_le_right _ _)]; exact hmono
          (min_le_left _ _)
    · rw [← ReducedSystem.flatStep_of_one_le (max s 1) (le_max_right _ _)]; exact hmono
          (le_max_left _ _)
  have hC0 : T'.zOf 0 0 0 = 0 := by rw [hinit]; simp [rsInit]
  have hΦ0 : T'.zOf 0 0 1 = 0 := by rw [hinit]; simp [rsInit]
  have hzC : ∀ s, T'.zOf 0 s 0 = T'.childC 0 (T'.ofSlow 0 s) := fun s ↦ rfl
  rcases le_or_gt S 0 with hS0 | hS0
  · intro s hs
    have hs0 : s = 0 := le_antisymm (hs.2.trans hS0) hs.1
    subst hs0
    rw [← hzC, hC0, hΦ0, hctl 0 ⟨le_rfl, hs.2⟩]
    refine ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hderC : ∀ s ∈ Ioo 0 S, HasDerivAt (fun s ↦ T'.zOf 0 s 0) (T'.zOf 0 s 1) s := by
    intro s hs
    have h := (hsol.2 s ⟨hs.1, hs.2.trans_le hS⟩)
    rw [ReducedSystem.dressedRsField_trivial, hasDerivAt_pi] at h
    exact h 0
  have hderΦ : ∀ s ∈ Ioo 0 S,
      HasDerivAt (fun s ↦ T'.zOf 0 s 1) (Real.sin (ψ₀ * flatControl s) / ψ₀) s := by
    intro s hs
    have h := (hsol.2 s ⟨hs.1, hs.2.trans_le hS⟩)
    rw [ReducedSystem.dressedRsField_trivial, hasDerivAt_pi] at h
    have h1 := h 1
    have hp : ψ₀ * (T'.ψ (T'.ofSlow 0 s) / ψ₀) = ψ₀ * flatControl s := by
      rw [hctl s ⟨hs.1.le, hs.2.le⟩]; field_simp
    simp only [rsField, Matrix.cons_val_one, Matrix.cons_val_zero, hp] at h1
    exact h1
  have hrate : ∀ s, 0 ≤ Real.sin (ψ₀ * flatControl s) / ψ₀ ∧
      Real.sin (ψ₀ * flatControl s) / ψ₀ ≤ 1 := by
    intro s
    obtain ⟨h0, h1⟩ := hfc s
    have hx0 : 0 ≤ ψ₀ * flatControl s := mul_nonneg hψ₀pos.le h0
    have hxπ : ψ₀ * flatControl s ≤ Real.pi := by nlinarith [Real.pi_gt_three]
    constructor
    · exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxπ) hψ₀pos.le
    · rw [div_le_one hψ₀pos]
      calc Real.sin (ψ₀ * flatControl s) ≤ ψ₀ * flatControl s := Real.sin_le hx0
        _ ≤ ψ₀ * 1 := mul_le_mul_of_nonneg_left h1 hψ₀pos.le
        _ = ψ₀ := mul_one _
  have hcont : ∀ i : Fin 4, ContinuousOn (fun s ↦ T'.zOf 0 s i) (Icc 0 S) := fun i ↦
    ((continuous_apply i).comp_continuousOn hsol.1).mono (Icc_subset_Icc le_rfl hS)
  have hint : interior (Icc (0 : ℝ) S) = Ioo 0 S := interior_Icc
  have hconv : Convex ℝ (Icc (0 : ℝ) S) := convex_Icc 0 S
  have hΦmono : MonotoneOn (fun s ↦ T'.zOf 0 s 1) (Icc 0 S) :=
    monotoneOn_of_hasDerivWithinAt_nonneg hconv (hcont 1)
      (fun s hs ↦ by rw [hint] at hs; exact ((hderΦ s hs).hasDerivWithinAt)) (fun s hs ↦ by
        rw [hint] at hs; exact (hrate s).1)
  have hΦanti : AntitoneOn (fun s ↦ T'.zOf 0 s 1 - s) (Icc 0 S) :=
    antitoneOn_of_hasDerivWithinAt_nonpos hconv ((hcont 1).sub continuousOn_id)
      (fun s hs ↦ by rw [hint] at hs; exact ((hderΦ s hs).sub (hasDerivAt_id s)).hasDerivWithinAt)
      (fun s hs ↦ by rw [hint] at hs; linarith [(hrate s).2])
  have hΦ : ∀ s ∈ Icc 0 S, 0 ≤ T'.zOf 0 s 1 ∧ T'.zOf 0 s 1 ≤ s := by
    intro s hs
    have h0I : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS0.le⟩
    constructor
    · have := hΦmono h0I hs hs.1; dsimp only at this; rw [hΦ0] at this; exact this
    · have := hΦanti h0I hs hs.1; dsimp only at this; rw [hΦ0] at this; simp at this; linarith
  have hCmono : MonotoneOn (fun s ↦ T'.zOf 0 s 0) (Icc 0 S) :=
    monotoneOn_of_hasDerivWithinAt_nonneg hconv (hcont 0)
      (fun s hs ↦ by rw [hint] at hs; exact (hderC s hs).hasDerivWithinAt)
      (fun s hs ↦ by rw [hint] at hs; exact (hΦ s ⟨hs.1.le, hs.2.le⟩).1)
  have hCanti : AntitoneOn (fun s ↦ T'.zOf 0 s 0 - s ^ 2 / 2) (Icc 0 S) :=
    antitoneOn_of_hasDerivWithinAt_nonpos hconv
      ((hcont 0).sub ((continuous_pow 2).continuousOn.div_const _))
      (fun s hs ↦ by
        rw [hint] at hs
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) s s := by
          have := (hasDerivAt_pow 2 s).div_const 2
          simpa using this
        exact ((hderC s hs).sub h2).hasDerivWithinAt)
      (fun s hs ↦ by rw [hint] at hs; linarith [(hΦ s ⟨hs.1.le, hs.2.le⟩).2])
  intro s hs
  have h0I : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS0.le⟩
  refine ⟨hΦ s hs, ?_, hctl s hs⟩
  rw [← hzC]
  constructor
  · have := hCmono h0I hs hs.1; dsimp only at this; rw [hC0] at this; exact this
  · have := hCanti h0I hs hs.1; dsimp only at this; rw [hC0] at this; simp at this; linarith

/-- After the crossing of the base stage the child tilt starts at `psi0 / tan psi0`, the clock
coordinate at the crossing lies in `[1, 1.55]`, and the hump slope `σv` is read off it. -/
private theorem base_drive_aux_post {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁)
    (hB' : T'.BaseOK)
    (hms : T₀.manStart 1 ≤ t₁) (hag : RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1)) :
    ∃ sv σv : ℝ, 0 < sv ∧
      (∀ s ∈ Icc 0 (T'.slow 0 t₁), T'.ψ (T'.ofSlow 0 s) =
        T'.psi0 1 * ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
          T'.childC 0 (T'.ofSlow 0 s')) s) ∧
      (∀ s ∈ Ico 0 sv, s ≤ T'.slow 0 t₁ →
        overTilt (T'.psi0 1) (flatControl s) (T'.childC 0 (T'.ofSlow 0 s)) < 1) ∧
      (sv ≤ T'.slow 0 t₁ →
        1 < sv ∧ overTilt (T'.psi0 1) (flatControl sv) (T'.childC 0 (T'.ofSlow 0 sv)) = 1 ∧
        T'.childC 0 (T'.ofSlow 0 sv) = T'.psi0 1 / Real.tan (T'.psi0 1) ∧
        1 ≤ T'.zOf 0 sv 1 ∧ T'.zOf 0 sv 1 ≤ 1.55) ∧
      (sv < T'.slow 0 t₁ → σv = T'.zOf 0 sv 1 * Real.tan (T'.psi0 1) / T'.psi0 1) := by
  obtain ⟨hsol, hinit⟩ := base_reduced T₀ T' hB₀ c t₁ hrun hB' hms hag
  obtain ⟨_, -, -, _, _, -, -, -, -, -, -, -, hman, -⟩ := id hrun
  have hmsEq : T₀.manStart 1 = T'.manStart 1 := hag.2.2.2 (Or.inl le_rfl)
  have hms' : T'.manStart 1 ≤ t₁ := by rw [← hmsEq]; exact hms
  obtain ⟨hψeq, hϖeq, -, -, hmsL, -⟩ := base_drive_aux_scalars T' hB'
  set ψ₀ : ℝ := T'.psi0 1
  have hψ₀pos : 0 < ψ₀ := by rw [hψeq]; positivity
  have hψ₀le : ψ₀ ≤ 1 / 100 := by rw [hψeq]; exact base_drive_aux_psi0_small
  have hϖ : 0 < T'.varpiS 0 := by rw [hϖeq]; positivity
  have hslow_eq : ∀ t, T'.slow 0 t = T'.varpiS 0 * (t - T'.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T'.ofSlow 0 s = T'.manStart 1 + s / T'.varpiS 0 := fun s ↦ rfl
  obtain ⟨-, ψref, pe, C, SD, hrinit, hrefder, hexc, hCψ⟩ := hman hms'
  obtain ⟨sv, σv, hsv, hbefore, hcross, hslope, hpe, -⟩ := hexc
  obtain ⟨-, hrefzero⟩ := base_drive_window T₀ T' c (1 / 80) t₁ hrun hB'
  have hCs : ∀ s ∈ Icc 0 (T'.slow 0 t₁), C s = T'.childC 0 (T'.ofSlow 0 s) ∧
      T'.ψ (T'.ofSlow 0 s) = ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv c.D sv C s := by
    intro s hs
    have ht : T'.ofSlow 0 s ∈ Icc (T'.manStart 1) t₁ := by
      rw [hofSlow]; constructor
      · have := div_nonneg hs.1 hϖ.le; linarith
      · have h2 : s / T'.varpiS 0 ≤ t₁ - T'.manStart 1 := by
          rw [div_le_iff₀ hϖ]; rw [hslow_eq] at hs; linarith [hs.2]
        linarith
    have hsl : T'.slow 0 (T'.ofSlow 0 s) = s := by rw [hslow_eq, hofSlow]; field_simp; ring
    obtain ⟨h1, h2⟩ := hCψ _ ht
    rw [hsl] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2, hrefzero hms' ψref hrinit hrefder _ ht, zero_add, hpe s hs.1]
  have hzC : ∀ s, T'.zOf 0 s 0 = T'.childC 0 (T'.ofSlow 0 s) := fun s ↦ rfl
  have hfrc : ∀ s ∈ Icc 0 (T'.slow 0 t₁), ReducedSystem.flatRealizedControl ψ₀ σv c.D sv C s =
      ReducedSystem.flatRealizedControl ψ₀ σv c.D sv (fun s' ↦ T'.childC 0 (T'.ofSlow 0 s')) s := by
    intro s hs; unfold ReducedSystem.flatRealizedControl; rw [(hCs s hs).1]
  have hΘ₀ : 0 < T'.growth 1 (T'.manStart 1) := by
    rw [(hB'.free_growth _
        ⟨by rw [hB'.manStart1]; exact div_nonneg T'.base.firstFreeLength_pos.le
             (Real.sqrt_nonneg _),
          le_rfl⟩).1]
    exact Real.cosh_pos _
  have hms0 : 0 ≤ T'.manStart 1 := by
    rw [hmsL]; exact div_nonneg T'.base.firstFreeLength_pos.le (Real.sqrt_nonneg _)
  set w : ℝ := Real.tanh (Real.sqrt (κ * T'.base.A0) * T'.manStart 1) with hw
  have hw0 : 0 ≤ w := by
    rw [hw, Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg (Real.sqrt_nonneg _) hms0))
        (Real.cosh_pos _).le
  have hw1 : w ≤ 3 / 2 := by
    rw [hw, Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)]
    have := Real.sinh_lt_cosh (Real.sqrt (κ * T'.base.A0) * T'.manStart 1)
    linarith [Real.cosh_pos (Real.sqrt (κ * T'.base.A0) * T'.manStart 1)]
  have hbox : InBox ψ₀ 0 w := ⟨hψ₀pos, hψ₀le, ⟨le_rfl, zero_le_one⟩, ⟨hw0, hw1⟩⟩
  obtain ⟨hd, heps, hΛ, hη⟩ := ReducedSystem.flat_preCrossingRun_exists_triv_aux
  have key : sv ≤ T'.slow 0 t₁ →
      1 < sv ∧ overTilt ψ₀ (flatControl sv) (T'.childC 0 (T'.ofSlow 0 sv)) = 1 ∧
        T'.childC 0 (T'.ofSlow 0 sv) = ψ₀ / Real.tan ψ₀ ∧ 1 ≤ T'.zOf 0 sv 1 ∧
        T'.zOf 0 sv 1 ≤ 1.55 := by
    intro hsvle
    have hctl : ∀ s ∈ Icc 0 sv, T'.ψ (T'.ofSlow 0 s) / ψ₀ = flatControl s := by
      intro s hs
      rw [(hCs s ⟨hs.1, hs.2.trans hsvle⟩).2, mul_div_cancel_left₀ _ hψ₀pos.ne']
      unfold ReducedSystem.flatRealizedControl; rw [ite_eq_left hs.2]
    have hsolv : ReducedSystem.SolvesDressedRs ψ₀ ReducedSystem.Dressing.trivial flatControl
        (T'.zOf 0) 0 sv := by
      refine ⟨hsol.1.mono (Icc_subset_Icc le_rfl hsvle), fun s hs ↦ ?_⟩
      have h := hsol.2 s ⟨hs.1, hs.2.trans_le hsvle⟩
      simp only [hctl s ⟨hs.1.le, hs.2.le⟩] at h
      exact h
    have hbef' : ∀ s ∈ Ico 0 sv, overTilt ψ₀ (flatControl s) (T'.zOf 0 s).C < 1 := by
      intro s hs; have h := hbefore s hs; rw [(hCs s ⟨hs.1, hs.2.le.trans hsvle⟩).1] at h; exact h
    have hcr' : overTilt ψ₀ (flatControl sv) (T'.zOf 0 sv).C = 1 := by
      have h := hcross; rw [(hCs sv ⟨hsv.le, hsvle⟩).1] at h; exact h
    obtain ⟨h1, hCv, -, -, hΦ1, -, -, -⟩ :=
      stretch_bound_run_aux ⟨hbox, hΘ₀⟩ ReducedSystem.Dressing.trivial hd heps hΛ hη
      (⟨T'.zOf 0, sv, hΘ₀, hsv, hsolv, hinit, hbef', hcr'⟩ :
        ReducedSystem.DressedPreCrossingRun ψ₀ 0 (T'.growth 1 (T'.manStart 1)) w flatControl
          ReducedSystem.Dressing.trivial)
    obtain ⟨-, -, hΦ155⟩ :=
      ReducedSystem.flat_preCrossingRun_exists_dressed_bounds_aux ψ₀ 0 _ w hbox
        ReducedSystem.Dressing.trivial heps hΛ hη
        (⟨T'.zOf 0, sv, hΘ₀, hsv, hsolv, hinit, hbef', hcr'⟩ :
          ReducedSystem.DressedPreCrossingRun ψ₀ 0 (T'.growth 1 (T'.manStart 1)) w flatControl
            ReducedSystem.Dressing.trivial)
    dsimp only at h1 hCv hΦ1 hΦ155
    refine ⟨h1, ?_, ?_, hΦ1, hΦ155⟩
    · have h := hcross; rwa [(hCs sv ⟨hsv.le, hsvle⟩).1] at h
    · rw [← hzC]; exact hCv
  refine ⟨sv, σv, hsv, fun s hs ↦ by rw [(hCs s hs).2, hfrc s hs], fun s hs hs' ↦
      ?_, key, fun hsvlt ↦ ?_⟩
  · have h := hbefore s hs; rwa [(hCs s ⟨hs.1, hs'⟩).1] at h
  obtain ⟨h1, -, -, -, -⟩ := key hsvlt.le
  have hder0 : HasDerivAt (fun s ↦ T'.zOf 0 s 0) (T'.zOf 0 sv 1) sv := by
    have h := hsol.2 sv ⟨hsv, hsvlt⟩
    rw [ReducedSystem.dressedRsField_trivial, hasDerivAt_pi] at h
    have h0 := h 0
    simp only [rsField, Matrix.cons_val_zero] at h0
    exact h0
  have hderβ : HasDerivWithinAt (fun s ↦ overTilt ψ₀ (flatControl s) (C s))
      (T'.zOf 0 sv 1 * (Real.tan ψ₀ / ψ₀)) (Iic sv) sv := by
    have hg : HasDerivWithinAt (fun s ↦ T'.zOf 0 s 0 * (Real.tan ψ₀ / ψ₀))
        (T'.zOf 0 sv 1 * (Real.tan ψ₀ / ψ₀))
        (Iic sv) sv := (hder0.mul_const _).hasDerivWithinAt
    refine hg.congr_of_eventuallyEq ?_ ?_
    · have hn : Ioo 1 (T'.slow 0 t₁) ∈
          𝓝[Iic sv] sv := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h1 hsvlt)
      filter_upwards [hn] with s hs
      have hfc : flatControl s = 1 := by
        unfold flatControl; exact ReducedSystem.flatStep_of_one_le s hs.1.le
      rw [hfc, (hCs s ⟨by linarith [hs.1], hs.2.le⟩).1, ← hzC]
      unfold overTilt; rw [mul_one]; ring
    · have hfc : flatControl sv = 1 := by
        unfold flatControl; exact ReducedSystem.flatStep_of_one_le sv h1.le
      rw [hfc, (hCs sv ⟨hsv.le, hsvlt.le⟩).1, ← hzC]
      unfold overTilt; rw [mul_one]; ring
  have huniq : UniqueDiffWithinAt ℝ (Iic sv) sv := uniqueDiffOn_Iic sv sv self_mem_Iic
  rw [UniqueDiffWithinAt.eq_deriv _ huniq hslope hderβ]; ring

/-- On the base stage the crossing comes by slow time `2.1`. -/
private theorem base_drive_aux_cross {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁)
    (hB' : T'.BaseOK)
    (hms : T₀.manStart 1 ≤ t₁) (hag : RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1)) :
    ∀ s ∈ Icc 0 t₁, T'.manStart 1 ≤ s →
      (∀ s' ∈ Icc 0 (T'.slow 0 s),
        overTilt (T'.psi0 1) (flatControl s') (T'.childC 0 (T'.ofSlow 0 s')) < 1) →
      T'.slow 0 s ≤ 2.1 := by
  intro s hs _ hunc
  obtain ⟨hψeq, hϖeq, -, -, -, -⟩ := base_drive_aux_scalars T' hB'
  have hψ₀pos : 0 < T'.psi0 1 := by rw [hψeq]; positivity
  have hψ₀le : T'.psi0 1 ≤ 1 / 100 := by rw [hψeq]; exact base_drive_aux_psi0_small
  have hϖ : 0 < T'.varpiS 0 := by rw [hϖeq]; positivity
  have hslow_le : T'.slow 0 s ≤ T'.slow 0 t₁ :=
    mul_le_mul_of_nonneg_left (by linarith [hs.2]) hϖ.le
  obtain ⟨hsol, hinit⟩ := base_reduced T₀ T' hB₀ c t₁ hrun hB' hms hag
  have hdyn := base_drive_aux_dyn T₀ T' hB₀ c t₁ hrun hB' hms hag (T'.slow 0 s) hslow_le
    (fun s' hs' ↦ hunc s' ⟨hs'.1, hs'.2.le⟩)
  obtain ⟨hd, heps, hΛ, hη⟩ := ReducedSystem.flat_preCrossingRun_exists_triv_aux
  have hg0 : T'.zOf 0 0 = rsInit (T'.psi0 1) 0 (T'.growth 1 (T'.manStart 1))
      ((Real.tanh (Real.sqrt (κ * T'.base.A0) * T'.manStart 1) * T'.growth 1 (T'.manStart 1) /
        T'.growth 1 (T'.manStart 1)) * T'.growth 1 (T'.manStart 1)) := by grind
  have hgd : ∀ t ∈ Ioo (0 : ℝ) (T'.slow 0 s), HasDerivAt (T'.zOf 0)
      (ReducedSystem.dressedRsField (T'.psi0 1) ReducedSystem.Dressing.trivial t
        (flatControl t) (T'.zOf 0 t)) t := by
    intro t ht
    have h := hsol.2 t ⟨ht.1, ht.2.trans_le hslow_le⟩
    have hp : T'.ψ (T'.ofSlow 0 t) / T'.psi0 1 = flatControl t := by grind
    simp only [hp] at h; exact h
  exact dressed_prefix_cross21 hψ₀pos hψ₀le ⟨by simp, by rw [mul_zero]; norm_num⟩ hd heps hΛ hη hg0
    (hsol.1.mono (Icc_subset_Icc le_rfl hslow_le)) hgd (fun s' hs' ↦ hunc s' hs')

/-- After the crossing of the base stage the child tilt stays above `psi0 1 / tan (psi0 1)`. -/
private theorem base_drive_aux_floor {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁)
    (hB' : T'.BaseOK)
    (hms : T₀.manStart 1 ≤ t₁) (hag : RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1)) :
    ∀ s ∈ Icc 0 t₁, T'.manStart 1 ≤ s →
      (∃ s' ∈ Icc 0 (T'.slow 0 s),
        overTilt (T'.psi0 1) (flatControl s') (T'.childC 0 (T'.ofSlow 0 s')) = 1) →
      T'.psi0 1 / Real.tan (T'.psi0 1) ≤ T'.childC 0 s := by
  intro s hs _ hex
  obtain ⟨sv, σv, hsv, hctl, hbef, hat, hσ⟩ := base_drive_aux_post T₀ T' hB₀ c t₁ hrun hB' hms hag
  obtain ⟨hsol, -⟩ := base_reduced T₀ T' hB₀ c t₁ hrun hB' hms hag
  obtain ⟨hψeq, hϖeq, -, -, -, -⟩ := base_drive_aux_scalars T' hB'
  have hψ₀pos : 0 < T'.psi0 1 := by rw [hψeq]; positivity
  have hψ₀le : T'.psi0 1 ≤ 1 / 100 := by rw [hψeq]; exact base_drive_aux_psi0_small
  have hϖ : 0 < T'.varpiS 0 := by rw [hϖeq]; positivity
  have hslow_eq : ∀ t, T'.slow 0 t = T'.varpiS 0 * (t - T'.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T'.ofSlow 0 s = T'.manStart 1 + s / T'.varpiS 0 := fun s ↦ rfl
  have hslow_le : T'.slow 0 s ≤ T'.slow 0 t₁ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hϖ.le
  have hinv : T'.ofSlow 0 (T'.slow 0 s) = s := by rw [hofSlow, hslow_eq]; field_simp; ring
  have hzC : ∀ s, T'.zOf 0 s 0 = T'.childC 0 (T'.ofSlow 0 s) := fun s ↦ rfl
  obtain ⟨s', hs', hcr⟩ := hex
  have hsvs' : sv ≤ s' := by grind
  have hsvS : sv ≤ T'.slow 0 s := hsvs'.trans hs'.2
  obtain ⟨_, _, hCv, hΦ1, -⟩ := hat (hsvS.trans hslow_le)
  rcases eq_or_lt_of_le hsvS with heq | hlt
  · rw [← hinv, ← heq, hCv]
  have hσ0 : 0 ≤ σv := by
    rw [hσ (hlt.trans_le hslow_le)]
    have htan := Real.tan_pos_of_pos_of_lt_pi_div_two hψ₀pos (by linarith [Real.pi_gt_three])
    positivity
  obtain ⟨-, heps, hΛ, hη⟩ := ReducedSystem.flat_preCrossingRun_exists_triv_aux
  obtain ⟨htan, hτ1, _, -, -⟩ := ReducedSystem.flat_preCrossingRun_exists_num_aux hψ₀pos hψ₀le
  have hCv0 : 0 < (T'.zOf 0 sv).C := by
    change 0 < T'.zOf 0 sv 0; rw [hzC, hCv]; exact div_pos hψ₀pos htan
  have hCv1 : (T'.zOf 0 sv).C ≤ 1 := by
    change T'.zOf 0 sv 0 ≤ 1; rw [hzC, hCv, div_le_one htan]
    have := (le_div_iff₀ hψ₀pos).1 hτ1; linarith
  have hyd : ∀ s'' ∈ Ioo sv (T'.slow 0 s),
      HasDerivAt (T'.zOf 0) (ReducedSystem.dressedRsField (T'.psi0 1)
        ReducedSystem.Dressing.trivial s''
      (ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
        T'.childC 0 (T'.ofSlow 0 s')) s'')
        (T'.zOf 0 s'')) s'' := by
    intro s'' hs''
    have h := hsol.2 s'' ⟨hsv.trans hs''.1, hs''.2.trans_le hslow_le⟩
    have hp : T'.ψ (T'.ofSlow 0 s'') / T'.psi0 1 =
        ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
          T'.childC 0 (T'.ofSlow 0 s')) s'' := by
      grind
    simp only [hp] at h
    exact h
  have hmono := dressed_post_monotone (T'.psi0 1) σv c.D sv (T'.slow 0 s) hψ₀pos (by linarith) hσ0
      ReducedSystem.Dressing.trivial
    heps hΛ hη (T'.zOf 0 sv) hCv0 hCv1 hΦ1 (T'.zOf 0) rfl
      (hsol.1.mono (Icc_subset_Icc hsv.le hslow_le))
    (fun s' ↦ T'.childC 0 (T'.ofSlow 0 s')) (fun _ _ ↦ rfl) hyd
  have h := (hmono (T'.slow 0 s) ⟨hlt.le, le_rfl⟩).1
  change T'.zOf 0 sv 0 ≤ T'.zOf 0 (T'.slow 0 s) 0 at h
  rw [hzC, hzC, hinv, hCv] at h
  exact h

/-- Under the undressed windows the child tilt of the base stage stays in `[-1, 7]` after the
manoeuvre starts. -/
private theorem base_drive_aux_cap {κ : ℝ} {Pr : Profiles} (hW : FlatWindowsUndressed)
    (T₀ T' : TowerData κ Pr) (hB₀ : T₀.BaseOK)
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁)
    (hB' : T'.BaseOK)
    (hms : T₀.manStart 1 ≤ t₁) (hag : RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1))
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T' 0 sv → T'.slow 0 t₁ ≤ sv + c.D + 1 / 20) :
    ∀ s ∈ Icc 0 t₁, T'.manStart 1 ≤ s → -1 ≤ T'.childC 0 s ∧ T'.childC 0 s ≤ 7 := by
  intro s hs hmss
  obtain ⟨sv, σv, hsv, hctl, hbef, hat, hσ⟩ := base_drive_aux_post T₀ T' hB₀ c t₁ hrun hB' hms hag
  obtain ⟨hsol, -⟩ := base_reduced T₀ T' hB₀ c t₁ hrun hB' hms hag
  obtain ⟨hψeq, hϖeq, -, -, -, -⟩ := base_drive_aux_scalars T' hB'
  have hψ₀pos : 0 < T'.psi0 1 := by rw [hψeq]; positivity
  have hψ₀le : T'.psi0 1 ≤ 1 / 100 := by rw [hψeq]; exact base_drive_aux_psi0_small
  have hϖ : 0 < T'.varpiS 0 := by rw [hϖeq]; positivity
  have hslow_eq : ∀ t, T'.slow 0 t = T'.varpiS 0 * (t - T'.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T'.ofSlow 0 s = T'.manStart 1 + s / T'.varpiS 0 := fun s ↦ rfl
  have hslow_le : T'.slow 0 s ≤ T'.slow 0 t₁ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hϖ.le
  have hS0 : 0 ≤ T'.slow 0 s := mul_nonneg hϖ.le (by linarith)
  have hinv : T'.ofSlow 0 (T'.slow 0 s) = s := by rw [hofSlow, hslow_eq]; field_simp; ring
  have hzC : ∀ s, T'.zOf 0 s 0 = T'.childC 0 (T'.ofSlow 0 s) := fun s ↦ rfl
  obtain ⟨htan, hτ1, _, -, -⟩ := ReducedSystem.flat_preCrossingRun_exists_num_aux hψ₀pos hψ₀le
  have hCv0 : 0 < T'.psi0 1 / Real.tan (T'.psi0 1) := div_pos hψ₀pos htan
  have hCv1 : T'.psi0 1 / Real.tan (T'.psi0 1) ≤ 1 := by
    rw [div_le_one htan]; have := (le_div_iff₀ hψ₀pos).1 hτ1; linarith
  by_cases hle : T'.slow 0 s ≤ sv
  · rcases eq_or_lt_of_le hle with heq | hlt
    · obtain ⟨-, -, hCv, -, -⟩ := hat (heq ▸ hslow_le)
      rw [← hinv, heq, hCv]
      exact ⟨by linarith, by linarith⟩
    · have hunc : ∀ s' ∈ Icc 0 (T'.slow 0 s),
          overTilt (T'.psi0 1) (flatControl s') (T'.childC 0 (T'.ofSlow 0 s')) < 1 :=
        fun s' hs' ↦ hbef s' ⟨hs'.1, hs'.2.trans_lt hlt⟩ (hs'.2.trans hslow_le)
      have h21 := base_drive_aux_cross T₀ T' hB₀ c t₁ hrun hB' hms hag s hs hmss hunc
      obtain ⟨-, ⟨hC0, hCle⟩, -⟩ :=
        base_drive_aux_dyn T₀ T' hB₀ c t₁ hrun hB' hms hag (T'.slow 0 s) hslow_le
        (fun s' hs' ↦ hunc s' ⟨hs'.1, hs'.2.le⟩) (T'.slow 0 s) ⟨hS0, le_rfl⟩
      rw [hinv] at hC0 hCle
      exact ⟨by linarith, hCle.trans (by nlinarith)⟩
  push Not at hle
  have hsvlt : sv < T'.slow 0 t₁ := hle.trans_le hslow_le
  obtain ⟨h1, hcross, hCv, hΦ1, hΦ155⟩ := hat hsvlt.le
  have hcrossed : Evolution.Tower.Crossed T' 0 sv :=
    ⟨hsv, fun s' hs' ↦ hbef s' hs' (hs'.2.le.trans hsvlt.le), hcross⟩
  have hfloor : ∀ r ∈ Icc sv (T'.slow 0 s), T'.psi0 1 / Real.tan (T'.psi0 1) ≤
      T'.childC 0 (T'.ofSlow 0 r) := by
    intro r hr
    have hr0 : 0 ≤ r := hsv.le.trans hr.1
    have hu1 : T'.manStart 1 ≤ T'.ofSlow 0 r := by
      rw [hofSlow]; have := div_nonneg hr0 hϖ.le; linarith
    have hu2 : T'.ofSlow 0 r ≤ s := by
      rw [hofSlow]
      have h2 : r / T'.varpiS 0 ≤ s - T'.manStart 1 := by
        rw [div_le_iff₀ hϖ]; rw [hslow_eq] at hr; linarith [hr.2]
      linarith
    have hsl : T'.slow 0 (T'.ofSlow 0 r) = r := by rw [hslow_eq, hofSlow]; field_simp; ring
    have hms0 : 0 ≤ T'.manStart 1 := by
      rw [hB'.manStart1]; exact div_nonneg T'.base.firstFreeLength_pos.le (Real.sqrt_nonneg _)
    exact base_drive_aux_floor T₀ T' hB₀ c t₁ hrun hB' hms hag (T'.ofSlow 0 r)
      ⟨hms0.trans hu1, hu2.trans hs.2⟩ hu1 ⟨sv, ⟨hsv.le, by rw [hsl]; exact hr.1⟩, hcross⟩
  refine ⟨?_, ?_⟩
  · have := hfloor (T'.slow 0 s) ⟨hle.le, le_rfl⟩; rw [hinv] at this; linarith
  have hsvt : T'.ofSlow 0 sv ≤ t₁ := by
    rw [hofSlow]
    have h2 : sv / T'.varpiS 0 ≤ t₁ - T'.manStart 1 := by
      rw [div_le_iff₀ hϖ]; rw [hslow_eq] at hsvlt; linarith
    linarith
  obtain ⟨-, hσI, -, -, -, -, -⟩ :=
    base_sv_window hW T₀ T' hB₀ c t₁ hrun hB' hms hag hϖ hψ₀pos hψ₀le sv hcrossed hsvt
  have hσv : σv = coastSigma (T'.psi0 1) (T'.zOf 0 sv) := by rw [hσ hsvlt]; rfl
  have hσ0 : 0 ≤ σv := by rw [hσv]; linarith [hσI.1]
  have hσ1 : σv ≤ 1.4112 := by rw [hσv]; linarith [hσI.2]
  have hD : 0 < c.D ∧ c.D ≤ 1.60 := ⟨c.pos, by have := c.le; rwa [flatScheme.Dhi_eq] at this⟩
  set S : ℝ := T'.slow 0 s
  set Cext : ℝ → ℝ := fun r ↦
      if r ≤ S then T'.childC 0 (T'.ofSlow 0 r) else T'.psi0 1 / Real.tan (T'.psi0 1)
  have hCext_floor : ∀ r, sv ≤ r → T'.psi0 1 / Real.tan (T'.psi0 1) ≤ Cext r := by grind
  have hexc := excursion_le (T'.psi0 1) c.D sv σv hψ₀pos (hψ₀le.trans (by norm_num)) hD Cext
      ⟨hσ0, hσ1⟩ hCext_floor
  have hpC : ∀ r, r ≤ S → ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
      T'.childC 0 (T'.ofSlow 0 s')) r =
      ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv Cext r := by
    intro r hr
    have hc : Cext r = T'.childC 0 (T'.ofSlow 0 r) := by grind
    unfold ReducedSystem.flatRealizedControl; rw [hc]
  have hrate : ∀ r ∈ Icc 0 S,
      Real.sin (T'.psi0 1 * ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
        T'.childC 0 (T'.ofSlow 0 s')) r) /
        T'.psi0 1 ≤ 1.35 := by
    intro r hr
    rw [hpC r hr.2]
    obtain ⟨hx0, hx1⟩ := hexc r hr.1
    rw [div_le_iff₀ hψ₀pos]
    exact (Real.sin_le hx0).trans hx1
  have hderΦ : ∀ r ∈ Ioo sv S, HasDerivAt (fun r ↦ T'.zOf 0 r 1)
      (Real.sin (T'.psi0 1 * ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
        T'.childC 0 (T'.ofSlow 0 s')) r) /
        T'.psi0 1) r := by
    intro r hr
    have h := hsol.2 r ⟨hsv.trans hr.1, hr.2.trans_le hslow_le⟩
    have hp : T'.ψ (T'.ofSlow 0 r) / T'.psi0 1 =
        ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
          T'.childC 0 (T'.ofSlow 0 s')) r := by
      rw [hctl r ⟨hsv.le.trans hr.1.le, hr.2.le.trans hslow_le⟩, mul_div_cancel_left₀ _ hψ₀pos.ne']
    rw [ReducedSystem.dressedRsField_trivial, hasDerivAt_pi] at h
    have h1 := h 1
    simp only [rsField, Matrix.cons_val_one, Matrix.cons_val_zero, hp] at h1
    exact h1
  have hderC : ∀ r ∈ Ioo sv S, HasDerivAt (fun r ↦ T'.zOf 0 r 0) (T'.zOf 0 r 1) r := by
    intro r hr
    have h := hsol.2 r ⟨hsv.trans hr.1, hr.2.trans_le hslow_le⟩
    rw [ReducedSystem.dressedRsField_trivial, hasDerivAt_pi] at h
    have h0 := h 0
    simp only [rsField, Matrix.cons_val_zero] at h0
    exact h0
  have hcont : ∀ i : Fin 4, ContinuousOn (fun r ↦ T'.zOf 0 r i) (Icc sv S) := fun i ↦
    ((continuous_apply i).comp_continuousOn hsol.1).mono (Icc_subset_Icc hsv.le hslow_le)
  have hint : interior (Icc sv S) = Ioo sv S := interior_Icc
  have hconv : Convex ℝ (Icc sv S) := convex_Icc sv S
  have hΦanti : AntitoneOn (fun r ↦ T'.zOf 0 r 1 - 1.35 * r) (Icc sv S) :=
    antitoneOn_of_hasDerivWithinAt_nonpos hconv
      ((hcont 1).sub (continuousOn_const.mul continuousOn_id))
      (fun r hr ↦ by
        rw [hint] at hr
        exact ((hderΦ r hr).sub ((hasDerivAt_id r).const_mul (1.35 : ℝ))).hasDerivWithinAt)
      (fun r hr ↦ by grind)
  have hΦle : ∀ r ∈ Icc sv S, T'.zOf 0 r 1 ≤ T'.zOf 0 sv 1 + 1.35 * (r - sv) := by
    intro r hr
    have := hΦanti ⟨le_rfl, hle.le⟩ hr hr.1
    dsimp only at this; linarith
  have hCanti : AntitoneOn (fun r ↦
      T'.zOf 0 r 0 - (T'.zOf 0 sv 1 * r + 0.675 * (r - sv) ^ 2)) (Icc sv S) :=
    antitoneOn_of_hasDerivWithinAt_nonpos hconv
      ((hcont 0).sub ((continuousOn_const.mul continuousOn_id).add
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))))
      (fun r hr ↦ by
        rw [hint] at hr
        have h2 : HasDerivAt (fun r : ℝ ↦ T'.zOf 0 sv 1 * r + 0.675 * (r - sv) ^ 2)
            (T'.zOf 0 sv 1 + 1.35 * (r - sv)) r := by
          have h := ((hasDerivAt_id' r).const_mul (T'.zOf 0 sv 1)).add
            ((((hasDerivAt_id' r).sub_const sv).pow 2).const_mul (0.675 : ℝ))
          refine h.congr_deriv ?_
          norm_num; ring
        exact ((hderC r hr).sub h2).hasDerivWithinAt)
      (fun r hr ↦ by grind)
  have hCle : T'.zOf 0 S 0 ≤ T'.zOf 0 sv 0 + T'.zOf 0 sv 1 * (S - sv) + 0.675 * (S - sv) ^ 2 := by
    have := hCanti ⟨le_rfl, hle.le⟩ ⟨hle.le, le_rfl⟩ hle.le
    dsimp only at this
    simp only [sub_self, zero_pow (two_ne_zero), mul_zero, add_zero] at this
    linarith
  have hel : S - sv ≤ 1.65 := by
    have hovershoot := hov sv hcrossed
    linarith only [hovershoot, hD.2, hslow_le]
  have hel0 : 0 ≤ S - sv := by linarith
  have hCv' : T'.zOf 0 sv 0 = T'.psi0 1 / Real.tan (T'.psi0 1) := by rw [hzC]; exact hCv
  rw [hCv'] at hCle
  rw [← hinv, ← hzC]
  nlinarith [hCle, hCv1, hΦ155, hΦ1, hel, hel0, mul_nonneg hel0 hel0]

/-- On the base stage the child tilt stays at most `3/5` up to slow time `1`. -/
private theorem base_drive_aux_coast {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁)
    (hB' : T'.BaseOK)
    (hms : T₀.manStart 1 ≤ t₁) (hag : RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1)) :
    ∀ u ∈ Icc 0 t₁, T'.manStart 1 ≤ u → T'.slow 0 u ≤ 1 → T'.childC 0 u ≤ 3 / 5 := by
  intro u hu hmsu hslow1
  obtain ⟨hψeq, hϖeq, -, -, -, -⟩ := base_drive_aux_scalars T' hB'
  have hψ₀pos : 0 < T'.psi0 1 := by rw [hψeq]; positivity
  have hψ₀le : T'.psi0 1 ≤ 1 / 100 := by rw [hψeq]; exact base_drive_aux_psi0_small
  have hϖ : 0 < T'.varpiS 0 := by rw [hϖeq]; positivity
  have hslow_eq : ∀ t, T'.slow 0 t = T'.varpiS 0 * (t - T'.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T'.ofSlow 0 s = T'.manStart 1 + s / T'.varpiS 0 := fun s ↦ rfl
  have hslow_le : T'.slow 0 u ≤ T'.slow 0 t₁ := mul_le_mul_of_nonneg_left (by linarith [hu.2]) hϖ.le
  have hS0 : 0 ≤ T'.slow 0 u := mul_nonneg hϖ.le (by linarith)
  have hinv : T'.ofSlow 0 (T'.slow 0 u) = u := by rw [hofSlow, hslow_eq]; field_simp; ring
  obtain ⟨_, -, -, _, _, -, -, -, -, -, -, -, hman, -⟩ := id hrun
  have hmsEq : T₀.manStart 1 = T'.manStart 1 := hag.2.2.2 (Or.inl le_rfl)
  have hms' : T'.manStart 1 ≤ t₁ := by rw [← hmsEq]; exact hms
  obtain ⟨-, ψref, pe, C, SD, _, _, hexc, hCψ⟩ := hman hms'
  obtain ⟨sv', σv', hsv', hbefore', hcross', -, -, -⟩ := hexc
  have hCs : ∀ s ∈ Icc 0 (T'.slow 0 t₁), C s = T'.childC 0 (T'.ofSlow 0 s) := by
    intro s hs
    have ht : T'.ofSlow 0 s ∈ Icc (T'.manStart 1) t₁ := by
      rw [hofSlow]; constructor
      · have := div_nonneg hs.1 hϖ.le; linarith
      · have h2 : s / T'.varpiS 0 ≤ t₁ - T'.manStart 1 := by
          rw [div_le_iff₀ hϖ]; rw [hslow_eq] at hs; linarith [hs.2]
        linarith
    have hsl : T'.slow 0 (T'.ofSlow 0 s) = s := by rw [hslow_eq, hofSlow]; field_simp; ring
    have h1 := (hCψ _ ht).1
    rwa [hsl] at h1
  have hunc : ∀ s ∈ Ico 0 (T'.slow 0 u),
      overTilt (T'.psi0 1) (flatControl s) (T'.childC 0 (T'.ofSlow 0 s)) < 1 := by
    intro s hs
    by_cases hlt : s < sv'
    · have h := hbefore' s ⟨hs.1, hlt⟩
      rwa [hCs s ⟨hs.1, hs.2.le.trans hslow_le⟩] at h
    · exfalso
      push Not at hlt
      have hsvS : sv' ≤ T'.slow 0 t₁ := (hlt.trans hs.2.le).trans hslow_le
      have hbef : ∀ s'' ∈ Ico 0 sv',
          overTilt (T'.psi0 1) (flatControl s'') (T'.childC 0 (T'.ofSlow 0 s'')) < 1 := by
        grind
      obtain ⟨-, ⟨_, hCle⟩, -⟩ :=
        base_drive_aux_dyn T₀ T' hB₀ c t₁ hrun hB' hms hag sv' hsvS hbef sv'
        ⟨hsv'.le, le_rfl⟩
      have hsv1 : sv' ≤ 1 := (hlt.trans hs.2.le).trans hslow1
      have hChalf : T'.childC 0 (T'.ofSlow 0 sv') ≤ 1 / 2 := hCle.trans (by nlinarith)
      have hcr := hcross'
      rw [hCs sv' ⟨hsv'.le, hsvS⟩] at hcr
      unfold overTilt at hcr
      obtain ⟨hmono, -⟩ := ReducedSystem.flatStep_monotone
      have hfc1 : flatControl sv' ≤ 1 := by
        unfold flatControl; rw [← ReducedSystem.flatStep_of_one_le (max sv' 1) (le_max_right _ _)];
            exact hmono
            (le_max_left _ _)
      have hfc0 : 0 ≤ flatControl sv' := by
        unfold flatControl; rw [← ReducedSystem.flatStep_of_nonpos (min sv' 0) (min_le_right _ _)];
            exact hmono
            (min_le_left _ _)
      obtain ⟨ht0, htle⟩ := base_drive_aux_tan_small (T'.psi0 1 * flatControl sv')
          (by positivity) (by nlinarith)
      have : T'.childC 0 (T'.ofSlow 0 sv') * Real.tan (T'.psi0 1 * flatControl sv') /
          T'.psi0 1 ≤ 0.51 := by
        rw [div_le_iff₀ hψ₀pos]
        calc T'.childC 0 (T'.ofSlow 0 sv') * Real.tan (T'.psi0 1 * flatControl sv')
            ≤ (1 / 2) * (1.001 * (T'.psi0 1 * flatControl sv')) :=
              mul_le_mul hChalf htle ht0 (by norm_num)
          _ ≤ 0.51 * T'.psi0 1 := by nlinarith
      linarith
  obtain ⟨-, ⟨-, hCle⟩, -⟩ :=
    base_drive_aux_dyn T₀ T' hB₀ c t₁ hrun hB' hms hag (T'.slow 0 u) hslow_le hunc
    (T'.slow 0 u) ⟨hS0, le_rfl⟩
  rw [hinv] at hCle
  exact hCle.trans (by nlinarith)

/-- After the crossing, with `C ≥ 0.9999` and `σv ≤ 1.40752`, the realised control lies in
`[0, max 1.0001 (1.3337 / C)]`. -/
private theorem base_drive_aux_ctl_bound (ψ₀ σv D sv r : ℝ) (Cf : ℝ → ℝ) (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 100)
    (hσ : 0 ≤ σv ∧ σv ≤ 1.40752) (hD : 0 < D ∧ D ≤ 1.60) (hr : sv < r) (hC : 0.9999 ≤ Cf r) :
    0 ≤ ReducedSystem.flatRealizedControl ψ₀ σv D sv Cf r ∧
      ReducedSystem.flatRealizedControl ψ₀ σv D sv Cf r ≤ max 1.0001 (1.3337 / Cf r) := by
  obtain ⟨htan, _, hτ2, -, -⟩ := ReducedSystem.flat_preCrossingRun_exists_num_aux hψ hψ'
  have hCpos : 0 < Cf r := by linarith
  have hM1 : (1.0001 : ℝ) ≤ max 1.0001 (1.3337 / Cf r) := le_max_left _ _
  have hM2 : 1.3337 / Cf r ≤ max 1.0001 (1.3337 / Cf r) := le_max_right _ _
  have hinvC : 1 / Cf r ≤ 1.3337 / Cf r := div_le_div_of_nonneg_right (by norm_num) hCpos.le
  unfold ReducedSystem.flatRealizedControl
  rw [ite_eq_right (not_le.2 hr)]
  split_ifs with hD'
  · have hu0 : 0 ≤ r - sv := by linarith
    have huD : r - sv ≤ D := by linarith
    obtain ⟨hH1a, hH1b⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux
        ((r - sv) / ReducedSystem.u0)
    obtain ⟨hH2a, hH2b⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux
        ((r - sv - D + ReducedSystem.u0) / ReducedSystem.u0)
    have hb0 : 0 ≤ bProfile σv D (r - sv) := bProfile_nonneg hσ.1 hu0
    have hb1 : bProfile σv D (r - sv) ≤ 0.3337 :=
      (bProfile_le_bhat hσ.1 hD.1 hu0 huD).trans (by nlinarith [hσ.1, hσ.2, hD.1, hD.2])
    have hnum1 : 1 + bProfile σv D (r - sv) *
        (1 - flatStep ((r - sv - D + ReducedSystem.u0) / ReducedSystem.u0)) ≤
        1.3337 := by
      nlinarith
    have hβ0 : 0 ≤ ReducedSystem.flatBeta ψ₀ σv D (r - sv) (Cf r) := by
      unfold ReducedSystem.flatBeta ReducedSystem.flatHump
      have : 0 ≤ Cf r * Real.tan ψ₀ / ψ₀ := by positivity
      have : 0 ≤ 1 - flatStep ((r - sv) / ReducedSystem.u0) := by linarith
      positivity
    have hβC : ReducedSystem.flatBeta ψ₀ σv D (r - sv) (Cf r) ≤
        max 1.0001 (1.3337 / Cf r) * Cf r := by
      unfold ReducedSystem.flatBeta ReducedSystem.flatHump
      have hA : Cf r * Real.tan ψ₀ / ψ₀ ≤ max 1.0001 (1.3337 / Cf r) * Cf r := by
        rw [mul_div_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right (hτ2.trans hM1) hCpos.le
      have hB : 1 + bProfile σv D (r - sv) *
          (1 - flatStep ((r - sv - D + ReducedSystem.u0) / ReducedSystem.u0)) ≤
          max 1.0001 (1.3337 / Cf r) * Cf r := by
        have : (1.3337 : ℝ) = 1.3337 / Cf r * Cf r := by field_simp
        exact hnum1.trans (this.le.trans (mul_le_mul_of_nonneg_right hM2 hCpos.le))
      have h1H : 0 ≤ 1 - flatStep ((r - sv) / ReducedSystem.u0) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hA h1H, mul_le_mul_of_nonneg_right hB hH1a]
    unfold ReducedSystem.flatOverTiltControl
    have hx : 0 ≤ ψ₀ * ReducedSystem.flatBeta ψ₀ σv D (r - sv) (Cf r) / Cf r := by positivity
    obtain ⟨ha0, ha1⟩ := excursion_le_aux_arctan _ hx
    constructor
    · exact div_nonneg ha0 hψ.le
    · rw [div_le_iff₀ hψ]
      calc Real.arctan (ψ₀ * ReducedSystem.flatBeta ψ₀ σv D (r - sv) (Cf r) / Cf r)
          ≤ ψ₀ * ReducedSystem.flatBeta ψ₀ σv D (r - sv) (Cf r) / Cf r := ha1
        _ = (ReducedSystem.flatBeta ψ₀ σv D (r - sv) (Cf r) / Cf r) * ψ₀ := by ring
        _ ≤ max 1.0001 (1.3337 / Cf r) * ψ₀ := by
            apply mul_le_mul_of_nonneg_right _ hψ.le
            rw [div_le_iff₀ hCpos]; exact hβC
  · unfold holdControl
    have hx : 0 ≤ ψ₀ / Cf r := by positivity
    obtain ⟨ha0, ha1⟩ := excursion_le_aux_arctan _ hx
    constructor
    · exact div_nonneg ha0 hψ.le
    · rw [div_le_iff₀ hψ]
      calc Real.arctan (ψ₀ / Cf r) ≤ ψ₀ / Cf r := ha1
        _ = (1 / Cf r) * ψ₀ := by ring
        _ ≤ max 1.0001 (1.3337 / Cf r) * ψ₀ := mul_le_mul_of_nonneg_right (hinvC.trans hM2) hψ.le

/-- Under the undressed windows the base vorticity stays at most `3.3 sqrt (κ A0)` on the base
stage. -/
private theorem base_drive_aux_Om0 {κ : ℝ} {Pr : Profiles} (hW : FlatWindowsUndressed)
    (T₀ T' : TowerData κ Pr) (hB₀ : T₀.BaseOK) (hψ₀ : T₀.ψ = fun _ ↦ 0)
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁)
    (hB' : T'.BaseOK)
    (hms : T₀.manStart 1 ≤ t₁) (hag : RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1))
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T' 0 sv → T'.slow 0 t₁ ≤ sv + c.D + 1 / 20) :
    ∀ s ∈ Icc 0 t₁, |T'.Om0 s| ≤ 33 / 10 * Real.sqrt (κ * T'.base.A0) := by
  intro s hs
  obtain ⟨hψeq, hϖeq, -, -, -, -⟩ := base_drive_aux_scalars T' hB'
  have hψ₀pos : 0 < T'.psi0 1 := by rw [hψeq]; positivity
  have hψ₀le : T'.psi0 1 ≤ 1 / 100 := by rw [hψeq]; exact base_drive_aux_psi0_small
  have hϖ : 0 < T'.varpiS 0 := by rw [hϖeq]; positivity
  have hκA : κ * T'.base.A0 = 1e5 := hB'.normalisation
  have hσpos : 0 < Real.sqrt (κ * T'.base.A0) := Real.sqrt_pos.2 (by rw [hκA]; norm_num)
  have hmsEq : T₀.manStart 1 = T'.manStart 1 := hag.2.2.2 (Or.inl le_rfl)
  have hms0 : 0 ≤ T'.manStart 1 := by
    rw [hB'.manStart1]; exact div_nonneg T'.base.firstFreeLength_pos.le (Real.sqrt_nonneg _)
  have hψwin : ∀ t' ≤ T'.manStart 1, T'.ψ t' = 0 := by
    intro t' ht'
    have h := hag.1 t' (by rw [hmsEq]; exact ht')
    rw [hψ₀] at h
    exact h.symm
  have hOm_win : ∀ t', 0 ≤ t' → t' ≤ T'.manStart 1 → T'.Om0 t' = 0 := by
    intro t' h0 h1
    unfold TowerData.Om0
    have e : ∫ τ in (0 : ℝ)..t', Real.sin (T'.ψ τ) = ∫ _ in (0 : ℝ)..t', (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le h0] at hτ
      show Real.sin (T'.ψ τ) = 0
      rw [hψwin τ (hτ.2.trans h1), Real.sin_zero]
    rw [e, intervalIntegral.integral_zero, mul_zero]
  by_cases hwin : s ≤ T'.manStart 1
  · rw [hOm_win s hs.1 hwin, abs_zero]; positivity
  push Not at hwin
  obtain ⟨sv, σv, hsv, hctl, hbef, hat, hσ⟩ := base_drive_aux_post T₀ T' hB₀ c t₁ hrun hB' hms hag
  obtain ⟨hsol, -⟩ := base_reduced T₀ T' hB₀ c t₁ hrun hB' hms hag
  have hslow_eq : ∀ t, T'.slow 0 t = T'.varpiS 0 * (t - T'.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T'.ofSlow 0 s = T'.manStart 1 + s / T'.varpiS 0 := fun s ↦ rfl
  have hslow_le : T'.slow 0 s ≤ T'.slow 0 t₁ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hϖ.le
  have hS0 : 0 ≤ T'.slow 0 s := mul_nonneg hϖ.le (by linarith)
  have hinv : T'.ofSlow 0 (T'.slow 0 s) = s := by rw [hofSlow, hslow_eq]; field_simp; ring
  have hzC : ∀ s, T'.zOf 0 s 0 = T'.childC 0 (T'.ofSlow 0 s) := fun s ↦ rfl
  have hOmΦ : T'.Om0 s = Real.sqrt (κ * T'.base.A0) * T'.zOf 0 (T'.slow 0 s) 1 := by
    have e : T'.zOf 0 (T'.slow 0 s) 1 =
        (T'.Om0 (T'.ofSlow 0 (T'.slow 0 s)) - T'.Om0 (T'.manStart 1)) /
        Real.sqrt (κ * T'.Agrad 0 (T'.manStart 1)) := by rfl
    rw [e, hinv, chain_drive_man_budget_aux_Agrad0, hOm_win _ hms0 le_rfl, sub_zero,
        mul_div_cancel₀ _ hσpos.ne']
  rw [hOmΦ, abs_mul, abs_of_pos hσpos, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hσpos.le
  obtain ⟨htan, hτ1, hτ2, -, -⟩ := ReducedSystem.flat_preCrossingRun_exists_num_aux hψ₀pos hψ₀le
  rcases lt_trichotomy (T'.slow 0 s) sv with hlt | heq | hgt
  · have hunc : ∀ s' ∈ Icc 0 (T'.slow 0 s),
        overTilt (T'.psi0 1) (flatControl s') (T'.childC 0 (T'.ofSlow 0 s')) < 1 :=
      fun s' hs' ↦ hbef s' ⟨hs'.1, hs'.2.trans_lt hlt⟩ (hs'.2.trans hslow_le)
    have h21 := base_drive_aux_cross T₀ T' hB₀ c t₁ hrun hB' hms hag s hs hwin.le hunc
    obtain ⟨⟨hΦ0, hΦle⟩, -, -⟩ :=
      base_drive_aux_dyn T₀ T' hB₀ c t₁ hrun hB' hms hag (T'.slow 0 s) hslow_le
      (fun s' hs' ↦ hunc s' ⟨hs'.1, hs'.2.le⟩) (T'.slow 0 s) ⟨hS0, le_rfl⟩
    rw [abs_of_nonneg hΦ0]; linarith
  · obtain ⟨-, -, -, hΦ1, hΦ155⟩ := hat (by rw [← heq]; exact hslow_le)
    rw [heq, abs_of_nonneg (by linarith)]; linarith
  have hsvlt : sv < T'.slow 0 t₁ := hgt.trans_le hslow_le
  obtain ⟨h1, hcross, hCv, hΦ1, hΦ155⟩ := hat hsvlt.le
  have hcrossed : Evolution.Tower.Crossed T' 0 sv :=
    ⟨hsv, fun s' hs' ↦ hbef s' hs' (hs'.2.le.trans hsvlt.le), hcross⟩
  have hsvt : T'.ofSlow 0 sv ≤ t₁ := by
    rw [hofSlow]
    have h2 : sv / T'.varpiS 0 ≤ t₁ - T'.manStart 1 := by
      rw [div_le_iff₀ hϖ]; rw [hslow_eq] at hsvlt; linarith
    linarith
  obtain ⟨-, hσI, -, -, -, -, -⟩ :=
    base_sv_window hW T₀ T' hB₀ c t₁ hrun hB' hms hag hϖ hψ₀pos hψ₀le sv hcrossed hsvt
  have hcs : coastSigma (T'.psi0 1) (T'.zOf 0 sv) =
      T'.zOf 0 sv 1 * Real.tan (T'.psi0 1) / T'.psi0 1 := rfl
  rw [hcs] at hσI
  have hΦv0 : 0 ≤ T'.zOf 0 sv 1 := by linarith
  have hΦv_le : T'.zOf 0 sv 1 ≤ 1.40752 := by
    have : T'.zOf 0 sv 1 ≤ T'.zOf 0 sv 1 * Real.tan (T'.psi0 1) / T'.psi0 1 := by
      rw [mul_div_assoc]; exact le_mul_of_one_le_right hΦv0 hτ1
    linarith [hσI.2]
  have hΦv_ge : 1.4 ≤ T'.zOf 0 sv 1 := by
    have h := hσI.1
    rw [mul_div_assoc] at h
    nlinarith [hτ2, hΦv0, mul_le_mul_of_nonneg_left hτ2 hΦv0]
  have hσv : σv = T'.zOf 0 sv 1 * Real.tan (T'.psi0 1) / T'.psi0 1 := hσ hsvlt
  have hσ0 : 0 ≤ σv := by rw [hσv]; linarith [hσI.1]
  have hσ1 : σv ≤ 1.40752 := by rw [hσv]; linarith [hσI.2]
  have hD : 0 < c.D ∧ c.D ≤ 1.60 := ⟨c.pos, by have := c.le; rwa [flatScheme.Dhi_eq] at this⟩
  obtain ⟨-, heps, hΛ, hη⟩ := ReducedSystem.flat_preCrossingRun_exists_triv_aux
  have hCv0 : 0 < (T'.zOf 0 sv).C := by
    change 0 < T'.zOf 0 sv 0; rw [hzC, hCv]; exact div_pos hψ₀pos htan
  have hCv1 : (T'.zOf 0 sv).C ≤ 1 := by
    change T'.zOf 0 sv 0 ≤ 1; rw [hzC, hCv, div_le_one htan]
    have := (le_div_iff₀ hψ₀pos).1 hτ1; linarith
  set S : ℝ := T'.slow 0 s
  have hyd : ∀ r ∈ Ioo sv S,
      HasDerivAt (T'.zOf 0) (ReducedSystem.dressedRsField (T'.psi0 1)
        ReducedSystem.Dressing.trivial r
      (ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
        T'.childC 0 (T'.ofSlow 0 s')) r)
        (T'.zOf 0 r)) r := by
    intro r hr
    have h := hsol.2 r ⟨hsv.trans hr.1, hr.2.trans_le hslow_le⟩
    have hp : T'.ψ (T'.ofSlow 0 r) / T'.psi0 1 =
        ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
          T'.childC 0 (T'.ofSlow 0 s')) r := by
      rw [hctl r ⟨hsv.le.trans hr.1.le, hr.2.le.trans hslow_le⟩, mul_div_cancel_left₀ _ hψ₀pos.ne']
    simp only [hp] at h
    exact h
  have hmono := dressed_post_monotone (T'.psi0 1) σv c.D sv S hψ₀pos (by linarith) hσ0
      ReducedSystem.Dressing.trivial
    heps hΛ hη (T'.zOf 0 sv) hCv0 hCv1 hΦ1 (T'.zOf 0) rfl
      (hsol.1.mono (Icc_subset_Icc hsv.le hslow_le))
    (fun s' ↦ T'.childC 0 (T'.ofSlow 0 s')) (fun _ _ ↦ rfl) hyd
  have hderΦ : ∀ r ∈ Ioo sv S, HasDerivAt (fun r ↦ T'.zOf 0 r 1)
      (Real.sin (T'.psi0 1 * ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
        T'.childC 0 (T'.ofSlow 0 s')) r) / T'.psi0 1) r := by
    intro r hr
    have h := hyd r hr
    rw [ReducedSystem.dressedRsField_trivial, hasDerivAt_pi] at h
    have h1 := h 1
    simp only [rsField, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    exact h1
  have hderC : ∀ r ∈ Ioo sv S, HasDerivAt (fun r ↦ T'.zOf 0 r 0) (T'.zOf 0 r 1) r := by
    intro r hr
    have h := hyd r hr
    rw [ReducedSystem.dressedRsField_trivial, hasDerivAt_pi] at h
    have h0 := h 0
    simp only [rsField, Matrix.cons_val_zero] at h0
    exact h0
  have hcont : ∀ i : Fin 4, ContinuousOn (fun r ↦ T'.zOf 0 r i) (Icc sv S) := fun i ↦
    ((continuous_apply i).comp_continuousOn hsol.1).mono (Icc_subset_Icc hsv.le hslow_le)
  have hint : interior (Icc sv S) = Ioo sv S := interior_Icc
  have hconv : Convex ℝ (Icc sv S) := convex_Icc sv S
  have hCmono : MonotoneOn (fun r ↦ T'.zOf 0 r 0 - 1.4 * r) (Icc sv S) :=
    monotoneOn_of_hasDerivWithinAt_nonneg hconv
      ((hcont 0).sub (continuousOn_const.mul continuousOn_id))
      (fun r hr ↦ by
        rw [hint] at hr
        exact ((hderC r hr).sub ((hasDerivAt_id' r).const_mul (1.4 : ℝ))).hasDerivWithinAt)
      (fun r hr ↦ by
        rw [hint] at hr
        have h2 : T'.zOf 0 sv 1 ≤ T'.zOf 0 r 1 := (hmono r ⟨hr.1.le, hr.2.le⟩).2
        linarith only [h2, hΦv_ge])
  have hCv99 : 0.9999 ≤ T'.zOf 0 sv 0 := by
    rw [hzC, hCv, le_div_iff₀ htan]
    have := (div_le_iff₀ hψ₀pos).1 hτ2
    linarith only [this, hψ₀pos]
  have hClow : ∀ r ∈ Icc sv S, 0.9999 + 1.4 * (r - sv) ≤ T'.zOf 0 r 0 := by
    intro r hr
    have h : T'.zOf 0 sv 0 - 1.4 * sv ≤ T'.zOf 0 r 0 - 1.4 * r := hCmono ⟨le_rfl, hgt.le⟩ hr hr.1
    linarith only [h, hCv99]
  have hΦ' : ∀ r ∈ Ioo sv S,
      Real.sin (T'.psi0 1 * ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
        T'.childC 0 (T'.ofSlow 0 s')) r) / T'.psi0 1 ≤ max 1.0001 (1.3337 / T'.zOf 0 r 0) := by
    intro r hr
    have hb := base_drive_aux_ctl_bound (T'.psi0 1) σv c.D sv r (fun s' ↦
        T'.childC 0 (T'.ofSlow 0 s'))
      hψ₀pos hψ₀le ⟨hσ0, hσ1⟩ hD hr.1
      (by show 0.9999 ≤ T'.childC 0 (T'.ofSlow 0 r); rw [← hzC];
           linarith only [hClow r ⟨hr.1.le, hr.2.le⟩, hr.1])
    rw [← hzC] at hb
    calc Real.sin (T'.psi0 1 * ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
          T'.childC 0 (T'.ofSlow 0 s')) r) / T'.psi0 1
        ≤ T'.psi0 1 * ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
          T'.childC 0 (T'.ofSlow 0 s')) r / T'.psi0 1 :=
          div_le_div_of_nonneg_right (Real.sin_le (mul_nonneg hψ₀pos.le hb.1)) hψ₀pos.le
      _ = ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
          T'.childC 0 (T'.ofSlow 0 s'))
          r := by field_simp
      _ ≤ max 1.0001 (1.3337 / T'.zOf 0 r 0) := hb.2
  have hA1 : AntitoneOn (fun r ↦ T'.zOf 0 r 1 - 1.3339 * r) (Icc sv S) :=
    antitoneOn_of_hasDerivWithinAt_nonpos hconv
      ((hcont 1).sub (continuousOn_const.mul continuousOn_id))
      (fun r hr ↦ by
        rw [hint] at hr
        exact ((hderΦ r hr).sub ((hasDerivAt_id' r).const_mul (1.3339 : ℝ))).hasDerivWithinAt)
      (fun r hr ↦ by
        rw [hint] at hr
        have h := hΦ' r hr
        have hC : 0.9999 ≤ T'.zOf 0 r 0 := by linarith only [hClow r ⟨hr.1.le, hr.2.le⟩, hr.1]
        have hM : max 1.0001 (1.3337 / T'.zOf 0 r 0) ≤ 1.3339 :=
          max_le (by norm_num) (by rw [div_le_iff₀ (by linarith only [hC])]; linarith only [hC])
        linarith only [h, hM])
  have hP1 : ∀ r ∈ Icc sv S, T'.zOf 0 r 1 ≤ T'.zOf 0 sv 1 + 1.3339 * (r - sv) := by
    intro r hr
    have h : T'.zOf 0 r 1 - 1.3339 * r ≤ T'.zOf 0 sv 1 - 1.3339 * sv := hA1 ⟨le_rfl, hgt.le⟩ hr hr.1
    linarith only [h]
  have hel : S - sv ≤ 1.65 := by have := hov sv hcrossed; linarith only [this, hD.2, hslow_le]
  have hΦS : T'.zOf 0 S 1 ≤ 3.15 := by
    by_cases hq : S ≤ sv + 1 / 4
    · have := hP1 S ⟨hgt.le, le_rfl⟩; linarith only [this, hΦv_le, hq, hgt]
    · push Not at hq
      have hA2 : AntitoneOn (fun r ↦ T'.zOf 0 r 1 - 1.0001 * r) (Icc (sv + 1 / 4) S) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (((hcont 1).sub (continuousOn_const.mul continuousOn_id)).mono
            (Icc_subset_Icc (by linarith) le_rfl))
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            exact ((hderΦ r ⟨by linarith [hr.1], hr.2⟩).sub
                ((hasDerivAt_id' r).const_mul (1.0001 : ℝ))).hasDerivWithinAt)
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            have hr' : r ∈ Ioo sv S := ⟨by linarith [hr.1], hr.2⟩
            have h := hΦ' r hr'
            have hC : 1.3499 ≤ T'.zOf 0 r 0 := by linarith only [hClow r ⟨hr'.1.le, hr.2.le⟩, hr.1]
            have hM : max 1.0001 (1.3337 / T'.zOf 0 r 0) ≤ 1.0001 :=
              max_le le_rfl (by rw [div_le_iff₀ (by linarith only [hC])]; linarith only [hC])
            linarith only [h, hM])
      have h2 : T'.zOf 0 S 1 - 1.0001 * S ≤ T'.zOf 0 (sv + 1 / 4) 1 - 1.0001 * (sv + 1 / 4) :=
        hA2 ⟨le_rfl, hq.le⟩ ⟨hq.le, le_rfl⟩ hq.le
      have h1' := hP1 (sv + 1 / 4) ⟨by linarith only [hsv], hq.le⟩
      linarith only [h2, h1', hΦv_le, hel, hq]
  have hΦS0 : 0 ≤ T'.zOf 0 S 1 := by
    have h2 : T'.zOf 0 sv 1 ≤ T'.zOf 0 S 1 := (hmono S ⟨hgt.le, le_rfl⟩).2
    linarith only [h2, hΦv_ge]
  rw [abs_of_nonneg hΦS0]; linarith only [hΦS]

/-- On the base stage the stirrer turns at speed at most `1/2` after the manoeuvre starts. -/
private theorem base_drive_aux_rate {κ : ℝ} {Pr : Profiles} (hW : FlatWindowsUndressed)
    (T₀ T' : TowerData κ Pr) (hB₀ : T₀.BaseOK) (hψ₀ : T₀.ψ = fun _ ↦ 0)
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁)
    (hB' : T'.BaseOK)
    (hms : T₀.manStart 1 ≤ t₁) (hag : RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1))
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T' 0 sv → T'.slow 0 t₁ ≤ sv + c.D + 1 / 20) :
    ∀ s ∈ Icc 0 t₁, T'.manStart 1 ≤ s → |deriv T'.ψ s| ≤ 1 / 2 := by
  intro s hs hmss
  obtain ⟨hψeq, hϖeq, -, -, -, -⟩ := base_drive_aux_scalars T' hB'
  have hψ₀pos : 0 < T'.psi0 1 := by rw [hψeq]; positivity
  have hψ₀le : T'.psi0 1 ≤ 1 / 100 := by rw [hψeq]; exact base_drive_aux_psi0_small
  have hϖ : 0 < T'.varpiS 0 := by rw [hϖeq]; positivity
  have hψϖ : T'.psi0 1 * T'.varpiS 0 ≤ 0.0149 := by
    have h2 : (1.414 : ℝ) ≤ Real.sqrt 2 := by cega
    have ha : 0.45 / Real.sqrt 2 ≤ 0.3183 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have hb : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 46.4 := by cega
    have h0 : 0 ≤ (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by norm_num) _
    have hψ1 : T'.psi0 1 ≤ 0.00686 := by nlinarith
    have hsq : Real.sqrt 1e5 ≤ 316.3 := by cega
    have hϖ' : T'.varpiS 0 = T'.psi0 1 * Real.sqrt 1e5 := by rw [hϖeq, hψeq]
    rw [hϖ']
    have := Real.sqrt_nonneg (1e5 : ℝ)
    nlinarith [mul_le_mul hψ1 hψ1 hψ₀pos.le (by norm_num), mul_nonneg hψ₀pos.le hψ₀pos.le]
  have hmsEq : T₀.manStart 1 = T'.manStart 1 := hag.2.2.2 (Or.inl le_rfl)
  have hms' : T'.manStart 1 ≤ t₁ := by rw [← hmsEq]; exact hms
  have hms0 : 0 < T'.manStart 1 := by
    rw [hB'.manStart1]; exact div_pos T'.base.firstFreeLength_pos
        (Real.sqrt_pos.2 (by rw [hB'.normalisation]; norm_num))
  have ht₁ : 0 < t₁ := hms0.trans_le hms'
  have hψwin : ∀ t' ≤ T'.manStart 1, T'.ψ t' = 0 := by
    intro t' ht'
    have h := hag.1 t' (by rw [hmsEq]; exact ht')
    rw [hψ₀] at h
    exact h.symm
  obtain ⟨_, -, -, _, _, -, -, -, -, hψC, hends, -⟩ := id hrun
  have hU : UniqueDiffOn ℝ (Icc 0 t₁) := uniqueDiffOn_Icc ht₁
  have hgc : ContinuousOn (derivWithin T'.ψ (Icc 0 t₁)) (Icc 0 t₁) :=
    hψC.continuousOn_derivWithin hU (by exact_mod_cast le_top)
  have hdiff : DifferentiableAt ℝ T'.ψ s := by
    rcases eq_or_lt_of_le hs.2 with h | h
    · rw [h]; exact hends.2.1
    · exact (hψC.differentiableOn (by simp) s hs).differentiableAt
        (Icc_mem_nhds (hms0.trans_le hmss) h)
  rw [← hdiff.derivWithin (hU s hs)]
  rcases eq_or_lt_of_le hms' with hmt | hmt
  · have hst : s = T'.manStart 1 := le_antisymm (hs.2.trans hmt.symm.le) hmss
    have hz : HasDerivWithinAt T'.ψ 0 (Icc 0 t₁) s := by
      have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc 0 t₁) s :=
        hasDerivWithinAt_const _ _ _
      refine h0.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact hψwin y (hy.2.trans (by rw [← hmt]))
      · exact hψwin s hst.le
    rw [hz.derivWithin (hU s hs), abs_zero]; norm_num
  obtain ⟨sv, σv, hsv, hctl, hbef, hat, hσ⟩ := base_drive_aux_post T₀ T' hB₀ c t₁ hrun hB' hms hag
  obtain ⟨hsol, -⟩ := base_reduced T₀ T' hB₀ c t₁ hrun hB' hms hag
  have hslow_eq : ∀ t, T'.slow 0 t = T'.varpiS 0 * (t - T'.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T'.ofSlow 0 s = T'.manStart 1 + s / T'.varpiS 0 := fun s ↦ rfl
  have hZ : 0.007029 ≤ flatZ := le_trans (by norm_num) hW.Z_mem.1
  have hD : 0 < c.D ∧ c.D ≤ 1.60 := ⟨c.pos, by have := c.le; rwa [flatScheme.Dhi_eq] at this⟩
  have hκA : κ * T'.base.A0 = 1e5 := hB'.normalisation
  have hσpos : 0 < Real.sqrt (κ * T'.base.A0) := Real.sqrt_pos.2 (by rw [hκA]; norm_num)
  set E : Set ℝ := Ioo (T'.manStart 1) t₁ ∩
      ({T'.ofSlow 0 sv, T'.ofSlow 0 (sv + c.D)} : Set ℝ)ᶜ with hE
  have hbound : ∀ x ∈ E, |derivWithin T'.ψ (Icc 0 t₁) x| ≤ 1 / 2 := by
    intro x hx
    obtain ⟨hxI, hxF⟩ := hx
    have hxF' : x ≠ T'.ofSlow 0 sv ∧ x ≠ T'.ofSlow 0 (sv + c.D) := by grind
    have hx0 : 0 < x := hms0.trans hxI.1
    have hxIcc : x ∈ Icc 0 t₁ := ⟨hx0.le, hxI.2.le⟩
    set r : ℝ := T'.slow 0 x with hr
    have hr0 : 0 < r := mul_pos hϖ (by linarith [hxI.1])
    have hrt : r < T'.slow 0 t₁ := mul_lt_mul_of_pos_left (by linarith [hxI.2]) hϖ
    have hrsv : r ≠ sv := by grind
    have hrsvD : r ≠ sv + c.D := by grind
    have hp : ∃ p' : ℝ, HasDerivAt (ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv
        (fun s' ↦ T'.childC 0 (T'.ofSlow 0 s'))) p' r ∧ |p'| ≤ 22.62 := by
      rcases lt_or_gt_of_ne hrsv with hlt | hgt
      · obtain ⟨h1, h2, h3⟩ := dressed_pre_slope (T'.psi0 1) σv c.D sv hZ
          (fun s' ↦ T'.childC 0 (T'.ofSlow 0 s')) r hlt
        exact ⟨_, h1, by rw [abs_of_nonneg h2]; linarith⟩
      · have hsvlt : sv < T'.slow 0 t₁ := hgt.trans hrt
        obtain ⟨h1, hcross, hCv, hΦ1, hΦ155⟩ := hat hsvlt.le
        have hcrossed : Evolution.Tower.Crossed T' 0 sv :=
          ⟨hsv, fun s' hs' ↦ hbef s' hs' (hs'.2.le.trans hsvlt.le), hcross⟩
        have hsvt : T'.ofSlow 0 sv ≤ t₁ := by
          rw [hofSlow]
          have h2 : sv / T'.varpiS 0 ≤ t₁ - T'.manStart 1 := by
            rw [div_le_iff₀ hϖ]; rw [hslow_eq] at hsvlt; linarith
          linarith
        obtain ⟨-, hσI, -, -, -, -, -⟩ :=
          base_sv_window hW T₀ T' hB₀ c t₁ hrun hB' hms hag hϖ hψ₀pos hψ₀le sv hcrossed hsvt
        have hσv : σv = coastSigma (T'.psi0 1) (T'.zOf 0 sv) := by rw [hσ hsvlt]; rfl
        have hσ0 : 0 ≤ σv := by rw [hσv]; linarith [hσI.1]
        have hσ1 : σv ≤ 1.42 := by rw [hσv]; linarith [hσI.2]
        have hCd : HasDerivAt (fun s' ↦ T'.childC 0 (T'.ofSlow 0 s')) (T'.zOf 0 r 1) r := by
          have h := hsol.2 r ⟨hr0, hrt⟩
          rw [ReducedSystem.dressedRsField_trivial, hasDerivAt_pi] at h
          have h0 := h 0
          simp only [rsField, Matrix.cons_val_zero] at h0
          exact h0
        have hinv : T'.ofSlow 0 r = x := by rw [hofSlow, hr, hslow_eq]; field_simp; ring
        have hOm := base_drive_aux_Om0 hW T₀ T' hB₀ hψ₀ c t₁ hrun hB' hms hag hov x hxIcc
        have hOmΦ : T'.Om0 x = Real.sqrt (κ * T'.base.A0) * T'.zOf 0 r 1 := by
          have e : T'.zOf 0 r 1 = (T'.Om0 (T'.ofSlow 0 r) - T'.Om0 (T'.manStart 1)) /
              Real.sqrt (κ * T'.Agrad 0 (T'.manStart 1)) := by rfl
          have hOm_ms : T'.Om0 (T'.manStart 1) = 0 := by
            unfold TowerData.Om0
            have e2 : ∫ τ in (0 : ℝ)..T'.manStart 1, Real.sin (T'.ψ τ) =
                ∫ _ in (0 : ℝ)..T'.manStart 1, (0 : ℝ) := by
              refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
              rw [uIcc_of_le hms0.le] at hτ
              show Real.sin (T'.ψ τ) = 0
              rw [hψwin τ hτ.2, Real.sin_zero]
            rw [e2, intervalIntegral.integral_zero, mul_zero]
          rw [e, hinv, chain_drive_man_budget_aux_Agrad0, hOm_ms, sub_zero,
              mul_div_cancel₀ _ hσpos.ne']
        have hB : |T'.zOf 0 r 1| ≤ 3.3 := by
          rw [hOmΦ, abs_mul, abs_of_pos hσpos] at hOm
          nlinarith [hOm, hσpos, abs_nonneg (T'.zOf 0 r 1)]
        have hfl : T'.psi0 1 / Real.tan (T'.psi0 1) ≤ T'.childC 0 (T'.ofSlow 0 r) := by
          rw [hinv]
          exact base_drive_aux_floor T₀ T' hB₀ c t₁ hrun hB' hms hag x hxIcc hxI.1.le
            ⟨sv, ⟨hsv.le, hgt.le⟩, hcross⟩
        have hcp : T'.childC 0 (T'.ofSlow 0 r) ≤ 7 := by
          rw [hinv]
          exact (base_drive_aux_cap hW T₀ T' hB₀ c t₁ hrun hB' hms hag hov x hxIcc hxI.1.le).2
        obtain ⟨p', hp', hb'⟩ := dressed_post_slope (T'.psi0 1) σv c.D sv hψ₀pos hψ₀le
            ⟨hσ0, hσ1⟩ hD hZ
          (fun s' ↦ T'.childC 0 (T'.ofSlow 0 s')) r (T'.zOf 0 r 1) 3.3 hgt hrsvD hCd hB hfl hcp
        exact ⟨p', hp', hb'.trans (by norm_num)⟩
    obtain ⟨p', hp', hp'b⟩ := hp
    have hslowd : HasDerivAt (T'.slow 0) (T'.varpiS 0) x := by
      have h := ((hasDerivAt_id' x).sub_const (T'.manStart 1)).const_mul (T'.varpiS 0)
      simp only [mul_one] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ hslow_eq t)
    have hcomp : HasDerivAt (fun t ↦
        T'.psi0 1 * ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv
        (fun s' ↦ T'.childC 0 (T'.ofSlow 0 s')) (T'.slow 0 t)) (T'.psi0 1 *
          (p' * T'.varpiS 0)) x := by
      have := HasDerivAt.comp x (by rw [← hr]; exact hp') hslowd
      exact this.const_mul (T'.psi0 1)
    have hψd : HasDerivAt T'.ψ (T'.psi0 1 * (p' * T'.varpiS 0)) x := by
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with t ht
      have hst : T'.slow 0 t ∈ Icc 0 (T'.slow 0 t₁) :=
        ⟨mul_nonneg hϖ.le (by linarith [ht.1]),
          mul_le_mul_of_nonneg_left (by linarith [ht.2]) hϖ.le⟩
      have h := hctl (T'.slow 0 t) hst
      have hinvt : T'.ofSlow 0 (T'.slow 0 t) = t := by rw [hofSlow, hslow_eq]; field_simp; ring
      rw [hinvt] at h
      exact h
    rw [hψd.hasDerivWithinAt.derivWithin (hU x hxIcc), abs_mul, abs_mul,
        abs_of_pos hψ₀pos, abs_of_pos hϖ]
    calc T'.psi0 1 * (|p'| * T'.varpiS 0) = (T'.psi0 1 * T'.varpiS 0) * |p'| := by ring
      _ ≤ 0.0149 * 22.62 := mul_le_mul hψϖ hp'b (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hdense : Dense (({T'.ofSlow 0 sv, T'.ofSlow 0 (sv + c.D)} : Set ℝ)ᶜ) := by
    rw [show ({T'.ofSlow 0 sv, T'.ofSlow 0 (sv + c.D)} : Set ℝ)ᶜ =
        ({T'.ofSlow 0 sv}ᶜ : Set ℝ) ∩ {T'.ofSlow 0 (sv + c.D)}ᶜ by
      rw [Set.insert_eq, Set.compl_union]]
    exact (dense_compl_singleton _).inter_of_isOpen_left (dense_compl_singleton _)
        isOpen_compl_singleton
  have hcl : s ∈ closure E := by
    have h1 : Ioo (T'.manStart 1) t₁ ⊆ closure E := by
      rw [hE, Set.inter_comm]
      have := hdense.open_subset_closure_inter (t := Ioo (T'.manStart 1) t₁) isOpen_Ioo
      rwa [Set.inter_comm] at this
    have h2 : closure (Ioo (T'.manStart 1) t₁) ⊆ closure E := closure_minimal h1 isClosed_closure
    rw [closure_Ioo hmt.ne] at h2
    exact h2 ⟨hmss, hs.2⟩
  have hclsub : closure E ⊆ Icc 0 t₁ := by
    refine (closure_mono Set.inter_subset_left).trans ?_
    rw [closure_Ioo hmt.ne]
    exact Icc_subset_Icc hms0.le le_rfl
  exact le_on_closure (f := fun y ↦ |derivWithin T'.ψ (Icc 0 t₁) y|)
      (g := fun _ ↦ (1 / 2 : ℝ)) hbound
    ((continuous_abs.comp_continuousOn hgc).mono hclsub) continuousOn_const hcl

/-- On the base stage the stirrer angle after the manoeuvre start lies in `[0, 1.35 psi0 1]`,
turning at speed at most `1/2`. -/
theorem base_drive_aux_excursion {κ : ℝ} {Pr : Profiles} (hW : FlatWindowsUndressed)
    (T₀ T' : TowerData κ Pr) (hB₀ : T₀.BaseOK) (hψ₀ : T₀.ψ = fun _ ↦ 0)
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁)
    (hB' : T'.BaseOK)
    (hms : T₀.manStart 1 ≤ t₁) (hag : RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1))
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T' 0 sv → T'.slow 0 t₁ ≤ sv + c.D + 1 / 20) :
    ∀ s ∈ Icc 0 t₁, T'.manStart 1 ≤ s → 0 ≤ T'.ψ s ∧ T'.ψ s ≤ 1.35 * T'.psi0 1 ∧
    |deriv T'.ψ s| ≤ 1 / 2 := by
  intro s hs hmss
  refine (fun h12 : 0 ≤ T'.ψ s ∧ T'.ψ s ≤ 1.35 * T'.psi0 1 ↦
    ⟨h12.1, h12.2, base_drive_aux_rate hW T₀ T' hB₀ hψ₀ c t₁ hrun hB' hms hag hov s hs hmss⟩) ?_
  obtain ⟨sv, σv, hsv, hctl, hbef, hat, hσ⟩ := base_drive_aux_post T₀ T' hB₀ c t₁ hrun hB' hms hag
  obtain ⟨hψeq, hϖeq, -, -, -, -⟩ := base_drive_aux_scalars T' hB'
  have hψ₀pos : 0 < T'.psi0 1 := by rw [hψeq]; positivity
  have hψ₀le : T'.psi0 1 ≤ 1 / 100 := by rw [hψeq]; exact base_drive_aux_psi0_small
  have hϖ : 0 < T'.varpiS 0 := by rw [hϖeq]; positivity
  have hslow_eq : ∀ t, T'.slow 0 t = T'.varpiS 0 * (t - T'.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T'.ofSlow 0 s = T'.manStart 1 + s / T'.varpiS 0 := fun s ↦ rfl
  have hslow_le : T'.slow 0 s ≤ T'.slow 0 t₁ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hϖ.le
  have hS0 : 0 ≤ T'.slow 0 s := mul_nonneg hϖ.le (by linarith)
  have hinv : T'.ofSlow 0 (T'.slow 0 s) = s := by rw [hofSlow, hslow_eq]; field_simp; ring
  have hψs : T'.ψ s = T'.psi0 1 *
      ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
        T'.childC 0 (T'.ofSlow 0 s'))
        (T'.slow 0 s) := by
    grind
  rw [hψs]
  by_cases hle : T'.slow 0 s ≤ sv
  · have hfc : ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
        T'.childC 0 (T'.ofSlow 0 s'))
        (T'.slow 0 s) =
        flatControl (T'.slow 0 s) := by
          unfold ReducedSystem.flatRealizedControl; rw [ite_eq_left hle]
    rw [hfc]
    obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux (T'.slow 0 s)
    unfold flatControl
    exact ⟨mul_nonneg hψ₀pos.le h0, by nlinarith⟩
  push Not at hle
  have hsvlt : sv < T'.slow 0 t₁ := hle.trans_le hslow_le
  obtain ⟨h1, hcross, hCv, hΦ1, hΦ155⟩ := hat hsvlt.le
  have hcrossed : Evolution.Tower.Crossed T' 0 sv :=
    ⟨hsv, fun s' hs' ↦ hbef s' hs' (hs'.2.le.trans hsvlt.le), hcross⟩
  have hfloor : ∀ r ∈ Icc sv (T'.slow 0 s), T'.psi0 1 / Real.tan (T'.psi0 1) ≤
      T'.childC 0 (T'.ofSlow 0 r) := by
    intro r hr
    have hr0 : 0 ≤ r := hsv.le.trans hr.1
    have hu1 : T'.manStart 1 ≤ T'.ofSlow 0 r := by
      rw [hofSlow]; have := div_nonneg hr0 hϖ.le; linarith
    have hu2 : T'.ofSlow 0 r ≤ s := by
      rw [hofSlow]
      have h2 : r / T'.varpiS 0 ≤ s - T'.manStart 1 := by
        rw [div_le_iff₀ hϖ]; rw [hslow_eq] at hr; linarith [hr.2]
      linarith
    have hsl : T'.slow 0 (T'.ofSlow 0 r) = r := by rw [hslow_eq, hofSlow]; field_simp; ring
    have hms0 : 0 ≤ T'.manStart 1 := by
      rw [hB'.manStart1]; exact div_nonneg T'.base.firstFreeLength_pos.le (Real.sqrt_nonneg _)
    exact base_drive_aux_floor T₀ T' hB₀ c t₁ hrun hB' hms hag (T'.ofSlow 0 r)
      ⟨hms0.trans hu1, hu2.trans hs.2⟩ hu1 ⟨sv, ⟨hsv.le, by rw [hsl]; exact hr.1⟩, hcross⟩
  have hsvt : T'.ofSlow 0 sv ≤ t₁ := by
    rw [hofSlow]
    have h2 : sv / T'.varpiS 0 ≤ t₁ - T'.manStart 1 := by
      rw [div_le_iff₀ hϖ]; rw [hslow_eq] at hsvlt; linarith
    linarith
  obtain ⟨-, hσI, -, -, -, -, -⟩ :=
    base_sv_window hW T₀ T' hB₀ c t₁ hrun hB' hms hag hϖ hψ₀pos hψ₀le sv hcrossed hsvt
  have hσv : σv = coastSigma (T'.psi0 1) (T'.zOf 0 sv) := by rw [hσ hsvlt]; rfl
  have hσ0 : 0 ≤ σv := by rw [hσv]; linarith [hσI.1]
  have hσ1 : σv ≤ 1.4112 := by rw [hσv]; linarith [hσI.2]
  have hD : 0 < c.D ∧ c.D ≤ 1.60 := ⟨c.pos, by have := c.le; rwa [flatScheme.Dhi_eq] at this⟩
  set S : ℝ := T'.slow 0 s
  set Cext : ℝ → ℝ := fun r ↦
      if r ≤ S then T'.childC 0 (T'.ofSlow 0 r) else T'.psi0 1 / Real.tan (T'.psi0 1)
  have hCext_floor : ∀ r, sv ≤ r → T'.psi0 1 / Real.tan (T'.psi0 1) ≤ Cext r := by grind
  have hexc := excursion_le (T'.psi0 1) c.D sv σv hψ₀pos (hψ₀le.trans (by norm_num)) hD Cext
      ⟨hσ0, hσ1⟩ hCext_floor
  have hpC : ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv (fun s' ↦
      T'.childC 0 (T'.ofSlow 0 s')) S =
      ReducedSystem.flatRealizedControl (T'.psi0 1) σv c.D sv Cext S := by
    have hc : Cext S = T'.childC 0 (T'.ofSlow 0 S) := by grind
    unfold ReducedSystem.flatRealizedControl; rw [hc]
  rw [hpC]
  exact hexc S hS0

/-- A partial run of the base stage that has not overshot ends within slow time `4` of the manoeuvre
start. -/
private theorem base_drive_aux_horizon {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁)
    (hB' : T'.BaseOK)
    (hms : T₀.manStart 1 ≤ t₁) (hag : RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1))
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T' 0 sv → T'.slow 0 t₁ ≤ sv + c.D + 1 / 20) :
    t₁ ≤ T'.manStart 1 + 4 / T'.varpiS 0 := by
  obtain ⟨hκ, -, -, -, -⟩ := id hb
  obtain ⟨hψ₀', hϖ', -, -, hms'0, -⟩ := base_drive_aux_scalars T' hB'
  have hψ : 0 < T'.psi0 1 := by rw [hψ₀']; positivity
  have hψ' : T'.psi0 1 < Real.pi / 2 := by
    have h1 := base_drive_aux_psi0_small
    rw [hψ₀']; linarith [Real.pi_gt_three]
  have hϖ : 0 < T'.varpiS 0 := by rw [hϖ']; positivity
  have ht₀ : T₀.t 0 = 0 := hB₀.t_zero
  have hmsEq : T₀.manStart 1 = T'.manStart 1 := hag.2.2.2 (Or.inl le_rfl)
  have hms' : T'.manStart 1 ≤ t₁ := by rw [← hmsEq]; exact hms
  have hms_pos : 0 < T'.manStart 1 := by
    rw [hms'0]; exact div_pos T'.base.firstFreeLength_pos (Real.sqrt_pos.2 (by norm_num))
  have ht₁0 : 0 ≤ t₁ := hms_pos.le.trans hms'
  have hlevne : ∀ t' ∈ Icc (T₀.t 0) t₁, inner ℝ (perp (T'.xiN 1 t')) (T'.xiN 0 t') ≠ 0 :=
    fun t' ht' ↦ by
    rw [base_drive_level T₀ T' c (1 / 80) t₁ hrun hB' t' ht']; exact one_ne_zero
  have hcross := base_drive_aux_cross T₀ T' hB₀ c t₁ hrun hB' hms hag
  have hslow_eq : ∀ u, T'.slow 0 u = T'.varpiS 0 * (u - T'.manStart (0 + 1)) := fun u ↦ by rfl
  have hso : ∀ s, T'.slow 0 (T'.ofSlow 0 s) = s := fun s ↦ by
    rw [hslow_eq]; unfold TowerData.ofSlow; field_simp; ring
  have hofs_ge : ∀ s, 0 ≤ s → T'.manStart 1 ≤ T'.ofSlow 0 s := fun s hs ↦ by
    unfold TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖ.le)
  have hslow_mono : ∀ a b, a ≤ b → T'.slow 0 a ≤ T'.slow 0 b := fun a b hab ↦ by
    rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hofs_le : ∀ s, s ≤ T'.slow 0 t₁ → T'.ofSlow 0 s ≤ t₁ := fun s hs ↦ by
    have h1 : T'.ofSlow 0 s ≤ T'.ofSlow 0 (T'.slow 0 t₁) := by
      unfold TowerData.ofSlow; have := div_le_div_of_nonneg_right hs hϖ.le; linarith
    have h2 : T'.ofSlow 0 (T'.slow 0 t₁) = t₁ := by grind
    rw [h2] at h1; exact h1
  suffices hS : T'.slow 0 t₁ ≤ 4 by
    have ht : t₁ = T'.manStart 1 + T'.slow 0 t₁ / T'.varpiS 0 := by cas
    rw [ht]
    have := div_le_div_of_nonneg_right hS hϖ.le
    linarith
  rcases base_cross_dichotomy T₀ T' (1 / 80) c t₁ hrun (by rw [ht₀]) hψ hψ' hϖ t₁
      ⟨hms', le_rfl⟩ hlevne with
    hall | ⟨sv, hsv, hsvt⟩
  · have := hcross t₁ ⟨ht₁0, le_rfl⟩ hms' hall; linarith
  · have hD : c.D ≤ 1.60 := c.le
    have hov' := hov sv hsv
    have hsvS : sv ≤ T'.slow 0 t₁ := by have := hslow_mono _ _ hsvt; rwa [hso] at this
    have hsv21 : sv ≤ 2.1 := by
      by_contra h
      push Not at h
      have hm0 : (0 : ℝ) ≤ (sv + 2.1) / 2 := by linarith [hsv.1]
      have hmS : (sv + 2.1) / 2 ≤ T'.slow 0 t₁ := by linarith
      have hsm : T'.ofSlow 0 ((sv + 2.1) / 2) ∈ Icc 0 t₁ :=
        ⟨hms_pos.le.trans (hofs_ge _ hm0), hofs_le _ hmS⟩
      have h21 := hcross _ hsm (hofs_ge _ hm0) (fun s' hs' ↦ hsv.2.1 s' ⟨hs'.1, by grind⟩)
      rw [hso] at h21; linarith
    linarith

/-- Before its manoeuvre the base stage keeps the child tilt at `0`. -/
private theorem base_drive_aux_lowC_window {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (t₁ : ℝ) (hB' : T'.BaseOK)
    (hag : RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1))
    (hfw₀ : ∀ t' ∈ Icc 0 (T₀.manStart 1), (∀ x, T₀.X 1 t' x = x 0) ∧ T₀.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.xiN 1 t')) (T₀.xiN 0 t') = 1) :
    ∀ u ∈ Icc 0 t₁, u < T'.manStart 1 → T'.childC 0 u = 0 := by
  intro u hu hlt
  have hmsEq : T₀.manStart 1 = T'.manStart 1 := hag.2.2.2 (Or.inl le_rfl)
  have hum : u ≤ T₀.manStart 1 := by rw [hmsEq]; exact hlt.le
  obtain ⟨_, hC0, -⟩ := hfw₀ u ⟨hu.1, hum⟩
  have hψeq : T'.ψ u = T₀.ψ u := (hag.1 u hum).symm
  have htI0 : T₀.tIn 1 = 0 := by change T₀.t 0 = 0; exact hB₀.t_zero
  have hXeq : T'.X 1 u = T₀.X 1 u := by
    funext x
    exact ((hag.2.2.1 1 le_rfl le_rfl u ⟨by rw [htI0]; exact hu.1, hum⟩).1 x).symm
  have hxi1 : T'.xiN 1 u = T₀.xiN 1 u := by
    unfold TowerData.xiN; rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero, hXeq]
  have hxi0 : T'.xiN 0 u = T₀.xiN 0 u := by
    unfold TowerData.xiN; rw [ite_eq_left rfl, ite_eq_left rfl, hψeq]
  have hψ' := (base_drive_aux_scalars T' hB').1
  have hψT := (base_drive_aux_scalars T₀ hB₀).1
  unfold TowerData.childC at hC0 ⊢
  rw [hxi1, hxi0, hψ', ← hψT]; exact hC0

/-- The drive estimates `BaseDrive` along a partial run of the base stage, from the free window
through the crossing, the hump and the hold up to the horizon. -/
theorem base_drive {κ : ℝ} {Pr : Profiles} (hW : FlatWindowsUndressed) (T₀ T' : TowerData κ Pr)
    (hB₀ : T₀.BaseOK) (hψ₀ : T₀.ψ = fun _ ↦ 0)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (c : ControlMember flatScheme) (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁)
    (hB' : T'.BaseOK)
    (hms : T₀.manStart 1 ≤ t₁) (hag : RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1))
    (hfw₀ : ∀ t' ∈ Icc 0 (T₀.manStart 1), (∀ x, T₀.X 1 t' x = x 0) ∧ T₀.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.xiN 1 t')) (T₀.xiN 0 t') = 1)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T' 0 sv → T'.slow 0 t₁ ≤ sv + c.D + 1 / 20) :
    BaseDrive T₀ T' t₁ := by
  obtain ⟨hκ, hκ', Lfw, _, _⟩ := id hb
  have ht₀ : T₀.t 0 = 0 := hB₀.t_zero
  obtain ⟨hψ₀', _, hψS', _, _, _⟩ := base_drive_aux_scalars T' hB'
  have hψpos : 0 < T'.psi0 1 := by rw [hψ₀']; positivity
  have hψsmall : T'.psi0 1 ≤ 1 / 100 := by rw [hψ₀']; exact base_drive_aux_psi0_small
  have hψS : T'.psi0Sched 1 = T'.psi0 1 := by rw [hψS', hψ₀']
  have hlevel := base_drive_level T₀ T' c (1 / 80) t₁ hrun hB'
  obtain ⟨hwin, _⟩ := base_drive_window T₀ T' c (1 / 80) t₁ hrun hB'
  obtain ⟨_, -, -, _, _, -, -, -, -, hψC, hends, -⟩ := id hrun
  have hdiff : ∀ s ∈ Icc 0 t₁, DifferentiableAt ℝ T'.ψ s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, ← ht₀]; exact hends.1
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1]; exact hends.2.1
    exact (hψC.differentiableOn (by simp) s hs).differentiableAt (Icc_mem_nhds h0 h1)
  have hcross := base_drive_aux_cross T₀ T' hB₀ c t₁ hrun hB' hms hag
  have hfloor := base_drive_aux_floor T₀ T' hB₀ c t₁ hrun hB' hms hag
  have hcap := base_drive_aux_cap hW T₀ T' hB₀ c t₁ hrun hB' hms hag hov
  have hcoast := base_drive_aux_coast T₀ T' hB₀ c t₁ hrun hB' hms hag
  have hexc := base_drive_aux_excursion hW T₀ T' hB₀ hψ₀ c t₁ hrun hB' hms hag hov
  have hΩ := base_drive_aux_Om0 hW T₀ T' hB₀ hψ₀ c t₁ hrun hB' hms hag hov
  have hhor := base_drive_aux_horizon T₀ T' hB₀ hb c t₁ hrun hB' hms hag hov
  have hlow := base_drive_aux_lowC_window T₀ T' hB₀ t₁ hB' hag hfw₀
  have hCabs : ∀ s ∈ Icc 0 t₁, |T'.childC 0 s| ≤ 7 := by
    intro s hs
    rcases lt_or_ge s (T'.manStart 1) with hlt | hge
    · rw [hlow s hs hlt, abs_zero]; norm_num
    · obtain ⟨h1, h2⟩ := hcap s hs hge
      rw [abs_le]; constructor <;> linarith
  refine ⟨fun s hs ↦ ⟨⟨?_, hcross s hs, hfloor s hs, ?_, fun h ↦ (hcap s hs h).2, ?_, ?_, ?_, ?_⟩,
      ?_, ⟨hdiff s hs, ?_⟩, hΩ s hs, ?_⟩, hhor⟩
  · intro h; omega
  · rw [hlevel s (by rw [ht₀]; exact hs)]; exact one_pos
  · intro h; omega
  · intro u hu
    have hu' : u ∈ Icc 0 t₁ := ⟨by rw [← ht₀]; exact hu.1, hu.2.trans hs.2⟩
    refine ⟨fun hlt ↦ ?_, fun hge ↦ (hcap u hu' hge).1⟩
    have : TowerData.entryXOf 1 = 0 := by unfold TowerData.entryXOf; simp
    rw [this, zero_mul, neg_zero, hlow u hu' hlt]
  · intro u hu; exact hcoast u ⟨by rw [← ht₀]; exact hu.1, hu.2.trans hs.2⟩
  · intro u hu
    have hu' : u ∈ Icc 0 t₁ := ⟨by rw [← ht₀]; exact hu.1, hu.2.trans hs.2⟩
    rcases lt_or_ge u (T'.manStart 1) with hlt | hge
    · rw [(hwin u ⟨hu.1, le_min hu'.2 hlt.le⟩).2, abs_zero]; norm_num
    · exact (hexc u hu' hge).2.2
  · rw [hψS]
    rcases lt_or_ge s (T'.manStart 1) with hlt | hge
    · rw [(hwin s ⟨by rw [ht₀]; exact hs.1, le_min hs.2 hlt.le⟩).1, abs_zero]; positivity
    · obtain ⟨h1, h2, -⟩ := hexc s hs hge
      rw [abs_of_nonneg h1]; linarith
  · rcases lt_or_ge s (T'.manStart 1) with hlt | hge
    · rw [(hwin s ⟨by rw [ht₀]; exact hs.1, le_min hs.2 hlt.le⟩).2, abs_zero]; exact zero_le_one
    · linarith [(hexc s hs hge).2.2, abs_nonneg (deriv T'.ψ s)]
  · have hL := hlevel s (by rw [ht₀]; exact hs)
    have hn0 : ‖T'.xiN 0 s‖ = 1 := by
      unfold TowerData.xiN; rw [ite_eq_left rfl];
          exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
    have hC := hCabs s hs
    have hCform : T'.childC 0 s = T'.psi0 1 * inner ℝ (T'.xiN 1 s) (T'.xiN 0 s) := by
      unfold TowerData.childC; rw [hn0, inv_one, one_smul, hL, div_one]
    have hsq : ‖T'.xiN 1 s‖ ^ 2 = 1 + (T'.childC 0 s / T'.psi0 1) ^ 2 := by
      have h := base_drive_aux_norm_sq (T'.xiN 1 s) (T'.ψ s)
      have he : T'.xiN 0 s = frameE2 (T'.ψ s) := by unfold TowerData.xiN; rw [ite_eq_left rfl]
      rw [← he, hL] at h
      rw [h, hCform, mul_div_cancel_left₀ _ hψpos.ne']; ring
    constructor
    · have h1 : 1 ≤ ‖T'.xiN 1 s‖ := by
        have : 1 ≤ ‖T'.xiN 1 s‖ ^ 2 := by rw [hsq]; nlinarith
        nlinarith [norm_nonneg (T'.xiN 1 s)]
      refine le_trans ?_ h1
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
    · have hψ2 : T'.psi0 1 ^ 2 ≤ 1 := by nlinarith
      have hb : ‖T'.xiN 1 s‖ ^ 2 ≤ (8 / T'.psi0 1) ^ 2 := by
        rw [hsq, div_pow, div_pow]
        have hC2 : T'.childC 0 s ^ 2 ≤ 49 := by cega
        rw [show 1 + T'.childC 0 s ^ 2 / T'.psi0 1 ^ 2 =
            (T'.psi0 1 ^ 2 + T'.childC 0 s ^ 2) / T'.psi0 1 ^ 2 by
          field_simp, div_le_div_iff_of_pos_right (by positivity)]
        nlinarith
      have h8 : 0 ≤ 8 / T'.psi0 1 := by positivity
      nlinarith [norm_nonneg (T'.xiN 1 s), sq_nonneg (‖T'.xiN 1 s‖ - 8 / T'.psi0 1)]

/-- Coordinate formulas for inner products, perpendiculars, `Jop`, rank one maps and `frameE2`. -/
theorem base_slotbox_aux_coords :
    (∀ a b : R2, inner ℝ a b = a 0 * b 0 + a 1 * b 1) ∧
    (∀ v : R2, (perp v) 0 = -(v 1) ∧ (perp v) 1 = v 0) ∧
    (∀ v : R2, (Jop v) 0 = -(v 1) ∧ (Jop v) 1 = v 0) ∧
    (∀ v w x : R2, (ContinuousLinearMap.smulRight (innerSL ℝ v) w) x = (inner ℝ v x) • w) ∧
    (∀ ψ : ℝ, (frameE2 ψ) 0 = -Real.sin ψ ∧ (frameE2 ψ) 1 = Real.cos ψ) := by
  have hin : ∀ a b : R2, inner ℝ a b = a 0 * b 0 + a 1 * b 1 := fun a b ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Fin.sum_univ_two, dotProduct]; ring
  refine ⟨hin, fun v ↦ by constructor <;> simp [perp, e], fun v ↦ ?_, fun v w x ↦ ?_,
    fun ψ ↦ by constructor <;> simp [frameE2, e]⟩
  · rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]; constructor <;> simp [perp, e]
  · simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

end Tower
end BoussinesqBlowup
