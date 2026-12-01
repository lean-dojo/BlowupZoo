/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.Landing.PreCrossing
import BoussinesqBlowup.StageStep.NextStage.Statement.Landing
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.NextStage.RunDressed.Manoeuvre

/-!
# The parent lever and the sign of the landing function

On a dressed manoeuvre the parent tilt vanishes before the start and is at most `1.35 psi0 (k + 1)`
after it (`lever_exc_of_dressed_ring`), and the parent shear stays in its band
`0 ≤ Omega k ≤ 3 sigmaFlat k` (`lever_clock_of_dressed_ring`). With the landing windows the landing
function changes sign in `[1.47, 1.60]` (`theoremHR_landing_sign`), and the landed member satisfies
the window conditions (`theoremHR_landing_in_W`). The family dressing `RunDressedOn` and the
dressed manoeuvre are in `EulerBlowup.StageStep.NextStage.RunDressed.Manoeuvre`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- Before the manoeuvre start the parent tilt vanishes. -/
private theorem lever_tilt_crude_ring_aux_window (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (hts : ts ∈ Icc (T.pl.t k) t₁) (hlt : ts < T'.pl.manStart (k + 1)) :
    ∀ t' ∈ Icc (T.pl.t k) ts, T'.pl.tauTilt k t' = 0 := by
  have hrunS := Tower.isPartialRun_restrict_Icc K hK χ₀ hχ η T T' b k c t₁ hrun
      hSR.t_mono.monotoneOn hSR.t_zero ts hts
  have hregS : T'.RunRegular k ts := hreg.mono hts.2
  have hemp : ∀ t' : ℝ, t' ∈ Icc (T'.pl.manStart (k + 1)) ts → False := fun t' ht' ↦
    absurd (ht'.1.trans ht'.2) (not_le.2 hlt)
  obtain ⟨hwin, -, -, -⟩ :=
    lever_tilt_eq_excursionR K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T' ts hSR hrunS hregS
      ⟨fun _ ↦ T'.pl.ψ (T'.pl.manStart (k + 1)), rfl, fun t' ht' ↦ (hemp t' ht').elim,
        fun t' ht' ↦ (hemp t' ht').elim⟩
  intro t' ht'
  exact hwin t' ⟨ht'.1, le_min ht'.2 (ht'.2.trans hlt.le)⟩

/-- When `aPrevNext` is the manoeuvre amplitude `frakAman k`, the new steering angle is at most
`0.3182`. -/
private theorem lever_tilt_crude_ring_aux_psi0 (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ w : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hw : w ∈ Icc (T.pl.t k) t₁)
    (hA : Real.exp (-(1e-6 : ℝ)) ≤ T'.pl.Agrad k (T'.pl.manStart (k + 1)) / T'.pl.Aflat k)
    (haman : aPrevNext = T'.pl.frakAman k) :
    T'.pl.psi0 (k + 1) ≤ 0.3182 := by
  obtain ⟨hκ, _, -, -, -, -, -, -, -, hlay, -, -, _, -, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hSR := hD.state.1
  obtain ⟨-, -, hsteer, -, -, -, -, haPrev, -⟩ := id hrun
  obtain ⟨fA, ρ, hG, hfA, _, hθ⟩ :=
    TowerEstimates.TowerData.schedule_prefix T.pl k hSR.toStateCore
  obtain ⟨hA5, -, -, -, hsmall, hnn⟩ := Tower.Schedule.steer_small_facts_aux fA ρ hG
  have hθb : 0 ≤ T.pl.steerSched (k + 1) ∧ T.pl.steerSched (k + 1) ≤ 0.3182 := by
    rw [← hθ (k + 1) le_rfl]
    refine ⟨hnn (k + 1), ?_⟩
    by_cases h2 : k + 1 ≤ 2
    · unfold Tower.Schedule.steerR; rw [ite_eq_left h2]
      have hs2 : (1.41421 : ℝ) ≤ Real.sqrt 2 := by cega
      rw [div_le_iff₀ (by positivity)]; nlinarith
    · have := hsmall (k + 1 - 1) (by omega)
      rw [show k + 1 - 1 + 1 = k + 1 by omega] at this
      linarith
  have hA1 := hA
  rw [le_div_iff₀ (hlay k le_rfl).1] at hA1
  have hfr : T.pl.frakA k = κc * T'.pl.Aflat k := by rw [(hlay k le_rfl).2.1]; rfl
  have h5 : (1e5 : ℝ) ≤ T.pl.frakA k := by rw [← hfA k le_rfl]; exact hA5 k
  have he1 : (0.999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by cega
  have ham : 1 ≤ κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)) := by nlinarith
  have hpin : (T'.pl.P (k + 1)).aPrev = κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)) := by
    rw [haPrev, haman]; rfl
  have hψeq : T'.pl.psi0 (k + 1) =
      T.pl.steerSched (k + 1) * (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ^ (-(1 / 3 : ℝ)) := by
    change (T'.pl.P (k + 1)).steer * (T'.pl.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)) = _
    rw [hsteer, hpin]
  rw [hψeq]
  calc T.pl.steerSched (k + 1) * (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ^ (-(1 / 3 : ℝ))
      ≤ 0.3182 * 1 := mul_le_mul hθb.2 (Real.rpow_le_one_of_one_le_of_nonpos ham (by norm_num))
        (Real.rpow_nonneg (by linarith) _) (by norm_num)
    _ = 0.3182 := mul_one _

/-- Crude tilt bound: the parent tilt vanishes before the manoeuvre start and stays below `π / 2` in
absolute value after it. -/
theorem lever_tilt_crude_ring
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hcar : ∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hcond : Tower.StageCond T.pl T'.pl k ts)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k) :
    ∀ t' ∈ Icc (T.pl.t k) ts, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| < Real.pi / 2) := by
  obtain ⟨_, _, _, ht0D, _, htst, -, -, -, -, -, -, hψ0, -, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hSR := hD.state.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hman, -, -, -, -⟩ := id hrun
  rcases le_or_gt (T'.pl.manStart (k + 1)) ts with hms | hlt
  · have hSCm : Tower.StageCond T.pl T'.pl k (T'.pl.manStart (k + 1)) := by
      rcases eq_or_lt_of_le hms with h | h
      · rw [h]; exact hcond
      · exact (hcar _ ⟨ht0D.le, h⟩).1.1
    have hA := (hSCm.2.2.2.2.1 (T'.pl.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩).1
    have hψb := lever_tilt_crude_ring_aux_psi0 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
        Λnext aPrevNext
      c T' t₁ ts hD hrun hts hA (haman hms)
    have hψπ : T'.pl.psi0 (k + 1) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    obtain ⟨ψref, pe, C, SD, hinit, hder, hexcur, hCψ⟩ := hman (hms.trans htst)
    obtain ⟨sv, σv, -, -, -, -, hpe, -⟩ := hexcur
    have hslow : ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁, 0 ≤ T'.pl.slow k t' := fun t' ht' ↦ by
      unfold Tower.TowerData.slow
      exact mul_nonneg (mul_nonneg hψ0.le (Real.sqrt_nonneg _)) (sub_nonneg.2 ht'.1)
    have hbd : ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁, |T'.pl.ψ t' - ψref t'| < Real.pi / 2 :=
      fun t' ht' ↦ by
      rw [(hCψ t' ht').2, add_sub_cancel_left, hpe _ (hslow t' ht')]
      exact Tower.lever_tilt_eq_excursion_aux_pe_lt _ σv c.D sv C hψ0 hψπ _
    obtain ⟨hwin, -, -, hmanτ⟩ :=
      lever_tilt_eq_excursionR K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T' t₁ hSR hrun hreg
        ⟨ψref, hinit, hder, hbd⟩
    intro t' ht'
    refine ⟨fun h ↦ hwin t' ⟨ht'.1, le_min (ht'.2.trans htst) h⟩, fun h ↦ ?_⟩
    rw [hmanτ (hms.trans htst) ψref hinit hder t' ⟨h, ht'.2.trans htst⟩]
    exact hbd t' ⟨h, ht'.2.trans htst⟩
  · have hwin := lever_tilt_crude_ring_aux_window K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T'
        t₁ ts hSR hrun hreg hts hlt
    intro t' ht'
    exact ⟨fun _ ↦ hwin t' ht', fun h ↦ absurd (h.trans ht'.2) (not_le.2 hlt)⟩

/-- The parent tilt equals the steering excursion: zero before the start and in
`[0, 1.35 psi0 (k + 1)]` after it, with `1.35 psi0 (k + 1) < π / 2`. -/
private theorem lever_exc_of_dressed_ring_aux_ident (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ w : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (hw : w ∈ Icc (T.pl.t k) t₁)
    (hA : Real.exp (-(1e-6 : ℝ)) ≤ T'.pl.Agrad k (T'.pl.manStart (k + 1)) / T'.pl.Aflat k)
    (hms : T'.pl.manStart (k + 1) ≤ w) (haman : aPrevNext = T'.pl.frakAman k) (ψref pe : ℝ → ℝ)
    (hinit : ψref (T'.pl.manStart (k + 1)) = T'.pl.ψ (T'.pl.manStart (k + 1)))
    (hder : ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁,
      HasDerivWithinAt ψref (-(T'.StrueR k t')) (Icc (T'.pl.manStart (k + 1)) t₁) t')
    (hdec : ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) w, T'.pl.ψ t' = ψref t' + pe (T'.pl.slow k t'))
    (hpe : ∀ s ∈ Icc 0 (T'.pl.slow k w), 0 ≤ pe s ∧ pe s ≤ 1.35 * T'.pl.psi0 (k + 1)) :
    (∀ t' ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.tauTilt k t' = 0) ∧
    (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) w, 0 ≤ T'.pl.tauTilt k t' ∧ T'.pl.tauTilt k t' ≤
      1.35 * T'.pl.psi0 (k + 1)) ∧
    1.35 * T'.pl.psi0 (k + 1) < Real.pi / 2 := by
  obtain ⟨_, _, _, _, _, hwt1, -, -, -, _, -, -, hψ0, -, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hSR := hD.state.1
  have hψb := lever_tilt_crude_ring_aux_psi0 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext aPrevNext c T' t₁ w hD hrun hw hA haman
  have hψπ : 1.35 * T'.pl.psi0 (k + 1) < Real.pi / 2 := by nlinarith [Real.pi_gt_three]
  have hslow : ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) w, T'.pl.slow k t' ∈ Icc 0 (T'.pl.slow k w) :=
    fun t' ht' ↦ by
    unfold Tower.TowerData.slow
    have h0 : 0 ≤ T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) :=
      mul_nonneg hψ0.le (Real.sqrt_nonneg _)
    exact ⟨mul_nonneg h0 (sub_nonneg.2 ht'.1),
        mul_le_mul_of_nonneg_left (sub_le_sub_right ht'.2 _) h0⟩
  have hrunW := Tower.isPartialRun_restrict_Icc K hK χ₀ hχ η T T' b k c t₁ hrun
      hSR.t_mono.monotoneOn hSR.t_zero w hw
  have hregW : T'.RunRegular k w := hreg.mono hw.2
  have hder' : ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) w,
      HasDerivWithinAt ψref (-(T'.StrueR k t')) (Icc (T'.pl.manStart (k + 1)) w) t' := fun t' ht' ↦
    (hder t' ⟨ht'.1, ht'.2.trans hwt1⟩).mono (Icc_subset_Icc_right hwt1)
  have hbd : ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) w, |T'.pl.ψ t' - ψref t'| < Real.pi / 2 :=
    fun t' ht' ↦ by
    grind
  obtain ⟨hwin, -, -, hmanτ⟩ :=
    lever_tilt_eq_excursionR K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T' w hSR hrunW hregW
      ⟨ψref, hinit, hder', hbd⟩
  refine ⟨hwin, fun t' ht' ↦ ?_, hψπ⟩
  rw [hmanτ hms ψref hinit hder' t' ht', hdec t' ht', add_sub_cancel_left]
  exact hpe _ (hslow t' ht')

/-- On a dressed manoeuvre the parent tilt vanishes before the start and is at most
`1.35 psi0 (k + 1)` after it. -/
theorem lever_exc_of_dressed_ring
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ w : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (hw : w ∈ Icc (T.pl.t k) t₁)
    (hcar : ∀ s ∈ Ico (T.pl.t k) w, StageCarried Cn T T' k s)
    (hcond : Tower.StageCond T.pl T'.pl k w)
    (haman : T'.pl.manStart (k + 1) ≤ w → aPrevNext = T'.pl.frakAman k)
    (hdm : T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) :
    ∀ t' ∈ Icc (T.pl.t k) w, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| ≤ 1.35 * T'.pl.psi0 (k + 1)) := by
  obtain ⟨_, _, _, ht0D, _, _, -, -, -, _, -, -, _, -, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hSR := hD.state.1
  rcases le_or_gt (T'.pl.manStart (k + 1)) w with hms | hlt
  · obtain ⟨⟨ψref, pe, hinit, hder, hdec, hpe, -, -⟩, -⟩ := hdm hms
    have hSCm : Tower.StageCond T.pl T'.pl k (T'.pl.manStart (k + 1)) := by
      rcases eq_or_lt_of_le hms with h | h
      · rw [h]; exact hcond
      · exact (hcar _ ⟨ht0D.le, h⟩).1.1
    have hA := (hSCm.2.2.2.2.1 (T'.pl.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩).1
    obtain ⟨hwin, hman, -⟩ :=
      lever_exc_of_dressed_ring_aux_ident K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
          Λnext aPrevNext c T' t₁ w hD hrun hreg hw hA hms
      (haman hms) ψref pe hinit hder hdec hpe
    intro t' ht'
    refine ⟨fun h ↦ hwin t' ⟨ht'.1, le_min ht'.2 h⟩, fun h ↦ ?_⟩
    obtain ⟨h0, h1⟩ := hman t' ⟨h, ht'.2⟩
    rw [abs_of_nonneg h0]; exact h1
  · have hwin := lever_tilt_crude_ring_aux_window K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T'
        t₁ w hSR hrun hreg hw hlt
    intro t' ht'
    exact ⟨fun _ ↦ hwin t' ht', fun h ↦ absurd (h.trans ht'.2) (not_le.2 hlt)⟩

/-- The parent shear stays in its band: under the lever law and a dressed manoeuvre,
`0 ≤ Omega k ≤ 3 sigmaFlat k` on the step. -/
theorem lever_clock_of_dressed_ring
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ w : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (hw : w ∈ Icc (T.pl.t k) t₁)
    (hcar : ∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ w → aPrevNext = T'.pl.frakAman k)
    (hΩwin : ∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0)
    (hΩc : ContinuousOn (T'.pl.Omega k) (Icc (T.pl.t k) w))
    (hκC : ∀ u ∈ Icc (T.pl.t k) w, |(T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) - 1| ≤ 1e-6)
    (hlever : T'.pl.manStart (k + 1) ≤ w → ∀ u ∈ Ioo (T.pl.t k) w, HasDerivAt (T'.pl.Omega k)
      (κc * T'.pl.Agrad k u * Real.sin (T'.pl.tauTilt k u) *
        ((T'.nbg k u).kappaC u / (κc * T'.conjFactor k u))) u)
    (hdm : T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) :
    ∀ t' ∈ Icc (T.pl.t k) w, 0 ≤ T'.pl.Omega k t' ∧ T'.pl.Omega k t' ≤ 3.0 * T'.pl.sigmaFlat k := by
  obtain ⟨hκ, _, _, ht0D, _, _, -, -, -, hlay, -, -, hψ0, -, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hσk : 0 < T'.pl.sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ (hlay k le_rfl).1)
  have h30 : (3.0 : ℝ) = 3 := by norm_num
  intro t' ht'
  rcases le_or_gt t' (T'.pl.manStart (k + 1)) with hwin | hman
  · rw [hΩwin t' ⟨ht'.1, le_min ht'.2 hwin⟩, h30]
    exact ⟨le_rfl, by positivity⟩
  have hms : T'.pl.manStart (k + 1) ≤ w := hman.le.trans ht'.2
  obtain ⟨⟨ψref, pe, hinit, hder, hdec, hpe, -, hΩup⟩, -⟩ := hdm hms
  have hSCm : Tower.StageCond T.pl T'.pl k (T'.pl.manStart (k + 1)) := (hcar _ ⟨ht0D.le, hms⟩).1.1
  obtain ⟨hAlo, hAhi⟩ := hSCm.2.2.2.2.1 (T'.pl.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩
  constructor
  · obtain ⟨-, hτ, hψπ⟩ := lever_exc_of_dressed_ring_aux_ident K hK χ₀ hχ η NStar Cr Cd Cn Cε En
        Nrow Kc b T k βnext Λnext aPrevNext c T' t₁ w hD hrun hreg hw hAlo hms
      (haman hms) ψref pe hinit hder hdec hpe
    have hΩms : T'.pl.Omega k (T'.pl.manStart (k + 1)) = 0 := hΩwin _ ⟨ht0D.le, le_min hms le_rfl⟩
    have hlaw := hlever hms
    have hmono : MonotoneOn (T'.pl.Omega k) (Icc (T'.pl.manStart (k + 1)) w) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (hΩc.mono (Icc_subset_Icc_left ht0D.le)) ?_ ?_
      · rw [interior_Icc]; intro u hu
        exact (hlaw u ⟨ht0D.trans hu.1, hu.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro u hu
        rw [(hlaw u ⟨ht0D.trans hu.1, hu.2⟩).deriv]
        have hA0 : 0 ≤ T'.pl.Agrad k u := by unfold Tower.TowerData.Agrad; positivity
        obtain ⟨hτ0, hτ1⟩ := hτ u ⟨hu.1.le, hu.2.le⟩
        have hsin : 0 ≤ Real.sin (T'.pl.tauTilt k u) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hτ0 (by linarith [Real.pi_pos])
        have hr : 0 ≤ (T'.nbg k u).kappaC u / (κc * T'.conjFactor k u) := by
          have := (abs_le.1 (hκC u ⟨(ht0D.trans hu.1).le, hu.2.le⟩)).1; linarith
        exact mul_nonneg (mul_nonneg (mul_nonneg hκ.le hA0) hsin) hr
    have h := hmono ⟨le_rfl, hms⟩ ⟨hman.le, ht'.2⟩ hman.le
    rw [hΩms] at h; exact h
  · rw [div_le_iff₀ (hlay k le_rfl).1] at hAhi
    have hexp1 : Real.exp (0.123 / 2) ≤ 1.07 := by cega
    have hsq : Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ≤
        1.07 * T'.pl.sigmaFlat k := by
      calc Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ≤
            Real.sqrt (κc * (Real.exp 0.123 * T'.pl.Aflat k)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAhi hκ.le)
        _ = Real.exp (0.123 / 2) * T'.pl.sigmaFlat k := by
            unfold Tower.TowerData.sigmaFlat
            rw [show κc * (Real.exp 0.123 * T'.pl.Aflat k) =
                Real.exp (0.123 / 2) ^ 2 * (κc * T'.pl.Aflat k) by
              rw [sq, ← Real.exp_add]; ring_nf]
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
        _ ≤ 1.07 * T'.pl.sigmaFlat k := mul_le_mul_of_nonneg_right hexp1 hσk.le
    have h1 := hΩup t' ⟨hman.le, ht'.2⟩
    rw [h30]; nlinarith [hσk]

end Chain

section Main
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles}

/-- Dictionary between the flat manoeuvre and the run at its end: the coordinates `C`, `Θ`, `Φ` of
the manoeuvre at its last slow time are `childC`, the child growth and the normalised parent
shear. -/
private theorem theoremHR_landing_in_W_aux_dict {pde : PDEIface g κc Pr} {K' : KOp}
    (T S : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (β Λ a : ℝ) (hr : T.IsStageRun pde K' S k c β Λ a)
    {c₀ Θ₀ w : ℝ} {d : ReducedSystem.Dressing}
    (M : ReducedSystem.FlatManoeuvre (S.pl.psi0 (k + 1)) c₀ Θ₀ w d)
    (hMD : M.D = c.D)
    (htraj : ∀ s ∈ Icc 0 M.SD, M.traj s = S.pl.zOf k s) :
    0 < S.pl.varpiS k ∧ M.SD = S.pl.slow k (S.pl.t (k + 1)) ∧ S.pl.ofSlow k M.SD = S.pl.t (k + 1) ∧
      M.y (M.R.sv + M.D) = S.pl.zOf k M.SD ∧
      (S.pl.zOf k M.SD).V = S.pl.psi0 (k + 1) * S.pl.levelScale k *
        S.pl.whatD (k + 1) (S.pl.t (k + 1)) ∧
      (S.pl.zOf k M.SD).C = S.pl.childC k (S.pl.t (k + 1)) ∧
      (S.pl.zOf k M.SD).Θ = S.pl.growth (k + 1) (S.pl.t (k + 1)) ∧
      (S.pl.zOf k M.SD).Φ = (S.pl.Omega k (S.pl.t (k + 1)) - S.pl.Omega k (S.pl.manStart (k + 1))) /
        Real.sqrt (κc * S.pl.Agrad k (S.pl.manStart (k + 1))) := by
  obtain ⟨ψref, -, -, hexc⟩ := hr.manoeuvre
  obtain ⟨sv, σv, hsv, h1, h2, -, -, h5⟩ := hexc
  have hSDdef : M.SD = M.R.sv + M.D := rfl
  have hSDge : M.R.sv ≤ M.SD := by rw [hSDdef]; linarith [M.D_pos]
  have hxC : ∀ s ∈ Icc 0 M.R.sv, (M.R.x s).C = S.pl.childC k (S.pl.ofSlow k s) := by
    intro s hs
    have ht := htraj s ⟨hs.1, hs.2.trans hSDge⟩
    unfold ReducedSystem.FlatManoeuvre.traj at ht
    rw [ite_eq_left hs.2] at ht
    rw [ht]; rfl
  have hsv_eq : M.R.sv = sv := by
    rcases lt_trichotomy M.R.sv sv with hlt | heq | hgt
    · exfalso
      have hb := h1 M.R.sv ⟨M.R.sv_pos.le, hlt⟩
      have hc := M.R.crossing
      rw [hxC _ ⟨M.R.sv_pos.le, le_rfl⟩] at hc
      beta_reduce at hb
      linarith
    · exact heq
    · exfalso
      have hb := M.R.before sv ⟨hsv.le, hgt⟩
      rw [hxC sv ⟨hsv.le, hgt.le⟩] at hb
      have hc := h2
      beta_reduce at hc
      linarith
  have hSD : M.SD = S.pl.slow k (S.pl.t (k + 1)) := by rw [hSDdef, hsv_eq, hMD, h5]
  have hslow : ∀ t', S.pl.slow k t' = S.pl.varpiS k * (t' - S.pl.manStart (k + 1)) := by
    intro t'; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hϖ : 0 < S.pl.varpiS k := by
    have hpos : 0 < S.pl.slow k (S.pl.t (k + 1)) := by rw [h5]; linarith [c.pos]
    rw [hslow] at hpos
    have hdt : 0 < S.pl.t (k + 1) - S.pl.manStart (k + 1) := by linarith [hr.tD_gt.2]
    by_contra hle
    push Not at hle
    nlinarith
  have hof : S.pl.ofSlow k M.SD = S.pl.t (k + 1) := by
    rw [hSD, hslow]
    unfold Tower.TowerData.ofSlow
    have hne := hϖ.ne'
    field_simp
    ring
  have hy : M.y (M.R.sv + M.D) = S.pl.zOf k M.SD := by
    have ht := htraj M.SD ⟨M.R.sv_pos.le.trans hSDge, le_rfl⟩
    unfold ReducedSystem.FlatManoeuvre.traj at ht
    rw [ite_eq_right (by rw [hSDdef]; linarith [M.D_pos]), ite_eq_left (le_of_eq hSDdef)] at ht
    rw [← hSDdef]; exact ht
  refine ⟨hϖ, hSD, hof, hy, ?_, ?_, ?_, ?_⟩
  · change S.pl.zOf k M.SD 3 = _; simp [Tower.TowerData.zOf, hof]
  · change S.pl.zOf k M.SD 0 = _; simp [Tower.TowerData.zOf, hof]
  · change S.pl.zOf k M.SD 2 = _; simp [Tower.TowerData.zOf, hof]
  · change S.pl.zOf k M.SD 1 = _; simp [Tower.TowerData.zOf, hof]

/-- Sign of the landing function at one member: if every dressed manoeuvre of the member has
positive `Θ` and `ς V / Θ > 0` at the end, then `ς · landingFn D > 0`. -/
private theorem theoremHR_landing_sign_aux_member {pde : PDEIface g κc Pr} {K' : KOp}
    (T : TowerData g κc Pr) (k : ℕ) (β Λ a : ℝ)
    (run : Tower.ControlMember Tower.flatScheme → TowerData g κc Pr)
    (hrun : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → T.IsStageRun pde K' (run c) k c β Λ a)
    (hdress : RunDressedOn (if k = 1 then rbD2 else rsD2) k (fun c ↦ (run c).pl))
    (hlevel : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      0 < inner ℝ (perp ((run c).pl.xiN (k + 1) ((run c).pl.manStart (k + 1))))
      ((run c).pl.xiN k ((run c).pl.manStart (k + 1))))
    (c : Tower.ControlMember Tower.flatScheme) (hcD : c.D ≤ (if k = 1 then rbD2 else rsD2)) (ς : ℝ)
    (hcell : ∀ (c₀ Θ₀ w : ℝ) (d : ReducedSystem.Dressing),
      IsBoxPoint ((run c).pl.psi0 (k + 1)) c₀ Θ₀ w →
      d.IsC1 →
      (k = 1 → d.InRealizedBigBox) → (2 ≤ k → d.InRealizedSmallBox) →
      ∀ M : ReducedSystem.FlatManoeuvre ((run c).pl.psi0 (k + 1)) c₀ Θ₀ w d, M.D = c.D →
        0 < (M.y (M.R.sv + M.D)).Θ ∧ 0 < ς * ((M.y (M.R.sv + M.D)).V / (M.y (M.R.sv + M.D)).Θ)) :
    0 < ς * Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl) c.D := by
  unfold Tower.TowerData.landingFn
  rw [dite_eq_left ⟨c.lo, c.le⟩]
  obtain ⟨_, c₀, Θ₀, w, hbox, d, hd, hbig, hsmall, M, hMD, htraj⟩ := hdress c hcD
  have hr := hrun c hcD
  obtain ⟨hϖ, -, _, hy, hV, -⟩ := theoremHR_landing_in_W_aux_dict T (run c) k c β Λ a hr M hMD htraj
  have hψ := hbox.1.ψ₀_pos
  obtain ⟨hΘ, hς⟩ := hcell c₀ Θ₀ w d hbox hd hbig hsmall M hMD
  have hVς : 0 < ς * (M.y (M.R.sv + M.D)).V := by
    have : ς * (M.y (M.R.sv + M.D)).V = ς * ((M.y (M.R.sv + M.D)).V / (M.y (M.R.sv + M.D)).Θ) *
        (M.y (M.R.sv + M.D)).Θ := by
      grind
    rw [this]; exact mul_pos hς hΘ
  rw [hy, hV] at hVς
  have hlamne : (run c).pl.levelScale k ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul, mul_zero] at hVς; exact lt_irrefl 0 hVς
  have hlam := Tower.hii_of_W_aux_lambda (run c).pl k hϖ (hlevel c hcD) hlamne
  have hsc : 0 < (run c).pl.psi0 (k + 1) * (run c).pl.levelScale k := mul_pos hψ hlam
  have heq : ς * ((run c).pl.psi0 (k + 1) * (run c).pl.levelScale k * (run c).pl.whatD (k + 1)
      ((run c).pl.t (k + 1))) =
      ((run c).pl.psi0 (k + 1) * (run c).pl.levelScale k) *
        (ς * (run c).pl.whatD (k + 1) ((run c).pl.t (k + 1))) := by ring
  rw [heq] at hVς
  exact pos_of_mul_pos_right hVς hsc.le

/-- The landing function changes sign: there are `D₁, D₂ ∈ [1.47, 1.60]` with
`landingFn D₁ ≤ 0 ≤ landingFn D₂`, and `D₁` lies below the box bounds. -/
theorem theoremHR_landing_sign {pde : PDEIface g κc Pr} {K' : KOp} (hW : LandingWindowsW)
    (T : TowerData g κc Pr) (k : ℕ)
    (hk : 1 ≤ k) (β Λ a : ℝ) (run : Tower.ControlMember Tower.flatScheme → TowerData g κc Pr)
    (hrun : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → T.IsStageRun pde K' (run c) k c β Λ a)
    (hdress : RunDressedOn (if k = 1 then rbD2 else rsD2) k (fun c ↦ (run c).pl))
    (hlevel : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      0 < inner ℝ (perp ((run c).pl.xiN (k + 1) ((run c).pl.manStart (k + 1))))
      ((run c).pl.xiN k ((run c).pl.manStart (k + 1)))) :
    (∀ D ∈ Ico Tower.flatScheme.u0 (1.47 : ℝ), 0 <
      Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl) D) ∧
    (∃ D₁ ∈ Icc (1.47 : ℝ) 1.60, ∃ D₂ ∈ Icc (1.47 : ℝ) 1.60,
      Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl) D₁ ≤ 0 ∧
        0 ≤ Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl) D₂ ∧
        D₁ ≤ rbD2 ∧ (2 ≤ k → D₁ ≤ rsD2)) := by
  have hDhi : Tower.flatScheme.Dhi = 1.60 := Tower.flatScheme.Dhi_eq
  have hu0 : Tower.flatScheme.u0 = 0.2 := Tower.flatScheme.u0_eq
  refine ⟨?_, ?_⟩
  · intro D hD
    have hD1 : Tower.flatScheme.u0 ≤ D := hD.1
    have hD2 : D ≤ Tower.flatScheme.Dhi := by rw [hDhi]; linarith [hD.2]
    have hDpos : 0 < D := by rw [hu0] at hD1; linarith
    have hDtop : (⟨D, hD1, hD2⟩ : Tower.ControlMember Tower.flatScheme).D ≤
        (if k = 1 then rbD2 else rsD2) := by
      change D ≤ _
      split_ifs
      · unfold rbD2; norm_num; linarith [hD.2]
      · unfold rsD2; norm_num; linarith [hD.2]
    have h := theoremHR_landing_sign_aux_member T k β Λ a run hrun hdress hlevel
        ⟨D, hD1, hD2⟩ hDtop 1
      (fun c₀ Θ₀ w d hbox hd hbig hsmall M hMD ↦ by
        have hMD' : M.D = D := hMD
        rcases Nat.lt_or_ge k 2 with hk1 | hk2
        · have hk1' : k = 1 := by omega
          have hD2' : D ≤ rbD2 := by unfold rbD2; norm_num; linarith [hD.2]
          obtain ⟨hΘ, hpos, -⟩ := realized_firstRoot_exists_transfer_aux hW.dressedBig hbox hd
              (hbig hk1') M.R
            (D := M.D) ⟨by rw [hMD']; exact hDpos, by rw [hMD']; exact hD2'⟩ M.overTilt
          have hzlo : D ≤ rbZlo := by unfold rbZlo; norm_num; linarith [hD.2]
          refine ⟨hΘ _ ⟨by linarith [M.D_pos], le_rfl⟩, ?_⟩
          rw [one_mul]; exact hpos (by rw [hMD']; exact hzlo)
        · have hD2' : D ≤ rsD2 := by unfold rsD2; norm_num; linarith [hD.2]
          obtain ⟨hΘ, hpos, -⟩ := realized_firstRoot_exists_small_transfer_aux hW.dressedSmall hbox
              hd (hsmall hk2) M.R
            (D := M.D) ⟨by rw [hMD']; exact hDpos, by rw [hMD']; exact hD2'⟩ M.overTilt
          have hzlo : D ≤ rsZlo := by unfold rsZlo; norm_num; linarith [hD.2]
          refine ⟨hΘ _ ⟨by linarith [M.D_pos], le_rfl⟩, ?_⟩
          rw [one_mul]; exact hpos (by rw [hMD']; exact hzlo))
    rwa [one_mul] at h
  · rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · have hk1' : k = 1 := by omega
      have hhiI : rbZhi ∈ Icc (1.47 : ℝ) 1.60 := by unfold rbZhi; constructor <;> norm_num
      have hloI : rbZlo ∈ Icc (1.47 : ℝ) 1.60 := by unfold rbZlo; constructor <;> norm_num
      have hhi2 : rbZhi ≤ rbD2 := by unfold rbZhi rbD2; norm_num
      have hlo2 : rbZlo ≤ rbD2 := by unfold rbZlo rbD2; norm_num
      have hc₁ : Tower.flatScheme.u0 ≤ rbZhi ∧ rbZhi ≤ Tower.flatScheme.Dhi := by
        rw [hu0, hDhi]; exact ⟨by linarith [hhiI.1], hhiI.2⟩
      have hc₂ : Tower.flatScheme.u0 ≤ rbZlo ∧ rbZlo ≤ Tower.flatScheme.Dhi := by
        rw [hu0, hDhi]; exact ⟨by linarith [hloI.1], hloI.2⟩
      have hc₁D : (⟨rbZhi, hc₁.1, hc₁.2⟩ : Tower.ControlMember Tower.flatScheme).D ≤
          (if k = 1 then rbD2 else rsD2) := by
        rw [ite_eq_left hk1']; exact hhi2
      have hc₂D : (⟨rbZlo, hc₂.1, hc₂.2⟩ : Tower.ControlMember Tower.flatScheme).D ≤
          (if k = 1 then rbD2 else rsD2) := by
        rw [ite_eq_left hk1']; exact hlo2
      refine ⟨rbZhi, hhiI, rbZlo, hloI, ?_, ?_, hhi2, fun h2 ↦ by omega⟩
      · have h := theoremHR_landing_sign_aux_member T k β Λ a run hrun hdress hlevel
            ⟨rbZhi, hc₁.1, hc₁.2⟩ hc₁D (-1)
          (fun c₀ Θ₀ w d hbox hd hbig _ M hMD ↦ by
            have hMpos : 0 < M.D := M.D_pos
            obtain ⟨hΘ, -, hneg⟩ := realized_firstRoot_exists_transfer_aux hW.dressedBig hbox hd
                (hbig hk1') M.R
              (D := M.D) ⟨hMpos, by rw [hMD]; exact hhi2⟩ M.overTilt
            have hx := hneg hMD
            exact ⟨hΘ _ ⟨by linarith, le_rfl⟩, by linarith⟩)
        simp only [neg_mul, one_mul, Left.neg_pos_iff] at h
        exact h.le
      · have h := theoremHR_landing_sign_aux_member T k β Λ a run hrun hdress hlevel
            ⟨rbZlo, hc₂.1, hc₂.2⟩ hc₂D 1
          (fun c₀ Θ₀ w d hbox hd hbig _ M hMD ↦ by
            have hMpos : 0 < M.D := M.D_pos
            obtain ⟨hΘ, hpos, -⟩ := realized_firstRoot_exists_transfer_aux hW.dressedBig hbox hd
                (hbig hk1') M.R
              (D := M.D) ⟨hMpos, by rw [hMD]; exact hlo2⟩ M.overTilt
            have hx := hpos hMD.le
            exact ⟨hΘ _ ⟨by linarith, le_rfl⟩, by linarith⟩)
        rw [one_mul] at h
        exact h.le
    · have hhiI : rsZhi ∈ Icc (1.47 : ℝ) 1.60 := by unfold rsZhi; constructor <;> norm_num
      have hloI : rsZlo ∈ Icc (1.47 : ℝ) 1.60 := by unfold rsZlo; constructor <;> norm_num
      have hhi2 : rsZhi ≤ rsD2 := by unfold rsZhi rsD2; norm_num
      have hlo2 : rsZlo ≤ rsD2 := by unfold rsZlo rsD2; norm_num
      have hc₁ : Tower.flatScheme.u0 ≤ rsZhi ∧ rsZhi ≤ Tower.flatScheme.Dhi := by
        rw [hu0, hDhi]; exact ⟨by linarith [hhiI.1], hhiI.2⟩
      have hc₂ : Tower.flatScheme.u0 ≤ rsZlo ∧ rsZlo ≤ Tower.flatScheme.Dhi := by
        rw [hu0, hDhi]; exact ⟨by linarith [hloI.1], hloI.2⟩
      have hk1' : ¬ k = 1 := by omega
      have hc₁D : (⟨rsZhi, hc₁.1, hc₁.2⟩ : Tower.ControlMember Tower.flatScheme).D ≤
          (if k = 1 then rbD2 else rsD2) := by
        rw [ite_eq_right hk1']; exact hhi2
      have hc₂D : (⟨rsZlo, hc₂.1, hc₂.2⟩ : Tower.ControlMember Tower.flatScheme).D ≤
          (if k = 1 then rbD2 else rsD2) := by
        rw [ite_eq_right hk1']; exact hlo2
      have hhib : rsZhi ≤ rbD2 := by unfold rsZhi rbD2; norm_num
      refine ⟨rsZhi, hhiI, rsZlo, hloI, ?_, ?_, hhib, fun _ ↦ hhi2⟩
      · have h := theoremHR_landing_sign_aux_member T k β Λ a run hrun hdress hlevel
            ⟨rsZhi, hc₁.1, hc₁.2⟩ hc₁D (-1)
          (fun c₀ Θ₀ w d hbox hd _ hsmall M hMD ↦ by
            have hMpos : 0 < M.D := M.D_pos
            obtain ⟨hΘ, -, hneg, -⟩ :=
              realized_firstRoot_exists_small_transfer_aux hW.dressedSmall hbox hd (hsmall hk2) M.R
              (D := M.D) ⟨hMpos, by rw [hMD]; exact hhi2⟩ M.overTilt
            have hx := hneg hMD
            exact ⟨hΘ _ ⟨by linarith, le_rfl⟩, by linarith⟩)
        simp only [neg_mul, one_mul, Left.neg_pos_iff] at h
        exact h.le
      · have h := theoremHR_landing_sign_aux_member T k β Λ a run hrun hdress hlevel
            ⟨rsZlo, hc₂.1, hc₂.2⟩ hc₂D 1
          (fun c₀ Θ₀ w d hbox hd _ hsmall M hMD ↦ by
            have hMpos : 0 < M.D := M.D_pos
            obtain ⟨hΘ, hpos, -, -⟩ :=
              realized_firstRoot_exists_small_transfer_aux hW.dressedSmall hbox hd (hsmall hk2) M.R
              (D := M.D) ⟨hMpos, by rw [hMD]; exact hlo2⟩ M.overTilt
            have hx := hpos hMD.le
            exact ⟨hΘ _ ⟨by linarith, le_rfl⟩, by linarith⟩)
        rw [one_mul] at h
        exact h.le

/-- The landed member satisfies the window conditions: at `t (k + 1)` its `whatD` vanishes, the
parent clock lies in `[2.12, 2.42]`, the angle gap in `[0.175, 0.311] psi0`,
`psi0 ‖xiN‖ ∈ [3.2, 5.7]`, the slow time is at most `3.8`, and the control has `D ≤ 1.556`. -/
theorem theoremHR_landing_in_W {pde : PDEIface g κc Pr} {K' : KOp} (hW : LandingWindowsW)
    (T : TowerData g κc Pr) (k : ℕ)
    (hk : 1 ≤ k) (Cn Cr Cε En : ℝ → ℝ) (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    (βnext Λnext aPrevNext : ℝ)
    (run : Tower.ControlMember Tower.flatScheme → TowerData g κc Pr)
    (hrun : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      T.IsStageRun pde K' (run c) k c βnext Λnext aPrevNext)
      (hdress : RunDressedOn (if k = 1 then rbD2 else rsD2) k (fun c ↦ (run c).pl))
    (cstar : Tower.ControlMember Tower.flatScheme)
    (hcstarD : cstar.D ≤ (if k = 1 then rbD2 else rsD2))
    (hzero : Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl) cstar.D = 0)
    (hfirst : ∀ D, Tower.flatScheme.u0 ≤ D → D < cstar.D →
      0 < Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl) D)
    (hwin : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)),
      StageRecords pde Cr Cε En T (run c) k s)
    (hman : |(run cstar).pl.Agrad k ((run cstar).pl.t (k + 1)) / (run cstar).pl.Agrad k
      ((run cstar).pl.manStart (k + 1)) - 1| ≤ 0.0014 ∧
      (run cstar).pl.khat k ((run cstar).pl.t (k + 1)) ∈ Icc (0.991 : ℝ) 1.002 ∧
      (run cstar).pl.Omega k ((run cstar).pl.manStart (k + 1)) = 0)
    (htauland : (run cstar).pl.tauTilt k ((run cstar).pl.t (k + 1)) =
      Real.arctan ((run cstar).pl.psi0 (k + 1) / (run cstar).pl.childC k
        ((run cstar).pl.t (k + 1)))) :
    (run cstar).pl.whatD (k + 1) ((run cstar).pl.t (k + 1)) = 0 ∧
    (run cstar).pl.clock k ((run cstar).pl.t (k + 1)) ∈ Icc (2.12 : ℝ) 2.42 ∧
    (run cstar).pl.delta k ((run cstar).pl.t (k + 1)) ∈
      Icc (0.175 * (run cstar).pl.psi0 (k + 1)) (0.311 * (run cstar).pl.psi0 (k + 1)) ∧
    (run cstar).pl.psi0 (k + 1) * ‖(run cstar).pl.xiN (k + 1) ((run cstar).pl.t (k + 1))‖ ∈
      Icc (3.2 : ℝ) 5.7 ∧
    (run cstar).pl.slow k ((run cstar).pl.t (k + 1)) ≤ 3.8 ∧
    (run cstar).pl.t (k + 1) - T.pl.t k ≤ T.pl.varsigma k ∧
    ((run cstar).pl.xiN (k + 1) ((run cstar).pl.t (k + 1)) =
      ((run cstar).pl.xiN (k + 1) ((run cstar).pl.t (k + 1)) 1) • e 1 ∧
      0 < (run cstar).pl.xiN (k + 1) ((run cstar).pl.t (k + 1)) 1) ∧
    cstar.D ≤ 1.556 ∧
    (run cstar).pl.psi0 (k + 1) * ‖(run cstar).pl.xiN (k + 1) ((run cstar).pl.t (k + 1))‖ ≤ 4.2 ∧
    (2 ≤ k → cstar.D ≤ rsD2) := by
  obtain ⟨hψle, c₀, Θ₀, w, hbox, d, hd, hbig, hsmall, M, hMD, htraj⟩ := hdress cstar hcstarD
  have hr := hrun cstar hcstarD
  obtain ⟨hϖ, hSD, _, hy, hV, hCc, _, hΦc⟩ :=
    theoremHR_landing_in_W_aux_dict T (run cstar) k cstar βnext Λnext aPrevNext hr M hMD htraj
  have hψ : 0 < (run cstar).pl.psi0 (k + 1) := hbox.1.ψ₀_pos
  obtain ⟨zlo, zhi, hz⟩ : ∃ zlo zhi : ℝ, zlo = (if k = 1 then rbZlo else rsZlo) ∧
      zhi = (if k = 1 then rbZhi else rsZhi) := ⟨_, _, rfl, rfl⟩
  obtain ⟨n147, nlt, n156, hposD, hnegD, hwinD⟩ :=
    Tower.theoremH_landing_in_W_aux_cert hW k hk hbox hd hbig hsmall
    M.R (D := M.D) (y := M.y) M.overTilt zlo zhi hz
  have hW0 : (run cstar).pl.whatD (k + 1) ((run cstar).pl.t (k + 1)) = 0 := by
    have h := hzero
    unfold Tower.TowerData.landingFn at h
    rw [dite_eq_left ⟨cstar.lo, cstar.le⟩] at h
    exact h
  have hV0 : (M.y (M.R.sv + M.D)).V = 0 := by rw [hy, hV, hW0, mul_zero]
  have hlo : zlo < cstar.D := by
    by_contra h
    push Not at h
    have := (hposD M.D_pos (by rw [hMD]; exact h)).1
    rw [hV0, zero_div] at this
    exact lt_irrefl 0 this
  have hhi : cstar.D < zhi := by
    by_contra h
    push Not at h
    rcases h.eq_or_lt with heq | hlt'
    · have := (hnegD (by rw [hMD, heq])).1
      rw [hV0, zero_div] at this
      exact lt_irrefl 0 this
    · have hz1 : Tower.flatScheme.u0 ≤ zhi := by rw [Tower.flatScheme.u0_eq]; linarith
      have hz2 : zhi ≤ Tower.flatScheme.Dhi := by rw [Tower.flatScheme.Dhi_eq]; linarith
      have hpos := hfirst zhi hz1 hlt'
      unfold Tower.TowerData.landingFn at hpos
      rw [dite_eq_left ⟨hz1, hz2⟩] at hpos
      generalize hc' : (⟨zhi, hz1, hz2⟩ : Tower.ControlMember Tower.flatScheme) = c' at hpos
      have hc'D : c'.D = zhi := by rw [← hc']
      have hc'top : c'.D ≤ (if k = 1 then rbD2 else rsD2) := by linarith
      obtain ⟨-, c₀', Θ₀', w', hbox', d', hd', hbig', hsmall', M', hMD', htraj'⟩ :=
        hdress c' hc'top
      obtain ⟨hϖ', -, -, hy', hV', -, -, -⟩ :=
        theoremHR_landing_in_W_aux_dict T (run c') k c' βnext Λnext aPrevNext
          (hrun c' hc'top) M' hMD' htraj'
      obtain ⟨-, -, -, -, hneg', -⟩ :=
        Tower.theoremH_landing_in_W_aux_cert hW k hk hbox' hd' hbig' hsmall'
        M'.R (D := M'.D) (y := M'.y) M'.overTilt zlo zhi hz
      obtain ⟨hr', hΘ'⟩ := hneg' (by rw [hMD', hc'D])
      have hVneg : (M'.y (M'.R.sv + M'.D)).V < 0 := by
        have e : (M'.y (M'.R.sv + M'.D)).V =
            (M'.y (M'.R.sv + M'.D)).V / (M'.y (M'.R.sv + M'.D)).Θ * (M'.y (M'.R.sv + M'.D)).Θ := by
              field_simp
        rw [e]; exact mul_neg_of_neg_of_pos hr' hΘ'
      rw [hy', hV'] at hVneg
      have hkhat' := (((hwin c' hc'top ((run c').pl.manStart (k + 1))
        ⟨(hrun c' hc'top).tD_gt.1.le, (hrun c' hc'top).tD_gt.2.le⟩).2.1).2.2.2.1)
      have hlamne' : (run c').pl.levelScale k ≠ 0 := by grind
      have hlam' := Tower.hii_of_W_aux_lambda (run c').pl k hϖ' hkhat' hlamne'
      have : 0 < (run c').pl.psi0 (k + 1) * (run c').pl.levelScale k * (run c').pl.whatD (k + 1)
          ((run c').pl.t (k + 1)) :=
        mul_pos (mul_pos hbox'.1.ψ₀_pos hlam') hpos
      linarith
  have hDz : M.D ∈ Icc zlo zhi := ⟨by rw [hMD]; exact hlo.le, by rw [hMD]; exact hhi.le⟩
  obtain ⟨_, hΦw, hCw, hAw, hSDw⟩ := hwinD hDz
  rw [hy, hCc] at hCw hAw
  rw [hy, hΦc] at hΦw
  obtain ⟨hAratio, hkhat, hΩ0⟩ := hman
  have hkpos : 0 < (run cstar).pl.khat k ((run cstar).pl.t (k + 1)) := by linarith [hkhat.1]
  have hCpos : 0 < (run cstar).pl.childC k ((run cstar).pl.t (k + 1)) := by linarith [hCw.1]
  have hdelta := Tower.theoremH_landing_in_W_aux_delta (run cstar).pl k _ hψ hkpos hCpos
  have hσms : 0 < Real.sqrt (κc * (run cstar).pl.Agrad k ((run cstar).pl.manStart (k + 1))) := by
    have h := hϖ
    unfold Tower.TowerData.varpiS at h
    rcases (Real.sqrt_nonneg (κc * (run cstar).pl.Agrad k
        ((run cstar).pl.manStart (k + 1)))).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h; exact absurd h (lt_irrefl 0)
    · exact h0
  have ha : 0 < κc * (run cstar).pl.Agrad k ((run cstar).pl.manStart (k + 1)) :=
    Real.sqrt_pos.1 hσms
  have hq2 : Real.sqrt ((run cstar).pl.childC k ((run cstar).pl.t (k + 1)) ^ 2 +
      (run cstar).pl.psi0 (k + 1) ^ 2) ≤
      (run cstar).pl.childC k ((run cstar).pl.t (k + 1)) + (run cstar).pl.psi0 (k + 1) :=
    calc _ ≤
          Real.sqrt (((run cstar).pl.childC k ((run cstar).pl.t (k + 1)) +
            (run cstar).pl.psi0 (k + 1)) ^ 2) :=
          Real.sqrt_le_sqrt (by
            have h2 : 0 ≤ 2 * ((run cstar).pl.childC k ((run cstar).pl.t (k + 1)) *
                (run cstar).pl.psi0 (k + 1)) := by positivity
            linarith [show ((run cstar).pl.childC k ((run cstar).pl.t (k + 1)) +
                (run cstar).pl.psi0 (k + 1)) ^ 2 =
              (run cstar).pl.childC k ((run cstar).pl.t (k + 1)) ^ 2 +
                (run cstar).pl.psi0 (k + 1) ^ 2 +
              2 * ((run cstar).pl.childC k ((run cstar).pl.t (k + 1)) *
                (run cstar).pl.psi0 (k + 1)) by ring])
      _ = _ := Real.sqrt_sq (by linarith)
  have hstretch_le : (run cstar).pl.psi0 (k + 1) * ‖(run cstar).pl.xiN (k + 1)
      ((run cstar).pl.t (k + 1))‖ ≤ 4.2 := by
    rw [Tower.theoremH_landing_in_W_aux_stretch (run cstar).pl k _ hψ hkpos]
    calc _ ≤ 1.002 * ((run cstar).pl.childC k ((run cstar).pl.t (k + 1)) +
          (run cstar).pl.psi0 (k + 1)) :=
          mul_le_mul hkhat.2 hq2 (Real.sqrt_nonneg _) (by norm_num)
      _ ≤ 4.2 := by linarith only [hCw.2, hψle]
  have hDsmall : 2 ≤ k → cstar.D ≤ rsD2 := fun hk2 ↦ by grind
  refine ⟨hW0, ?_, ?_, ?_, ?_, ?_, ?_, by linarith [hhi, n156], hstretch_le, hDsmall⟩
  · have hA0 : (run cstar).pl.Agrad k ((run cstar).pl.manStart (k + 1)) ≠ 0 := by grind
    rw [hΩ0, sub_zero] at hΦw
    obtain ⟨hr0, hr1⟩ := abs_le.1 hAratio
    have hq : 0 < Real.sqrt ((run cstar).pl.Agrad k ((run cstar).pl.t (k + 1)) /
        (run cstar).pl.Agrad k ((run cstar).pl.manStart (k + 1))) :=
      Real.sqrt_pos.2 (by linarith)
    have hs1 : Real.sqrt ((run cstar).pl.Agrad k ((run cstar).pl.t (k + 1)) / (run cstar).pl.Agrad k
        ((run cstar).pl.manStart (k + 1))) ≤ 1.001 :=
      calc _ ≤ Real.sqrt (1.001 ^ 2) := Real.sqrt_le_sqrt (by norm_num; linarith)
        _ = 1.001 := Real.sqrt_sq (by norm_num)
    have hs0 : 0.999 ≤ Real.sqrt ((run cstar).pl.Agrad k ((run cstar).pl.t (k + 1)) /
        (run cstar).pl.Agrad k ((run cstar).pl.manStart (k + 1))) :=
      calc (0.999 : ℝ) = Real.sqrt (0.999 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by norm_num; linarith)
    have hA1 : κc * (run cstar).pl.Agrad k ((run cstar).pl.t (k + 1)) =
        (κc * (run cstar).pl.Agrad k ((run cstar).pl.manStart (k + 1))) *
        ((run cstar).pl.Agrad k ((run cstar).pl.t (k + 1)) / (run cstar).pl.Agrad k
          ((run cstar).pl.manStart (k + 1))) := by
      grind
    have e : (run cstar).pl.clock k ((run cstar).pl.t (k + 1)) =
        (run cstar).pl.Omega k ((run cstar).pl.t (k + 1)) /
          Real.sqrt (κc * (run cstar).pl.Agrad k ((run cstar).pl.manStart (k + 1))) /
          Real.sqrt ((run cstar).pl.Agrad k ((run cstar).pl.t (k + 1)) / (run cstar).pl.Agrad k
            ((run cstar).pl.manStart (k + 1))) := by
      unfold Tower.TowerData.clock Tower.TowerData.sigmaS2
      rw [hA1, Real.sqrt_mul ha.le]
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ hq]
      have := mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 2.12)
      linarith [hΦw.1]
    · rw [div_le_iff₀ hq]
      have := mul_le_mul_of_nonneg_left hs0 (by norm_num : (0 : ℝ) ≤ 2.42)
      linarith [hΦw.2]
  · rw [hdelta]
    constructor
    · have := hAw.1; rw [le_div_iff₀ hψ] at this; linarith
    · have := hAw.2; rw [div_le_iff₀ hψ] at this; linarith
  · rw [Tower.theoremH_landing_in_W_aux_stretch (run cstar).pl k _ hψ hkpos]
    have hq1 : (run cstar).pl.childC k ((run cstar).pl.t (k + 1)) ≤
        Real.sqrt ((run cstar).pl.childC k ((run cstar).pl.t (k + 1)) ^ 2 +
          (run cstar).pl.psi0 (k + 1) ^ 2) :=
      calc (run cstar).pl.childC k ((run cstar).pl.t (k + 1)) =
            Real.sqrt ((run cstar).pl.childC k ((run cstar).pl.t (k + 1)) ^ 2) :=
            (Real.sqrt_sq hCpos.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg ((run cstar).pl.psi0 (k + 1))])
    have hq2 : Real.sqrt ((run cstar).pl.childC k ((run cstar).pl.t (k + 1)) ^ 2 +
        (run cstar).pl.psi0 (k + 1) ^ 2) ≤
        (run cstar).pl.childC k ((run cstar).pl.t (k + 1)) + (run cstar).pl.psi0 (k + 1) :=
      calc _ ≤
            Real.sqrt (((run cstar).pl.childC k ((run cstar).pl.t (k + 1)) +
              (run cstar).pl.psi0 (k + 1)) ^ 2) :=
            Real.sqrt_le_sqrt (by
              have h2 : 0 ≤ 2 * ((run cstar).pl.childC k ((run cstar).pl.t (k + 1)) *
                  (run cstar).pl.psi0 (k + 1)) := by positivity
              linarith [show ((run cstar).pl.childC k ((run cstar).pl.t (k + 1)) +
                  (run cstar).pl.psi0 (k + 1)) ^ 2 =
                (run cstar).pl.childC k ((run cstar).pl.t (k + 1)) ^ 2 +
                  (run cstar).pl.psi0 (k + 1) ^ 2 +
                2 * ((run cstar).pl.childC k ((run cstar).pl.t (k + 1)) *
                  (run cstar).pl.psi0 (k + 1)) by ring])
        _ = _ := Real.sqrt_sq (by linarith)
    constructor
    · calc (3.2 : ℝ) ≤ 0.991 * 3.90 := by norm_num
        _ ≤ _ := mul_le_mul hkhat.1 (by linarith [hCw.1]) (by norm_num) (by linarith [hkhat.1])
    · calc _ ≤ 1.002 * ((run cstar).pl.childC k ((run cstar).pl.t (k + 1)) +
            (run cstar).pl.psi0 (k + 1)) :=
            mul_le_mul hkhat.2 hq2 (Real.sqrt_nonneg _) (by norm_num)
        _ ≤ 5.7 := by linarith only [hCw.2, hψle]
  · rw [← hSD]
    change M.R.sv + M.D ≤ 3.8
    linarith
  · have hms_le : (run cstar).pl.manStart (k + 1) ≤ T.pl.t k + 1.09 / T.pl.sigmaFlat (k - 1) := by
      by_contra h
      push Not at h
      have hnn : 0 ≤ 1.09 / T.pl.sigmaFlat (k - 1) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
      obtain ⟨s, hs⟩ : ∃ s, s =
          (T.pl.t k + 1.09 / T.pl.sigmaFlat (k - 1) + (run cstar).pl.manStart (k + 1)) / 2 :=
        ⟨_, rfl⟩
      have hs1 : T.pl.t k ≤ s := by rw [hs]; linarith
      have hs2 : s < (run cstar).pl.manStart (k + 1) := by rw [hs]; linarith
      have hs3 : s ≤ (run cstar).pl.t (k + 1) := by linarith [hr.tD_gt.2]
      have hd := ((hwin cstar hcstarD s ⟨hs1, hs3⟩).2.1).1 hk hs2
      rw [hs] at hd
      linarith
    have hF1 : 0 < T.pl.frakA (k - 1) := by
      unfold Tower.TowerData.frakA; exact mul_pos hκ (hSR.Aflat_pos (k - 1) (by omega))
    have hF : 0 < T.pl.frakA k := by
      unfold Tower.TowerData.frakA; exact mul_pos hκ (hSR.Aflat_pos k le_rfl)
    have e1 : 1.09 / T.pl.sigmaFlat (k - 1) = 1.09 * T.pl.frakA (k - 1) ^ (-(1 / 2 : ℝ)) := by
      unfold Tower.TowerData.sigmaFlat
      rw [show κc * T.pl.Aflat (k - 1) = T.pl.frakA (k - 1) from rfl, Real.sqrt_eq_rpow,
          Real.rpow_neg hF1.le, div_eq_mul_inv]
    have hlen : (run cstar).pl.t (k + 1) - (run cstar).pl.manStart (k + 1) =
        M.SD / (run cstar).pl.varpiS k := by
      rw [eq_div_iff hϖ.ne', hSD]
      unfold Tower.TowerData.slow Tower.TowerData.varpiS
      ring
    have hθ : 0 < T.pl.steerSched (k + 1) := by
      have h := hψ
      unfold Tower.TowerData.psi0 Layer.LayerParams.psi0 at h
      rw [hr.sched.1] at h
      rw [hr.sched.2, hr.aman] at h
      unfold Tower.TowerData.frakAman at h
      exact (mul_pos_iff_of_pos_right (Real.rpow_pos_of_pos ha _)).1 h
    have hϖeq : (run cstar).pl.varpiS k =
        T.pl.steerSched (k + 1) * (κc * (run cstar).pl.Agrad k ((run cstar).pl.manStart (k + 1))) ^
        (1 / 6 : ℝ) := by
      unfold Tower.TowerData.varpiS Tower.TowerData.psi0 Layer.LayerParams.psi0
      rw [hr.sched.1, hr.sched.2, hr.aman]
      unfold Tower.TowerData.frakAman
      rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add ha]
      norm_num
    have hAfk : (run cstar).pl.Aflat k = T.pl.Aflat k :=
      ((BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars T.pl (run cstar).pl k
        hr.agrees.pl hSR.t_mono).1
        k le_rfl).2.2.2.2.1
    have hwinA :=
      (((hwin cstar hcstarD ((run cstar).pl.manStart (k + 1))
          ⟨hr.tD_gt.1.le, hr.tD_gt.2.le⟩).1).2.2.2.2.1
      ((run cstar).pl.manStart (k + 1)) ⟨hr.tD_gt.1.le, le_rfl⟩).1
    rw [hAfk, le_div_iff₀ (hSR.Aflat_pos k le_rfl)] at hwinA
    have haF : Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k ≤
        κc * (run cstar).pl.Agrad k ((run cstar).pl.manStart (k + 1)) := by
      unfold Tower.TowerData.frakA
      calc Real.exp (-(1e-6 : ℝ)) * (κc * T.pl.Aflat k) =
            κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) := by ring
        _ ≤ κc * (run cstar).pl.Agrad k ((run cstar).pl.manStart (k + 1)) :=
          mul_le_mul_of_nonneg_left hwinA hκ.le
    have h6 := Real.rpow_le_rpow (by positivity) haF (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [Real.mul_rpow (Real.exp_pos _).le hF.le] at h6
    have hexp6 : (0.999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) ^ (1 / 6 : ℝ) := by cega
    have hF6 : 0 < T.pl.frakA k ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hF _
    have ha6 : 0 < (κc * (run cstar).pl.Agrad k ((run cstar).pl.manStart (k + 1))) ^ (1 / 6 : ℝ) :=
      Real.rpow_pos_of_pos ha _
    have hSD35 : M.SD ≤ 3.5 := hSDw
    have key : M.SD / (run cstar).pl.varpiS k ≤ 3.8 * (T.pl.steerSched (k + 1))⁻¹ * T.pl.frakA k ^
        (-(1 / 6 : ℝ)) := by
      rw [hϖeq, Real.rpow_neg hF.le, div_le_iff₀ (mul_pos hθ ha6)]
      have : 3.8 * (T.pl.steerSched (k + 1))⁻¹ * (T.pl.frakA k ^ (1 / 6 : ℝ))⁻¹ *
          (T.pl.steerSched (k + 1) *
            (κc * (run cstar).pl.Agrad k ((run cstar).pl.manStart (k + 1))) ^ (1 / 6 : ℝ)) =
          3.8 * ((κc * (run cstar).pl.Agrad k ((run cstar).pl.manStart (k + 1))) ^ (1 / 6 : ℝ) /
            T.pl.frakA k ^ (1 / 6 : ℝ)) := by
        grind
      rw [this]
      have hge : 0.999 ≤ (κc * (run cstar).pl.Agrad k ((run cstar).pl.manStart (k + 1))) ^
          (1 / 6 : ℝ) / T.pl.frakA k ^ (1 / 6 : ℝ) := by
        rw [le_div_iff₀ hF6]
        calc 0.999 * T.pl.frakA k ^ (1 / 6 : ℝ) ≤
              Real.exp (-(1e-6 : ℝ)) ^ (1 / 6 : ℝ) * T.pl.frakA k ^ (1 / 6 : ℝ) :=
              mul_le_mul_of_nonneg_right hexp6 hF6.le
          _ ≤ _ := h6
      have := mul_le_mul_of_nonneg_left hge (by norm_num : (0 : ℝ) ≤ 3.8)
      linarith
    calc (run cstar).pl.t (k + 1) - T.pl.t k
        = ((run cstar).pl.manStart (k + 1) - T.pl.t k) +
          ((run cstar).pl.t (k + 1) - (run cstar).pl.manStart (k + 1)) := by ring
      _ ≤ 1.09 / T.pl.sigmaFlat (k - 1) + M.SD / (run cstar).pl.varpiS k :=
        add_le_add (by linarith) hlen.le
      _ ≤ T.pl.varsigma k := by
          rw [e1]; unfold Tower.TowerData.varsigma; linarith
  · have ha' : (run cstar).pl.xiN k ((run cstar).pl.t (k + 1)) ≠ 0 := by
      intro h0; have h := hkpos; unfold Tower.TowerData.khat at h
      rw [h0, norm_zero, inv_zero, zero_smul, inner_zero_right] at h; exact lt_irrefl 0 h
    have hb' : (run cstar).pl.xiN (k + 1) ((run cstar).pl.t (k + 1)) ≠ 0 := by
      intro h0; have h := hkpos; unfold Tower.TowerData.khat at h
      rw [h0] at h
      have : perp (0 : R2) = 0 := by
        rw [← zero_smul ℝ (0 : R2), Tower.frame2D_facts_aux_perp_smul, zero_smul, zero_smul]
      rw [this, inner_zero_left] at h; exact lt_irrefl 0 h
    exact Tower.theoremH_landing_in_W_aux_vert (run cstar).pl k _ ha' hb'
        (htauland.trans hdelta.symm)

end Main
end Tower
end EulerBlowup.Ring
