/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Angles

public import EulerBlowup.TowerEstimates.Conclusion.Propagators

/-!
# Theorem R for the ring

`RInputsRing.closed` extends the planar stage conditions to the closed interval `[t_k, t]`, from
their value at the endpoint (`RInputsRing.closed_aux_end`). With the H1 bounds this gives
`theoremR_ring`: the inputs `RInputsRing` imply the planar stage conditions at `t`, the window
evaluations `WindowsEvalRing` and the positivity facts at the current time. The H1 bounds on the
amplitude propagators (`RInputsRing.h1m_of_landed`) and the continuity facts are in
`EulerBlowup.TowerEstimates.Conclusion.Propagators`.

## The step: the older layers during a stage

The fifth step bounds the older layers of the ring tower during a stage, from the inputs
`RInputsRing` of the stage.

### Main results of the step

* `EulerBlowup.Ring.Tower.theoremR_ring`: the inputs `RInputsRing` give the planar stage conditions
  at `t`, the window evaluations `WindowsEvalRing`, positive shears and gaps of the older layers
  with monotone shears, the strain and `H2` bounds with wave vectors that shrink by at most
  `e^(10⁻⁶)`, and the `H1` bounds of the landed layers.

### How the step works

* `EulerBlowup.TowerEstimates.Inputs` and `EulerBlowup.TowerEstimates.Inputs.Construction`: the
  lever window, the stage durations and the fan shape of the older layers, and the construction of
  `RInputsRing` from the stage records along a run.
* `EulerBlowup.TowerEstimates.Angles` and `EulerBlowup.TowerEstimates.Angles.GapRate`: the crossing
  angles and tilts of the finished layers keep their bounds with margin, and the gaps between
  consecutive angles change at a rate bounded by the shears of the older layers and the site errors.
* `EulerBlowup.TowerEstimates.Orr` and `EulerBlowup.TowerEstimates.Orr.TorqueAndFeed`: the past
  bound on the older layers, the Orr bound on the flat amplitudes, and the torque and feed bounds.
* `EulerBlowup.TowerEstimates.StrainH2`: along a steered run the strain of each layer over the stage
  is at most its share of the growth, and the `H2` condition holds.
* `EulerBlowup.TowerEstimates.Conclusion` and `EulerBlowup.TowerEstimates.Conclusion.Propagators`:
  the `H1` bounds on the amplitude propagators of the landed layers, and `theoremR_ring` from the
  parts above.

### Earlier and later steps

TowerEstimates takes `RInputsRing`, `WindowsEvalRing` and the reduced layer equations from
`EulerBlowup/TowerData/`. The child records of `EulerBlowup/StageStep/` build on it, and
`EulerBlowup/SolutionConstruction/` applies `theoremR_ring` along the tower.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- The planar stage conditions also hold at the endpoint `t` of the stage interval. -/
private theorem RInputsRing.closed_aux_end {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (htk : T.pl.t k < t) :
    Tower.StageCond T₀.pl T.pl k t := by
  have hSR := H.state.1
  have hk := H.hk
  obtain ⟨ht, hle, -, hlt, hσk⟩ := H.closed_aux_times
  obtain ⟨hψ, -, -, -, -⟩ := H.prelim
  have htk0 : T₀.pl.t k = T.pl.t k := (ht k le_rfl).symm
  have htt : t ∈ Icc (T.pl.t k) t := ⟨htk.le, le_rfl⟩
  have pick : ∀ u', u' < t → max u' (T.pl.t k) ∈ Ico (T.pl.t k) t ∧
      u' ≤ max u' (T.pl.t k) := fun u' hu' ↦
    ⟨⟨le_max_right _ _, max_lt hu' htk⟩, le_max_left _ _⟩
  have hexplo : (0.99199 : ℝ) ≤ Real.exp (-(0.008 * (1 + 1.1e-5) + 1e-7)) := by cega
  have hexp81 : Real.exp (0.008 * (1 + 1.1e-5) + 1e-6 + 1e-7) ≤ 1.01 := by cega
  have hexp46 : Real.exp 0.0046 ≤ 1.00462 := by cega
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(6.7e-7 + 5e-8)) := by cega
  have hWcore : ∀ m, m + 1 ≤ k → ∀ s ∈ Ico (T.pl.t k) t, T.pl.WindowsBcore m (T.pl.tIn m) s := by
    intro m hm s hs
    obtain ⟨hWB, hWc, -, -, -, -⟩ := H.weak s hs
    rcases Nat.lt_or_ge (m + 1) k with h2 | h2
    · exact (hWB m h2).toWindowsBcore
    · exact hWc m (by omega)
  have core : ∀ m, m + 1 ≤ k → T.pl.WindowsBcore m (T.pl.tIn m) t := by
    intro m hm
    have hψm := hψ (m + 1) (by omega) hm
    have htink : T.pl.tIn m ≤ T.pl.t k := hle (m - 1) k (by omega) le_rfl
    obtain ⟨hfl, hcap, hpos, hmono, _, hτle, -⟩ := H.angles.1 m hm t htt
    obtain ⟨-, -, hclo, hchi, -⟩ := H.torque m hm t htt
    have hland := hSR.S2_land m (by omega)
    obtain ⟨hAlo, hAhi, -⟩ := (H.orr m (by omega)).1 t htt
    refine ⟨fun u' hu' hg ↦ ?_, fun u' hu' hg ↦ ?_, fun u' hu' v hv ↦ ?_, fun u' hu' hg ↦ ?_,
      fun u' hu' hg ↦ ?_, fun hm1 u' hu' v hv hg ↦ ?_⟩
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hWcore m hm _ hs).clock u' ⟨hu'.1, hle'⟩ hg
      · rw [he]; exact ⟨by linarith [hland.1], by linarith⟩
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hWcore m hm _ hs).angle u' ⟨hu'.1, hle'⟩ hg
      · rw [he]
        refine ⟨le_trans ?_ hfl, hcap.trans ?_⟩
        · nlinarith [hψm.1]
        · nlinarith [hψm.1]
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hWcore m hm _ hs).angle_mono u' ⟨hu'.1, hle'⟩ v hv
      · rw [he] at hv ⊢; exact hmono v hv
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hWcore m hm _ hs).grad u' ⟨hu'.1, hle'⟩ hg
      · rw [he]
        exact ⟨(Real.exp_le_exp.2 (by norm_num)).trans hAlo,
            hAhi.trans (Real.exp_le_exp.2 (by norm_num))⟩
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hWcore m hm _ hs).tilt u' ⟨hu'.1, hle'⟩ hg
      · rw [he]; nlinarith [hψm.1]
    · obtain ⟨-, hΦc, hΦd, -⟩ := H.closed_aux_cont m hm1 (by omega)
      rcases lt_or_eq_of_le hu'.2 with hlu | heu
      · rcases lt_or_eq_of_le hv.2 with hlv | hev
        · obtain ⟨hs, hle'⟩ := pick (max u' v) (max_lt hlu hlv)
          exact (hWcore m hm _ hs).deform hm1 u' ⟨hu'.1, (le_max_left _ _).trans hle'⟩
            v ⟨hv.1, (le_max_right _ _).trans hle'⟩ hg
        · rw [hev]
          obtain ⟨hs, -⟩ := pick u' hlu
          have hcw : ContinuousWithinAt (fun w ↦ ‖T.pl.Phi m u' w‖) (Ico (max u' (T.pl.t k)) t) t :=
            ((hΦc u' hu').2 t ⟨hu'.1.trans hu'.2, le_rfl⟩).mono
              fun w hw ↦ ⟨hu'.1.trans ((le_max_left _ _).trans hw.1), hw.2.le⟩
          refine BoussinesqBlowup.TowerEstimates.TowerData.RInputs.closed_aux_limle
              (fun w ↦ ‖T.pl.Phi m u' w‖) _
              t _ hs.2 hcw fun w hw ↦ ?_
          have hwI : w ∈ Ico (T.pl.t k) t := ⟨(le_max_right _ _).trans hw.1, hw.2⟩
          have huw : u' ≤ w := (le_max_left _ _).trans hw.1
          exact (hWcore m hm w hwI).deform hm1 u' ⟨hu'.1, huw⟩ w ⟨hu'.1.trans huw, le_rfl⟩
              (hu'.1.trans huw)
      · rw [heu]
        rcases lt_or_eq_of_le hv.2 with hlv | hev
        · obtain ⟨hs, -⟩ := pick v hlv
          have hcw : ContinuousWithinAt (fun w ↦ ‖T.pl.Phi m w v‖) (Ico (max v (T.pl.t k)) t) t :=
            ((hΦc v hv).1 t ⟨hv.1.trans hv.2, le_rfl⟩).mono
              fun w hw ↦ ⟨hv.1.trans ((le_max_left _ _).trans hw.1), hw.2.le⟩
          refine BoussinesqBlowup.TowerEstimates.TowerData.RInputs.closed_aux_limle
              (fun w ↦ ‖T.pl.Phi m w v‖) _
              t _ hs.2 hcw fun w hw ↦ ?_
          have hwI : w ∈ Ico (T.pl.t k) t := ⟨(le_max_right _ _).trans hw.1, hw.2⟩
          have hvw : v ≤ w := (le_max_left _ _).trans hw.1
          exact (hWcore m hm w hwI).deform hm1 w ⟨hv.1.trans hvw, le_rfl⟩ v ⟨hv.1, hvw⟩ hg
        · rw [hev]
          have hcw : ContinuousWithinAt (fun w ↦ ‖T.pl.Phi m w w‖) (Ico (T.pl.t k) t) t :=
            (hΦd t ⟨htink.trans htk.le, le_rfl⟩).mono fun w hw ↦ ⟨htink.trans hw.1, hw.2.le⟩
          refine BoussinesqBlowup.TowerEstimates.TowerData.RInputs.closed_aux_limle
              (fun w ↦ ‖T.pl.Phi m w w‖) _
              t _ htk hcw fun w hw ↦ ?_
          have htinw : T.pl.tIn m ≤ w := htink.trans hw.1
          exact (hWcore m hm w hw).deform hm1 w ⟨htinw, le_rfl⟩ w ⟨htinw, le_rfl⟩ htinw
  unfold Tower.StageCond
  refine ⟨fun m hm2 ↦ ⟨core m (by omega), fun u' hu' hg ↦ ?_⟩, fun m hmk ↦ core m (by omega),
    fun m hm1 hmk ↦ ⟨?_, fun hm ↦ ?_⟩, fun u' hu' ↦ ?_, fun u' hu' ↦ ?_, fun u' hu' ↦ ?_⟩
  · rcases lt_or_eq_of_le hu'.2 with hl | he
    · obtain ⟨hs, hle'⟩ := pick u' hl
      obtain ⟨hWB, -, -, -, -, -⟩ := H.weak _ hs
      exact (hWB m hm2).ratio u' ⟨hu'.1, hle'⟩ hg
    · rw [he]
      have h := (H.angles.1 m (by omega) t htt).2.2.2.2.2.2 hm2
      have hρpos : 0 < T.pl.rho (m + 1) := by
        unfold Tower.TowerData.rho
        exact div_pos (hSR.Aflat_pos (m + 1) (by omega)) (hSR.Aflat_pos _ (by omega))
      have hρ0 : 0 ≤ T.pl.rho (m + 1) ^ (1 / 3 : ℝ) := (Real.rpow_pos_of_pos hρpos _).le
      nlinarith
  · have hLs : ∀ s ∈ Ico (T.pl.t k) t, T.pl.IntervalL m (T.pl.tIn m) s :=
      fun s hs ↦ ((H.weak s hs).2.2.1 m hm1 hmk).1
    obtain ⟨hxic, hΦc, hΦd, -⟩ := H.closed_aux_cont m hm1 hmk
    have htink : T.pl.tIn m ≤ T.pl.t k := hle (m - 1) k (by omega) le_rfl
    have hAf := hSR.Aflat_pos m hmk
    refine ⟨fun u' hu' hg ↦ ?_, fun u' hu' hg ↦ ?_, fun u' hu' ↦ ?_, fun u' hu' v hv ↦ ?_⟩
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hLs _ hs).A_window u' ⟨hu'.1, hle'⟩ hg
      · rw [he]
        obtain ⟨hAlo, hAhi, -⟩ := (H.orr m hmk).1 t htt
        rw [le_div_iff₀ hAf] at hAlo
        rw [div_le_iff₀ hAf] at hAhi
        constructor
        · nlinarith [mul_le_mul_of_nonneg_right hhalf hAf.le]
        · nlinarith [mul_le_mul_of_nonneg_right hexp81 hAf.le]
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hLs _ hs).Omega_le u' ⟨hu'.1, hle'⟩ hg
      · rw [he]
        rcases Nat.lt_or_ge m k with hmk' | hmk'
        · obtain ⟨-, -, -, hchi, hΩpos⟩ := H.torque m (by omega) t htt
          obtain ⟨hσle, hσpos⟩ := H.past.2.1 m (by omega)
          have hσF0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
          have hΩeq : T.pl.Omega m t = T.pl.clock m t * T.pl.sigmaS2 m := by
            unfold Tower.TowerData.clock; field_simp
          rw [abs_of_pos hΩpos, hΩeq]
          calc T.pl.clock m t * T.pl.sigmaS2 m
              ≤ (2.42 + 0.003 * (1 + 1.1e-5) + 1e-7) * (Real.exp 0.0046 * T.pl.sigmaFlat m) :=
                mul_le_mul hchi hσle hσpos.le (by norm_num)
            _ ≤ 3.3 * T.pl.sigmaFlat m := by nlinarith
        · have hmk2 : m = k := le_antisymm hmk hmk'
          subst hmk2
          obtain ⟨h0, h1⟩ := H.cls.leverClock t htt
          rw [abs_of_nonneg h0]; linarith
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hLs _ hs).stretch u' ⟨hu'.1, hle'⟩
      · rw [he]
        have hcw : ContinuousWithinAt (fun w ↦ ‖T.pl.xi m w‖) (Ico (T.pl.t k) t) t :=
          (hxic t ⟨htink.trans htk.le, le_rfl⟩).mono fun w hw ↦ ⟨htink.trans hw.1, hw.2.le⟩
        exact BoussinesqBlowup.TowerEstimates.TowerData.RInputs.closed_aux_limle
            (fun w ↦ ‖T.pl.xi m w‖) _ t _
            htk hcw fun w hw ↦
          (hLs w hw).stretch w ⟨htink.trans hw.1, le_rfl⟩
    · rcases lt_or_eq_of_le hu'.2 with hlu | heu
      · rcases lt_or_eq_of_le hv.2 with hlv | hev
        · obtain ⟨hs, hle'⟩ := pick (max u' v) (max_lt hlu hlv)
          exact (hLs _ hs).deform u' ⟨hu'.1, (le_max_left _ _).trans hle'⟩ v ⟨hv.1,
              (le_max_right _ _).trans hle'⟩
        · rw [hev]
          obtain ⟨hs, -⟩ := pick u' hlu
          have hcw : ContinuousWithinAt (fun w ↦ ‖T.pl.Phi m w u'‖) (Ico (max u' (T.pl.t k)) t) t :=
            ((hΦc u' hu').1 t ⟨hu'.1.trans hu'.2, le_rfl⟩).mono
              fun w hw ↦ ⟨hu'.1.trans ((le_max_left _ _).trans hw.1), hw.2.le⟩
          refine BoussinesqBlowup.TowerEstimates.TowerData.RInputs.closed_aux_limle
              (fun w ↦ ‖T.pl.Phi m w u'‖) _
              t _ hs.2 hcw fun w hw ↦ ?_
          have hwI : w ∈ Ico (T.pl.t k) t := ⟨(le_max_right _ _).trans hw.1, hw.2⟩
          have huw : u' ≤ w := (le_max_left _ _).trans hw.1
          exact (hLs w hwI).deform u' ⟨hu'.1, huw⟩ w ⟨hu'.1.trans huw, le_rfl⟩
      · rw [heu]
        rcases lt_or_eq_of_le hv.2 with hlv | hev
        · obtain ⟨hs, -⟩ := pick v hlv
          have hcw : ContinuousWithinAt (fun w ↦ ‖T.pl.Phi m v w‖) (Ico (max v (T.pl.t k)) t) t :=
            ((hΦc v hv).2 t ⟨hv.1.trans hv.2, le_rfl⟩).mono
              fun w hw ↦ ⟨hv.1.trans ((le_max_left _ _).trans hw.1), hw.2.le⟩
          refine BoussinesqBlowup.TowerEstimates.TowerData.RInputs.closed_aux_limle
              (fun w ↦ ‖T.pl.Phi m v w‖) _
              t _ hs.2 hcw fun w hw ↦ ?_
          have hwI : w ∈ Ico (T.pl.t k) t := ⟨(le_max_right _ _).trans hw.1, hw.2⟩
          have hvw : v ≤ w := (le_max_left _ _).trans hw.1
          exact (hLs w hwI).deform w ⟨hv.1.trans hvw, le_rfl⟩ v ⟨hv.1, hvw⟩
        · rw [hev]
          have hcw : ContinuousWithinAt (fun w ↦ ‖T.pl.Phi m w w‖) (Ico (T.pl.t k) t) t :=
            (hΦd t ⟨htink.trans htk.le, le_rfl⟩).mono fun w hw ↦ ⟨htink.trans hw.1, hw.2.le⟩
          refine BoussinesqBlowup.TowerEstimates.TowerData.RInputs.closed_aux_limle
              (fun w ↦ ‖T.pl.Phi m w w‖) _
              t _ htk hcw fun w hw ↦ ?_
          have htinw : T.pl.tIn m ≤ w := htink.trans hw.1
          exact (hLs w hw).deform w ⟨htinw, le_rfl⟩ w ⟨htinw, le_rfl⟩
  · have hψm := hψ (m + 1) (by omega) hm
    refine ⟨fun u' hu' ↦ ?_⟩
    rcases lt_or_eq_of_le hu'.2 with hl | he
    · obtain ⟨hs, hle'⟩ := pick u' hl
      exact (((H.weak _ hs).2.2.1 m hm1 hmk).2 hm).tilt u' ⟨hu'.1, hle'⟩
    · rw [he]
      obtain ⟨-, -, -, -, hτpos, hτle, -⟩ := H.angles.1 m hm t htt
      exact ⟨hτpos.le, by nlinarith [hψm.1]⟩
  · rw [htk0] at hu'
    have h0 := (H.cls.leverClock u' hu').1
    have hσ : 0 ≤ 1e-6 * T₀.pl.sigmaFlat k := by unfold Tower.TowerData.sigmaFlat; positivity
    linarith
  · rcases lt_or_eq_of_le hu'.2 with hl | he
    · obtain ⟨hs, hle'⟩ := pick u' hl
      exact (H.weak _ hs).2.2.2.2.1 u' ⟨hu'.1, hle'⟩
    · rw [he]
      obtain ⟨hAlo, hAhi, -⟩ := (H.orr k le_rfl).1 t htt
      exact ⟨(Real.exp_le_exp.2 (by norm_num)).trans hAlo,
          hAhi.trans (Real.exp_le_exp.2 (by norm_num))⟩
  · rcases lt_or_eq_of_le hu'.2 with hl | he
    · obtain ⟨hs, hle'⟩ := pick u' hl
      exact (H.weak _ hs).2.2.2.2.2 u' ⟨hu'.1, hle'⟩
    · rw [he]
      obtain ⟨-, -, -, hψc⟩ := H.closed_aux_cont 1 le_rfl hk
      have h0k : 0 ≤ T.pl.t k := by rw [← hSR.t_zero]; exact hle 0 k (by omega) le_rfl
      have hcw : ContinuousWithinAt (fun w ↦ |T.pl.ψ w|) (Ico (T.pl.t k) t) t :=
        ((continuous_abs.comp_continuousOn hψc) t ⟨h0k.trans htk.le, le_rfl⟩).mono
          fun w hw ↦ ⟨h0k.trans hw.1, hw.2.le⟩
      exact BoussinesqBlowup.TowerEstimates.TowerData.RInputs.closed_aux_limle
          (fun w ↦ |T.pl.ψ w|) _ t _
          htk hcw fun w hw ↦
        (H.weak w hw).2.2.2.2.2 w ⟨by rw [htk0]; exact hw.1, le_rfl⟩

/-- The planar stage conditions hold on the closed interval `[t_k, t]`. -/
theorem RInputsRing.closed {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ u ∈ Icc (T.pl.t k) t, Tower.StageCond T₀.pl T.pl k u := by
  intro u hu
  rcases lt_or_eq_of_le hu.2 with hut | hut
  · exact H.weak u ⟨hu.1, hut⟩
  · rw [hut]
    rcases lt_or_eq_of_le (show T.pl.t k ≤ t from hu.1.trans hu.2) with hlt' | heq'
    · exact H.closed_aux_end hlt'
    · have hp := H.park
      rwa [heq'] at hp

/-- Theorem R for the ring: the inputs `RInputsRing` give the planar stage conditions at `t`, the
window evaluations `WindowsEvalRing`, positive shears and gaps of the older layers with monotone
shears, the strain and `H2` bounds with wave vectors that shrink by at most `e^(10⁻⁶)`, and the `H1`
bounds of the landed layers. -/
theorem theoremR_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (pde : PDEIface g κc Pr)
    (K : (R2 → ℝ) → R2 → R2)
    (T₀ T : Tower.TowerData g κc Pr) (b : RingBaseParams g)
    (Kth : ThrConsts) (k : ℕ) (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext t : ℝ)
    (Cg Cε : ℝ → ℝ) (C : ℕ → ℝ)
    (εring : ℝ) (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    Tower.StageCond T₀.pl T.pl k t ∧ WindowsEvalRing Cg T.pl k t ∧
      (∀ t' ∈ Icc (T.pl.t k) t, (∀ i, i < k → 0 < T.pl.Omega i t') ∧
        -(T₀.pl.sigmaFlat k * (T.pl.N k ^ (-1 : ℝ) * T.gaugeL Cg k)) ≤ T.pl.Omega k t' ∧
        ∀ i, i < k → 0 < T.pl.delta i t') ∧
      (∀ i, i < k → MonotoneOn (T.pl.Omega i) (Icc (T.pl.t k) t)) ∧
      (∀ m, 1 ≤ m → m ≤ k →
        T.pl.strain m (T.pl.t k) t ≤ (1 + 1.1e-5) * T.pl.incrLambda m k ∧ T.pl.H2m m t ∧
        ∀ s ∈ Icc (T.pl.t m) t, ∀ u ∈ Icc s t, ‖T.pl.xi m s‖ ≤ Real.exp 1e-6 * ‖T.pl.xi m u‖) ∧
      (∀ m, 1 ≤ m → m ≤ k →
        (∀ u ∈ Icc (T.pl.t m) t, ∀ s' ∈ Icc (T.pl.t m) u,
          Tower.infNorm2 (T.pl.Rhat m u s' - ContinuousLinearMap.id ℝ R2) ≤ 7.1e-4) ∧
        T.pl.H1m m (1.05 * C m) t) := by
  have hSR := H.state.1
  have htk : T.pl.t k ≤ t := H.cls.elapsed.1
  have htt : t ∈ Icc (T.pl.t k) t := ⟨htk, le_rfl⟩
  refine ⟨H.closed t htt, ?_, fun t' ht' ↦ ⟨fun i hi ↦ ?_, H.leverWindow.2.2 t' ht', fun i hi ↦ ?_⟩,
    fun i hi ↦ ?_, fun m hm1 hmk ↦ ?_, H.h1m_of_landed⟩
  · refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm _ ↦ ?_, fun m hm hg ↦ ?_,
      fun m hm2 ↦ ?_, fun m hm1 hmk ↦ (H.strainH2 m hm1 hmk).2.2.1, fun m hm1 hmk ↦
        (H.strainH2 m hm1 hmk).2.2.2 t htt,
      fun m hm ↦ ?_⟩
    · obtain ⟨-, -, hlo, hhi, -⟩ := H.torque m hm t htt
      exact ⟨hlo, hhi⟩
    · obtain ⟨hfl, hcap, -⟩ := H.angles.1 m hm t htt
      exact ⟨hfl, hcap⟩
    · obtain ⟨-, -, -, -, hτpos, hτle, -⟩ := H.angles.1 m hm t htt
      exact ⟨hτpos, hτle⟩
    · obtain ⟨hlo, hhi, -⟩ := (H.orr m hm).1 t htt
      exact ⟨hlo, hhi⟩
    · obtain ⟨-, hlo, hhi⟩ := H.feed m hm t ⟨hg, le_rfl⟩
      exact ⟨hlo, hhi, hSR.Theta_ne m hm⟩
    · exact (H.angles.1 m (by omega) t htt).2.2.2.2.2.2 hm2
    · obtain ⟨-, -, -, hchi, hΩpos⟩ := H.torque m hm t htt
      obtain ⟨-, hσpos⟩ := H.past.2.1 m hm
      have hΩeq : T.pl.Omega m t = T.pl.clock m t * T.pl.sigmaS2 m := by
        unfold Tower.TowerData.clock; field_simp
      rw [abs_of_pos hΩpos, hΩeq]
      nlinarith
  · exact (H.torque i (by omega) t' ht').2.2.2.2
  · exact (H.angles.1 i (by omega) t' ht').2.2.1
  · intro a ha b hb hab
    exact (H.torque i (by omega) b hb).1 a ⟨ha.1, hab⟩
  · obtain ⟨hstrain, hH2, -, -⟩ := H.strainH2 m hm1 hmk
    exact ⟨hstrain, hH2, fun s hs u hu ↦ ((H.orr m hmk).2 s hs u hu).1⟩

end Tower
end EulerBlowup.Ring
