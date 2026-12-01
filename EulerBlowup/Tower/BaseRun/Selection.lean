/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.ReducedSystem.Prufer
import EulerBlowup.StageStep.GrowthTailRing.GrowthTail.FlatManoeuvre
import EulerBlowup.StageStep.GrowthTailRing.SelectedMember
import EulerBlowup.StageStep.OverTiltTail
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Tower.BaseRun.Selection.Crossing

/-!
# Selection of the base run

`base_select_ring` picks from a family of base runs, continuous in the control, the first member
whose landing function vanishes: a control `c*` whose run lands with drive 0. The certified cells
for the base dressing in the additive box give a positive drive before `z_lo` and a negative one at
`z_hi` (`base_select_ring_aux_cells`), and the first root of a continuous function between them is
the landing control (`base_select_ring_aux_firstRoot`). The crossing, the amplitude windows and the
hold law of a base run are in `EulerBlowup.Tower.BaseRun.Selection.Crossing`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- Scalars of a base tower: `ψ₀(1)`, `ϖ₀`, the reduced state `zOf 0` in terms of the growth and
drive of layer 1, the clock `Ω₀/√(κ_c A₀)`, and the slow clock `ϖ₀ (t - manStart)` with its
inverse. -/
private theorem base_select_ring_aux_scalars {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams)
    (T : TowerData g b.kapC Pr) (hbase : T.pl.base = p) (hB : T.BaseOKRing Cg b) :
    T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ∧ 0 < T.pl.psi0 1 ∧
    T.pl.psi0 1 ≤ 1 / 100 ∧
    Real.sqrt (b.kapC * p.A0) = Real.sqrt 1e5 ∧
    T.pl.manStart 1 = p.firstFreeLength / Real.sqrt (b.kapC * p.A0) ∧ 0 < T.pl.manStart 1 ∧
    Real.sqrt (b.kapC * p.A0) * T.pl.manStart 1 = p.firstFreeLength ∧
    T.pl.growth 1 (T.pl.manStart 1) = Real.cosh p.firstFreeLength ∧ T.pl.whatD 1 (T.pl.manStart 1) =
      Real.sinh p.firstFreeLength ∧
    (∀ u, T.pl.Agrad 0 u = p.A0) ∧ T.pl.varpiS 0 = T.pl.psi0 1 * Real.sqrt (b.kapC * p.A0) ∧
    0 < T.pl.varpiS 0 ∧
    T.pl.Om0 (T.pl.manStart 1) = 0 ∧ (∀ u, T.pl.xiN 0 u = frameE2 (T.pl.ψ u) ∧ ‖T.pl.xiN 0 u‖ = 1) ∧
    T.pl.t 0 = 0 ∧
    (∀ s, (T.pl.zOf 0 s).C = T.pl.childC 0 (T.pl.ofSlow 0 s)) ∧
    (∀ s, (T.pl.zOf 0 s).Φ = T.pl.Om0 (T.pl.ofSlow 0 s) / Real.sqrt (b.kapC * p.A0)) ∧
    (∀ s, (T.pl.zOf 0 s).Θ = T.pl.growth 1 (T.pl.ofSlow 0 s)) ∧
    (∀ s, (T.pl.zOf 0 s).V = T.pl.psi0 1 * T.pl.levelScale 0 * T.pl.whatD 1 (T.pl.ofSlow 0 s)) ∧
    (∀ t', T.pl.clock 0 t' = T.pl.Om0 t' / Real.sqrt (b.kapC * p.A0)) ∧
    (∀ s, T.pl.slow 0 (T.pl.ofSlow 0 s) = s) ∧ (∀ t', T.pl.ofSlow 0 (T.pl.slow 0 t') = t') ∧
    T.pl.ofSlow 0 0 = T.pl.manStart 1 ∧
    (∀ t', T.pl.slow 0 t' = T.pl.varpiS 0 * (t' - T.pl.manStart 1)) := by
  have hκA : b.kapC * T.pl.base.A0 = 1e5 := hB.normalisation
  have hκA' : b.kapC * p.A0 = 1e5 := by rw [← hbase]; exact hκA
  have hψ : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 Layer.LayerParams.psi0; rw [hB.steer1, hB.units1, hκA]
  have hψpos : 0 < T.pl.psi0 1 := by rw [hψ]; positivity
  have hψle : T.pl.psi0 1 ≤ 1 / 100 := by rw [hψ]; exact Tower.base_drive_aux_psi0_small
  have hσ : Real.sqrt (b.kapC * p.A0) = Real.sqrt 1e5 := by rw [hκA']
  have h5 : 0 < Real.sqrt (b.kapC * p.A0) := by rw [hσ]; exact Real.sqrt_pos.2 (by norm_num)
  have hms : T.pl.manStart 1 = p.firstFreeLength / Real.sqrt (b.kapC * p.A0) := by
    rw [hB.manStart1, hbase]
  have hmspos : 0 < T.pl.manStart 1 := by rw [hms]; exact div_pos p.firstFreeLength_pos h5
  have hσms : Real.sqrt (b.kapC * p.A0) * T.pl.manStart 1 = p.firstFreeLength := by
    rw [hms]; field_simp
  have hmsI : T.pl.manStart 1 ∈ Icc 0 (T.pl.manStart 1) := ⟨hmspos.le, le_rfl⟩
  obtain ⟨hG, hWd⟩ := hB.free_growth (T.pl.manStart 1) hmsI
  rw [hbase, hσms] at hG hWd
  have hAg : ∀ u, T.pl.Agrad 0 u = p.A0 := fun u ↦ by rw [chain_drive_man_budget_aux_Agrad0, hbase]
  have hϖ : T.pl.varpiS 0 = T.pl.psi0 1 * Real.sqrt (b.kapC * p.A0) := by
    change T.pl.psi0 1 * Real.sqrt (b.kapC * T.pl.Agrad 0 (T.pl.manStart 1)) = _; rw [hAg]
  have hϖpos : 0 < T.pl.varpiS 0 := by rw [hϖ]; exact mul_pos hψpos h5
  have hψwin : ∀ t ∈ Icc (0 : ℝ) (T.pl.manStart 1), T.pl.ψ t = 0 := by
    intro t ht
    refine hB.free_window t ⟨ht.1, ?_⟩
    rw [hB.manStart1] at ht; exact ht.2
  have hOm0 : T.pl.Om0 (T.pl.manStart 1) = 0 := by
    unfold Tower.TowerData.Om0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun τ hτ ↦ by
      have hτ' : τ ∈ Icc (0 : ℝ) (T.pl.manStart 1) := by rw [uIcc_of_le hmspos.le] at hτ; exact hτ
      change Real.sin (T.pl.ψ τ) = 0
      rw [hψwin τ hτ', Real.sin_zero])]
    simp
  have hx : ∀ u, T.pl.xiN 0 u = frameE2 (T.pl.ψ u) := fun u ↦ by simp [Tower.TowerData.xiN]
  have hΩ : ∀ u, T.pl.Omega 0 u = T.pl.Om0 u := fun u ↦ by simp [Tower.TowerData.Omega]
  have hslow : ∀ t', T.pl.slow 0 t' = T.pl.varpiS 0 * (t' - T.pl.manStart 1) := fun _ ↦ rfl
  have hofs : ∀ s, T.pl.slow 0 (T.pl.ofSlow 0 s) = s := fun s ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖpos.ne']; ring
  have hsof : ∀ t', T.pl.ofSlow 0 (T.pl.slow 0 t') = t' := fun t' ↦ by grind
  refine ⟨hψ, hψpos, hψle, hσ, hms, hmspos, hσms, hG, hWd, hAg, hϖ, hϖpos, hOm0,
    fun u ↦
      ⟨hx u,
        by rw [hx];
            exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _⟩,
      hB.t_zero,
    fun s ↦ rfl, fun s ↦ ?_, fun s ↦ rfl, fun s ↦ rfl, fun t' ↦ ?_, hofs, hsof, ?_, hslow⟩
  · change T.pl.zOf 0 s 1 = _
    simp only [Tower.TowerData.zOf, Matrix.cons_val_one, Matrix.cons_val_zero,
        hΩ, hOm0, hAg, sub_zero]
  · unfold Tower.TowerData.clock Tower.TowerData.sigmaS2
    rw [hΩ, hAg]
  · unfold Tower.TowerData.ofSlow; rw [zero_div, add_zero]

/-- First root of a continuous function: if `f > 0` on `[a, z_lo]` and `f(z_hi) < 0`, there is a
first zero `D* ∈ (z_lo, z_hi)` with `f > 0` on `[a, D*)`. -/
private theorem base_select_ring_aux_firstRoot (f : ℝ → ℝ) (a zlo zhi bb : ℝ)
    (hcont : ContinuousOn f (Icc a bb))
    (ha : a ≤ zlo) (hz : zlo < zhi) (hb : zhi ≤ bb)
    (hpos : ∀ D ∈ Icc a zlo, 0 < f D) (hneg : f zhi < 0) :
    ∃ Dstar ∈ Ioo zlo zhi, f Dstar = 0 ∧ ∀ D, a ≤ D → D < Dstar → 0 < f D := by
  obtain ⟨Z, hZ⟩ : ∃ Z : Set ℝ, Z = Icc a zhi ∩ f ⁻¹' Iic 0 := ⟨_, rfl⟩
  have hZmem : ∀ D, D ∈ Z ↔ D ∈ Icc a zhi ∧ f D ≤ 0 := fun D ↦ by rw [hZ]; rfl
  have hcont' : ContinuousOn f (Icc a zhi) := hcont.mono (Icc_subset_Icc le_rfl hb)
  have hZcl : IsClosed Z := by
    rw [hZ]; exact hcont'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hzZ : zhi ∈ Z := (hZmem zhi).2 ⟨⟨by linarith, le_rfl⟩, hneg.le⟩
  have hne : Z.Nonempty := ⟨zhi, hzZ⟩
  have hbdd : BddBelow Z := ⟨a, fun D hD ↦ ((hZmem D).1 hD).1.1⟩
  have hmem : sInf Z ∈ Z := hZcl.csInf_mem hne hbdd
  have hmem' : sInf Z ∈ Icc a zhi ∧ f (sInf Z) ≤ 0 := (hZmem _).1 hmem
  have hle1 : sInf Z ≤ zhi := csInf_le hbdd hzZ
  have hbefore : ∀ D, a ≤ D → D < sInf Z → 0 < f D := by
    intro D hD hlt
    by_contra hle
    push Not at hle
    have hDZ : D ∈ Z := (hZmem D).2 ⟨⟨hD, hlt.le.trans hmem'.1.2⟩, hle⟩
    exact absurd (csInf_le hbdd hDZ) (not_le.2 hlt)
  have hgt : zlo < sInf Z := by grind
  have hgt' : a < sInf Z := lt_of_le_of_lt ha hgt
  have hzero : f (sInf Z) = 0 := by
    rcases hmem'.2.lt_or_eq with hlt | heq
    · exfalso
      have hcw := hcont' (sInf Z) hmem'.1
      have hev : ∀ᶠ D in 𝓝[Icc a zhi] (sInf Z), f D < 0 := hcw.eventually (gt_mem_nhds hlt)
      have hsub : Ico a (sInf Z) ⊆ Icc a zhi := fun D hD ↦ ⟨hD.1, hD.2.le.trans hmem'.1.2⟩
      have hev' := hev.filter_mono (nhdsWithin_mono _ hsub)
      have hev2 : ∀ᶠ D in 𝓝[Ico a (sInf Z)] (sInf Z), D ∈ Ico a (sInf Z) :=
        eventually_mem_nhdsWithin
      have := right_nhdsWithin_Ico_neBot hgt'
      obtain ⟨D, hD1, hD2⟩ := (hev'.and hev2).exists
      linarith [hbefore D hD2.1 hD2.2]
    · exact heq
  have hlt2 : sInf Z < zhi := lt_of_le_of_ne hle1 (fun h ↦ by rw [h] at hzero; linarith)
  exact ⟨sInf Z, ⟨hgt, hlt2⟩, hzero, hbefore⟩

/-- Numerical order of the certified cells: `1.47 ≤ z_lo < z_hi ≤ rsD2 ≤ rbD2 < 1.60`, the small
cell inside the big cell, `u₀ = 0.2` and `D_hi = 1.60`. -/
private theorem base_select_ring_aux_cellNums : (1.47 : ℝ) ≤ rsZlo ∧ rsZlo < rsZhi ∧
    rsZhi ≤ rsD2 ∧
    rsD2 ≤ rbD2 ∧ rbD2 < 1.60 ∧
    rbZlo ≤ rsZlo ∧ rsZhi ≤ rbZhi ∧ Tower.flatScheme.u0 = 0.2 ∧
    Tower.flatScheme.Dhi = 1.60 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, Tower.flatScheme.u0_eq, Tower.flatScheme.Dhi_eq⟩
  · unfold rsZlo; norm_num
  · unfold rsZlo rsZhi; norm_num
  · unfold rsZhi rsD2; norm_num
  · unfold rsD2 rbD2; norm_num
  · unfold rbD2; norm_num
  · unfold rbZlo rsZlo; norm_num
  · unfold rsZhi rbZhi; norm_num

/-- The certified cells for the base dressing in the additive box: before `z_lo` the drive and
growth at landing are positive, at `z_hi` the drive is negative, and in between the growth stays
positive, `Φ ∈ [2.12, 2.42]`, `C ∈ [3.90, 4.10]`, the landing angle ratio is in `[0.175, 0.311]` and
the landing slow time is at most `3.8`. -/
private theorem base_select_ring_aux_cells (hW : LandingWindowsW) {ψ₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ 0 Θ₀ w)
    {d : ReducedSystem.Dressing} (hd : d.IsC1) (εR ηR : ℝ) (hab : d.InAdditiveBox εR ηR)
    (hεR : εR ≤ 0.0008)
    (hηR : ηR ≤ 0.0002)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ 0 Θ₀ w flatControl d) {D : ℝ}
    (hD : D ∈ Ioc 0 rbD2) {y : ℝ → St}
    (hy : ReducedSystem.IsFlatOverTiltTrajectory ψ₀
      (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      D R.sv d (R.x R.sv) y) :
    (D ≤ rsZlo → 0 < (y (R.sv + D)).V ∧ 0 < (y (R.sv + D)).Θ) ∧
    (D = rsZhi → (y (R.sv + D)).V < 0 ∧ 0 < (y (R.sv + D)).Θ) ∧
    (D ∈ Icc rsZlo rsZhi → (∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ) ∧
      (y (R.sv + D)).Φ ∈ Icc (2.12 : ℝ) 2.42 ∧
      (y (R.sv + D)).C ∈ Icc (3.90 : ℝ) 4.10 ∧ Real.arctan (ψ₀ / (y (R.sv + D)).C) / ψ₀ ∈
        Icc (0.175 : ℝ) 0.311 ∧
      R.sv + D ≤ 3.8) := by
  have hsmall : d.InAdditiveBox 0.0008 0.0002 :=
    ⟨fun s ↦ (hab.eps1 s).trans hεR, fun s ↦ (hab.eps2 s).trans hεR, fun s ↦
      (hab.eps3 s).trans hεR, hab.lam,
      fun s ↦ (hab.eta s).trans hηR⟩
  have hW' := hW.dressedSmall
  obtain ⟨_, nZZ, nD2, _, _, _, _, -, -⟩ := base_select_ring_aux_cellNums
  have hΘ : D ≤ rsD2 → ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ := fun hD2 ↦
    hW'.thetaPos ψ₀ 0 Θ₀ w hbox d hd hsmall R D ⟨hD.1, hD2⟩ y hy
  have hslope : ReducedSystem.FlatLandingSlope ψ₀
      (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      R.sv d (R.x R.sv) D
      ((y (R.sv + D)).V / (y (R.sv + D)).Θ) := ⟨y, hy, rfl⟩
  obtain ⟨hs1, hs2⟩ := hW'.signs ψ₀ 0 Θ₀ w hbox d hd hsmall R
  have hW1 := hW'.W1 ψ₀ 0 Θ₀ w hbox d hd hsmall R
  have hW2 := hW'.W2 ψ₀ 0 Θ₀ w hbox d hd hsmall R
  have hW3 := hW'.W3_hull ψ₀ 0 Θ₀ w hbox d hd hsmall R
  have hW4 := hW'.W4 ψ₀ 0 Θ₀ w hbox d hd hsmall R
  have heI : R.sv + D ∈ Icc R.sv (R.sv + D) := ⟨by linarith [hD.1], le_rfl⟩
  refine ⟨fun hDz ↦ ?_, fun hDe ↦ ?_, fun hDI ↦ ?_⟩
  · have hΘe := hΘ (by linarith) _ heI
    have hr := hs1 D ⟨hD.1, hDz⟩ _ hslope
    refine ⟨?_, hΘe⟩
    have := mul_pos hr hΘe
    rwa [div_mul_cancel₀ _ hΘe.ne'] at this
  · have hΘe := hΘ (by rw [hDe]; exact nD2) _ heI
    have hslope' : ReducedSystem.FlatLandingSlope ψ₀
        (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d
        (R.x R.sv) rsZhi
        ((y (R.sv + D)).V / (y (R.sv + D)).Θ) := by rw [← hDe]; exact hslope
    have hr := hs2 _ hslope'
    refine ⟨?_, hΘe⟩
    have := mul_neg_of_neg_of_pos hr hΘe
    rwa [div_mul_cancel₀ _ hΘe.ne'] at this
  · exact ⟨hΘ (hDI.2.trans nD2), hW1 D hDI y hy, hW3 D hDI y hy, hW2 D hDI y hy, hW4 D hDI⟩

/-- On the over-tilt segment the drive at the end is below its value at every earlier time, and
before the crossing the drive is positive. -/
private theorem base_select_ring_aux_Vmono (hW : LandingWindowsW) {ψ₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ 0 Θ₀ w) (hw : 0 < w)
    {d : ReducedSystem.Dressing} (hd : d.IsC1) (εR ηR : ℝ) (hab : d.InAdditiveBox εR ηR)
    (hεR : εR ≤ 0.0008)
    (hηR : ηR ≤ 0.0002)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ 0 Θ₀ w flatControl d) {D : ℝ}
    (hD : D ∈ Ioc 0 rsD2) {y : ℝ → St}
    (hy : ReducedSystem.IsFlatOverTiltTrajectory ψ₀
      (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      D R.sv d (R.x R.sv) y) :
    (∀ s ∈ Ico R.sv (R.sv + D), (y (R.sv + D)).V < (y s).V) ∧
    (∀ s ∈ Icc 0 R.sv, 0 < (R.x s).V) := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ : 0 < ψ₀ := hB.ψ₀_pos
  have hψ1 : ψ₀ ≤ 1 / 100 := hB.ψ₀_le
  have hab' : d.InAdditiveBox 0.0008 0.0002 :=
    ⟨fun s ↦ (hab.eps1 s).trans hεR, fun s ↦ (hab.eps2 s).trans hεR, fun s ↦
      (hab.eps3 s).trans hεR, hab.lam,
      fun s ↦ (hab.eta s).trans hηR⟩
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 := fun s ↦
    ⟨(hab'.eps1 s).trans (by norm_num), (hab'.eps2 s).trans (by norm_num),
      (hab'.eps3 s).trans (by norm_num)⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := fun s ↦ by rw [hab'.lam s, abs_zero]; norm_num
  have hη : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hab'.eta s).trans (by norm_num)
  have hsv := R.sv_pos
  have hD0 : 0 < D := hD.1
  obtain ⟨hxc, hxd⟩ := R.solves
  have hpre := preCross_theta_pos ψ₀ 0 Θ₀ w R.sv hψ hψ1 hΘ₀ hw.le hsv.le d heps R.x R.init hxc hxd
    (fun t ht ↦ R.before t ⟨ht.1.le, ht.2⟩)
  have hΘR : ∀ s ∈ Icc 0 R.sv, 0 < (R.x s).Θ := fun s hs ↦ hΘ₀.trans_le (hpre s hs).1
  have hVcR : ContinuousOn (fun s ↦ (R.x s).V) (Icc 0 R.sv) :=
    (continuous_apply 3).comp_continuousOn hxc
  have hVdR : ∀ t ∈ Ioo (0 : ℝ) R.sv, HasDerivAt (fun s ↦ (R.x s).V)
      ((1 + d.ε₃ t) * (BoussinesqBlowup.torque ψ₀ (flatStep t) (R.x t).C * (R.x t).Θ)) t :=
    fun t ht ↦ ((hasDerivAt_pi.1 (hxd t ht)) 3).congr_deriv
      (ReducedSystem.flat_preCrossingRun_exists_field_aux ψ₀ d t (R.x t)).2.2.2
  have hVstrict : StrictMonoOn (fun s ↦ (R.x s).V) (Icc 0 R.sv) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 R.sv) hVcR ?_
    rw [interior_Icc]; intro t ht; rw [(hVdR t ht).deriv]
    obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux t
    have htq : 0 < BoussinesqBlowup.torque ψ₀ (flatStep t) (R.x t).C :=
      ReducedSystem.torque_pos hψ (mul_nonneg hψ.le h0) (by nlinarith [Real.pi_gt_three])
        (by simpa [flatControl] using R.before t ⟨ht.1.le, ht.2⟩)
    exact mul_pos (by linarith [neg_abs_le (d.ε₃ t), (heps t).2.2])
        (mul_pos htq (hΘR t (Ioo_subset_Icc_self ht)))
  have hV0 : (R.x 0).V = ψ₀ * (w * Θ₀) := by rw [R.init]; simp [rsInit, St.V]
  have hV0pos : 0 < (R.x 0).V := by rw [hV0]; positivity
  have hVposR : ∀ s ∈ Icc 0 R.sv, 0 < (R.x s).V := fun s hs ↦
    hV0pos.trans_le (hVstrict.monotoneOn (left_mem_Icc.2 hsv.le) hs hs.1)
  obtain ⟨hy0, hyc, hyd⟩ := hy
  have hΘY : ∀ s ∈ Icc R.sv (R.sv + D), 0 < (y s).Θ :=
    hW.dressedSmall.thetaPos ψ₀ 0 Θ₀ w ⟨hB, hΘ₀⟩ d hd hab' R D hD y ⟨hy0, hyc, hyd⟩
  have hVcY : ContinuousOn (fun s ↦ (y s).V) (Icc R.sv (R.sv + D)) :=
    (continuous_apply 3).comp_continuousOn hyc
  have hVdY : ∀ t ∈ Ioo R.sv (R.sv + D), HasDerivAt (fun s ↦ (y s).V)
      ((1 + d.ε₃ t) *
        (((y t).C * (1 - ReducedSystem.flatBeta ψ₀
          (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
          D (t - R.sv) (y t).C) /
        otDen ψ₀ (ReducedSystem.flatBeta ψ₀ (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D
          (t - R.sv) (y t).C - 1) (y t).C) * (y t).Θ)) t := by
    intro t ht
    have := (hasDerivAt_pi.mp (hyd t ht)) 3
    simpa [ReducedSystem.flatOverTiltField, St.Θ, St.V, St.C] using this
  obtain ⟨⟨hsv1, _⟩, ⟨hσ1, _⟩, -, -⟩ := hW.dressedSmall.crossing ψ₀ 0 Θ₀ w ⟨hB, hΘ₀⟩ d hd hab' R
  have hσpos : 0 < ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv) := by linarith
  have hflat1 : flatControl R.sv = 1 := by
    change flatStep R.sv = 1; exact ReducedSystem.flatStep_of_one_le R.sv (by linarith)
  have htan : 0 < Real.tan ψ₀ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hψ (by linarith [Real.pi_gt_three]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)
  have hCv : (R.x R.sv).C = ψ₀ / Real.tan ψ₀ := by
    have h := R.crossing; rw [hflat1] at h; unfold BoussinesqBlowup.overTilt at h; rw [mul_one] at h
    field_simp at h; field_simp; linarith
  obtain ⟨hC0, hC1⟩ := crossC_bounds ψ₀ hψ hψ1
  have hΦv : 1 ≤ (R.x R.sv).Φ := by
    have hσ : 1.3965 ≤ ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) * Real.tan ψ₀ / ψ₀ := hσ1
    have hratio : Real.tan ψ₀ / ψ₀ ≤ 1 / 0.9999 := by
      rw [div_le_div_iff₀ hψ (by norm_num), one_mul]
      have := hC0
      rw [le_div_iff₀ htan] at this
      linarith
    have hηv : |d.η R.sv (R.x R.sv).C| ≤ 0.00032 * 1 + 0.002 := by
      unfold ReducedSystem.Dressing.η
      have hCle : |(R.x R.sv).C| ≤ 1 := by rw [hCv, abs_of_nonneg (by linarith)]; exact hC1.le
      calc |d.Λ R.sv * (R.x R.sv).C + d.ηadd R.sv| ≤ |d.Λ R.sv * (R.x R.sv).C| +
            |d.ηadd R.sv| := abs_add_le _ _
        _ ≤ 0.00032 * 1 + 0.002 := by
            rw [abs_mul]
            exact add_le_add (mul_le_mul (hΛ _) hCle (abs_nonneg _) (by norm_num)) (hη _)
    have hpos : 0 < Real.tan ψ₀ / ψ₀ := div_pos htan hψ
    have h2 : (R.x R.sv).Φ + d.η R.sv (R.x R.sv).C ≥ 1.3965 * 0.9999 := by
      by_contra hcon; push Not at hcon
      have : ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) * (Real.tan ψ₀ / ψ₀) <
          1.3965 * 0.9999 * (1 / 0.9999) := by
        rcases le_or_gt 0 ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) with hnn | hneg
        · calc _ ≤ ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) *
                (1 / 0.9999) := mul_le_mul_of_nonneg_left hratio hnn
            _ < _ := mul_lt_mul_of_pos_right hcon (by norm_num)
        · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hneg.le hpos.le) (by norm_num)
      have : 1.3965 ≤ ((R.x R.sv).Φ + d.η R.sv (R.x R.sv).C) * (Real.tan ψ₀ / ψ₀) := by
        rwa [← mul_div_assoc]
      linarith
    linarith [le_abs_self (d.η R.sv (R.x R.sv).C)]
  have hmono := ReducedSystem.flatOverTilt_C_Phi_monotone ψ₀
      (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv
      hψ (by linarith) hσpos.le
    d heps hΛ hη (R.x R.sv) (by rw [hCv]; linarith) (by rw [hCv]; exact hC1.le) hΦv y
      ⟨hy0, hyc, hyd⟩
  have hCτ : ∀ t ∈ Icc R.sv (R.sv + D), 1 ≤ (y t).C * Real.tan ψ₀ / ψ₀ := fun t ht ↦ by
    obtain ⟨hCt, -⟩ := hmono t ht
    rw [le_div_iff₀ hψ]
    have : (R.x R.sv).C * Real.tan ψ₀ = ψ₀ := by rw [hCv]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right hCt htan.le]
  have hVd' : ∀ t ∈ Ioo R.sv (R.sv + D), deriv (fun s ↦ (y s).V) t < 0 := by
    intro t ht
    rw [(hVdY t ht).deriv]
    have hβ : 1 < ReducedSystem.flatBeta ψ₀ (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D
        (t - R.sv) (y t).C :=
      selected_member_monotone_aux_beta_gt hσpos (by linarith [ht.1]) (by linarith [ht.2])
        (hCτ t (Ioo_subset_Icc_self ht))
    have hCt : 0 < (y t).C := by linarith [(hmono t (Ioo_subset_Icc_self ht)).1]
    have hden :
        0 <
          otDen ψ₀ (ReducedSystem.flatBeta ψ₀
            (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D
          (t - R.sv) (y t).C - 1) (y t).C := by
      unfold otDen; apply Real.sqrt_pos.2
      nlinarith [sq_nonneg (ψ₀ *
          (1 + (ReducedSystem.flatBeta ψ₀ (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D
            (t - R.sv) (y t).C - 1)))]
    have hnum :
        (y t).C * (1 - ReducedSystem.flatBeta ψ₀
          (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
          D (t - R.sv) (y t).C) < 0 :=
      mul_neg_of_pos_of_neg hCt (by linarith)
    have hq :
        (y t).C * (1 - ReducedSystem.flatBeta ψ₀
          (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
          D (t - R.sv) (y t).C) /
        otDen ψ₀ (ReducedSystem.flatBeta ψ₀ (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D
          (t - R.sv) (y t).C - 1) (y t).C < 0 :=
      div_neg_of_neg_of_pos hnum hden
    have h3 : 0 < 1 + d.ε₃ t := by linarith [neg_abs_le (d.ε₃ t), (heps t).2.2]
    exact mul_neg_of_pos_of_neg h3 (mul_neg_of_neg_of_pos hq (hΘY t (Ioo_subset_Icc_self ht)))
  have hVstrictY : StrictAntiOn (fun s ↦ (y s).V) (Icc R.sv (R.sv + D)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hVcY (by rw [interior_Icc]; exact hVd')
  refine ⟨fun s hs ↦ ?_, hVposR⟩
  exact hVstrictY ⟨hs.1, hs.2.le⟩ (right_mem_Icc.2 (by linarith)) hs.2

/-- Dictionary between a base run and its reduced run: crossing after the manoeuvre start, landing
angle `arctan(ψ₀/C)`, positive level scale, the level `k̂` within `10⁻⁴` of 1, `|ψ| ≤ 1/2` and
nonzero wave vector. -/
private theorem base_select_ring_aux_dict (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (p : Tower.BaseParams) (hL : 2 ≤ p.firstFreeLength)
    (T : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme) (hbase : T.pl.base = p)
    (hB : T.BaseOKRing Cg b)
    (hrun : T.IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T 0 c (1 / 80)
      (T.pl.P 1).Λ (T.pl.P 1).aPrev)
    (hdrive : ∀ s ∈ Icc 0 (T.pl.t 1), Tower.BaseDrive T.pl T.pl s ∧
      |inner ℝ (perp (T.pl.xiN 1 s)) (T.pl.xiN 0 s) - 1| ≤ 1e-4)
    (dR : ReducedSystem.Dressing) (hdR : dR.IsC1)
    (hsol : ReducedSystem.SolvesDressedRs (T.pl.psi0 1) dR (fun s ↦
          T.pl.ψ (T.pl.ofSlow 0 s) / T.pl.psi0 1)
      (T.pl.zOf 0) 0 (T.pl.slow 0 (T.pl.t 1)))
    (hinit : T.pl.zOf 0 0 = rsInit (T.pl.psi0 1) 0 (T.pl.growth 1 (T.pl.manStart 1))
      (Real.tanh (Real.sqrt (b.kapC * p.A0) * T.pl.manStart 1) * T.pl.growth 1 (T.pl.manStart 1))) :
    ∃ R : ReducedSystem.DressedPreCrossingRun (T.pl.psi0 1) 0 (T.pl.growth 1 (T.pl.manStart 1))
        (Real.tanh (Real.sqrt (b.kapC * p.A0) * T.pl.manStart 1)) flatControl dR,
      R.x = T.pl.zOf 0 ∧
      IsBoxPoint (T.pl.psi0 1) 0 (T.pl.growth 1 (T.pl.manStart 1))
        (Real.tanh (Real.sqrt (b.kapC * p.A0) * T.pl.manStart 1)) ∧
      ReducedSystem.IsFlatOverTiltTrajectory (T.pl.psi0 1)
        (ReducedSystem.dressedCoastSigma (T.pl.psi0 1) dR R.sv (R.x R.sv)) c.D R.sv dR
        (R.x R.sv) (T.pl.zOf 0) ∧
      R.sv + c.D = T.pl.slow 0 (T.pl.t 1) ∧ T.pl.ofSlow 0 (R.sv + c.D) = T.pl.t 1 ∧
      T.pl.manStart 1 < T.pl.t 1 ∧
      T.pl.manStart 1 < T.pl.ofSlow 0 R.sv ∧
      T.pl.ψ (T.pl.t 1) = Real.arctan (T.pl.psi0 1 / (T.pl.zOf 0 (R.sv + c.D)).C) ∧
      0 < (T.pl.zOf 0 (R.sv + c.D)).C ∧
      0 < T.pl.levelScale 0 ∧
      (∀ u ∈ Icc 0 (T.pl.t 1), 0 < T.pl.khat 0 u ∧ |T.pl.khat 0 u - 1| ≤ 1e-4) ∧
      (∀ u ∈ Icc 0 (T.pl.t 1), |T.pl.ψ u| ≤ 1 / 2 ∧ T.pl.xiN 1 u ≠ 0) := by
  obtain ⟨hψ, hψpos, hψ100, _, _, hmspos, hσms, hG, hWd, _, _, hϖpos, _, hx, ht0, hzC, _, _, hzV, _,
    hofs, hsof, hof00, _⟩ := base_select_ring_aux_scalars Cg b p T hbase hB
  obtain ⟨-, -, hbox, -, _, htc⟩ := Tower.base_select_aux_box p.firstFreeLength hL
  have hψhalf : T.pl.psi0 1 ≤ 1 / 2 := hψ100.trans (by norm_num)
  have hD : 0 < c.D := c.pos
  obtain ⟨h01, h1t⟩ := hrun.tD_gt
  rw [ht0] at h01
  have ht01 : 0 ≤ T.pl.t 1 := by linarith
  have hpr : T.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T 0 c (1 / 80)
      (T.pl.P 1).Λ (T.pl.P 1).aPrev (T.pl.t 1) :=
    isPartialRun_of_isStageRun_ring Kop hK χ₀ hχ η b T T 0 c (1 / 80) _ _ hrun (by rw [ht0])
      (by change 0 ≤ T.pl.t 0; rw [ht0])
      (fun i hi j hj _ ↦ by grind)
      (T.pl.t 1) ⟨by rw [ht0]; exact ht01, le_rfl⟩
  have hΘ₀ : 0 < T.pl.growth 1 (T.pl.manStart 1) := by rw [hG]; exact Real.cosh_pos _
  have hSD : ∀ s ∈ Icc 0 (T.pl.t 1), Tower.StageDrive T.pl T.pl 0 s :=
    fun s hs ↦ ((hdrive s hs).1.1 s ⟨hs.1, le_rfl⟩).1
  have hsvc0 := Tower.base_stepFacts_aux_svCoast T.pl T.pl (T.pl.t 1) ht0 hSD hmspos
      hϖpos hψpos hψ100
  have hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T.pl.psi0 1) (flatControl s)
        (T.pl.childC 0 (T.pl.ofSlow 0 s)) < 1) →
      overTilt (T.pl.psi0 1) (flatControl sv) (T.pl.childC 0 (T.pl.ofSlow 0 sv)) = 1 →
      T.pl.ofSlow 0 sv ≤ T.pl.t 1 → 1 ≤ sv :=
    fun sv h1 h2 h3 h4 ↦ hsvc0 sv ⟨h1, h2, h3⟩ h4
  have hofmono : ∀ a b', a ≤ b' → T.pl.ofSlow 0 a ≤ T.pl.ofSlow 0 b' := fun a b' hab ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖpos.le]
  have hof0 : ∀ s, 0 ≤ s → T.pl.manStart 1 ≤ T.pl.ofSlow 0 s := fun s hs ↦ by grind
  obtain ⟨ψref, -, -, hexc⟩ := hrun.manoeuvre
  obtain ⟨sv', σv', hsv'pos, hbefore', hcross', -, -, hSD'⟩ := hexc
  simp only [] at hbefore' hcross'
  obtain ⟨sv, σv, hsvpos, -, -, -, hsolF, hbef, hX⟩ :=
    base_prefix_is_preCrossing_ring Cg b Kop hK χ₀ hχ η T T c (1 / 80) (T.pl.t 1) hpr hB hϖpos hψpos
      hΘ₀ hsvc hψhalf
      (T.pl.t 1) ⟨h1t.le, le_rfl⟩ dR hdR hsol
  have hle1 : sv ≤ sv' := by
    by_contra hcon
    push Not at hcon
    have hmem : sv' ∈ Ico 0 (min (T.pl.slow 0 (T.pl.t 1)) sv) :=
      ⟨hsv'pos.le, lt_min (by linarith) hcon⟩
    have := hbef sv' hmem
    rw [hzC] at this
    linarith [hcross']
  have hsvU : sv ≤ T.pl.slow 0 (T.pl.t 1) := by linarith
  obtain ⟨hbefore, hcross, -, hsv1, hσv, -, hctrlOT, hsolOT⟩ := hX hsvU
  have hsvEq : sv' = sv := by grind
  subst hsvEq
  have hsvD : sv' + c.D = T.pl.slow 0 (T.pl.t 1) := hSD'.symm
  have hoft1 : T.pl.ofSlow 0 (sv' + c.D) = T.pl.t 1 := by rw [hsvD, hsof]
  have hmin : min (T.pl.slow 0 (T.pl.t 1)) (sv' + c.D) = sv' + c.D := min_eq_right hsvD.le
  have hmeq : min (T.pl.slow 0 (T.pl.t 1)) sv' = sv' := min_eq_right hsvU
  rw [hmin] at hsolOT hctrlOT
  rw [hmeq] at hsolF hbef
  have htan : 0 < Real.tan (T.pl.psi0 1) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hψpos (by linarith [Real.pi_gt_three])
  have hCpos : ∀ s ∈ Icc sv' (sv' + c.D), 0 < (T.pl.zOf 0 s).C := by
    intro s hs
    rw [hzC]
    have hu0 : 0 ≤ T.pl.ofSlow 0 s := hmspos.le.trans (hof0 s (by linarith [hs.1]))
    have hu1 : T.pl.ofSlow 0 s ≤ T.pl.t 1 := by rw [← hoft1]; exact hofmono _ _ hs.2
    have hfl := (hSD _ ⟨hu0, hu1⟩).2.2.1 (hof0 s (by linarith [hs.1]))
      ⟨sv', ⟨hsvpos.le, by rw [hofs]; exact hs.1⟩, hcross⟩
    exact lt_of_lt_of_le (div_pos hψpos htan) hfl
  have hsinh : 0 < Real.sinh p.firstFreeLength := Real.sinh_pos_iff.2 (by linarith)
  have hlam : T.pl.levelScale 0 = 1 := by
    have h3 : (T.pl.zOf 0 0).V = (rsInit (T.pl.psi0 1) 0 (T.pl.growth 1 (T.pl.manStart 1))
      (Real.tanh (Real.sqrt (b.kapC * p.A0) * T.pl.manStart 1) *
        T.pl.growth 1 (T.pl.manStart 1))).V := by rw [hinit]
    rw [hzV, hof00, hWd, hσms, hG, htc] at h3
    have h3' : T.pl.psi0 1 * T.pl.levelScale 0 * Real.sinh p.firstFreeLength =
        T.pl.psi0 1 * Real.sinh p.firstFreeLength := by
      cas
    have h4 : (T.pl.levelScale 0 - 1) * (T.pl.psi0 1 * Real.sinh p.firstFreeLength) = 0 := by
      linear_combination h3'
    rcases mul_eq_zero.1 h4 with h | h
    · linarith
    · exact absurd h (mul_pos hψpos hsinh).ne'
  have hkhat : ∀ u ∈ Icc 0 (T.pl.t 1), 0 < T.pl.khat 0 u ∧ |T.pl.khat 0 u - 1| ≤ 1e-4 := by
    intro u hu
    have hl := (hdrive u hu).2
    have hk : T.pl.khat 0 u = inner ℝ (perp (T.pl.xiN 1 u)) (T.pl.xiN 0 u) := by
      unfold Tower.TowerData.khat; rw [(hx u).2, inv_one, one_smul]
    rw [hk]
    exact ⟨by have := (abs_le.mp hl).1; linarith, hl⟩
  have hDu0 : (0.2 : ℝ) ≤ c.D := by have := c.lo; rwa [Tower.flatScheme.u0_eq] at this
  have hu05 : ReducedSystem.u0 = 1 / 5 := rfl
  have hβ1 : ∀ C σ : ℝ, ReducedSystem.flatBeta (T.pl.psi0 1) σ c.D c.D C = 1 := by
    intro C σ
    have hD5 : (1 : ℝ) ≤ c.D / (1 / 5) := by rw [le_div_iff₀ (by norm_num)]; linarith
    unfold ReducedSystem.flatBeta ReducedSystem.flatHump
    rw [hu05, ReducedSystem.flatStep_of_one_le _ hD5, show (c.D - c.D + 1 / 5) / (1 / 5) =
        (1 : ℝ) by norm_num,
      ReducedSystem.flatStep_of_one_le 1 le_rfl]
    ring
  have hψt1 : T.pl.ψ (T.pl.t 1) = Real.arctan (T.pl.psi0 1 / (T.pl.zOf 0 (sv' + c.D)).C) := by
    have h := hctrlOT (sv' + c.D) ⟨by linarith, le_rfl⟩
    rw [hoft1, show sv' + c.D - sv' = c.D by ring] at h
    unfold ReducedSystem.flatOverTiltControl at h
    rw [hβ1, mul_one, div_left_inj₀ hψpos.ne'] at h
    exact h
  have hψS : T.pl.psi0Sched 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0Sched Tower.TowerData.steerSched Tower.Schedule.steerR
        Tower.TowerData.frakA
        Tower.TowerData.Aflat
    rw [ite_eq_left (by norm_num), chain_drive_man_budget_aux_Agrad0, hB.normalisation]
  have hband : ∀ u ∈ Icc 0 (T.pl.t 1), |T.pl.ψ u| ≤ 1 / 2 ∧ T.pl.xiN 1 u ≠ 0 := by
    intro u hu
    obtain ⟨-, hψu, -, -, -⟩ := (hdrive u hu).1.1 u ⟨hu.1, le_rfl⟩
    refine ⟨?_, fun h0 ↦ ?_⟩
    · rw [hψS] at hψu; linarith [Tower.base_drive_aux_psi0_small]
    · have hl := (hdrive u hu).2
      have hp : perp (0 : R2) = 0 := by ext i; simp [perp, e]
      rw [h0, hp, inner_zero_left, zero_sub, abs_neg, abs_one] at hl
      norm_num at hl
  refine ⟨⟨T.pl.zOf 0, sv', hΘ₀, hsvpos, hsolF, hinit, hbef, by rw [hzC]; exact hcross⟩, rfl, ?_,
      ?_, hsvD, hoft1, h1t, ?_, hψt1,
    hCpos _ ⟨by linarith, le_rfl⟩, by rw [hlam]; exact one_pos, hkhat, hband⟩
  · rw [hψ, hG, hσms]; exact hbox
  · change ReducedSystem.IsFlatOverTiltTrajectory _
        (ReducedSystem.dressedCoastSigma _ dR sv' (T.pl.zOf 0 sv')) c.D sv' dR
        (T.pl.zOf 0 sv') (T.pl.zOf 0)
    rw [← hσv]
    refine ⟨rfl, hsolOT.1, fun s hs ↦ ?_⟩
    have h := hsolOT.2 s hs
    rw [ReducedSystem.flat_bridge _ _ _ _ _ _ _ hψpos (hCpos s ⟨hs.1.le, hs.2.le⟩)] at h
    exact h
  · change T.pl.manStart 1 < T.pl.ofSlow 0 sv'
    unfold Tower.TowerData.ofSlow; exact lt_add_of_pos_right _ (div_pos hsvpos hϖpos)

/-- Selection of the base run: from a family of base runs whose landing function is continuous in
the control, there is a control `c*` whose run lands with drive 0 at a slow time at most `3.8`,
within `3.8/(ψ₀ √(κ_c A₀))` of the manoeuvre start, with positive growth and a vertical wave vector
at landing. -/
theorem base_select_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (p : Tower.BaseParams) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (hW : LandingWindowsW) (εR ηR : ℝ) (hεR : 0 ≤ εR ∧ εR ≤ 0.0008) (hηR : 0 ≤ ηR ∧ ηR ≤ 0.0002)
    (run : ControlMember flatScheme → TowerData g b.kapC Pr)
    (hfam : (∀ c, c.D ≤ rbD2 → (run c).pl.base = p ∧ (run c).BaseOKRing Cg b ∧
      ((run c).pl.P 1).β = 1 / 80 ∧
        (run c).IsStageRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop (run c) 0 c (1 / 80)
          ((run c).pl.P 1).Λ ((run c).pl.P 1).aPrev) ∧
      (∀ c, c.D ≤ rbD2 → ∀ s ∈ Icc 0 ((run c).pl.t 1), Tower.BaseDrive (run c).pl (run c).pl s ∧
        |inner ℝ (perp ((run c).pl.xiN 1 s)) ((run c).pl.xiN 0 s) - 1| ≤ 1e-4) ∧
      (∀ c, c.D ≤ rbD2 → ∃ dR : ReducedSystem.Dressing, dR.IsC1 ∧ dR.InAdditiveBox εR ηR ∧
        ReducedSystem.SolvesDressedRs ((run c).pl.psi0 1) dR (fun s ↦
            (run c).pl.ψ ((run c).pl.ofSlow 0 s) / (run c).pl.psi0 1)
          ((run c).pl.zOf 0) 0 ((run c).pl.slow 0 ((run c).pl.t 1)) ∧
        (run c).pl.zOf 0 0 = rsInit ((run c).pl.psi0 1) 0
            ((run c).pl.growth 1 ((run c).pl.manStart 1))
          (Real.tanh (Real.sqrt (b.kapC * p.A0) * (run c).pl.manStart 1) * (run c).pl.growth 1
            ((run c).pl.manStart 1))) ∧
      ContinuousOn (Tower.TowerData.landingFn flatScheme 0 (fun c ↦ (run c).pl))
            (Icc flatScheme.u0 rbD2)) :
    ∃ cstar : ControlMember flatScheme, cstar.D ∈ Icc rbZlo rbZhi ∧
      Tower.TowerData.landingFn flatScheme 0 (fun c ↦ (run c).pl) cstar.D = 0 ∧
      (∀ D, flatScheme.u0 ≤ D → D < cstar.D →
            0 < Tower.TowerData.landingFn flatScheme 0 (fun c ↦ (run c).pl) D) ∧
      (run cstar).pl.whatD 1 ((run cstar).pl.t 1) = 0 ∧
      (∀ u ∈ Ico ((run cstar).pl.manStart 1) ((run cstar).pl.t 1), 0 < (run cstar).pl.whatD 1 u) ∧
      (run cstar).pl.clock 0 ((run cstar).pl.t 1) ∈ Icc (2.12 : ℝ) 2.42 ∧
      (run cstar).pl.delta 0 ((run cstar).pl.t 1) ∈
            Icc (0.175 * (run cstar).pl.psi0 1) (0.311 * (run cstar).pl.psi0 1) ∧
      (run cstar).pl.psi0 1 * ‖(run cstar).pl.xiN 1 ((run cstar).pl.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7 ∧
      (run cstar).pl.slow 0 ((run cstar).pl.t 1) ≤ 3.8 ∧
      (run cstar).pl.t 1 - (run cstar).pl.manStart 1 ≤
            3.8 / ((run cstar).pl.psi0 1 * Real.sqrt (b.kapC * p.A0)) ∧
      0 < (run cstar).pl.growth 1 ((run cstar).pl.t 1) ∧
      ((run cstar).pl.xiN 1 ((run cstar).pl.t 1) =
            ((run cstar).pl.xiN 1 ((run cstar).pl.t 1) 1) • e 1 ∧
        0 < (run cstar).pl.xiN 1 ((run cstar).pl.t 1) 1) := by
  obtain ⟨hfam1, hdrive, hred, hcont⟩ := hfam
  obtain ⟨n147, nZZ, nD2, nD2b, n160, nblo, nbhi, hu0, hDhi⟩ := base_select_ring_aux_cellNums
  have hL : 2 ≤ p.firstFreeLength := hT₀.two_le
  have hland : ∀ c : Tower.ControlMember Tower.flatScheme,
      Tower.TowerData.landingFn Tower.flatScheme 0 (fun c ↦ (run c).pl) c.D =
        (run c).pl.whatD 1 ((run c).pl.t 1) := by
    intro c; unfold Tower.TowerData.landingFn; rw [dite_eq_left ⟨c.lo, c.le⟩]
  have hsign : ∀ c : Tower.ControlMember Tower.flatScheme, c.D ≤ rbD2 →
      (c.D ≤ rsZlo → 0 < (run c).pl.whatD 1 ((run c).pl.t 1)) ∧
      (c.D = rsZhi → (run c).pl.whatD 1 ((run c).pl.t 1) < 0) := by
    intro c hc
    obtain ⟨hb, hB, -, hr⟩ := hfam1 c hc
    obtain ⟨dR, hdR, hbx, hsol, hinit⟩ := hred c hc
    obtain ⟨_, hψpos, _, -, -, -, -, -, -, -, -, _, -, -, -, _, _, _, hzV, -, _, _, -, -⟩ :=
      base_select_ring_aux_scalars Cg b p (run c) hb hB
    obtain ⟨R, _, hbox, hy, _, hoft1, _, _, _, _, hlam, _, _⟩ :=
      base_select_ring_aux_dict g Pr Kop hK χ₀ hχ η Cg b p hL (run c) c hb hB hr (hdrive c hc)
        dR hdR hsol hinit
    have hDI : c.D ∈ Ioc 0 rbD2 := ⟨c.pos, hc⟩
    obtain ⟨hlo, hhi, -⟩ := base_select_ring_aux_cells hW hbox hdR εR ηR hbx hεR.2 hηR.2 R hDI hy
    have hVend : ((run c).pl.zOf 0 (R.sv + c.D)).V = ((run c).pl.psi0 1 * (run c).pl.levelScale 0) *
        (run c).pl.whatD 1 ((run c).pl.t 1) := by
      grind
    have hkpos : 0 < (run c).pl.psi0 1 * (run c).pl.levelScale 0 := mul_pos hψpos hlam
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have h := (hlo hz).1
      rw [hVend] at h
      exact pos_of_mul_pos_right h hkpos.le
    · have h := (hhi hz).1
      rw [hVend] at h
      by_contra hge
      push Not at hge
      exact absurd h (not_lt.2 (mul_nonneg hkpos.le hge))
  have hrsZhi_le : rsZhi ≤ Tower.flatScheme.Dhi := by rw [hDhi]; linarith
  have hu0_le : Tower.flatScheme.u0 ≤ rsZlo := by rw [hu0]; linarith
  obtain ⟨Dstar, hDI, hzero, hfirst⟩ := base_select_ring_aux_firstRoot
    (Tower.TowerData.landingFn Tower.flatScheme 0 (fun c ↦ (run c).pl))
      Tower.flatScheme.u0 rsZlo rsZhi rbD2 hcont
    hu0_le nZZ (by linarith)
    (fun D hD ↦ by
      have hD2 : D ≤ Tower.flatScheme.Dhi := by rw [hDhi]; linarith [hD.2]
      have h := (hsign ⟨D, hD.1, hD2⟩ (by change D ≤ rbD2; linarith [hD.2])).1 hD.2
      rwa [← hland ⟨D, hD.1, hD2⟩] at h)
    (by
      have h := (hsign ⟨rsZhi, by linarith, hrsZhi_le⟩ (by change rsZhi ≤ rbD2; linarith)).2 rfl
      rwa [← hland ⟨rsZhi, by linarith, hrsZhi_le⟩] at h)
  obtain ⟨cstar, hcstar⟩ : ∃ cstar : Tower.ControlMember Tower.flatScheme, cstar =
      ⟨Dstar, by linarith [hDI.1], by rw [hDhi]; linarith [hDI.2]⟩ := ⟨_, rfl⟩
  have hcD : cstar.D = Dstar := by rw [hcstar]
  have hcR : cstar.D ≤ rbD2 := by rw [hcD]; linarith [hDI.2]
  obtain ⟨hb, hB, _, hr⟩ := hfam1 cstar hcR
  obtain ⟨dR, hdR, hbx, hsol, hinit⟩ := hred cstar hcR
  obtain ⟨_, hψpos, hψle, hσ, _, hmspos, hσms, _, _, _, hϖ, hϖpos, _, hx, _, hzC, hzΦ, hzΘ, hzV,
      hclock, _, hsof, _, hslow⟩ :=
    base_select_ring_aux_scalars Cg b p (run cstar) hb hB
  obtain ⟨R, hRx, hbox, hy, hSD, hoft1, hmt, _, hψt1, hCpos, hlam, hkhat, hψb⟩ :=
    base_select_ring_aux_dict g Pr Kop hK χ₀ hχ η Cg b p hL (run cstar) cstar hb hB hr
      (hdrive cstar hcR) dR hdR hsol hinit
  have hDI0 : cstar.D ∈ Ioc 0 rbD2 := ⟨cstar.pos, hcR⟩
  have hDZ : cstar.D ∈ Icc rsZlo rsZhi :=
    ⟨by rw [hcD]; exact hDI.1.le, by rw [hcD]; exact hDI.2.le⟩
  obtain ⟨-, -, hwin⟩ := base_select_ring_aux_cells hW hbox hdR εR ηR hbx hεR.2 hηR.2 R hDI0 hy
  obtain ⟨_, hΦw, hCw, hδw, hS4⟩ := hwin hDZ
  have hDI0s : cstar.D ∈ Ioc 0 rsD2 := ⟨cstar.pos, by rw [hcD]; linarith [hDI.2]⟩
  have hwpos : 0 < Real.tanh (Real.sqrt (b.kapC * p.A0) * (run cstar).pl.manStart 1) := by
    rw [hσms, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
  obtain ⟨hVdec, hVpre⟩ := base_select_ring_aux_Vmono hW hbox hwpos hdR εR ηR hbx hεR.2
      hηR.2 R hDI0s hy
  obtain ⟨Ce, hCe⟩ : ∃ Ce : ℝ, Ce = ((run cstar).pl.zOf 0 (R.sv + cstar.D)).C := ⟨_, rfl⟩
  rw [← hCe] at hCw hδw hψt1 hCpos
  have hzero' : (run cstar).pl.whatD 1 ((run cstar).pl.t 1) = 0 := by
    rw [← hland cstar, hcD]; exact hzero
  have hVend : ((run cstar).pl.zOf 0 (R.sv + cstar.D)).V = 0 := by rw [hzV, hoft1, hzero', mul_zero]
  have ht1I : (run cstar).pl.t 1 ∈ Icc 0 ((run cstar).pl.t 1) := ⟨by linarith [hmspos, hmt], le_rfl⟩
  obtain ⟨hkpos1, hk1⟩ := hkhat ((run cstar).pl.t 1) ht1I
  have hCend : (run cstar).pl.childC 0 ((run cstar).pl.t 1) = Ce := by rw [hCe, hzC, hoft1]
  have hCt1pos : 0 < (run cstar).pl.childC 0 ((run cstar).pl.t 1) := by rw [hCend]; exact hCpos
  have hΘend : ((run cstar).pl.zOf 0 (R.sv + cstar.D)).Θ =
      (run cstar).pl.growth 1 ((run cstar).pl.t 1) := by rw [hzΘ, hoft1]
  have hGpos : 0 < (run cstar).pl.growth 1 ((run cstar).pl.t 1) := by grind
  have hδ : (run cstar).pl.delta 0 ((run cstar).pl.t 1) =
      Real.arctan ((run cstar).pl.psi0 1 / (run cstar).pl.childC 0 ((run cstar).pl.t 1)) :=
    Tower.theoremH_landing_in_W_aux_delta (run cstar).pl 0 ((run cstar).pl.t 1) hψpos hkpos1 hCt1pos
  refine ⟨cstar, ⟨by rw [hcD]; linarith [hDI.1], by rw [hcD]; linarith [hDI.2]⟩,
      by rw [hcD]; exact hzero,
    fun D hD1 hD2 ↦ hfirst D hD1 (by rw [hcD] at hD2; exact hD2), hzero', ?_, ?_, ?_, ?_,
      ?_, ?_, hGpos, ?_⟩
  · intro u hu
    have hs0 : 0 ≤ (run cstar).pl.slow 0 u := by
      rw [hslow]; exact mul_nonneg hϖpos.le (by linarith [hu.1])
    have hs1 : (run cstar).pl.slow 0 u < R.sv + cstar.D := by
      rw [hSD, hslow, hslow]
      exact mul_lt_mul_of_pos_left (by linarith [hu.2]) hϖpos
    have hu' : (run cstar).pl.ofSlow 0 ((run cstar).pl.slow 0 u) = u := hsof u
    have hV : 0 < ((run cstar).pl.zOf 0 ((run cstar).pl.slow 0 u)).V := by
      rcases le_or_gt ((run cstar).pl.slow 0 u) R.sv with h1 | h1
      · have := hVpre ((run cstar).pl.slow 0 u) ⟨hs0, h1⟩; rwa [hRx] at this
      · have := hVdec ((run cstar).pl.slow 0 u) ⟨h1.le, hs1⟩; rw [hVend] at this; exact this
    rw [hzV, hu', mul_assoc] at hV
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hV hψpos.le) hlam.le
  · rw [hclock, ← hoft1, ← hzΦ]; exact hΦw
  · rw [hδ, hCend]
    constructor
    · have := mul_le_mul_of_nonneg_right hδw.1 hψpos.le
      rwa [div_mul_cancel₀ _ hψpos.ne'] at this
    · have := mul_le_mul_of_nonneg_right hδw.2 hψpos.le
      rwa [div_mul_cancel₀ _ hψpos.ne'] at this
  · rw [Tower.theoremH_landing_in_W_aux_stretch (run cstar).pl 0
        ((run cstar).pl.t 1) hψpos hkpos1, hCend]
    obtain ⟨ψ, hψe⟩ : ∃ ψ : ℝ, (run cstar).pl.psi0 1 = ψ := ⟨_, rfl⟩
    obtain ⟨kh, hkhe⟩ : ∃ kh : ℝ, (run cstar).pl.khat 0 ((run cstar).pl.t 1) = kh := ⟨_, rfl⟩
    rw [hψe] at hψpos hψle
    rw [hψe, hkhe]
    rw [hkhe] at hk1
    have hC1 := hCw.1
    have hC2 := hCw.2
    have hCp : 0 ≤ Ce := by linarith
    have hkl : 1 - 1e-4 ≤ kh := by linarith [(abs_le.1 hk1).1]
    have hku : kh ≤ 1 + 1e-4 := by linarith [(abs_le.1 hk1).2]
    have hsq_lo : Ce ≤ Real.sqrt (Ce ^ 2 + ψ ^ 2) := by
      calc Ce = Real.sqrt (Ce ^ 2) := (Real.sqrt_sq hCp).symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hsq_hi : Real.sqrt (Ce ^ 2 + ψ ^ 2) ≤ Ce + ψ := by
      have h2 : 0 ≤ 2 * Ce * ψ := by positivity
      calc Real.sqrt (Ce ^ 2 + ψ ^ 2)
          ≤ Real.sqrt ((Ce + ψ) ^ 2) := Real.sqrt_le_sqrt (by rw [add_sq]; linarith)
        _ = Ce + ψ := Real.sqrt_sq (by linarith)
    have hsq_nn : 0 ≤ Real.sqrt (Ce ^ 2 + ψ ^ 2) := Real.sqrt_nonneg _
    constructor
    · calc (3.2 : ℝ) ≤ (1 - 1e-4) * 3.90 := by norm_num
        _ ≤ kh * Real.sqrt (Ce ^ 2 + ψ ^ 2) :=
          mul_le_mul hkl (hC1.trans hsq_lo) (by norm_num) (by linarith)
    · calc kh * Real.sqrt (Ce ^ 2 + ψ ^ 2) ≤
            (1 + 1e-4) * (Ce + ψ) := mul_le_mul hku hsq_hi hsq_nn (by norm_num)
        _ ≤ (1 + 1e-4) * (4.10 + 1 / 100) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        _ ≤ 5.7 := by norm_num
  · rw [← hSD]; exact hS4
  · have hpos : 0 < (run cstar).pl.psi0 1 * Real.sqrt (b.kapC * p.A0) :=
      mul_pos hψpos (by rw [hσ]; positivity)
    rw [le_div_iff₀ hpos]
    have : ((run cstar).pl.t 1 - (run cstar).pl.manStart 1) *
        ((run cstar).pl.psi0 1 * Real.sqrt (b.kapC * p.A0)) =
        (run cstar).pl.slow 0 ((run cstar).pl.t 1) := by
      grind
    rw [this, ← hSD]; exact hS4
  · have ha : (run cstar).pl.xiN 0 ((run cstar).pl.t 1) ≠ 0 := by
      intro h
      have := (hx ((run cstar).pl.t 1)).2
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hb' : (run cstar).pl.xiN 1 ((run cstar).pl.t 1) ≠ 0 := (hψb ((run cstar).pl.t 1) ht1I).2
    have hψpi : |(run cstar).pl.ψ ((run cstar).pl.t 1)| < Real.pi :=
      lt_of_le_of_lt (hψb ((run cstar).pl.t 1) ht1I).1 (by linarith [Real.pi_gt_three])
    exact Tower.theoremH_landing_in_W_aux_vert (run cstar).pl 0 ((run cstar).pl.t 1) ha hb'
      (by rw [Tower.base_select_aux_tau (run cstar).pl _ hψpi, hψt1, hδ, hCend])

end EulerBlowup.Ring.Tower
