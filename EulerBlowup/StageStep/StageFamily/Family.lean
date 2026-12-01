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
import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.StageStep.NextStage.StageFamily
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.GrowthTailRing.GrowthTail.FlatManoeuvre
import EulerBlowup.StageStep.StepRecordsR.Suppliers
import EulerBlowup.StageStep.NextStage.ChainPde.RowsAndStretching
import EulerBlowup.StageStep.NextStage.FreeWindow
import EulerBlowup.StageStep.NextStage.RunDressed.Manoeuvre

import EulerBlowup.StageStep.StageFamily.Family.Agreement
public import EulerBlowup.StageStep.StageFamily.SeededFamily

/-!
# The stage family hypothesis of the ring tower

We prove `hfam_of_Lr`, the family hypothesis of the ring tower: from the threshold hypotheses and
the state of the tower at a stage, every hump length gives a stage run, the runs agree before the
crossing and their gains stay within the caps. The cap of the gain glues the reference growth up to
slow time `8/5` with the manoeuvre tail and the hold plateau: the growth of layer `k + 1` stays
below `e^(1/2) e^(Λ*)`, where `Λ*` is the log growth of the reference run at `8/5`
(`hfam_of_Lr_aux_capG_LamStar`). The admissibility of the next layer parameters and the agreement of
the runs before slow time `8/5` are in `EulerBlowup.StageStep.StageFamily.Family.Agreement`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer

/-- With nonnegative `a_c` and drive, the growth of layer `k + 1` increases on `[t_k, w]`. -/
private theorem hfam_of_Lr_aux_windowMono {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T T' : TowerData g κc Pr)
    (k : ℕ) (hA : T.AgreesUpTo T' k) (τ' : ℝ) (hτ : T.pl.t k < τ')
    (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) τ'))
    (hK : T'.IsKinOnRing (k + 1) τ' R)
    (hμ : ContinuousOn (T'.nbg (k + 1) τ').mu (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ))
    (w : ℝ) (hw : w ≤ τ') (hac : ∀ t' ∈ Ioo (T.pl.t k) w, 0 ≤ R.ac t')
    (hWd : ∀ t' ∈ Ioo (T.pl.t k) w, 0 ≤ T'.pl.whatD (k + 1) t') :
    MonotoneOn (T'.pl.growth (k + 1)) (Icc (T.pl.t k) w) := by
  obtain ⟨hGc, -, hder, -, -⟩ := childR_window_kinematics T T' k hA τ' hτ R hK hμ w hw
  have hσ : 0 ≤ (T'.nbg (k + 1) τ').sigma κc := by
    unfold Layer.Background.sigma; exact Real.sqrt_nonneg _
  exact ReducedSystem.monotoneOn_of_hasDerivAt_nonneg hGc (fun t ht ↦ (hder t ht).1) fun t ht ↦
      mul_nonneg (mul_nonneg hσ (hac t ht)) (hWd t ht)

/-- `slow k` is monotone when the slow rate is nonnegative. -/
private theorem hfam_of_Lr_aux_slow_mono {κc : ℝ} {Pr : Profiles}
    {P : BoussinesqBlowup.Tower.TowerData κc Pr} {k : ℕ} (hϖ : 0 ≤ P.varpiS k) :
    Monotone (P.slow k) := fun _ _ h ↦ mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hϖ

/-- `ofSlow k` is monotone when the slow rate is positive. -/
private theorem hfam_of_Lr_aux_ofSlow_mono {κc : ℝ} {Pr : Profiles}
    {P : BoussinesqBlowup.Tower.TowerData κc Pr} {k : ℕ} (hϖ : 0 < P.varpiS k) :
    Monotone (P.ofSlow k) := fun _ _ h ↦
  (add_le_add_iff_left _).2 (div_le_div_of_nonneg_right h hϖ.le)

/-- Before a crossing the reduced run of layer `k + 1` is a dressed pre-crossing run from a box
point. -/
private theorem hfam_of_Lr_aux_capG_pre19 {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (hW : LandingWindowsW)
    (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cn : ℝ → ℝ) (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme)
    (hcD : c.D ≤ if k = 1 then rbD2 else rsD2)
    (βnext Λnext aPrevNext w : ℝ) (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext w)
    (hreg : T'.RunRegular k w)
    (hms : T'.pl.manStart (k + 1) ≤ w)
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ8 : T'.pl.psi0 (k + 1) ≤ 1 / 800)
    (hU4 : T'.pl.slow k w ≤ 4)
    (hpos : ∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u)
    (hdress : ∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
      (2 ≤ k → d.InRealizedSmallBox) ∧
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
        T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1)) (T'.pl.zOf k) 0 (T'.pl.slow k w))
    (hCpost : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) w,
      (∃ s' ∈ Icc 0 (T'.pl.slow k u),
        BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s')
        (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
      T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ T'.pl.childC k u)
    (hratio : T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
      T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∈ Icc (0 : ℝ) (3 / 2))
    (hS19 : T'.pl.slow k w < 1.899) :
    ∃ (c₀ Θ₀ wb : ℝ) (_ : IsBoxPoint (T'.pl.psi0 (k + 1)) c₀ Θ₀ wb) (d : ReducedSystem.Dressing)
        (_ : d.IsC1) (_ : k = 1 → d.InRealizedBigBox) (_ : 2 ≤ k → d.InRealizedSmallBox),
        ∃ R : ReducedSystem.DressedPreCrossingRun (T'.pl.psi0 (k + 1)) c₀ Θ₀ wb flatControl d,
            (∀ s ∈ Icc 0 (T'.pl.slow k w), R.x s = T'.pl.zOf k s) ∧ T'.pl.slow k w ≤ R.sv ∧
            (∀ s ∈ Icc 0 (T'.pl.slow k w), 0 < (R.x s).Θ) := by
  have hψ100 : T'.pl.psi0 (k + 1) ≤ 1 / 100 := hψ8.trans (by norm_num)
  set ψ₀ := T'.pl.psi0 (k + 1) with hψdef
  set ms := T'.pl.manStart (k + 1) with hmsdef
  set S := T'.pl.slow k w with hSdef
  set c₀ : ℝ := Tower.TowerData.entryXOf (k + 1) with hc₀
  set Θ₀ : ℝ := T'.pl.growth (k + 1) ms with hΘ₀def
  set wb : ℝ := T'.pl.levelScale k * T'.pl.whatD (k + 1) ms / T'.pl.growth (k + 1) ms with hwbdef
  have htkms : T.pl.t k ≤ ms := (hrun.2.2.2.2.1).le
  have ht0 : 0 ≤ T.pl.t k := sfR_book_aux_t_nonneg hSR k le_rfl
  have hΘ₀ : 0 < Θ₀ := hpos _ ⟨htkms, hms⟩
  have hX01 : c₀ ∈ Icc (0 : ℝ) 1 := by
    rw [hc₀]; unfold Tower.TowerData.entryXOf; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hbox : IsBoxPoint ψ₀ c₀ Θ₀ wb :=
    ⟨⟨hψ₀, hψ100, hX01, hratio, InBox.cell_of_le hψ₀ hψ8 hX01.2⟩, hΘ₀⟩
  obtain ⟨d, hd1, hbig, hsmall, hsol⟩ := hdress
  have hRB : d.InRealizedBigBox := by
    rcases Nat.lt_or_ge k 2 with h | h
    · exact hbig (by omega)
    · exact growth_tail_ring_aux_box (hsmall h)
  have hcD' : c.D ≤ rbD2 := by
    by_cases h1 : k = 1
    · rw [ite_eq_left h1] at hcD; exact hcD
    · rw [ite_eq_right h1] at hcD; exact hcD.trans (by unfold rsD2 rbD2; norm_num)
  have hof_mono := hfam_of_Lr_aux_ofSlow_mono hϖ
  have hof0 : T'.pl.ofSlow k 0 = ms := by unfold Tower.TowerData.ofSlow; rw [zero_div, add_zero]
  have hS0 : 0 ≤ S := mul_nonneg hϖ.le (sub_nonneg.2 hms)
  have hofI : ∀ s ∈ Icc 0 S, T'.pl.ofSlow k s ∈ Icc ms w := fun s hs ↦
    ⟨by rw [← hof0]; exact hof_mono hs.1,
      by rw [← Tower.landing_continuous_aux_clock _ _ hϖ.ne' w]; exact hof_mono hs.2⟩
  have hzC : ∀ s, (T'.pl.zOf k s).C = T'.pl.childC k (T'.pl.ofSlow k s) := fun s ↦ by
    simp [Tower.TowerData.zOf, St.C]
  have hzΘpos : ∀ s ∈ Icc 0 S, 0 < (T'.pl.zOf k s).Θ := fun s hs ↦ by
    rw [growth_tail_ring_aux_zOf]; exact hpos _ ⟨htkms.trans (hofI s hs).1, (hofI s hs).2⟩
  have hsvc := manR_dressed_s_tr_2_aux_svc (K := K) (hK := hK) (χ₀ := χ₀) (hχ := hχ) (η := η)
      (b := b) (T := T) (k := k) (Cn := Cn)
    (βnext := βnext) (Λnext := Λnext) (aPrevNext := aPrevNext) (c := c) (T' := T')
      (t₁ := w) hk hSR hrun hreg hϖ hψ₀ hψ100 hΘ₀ hU4
    d hd1 hbig hsmall hsol
  obtain ⟨sv, σv, hsv0, _, hz0, _, hsolpre, hbefore, hpost, hnox⟩ :=
    theoremHR_runDressed_aux_preCrossing K hK χ₀ hχ η Cn b T T' k c βnext Λnext aPrevNext w hSR hrun
      hreg hϖ hψ₀ hΘ₀ hsvc (by linarith) w
      ⟨hms, le_rfl⟩ d hd1 hsol
  refine ⟨c₀, Θ₀, wb, hbox, d, hd1, hbig, hsmall, ?_⟩
  have hGne : T'.pl.growth (k + 1) ms ≠ 0 := by rw [← hΘ₀def]; exact hΘ₀.ne'
  have hwbΘ : wb * Θ₀ = T'.pl.levelScale k * T'.pl.whatD (k + 1) ms := by grind
  have hSsv : S < sv := by
    by_contra hle
    push Not at hle
    obtain ⟨hbef, hcross, -, hsv1, hσv, ⟨R, hRx, hRsv⟩, hctlOT, hsolOT⟩ := hpost hle
    have hD0 : 0 < c.D := c.pos
    set S' := min S (sv + c.D) with hS'def
    have hsvS' : sv ≤ S' := le_min hle (by linarith)
    have hS'S : S' ≤ S := min_le_left _ _
    have hcrossZ : BoussinesqBlowup.overTilt ψ₀ (flatControl sv) (T'.pl.zOf k sv).C = 1 := by
      rw [hzC]; exact hcross
    have hCpostS : ∀ s ∈ Icc sv S', ψ₀ / Real.tan ψ₀ ≤ (T'.pl.zOf k s).C := by
      intro s hs
      have hsI : s ∈ Icc 0 S := ⟨hsv0.le.trans hs.1, hs.2.trans hS'S⟩
      rw [hzC]
      refine hCpost _ (hofI s hsI) ⟨sv, ⟨hsv0.le, ?_⟩, hcross⟩
      rw [slow_ofSlow hϖ.ne']; exact hs.1
    have hpre := dressedPrefix_facts_at hW ψ₀ c₀ Θ₀ wb hbox d hd1 hRB (T'.pl.zOf k) S' sv σv c.D
        (le_min hS0 (by linarith)) hsv0 hD0 hcD'
      (by rw [hz0, hwbΘ])
      (by rw [min_eq_right hsvS']; rw [min_eq_right hle] at hsolpre; exact hsolpre)
      (by rw [min_eq_right hsvS']; intro s hs; rw [min_eq_right hle] at hbefore; exact hbefore s hs)
      (fun _ ↦ ⟨hcrossZ, hsv1, hσv, ⟨R, hRx, hRsv⟩, by grind⟩)
      (fun _ ↦ min_le_right _ _) hCpostS
    have hsvI := (hpre.2.2.2.2.1 hsvS').2.2.2.2.1
    linarith [hsvI.1, hsvS'.trans hS'S]
  obtain ⟨R, hR1, -⟩ := ReducedSystem.flat_preCrossingRun_exists_dressed ψ₀ c₀ Θ₀ wb
      hbox.1 hΘ₀ d hd1
    (fun s ↦ ⟨hRB.eps1 s, hRB.eps2 s, hRB.eps3 s⟩) hRB.lam (fun s ↦ (hRB.eta s).trans (by norm_num))
  have hmin : min S sv = S := min_eq_left hSsv.le
  rw [hmin] at hsolpre
  have hinit : T'.pl.zOf k 0 = R.x 0 := by rw [R.init, hz0, hwbΘ]
  have huniq : ∀ T₁, T₁ ≤ S → T₁ ≤ R.sv → EqOn (T'.pl.zOf k) R.x (Icc 0 T₁) := fun T₁ h1 h2 ↦
    hfam_of_Lr_aux_preUnique ψ₀ hψ₀ d hRB _ _ T₁
      ⟨hsolpre.1.mono (Icc_subset_Icc le_rfl h1), fun s hs ↦ hsolpre.2 s ⟨hs.1, hs.2.trans_le h1⟩⟩
      ⟨R.solves.1.mono (Icc_subset_Icc le_rfl h2), fun s hs ↦
        R.solves.2 s ⟨hs.1, hs.2.trans_le h2⟩⟩ hinit
  have hSle : S ≤ R.sv := by
    by_contra hlt
    push Not at hlt
    have heq := huniq R.sv hlt.le le_rfl ⟨R.sv_pos.le, le_rfl⟩
    have h1 := R.crossing
    rw [← heq, hzC] at h1
    have h2 := hnox hSsv R.sv ⟨R.sv_pos.le, hlt.le⟩
    linarith
  have heqS := huniq S le_rfl hSle
  refine ⟨R, fun s hs ↦ (heqS hs).symm, hSle, fun s hs ↦ ?_⟩
  rw [← heqS hs]; exact hzΘpos s hs

/-- Up to a time `ms` with nonnegative coefficients, the growth of layer `k + 1` is at least 1 with
nonnegative drive and at most its value at `ms`. -/
private theorem hfam_of_Lr_aux_windowLeEnd {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T T' : TowerData g κc Pr) (k : ℕ) (hA : T.AgreesUpTo T' k) (τ' : ℝ)
    (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) τ'))
    (hK : T'.IsKinOnRing (k + 1) τ' R)
    (hμ : ContinuousOn (T'.nbg (k + 1) τ').mu (Icc (T'.nbg (k + 1) τ').tIn (T'.nbg (k + 1) τ').τ))
    (ms : ℝ) (hms : T.pl.t k < ms) (hmsτ : ms ≤ τ') (hσ : 0 < (T'.nbg (k + 1) τ').sigma κc)
    (hrows : ∀ u ∈ Ioo (T.pl.t k) ms, 0 < R.ac u ∧ 0 < R.bc u) :
    (∀ u ∈ Icc (T.pl.t k) ms, 1 ≤ T'.pl.growth (k + 1) u ∧ 0 ≤ T'.pl.whatD (k + 1) u) ∧
    ∀ u ∈ Icc (T.pl.t k) ms, T'.pl.growth (k + 1) u ≤ T'.pl.growth (k + 1) ms := by
  have hτ : T.pl.t k < τ' := hms.trans_le hmsτ
  obtain ⟨hGc, hWc, hder, hG1, hW0⟩ := childR_window_kinematics T T' k hA τ' hτ R hK hμ ms hmsτ
  have hfloor := childR_growth_floor_pre (T'.pl.growth (k + 1)) (T'.pl.whatD (k + 1))
    (fun t ↦ (T'.nbg (k + 1) τ').sigma κc * R.ac t) (fun t ↦ (T'.nbg (k + 1) τ').sigma κc * R.bc t)
      (T.pl.t k) ms hms hGc hWc
    (fun t ht ↦ (hder t ht).1) (fun t ht ↦ (hder t ht).2) (fun t ht ↦ mul_pos hσ (hrows t ht).1)
      (fun t ht ↦ mul_pos hσ (hrows t ht).2) hG1 hW0
  have hmono := hfam_of_Lr_aux_windowMono T T' k hA τ' hτ R hK hμ ms hmsτ
      (fun t ht ↦ (hrows t ht).1.le)
    (fun t ht ↦ (hfloor t (Ioo_subset_Icc_self ht)).2)
  exact ⟨hfloor, fun u hu ↦ hmono hu ⟨hms.le, le_rfl⟩ hu.2⟩

/-- A log-growth bound in slow time after `8/5` gives the same bound in real time after
`ofSlow(8/5)`. -/
private theorem hfam_of_Lr_aux_capG_tail_u {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr)
    (k : ℕ) (w R : ℝ) (hϖ : 0 < T'.pl.varpiS k)
    (htail : ∀ s ∈ Icc (8 / 5 : ℝ) (T'.pl.slow k w),
      Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k s)) ≤
        Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5))) + R) :
    ∀ u ∈ Icc (T'.pl.ofSlow k (8 / 5)) w,
      Real.log (T'.pl.growth (k + 1) u) ≤
        Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5))) + R := by
  intro u hu
  have h := htail _ ⟨by simpa only [slow_ofSlow hϖ.ne'] using
    hfam_of_Lr_aux_slow_mono hϖ.le hu.1, hfam_of_Lr_aux_slow_mono hϖ.le hu.2⟩
  rwa [Tower.landing_continuous_aux_clock _ _ hϖ.ne'] at h

/-- Along a reference pre-crossing run, the growth of layer `k + 1` up to slow time `8/5` is at most
its value at `8/5`. -/
private theorem hfam_of_Lr_aux_capG_refMono {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T₀ : TowerData g κc Pr)
    (k : ℕ) (hk : 1 ≤ k) (tk : ℝ) (hϖ : 0 < T₀.pl.varpiS k)
    (hwin : ∀ u ∈ Icc tk (T₀.pl.manStart (k + 1)), T₀.pl.growth (k + 1) u ≤
      T₀.pl.growth (k + 1) (T₀.pl.manStart (k + 1)))
    (c₀ Θ₀ wb : ℝ) (hbox : IsBoxPoint (T₀.pl.psi0 (k + 1)) c₀ Θ₀ wb)
    (d : ReducedSystem.Dressing) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (R : ReducedSystem.DressedPreCrossingRun (T₀.pl.psi0 (k + 1)) c₀ Θ₀ wb flatControl d)
    (htraj : ∀ s ∈ Icc 0 (8 / 5 : ℝ), R.x s = T₀.pl.zOf k s) (hS : (8 / 5 : ℝ) ≤ R.sv)
    (hΘpos : ∀ s ∈ Icc 0 (8 / 5 : ℝ), 0 < (R.x s).Θ) :
    ∀ u ∈ Icc tk (T₀.pl.ofSlow k (8 / 5)), T₀.pl.growth (k + 1) u ≤
      T₀.pl.growth (k + 1) (T₀.pl.ofSlow k (8 / 5)) := by
  have hmono := growth_tail_ring_aux_preMono T₀ k hk c₀ Θ₀ wb hbox d hbig hsmall R
      (8 / 5) htraj hS hΘpos
  have hof0 : T₀.pl.ofSlow k 0 = T₀.pl.manStart (k + 1) := by unfold Tower.TowerData.ofSlow; simp
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (8 / 5) := ⟨le_rfl, by norm_num⟩
  have h85 : (8 / 5 : ℝ) ∈ Icc (0 : ℝ) (8 / 5) := ⟨by norm_num, le_rfl⟩
  intro u hu
  rcases le_or_gt u (T₀.pl.manStart (k + 1)) with hle | hgt
  · have h1 := hwin u ⟨hu.1, hle⟩
    have h2 : T₀.pl.growth (k + 1) (T₀.pl.ofSlow k 0) ≤
        T₀.pl.growth (k + 1) (T₀.pl.ofSlow k (8 / 5)) := hmono h0 h85 (by norm_num)
    rw [hof0] at h2; exact h1.trans h2
  · have hs0 : 0 ≤ T₀.pl.slow k u := mul_nonneg hϖ.le (sub_nonneg.2 hgt.le)
    have hs1 : T₀.pl.slow k u ≤ 8 / 5 :=
      (hfam_of_Lr_aux_slow_mono hϖ.le hu.2).trans_eq (slow_ofSlow hϖ.ne' _)
    simpa only [Tower.landing_continuous_aux_clock _ _ hϖ.ne'] using
      hmono ⟨hs0, hs1⟩ h85 hs1

/-- Combining the manoeuvre tail with the hold plateau: the log growth rises by at most `1/2` after
`8/5`. -/
private theorem hfam_of_Lr_aux_capG_tail_combine (G : ℝ → ℝ) (SD S P : ℝ) (h85 : 8 / 5 ≤ SD)
    (hat : ∀ s ∈ Icc (8 / 5 : ℝ) (min S SD), Real.log (G s) ≤ Real.log (G (8 / 5)) + 9 / 20)
    (hplat : SD ≤ S → ∀ s ∈ Icc SD S, Real.log (G s) ≤ Real.log (G SD) + P) (hP : P ≤ 1 / 20) :
    ∀ s ∈ Icc (8 / 5 : ℝ) S, Real.log (G s) ≤ Real.log (G (8 / 5)) + 1 / 2 := by grind

/-- Gluing the growth cap: with `Λ* = log growth(8/5)` of the reference run and a tail bound `R`,
the growth of layer `k + 1` stays below `e^R e^(Λ*)` on `[t_k, w]`. -/
private theorem hfam_of_Lr_aux_capG_glue {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T₀ T' : TowerData g κc Pr)
    (k : ℕ) (Λs tk w R : ℝ) (hR : 0 ≤ R)
    (hΛs : Λs = Real.log (T₀.pl.growth (k + 1) (T₀.pl.ofSlow k (8 / 5))))
    (hpos85 : 0 < T₀.pl.growth (k + 1) (T₀.pl.ofSlow k (8 / 5)))
    (htk85 : tk ≤ T₀.pl.ofSlow k (8 / 5))
    (hmono₀ : ∀ u ∈ Icc tk (T₀.pl.ofSlow k (8 / 5)), T₀.pl.growth (k + 1) u ≤
      T₀.pl.growth (k + 1) (T₀.pl.ofSlow k (8 / 5)))
    (hagree : ∀ u ∈ Icc tk (min (T₀.pl.ofSlow k (8 / 5)) (min w (T'.pl.ofSlow k (8 / 5)))),
      T'.pl.growth (k + 1) u = T₀.pl.growth (k + 1) u)
    (hclock : (T₀.pl.ofSlow k (8 / 5) ≤ w ∨ T'.pl.ofSlow k (8 / 5) ≤ w) → T'.pl.ofSlow k (8 / 5) =
      T₀.pl.ofSlow k (8 / 5))
    (htail : T'.pl.ofSlow k (8 / 5) ≤ w → ∀ u ∈ Icc (T'.pl.ofSlow k (8 / 5)) w,
      Real.log (T'.pl.growth (k + 1) u) ≤
        Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5))) + R)
    (hposT : ∀ u ∈ Icc tk w, 0 < T'.pl.growth (k + 1) u) :
    ∀ u ∈ Icc tk w, T'.pl.growth (k + 1) u ≤ Real.exp R * Real.exp Λs := by
  set τ₀ := T₀.pl.ofSlow k (8 / 5)
  set τ' := T'.pl.ofSlow k (8 / 5)
  have hexpΛ : Real.exp Λs = T₀.pl.growth (k + 1) τ₀ := by rw [hΛs, Real.exp_log hpos85]
  have hR1 : (1 : ℝ) ≤ Real.exp R := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 hR
  intro u hu
  rcases le_or_gt u (min τ' τ₀) with hle | hgt
  · have h1 : T'.pl.growth (k + 1) u = T₀.pl.growth (k + 1) u :=
      hagree u ⟨hu.1, le_min (hle.trans (min_le_right _ _))
        (le_min hu.2 (hle.trans (min_le_left _ _)))⟩
    have h2 : T₀.pl.growth (k + 1) u ≤ Real.exp Λs := by
      rw [hexpΛ]; exact hmono₀ u ⟨hu.1, hle.trans (min_le_right _ _)⟩
    calc T'.pl.growth (k + 1) u = T₀.pl.growth (k + 1) u := h1
      _ ≤ 1 * Real.exp Λs := by rw [one_mul]; exact h2
      _ ≤ Real.exp R * Real.exp Λs := mul_le_mul_of_nonneg_right hR1 (Real.exp_pos _).le
  · have hor : τ₀ ≤ w ∨ τ' ≤ w := by grind
    have heq : τ' = τ₀ := hclock hor
    have hτu : τ' < u := by rw [heq]; rw [heq, min_self] at hgt; exact hgt
    have hτw : τ' ≤ w := hτu.le.trans hu.2
    have h85T : T'.pl.growth (k + 1) τ' = Real.exp Λs := by grind
    have hposu : 0 < T'.pl.growth (k + 1) u := hposT u hu
    have hlog := htail hτw u ⟨hτu.le, hu.2⟩
    rw [h85T, Real.log_exp] at hlog
    calc T'.pl.growth (k + 1) u =
          Real.exp (Real.log (T'.pl.growth (k + 1) u)) := (Real.exp_log hposu).symm
      _ ≤ Real.exp (Λs + R) := Real.exp_le_exp.2 hlog
      _ = Real.exp R * Real.exp Λs := by rw [Real.exp_add, mul_comm]

/-- Cap of the gain: along the run the growth of layer `k + 1` stays below `e^(1/2) e^(Λ*)`, where
`Λ*` is the log growth at slow time `8/5` of the reference run. -/
private theorem hfam_of_Lr_aux_capG_LamStar {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (hW : LandingWindowsW)
    (T₀ T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme) (Λs tk w : ℝ)
    (hΛs : Λs = Real.log (T₀.pl.growth (k + 1) (T₀.pl.ofSlow k (8 / 5))))
    (hpos85 : 0 < T₀.pl.growth (k + 1) (T₀.pl.ofSlow k (8 / 5)))
    (htk85 : tk ≤ T₀.pl.ofSlow k (8 / 5))
    (hmono₀ : ∀ u ∈ Icc tk (T₀.pl.ofSlow k (8 / 5)), T₀.pl.growth (k + 1) u ≤
      T₀.pl.growth (k + 1) (T₀.pl.ofSlow k (8 / 5)))
    (hagree : ∀ u ∈ Icc tk (min (T₀.pl.ofSlow k (8 / 5)) (min w (T'.pl.ofSlow k (8 / 5)))),
      T'.pl.growth (k + 1) u = T₀.pl.growth (k + 1) u)
    (hclock : (T₀.pl.ofSlow k (8 / 5) ≤ w ∨ T'.pl.ofSlow k (8 / 5) ≤ w) → T'.pl.ofSlow k (8 / 5) =
      T₀.pl.ofSlow k (8 / 5))
    (hϖ : T'.pl.ofSlow k (8 / 5) ≤ w → 0 < T'.pl.varpiS k) (hψ800 : T'.pl.psi0 (k + 1) ≤ 1 / 800)
    (hposT : ∀ u ∈ Icc tk w, 0 < T'.pl.growth (k + 1) u)
    (hpro : T'.pl.ofSlow k (8 / 5) ≤ w →
      ∃ (c₀ Θ₀ wb : ℝ) (_ : IsBoxPoint (T'.pl.psi0 (k + 1)) c₀ Θ₀ wb) (d : ReducedSystem.Dressing)
        (_ : d.IsC1) (_ : k = 1 → d.InRealizedBigBox) (_ : 2 ≤ k → d.InRealizedSmallBox),
        (∃ R : ReducedSystem.DressedPreCrossingRun (T'.pl.psi0 (k + 1)) c₀ Θ₀ wb flatControl d,
            (∀ s ∈ Icc 0 (T'.pl.slow k w), R.x s = T'.pl.zOf k s) ∧ T'.pl.slow k w ≤ R.sv ∧
            (∀ s ∈ Icc 0 (T'.pl.slow k w), 0 < (R.x s).Θ)) ∨
        (∃ M : ReducedSystem.FlatManoeuvre (T'.pl.psi0 (k + 1)) c₀ Θ₀ wb d, M.D =
          c.D ∧ 8 / 5 ≤ M.SD ∧
            (∀ s ∈ Icc 0 (min (T'.pl.slow k w) M.SD), M.traj s = T'.pl.zOf k s) ∧
            (∀ s ∈ Icc 0 (min (T'.pl.slow k w) M.SD), 0 < (M.traj s).Θ) ∧
            (M.SD ≤ T'.pl.slow k w → ∀ s ∈ Icc M.SD (T'.pl.slow k w),
              Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k s)) ≤
                Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k M.SD)) + 1 / 20))) :
    ∀ u ∈ Icc tk w, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp Λs := by
  refine hfam_of_Lr_aux_capG_glue T₀ T' k Λs tk w (1 / 2) (by norm_num) hΛs hpos85 htk85 hmono₀
      hagree hclock ?_ hposT
  intro hτw
  set S := T'.pl.slow k w
  have hslow : ∀ s ∈ Icc (8 / 5 : ℝ) S,
      Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k s)) ≤
        Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5))) + 1 / 2 := by
    obtain ⟨c₀, Θ₀, wb, hbox, d, hd, hbig, hsmall, hcase⟩ := hpro hτw
    rcases hcase with ⟨R, htraj, hSv, hΘ⟩ | ⟨M, hMD, h85, htraj, hΘ, hplat⟩
    · intro s hs
      have :=
        (growth_tail_ring_aux_pre hW T' k hk c₀ Θ₀ wb hbox hψ800 d hd hbig hsmall
            R S htraj hSv hΘ s hs).1
      linarith
    · exact hfam_of_Lr_aux_capG_tail_combine (fun s ↦ T'.pl.growth (k + 1) (T'.pl.ofSlow k s))
          M.SD S (1 / 20) h85
        (growth_tail_ring_aux_at hW T' k hk c c₀ Θ₀ wb hbox hψ800 d hd hbig hsmall M hMD
          (min S M.SD) htraj (min_le_right _ _) hΘ).1
        hplat le_rfl
  exact hfam_of_Lr_aux_capG_tail_u T' k w (1 / 2) (hϖ hτw) hslow

/-- The family hypothesis of the ring tower: from the stage hypotheses at stage `k`, every control
member gives a stage run, the runs agree before the crossing, their gains stay within the caps, the
selected run has the growth and birth conditions with `growth θ_seed ≤ 31 θ_park`, and the landing
function is continuous in the excursion length. -/
theorem hfam_of_Lr {g : RingGeom} {κc : ℝ} (Pr : Profiles) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ)
    (Kc : ThrConsts) (b : RingBaseParams g)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (Ct : ℝ → ℝ)
    (hCt : TaylorRowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr Ct Nrow)
    (hCgR : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 ≤ Ct β ∧ CgLowerR Ct β ≤ Cr β)
    (hηb : ∀ s ≥ 0, b.η s = η (s / g.R₀)) (CM : ℕ → ℝ)
    (hthr : RingThresholdHyps κc Pr K hK χ₀ hχ η NStar Cr Cn Cε En EnFloor b CM)
    (hhalf : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      T'.gaugeL En j ≤ T'.gaugeL Cn j / 2)
    (hthrEn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NEn (T'.pl.P j).β ≤ T'.pl.N j)
    (hthrCd : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NCd (T'.pl.P j).β ≤ T'.pl.N j)
    (hlogN4 : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      4 ≤ Real.log (T'.pl.N j))
    (hR : ∀ (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
      (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
      (t₁ : ℝ), HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
        (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      (NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
        Real.log ((T'.pl.P (k + 1)).N) ∧
        T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
        Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
        T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
          (4 / (T.pl.P k).β) ∧
        5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) →
      t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      ∀ s ∈ Icc (T.pl.t k) t₁, (T'.pl.manStart (k + 1) ≤ s → aPrevNext = T'.pl.frakAman k) →
      (∀ s' ∈ Icc (T.pl.t k) s, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
        s' ∧ StageCarried Cn T T' k s') →
      TowerEstimates.TowerData.ClassFacts T'.pl k s → WindowsEvalRing Cn T'.pl k s)
    (hKfix : (sfRcDen g b)⁻¹ ∈ Kc.fixed ∧ (sfRcSig g b)⁻¹ ∈ Kc.fixed) :
    ∀ (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ),
      HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
        (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext →
      ∃ Λstar : ℝ,
        (∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme)
          (T' : TowerData g κc Pr) (t₁ : ℝ),
          T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λstar aPrev' t₁ →
          NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
            Real.log ((T'.pl.P (k + 1)).N) ∧
          T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
          Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N)) ∧
        ∃ aStar : ℝ, ∃ run : Tower.ControlMember Tower.flatScheme → TowerData g κc Pr,
          (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
            Λstar = Real.log ((run c).pl.growth (k + 1) ((run c).pl.ofSlow k (8 / 5)))) ∧
          (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
            T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c) k c βnext Λstar aStar) ∧
            (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → (run c).BaseOKRing Cn b) ∧
          (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ T'' : TowerData g κc Pr,
            T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'' k c βnext Λstar aStar →
            T''.BaseOKRing Cn b →
            T''.RunRegular k (T''.pl.t (k + 1)) →
            T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'' k c βnext Λstar aStar
              (T''.pl.t (k + 1)) →
            T''.pl.t (k + 1) ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
              3.75 / (T.pl.steerSched (k + 1) *
                (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
            ∀ t' ∈ Icc (T.pl.t k) (min ((run c).pl.t (k + 1)) (T''.pl.t (k + 1))),
              T''.pl.ψ t' = (run c).pl.ψ t' ∧ T''.xc t' = (run c).xc t') ∧
          (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
            T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c) k c βnext Λstar aStar
            ((run c).pl.t (k + 1)) ∧
            (run c).RunRegular k ((run c).pl.t (k + 1)) ∧
            ContDiffOn ℝ ∞ (run c).pl.ψ (Icc (T.pl.t k) ((run c).pl.t (k + 1))) ∧
            ContDiffOn ℝ ∞ (run c).xc (Icc 0 ((run c).pl.t (k + 1))) ∧
            (run c).node (k + 2) ((run c).pl.t (k + 1)) = (run c).xc ((run c).pl.t (k + 1)) ∧
            (∃ C : ℝ, 0 < C ∧ 2 * C ≤ ((run c).pl.P (k + 1)).gauge (Cr ((run c).pl.P (k + 1)).β) ∧
              ∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)), (run c).pl.H1m (k + 1) C s) ∧
            (∀ u ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)),
              (run c).pl.growth (k + 1) u * ((run c).pl.P (k + 1)).thetaSeed ≤
                32 * ((run c).pl.P (k + 1)).thetaPark) ∧
            (∀ u ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)), 0 < (run c).pl.growth (k + 1) u) ∧
            (∃ CX : ℝ, 0 < CX ∧ CX ≤ ((run c).pl.P (k + 1)).gauge (Cr ((run c).pl.P (k + 1)).β) ∧
              ∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)),
              ∀ R : Layer.NodeRecipeKin κc ((run c).pl.P (k + 1)).M ((run c).nbg (k + 1) s),
                (run c).IsKinOnRing (k + 1) s R →
                ∀ t ∈ Icc (T.pl.t k) s, Layer.PhaseRegimeRing g (R.X t) ((run c).pl.P (k + 1)).M
                  ((run c).pl.P (k + 1)).gammaStar CX
                  (((run c).pl.P (k + 1)).gammaStar * ((run c).pl.P (k + 1)).ell)) ∧
            (run c).pl.manStart (k + 1) ≤ (run c).pl.ofSlow k (8 / 5) ∧
            (run c).pl.ofSlow k (8 / 5) ≤ (run c).pl.t (k + 1) ∧
            (∀ sv : ℝ, 0 < sv →
              (∀ s ∈ Ico 0 sv, overTilt ((run c).pl.psi0 (k + 1)) (flatControl s)
                ((run c).pl.childC k ((run c).pl.ofSlow k s)) < 1) →
              overTilt ((run c).pl.psi0 (k + 1)) (flatControl sv)
                ((run c).pl.childC k ((run c).pl.ofSlow k sv)) = 1 →
              (run c).pl.ofSlow k sv ≤ (run c).pl.t (k + 1) → 1 ≤ sv) ∧
            (∀ u ∈ Icc (T.pl.t k) ((run c).pl.manStart (k + 1)),
              ∀ x ∈ segment ℝ (0 : R2) ((run c).nodeRel (k + 1) u),
              DifferentiableAt ℝ ((run c).GamFlat (k + 1) u) x ∧
              DifferentiableAt ℝ (fderiv ℝ ((run c).GamFlat (k + 1) u)) x ∧
                ‖fderiv ℝ (fderiv ℝ ((run c).GamFlat (k + 1) u)) x‖ ≤ (run c).gaugeL Cn (k + 1)) ∧
            (∀ τ' ∈ Icc ((run c).pl.manStart (k + 1)) ((run c).pl.t (k + 1)),
              ∀ t ∈ Icc (T.pl.t k) ((run c).pl.manStart (k + 1)),
              |((run c).nbg (k + 1) τ').kappaC t * Real.exp (-((run c).nbg (k + 1) τ').imu t) /
                  κc - 1| ≤ 1e-6) ∧
            (∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)),
              StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T (run c) k s ∧
                  StageCarried Cn T (run c) k s ∧
                (run c).LnodeGrow Cd (k + 1) ((run c).pl.tIn (k + 1)) s ∧
                  TowerEstimates.TowerData.ClassFacts (run c).pl k s ∧
                (∃ (Cring : ℕ → ℝ) (εring : ℝ),
                  RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T (run c) b Kc k c βnext
                  Λstar aStar s Cn Cε Cring εring ∧
                  ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
                  2 * Cring m ≤ ((run c).pl.P m).gauge (Cn ((run c).pl.P m).β)) ∧
                StageExitRing T k (run c) s ∧
                (∀ m, 1 ≤ m → m ≤ k →
                  (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes (run c) Cn m s) ∧
                ((run c).pl.manStart (k + 1) ≤ s →
                  DressedManoeuvreRing (run c) k s ((run c).pl.t (k + 1))) ∧
                ((run c).pl.manStart (k + 1) ≤ s →
                  ∀ s' ∈ Icc 0 ((run c).pl.slow k s), |(run c).pl.realEps1 k s'| ≤ 0.0015 ∧
                  |(run c).pl.realEps2 k s'| ≤ 0.0015 ∧ |(run c).pl.realEps3 k s'| ≤ 0.0015 ∧
                  |(run c).pl.realLam k s'| ≤ 3.2e-4 ∧ |(run c).pl.realEta k s'| ≤ 1e-10) ∧
                (T.pl.t k < s →
                      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn (run c) Cn k s) ∧
                  StageWindowRing T k (run c) s ∧
                  (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
                    |((run c).nbg (k + 1) s).kappaC t / (κc * (run c).conjFactor (k + 1) t) - 1| ≤
                    1e-6 ∧ |((run c).nbg (k + 1) s).kappaC t| ≤ 2 * κc))) ∧
          (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
                  Tower.TowerData.landingFn Tower.flatScheme k (fun c' ↦ (run c').pl) c.D = 0 →
            ∃ ε > 0, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c) k c βnext
                  Λstar aStar ((run c).pl.t (k + 1) + ε) ∧
            ContDiffOn ℝ ∞ (run c).pl.ψ (Icc (T.pl.t k) ((run c).pl.t (k + 1) + ε)) ∧
            ContDiffOn ℝ ∞ (run c).xc (Icc 0 ((run c).pl.t (k + 1) + ε)) ∧
            (run c).RunRegular k ((run c).pl.t (k + 1) + ε) ∧
            (c.D ≤ (if k = 1 then rbD2 else rsD2) →
          (∀ t' ∈ Ioo ((run c).pl.manStart (k + 1)) ((run c).pl.t (k + 1)), 0 <
                  (run c).pl.whatD (k + 1) t') ∧
            MonotoneOn ((run c).pl.growth (k + 1))
                  (Icc ((run c).pl.manStart (k + 1)) ((run c).pl.t (k + 1)))) ∧
            (∀ s ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1) + ε),
              StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T (run c) k s ∧
                  StageCarried Cn T (run c) k s ∧
                (run c).LnodeGrow Cd (k + 1) ((run c).pl.tIn (k + 1)) s ∧
                  TowerEstimates.TowerData.ClassFacts (run c).pl k s ∧
                (∃ (Cring : ℕ → ℝ) (εring : ℝ),
                  RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T (run c) b Kc k c βnext
                  Λstar aStar s Cn Cε Cring εring ∧
                  ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
                  2 * Cring m ≤ ((run c).pl.P m).gauge (Cn ((run c).pl.P m).β)) ∧
                StageExitRing T k (run c) s ∧
                (∀ m, 1 ≤ m → m ≤ k →
                  (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes (run c) Cn m s) ∧
                ((run c).pl.manStart (k + 1) ≤ s →
                  DressedManoeuvreRing (run c) k s ((run c).pl.t (k + 1) + ε)) ∧
                ((run c).pl.manStart (k + 1) ≤ s →
                  ∀ s' ∈ Icc 0 ((run c).pl.slow k s), |(run c).pl.realEps1 k s'| ≤ 0.0015 ∧
                  |(run c).pl.realEps2 k s'| ≤ 0.0015 ∧ |(run c).pl.realEps3 k s'| ≤ 0.0015 ∧
                  |(run c).pl.realLam k s'| ≤ 3.2e-4 ∧ |(run c).pl.realEta k s'| ≤ 1e-10) ∧
                (T.pl.t k < s →
                      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn (run c) Cn k s) ∧
                  StageWindowRing T k (run c) s ∧
                  (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
                    |((run c).nbg (k + 1) s).kappaC t / (κc * (run c).conjFactor (k + 1) t) - 1| ≤
                    1e-6 ∧ |((run c).nbg (k + 1) s).kappaC t| ≤ 2 * κc)) ∧
            (c.D ≤ (if k = 1 then rbD2 else rsD2) → ∃ tv : ℝ, T.pl.t k < tv ∧
                  tv < (run c).pl.t (k + 1) ∧
              ∀ R : Layer.NodeRecipeKin κc ((run c).pl.P (k + 1)).M ((run c).nbg (k + 1)
                  ((run c).pl.t (k + 1))),
                (run c).IsKinOnRing (k + 1) ((run c).pl.t (k + 1)) R →
                Layer.HabRing R ((run c).pl.psi0 (k + 1)) ((1e4 / (run c).pl.psi0 (k + 1)) ^ 2) tv
                  ((run c).pl.t (k + 1)) ((run c).pl.t (k + 1)) ∧
                Layer.HabSelDip R tv ((run c).pl.t (k + 1)) 0) ∧
        (c.D ≤ (if k = 1 then rbD2 else rsD2) →
          (run c).pl.growth (k + 1) ((run c).pl.t (k + 1)) * ((run c).pl.P (k + 1)).thetaSeed ≤
                  31 * ((run c).pl.P (k + 1)).thetaPark)) ∧
          ContinuousOn (Tower.TowerData.landingFn Tower.flatScheme k (fun c ↦ (run c).pl))
                  (Icc Tower.flatScheme.u0 (if k = 1 then rbD2 else rsD2)) := by
  obtain ⟨hCM, henf, -, hnondeg, habs14, hCrCn, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -,
    hμthrR⟩ := id hthr
  intro T k βnext hD
  have hk1 : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  have htmono : MonotoneOn T.pl.t {i | i ≤ k} := hSR.t_mono.monotoneOn
  have htkm : T.pl.t (k - 1) ≤ T.pl.t k := htmono (by simp) (by simp) (Nat.sub_le k 1)
  have ht0 : 0 ≤ T.pl.t k := by
    rw [← hSR.t_zero]; exact htmono (by simp) (by simp) (Nat.zero_le k)
  have ht0D : 0 ≤ T.pl.tIn 1 := hSR.t_zero.ge
  have hmanle : ∀ m, 1 ≤ m → m ≤ k → T.pl.manStart m ≤ T.pl.t k :=
    (stepFactsR_suppliers_aux_pins hSR).2.2
  have hβpos : 0 < βnext := lt_of_lt_of_le (by positivity) hD.betafloor
  have hβle : βnext ≤ 1 / 80 := by
    rcases hD.beta with h | h <;> rw [h] <;> linarith [(T.pl.P k).β_le, (T.pl.P k).β_pos]
  have hAk : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hlogN4T : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j) :=
    fun j hj hjk ↦ hlogN4 T j hj (hD.thr j hj hjk)
  have hlam₀ := hfam_of_Lr_aux_lam_adm K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD
  have hR3All := hfam_of_Lr_aux_hR3 K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k
    βnext (T.LamHi k) hD hNR hlam₀ CM hthr hlogN4T Ct hCt hCgR
  have hgain85L := hfam_of_Lr_aux_gain85_LamHi K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd
    Nrow Kc b T k βnext hD hNR hlogN4T hμthrR hCrCn hlam₀
  let c₀ : Tower.ControlMember Tower.flatScheme := ⟨Tower.flatScheme.u0, le_rfl,
      by rw [Tower.flatScheme.u0_eq, Tower.flatScheme.Dhi_eq]; norm_num⟩
  have hc₀D : c₀.D ≤ (if k = 1 then rbD2 else rsD2) := by
    change Tower.flatScheme.u0 ≤ _
    rw [Tower.flatScheme.u0_eq]; split_ifs <;> norm_num [rbD2, rsD2]
  obtain ⟨a₀, -, run₀, h1₀, h2₀, h3₀, hlen₀, h4a₀, h4c₀, _⟩ :=
    lemmaH0R_of_Lr (Λnext := T.LamHi k) (hD := hD) (hNR := hNR) (hηb := hηb) (hlam := hlam₀)
      (hthr := hthr)
      (hhalf := fun T' j hj _ hN ↦ hhalf T' j hj hN)
      (hthrEn := fun T' j hj _ hN ↦ hthrEn T' j hj hN)
      (hthrCd := fun T' j hj _ hN ↦ hthrCd T' j hj hN)
      (hlogN4 := hlogN4T)
      (hR := fun aPrev' c T' t₁ ↦ hR T k βnext (T.LamHi k) aPrev' c T' t₁ hD)
      (hKfix := hKfix)
      (hR3 := fun a c T' t₁ hcD hpaL hpaU hrun hB' hreg hlenS htk hcar hrecs ↦
        (hR3All a c T' t₁ hcD hpaL hpaU hrun hB' hreg hlenS htk hcar hrecs).2)
      (c₀ := c₀) (hc₀D := hc₀D) (a₁ := κc * T.pl.Aflat k)
      (ha₁ := by
        have h1 : Real.exp (-(1e-6 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        have h2 : (1 : ℝ) ≤ Real.exp 0.123 := Real.one_le_exp (by norm_num)
        exact ⟨mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hAk.le h1) hD.kpos.le,
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hAk.le h2) hD.kpos.le⟩)
      (Q := fun _ ↦ True) (hQ₁ := trivial) (hQ := fun _ _ _ _ _ _ _ ↦ trivial)
      (hcapR := fun a c T' t₁ hcD hpaL hpaU _ _ hB' _ hlenS w hw htkw hrunw hregw _ _ _ _ hcarW
          hpreW _ _ _ _ _ _ _ _ _ u hu ↦
        (abs_le.1 ((hR3All a c T' w hcD hpaL hpaU hrunw hB' hregw (hw.2.trans hlenS) htkw hcarW
          hpreW).1 u hu)).2.trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)))
      (hgain85 := fun a c T' hcD h1 h2 _ hsr hp hB hrg hper hlen h85 h85' ↦
            hgain85L a c T' hcD h1 h2 hp hB hrg
        (fun s hs ↦ ⟨(hper s hs).1, (hper s hs).2.1⟩) hlen (hsr.tD_gt.1.le.trans h85) h85')
  obtain ⟨hp₀, hrg₀, -, -, -, -, -, -, -, hslow₀a, hslow₀b, -, -, -, hper₀⟩ := h4a₀ c₀ hc₀D
  have hrec₀ : ∀ s ∈ Icc (T.pl.t k) ((run₀ c₀).pl.t (k + 1)),
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T (run₀ c₀) k s ∧
      StageCarried Cn T (run₀ c₀) k s := fun s hs ↦ ⟨(hper₀ s hs).1, (hper₀ s hs).2.1⟩
  have hsr₀ := h1₀ c₀ hc₀D
  have hB₀ := h2₀ c₀ hc₀D
  have haS : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ a₀ ∧
      a₀ ≤ κc * (Real.exp 0.123 * T.pl.Aflat k) := by
    have hcond := (hrec₀ _ ⟨hsr₀.tD_gt.1.le, hsr₀.tD_gt.2.le⟩).2.1.1
    have hwin := Tower.stepFacts_suppliers_aux_sc_window hcond _ ⟨hsr₀.tD_gt.1.le, le_rfl⟩
    have hAf : (run₀ c₀).pl.Aflat k = T.pl.Aflat k :=
      ((TowerEstimates.TowerData.agrees_scalars T.pl (run₀ c₀).pl k hsr₀.agrees.pl hSR.t_mono).1 k
        le_rfl).2.2.2.2.1
    rw [hAf, le_div_iff₀ hAk, div_le_iff₀ hAk] at hwin
    rw [hsr₀.aman]
    unfold Tower.TowerData.frakAman
    exact ⟨by nlinarith [hwin.1, hD.kpos], by nlinarith [hwin.2, hD.kpos]⟩
  have ha0 : 0 < a₀ := lt_of_lt_of_le (by have := hD.kpos; positivity) haS.1
  let pnL : LayerParams := ⟨βnext, T.LamHi k, T.pl.steerSched (k + 1), a₀, hβpos, hβle, ha0⟩
  have htk1₀ : T.pl.t k ≤ (run₀ c₀).pl.t (k + 1) := hp₀.2.2.2.1
  have hms₀ : (run₀ c₀).pl.manStart (k + 1) ≤ (run₀ c₀).pl.t (k + 1) := hsr₀.tD_gt.2.le
  have hexit₀ := (hper₀ _ ⟨htk1₀, le_rfl⟩).2.2.2.2.2.1
  have hex₀ := hexit₀.2.2.1 hms₀
  have hdm₀ := (hper₀ _ ⟨htk1₀, le_rfl⟩).2.2.2.2.2.2.2.1 hms₀
  have hψ₀ : 0 < (run₀ c₀).pl.psi0 (k + 1) := hexit₀.1
  have hψ₀' : (run₀ c₀).pl.psi0 (k + 1) ≤ 1 / 100 := hexit₀.2.1.trans (by norm_num)
  have hψ₀8 : (run₀ c₀).pl.psi0 (k + 1) ≤ 1 / 800 := hexit₀.2.1
  have hsv₀ := lemmaH0R_of_Lr_aux_sv K hK χ₀ hχ η b T _ k hk1 c₀ pnL hsr₀ hp₀ htkm ht0 hψ₀ hψ₀'
      hex₀.1 (fun t' ht' ↦ (hper₀ t' ht').1.2.1)
  obtain ⟨d₀, hd₀1, hd₀2, hd₀3, hd₀4, -⟩ := hdm₀.2.2.2.2.2.2.2.2.2.1
  have hnoX₀ := hfam_of_Lr_aux_noX85 hD.lw K hK χ₀ hχ η Cn b T _ k hk1 c₀ pnL hSR hsr₀ hp₀ hrg₀ hψ₀
    hψ₀8 hex₀.1 hex₀.2.2.1 hex₀.2.2.2.2.2.1 hsv₀ ⟨d₀, hd₀1, hd₀2, hd₀3, hd₀4⟩
  have hof₀k : T.pl.t k < (run₀ c₀).pl.ofSlow k (8 / 5) := hsr₀.tD_gt.1.trans_le hslow₀a
  have hlen2₀ : (run₀ c₀).pl.t (k + 1) - T.pl.t k ≤ 2 :=
    hfam_of_Lr_aux_len2 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD _ (hlen₀ c₀ hc₀D)
  have hmono85₀ := hfam_of_Lr_aux_growthMono85 hD.lw K hK χ₀ hχ η Cn b T _ k hk1 c₀ pnL hSR hsr₀ hp₀
    hrg₀ hψ₀ hψ₀8 hex₀.1 hex₀.2.2.1 hex₀.2.2.2.2.2.1 hsv₀ ⟨d₀, hd₀1, hd₀2, hd₀3, hd₀4⟩ hslow₀b
  have hpos₀ : 0 < (run₀ c₀).pl.growth (k + 1) ((run₀ c₀).pl.ofSlow k (8 / 5)) :=
    lt_of_lt_of_le hex₀.2.2.1 hmono85₀
  set Λs : ℝ := Real.log ((run₀ c₀).pl.growth (k + 1) ((run₀ c₀).pl.ofSlow k (8 / 5))) with hΛs
  have hgainΛ : 0.634 * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Λs :=
    (Real.le_log_iff_exp_le hpos₀).2 (hex₀.2.1.trans hmono85₀)
  let pnS : LayerParams := { pnL with Λ := Λs }
  have hlamS := hfam_of_Lr_aux_lam_adm_of_ge K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
    hD Λs hgainΛ
  have hΛsle : Λs ≤ T.LamHi k := (Real.log_le_iff_le_exp hpos₀).2
    (hgain85L a₀ c₀ (run₀ c₀) hc₀D haS.1 haS.2 hp₀ hB₀ hrg₀ hrec₀ hlen2₀ hof₀k.le hslow₀b)
  have hσ : ∀ T' : TowerData g κc Pr, T.pl.AgreesUpTo T'.pl k →
      T'.pl.sigmaFlat k = T.pl.sigmaFlat k := fun T' h ↦ by
    unfold Tower.TowerData.sigmaFlat
    rw [((TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k h hSR.t_mono).1 k le_rfl).2.2.2.2.1]
  obtain ⟨ΓOf, hU, hA, -, hC⟩ :=
    stepFactsR_suppliers K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k
        βnext (T.LamHi k)
    hD hNR hηb CM hCM hnondeg habs14 (fun T' j hj _ hN ↦ hhalf T' j hj hN) henf
      (fun T' j hj _ hN ↦ hthrEn T' j hj hN) hlogN4T hKfix pnL rfl rfl rfl haS
      (by simpa only [sfR_book_aux_pn_eq _ K T (run₀ c₀) k c₀ pnL _ hp₀ rfl, hσ _ hp₀.1.pl] using
        hlam₀ a₀ c₀ (run₀ c₀) _ hp₀)
    Tower.flatScheme.u0 Tower.flatScheme.Dhi le_rfl le_rfl
  have hnoX₀gen : ∀ sv : ℝ, Evolution.Crossed (run₀ c₀) k sv → (run₀ c₀).pl.ofSlow k (8 / 5) ≤
      (run₀ c₀).pl.ofSlow k sv := by
    intro sv hcr
    rcases le_or_gt ((run₀ c₀).pl.ofSlow k sv) ((run₀ c₀).pl.t (k + 1)) with hle | hgt
    · exact hfam_of_Lr_aux_ofSlow_mono hex₀.1 (hnoX₀ sv hcr hle)
    · exact hslow₀b.trans hgt.le
  have hdiff₀' : DifferentiableAt ℝ (run₀ c₀).pl.ψ ((run₀ c₀).pl.ofSlow k (8 / 5)) := by
    rcases hslow₀b.eq_or_lt with h | h
    · rw [h]; exact hsr₀.smooth_ends.2.1
    · exact aman_of_window_aux_diffAt hp₀ _ (ht0.trans_lt hof₀k) h
  have hp₀85 := Tower.isPartialRun_restrict K hK χ₀ hχ η T (run₀ c₀) b k c₀ ((run₀ c₀).pl.t (k + 1))
    ((run₀ c₀).pl.ofSlow k (8 / 5)) hp₀ htmono ht0D ⟨hof₀k.le, hslow₀b⟩ hdiff₀'
  have hrg₀85 : (run₀ c₀).RunRegular k ((run₀ c₀).pl.ofSlow k (8 / 5)) := hrg₀.mono hslow₀b
  have hrec₀85 : ∀ s ∈ Icc (T.pl.t k) ((run₀ c₀).pl.ofSlow k (8 / 5)),
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T (run₀ c₀) k s ∧
      StageCarried Cn T (run₀ c₀) k s := fun s hs ↦ hrec₀ s ⟨hs.1, hs.2.trans hslow₀b⟩
  have hCore₀At : ∀ Te, (run₀ c₀).pl.ofSlow k (8 / 5) + (ΓOf Te).r ≤ Te →
      Evolution.StepFactsCore K χ₀ hχ T (run₀ c₀) b k pnL c₀ ((run₀ c₀).pl.ofSlow k (8 / 5))
        (ΓOf Te) := fun Te hTe ↦
    (hA c₀ (run₀ c₀) _ Te c₀.lo c₀.le hof₀k hp₀85 hB₀ hrg₀85
      (mu_L1_small_parked_ring_aux_psidot Cn T (run₀ c₀) k hp₀.1.pl.control hSR
        (fun s hs ↦ (hrec₀85 s hs).2.1)) hrec₀85
      (fun hlt t ht ↦ ((hper₀ _ ⟨hof₀k.le, hslow₀b⟩).2.2.2.2.2.2.2.2.2.2.2 hlt t ht).2)
      (fun sv hcr ↦
        (hnoX₀gen sv hcr).trans (hfam_of_Lr_aux_ofSlow_mono hex₀.1 (by linarith [c₀.pos])))
      hTe).1.toStepFactsCore
  have hΛsGen : ∀ (c : Tower.ControlMember Tower.flatScheme) (Tc : TowerData g κc Pr),
      T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K Tc k c βnext Λs a₀ →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K Tc k c βnext Λs a₀
        (Tc.pl.t (k + 1)) →
      Tc.BaseOKRing Cn b → Tc.RunRegular k (Tc.pl.t (k + 1)) →
      (∀ s ∈ Icc (T.pl.t k) (Tc.pl.t (k + 1)),
        StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T Tc k s ∧
        StageCarried Cn T Tc k s) →
      StageExitRing T k Tc (Tc.pl.t (k + 1)) →
      (Tc.pl.manStart (k + 1) ≤ Tc.pl.t (k + 1) →
        DressedManoeuvreRing Tc k (Tc.pl.t (k + 1)) (Tc.pl.t (k + 1))) →
      (∀ s ∈ Icc (T.pl.t k) (Tc.pl.t (k + 1)), T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
        |(Tc.nbg (k + 1) s).kappaC t| ≤ 2 * κc) →
      Tc.pl.manStart (k + 1) ≤ Tc.pl.ofSlow k (8 / 5) → Tc.pl.ofSlow k (8 / 5) ≤ Tc.pl.t (k + 1) →
      Tc.pl.growth (k + 1) (Tc.pl.ofSlow k (8 / 5)) = Real.exp Λs := by
    intro c Tc hsrc hpc hBc hrgc hrecC hexitc hdmC hκCC hslowca hslowcb
    have hmsc : Tc.pl.manStart (k + 1) ≤ Tc.pl.t (k + 1) := hsrc.tD_gt.2.le
    have hexc := hexitc.2.2.1 hmsc
    have hdmc := hdmC hmsc
    have hψc : 0 < Tc.pl.psi0 (k + 1) := hexitc.1
    have hψc' : Tc.pl.psi0 (k + 1) ≤ 1 / 100 := hexitc.2.1.trans (by norm_num)
    have hψc8 : Tc.pl.psi0 (k + 1) ≤ 1 / 800 := hexitc.2.1
    have hsvc := lemmaH0R_of_Lr_aux_sv K hK χ₀ hχ η b T _ k hk1 c pnS hsrc hpc htkm ht0 hψc hψc'
        hexc.1 (fun t' ht' ↦ (hrecC t' ht').1.2.1)
    obtain ⟨d, hd1, hd2, hd3, hd4, -⟩ := hdmc.2.2.2.2.2.2.2.2.2.1
    have hnoXc := hfam_of_Lr_aux_noX85 hD.lw K hK χ₀ hχ η Cn b T _ k hk1 c pnS hSR hsrc hpc hrgc hψc
      hψc8 hexc.1 hexc.2.2.1 hexc.2.2.2.2.2.1 hsvc ⟨d, hd1, hd2, hd3, hd4⟩
    have hofck : T.pl.t k < Tc.pl.ofSlow k (8 / 5) := hsrc.tD_gt.1.trans_le hslowca
    have hPS : Tc.pl.P (k + 1) = pnS := sfR_book_aux_pn_eq _ K T Tc k c pnS _ hpc rfl
    set τc : ℝ := Tc.pl.ofSlow k (8 / 5) with hτc
    set Te : ℝ := max ((run₀ c₀).pl.ofSlow k (8 / 5)) τc + 1 with hTe
    have hr1 : (ΓOf Te).r ≤ 1 := (hU.2 Te).2.1
    have hCore₀ := hCore₀At Te (by
      rw [hTe]; linarith [le_max_left ((run₀ c₀).pl.ofSlow k (8 / 5)) τc])
    have hdiffc : DifferentiableAt ℝ Tc.pl.ψ τc := by
      rcases hslowcb.eq_or_lt with h | h
      · rw [h]; exact hsrc.smooth_ends.2.1
      · exact aman_of_window_aux_diffAt hpc _ (ht0.trans_lt hofck) h
    have hpc' := Tower.isPartialRun_restrict K hK χ₀ hχ η T Tc b k c (Tc.pl.t (k + 1)) τc
      hpc htmono ht0D ⟨hofck.le, hslowcb⟩ hdiffc
    have hrgc' : Tc.RunRegular k τc := hrgc.mono hslowcb
    have hrecc' : ∀ s ∈ Icc (T.pl.t k) τc,
        StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T Tc k s ∧
        StageCarried Cn T Tc k s := fun s hs ↦ hrecC s ⟨hs.1, hs.2.trans hslowcb⟩
    have hψ1c : ∀ v ∈ Icc 0 τc, |deriv Tc.pl.ψ v| ≤ 1 :=
      mu_L1_small_parked_ring_aux_psidot Cn T Tc k hpc.1.pl.control hSR
        (fun s hs ↦ (hrecc' s hs).2.1)
    have hκCc : T.pl.t k < τc → ∀ t ∈ Icc (T.pl.t k) τc, |(Tc.nbg (k + 1) τc).kappaC t| ≤ 2 * κc :=
      fun hlt t ht ↦ hκCC τc ⟨hofck.le, hslowcb⟩ hlt t ht
    have hϖc : 0 < Tc.pl.varpiS k := hexc.1
    have hNLc : Evolution.NotLandedBefore Tc k c τc := by
      intro sv hcr
      have hmonoOf := hfam_of_Lr_aux_ofSlow_mono hϖc
      rcases le_or_gt (Tc.pl.ofSlow k sv) (Tc.pl.t (k + 1)) with hle | hgt
      · exact hmonoOf ((hnoXc sv hcr hle).trans (by linarith [c.pos]))
      · exact hslowcb.trans (hgt.le.trans (hmonoOf (by linarith [c.pos])))
    have hTec : τc + (ΓOf Te).r ≤ Te := by
      rw [hTe]; linarith [le_max_right ((run₀ c₀).pl.ofSlow k (8 / 5)) τc]
    have hFramec : Evolution.StepFactsFrame K χ₀ hχ T Tc b k pnL c τc (ΓOf Te) :=
      hC c Tc τc Te Λs c.lo c.le hofck hΛsle
        (by simpa only [hPS, hσ _ hpc.1.pl] using hlamS a₀ c Tc _ hpc)
        hpc' hBc hrgc' hψ1c hrecc' hκCc hNLc le_rfl hTec
    have hag : Evolution.RunsAgreeUpTo (run₀ c₀) Tc k (min ((run₀ c₀).pl.ofSlow k (8 / 5)) τc) :=
      Evolution.preCrossing_indep_upTo Cn K hK χ₀ hχ η T (run₀ c₀) Tc b hηb k hSR.t_mono
        hmanle pnL Λs c₀ c _ τc (ΓOf Te) hp₀85 hB₀ hCore₀ hpc' hBc hPS hFramec (min_le_right _ _)
        (fun sv hcr ↦ (min_le_left _ _).trans (hnoX₀gen sv hcr))
    obtain ⟨-, -, -, hof, hgr⟩ :=
      hfam_of_Lr_aux_agree85 _ K T (run₀ c₀) Tc k c₀ c βnext (T.LamHi k) Λs a₀ _ τc htkm
      hp₀85 hpc' hag hslow₀a hslowca
    have hττ : τc = (run₀ c₀).pl.ofSlow k (8 / 5) := (hof (8 / 5)).symm
    rw [hττ, min_self] at hgr
    rw [hττ, ← hgr _ ⟨hof₀k.le, le_rfl⟩, hΛs, Real.exp_log hpos₀]
  set Te₀ : ℝ := (run₀ c₀).pl.ofSlow k (8 / 5) + 1 with hTe₀
  have hCore₀85 := hCore₀At Te₀ (by rw [hTe₀]; linarith [(hU.2 Te₀).2.1])
  have hAgreeP := fun (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ w : ℝ)
      (hrunw : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pnL.β Λs pnL.aPrev w)
      (hBT : T'.BaseOKRing Cn b)
      (hregw : T'.RunRegular k w) (htkw : T.pl.t k < w) ↦
    hfam_of_Lr_aux_agreePartial hD.lw K hK χ₀ hχ η Cn Cr Cε En b T k hk1 hD.kpos hSR hηb pnL Λs
      (ΓOf Te₀) c₀ (run₀ c₀) _ rfl hp₀85 hB₀ hCore₀85 hslow₀a hof₀k hnoX₀gen c
      (fun T' t hlt _ hr hB hrg hψ1 hrc hκ hNL hof ↦ hC c T' t Te₀ Λs c.lo c.le hlt hΛsle
        (by simpa only [sfR_book_aux_pn_eq _ K T T' k c pnS _ hr rfl, hσ _ hr.1.pl] using
          hlamS a₀ c T' _ hr)
        hr hB hrg hψ1 hrc hκ hNL hof (by rw [hTe₀]; linarith [(hU.2 Te₀).2.1]))
      T' t₁ w hrunw hBT hregw htkw (sfR_book_aux_pn_eq _ K T T' k c pnS _ hrunw rfl)
  have hGpos₀ : ∀ u ∈ Icc (T.pl.t k) ((run₀ c₀).pl.t (k + 1)), 0 < (run₀ c₀).pl.growth (k + 1) u :=
    (h4a₀ c₀ hc₀D).2.2.2.2.2.2.2.1
  have hR3S := hfam_of_Lr_aux_hR3 K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k
    βnext Λs hD hNR hlamS CM hthr hlogN4T Ct hCt hCgR
  have H :=
    lemmaH0R_of_Lr (Λnext := Λs) (hD := hD) (hNR := hNR) (hηb := hηb) (hlam := hlamS)
      (hthr := hthr)
      (hhalf := fun T' j hj _ hN ↦ hhalf T' j hj hN)
      (hthrEn := fun T' j hj _ hN ↦ hthrEn T' j hj hN)
      (hthrCd := fun T' j hj _ hN ↦ hthrCd T' j hj hN)
      (hlogN4 := hlogN4T)
      (hR := fun aPrev' c T' t₁ ↦ hR T k βnext Λs aPrev' c T' t₁ hD) (hKfix := hKfix)
      (hR3 := fun a c T' t₁ hcD hpaL hpaU hrun hB' hreg hlenS htk hcar hrecs ↦
        (hR3S a c T' t₁ hcD hpaL hpaU hrun hB' hreg hlenS htk hcar hrecs).2)
      (c₀ := c₀) (hc₀D := hc₀D) (a₁ := a₀) (ha₁ := haS) (Q := fun a ↦ a = a₀)
      (hQ₁ := rfl) (hQ := ?hQ) (hcapR := ?hcapR) (hgain85 := ?hgain85)
  case hQ =>
    intro W' tW hW' hBW' hregW' hmsW' hrecW'
    have hms₀lt : (run₀ c₀).pl.manStart (k + 1) < (run₀ c₀).pl.t (k + 1) := hsr₀.tD_gt.2
    have hms₀gt : T.pl.t k < (run₀ c₀).pl.manStart (k + 1) := hsr₀.tD_gt.1
    have hW₀ := Tower.isPartialRun_restrict K hK χ₀ hχ η T (run₀ c₀) b k c₀ ((run₀ c₀).pl.t (k + 1))
      ((run₀ c₀).pl.manStart (k + 1)) hp₀ htmono ht0D ⟨hms₀gt.le, hms₀lt.le⟩
        (aman_of_window_aux_diffAt hp₀ _ (ht0.trans_lt hms₀gt) hms₀lt)
    have hregW₀ : (run₀ c₀).RunRegular k ((run₀ c₀).pl.manStart (k + 1)) := hrg₀.mono hms₀lt.le
    have hrecW₀ : ∀ s ∈ Ico (T.pl.t k) ((run₀ c₀).pl.manStart (k + 1)),
        StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T (run₀ c₀) k s ∧
        StageCarried Cn T (run₀ c₀) k s ∧
        (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |((run₀ c₀).nbg (k + 1) s).kappaC t| ≤ 2 * κc) :=
          fun s hs ↦
      ⟨(hper₀ s ⟨hs.1, hs.2.le.trans hms₀lt.le⟩).1, (hper₀ s ⟨hs.1, hs.2.le.trans hms₀lt.le⟩).2.1,
        fun hlt t ht ↦ ((hper₀ s ⟨hs.1, hs.2.le.trans hms₀lt.le⟩).2.2.2.2.2.2.2.2.2.2.2 hlt t ht).2⟩
    have htWk : T.pl.t k < tW := by rw [← hmsW']; exact hW'.2.2.2.2.1
    set Te : ℝ := (run₀ c₀).pl.manStart (k + 1) + tW + 1 with hTe
    have hr1 : (ΓOf Te).r ≤ 1 := (hU.2 Te).2.1
    have hPW : W'.pl.P (k + 1) = pnS := sfR_book_aux_pn_eq _ K T W' k c₀ pnS _ hW' rfl
    refine ((hfam_of_Lr_aux_amanX K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD hηb pnL
        rfl Λs c₀ (run₀ c₀)
      ((run₀ c₀).pl.manStart (k + 1)) hW₀ hB₀ hregW₀ rfl hrecW₀ hsr₀.aman (ΓOf Te) ?_ c₀ W' tW hW'
        hBW' hregW' hPW
      (fun s hs _ ↦ hrecW' s ⟨hs.1, by rw [← hmsW']; exact hs.2⟩) ?_ (le_of_eq hmsW')).2).symm
    · intro t₀ hlt ht₀ hr hB hrg hψ1 hrc hκC hNL
      have hTe₀ : t₀ + (ΓOf Te).r ≤ Te := by rw [hTe]; linarith [ht0]
      exact (hA c₀ (run₀ c₀) t₀ Te c₀.lo c₀.le hlt hr hB hrg hψ1 hrc hκC hNL hTe₀).1.toStepFactsCore
    · intro t₀ hlt ht₀ hr hB hrg hψ1 hrc hκC hNL hof
      have hTeW : t₀ + (ΓOf Te).r ≤ Te := by rw [hTe]; linarith [ht0, hms₀gt]
      exact hC c₀ W' t₀ Te Λs c₀.lo c₀.le hlt hΛsle
        (by simpa only [hPW, hσ _ hW'.1.pl] using hlamS a₀ c₀ W' _ hW')
        hr hB hrg hψ1 hrc hκC hNL hof hTeW
  case hcapR =>
    rintro a c T' t₁ hcD - - (ha : a = a₀) - hBT - - w - htkw hrunw hregw hϖ hψ0 hψ100 hslow4 hcar -
      hrec - hdm hpos - hratio - hκC hovw
    subst a
    have hψeq : T'.pl.psi0 (k + 1) = (run₀ c₀).pl.psi0 (k + 1) := by
      change (T'.pl.P (k + 1)).psi0 = ((run₀ c₀).pl.P (k + 1)).psi0
      unfold Layer.LayerParams.psi0
      rw [hrunw.2.2.1, hp₀.2.2.1, hrunw.2.2.2.2.2.2.2.1, hp₀.2.2.2.2.2.2.2.1]
    have hψ800 : T'.pl.psi0 (k + 1) ≤ 1 / 800 := by rw [hψeq]; exact hexit₀.2.1
    obtain ⟨hagree, hclock⟩ :=
      hAgreeP c T' t₁ w hrunw hBT hregw htkw (fun s hs ↦ ⟨hrec s hs, hcar s hs⟩)
      (fun t ht ↦ (hκC t ht).2) hpos hψ0 hψ100 hϖ hdm hratio
    have hwin₀ : ∀ u ∈ Icc (T.pl.t k) ((run₀ c₀).pl.manStart (k + 1)),
        (run₀ c₀).pl.growth (k + 1) u ≤
          (run₀ c₀).pl.growth (k + 1) ((run₀ c₀).pl.manStart (k + 1)) := by
      have hP := hper₀ _ ⟨hof₀k.le, hslow₀b⟩
      obtain ⟨R, hKin, -⟩ := (hP.2.2.2.2.2.2.2.2.2.1 hof₀k).1
      have hSWR := hP.2.2.2.2.2.2.2.2.2.2.1 hslow₀a
      have hσ : 0 < ((run₀ c₀).nbg (k + 1) ((run₀ c₀).pl.ofSlow k (8 / 5))).sigma κc :=
        lt_of_lt_of_le (by have := hex₀.1; have := hψ₀; positivity) hSWR.2.1.1
      have htIn : (run₀ c₀).pl.tIn (k + 1) = T.pl.t k := by
        change (run₀ c₀).pl.t (k + 1 - 1) = _
        rw [Nat.add_sub_cancel]
        exact (hp₀85.1.pl.times k le_rfl).1
      have hμ :=
        ((nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T (run₀ c₀) k c₀ βnext
            (T.LamHi k) a₀ _ hp₀85 hrg₀85)
        (k + 1) (by omega) le_rfl (by rw [htIn]; exact hof₀k)).2.1
      exact (hfam_of_Lr_aux_windowLeEnd T (run₀ c₀) k hp₀85.1 _ R hKin hμ _
          (h1₀ c₀ hc₀D).tD_gt.1 hslow₀a hσ
        (fun u hu ↦ ⟨((hSWR.2.2.2.1 R hKin).2 u ⟨hu.1.le, hu.2.le⟩).1,
          ((hSWR.2.2.2.1 R hKin).2 u ⟨hu.1.le, hu.2.le⟩).2.2.1⟩)).2
    have hmono₀ : ∀ u ∈ Icc (T.pl.t k) ((run₀ c₀).pl.ofSlow k (8 / 5)),
        (run₀ c₀).pl.growth (k + 1) u ≤
          (run₀ c₀).pl.growth (k + 1) ((run₀ c₀).pl.ofSlow k (8 / 5)) := by
      have hslow85 := slow_ofSlow hex₀.1.ne' (8 / 5)
      have hdm85 := (hper₀ _ ⟨hof₀k.le, hslow₀b⟩).2.2.2.2.2.2.2.1 hslow₀a
      obtain ⟨e, he1, he2, he3, he4, -⟩ := hdm85.2.2.2.2.2.2.2.2.2.1
      obtain ⟨cb, Θb, wb, hbox, d, -, hbig, hsmall, R, htraj, hsv, hΘ⟩ :=
        hfam_of_Lr_aux_capG_pre19 hD.lw K hK χ₀ hχ η Cn b T (run₀ c₀) k hk1 c₀ hc₀D βnext
          (T.LamHi k) a₀ ((run₀ c₀).pl.ofSlow k (8 / 5))
          hD.state.1 hp₀85 hrg₀85 hslow₀a hex₀.1 hψ₀ hψ₀8 (by rw [hslow85]; norm_num)
          (fun u hu ↦ hGpos₀ u ⟨hu.1, hu.2.trans hslow₀b⟩) ⟨e, he1, he2, he3, he4⟩ hdm85.2.2.1
          hex₀.2.2.2.2.2.1 (by rw [hslow85]; norm_num)
      rw [hslow85] at htraj hsv hΘ
      exact hfam_of_Lr_aux_capG_refMono (run₀ c₀) k hk1 (T.pl.t k) hex₀.1 hwin₀
        cb Θb wb hbox d hbig hsmall R htraj hsv hΘ
    refine hfam_of_Lr_aux_capG_LamStar hD.lw (run₀ c₀) T' k hk1 c Λs (T.pl.t k) w hΛs hpos₀
      hof₀k.le hmono₀ hagree (fun h ↦ (hclock h).1)
      (fun hτ ↦ by rw [(hclock (Or.inr hτ)).2.2]; exact hex₀.1) hψ800 hpos fun hτw ↦ ?_
    obtain ⟨hτeq, hmseq, hϖeq⟩ := hclock (Or.inr hτw)
    have hms' : T'.pl.manStart (k + 1) ≤ w := by rw [hmseq]; exact hslow₀a.trans (hτeq ▸ hτw)
    have hϖ' : 0 < T'.pl.varpiS k := by rw [hϖeq]; exact hex₀.1
    obtain ⟨d, hd1, hd2, hd3, hd4, -⟩ := (hdm hms').2.2.2.2.2.2.2.2.2.1
    exact hfam_of_Lr_aux_capG_prologue hD.lw K hK χ₀ hχ η Cn b T T' k hk1 c hcD βnext Λs a₀ w
      hD.state.1 hrunw hregw hms' hϖ' hψ0 hψ100 (hslow4 hms') hpos ⟨d, hd1, hd2, hd3, hd4⟩
      (hdm hms').2.2.1 ⟨by linarith [(hratio hms').1], (hratio hms').2⟩ hovw hτw
  case hgain85 =>
    rintro a c T' - - - (ha : a = a₀) hsr hp hB hrg hper - hs85 hl85
    subst a
    exact (hΛsGen c T' hsr hp hB hrg (fun s hs ↦ ⟨(hper s hs).1, (hper s hs).2.1⟩)
      (hper _ ⟨hp.2.2.2.1, le_rfl⟩).2.2.2.2.2.1 (hper _ ⟨hp.2.2.2.1, le_rfl⟩).2.2.2.2.2.2.2.1
      (fun s hs hlt t ht ↦ ((hper s hs).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlt t ht).2) hs85 hl85).le
  obtain ⟨a, ha, run, h1, h2, h3, _, h4a, h4c, hcont⟩ := H
  subst a
  have hΛsId : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      Λs = Real.log ((run c).pl.growth (k + 1) ((run c).pl.ofSlow k (8 / 5))) := by
    intro c hcD
    obtain ⟨hpc, hrgc, -, -, -, -, -, -, -, hslowca, hslowcb, -, -, -, hperc⟩ := h4a c hcD
    rw [hΛsGen c (run c) (h1 c hcD) hpc (h2 c hcD) hrgc
      (fun s hs ↦ ⟨(hperc s hs).1, (hperc s hs).2.1⟩) (hperc _ ⟨hpc.2.2.2.1, le_rfl⟩).2.2.2.2.2.1
      (hperc _ ⟨hpc.2.2.2.1, le_rfl⟩).2.2.2.2.2.2.2.1
      (fun s hs hlt t ht ↦ ((hperc s hs).2.2.2.2.2.2.2.2.2.2.2 hlt t ht).2) hslowca hslowcb,
      Real.log_exp]
  exact ⟨Λs, hlamS, a₀, run, hΛsId, h1, h2, h3, h4a, h4c, hcont⟩

end Tower
end EulerBlowup.Ring
