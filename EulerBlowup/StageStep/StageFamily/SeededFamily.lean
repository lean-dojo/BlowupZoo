/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.StageStep.NextStage.StageFamily
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.GrowthTailRing.GrowthTail
import EulerBlowup.StageStep.GrowthTailRing.SelectedMember
import EulerBlowup.StageStep.StepRecordsR.Along
import EulerBlowup.StageStep.NextStage.CentreRows
import EulerBlowup.StageStep.NextStage.RunDressed.Manoeuvre
import EulerBlowup.StageStep.NextStage.StandingFacts
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.StageFamily.SeededWindow
import CAS.CEGA

/-!
# The stage family of a seeded window

From the facts of a single seeded window (`EulerBlowup.StageStep.StageFamily.SeededWindow`) we build
the stage family of the ring tower: every crossing of a dressed run before landing happens at slow
time at least `1` (`lemmaH0R_of_Lr_aux_sv`), the time at slow clock `8/5` is at most the end
`t_{k+1}` of the stage (`lemmaH0R_of_Lr_aux_land85`), and together with the growth and birth
conditions of the selected run they give `lemmaH0R_of_Lr`.

## Main results

* `EulerBlowup.Ring.Tower.lemmaH0R_of_Lr`: the stage family built from a window seeded at `a₁`,
  whose amplitude keeps any property `Q` that seeded windows land in.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

/-- The manoeuvre of stage `k + 1` starts no later than slow time `8/5`: `manStart ≤ ofSlow(8/5)`
when `ψ₀ ≥ 0`. -/
private theorem lemmaH0R_of_Lr_aux_slow85 {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T₁ : TowerData g κc Pr) (k : ℕ)
    (hψ : 0 ≤ T₁.pl.psi0 (k + 1)) : T₁.pl.manStart (k + 1) ≤ T₁.pl.ofSlow k (8 / 5) :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) (mul_nonneg hψ (Real.sqrt_nonneg _)))

/-- Every crossing of a dressed run before landing happens at slow time at least 1. -/
theorem lemmaH0R_of_Lr_aux_sv {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g)
    (T T₁ : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k) (c : Tower.ControlMember Tower.flatScheme)
    (pn : LayerParams)
    (hsr : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₁ k c pn.β pn.Λ pn.aPrev)
    (hp : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₁ k c pn.β pn.Λ
      pn.aPrev (T₁.pl.t (k + 1)))
    (hmono : T.pl.t (k - 1) ≤ T.pl.t k) (htk : 0 ≤ T.pl.t k)
    (hψ : 0 < T₁.pl.psi0 (k + 1)) (hψ' : T₁.pl.psi0 (k + 1) ≤ 1 / 100) (hϖ : 0 < T₁.pl.varpiS k)
    (hsd : ∀ t' ∈ Icc (T.pl.t k) (T₁.pl.t (k + 1)), Tower.StageDrive T.pl T₁.pl k t') :
    ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T₁.pl.psi0 (k + 1)) (flatControl s)
        (T₁.pl.childC k (T₁.pl.ofSlow k s)) < 1) →
      overTilt (T₁.pl.psi0 (k + 1)) (flatControl sv) (T₁.pl.childC k (T₁.pl.ofSlow k sv)) = 1 →
      T₁.pl.ofSlow k sv ≤ T₁.pl.t (k + 1) → 1 ≤ sv := by
  intro sv hsv0 hbefore hcross hle
  have hcr : Evolution.Crossed T₁ k sv := ⟨hsv0, hbefore, hcross⟩
  rcases hle.lt_or_eq with hlt | heq
  · exact Evolution.sv_ge_one K hK χ₀ hχ η T T₁ b k hk c pn (T₁.pl.t (k + 1)) sv hp hmono htk hψ
      (by linarith [Real.pi_gt_three]) hϖ hcr hlt
      fun t' ht' ↦ (Tower.stepFacts_suppliers_aux_sd_level (hsd t' ht')).ne'
  · obtain ⟨ψref, -, -, sv₀, σv, hsv₀, hb₀, hc₀, -, -, hSD⟩ := hsr.manoeuvre
    obtain rfl : sv = sv₀ := Evolution.crossed_unique T₁ k hcr ⟨hsv₀, hb₀, hc₀⟩
    rw [← heq, slow_ofSlow hϖ.ne'] at hSD
    linarith [c.pos]

/-- The time at slow clock `8/5` is at most the end `t_{k+1}` of the stage. -/
theorem lemmaH0R_of_Lr_aux_land85 {g : RingGeom} {κc : ℝ} {Pr : Profiles} (hW : LandingWindowsW)
    (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cn : ℝ → ℝ) (b : RingBaseParams g)
    (T T₁ : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k) (c : Tower.ControlMember Tower.flatScheme)
    (pn : LayerParams) (hSR : T.StateRed Cn k)
    (hsr : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₁ k c pn.β pn.Λ pn.aPrev)
    (hp : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₁ k c pn.β pn.Λ
      pn.aPrev (T₁.pl.t (k + 1)))
    (hrg : T₁.RunRegular k (T₁.pl.t (k + 1)))
    (hψ : 0 < T₁.pl.psi0 (k + 1)) (hψ8 : T₁.pl.psi0 (k + 1) ≤ 1 / 800) (hϖ : 0 < T₁.pl.varpiS k)
    (hΘ₀ : 0 < T₁.pl.growth (k + 1) (T₁.pl.manStart (k + 1)))
    (hw : T₁.pl.levelScale k * T₁.pl.whatD (k + 1) (T₁.pl.manStart (k + 1)) / T₁.pl.growth (k + 1)
      (T₁.pl.manStart (k + 1)) ∈
      Icc (0 : ℝ) (3 / 2))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T₁.pl.psi0 (k + 1)) (flatControl s)
        (T₁.pl.childC k (T₁.pl.ofSlow k s)) < 1) →
      overTilt (T₁.pl.psi0 (k + 1)) (flatControl sv) (T₁.pl.childC k (T₁.pl.ofSlow k sv)) = 1 →
      T₁.pl.ofSlow k sv ≤ T₁.pl.t (k + 1) → 1 ≤ sv)
    (hdress : ∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
      (2 ≤ k → d.InRealizedSmallBox) ∧
      ReducedSystem.SolvesDressedRs (T₁.pl.psi0 (k + 1)) d (fun s ↦
        T₁.pl.tauTilt k (T₁.pl.ofSlow k s) / T₁.pl.psi0 (k + 1))
        (T₁.pl.zOf k) 0 (T₁.pl.slow k (T₁.pl.t (k + 1)))) :
    T₁.pl.ofSlow k (8 / 5) ≤ T₁.pl.t (k + 1) := by
  have hψ' : T₁.pl.psi0 (k + 1) ≤ 1 / 100 := hψ8.trans (by norm_num)
  obtain ⟨d, hd1, hbig, hsmall, hsol⟩ := hdress
  have hRB : d.InRealizedBigBox :=
    (Nat.lt_or_ge k 2).elim (fun _ ↦ hbig (by omega)) fun h ↦ growth_tail_ring_aux_box (hsmall h)
  obtain ⟨sv, σv, _, -, -, -, -, -, hle_case, hgt_case⟩ :=
    theoremHR_runDressed_aux_preCrossing K hK χ₀ hχ η Cn b T T₁ k c pn.β pn.Λ pn.aPrev
      (T₁.pl.t (k + 1)) hSR hp hrg hϖ hψ hΘ₀ hsvc (by linarith) (T₁.pl.t (k + 1))
      ⟨hsr.tD_gt.2.le, le_rfl⟩ d hd1 hsol
  obtain ⟨ψref, -, -, sv₀, σv₀, hsv₀, _, hc₀, -, -, hSD⟩ := hsr.manoeuvre
  have hsv₀S : sv₀ ≤ T₁.pl.slow k (T₁.pl.t (k + 1)) := by rw [hSD]; linarith [c.pos]
  have hsvS : sv ≤ T₁.pl.slow k (T₁.pl.t (k + 1)) := by grind
  obtain ⟨-, -, -, -, -, ⟨R, -, hRsv⟩, -, -⟩ := hle_case hsvS
  obtain ⟨⟨hsv1, -⟩, -⟩ := hW.realizedBig.crossing _ _ _ _
    ⟨⟨hψ, hψ', entryXOf_mem_Icc _, hw, InBox.cell_of_le hψ hψ8 (entryXOf_mem_Icc _).2⟩, hΘ₀⟩
    d hd1 hRB R
  rw [hRsv] at hsv1
  exact (Tower.landing_continuous_aux_clock _ _ hϖ.ne' _).le.trans'
    ((ofSlow_strictMono hϖ).monotone (by linarith))

/-- The level scale of stage `k` is positive when `κ_c`, `ψ₀`, `ϖ_k`, `A_flat4` and `k̂` at the
manoeuvre start are positive. -/
private theorem lemmaH0R_of_Lr_aux_levelScale_pos {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T₁ : TowerData g κc Pr) (k : ℕ) (hκ : 0 < κc)
    (hψ : 0 < T₁.pl.psi0 (k + 1)) (hϖ : 0 < T₁.pl.varpiS k) (hA4 : 0 < T₁.pl.Aflat4 (k + 1))
    (hkhat : 0 < T₁.pl.khat k (T₁.pl.manStart (k + 1))) : 0 < T₁.pl.levelScale k := by
  unfold Tower.TowerData.levelScale
  exact div_pos (pos_of_mul_pos_right hϖ hψ.le) (mul_pos (Real.sqrt_pos.2 (mul_pos hκ hA4)) hkhat)

/-- After the manoeuvre start the drive of layer `k + 1` is positive and its growth increases until
landing. -/
private theorem lemmaH0R_of_Lr_aux_growthMono {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (hW : LandingWindowsW)
    (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cn : ℝ → ℝ) (b : RingBaseParams g)
    (T T₁ : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k) (c : Tower.ControlMember Tower.flatScheme)
    (pn : LayerParams) (hSR : T.StateRed Cn k)
    (hsr : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₁ k c pn.β pn.Λ pn.aPrev)
    (hp : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₁ k c pn.β pn.Λ
      pn.aPrev (T₁.pl.t (k + 1)))
    (hrg : T₁.RunRegular k (T₁.pl.t (k + 1))) (hex : StageExitRing T k T₁ (T₁.pl.t (k + 1)))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T₁.pl.psi0 (k + 1)) (flatControl s)
        (T₁.pl.childC k (T₁.pl.ofSlow k s)) < 1) →
      overTilt (T₁.pl.psi0 (k + 1)) (flatControl sv) (T₁.pl.childC k (T₁.pl.ofSlow k sv)) = 1 →
      T₁.pl.ofSlow k sv ≤ T₁.pl.t (k + 1) → 1 ≤ sv)
    (hdm : DressedManoeuvreRing T₁ k (T₁.pl.t (k + 1)) (T₁.pl.t (k + 1)))
    (hcD : c.D ≤ if k = 1 then rbD2 else rsD2) (hls : 0 < T₁.pl.levelScale k)
    (hWD : T₁.pl.whatD (k + 1) (T₁.pl.t (k + 1)) = 0) :
    (∀ t' ∈ Ioo (T₁.pl.manStart (k + 1)) (T₁.pl.t (k + 1)), 0 < T₁.pl.whatD (k + 1) t') ∧
      MonotoneOn (T₁.pl.growth (k + 1)) (Icc (T₁.pl.manStart (k + 1)) (T₁.pl.t (k + 1))) := by
  have hms : T₁.pl.manStart (k + 1) ≤ T₁.pl.t (k + 1) := hsr.tD_gt.2.le
  obtain ⟨hψ, hψ800, hman, -⟩ := hex
  obtain ⟨hϖ, -, hΘ₀, -, -, hw, -⟩ := hman hms
  obtain ⟨d, hd1, hbig, hsmall, hsol, -⟩ := hdm.2.2.2.2.2.2.2.2.2.1
  obtain ⟨ψref, -, -, sv, σv, hsv, hb, hc, -, -, hSD⟩ := hsr.manoeuvre
  have hof_slow := Tower.landing_continuous_aux_clock _ _ hϖ.ne'
  have hslow_mono := slow_strictMono hϖ
  have hofmono := (ofSlow_strictMono hϖ).monotone
  have hof : T₁.pl.ofSlow k (sv + c.D) = T₁.pl.t (k + 1) := by rw [← hSD, hof_slow]
  have hzV : ∀ s, (T₁.pl.zOf k s).V =
      T₁.pl.psi0 (k + 1) * T₁.pl.levelScale k * T₁.pl.whatD (k + 1) (T₁.pl.ofSlow k s) :=
    fun _ ↦ rfl
  have htan : 0 < Real.tan (T₁.pl.psi0 (k + 1)) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hψ (by linarith [Real.pi_gt_three])
  have hC : ∀ s ∈ Icc sv (sv + c.D), 0 < (T₁.pl.zOf k s).C := fun s hs ↦
    (div_pos hψ htan).trans_le (hdm.2.2.1 _
      ⟨ofSlow_zero.symm.trans_le (hofmono (hsv.le.trans hs.1)), hof ▸ hofmono hs.2⟩
      ⟨sv, ⟨hsv.le, (slow_ofSlow hϖ.ne' s).ge.trans' hs.1⟩, hc⟩)
  have hΦ' : 1 ≤ (T₁.pl.zOf k (sv + c.D)).Φ := by
    rw [← hSD]
    exact hdm.2.2.2.2.2.2.2.2.2.2.1 _ ⟨hms, le_rfl⟩
      ⟨sv, ⟨hsv.le, by rw [hSD]; linarith [c.pos]⟩, hc⟩
  obtain ⟨M, hMD, hMsv, htraj⟩ :=
    theoremHR_runDressed_aux_flatManoeuvre K hK χ₀ hχ η Cn b T T₁ k hk c pn.β pn.Λ pn.aPrev
      (T₁.pl.t (k + 1)) hSR hp hrg hϖ hψ hΘ₀ hsvc (by linarith) d hd1 hbig hsmall hsol sv hsv hb
      hc hof.le hC hΦ'
  have hSDeq : M.SD = sv + c.D := by
    change M.R.sv + M.D = sv + c.D; rw [hMD]; exact congrArg (· + c.D) hMsv
  have hyV : (M.y M.SD).V = 0 := by
    have htr : M.traj M.SD = M.y M.SD := by
      unfold ReducedSystem.FlatManoeuvre.traj ReducedSystem.FlatManoeuvre.SD
      rw [ite_eq_right (by linarith [M.D_pos]), ite_eq_left le_rfl]
    rw [← htr, htraj M.SD ⟨by rw [hSDeq]; linarith [c.pos], le_rfl⟩, hzV, hSDeq, hof, hWD,
      mul_zero]
  obtain ⟨hmono, hVpos, -⟩ := selected_member_monotone hW
    ⟨⟨hψ, by linarith, entryXOf_mem_Icc _, hw,
      InBox.cell_of_le hψ hψ800 (entryXOf_mem_Icc _).2⟩, hΘ₀⟩
    hd1 k hk hbig hsmall M (by rw [hMD]; exact hcD)
    hyV
  have hslowU : T₁.pl.slow k (T₁.pl.t (k + 1)) = M.SD := by rw [hSDeq, hSD]
  have hslow0 : T₁.pl.slow k (T₁.pl.manStart (k + 1)) = 0 := mul_eq_zero_of_right _ (sub_self _)
  have hmem : ∀ u ∈ Icc (T₁.pl.manStart (k + 1)) (T₁.pl.t (k + 1)), T₁.pl.slow k u ∈ Icc 0 M.SD :=
    fun u hu ↦ ⟨hslow0.symm.trans_le (hslow_mono.monotone hu.1),
      (hslow_mono.monotone hu.2).trans_eq hslowU⟩
  refine ⟨fun t' ht' ↦ ?_, fun u hu v hv huv ↦ ?_⟩
  · have hs : T₁.pl.slow k t' ∈ Ioo 0 M.SD :=
      ⟨hslow0.symm.trans_lt (hslow_mono ht'.1), (hslow_mono ht'.2).trans_eq hslowU⟩
    have hV := hVpos _ hs
    rw [htraj _ ⟨hs.1.le, hs.2.le⟩, hzV, hof_slow] at hV
    exact pos_of_mul_pos_right hV (mul_pos hψ hls).le
  · simpa only [htraj _ (hmem u hu), htraj _ (hmem v hv), growth_tail_ring_aux_zOf, hof_slow] using
      hmono (hmem u hu) (hmem v hv) (hslow_mono.monotone huv)

/-- Choice under a guard: from `Q → ∃ x, P x` and an inhabitant one gets `∃ x, Q → P x`. -/
private theorem lemmaH0R_of_Lr_aux_guardedChoice {α : Type*} {Q : Prop} {P : α → Prop} (a₀ : α)
    (h : Q → ∃ x, P x) : ∃ x, Q → P x :=
  (em Q).elim (fun q ↦ (h q).imp fun _ hx _ ↦ hx) fun q ↦ ⟨a₀, fun q' ↦ (q q').elim⟩

section SeededFamily
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {K : KOp} {hK : Ring3D.KaxiFacts g.r₀ K}
  {χ₀ : R2 → ℝ} {hχ : Layer.IsCorrectorBumpN g χ₀} {η : ℝ → ℝ}
  {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ} {Kc : ThrConsts} {b : RingBaseParams g}
  {T : TowerData g κc Pr} {k : ℕ} {βnext : ℝ}

/-- Along a partial run of the next stage, `ψ₀ (k + 1) = steerSched (k + 1) * aPrev^(-1/3)`. -/
private theorem psi0_eq_of_partialRun {pde : PDEIface g κc Pr} {T' : TowerData g κc Pr}
    {c : Tower.ControlMember Tower.flatScheme} {β Λ a t₁ : ℝ}
    (hr : T.IsPartialRun pde K T' k c β Λ a t₁) :
    T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * a ^ (-(1 / 3 : ℝ)) := by
  change (T'.pl.P (k + 1)).psi0 = _
  unfold LayerParams.psi0
  rw [hr.2.2.1, hr.2.2.2.2.2.2.2.1]

/-- Every scheduled choice of layer parameters and control starts a regular partial run at `t_k`. -/
private theorem exists_initial_partialRun
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (p : LayerParams) (hps : p.steer = T.pl.steerSched (k + 1))
    (c : Tower.ControlMember Tower.flatScheme) :
    ∃ T₀ : TowerData g κc Pr,
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₀ k c p.β p.Λ p.aPrev (T.pl.t k) ∧
      T₀.BaseOKRing Cn b ∧ T₀.RunRegular k (T.pl.t k) ∧ T₀.pl.manStart (k + 1) = T.pl.t k + 1 := by
  have hk1 := hD.hk
  have hSR := hD.state.1
  obtain ⟨cS, hSt, -, -, -, ε, hε, -, hregε, hψε, hderε⟩ := hD.self
  have h0 : 0 < T.pl.t k := by
    have h := hSR.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by simp) (show k ∈ {i | i ≤ k} by simp)
      (by omega)
    rwa [hSR.t_zero] at h
  have hψd : DifferentiableAt ℝ T.pl.ψ (T.pl.t k) :=
    (hψε.differentiableOn (by simp) _ ⟨h0.le, by linarith⟩).differentiableAt
      (Icc_mem_nhds h0 (by linarith))
  have hu : UniqueDiffWithinAt ℝ (Icc (T.pl.t k) (T.pl.t k + ε)) (T.pl.t k) :=
    uniqueDiffOn_Icc (by linarith) _ ⟨le_rfl, by linarith⟩
  have hkc := hSt.kin_cont
  have hkin := hSt.kin_realised
  have hst := hSt.steering
  have hnk := hSt.nodeKin
  have huK := hSt.usesK
  unfold TowerData.UsesKOn at huK
  rw [Nat.sub_add_cancel hk1] at hkc hkin hst hnk huK
  obtain ⟨T₀, h₀, hB₀, hms₀, -, -, hreg₀⟩ :=
    initial_partialRun_regular K hK χ₀ hχ η Cn T b k p c hD.base (fun h ↦ absurd h (by omega)) hps
      (sfR_book_aux_steerSched_pos hSR hD.kpos (k + 1) (by omega) le_rfl)
      (fun _ h ↦ by
        have h32 := (hSR.W3_stretch k hk1 le_rfl).1
        rw [h, norm_zero, mul_zero] at h32
        linarith)
      hSR.S9_smooth hψd
      (by rw [← hψd.derivWithin hu]; exact (hderε _ ⟨le_rfl, by linarith⟩).derivWithin hu)
      hkc hkin hst (Or.inr hnk) huK
      (by simpa [Tower.TowerData.tIn] using hSR.node_ins (k + 1) (by omega) le_rfl)
      (fun h ↦ absurd h (by omega)) (hregε.mono (by linarith))
  exact ⟨T₀, h₀, hB₀, hreg₀, hms₀ hk1⟩

/-- A partial run keeps `NStar β_j ≤ N_j`, `N_n² ≤ N_{n+1}` and the base bounds on `log N_1`. -/
private theorem freq_thresholds_of_partialRun
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    {c : Tower.ControlMember Tower.flatScheme} {T' : TowerData g κc Pr} {Λnext a t₁ : ℝ}
    (hr : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext a t₁)
    (hN : NStar βnext ≤ (T'.pl.P (k + 1)).N)
    (hlog : 2 * Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N)) :
    (∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j) ∧
      (∀ n, 1 ≤ n → n ≤ k → T'.pl.N n ^ 2 ≤ T'.pl.N (n + 1)) ∧
      g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) ∧ T'.pl.base.A0 ≤ Real.log (T'.pl.N 1) := by
  have hk1 := hD.hk
  have hSR := hD.state.1
  obtain ⟨hsc, -, -, hbase⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hr.1.pl hSR.t_mono
  have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
  have hposN : ∀ j, 1 ≤ j → 0 < T'.pl.N j := fun j _ ↦
    TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl j
  refine ⟨fun j hj1 hjk ↦ ?_, fun n hn1 hnk ↦ ?_, ?_, ?_⟩
  · rcases hjk.lt_or_eq with hlt | rfl
    · obtain ⟨-, -, hP, hN', -⟩ := hsc j (by omega)
      rw [hP, hN']; exact hD.thr j hj1 (by omega)
    · rw [hr.2.1, hNk1]; exact hN
  · refine (Real.log_le_log_iff (pow_pos (hposN n hn1) 2) (hposN (n + 1) (by omega))).1 ?_
    rw [Real.log_pow, Nat.cast_ofNat]
    rcases hnk.lt_or_eq with hlt | heq
    · rw [(hsc n hnk).2.2.2.1, (hsc (n + 1) hlt).2.2.2.1]
      exact (hSR.S7_gauge n hn1 (by omega)).2.2.2
    · rw [heq, (hsc k le_rfl).2.2.2.1, hNk1]; exact hlog
  · rw [(hsc 1 hk1).2.2.2.1]; exact hD.basesmall.2.2.2.2.1
  · rw [(hsc 1 hk1).2.2.2.1, hbase]; exact hD.basesmall.2.1

/-- In the stage window, layer `k + 1` has an `H¹` bound with a constant below `1000/ψ₀²`. -/
private theorem exists_H1m_lt_at
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (p : LayerParams) {c : Tower.ControlMember Tower.flatScheme}
    (hcD : c.D ≤ if k = 1 then rbD2 else rsD2) {T' : TowerData g κc Pr} (hB' : T'.BaseOKRing Cn b)
    {w t₁ : ℝ} (htk : T.pl.t k < w)
    (hrunW : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c p.β p.Λ p.aPrev w)
    (hregW : T'.RunRegular k w) (hϖ : T'.pl.manStart (k + 1) ≤ w → 0 < T'.pl.varpiS k)
    (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ8 : T'.pl.psi0 (k + 1) ≤ 1 / 800)
    (hU4 : T'.pl.manStart (k + 1) ≤ w → T'.pl.slow k w ≤ 4)
    (hdm : T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁)
    (hgpos : ∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) (hwin : StageWindowRing T k T' w)
    (hw' : T'.pl.manStart (k + 1) ≤ w →
      0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
        T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
        T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
          (T'.pl.manStart (k + 1)) ≤ 3 / 2)
    (hμ : ∀ s ∈ Icc (T.pl.t k) w, ContinuousOn (T'.nbg (k + 1) s).mu
      (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ))
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20)
    (hpreW : w < T'.pl.manStart (k + 1) → ∀ s ∈ Ioc (T.pl.t k) w,
      (0.9967 * T'.pl.sigmaFlat k ≤ (T'.nbg (k + 1) s).sigma κc ∧ (T'.nbg (k + 1) s).sigma κc ≤
        1.0032 * T'.pl.sigmaFlat k) ∧
      (∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
        T'.IsKinOnRing (k + 1) s R →
        (ContinuousOn R.ac (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ) ∧
          ContinuousOn R.bc (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) ∧
        ∀ u ∈ Icc (T.pl.t k) s, 0 < R.ac u ∧ R.ac u ≤ 1.32 ∧ 0 < R.bc u ∧
          (u ≤ T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc → R.ac u ≤ 3 / 2 ∧ |R.bc u| ≤ 3 / 2)) ∧
      (∀ u ∈ Icc (T.pl.t k) s,
        T'.pl.whatD (k + 1) u ≤ (0.32 / T'.pl.psi0 (k + 1)) * T'.pl.growth (k + 1) u ∧
        (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc ≤ u → 0.619 * T'.pl.growth (k + 1) u ≤
          T'.pl.whatD (k + 1) u)) ∧
      (∀ u ∈ Icc (T.pl.t k) s,
        1 ≤ T'.pl.growth (k + 1) u ∧ 0 ≤ T'.pl.whatD (k + 1) u ∧ T'.pl.whatD (k + 1) u ≤
          1.44 * T'.pl.growth (k + 1) u)) :
    ∃ C' : ℝ, 0 < C' ∧ C' < 1000 / T'.pl.psi0 (k + 1) ^ 2 ∧ T'.pl.H1m (k + 1) C' w := by
  have hψ100 : T'.pl.psi0 (k + 1) ≤ 1 / 100 := hψ8.trans (by norm_num)
  have hk := hD.hk
  have hSR := hD.state.1
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := (hrunW.1.pl.times k le_rfl).1
  have htkms : T.pl.t k ≤ T'.pl.manStart (k + 1) := hrunW.2.2.2.2.1.le
  have ht0 : 0 ≤ T.pl.t k :=
    hSR.t_zero ▸ hSR.t_mono.monotoneOn (Nat.zero_le k) (show k ≤ k from le_rfl) (Nat.zero_le k)
  have hσs : ∀ s ∈ Icc (T.pl.t k) w, (T'.nbg (k + 1) s).sigma κc =
      (T'.nbg (k + 1) w).sigma κc := fun s hs ↦ by
    simp only [Layer.Background.sigma, Layer.Background.Aflat, Layer.Background.G, TowerData.nbg,
      min_eq_left (htIn.trans_le hs.1), min_eq_left (htIn.trans_le htk.le), max_self]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrealW, hNK, -⟩ := id hrunW
  obtain ⟨R, hKin, -⟩ := hrealW (k + 1) (by omega) le_rfl
  by_cases hms : T'.pl.manStart (k + 1) ≤ w
  · have hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) := hgpos _ ⟨htkms, hms⟩
    obtain ⟨hls, hσw, hburnw, hrowsw, hWGw⟩ := hwin hms
    obtain ⟨d, hd1, hbig, hsmall, hsol, hfeedd⟩ := (hdm hms).2.2.2.2.2.2.2.2.2.1
    have hsvc := manR_dressed_s_tr_2_aux_svc (K := K) (hK := hK) (χ₀ := χ₀) (hχ := hχ) (η := η)
      (b := b) (T := T) (k := k) (Cn := Cn) (βnext := p.β) (Λnext := p.Λ) (aPrevNext := p.aPrev)
      (c := c) (T' := T') (t₁ := w) hk hSR hrunW hregW (hϖ hms) hψ₀ hψ100 hΘ₀ (hU4 hms) d hd1
      hbig hsmall hsol
    have hAfl : ∀ s ∈ Icc (T.pl.t k) w, (T'.nbg (k + 1) s).Aflat = T'.pl.Aflat4 (k + 1) := by
      intro s hs
      have hflat := chainR_burnin_aux_flat b T' hB'.GamBar_eq (T'.xc (T'.pl.tIn (k + 1)))
        (hregW.siteOK _ (by rw [htIn]; exact ⟨ht0, htk.le⟩))
      refine (K0e_nbg_Aflat T' (k + 1) s (by rw [htIn]; exact hs.1) hflat.fderiv
        hflat.differentiableAt (fun i hi ↦ ?_)
        (hNK.insert (k + 1) (by omega) le_rfl (by rw [htIn]; exact htk.le))).1
      have hmem : (T'.pl.tIn (k + 1), (0 : R2)) ∈ Icc (T'.pl.tIn i) w ×ˢ (univ : Set R2) :=
        ⟨⟨hregW.tIn_mono i (k + 1) (by omega) le_rfl, by rw [htIn]; exact htk.le⟩, mem_univ _⟩
      have hslice : ContDiffWithinAt ℝ ∞ (fun x : R2 ↦ T'.pl.θL i (T'.pl.tIn (k + 1)) x) univ 0 :=
        (hregW.thL i (by omega) (T'.pl.tIn (k + 1), 0) hmem).comp 0
          (contDiffWithinAt_const.prodMk contDiffWithinAt_id) (fun x _ ↦ ⟨hmem.1, mem_univ _⟩)
      exact (hslice.differentiableWithinAt (by simp)).differentiableAt Filter.univ_mem
    obtain ⟨C, hC1, hClt, htail⟩ :=
      growing_H1R_along hD.lw K hK χ₀ hχ η Cn b T T' k hk c hcD p.β p.Λ p.aPrev w hSR hrunW hregW
        htkms (hϖ hms) hψ₀ hψ8 hΘ₀ hsvc d hd1 hbig hsmall (fun _ ↦ hsol)
        (fun sv h0 hb hc ↦ hov sv ⟨h0, hb, hc⟩) (hdm hms).2.2.1 hgpos hls
        (fun s hs ↦ by rw [hσs s hs]; exact hσw) (hw' hms) hμ
        (fun s hs ↦ by rw [hσs s hs]; exact hburnw)
        (fun s hs u hu ↦ by rw [hσs s hs]; exact hWGw u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩)
        hAfl (fun s hs ↦ conjFactor_eq_exp_imu K hK χ₀ hχ η b T T' k c p.β p.Λ p.aPrev w hrunW
          hregW (k + 1) le_rfl s ⟨by rw [htIn]; exact hs.1, hs.2⟩) (fun _ ↦ hfeedd)
    obtain ⟨hcont, hrw⟩ := hrowsw R hKin
    refine ⟨C, by linarith, hClt, fun s hs u hu ↦ ?_⟩
    rw [htIn] at hs
    refine htail w ⟨htk.le, le_rfl⟩ R hKin hcont (fun u hu ↦ ?_) s hs u hu
    obtain ⟨h1, -, h3, h4⟩ := hrw u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
    exact ⟨h1, h3, h4⟩
  · rw [not_le] at hms
    obtain ⟨hσw, hrows, hWG, -⟩ := hpreW hms w ⟨htk, le_rfl⟩
    have hσf : 0 < T'.pl.sigmaFlat k := by
      obtain ⟨hsc, -, -, -⟩ :=
        TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrunW.1.pl hSR.t_mono
      rw [(hsc k le_rfl).2.2.2.2.2.2.2.1]
      exact Real.sqrt_pos.2 (mul_pos hD.kpos (hSR.Aflat_pos k le_rfl))
    obtain ⟨C, hC1, hClt, htail⟩ :=
      growing_H1R_pre K hK χ₀ hχ η b T T' k hk c p.β p.Λ p.aPrev w hrunW hψ₀ hψ100 hgpos
        (fun s hs ↦ by rw [hσs s hs]; linarith [hσw.1])
        hμ (fun s hs u hu ↦ by
          rw [hσs s hs, ← hσs w ⟨htk.le, le_rfl⟩]; exact hWG u ⟨hu.1, hu.2.trans hs.2⟩)
    obtain ⟨hcont, hrw⟩ := hrows R hKin
    refine ⟨C, by linarith, hClt, fun s hs u hu ↦ ?_⟩
    rw [htIn] at hs
    refine htail w ⟨htk.le, le_rfl⟩ R hKin hcont (fun u hu ↦ ?_) s hs u hu
    obtain ⟨h1, -, h3, h4⟩ := hrw u hu
    exact ⟨h1, h3, h4⟩

/-- After the manoeuvre start the growth of layer `k + 1` is positive and at least `(1 - 0.47)`
times its value at the manoeuvre start. -/
private theorem growth_pos_floor_at
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (p : LayerParams) {c : Tower.ControlMember Tower.flatScheme}
    (hcD : c.D ≤ if k = 1 then rbD2 else rsD2) {T' : TowerData g κc Pr} {w t₁ : ℝ}
    (hms : T'.pl.manStart (k + 1) ≤ w)
    (hrunW : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c p.β p.Λ p.aPrev w)
    (hregW : T'.RunRegular k w) (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1))
    (hψ8 : T'.pl.psi0 (k + 1) ≤ 1 / 800) (hU4 : T'.pl.slow k w ≤ 4)
    (hdm : DressedManoeuvreRing T' k w t₁)
    (hgpos : ∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) (hwin : StageWindowRing T k T' w)
    (hw' : 0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
        T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
      T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1)) ≤ 3 / 2)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20) :
    ∀ u ∈ Icc (T'.pl.manStart (k + 1)) w, 0 < T'.pl.growth (k + 1) u ∧
      (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤ T'.pl.growth (k + 1) u := by
  have hψ100 : T'.pl.psi0 (k + 1) ≤ 1 / 100 := hψ8.trans (by norm_num)
  have hk := hD.hk
  have hSR := hD.state.1
  have hΘ₀ : 0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) :=
    hgpos _ ⟨hrunW.2.2.2.2.1.le, hms⟩
  obtain ⟨d, hd1, hbig, hsmall, hsol, -⟩ := hdm.2.2.2.2.2.2.2.2.2.1
  have hsvc := manR_dressed_s_tr_2_aux_svc (K := K) (hK := hK) (χ₀ := χ₀) (hχ := hχ) (η := η)
    (b := b) (T := T) (k := k) (Cn := Cn) (βnext := p.β) (Λnext := p.Λ) (aPrevNext := p.aPrev)
    (c := c) (T' := T') (t₁ := w) hk hSR hrunW hregW hϖ hψ₀ hψ100 hΘ₀ hU4 d hd1 hbig hsmall
    hsol
  obtain ⟨hpos, -, hfloor⟩ :=
    childR_growth_pos_along hD.lw K hK χ₀ hχ η Cn b T T' k hk c hcD p.β p.Λ p.aPrev w hSR hrunW
      hregW hms hϖ hψ₀ hψ8 hΘ₀ hsvc d hd1 hbig hsmall (fun _ ↦ hsol)
      (fun sv h0 hb hc ↦ hov sv ⟨h0, hb, hc⟩) hdm.2.2.1 ⟨by linarith [hw'.1], hw'.2⟩
      (by linarith [(hwin hms).1.1])
  exact fun u hu ↦ ⟨hpos u hu, hfloor u hu⟩

/-- A ratio within `1/50` of `√2`, scaled by a factor at least `0.95`, is at least `0.63`. -/
private theorem le_mul_div_of_abs_div_sub_sqrt_two_le {lam V G : ℝ} (hlam : 0.95 ≤ lam)
    (h : |V / G - Real.sqrt 2| ≤ 1 / 50) : 0.63 ≤ lam * V / G := by
  have hs2 : (1.41 : ℝ) ≤ Real.sqrt 2 := by cega
  have hq : 1.39 ≤ V / G := by linarith [(abs_le.1 h).1]
  rw [mul_div_assoc]
  calc (0.63 : ℝ) ≤ 0.95 * 1.39 := by norm_num
    _ ≤ lam * (V / G) := mul_le_mul hlam hq (by norm_num) (by linarith)

end SeededFamily

/-- The stage family built from a window seeded at `a₁`, whose amplitude keeps any property `Q` that
seeded windows land in. -/
theorem lemmaH0R_of_Lr {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (hηb : ∀ s ≥ 0, b.η s = η (s / g.R₀))
    (hlam : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme)
      (T' : TowerData g κc Pr) (t₁ : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' t₁ →
      NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (CM : ℕ → ℝ)
    (hthr : RingThresholdHyps κc Pr K hK χ₀ hχ η NStar Cr Cn Cε En EnFloor b CM)
    (hhalf : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 →
      NStar (T'.pl.P j).β ≤ T'.pl.N j →
      T'.gaugeL En j ≤ T'.gaugeL Cn j / 2)
    (hthrEn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
      T'.pl.N j → NEn (T'.pl.P j).β ≤ T'.pl.N j)
    (hthrCd : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
      T'.pl.N j → NCd (T'.pl.P j).β ≤ T'.pl.N j)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (hR : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme)
      (T' : TowerData g κc Pr) (t₁ : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' t₁ →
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
      ∀ s ∈ Icc (T.pl.t k) t₁, (T'.pl.manStart (k + 1) ≤ s → aPrev' = T'.pl.frakAman k) →
      (∀ s' ∈ Icc (T.pl.t k) s, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
        s' ∧ StageCarried Cn T T' k s') →
      TowerEstimates.TowerData.ClassFacts T'.pl k s → WindowsEvalRing Cn T'.pl k s)
    (hKfix : (sfRcDen g b)⁻¹ ∈ Kc.fixed ∧ (sfRcSig g b)⁻¹ ∈ Kc.fixed)
    (hR3 : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme)
      (T' : TowerData g κc Pr) (t₁ : ℝ),
      c.D ≤ (if k = 1 then rbD2 else rsD2) →
      κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrev' →
      aPrev' ≤ κc * (Real.exp 0.123 * T.pl.Aflat k) →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' t₁ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      T.pl.t k < t₁ →
      (∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) t₁, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      (∃ CX : ℝ, 0 < CX ∧ CX ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
        ∀ s ∈ Icc (T.pl.t k) t₁,
        ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
          T'.IsKinOnRing (k + 1) s R →
          ∀ t ∈ Icc (T.pl.t k) s, Layer.PhaseRegimeRing g (R.X t) (T'.pl.P (k + 1)).M
            (T'.pl.P (k + 1)).gammaStar CX
            ((T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell)) ∧
      (∀ w ∈ Ioc (T.pl.t k) t₁, ∫ t in (T'.nbg (k + 1) w).tIn..(T'.nbg (k + 1) w).τ,
        |(T'.nbg (k + 1) w).mu t| ≤ 1e-7))
    (c₀ : Tower.ControlMember Tower.flatScheme) (hc₀D : c₀.D ≤ (if k = 1 then rbD2 else rsD2))
    (a₁ : ℝ) (ha₁ : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ a₁ ∧
      a₁ ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (Q : ℝ → Prop) (hQ₁ : Q a₁)
    (hQ : ∀ (W : TowerData g κc Pr) (tW : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K W k c₀ βnext Λnext a₁ tW →
      W.BaseOKRing Cn b →
      W.RunRegular k tW → W.pl.manStart (k + 1) = tW →
      (∀ s ∈ Ico (T.pl.t k) tW, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T W k
        s ∧ StageCarried Cn T W k s ∧
        (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(W.nbg (k + 1) s).kappaC t| ≤ 2 * κc)) →
      Q (W.pl.frakAman k))
    (hcapR : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme)
            (T' : TowerData g κc Pr) (t₁ : ℝ),
      c.D ≤ (if k = 1 then rbD2 else rsD2) →
      κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrev' →
      aPrev' ≤ κc * (Real.exp 0.123 * T.pl.Aflat k) → Q aPrev' →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' t₁ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      t₁ ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
        3.75 / (T.pl.steerSched (k + 1) *
          (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
      ∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w →
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' w →
        T'.RunRegular k w →
        (T'.pl.manStart (k + 1) ≤ w → 0 < T'.pl.varpiS k) → 0 < T'.pl.psi0 (k + 1) →
        T'.pl.psi0 (k + 1) ≤ 1 / 800 →
        (T'.pl.manStart (k + 1) ≤ w → T'.pl.slow k w ≤ 4) →
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
          StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
          Tower.StageH2 T'.pl k u) →
        (∀ s ∈ Icc (T.pl.t k) w, StageRecords
          (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s) →
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k w →
        (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
        (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
        StageWindowRing T k T' w →
        (T'.pl.manStart (k + 1) ≤ w →
          0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
            T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
            T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
              (T'.pl.manStart (k + 1)) ≤ 3 / 2) →
        (∀ s ∈ Icc (T.pl.t k) w, ContinuousOn (T'.nbg (k + 1) s).mu
          (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) →
        (∀ t ∈ Icc (T.pl.t k) w, |(T'.nbg (k + 1) w).kappaC t / (κc * T'.conjFactor (k + 1) t) -
          1| ≤ 1e-6 ∧ |(T'.nbg (k + 1) w).kappaC t| ≤ 2 * κc) →
        (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20) →
        ∀ u ∈ Icc (T.pl.t k) w, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp Λnext)
    (hgain85 : ∀ (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr),
      c.D ≤ (if k = 1 then rbD2 else rsD2) →
      κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrev' →
      aPrev' ≤ κc * (Real.exp 0.123 * T.pl.Aflat k) → Q aPrev' →
      T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev' →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrev'
        (T'.pl.t (k + 1)) →
      T'.BaseOKRing Cn b → T'.RunRegular k (T'.pl.t (k + 1)) →
      (∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)),
          StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
          StageCarried Cn T T' k s ∧
            T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) s ∧
            TowerEstimates.TowerData.ClassFacts T'.pl k s ∧
            (∃ (Cring : ℕ → ℝ) (εring : ℝ),
              RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext aPrev'
              s Cn Cε Cring εring ∧
              ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
              2 * Cring m ≤ (T'.pl.P m).gauge (Cn (T'.pl.P m).β)) ∧
            StageExitRing T k T' s ∧
            (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m s) ∧
            (T'.pl.manStart (k + 1) ≤ s → DressedManoeuvreRing T' k s (T'.pl.t (k + 1))) ∧
            (T'.pl.manStart (k + 1) ≤ s →
              ∀ s' ∈ Icc 0 (T'.pl.slow k s), |T'.pl.realEps1 k s'| ≤ 0.0015 ∧
              |T'.pl.realEps2 k s'| ≤ 0.0015 ∧ |T'.pl.realEps3 k s'| ≤ 0.0015 ∧
              |T'.pl.realLam k s'| ≤ 3.2e-4 ∧ |T'.pl.realEta k s'| ≤ 1e-10) ∧
            (T.pl.t k < s → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k s) ∧
            (T'.pl.manStart (k + 1) ≤ s → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) s,
              0 < T'.pl.growth (k + 1) u ∧
              (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤ T'.pl.growth (k + 1) u) ∧
            (∀ u ∈ Icc (T.pl.t k) s, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp Λnext) ∧
              StageWindowRing T k T' s ∧
              (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
                |(T'.nbg (k + 1) s).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
                |(T'.nbg (k + 1) s).kappaC t| ≤ 2 * κc) ∧
            GwClause T T' k Λnext s) →
      T'.pl.t (k + 1) - T.pl.t k ≤ 2 →
      T'.pl.manStart (k + 1) ≤ T'.pl.ofSlow k (8 / 5) → T'.pl.ofSlow k (8 / 5) ≤ T'.pl.t (k + 1) →
      T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5)) ≤ Real.exp Λnext)
    :
    ∃ aStar : ℝ, Q aStar ∧ ∃ run : Tower.ControlMember Tower.flatScheme → TowerData g κc Pr,
      (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
        T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c) k c βnext Λnext aStar) ∧
        (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → (run c).BaseOKRing Cn b) ∧
      (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → ∀ T'' : TowerData g κc Pr,
        T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'' k c βnext Λnext aStar →
        T''.BaseOKRing Cn b →
        T''.RunRegular k (T''.pl.t (k + 1)) →
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'' k c βnext Λnext aStar
          (T''.pl.t (k + 1)) →
        T''.pl.t (k + 1) ≤ T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
          3.75 / (T.pl.steerSched (k + 1) *
            (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ))) →
        ∀ t' ∈ Icc (T.pl.t k) (min ((run c).pl.t (k + 1)) (T''.pl.t (k + 1))),
          T''.pl.ψ t' = (run c).pl.ψ t' ∧ T''.xc t' = (run c).xc t') ∧
      (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) → (run c).pl.t (k + 1) ≤
        T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) +
          3.75 / (T.pl.steerSched (k + 1) *
            (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)))) ∧
      (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c) k c βnext Λnext aStar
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
        (run c).pl.manStart (k + 1) ≤ (run c).pl.ofSlow k (8 / 5) ∧ (run c).pl.ofSlow k (8 / 5) ≤
          (run c).pl.t (k + 1) ∧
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
              RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T (run c) b Kc k c βnext Λnext
              aStar s Cn Cε Cring εring ∧
              ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
              2 * Cring m ≤ ((run c).pl.P m).gauge (Cn ((run c).pl.P m).β)) ∧
            StageExitRing T k (run c) s ∧
            (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes (run c) Cn m s) ∧
            ((run c).pl.manStart (k + 1) ≤ s →
              DressedManoeuvreRing (run c) k s ((run c).pl.t (k + 1))) ∧
            ((run c).pl.manStart (k + 1) ≤ s →
              ∀ s' ∈ Icc 0 ((run c).pl.slow k s), |(run c).pl.realEps1 k s'| ≤ 0.0015 ∧
              |(run c).pl.realEps2 k s'| ≤ 0.0015 ∧ |(run c).pl.realEps3 k s'| ≤ 0.0015 ∧
              |(run c).pl.realLam k s'| ≤ 3.2e-4 ∧ |(run c).pl.realEta k s'| ≤ 1e-10) ∧
            (T.pl.t k < s → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn (run c) Cn k s) ∧
              StageWindowRing T k (run c) s ∧
              (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
                |((run c).nbg (k + 1) s).kappaC t / (κc * (run c).conjFactor (k + 1) t) - 1| ≤
                1e-6 ∧ |((run c).nbg (k + 1) s).kappaC t| ≤ 2 * κc))) ∧
      (∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
              Tower.TowerData.landingFn Tower.flatScheme k (fun c' ↦ (run c').pl) c.D = 0 →
        ∃ ε > 0, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K (run c) k c βnext Λnext
              aStar ((run c).pl.t (k + 1) + ε) ∧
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
              RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T (run c) b Kc k c βnext Λnext
              aStar s Cn Cε Cring εring ∧
              ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧
              2 * Cring m ≤ ((run c).pl.P m).gauge (Cn ((run c).pl.P m).β)) ∧
            StageExitRing T k (run c) s ∧
            (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes (run c) Cn m s) ∧
            ((run c).pl.manStart (k + 1) ≤ s →
              DressedManoeuvreRing (run c) k s ((run c).pl.t (k + 1) + ε)) ∧
            ((run c).pl.manStart (k + 1) ≤ s →
              ∀ s' ∈ Icc 0 ((run c).pl.slow k s), |(run c).pl.realEps1 k s'| ≤ 0.0015 ∧
              |(run c).pl.realEps2 k s'| ≤ 0.0015 ∧ |(run c).pl.realEps3 k s'| ≤ 0.0015 ∧
              |(run c).pl.realLam k s'| ≤ 3.2e-4 ∧ |(run c).pl.realEta k s'| ≤ 1e-10) ∧
            (T.pl.t k < s → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn (run c) Cn k s) ∧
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
  obtain ⟨hCM, henf, -, hnondeg, habs14, hCrCn, -, -, hGb1, -, -, -, -, -, -, hthrκR, -, hslackCn,
      -, hthr4n, -, -, -, -, -, -, -, -,
    -, hcoreL0R, -, hL0coreR, hL0roomR, hμthrR, -, hthrvlR, hvlCR, hstJR⟩ := id hthr
  set pde := PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b
  set tE := T.pl.t k + (1.09 / T.pl.sigmaFlat (k - 1) + 3.75 / (T.pl.steerSched (k + 1) *
    (κc * Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ^ (1 / 6 : ℝ)))
  have hκ : 0 < κc := hD.kpos
  have hk1 : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  have hβpos : 0 < βnext := lt_of_lt_of_le (by positivity) hD.betafloor
  have hβle : βnext ≤ 1 / 80 := by
    rcases hD.beta with h | h <;> rw [h] <;> linarith [(T.pl.P k).β_le, (T.pl.P k).β_pos]
  have hmono : ∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k := fun i hi ↦
    hSR.t_mono.monotoneOn (show i ≤ k from hi) (show k ≤ k from le_rfl) hi
  have ht0 : 0 ≤ T.pl.t k := by rw [← hSR.t_zero]; exact hmono 0 (Nat.zero_le _)
  have hAk : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hINITg : ∀ p : LayerParams, p.steer = T.pl.steerSched (k + 1) →
      ∀ c : Tower.ControlMember Tower.flatScheme, ∃ T₀ : TowerData g κc Pr,
        T.IsPartialRun pde K T₀ k c p.β p.Λ p.aPrev (T.pl.t k) ∧ T₀.BaseOKRing Cn b ∧
        T₀.RunRegular k (T.pl.t k) ∧ T₀.pl.manStart (k + 1) = T.pl.t k + 1 :=
    exists_initial_partialRun hD
  have hlamPg : ∀ p : LayerParams, p.β = βnext → p.Λ = Λnext → p.steer = T.pl.steerSched (k + 1) →
      NStar p.β ≤ p.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log p.N ∧
      T.pl.sigmaFlat k ≤ p.N ^ (p.β / 4) ∧ Real.exp 1 ≤ p.N ∧
      T.pl.N k ≤ (Real.log p.N / (2 * p.β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * p.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log p.N := by
    intro p hpβ hpΛ hps
    obtain ⟨T₀, hT₀, -⟩ := hINITg p hps c₀
    rw [hpβ, hpΛ] at hT₀
    have hN0 : (T₀.pl.P (k + 1)).N = p.N := by
      simp only [LayerParams.N, LayerParams.m0, hT₀.2.1, hT₀.2.2.2.2.2.2.1, hpβ, hpΛ]
    have hP := hlam p.aPrev c₀ T₀ (T.pl.t k) hT₀
    rwa [hN0, hT₀.2.1, ofPDE_sizes_transport_aux_sigmaFlat T T₀ k hT₀.1 hmono k le_rfl,
      ← hpβ] at hP
  have hBNDg : ∀ p : LayerParams, p.β = βnext → p.Λ = Λnext →
      κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ p.aPrev ∧
      p.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k) →
      ∀ (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t : ℝ),
      T.IsPartialRun pde K T' k c p.β p.Λ p.aPrev t → T'.BaseOKRing Cn b → T'.RunRegular k t →
      t ≤ tE → (∀ s ∈ Icc (T.pl.t k) t, StageCarried Cn T T' k s) →
      t - T.pl.t k ≤ 2 ∧ ∀ v ∈ Icc 0 t, |deriv T'.pl.ψ v| ≤ 1 := by
    intro p hpβ hpΛ hpa c T' t hr hB hrg hlen hcar
    rw [hpβ, hpΛ] at hr
    obtain ⟨ρ, μB, h⟩ := chainAt_binders_of_hyps (hD := hD) (hNR := hNR) (hrun := hr) (hB' := hB)
      (hreg := hrg) (hlam := hlam _ _ _ _ hr) (hpa := hpa) (hlogN4T := hlogN4) (hlenS := hlen)
      (hcoreL0R := hcoreL0R)
      (hL0coreR := hL0coreR) (hL0roomR := hL0roomR) (hμthrR := hμthrR) (hthrvlR := hthrvlR)
      (hvlCR := hvlCR) (hstJR := hstJR)
    exact ⟨h.2.2.2.1, psiDot_le_one_of_carried (hD := hD) (hrun := hr) (w := t)
      (hw := ⟨hr.2.2.2.1, le_rfl⟩) (hrate := fun s hs ↦ (hcar s ⟨hs.1, hs.2.le⟩).1.2.1)⟩
  have hGFg : ∀ p : LayerParams, p.β = βnext → p.Λ = Λnext → p.steer = T.pl.steerSched (k + 1) →
      κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ p.aPrev ∧
      p.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k) → Q p.aPrev →
      ∀ c : Tower.ControlMember Tower.flatScheme, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      ∀ (T' : TowerData g κc Pr) (t₁ : ℝ), T.IsPartialRun pde K T' k c p.β p.Λ p.aPrev t₁ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₁ → t₁ ≤ tE →
      (∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w → T.IsPartialRun pde K T' k c p.β p.Λ p.aPrev w →
        T'.RunRegular k w →
        (T'.pl.manStart (k + 1) ≤ w → 0 < T'.pl.varpiS k) → 0 < T'.pl.psi0 (k + 1) →
        T'.pl.psi0 (k + 1) ≤ 1 / 800 →
        (T'.pl.manStart (k + 1) ≤ w → T'.pl.slow k w ≤ 4) →
        (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
        (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
        StageWindowRing T k T' w →
        (T'.pl.manStart (k + 1) ≤ w →
          0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
            T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
            T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
              (T'.pl.manStart (k + 1)) ≤ 3 / 2) →
        (∀ s ∈ Icc (T.pl.t k) w, ContinuousOn (T'.nbg (k + 1) s).mu
          (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) →
        (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20) →
        (w < T'.pl.manStart (k + 1) → ∀ s ∈ Ioc (T.pl.t k) w,
          (0.9967 * T'.pl.sigmaFlat k ≤ (T'.nbg (k + 1) s).sigma κc ∧ (T'.nbg (k + 1) s).sigma κc ≤
            1.0032 * T'.pl.sigmaFlat k) ∧
          (∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
            T'.IsKinOnRing (k + 1) s R →
            (ContinuousOn R.ac (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ) ∧
              ContinuousOn R.bc (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) ∧
            ∀ u ∈ Icc (T.pl.t k) s, 0 < R.ac u ∧ R.ac u ≤ 1.32 ∧ 0 < R.bc u ∧
              (u ≤ T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc →
                R.ac u ≤ 3 / 2 ∧ |R.bc u| ≤ 3 / 2)) ∧
          (∀ u ∈ Icc (T.pl.t k) s,
            T'.pl.whatD (k + 1) u ≤ (0.32 / T'.pl.psi0 (k + 1)) * T'.pl.growth (k + 1) u ∧
            (T.pl.t k + 2 / (T'.nbg (k + 1) s).sigma κc ≤ u → 0.619 * T'.pl.growth (k + 1) u ≤
              T'.pl.whatD (k + 1) u)) ∧
          (∀ u ∈ Icc (T.pl.t k) s,
            1 ≤ T'.pl.growth (k + 1) u ∧ 0 ≤ T'.pl.whatD (k + 1) u ∧ T'.pl.whatD (k + 1) u ≤
              1.44 * T'.pl.growth (k + 1) u)) →
        ∃ C' : ℝ, 0 < C' ∧ C' < 1000 / T'.pl.psi0 (k + 1) ^ 2 ∧ T'.pl.H1m (k + 1) C' w) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w → T'.pl.manStart (k + 1) ≤ w →
        T.IsPartialRun pde K T' k c p.β p.Λ p.aPrev w → T'.RunRegular k w →
        0 < T'.pl.varpiS k → 0 < T'.pl.psi0 (k + 1) → T'.pl.psi0 (k + 1) ≤ 1 / 800 →
        T'.pl.slow k w ≤ 4 → DressedManoeuvreRing T' k w t₁ →
        (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) → StageWindowRing T k T' w →
        (0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
          T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
          T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
            (T'.pl.manStart (k + 1)) ≤ 3 / 2) →
        (∀ s ∈ Icc (T.pl.t k) w, ContinuousOn (T'.nbg (k + 1) s).mu
          (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) →
        (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20) →
        ∀ u ∈ Icc (T'.pl.manStart (k + 1)) w, 0 < T'.pl.growth (k + 1) u ∧
        (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤ T'.pl.growth (k + 1) u) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w →
        T.IsPartialRun pde K T' k c p.β p.Λ p.aPrev w → T'.RunRegular k w →
        (T'.pl.manStart (k + 1) ≤ w → 0 < T'.pl.varpiS k) → 0 < T'.pl.psi0 (k + 1) →
        T'.pl.psi0 (k + 1) ≤ 1 / 800 →
        (T'.pl.manStart (k + 1) ≤ w → T'.pl.slow k w ≤ 4) →
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE pde Cr T' k u ∧ StageSizes pde Cr T' k u ∧
          StageJets Cε T' k u ∧ Tower.StageH2 T'.pl k u) →
        (∀ s ∈ Icc (T.pl.t k) w, StageRecords pde Cr Cε En T T' k s) →
        pde.layerPropOn T' Cr k w →
        (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
        (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) → StageWindowRing T k T' w →
        (T'.pl.manStart (k + 1) ≤ w →
          0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
            T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
            T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
              (T'.pl.manStart (k + 1)) ≤ 3 / 2) →
        (∀ s ∈ Icc (T.pl.t k) w, ContinuousOn (T'.nbg (k + 1) s).mu
          (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ)) →
        (∀ t ∈ Icc (T.pl.t k) w, |(T'.nbg (k + 1) w).kappaC t / (κc * T'.conjFactor (k + 1) t) -
          1| ≤ 1e-6 ∧ |(T'.nbg (k + 1) w).kappaC t| ≤ 2 * κc) →
        (∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20) →
        ∀ u ∈ Icc (T.pl.t k) w, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp p.Λ) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w → (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE pde Cr T' k u ∧ StageSizes pde Cr T' k u ∧
          StageJets Cε T' k u ∧ Tower.StageH2 T'.pl k u) →
        (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
        (∀ u ∈ Icc (T.pl.t k) w, T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤
          32 * (T'.pl.P (k + 1)).thetaPark) → pde.layerPropOn T' Cr k w) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w → (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE pde Cr T' k u ∧ StageSizes pde Cr T' k u ∧
          StageJets Cε T' k u ∧ Tower.StageH2 T'.pl k u) →
        (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
        (∀ u ∈ Icc (T.pl.t k) w, T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤
          32 * (T'.pl.P (k + 1)).thetaPark) → pde.layerPropOn T' Cn k w) ∧
      (∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w → (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE pde Cr T' k u ∧ StageSizes pde Cr T' k u ∧
          StageJets Cε T' k u ∧ Tower.StageH2 T'.pl k u) →
        ∀ w' ∈ Ioc (T.pl.t k) w, ∫ t in (T'.nbg (k + 1) w').tIn..(T'.nbg (k + 1) w').τ,
          |(T'.nbg (k + 1) w').mu t| ≤ 1e-7) := by
    intro p hpβ hpΛ hps hpa hpQ c hcD T' t₁ hr hB hrg hlen
    have hr0 := hr
    rw [hpβ, hpΛ] at hr0
    have hlamR := hlam _ _ _ _ hr0
    obtain ⟨hNst, hNsq, hr₀, hA0⟩ := freq_thresholds_of_partialRun hD hr0 hlamR.1 hlamR.2.1
    have hthrκ := hthrκR T' k hk1 hNst hNsq hr₀ hA0 hGb1
    have hrW : ∀ w ∈ Icc (T.pl.t k) t₁, T.IsPartialRun pde K T' k c p.β p.Λ p.aPrev w :=
      Tower.isPartialRun_restrict_Icc K hK χ₀ hχ η T T' b k c t₁ hr hSR.t_mono.monotoneOn
        hSR.t_zero
    have hR3w : ∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w →
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE pde Cr T' k u ∧ StageSizes pde Cr T' k u ∧
          StageJets Cε T' k u ∧ Tower.StageH2 T'.pl k u) → _ := fun w hw htkw hcarW hpreW ↦ by
      have hr' := hrW w hw
      rw [hpβ, hpΛ] at hr'
      exact hR3 p.aPrev c T' w hcD hpa.1 hpa.2 hr' hB (hrg.mono hw.2) (hw.2.trans hlen) htkw hcarW
        hpreW
    have hGROWw : ∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w →
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE pde Cr T' k u ∧ StageSizes pde Cr T' k u ∧
          StageJets Cε T' k u ∧ Tower.StageH2 T'.pl k u) →
        (∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u) →
        (∀ u ∈ Icc (T.pl.t k) w, T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤
          32 * (T'.pl.P (k + 1)).thetaPark) →
        pde.layerPropOn T' Cr k w ∧ pde.layerPropOn T' Cn k w := by
      intro w hw htkw hcarW hpreW hG5 hG4
      obtain ⟨hG1', hmuS⟩ := hR3w w hw htkw hcarW hpreW
      refine (growingFactsR_along (hD := hD) (hthr4n := hthr4n) (hlogN4 := hlogN4) (pn := p)
        (hpnβ := hpβ) (hpa := hpa) (hlam := hlamPg p hpβ hpΛ hps) (hrun := hrW w hw)
        (hB' := hB) (hreg := hrg.mono hw.2) (hlen := (hBNDg p hpβ hpΛ hpa c T' w (hrW w hw) hB
          (hrg.mono hw.2) (hw.2.trans hlen) hcarW).1) (hcar := hcarW) (hmuS := hmuS)
        (hthrκ := hthrκ) (hAflat := stepFactsR_suppliers_aux_Aflat4_child (hD := hD)
          (hlogN4 := hlogN4) (pn := p) (hrun := hrW w hw) (hB' := hB) (hpnβ := hpβ)
          (hpns := hps) (hlam := hlamPg p hpβ hpΛ hps) (hcar := hcarW w ⟨hw.1, le_rfl⟩))
        (hphase := hG1') (hAmpWin := hG4) (hgrowthPos := hG5)) w ⟨hw.1, le_rfl⟩ htkw hcarW hpreW
    have hcapd := hcapR p.aPrev c T' t₁ hcD hpa.1 hpa.2 hpQ hr0 hB hrg hlen
    rw [← hpβ, ← hpΛ] at hcapd
    exact ⟨fun w _ htkw hrunW hregW ↦ exists_H1m_lt_at hD p hcD hB htkw hrunW hregW,
      fun w _ _ hms hrunW hregW hϖ hψ₀ hψ100 hU4 hdm hgpos hwin hw' _ hov ↦
        growth_pos_floor_at hD p hcD hms hrunW hregW hϖ hψ₀ hψ100 hU4 hdm hgpos hwin hw' hov,
      hcapd, fun w hw htkw hcarW hpreW hpos hamp ↦ (hGROWw w hw htkw hcarW hpreW hpos hamp).1,
      fun w hw htkw hcarW hpreW hpos hamp ↦ (hGROWw w hw htkw hcarW hpreW hpos hamp).2,
      fun w hw htkw hcarW hpreW ↦ (hR3w w hw htkw hcarW hpreW).2⟩
  have ha₁Pos : 0 < a₁ := lt_of_lt_of_le (by have := Real.exp_pos (-(1e-6 : ℝ)); positivity) ha₁.1
  let pn₀ : LayerParams := ⟨βnext, Λnext, T.pl.steerSched (k + 1), a₁, hβpos, hβle, ha₁Pos⟩
  obtain ⟨Γ₀, hSF₀, -⟩ := stepFactsR_along (hD := hD) (hNR := hNR) (hηb := hηb) (CM := CM)
    (hCM := hCM) (hnondeg := hnondeg) (habs14 := habs14) (hhalf := hhalf) (henf := henf)
    (hthrEn := hthrEn) (hlogN4 := hlogN4) (hKfix := hKfix) (pn := pn₀) (hpnβ := rfl) (hpnΛ := rfl)
    (hpns := rfl) (hpa := ha₁) (hlam := hlamPg pn₀ rfl rfl rfl) (c := c₀)
  obtain ⟨δ₀, hδ₀, hST₀⟩ := Evolution.local_step Cn K hK χ₀ hχ η T b hηb k pn₀ c₀ Γ₀
  obtain ⟨W, tW, hW, hBW, hregW, -, hmsW, hrecW, htW⟩ :=
    stageSystemR_window (hD := hD) (c := c₀) (pn := pn₀)
      (hINIT := hINITg pn₀ rfl c₀) (Γ := Γ₀) (hSF := hSF₀)
      (hPSI1 := fun T' t hr hB hrg hlen hrc ↦
        (hBNDg pn₀ rfl rfl ha₁ c₀ T' t hr hB hrg hlen (fun s hs ↦ (hrc s hs).2)).2)
      (δ := δ₀) (hδ := hδ₀)
      (hSTEP := fun T' t₀ ηs h1 h2 h3 hr hB hrg hnd hms hsf hpre hpost ↦
        hST₀ T' t₀ ηs h1 h2 h3 hr hB hD.base hrg hnd hms hsf (fun _ ↦ hD.self) hpre hpost)
      (hCH := hCH_of_chain_at (hD := hD) (hNR := hNR) (hlam := hlam) (c := c₀) (CM := CM)
        (hthr := hthr) (hhalf := hhalf) (hthrEn := hthrEn) (hthrCd := hthrCd) (hlogN4 := hlogN4)
        (hR := hR) (pn := pn₀) (hpnβ := rfl) (hpnΛ := rfl) (hpa := ha₁)
        (hGF := hGFg pn₀ rfl rfl rfl ha₁ hQ₁ c₀ hc₀D))
  have haWin : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ W.pl.frakAman k ∧
      W.pl.frakAman k ≤ κc * (Real.exp 0.123 * T.pl.Aflat k) := by
    have htk : T.pl.t k ≤ tW := hW.2.2.2.1
    have hcond := (chainR_closed (hD := hD) (hrun := hW) (hreg := hregW) (ts := tW)
      (hts := ⟨htk, le_rfl⟩) (hpark := (hrecW (T.pl.t k) ⟨le_rfl, hmsW ▸ hW.2.2.2.2.1⟩).2.1)
      (hweak := fun s hs ↦ (hrecW s hs).2.1)).1
    have hwin := Tower.stepFacts_suppliers_aux_sc_window hcond tW ⟨htk, le_rfl⟩
    rw [((TowerEstimates.TowerData.agrees_scalars T.pl W.pl k hW.1.pl hSR.t_mono).1 k
      le_rfl).2.2.2.2.1, le_div_iff₀ hAk, div_le_iff₀ hAk] at hwin
    rw [show W.pl.frakAman k = κc * W.pl.Agrad k tW by unfold Tower.TowerData.frakAman; rw [hmsW]]
    exact ⟨by nlinarith [hwin.1, hκ], by nlinarith [hwin.2, hκ]⟩
  have hQW : Q (W.pl.frakAman k) := hQ W tW hW hBW hregW hmsW hrecW
  let pn : LayerParams := ⟨βnext, Λnext, T.pl.steerSched (k + 1), W.pl.frakAman k, hβpos, hβle,
    lt_of_lt_of_le (by have := Real.exp_pos (-(1e-6 : ℝ)); positivity) haWin.1⟩
  have hlamP := hlamPg pn rfl rfl rfl
  have hψ : 0 < T.pl.steerSched (k + 1) * pn.aPrev ^ (-(1 / 3 : ℝ)) ∧
      T.pl.steerSched (k + 1) * pn.aPrev ^ (-(1 / 3 : ℝ)) ≤ 1 / 100 := by
    obtain ⟨T₀, hT₀, -⟩ := hINITg pn rfl c₀
    have h := psi0_next_facts (hD := hD) (T' := T₀) (hlam := hlam _ _ _ _ hT₀) (hpa := haWin)
      (hCr := hD.cg) (hψpin := psi0_eq_of_partialRun hT₀)
    rw [psi0_eq_of_partialRun hT₀] at h
    exact ⟨h.1, h.2.1⟩
  have hGF := hGFg pn rfl rfl rfl haWin hQW
  have hGROW : ∀ c : Tower.ControlMember Tower.flatScheme, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      ∀ (T' : TowerData g κc Pr) (t₁ : ℝ), T.IsPartialRun pde K T' k c pn.β pn.Λ pn.aPrev t₁ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₁ → T.pl.t k < t₁ → t₁ ≤ tE →
      (∀ s ∈ Icc (T.pl.t k) t₁, StageRecords pde Cr Cε En T T' k s ∧ StageCarried Cn T T' k s) →
      (∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
        ∀ s ∈ Icc (T.pl.t k) t₁, T'.pl.H1m (k + 1) C s) ∧
      (∃ CX : ℝ, 0 < CX ∧ CX ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
        ∀ s ∈ Icc (T.pl.t k) t₁,
        ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
          T'.IsKinOnRing (k + 1) s R →
          ∀ t ∈ Icc (T.pl.t k) s, Layer.PhaseRegimeRing g (R.X t) (T'.pl.P (k + 1)).M
            (T'.pl.P (k + 1)).gammaStar CX
            ((T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell)) := by
    intro c hcD T' t₁ hr hB hrg htk hlen hrec
    have hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s := fun s hs ↦ (hrec s hs).2
    obtain ⟨hG1', -⟩ := hR3 pn.aPrev c T' t₁ hcD haWin.1 haWin.2 hr hB hrg hlen htk hcar
      fun u hu ↦ ⟨(hrec u hu).1.2.2.1, (hrec u hu).1.2.2.2.1, (hrec u hu).1.2.2.2.2.1,
        (hrec u hu).2.1.2.2.2.1⟩
    have hψpin : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * pn.aPrev ^ (-(1 / 3 : ℝ)) :=
      psi0_eq_of_partialRun hr
    have hsq := psi0_sq_facts (hD := hD) (T' := T') (hlam := hlam _ _ _ _ hr) (hpa := haWin)
      (hCr := hD.cg) (hψpin := hψpin)
    refine ⟨⟨1000 / T'.pl.psi0 (k + 1) ^ 2, div_pos (by norm_num) (pow_pos (hψpin ▸ hψ.1) 2), ?_,
      fun s hs ↦ ?_⟩, hG1'⟩
    · have hrew : 2 * (1000 / T'.pl.psi0 (k + 1) ^ 2) = 2000 / (T'.pl.P (k + 1)).psi0 ^ 2 := by
        change 2 * (1000 / (T'.pl.P (k + 1)).psi0 ^ 2) = _; ring
      rw [hrew]; exact hsq.2.2
    · have h := (hcar t₁ ⟨htk.le, le_rfl⟩).2.2.2.2.2.2.2.2.2.1 htk
      unfold Tower.TowerData.H1m at h ⊢
      exact fun a ha u hu ↦ h a ⟨ha.1, ha.2.trans hs.2⟩ u ⟨hu.1, hu.2.trans hs.2⟩
  obtain ⟨-, W', hW', hBW', hregW', hmsW', haW', -, -, -, -, hrecW', -⟩ :=
    aStar_of_window K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD c₀ pn₀ rfl W tW hW hBW
      hregW hmsW htW ⟨hψ.1, hψ.2.trans (by norm_num)⟩
      (fun T' t₁ hr hB hrg hln ts hts ham hel hov hcar ↦ by
        have h := (hCH_of_chain_at (hD := hD) (hNR := hNR) (hlam := hlam) (c := c₀) (CM := CM)
          (hthr := hthr) (hhalf := hhalf) (hthrEn := hthrEn) (hthrCd := hthrCd) (hlogN4 := hlogN4)
          (hR := hR) (pn := pn) (hpnβ := rfl) (hpnΛ := rfl) (hpa := haWin)
          (hGF := hGF c₀ hc₀D)) T' t₁ hr hB hrg hln ts hts ham hel hov hcar
        exact ⟨h.1, h.2.1, fun htk t ht ↦ (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 htk t ht).2,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
  choose run hrun using fun c ↦ lemmaH0R_of_Lr_aux_guardedChoice T fun hcD ↦
    stageMember_of_Lr (hD := hD) (hNR := hNR) (hηb := hηb) (hlam := hlam) (c := c) (CM := CM)
      (hthr := hthr) (hhalf := hhalf) (hthrEn := hthrEn) (hthrCd := hthrCd) (hlogN4 := hlogN4)
      (hR := hR) (pn := pn) (hpnβ := rfl) (hpnΛ := rfl) (hpns := rfl) (hpa := haWin)
      (hlamP := hlamP) (hINIT := hINITg pn rfl c) (c₀ := c₀) (W := W') (tW := tW) (hW := hW')
      (hBW := hBW') (hregW := hregW') (hmsW := hmsW')
      (hrecW := fun s hs ↦ hrecW' s ⟨hs.1, hs.2.le⟩) (haW := haW'.symm) (hKfix := hKfix)
      (hGF := hGF c hcD) (hGROW := hGROW c hcD)
  have hψc : ∀ c, c.D ≤ (if k = 1 then rbD2 else rsD2) →
      0 < (run c).pl.psi0 (k + 1) ∧ (run c).pl.psi0 (k + 1) ≤ 1 / 100 := fun c hcD ↦ by
    rw [psi0_eq_of_partialRun (hrun c hcD).2.2.2.1.1]; exact hψ
  refine ⟨W.pl.frakAman k, hQW, run, fun c hcD ↦ (hrun c hcD).1, fun c hcD ↦ (hrun c hcD).2.1,
    fun c hcD T'' h2 hB2 hreg2 hp2 hlen2 ↦ ?_, fun c hcD ↦ (hrun c hcD).2.2.1, fun c hcD ↦ ?_,
    fun c hcD hland ↦ ?_, ?_⟩
  · obtain ⟨h1, hB1, hlen1, ⟨hp1, hreg1, -⟩, -⟩ := hrun c hcD
    exact (stageMembers_unique_of_Lr (hD := hD) (hNR := hNR) (hηb := hηb) (hlam := hlam) (c := c)
      (CM := CM) (hthr := hthr) (hhalf := hhalf) (hthrEn := hthrEn) (hthrCd := hthrCd)
      (hlogN4 := hlogN4) (hR := hR) (pn := pn) (hpnβ := rfl) (hpnΛ := rfl) (hpns := rfl)
      (hpa := haWin) (hlamP := hlamP) (hKfix := hKfix) (hGF := hGF c hcD) (T₁ := run c) (T₂ := T'')
      (h₁ := h1) (hB₁ := hB1) (hreg₁ := hreg1) (hp₁ := hp1) (hlen₁ := hlen1) (h₂ := h2) (hB₂ := hB2)
      (hreg₂ := hreg2) (hp₂ := hp2) (hlen₂ := hlen2)).2
  · obtain ⟨hsr, hB, hlen, ⟨hp, hrg, hψs, hxcs, hnode, hG1, hG4, hG5, hG1', hper⟩, -⟩ := hrun c hcD
    have hms := hsr.tD_gt.2.le
    have hms0 := hsr.tD_gt.1
    have hex := (hper _ ⟨hp.2.2.2.1, le_rfl⟩).2.2.2.2.2.1.2.2.1 hms
    have hψ8 := (hper _ ⟨hp.2.2.2.1, le_rfl⟩).2.2.2.2.2.1.2.1
    have hdm := (hper _ ⟨hp.2.2.2.1, le_rfl⟩).2.2.2.2.2.2.2.1 hms
    have hsv := lemmaH0R_of_Lr_aux_sv K hK χ₀ hχ η b T _ k hk1 c pn hsr hp
      (hmono (k - 1) (Nat.sub_le k 1)) ht0 (hψc c hcD).1 (hψc c hcD).2 hex.1
      fun t' ht' ↦ (hper t' ht').1.2.1
    have htIn : (run c).pl.tIn (k + 1) = T.pl.t k := (hp.1.pl.times k le_rfl).1
    have hlamR := hlam _ _ _ _ hp
    obtain ⟨hNst, hNsq, hr₀, hA0⟩ := freq_thresholds_of_partialRun hD hp hlamR.1 hlamR.2.1
    obtain ⟨d, hd1, hbig, hsmall, hsol, -⟩ := hdm.2.2.2.2.2.2.2.2.2.1
    refine ⟨hp, hrg, hψs, hxcs, hnode, hG1, hG4, hG5, hG1',
      lemmaH0R_of_Lr_aux_slow85 _ k (hψc c hcD).1.le,
      lemmaH0R_of_Lr_aux_land85 hD.lw K hK χ₀ hχ η Cn b T _ k hk1 c pn hSR hsr hp hrg (hψc c hcD).1
        hψ8 hex.1 hex.2.2.1 hex.2.2.2.2.2.1 hsv ⟨d, hd1, hbig, hsmall, hsol⟩,
      hsv, fun u hu ↦ ?_, fun τ' hτ' t ht ↦ ?_, fun s hs ↦ ?_⟩
    · have hNk := hNst (k + 1) (by omega) le_rfl
      have hNm : (run c).pl.N (k + 1) = ((run c).pl.P (k + 1)).N := by simp [Tower.TowerData.N]
      have hlog4 : 4 ≤ Real.log ((run c).pl.N (k + 1)) := by
        rw [hNm]; linarith [hlamR.2.1, hlogN4 k hk1 le_rfl]
      obtain ⟨hrecW, hcarW, -⟩ := hper _ ⟨hms0.le, hms⟩
      exact hCH_of_chain_at_aux_hessGam Cr Cn En _ (k + 1) _ (by omega) (hrecW.2.2.2.2.2.2.1 hms0).1
        ((hrecW.2.2.2.2.2.1 hms0).2.2.1 (k + 1) (by omega) le_rfl (by rw [htIn]; exact hms0.le))
        hcarW.2.2.1 (hhalf _ (k + 1) (by omega) le_rfl hNk) (hslackCn _ (k + 1) (by omega) hNk)
        ((Real.rpow_le_rpow_of_exponent_le (by rw [← hNm]; linarith) (hCrCn _)).trans
          (hslackCn _ (k + 1) (by omega) hNk)) hlog4 u (by rw [htIn]; exact hu)
    · have htk := hms0.trans_le hms
      have hcar := fun s hs ↦ (hper s hs).2.1
      have hpre : ∀ u ∈ Icc (T.pl.t k) ((run c).pl.t (k + 1)), StagePDE pde Cr (run c) k u ∧
          StageSizes pde Cr (run c) k u ∧ StageJets Cε (run c) k u ∧ Tower.StageH2 (run c).pl k u :=
        fun u hu ↦ ⟨(hper u hu).1.2.2.1, (hper u hu).1.2.2.2.1, (hper u hu).1.2.2.2.2.1,
          (hper u hu).2.1.1.2.2.2.1⟩
      obtain ⟨-, hmuS⟩ := hR3 pn.aPrev c _ _ hcD haWin.1 haWin.2 hp hB hrg hlen htk hcar hpre
      have hκ := ((kappaC_close_at (hD := hD) (hrun := hp) (hB' := hB) (hreg := hrg)
        (hw := ⟨htk.le, le_rfl⟩) (hcar := hcar) (hpre := hpre) (hmuS := hmuS)
        (hthrκ := hthrκR _ k hk1 hNst hNsq hr₀ hA0 hGb1)) t
        ⟨ht.1, ht.2.trans (hτ'.1.trans hτ'.2)⟩).2
      have htint : (run c).pl.tIn (k + 1) ≤ t := by rw [htIn]; exact ht.1
      have hcf := conjFactor_eq_exp_imu K hK χ₀ hχ η b T _ k c βnext Λnext _ _ hp hrg (k + 1) le_rfl
        τ' ⟨htint.trans (ht.2.trans hτ'.1), hτ'.2⟩ t ⟨htint, ht.2.trans hτ'.1⟩
      have hkr := (manR_laws_aux_kread (run c) (k + 1) τ' t htint (ht.2.trans hτ'.1)).1
      have hkey : ((run c).nbg (k + 1) τ').kappaC t * Real.exp (-((run c).nbg (k + 1) τ').imu t) /
          κc = ((run c).nbg (k + 1) t).kappaC t / (κc * (run c).conjFactor (k + 1) t) := by
        rw [hkr, hcf, Real.exp_neg]; ring
      rw [hkey]; exact hκ
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -, h13, h14, -⟩ := hper s hs
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13, h14⟩
  · obtain ⟨hsr, hB, hlen, ⟨hp, hrg, -, -, -, -, -, hG5, -, hper⟩, hext⟩ := hrun c hcD
    obtain ⟨ε, hε, hpε, hψε, hxcε, hrgε, hperε⟩ := hext hland
    have hms := hsr.tD_gt.2.le
    have hex := (hper _ ⟨hp.2.2.2.1, le_rfl⟩).2.2.2.2.2.1.2.2.1 hms
    have hψ8 := (hper _ ⟨hp.2.2.2.1, le_rfl⟩).2.2.2.2.2.1.2.1
    have hdm := (hper _ ⟨hp.2.2.2.1, le_rfl⟩).2.2.2.2.2.2.2.1 hms
    have hWR := (hper _ ⟨hp.2.2.2.1, le_rfl⟩).2.2.2.2.2.2.2.2.2.2.2.2.1 hms
    have hsv := lemmaH0R_of_Lr_aux_sv K hK χ₀ hχ η b T _ k hk1 c pn hsr hp
      (hmono (k - 1) (Nat.sub_le k 1)) ht0 (hψc c hcD).1 (hψc c hcD).2 hex.1
      fun t' ht' ↦ (hper t' ht').1.2.1
    have hWD := (landingFn_flatScheme_eq k run c).symm.trans hland
    have htIn : (run c).pl.tIn (k + 1) = T.pl.t k := (hp.1.pl.times k le_rfl).1
    obtain ⟨d, hd1, hbig, hsmall, hsol, -⟩ := hdm.2.2.2.2.2.2.2.2.2.1
    have hA4 : 0 < (run c).pl.Aflat4 (k + 1) := one_pos.trans_le
      (stepFactsR_suppliers_aux_Aflat4_child (hD := hD) (hlogN4 := hlogN4) (pn := pn) (hrun := hp)
        (hB' := hB) (hpnβ := rfl) (hpns := rfl) (hlam := hlamP)
        (hcar := (hper _ ⟨hp.2.2.2.1, le_rfl⟩).2.1)).1
    have hls := lemmaH0R_of_Lr_aux_levelScale_pos _ k hκ (hψc c hcD).1 hex.1 hA4
      ((by norm_num : (0 : ℝ) < 0.991).trans_le (hdm.2.2.2.2.2.2.1 _ ⟨le_rfl, hms⟩).1)
    have hGM := lemmaH0R_of_Lr_aux_growthMono hD.lw K hK χ₀ hχ η Cn b T _ k hk1 c pn hSR hsr hp hrg
      (hper _ ⟨hp.2.2.2.1, le_rfl⟩).2.2.2.2.2.1 hsv hdm hcD hls hWD
    obtain ⟨-, -, -, sv₀, -, hsv₀, hb₀, hc₀, -, -, hSD⟩ := hsr.manoeuvre
    have hlandEq : ∀ sv : ℝ, Evolution.Crossed (run c) k sv →
        (run c).pl.slow k ((run c).pl.t (k + 1)) = sv + c.D := fun sv hcr ↦ by
      rwa [Evolution.crossed_unique (run c) k hcr ⟨hsv₀, hb₀, hc₀⟩]
    have hw := And.intro (le_mul_div_of_abs_div_sub_sqrt_two_le hWR.1.1 hex.2.2.2.2.1)
      hex.2.2.2.2.2.1.2
    refine ⟨ε, hε, hpε, hψε, hxcε, hrgε, fun _ ↦ hGM, fun s hs ↦ ?_, fun hcD ↦ ?_, fun hcD ↦ ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -, h13, h14, -⟩ := hperε s hs
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h13, h14⟩
    · exact habR_of_selected_run hD.lw K hK χ₀ hχ η Cn b T _ k hk1 c hcD pn.β pn.Λ pn.aPrev hSR hp
        hrg hsr.tD_gt.1.le hsr.tD_gt.2 hex.1 (hψc c hcD).1
        hψ8 hex.2.2.1 hsv d hd1 hbig hsmall hsol
        (fun sv h0 hb hc ↦ hlandEq sv ⟨h0, hb, hc⟩) hdm.2.2.1 hWD hGM.1 hG5 hWR.1 hWR.2.1 hw
        (nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T _ k c pn.β pn.Λ pn.aPrev _ hp hrg (k + 1)
          (by omega) le_rfl (htIn ▸ hsr.tD_gt.1.trans hsr.tD_gt.2)).2.1 hWR.2.2.1 hWR.2.2.2.1
        hWR.2.2.2.2
    · exact birth31_of_selected_run hD.lw K hK χ₀ hχ η Cn b T _ k hk1 c hcD pn.β pn.Λ pn.aPrev hSR
        hp hrg hsr.tD_gt.2 hex.1 (hψc c hcD).1 hex.2.2.1 hsv d hd1 hbig hsmall hsol
        (fun sv h0 hb hc ↦ hlandEq sv ⟨h0, hb, hc⟩) hdm.2.2.1 hWD hWR.1 hWR.2.1 hw
        (hper _ ⟨hp.2.2.2.1, le_rfl⟩).2.2.2.2.2.1.2.1 hp.2.2.2.2.2.2.1
        (hgain85 pn.aPrev c _ hcD haWin.1 haWin.2 hQW hsr hp hB hrg hper
          (hBNDg pn rfl rfl haWin c _ _ hp hB hrg hlen (fun s hs ↦ (hper s hs).2.1)).1
          (lemmaH0R_of_Lr_aux_slow85 _ k (hψc c hcD).1.le)
          (lemmaH0R_of_Lr_aux_land85 hD.lw K hK χ₀ hχ η Cn b T _ k hk1 c pn hSR hsr hp hrg
            (hψc c hcD).1 hψ8 hex.1 hex.2.2.1 hex.2.2.2.2.2.1 hsv
            ⟨d, hd1, hbig, hsmall, hsol⟩))
  · obtain ⟨ΓOf, hU, hA, -⟩ := stepFactsR_suppliers K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn
      NCd Nrow Kc b T k βnext Λnext hD hNR hηb CM hCM hnondeg habs14 hhalf henf hthrEn hlogN4 hKfix
      pn rfl rfl rfl haWin hlamP Tower.flatScheme.u0 Tower.flatScheme.Dhi le_rfl le_rfl
    have hper := fun c hcD ↦ (hrun c hcD).2.2.2.1.2.2.2.2.2.2.2.2.2
    have hperc := fun c hcD s hs ↦ And.intro (hper c hcD s hs).1 (hper c hcD s hs).2.1
    have hψ1c := fun c hcD ↦ (hBNDg pn rfl rfl haWin c _ _ (hrun c hcD).2.2.2.1.1 (hrun c hcD).2.1
      (hrun c hcD).2.2.2.1.2.1 (hrun c hcD).2.2.1 fun s hs ↦ (hperc c hcD s hs).2).2
    have hκCc := fun c hcD (htk : T.pl.t k < (run c).pl.t (k + 1)) t ht ↦
      ((hper c hcD _ ⟨htk.le, le_rfl⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.1 htk t ht).2
    refine landingR_continuous Cn Cr Cε En K hK χ₀ hχ η T b hηb k pn run
      (fun c hcD ↦ (hrun c hcD).1) (fun c hcD ↦ (hrun c hcD).2.2.2.1.1)
      (fun c hcD ↦ (hrun c hcD).2.1) (fun c hcD ↦ (hrun c hcD).2.2.2.1.2.1) hψ1c
      (fun c c' hcD hc'D m hm t _ ↦ ?_) hperc
      (fun c hcD ↦ sfR_solves_aux_wfc K hK χ₀ hχ η T _ b k hSR pn c _ (hrun c hcD).2.2.2.1.1
        (hrun c hcD).2.2.2.1.2.1) hκCc (fun c hcD ↦ ?_) ΓOf (fun Te ↦ (hU.2 Te).2.1) hA
      (fun c Te hcD hTe sv' σv' hcr hsl hle ↦ ?_)
    · exact (aman_of_window_aux_cwt T _ k Cn hSR (hrun c hcD).2.2.2.1.1.1.pl m hm t).trans
        (aman_of_window_aux_cwt T _ k Cn hSR (hrun c' hc'D).2.2.2.1.1.1.pl m hm t).symm
    · obtain ⟨hlo, hwin⟩ := stepFactsR_suppliers_aux_varpi K hK χ₀ hχ η b Cr Cn Cε En hSR hκ pn
        (hrun c hcD).2.2.2.1.1 rfl haWin fun s hs ↦ (hperc c hcD s hs).1
      exact hlo.trans_le (hwin (hrun c hcD).1.tD_gt.2.le).1
    · have hsr := (hrun c hcD).1
      exact sfR_solves_aux_clamp K χ₀ hχ T _ b k pn c _ (ΓOf Te)
        (hA c _ _ Te c.lo c.le (hsr.tD_gt.1.trans hsr.tD_gt.2) (hrun c hcD).2.2.2.1.1
          (hrun c hcD).2.1 (hrun c hcD).2.2.2.1.2.1 (hψ1c c hcD) (hperc c hcD) (hκCc c hcD)
          (Evolution.notLandedBefore_of_isStageRun K pde T _ k c pn hsr) hTe).1.toStepFactsCore
        (hrun c hcD).2.2.2.1.1.2.2.2.2.1 sv' σv' hcr hsl hle

end Tower
end EulerBlowup.Ring
