/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.StageStep.GrowthTailRing.SelectedMember
import EulerBlowup.StageStep.NextStage.OlderLayerInputs
import EulerBlowup.Tower.BaseRun.Drive.CrossingWindow
import EulerBlowup.Tower.BaseRun.Reduced.DressedEquation
import EulerBlowup.Tower.BaseRun.Selection.Crossing
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Tower.BaseRun.HabState.PreCoupling

/-!
# The phase pattern and the state at stage one

On a landed base run the amplitude coefficients of layer one have the sign pattern `HabRing`
(`base_hab_ring`), and the run gives the state at stage one with the escalation condition for
`β = 1 / 80` (`base_state_ring`). The base gain stays below `exp LamHi0` along a base run with the
closeness bounds (`base_gain_le_LamHi0`), and base runs from agreeing prefixes with the run facts
agree up to the earlier of their end times (`base_exists_cell_indep`). The base numbers, the
agreement before the crossing and the gain at 8/5 are in
`EulerBlowup.Tower.BaseRun.HabState.PreCoupling`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- After the crossing the scaled time to landing is at most `1.60`, the growth is positive and
increasing, the drive positive until it vanishes at landing. -/
private theorem base_hab_ring_aux_post {g : RingGeom} {Pr : Profiles} (b : RingBaseParams g)
    (T : TowerData g b.kapC Pr)
    (c : ControlMember flatScheme) (hψpos : 0 < T.pl.psi0 1) (hϖpos : 0 < T.pl.varpiS 0)
    (hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1)
    (hσϖ : (T.nbg 1 (T.pl.t 1)).sigma b.kapC * T.pl.psi0 1 = T.pl.varpiS 0)
    (hland : T.pl.whatD 1 (T.pl.t 1) = 0)
    (hwpos : ∀ u ∈ Ico (T.pl.manStart 1) (T.pl.t 1), 0 < T.pl.whatD 1 u)
    (hG1 : 1 ≤ T.pl.growth 1 (T.pl.manStart 1))
    (R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)))
    (hGd : ∀ τ ∈ Icc 0 (T.pl.t 1), HasDerivWithinAt (T.pl.growth 1)
      ((T.nbg 1 (T.pl.t 1)).sigma b.kapC * (R.ac τ * T.pl.whatD 1 τ)) (Icc 0 (T.pl.t 1)) τ)
    (hreads : ∀ u ∈ Icc 0 (T.pl.t 1), ∃ fa fb : ℝ, |fa - 1| ≤ 1e-3 ∧ |fb - 1| ≤ 1e-3 ∧ 0 < fb ∧
      R.ac u = fa * (T.pl.psi0 1 ^ 2 / feedDen (T.pl.psi0 1) (T.pl.childC 0 u)) ∧
      R.bc u = fb * (Real.cos (T.pl.ψ u) - T.pl.childC 0 u / T.pl.psi0 1 * Real.sin (T.pl.ψ u)) ∧
      R.growth u = T.pl.growth 1 u ∧ R.whatDc u = T.pl.whatD 1 u)
    (sv : ℝ) (hsvpos : 0 < sv) (hSD : T.pl.slow 0 (T.pl.t 1) = sv + c.D)
    (hbt : ∀ t ∈ Icc (T.pl.ofSlow 0 sv) (T.pl.t 1), R.bc t ≤ 0 ∧ |R.bc t| ≤ 0.36 ∧
      R.ac t ≤ 1.3 * T.pl.psi0 1 ^ 2)
    (hbt1 : R.bc (T.pl.t 1) = 0) :
    (∀ t ∈ Icc (T.pl.ofSlow 0 sv) (T.pl.t 1), R.bc t ≤ 0) ∧
    (∀ t ∈ Icc (T.pl.ofSlow 0 sv) (T.pl.t 1), R.ac t ≤ 1.3 * T.pl.psi0 1 ^ 2 ∧ |R.bc t| ≤ 0.36) ∧
    (T.nbg 1 (T.pl.t 1)).sigma b.kapC * T.pl.psi0 1 * (T.pl.t 1 - T.pl.ofSlow 0 sv) ≤ 1.60 ∧
    (∀ t ∈ Icc (T.pl.t 1) (T.pl.t 1), R.bc t = 0) ∧
    (∀ t ∈ Icc (T.pl.ofSlow 0 sv) (T.pl.t 1), 0 < R.growth t) ∧
    MonotoneOn R.growth (Icc (T.pl.ofSlow 0 sv) (T.pl.t 1)) ∧
    (∀ t ∈ Ico (T.pl.ofSlow 0 sv) (T.pl.t 1), 0 < R.whatDc t) ∧ R.whatDc (T.pl.t 1) = 0 := by
  have hslow : ∀ t, T.pl.slow 0 t = T.pl.varpiS 0 * (t - T.pl.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ s, T.pl.ofSlow 0 s = T.pl.manStart 1 + s / T.pl.varpiS 0 := fun s ↦ rfl
  have hof_slow : ∀ t, T.pl.ofSlow 0 (T.pl.slow 0 t) = t := by grind
  have hDle : c.D ≤ 1.60 := by have h := c.le; rw [flatScheme.Dhi_eq] at h; exact h
  set tv := T.pl.ofSlow 0 sv with htvdef
  have ht1 : T.pl.t 1 = T.pl.ofSlow 0 (sv + c.D) := by rw [← hSD, hof_slow]
  have htv_ms : T.pl.manStart 1 < tv := by cas
  have hdur : T.pl.t 1 - tv = c.D / T.pl.varpiS 0 := by grind
  have ht1nn : 0 ≤ T.pl.t 1 := by linarith [hms.1, hms.2]
  have hσ0 : 0 ≤ (T.nbg 1 (T.pl.t 1)).sigma b.kapC := Real.sqrt_nonneg _
  have hsub : Icc (T.pl.manStart 1) (T.pl.t 1) ⊆ Icc 0 (T.pl.t 1) := Icc_subset_Icc hms.1.le le_rfl
  have hGmono : MonotoneOn (T.pl.growth 1) (Icc (T.pl.manStart 1) (T.pl.t 1)) := by
    have hcont : ContinuousOn (T.pl.growth 1) (Icc (T.pl.manStart 1) (T.pl.t 1)) :=
      fun τ hτ ↦ ((hGd τ (hsub hτ)).continuousWithinAt).mono hsub
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont
      (f' := fun τ ↦ (T.nbg 1 (T.pl.t 1)).sigma b.kapC * (R.ac τ * T.pl.whatD 1 τ)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      rw [interior_Icc]
      exact (hGd x (hsub ⟨hx.1.le, hx.2.le⟩)).mono (fun y hy ↦ hsub ⟨hy.1.le, hy.2.le⟩)
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨fa, fb, hfa, -, -, ha, -, -, -⟩ := hreads x (hsub ⟨hx.1.le, hx.2.le⟩)
      have hfa0 : 0 ≤ fa := by linarith [(abs_le.1 hfa).1]
      have hapos : 0 ≤ R.ac x := by rw [ha]; unfold feedDen; positivity
      have hwnn : 0 ≤ T.pl.whatD 1 x := (hwpos x ⟨hx.1.le, hx.2⟩).le
      exact mul_nonneg hσ0 (mul_nonneg hapos hwnn)
  refine ⟨fun t ht ↦ (hbt t ht).1, fun t ht ↦ ⟨(hbt t ht).2.2, (hbt t ht).2.1⟩, ?_, fun t ht ↦
      ?_, fun t ht ↦ ?_,
    ?_, fun t ht ↦ ?_, ?_⟩
  · rw [hdur, hσϖ, mul_div_cancel₀ _ hϖpos.ne']; exact hDle
  · have : t = T.pl.t 1 := le_antisymm ht.2 ht.1
    rw [this]; exact hbt1
  · obtain ⟨fa, fb, -, -, -, -, -, hg, -⟩ := hreads t ⟨by linarith [ht.1, hms.1, htv_ms], ht.2⟩
    rw [hg]
    have h := hGmono ⟨le_rfl, hms.2.le⟩ ⟨by linarith [ht.1, htv_ms], ht.2⟩
        (by linarith [ht.1, htv_ms])
    linarith
  · intro s hs t ht hst
    obtain ⟨fa, fb, -, -, -, -, -, hgs, -⟩ := hreads s ⟨by linarith [hs.1, hms.1, htv_ms], hs.2⟩
    obtain ⟨fa', fb', -, -, -, -, -, hgt, -⟩ := hreads t ⟨by linarith [ht.1, hms.1, htv_ms], ht.2⟩
    rw [hgs, hgt]
    exact hGmono ⟨by linarith [hs.1, htv_ms], hs.2⟩ ⟨by linarith [ht.1, htv_ms], ht.2⟩ hst
  · obtain ⟨fa, fb, -, -, -, -, -, -, hw⟩ := hreads t ⟨by linarith [ht.1, hms.1, htv_ms], ht.2.le⟩
    rw [hw]; exact hwpos t ⟨by linarith [ht.1, htv_ms], ht.2⟩
  · obtain ⟨fa, fb, -, -, -, -, -, -, hw⟩ := hreads (T.pl.t 1) ⟨ht1nn, le_rfl⟩
    rw [hw]; exact hland

/-- Growth conditions of the landed base run: there is `tv` between the manoeuvre start and landing
such that every recipe of layer 1 with the tower kinematics satisfies `HabRing` with rate
`(10⁴/ψ₀)²` and the selected dip condition. -/
theorem base_hab_ring (g : RingGeom) (Pr : Profiles) (hW : LandingWindowsW) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (T₀ T : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K Cg b p Λ₁)
    (c : ControlMember flatScheme)
    (hrun : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev)
    (hB : T.BaseOKRing Cg b) (hbase : T.pl.base = T₀.pl.base) (hreg : T.RunRegular 0 (T.pl.t 1))
    (hag : Evolution.RunsAgreeUpTo T₀ T 0 (T₀.pl.manStart 1))
    (hdrive : Tower.BaseDrive T₀.pl T.pl (T.pl.t 1))
    (hland : T.pl.whatD 1 (T.pl.t 1) = 0)
    (hwpos : ∀ u ∈ Ico (T.pl.manStart 1) (T.pl.t 1), 0 < T.pl.whatD 1 u)
    (εD : ℝ) (hεD : 0 ≤ εD)
    (hE : ∀ s ∈ Icc 0 (T.pl.t 1),
      ‖(T.nbg 1 (T.pl.t 1)).D s - ((deriv T.pl.ψ s) • Evolution.Jop +
        (T.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T.pl.ψ s)))
          (perp (frameE2 (T.pl.ψ s))))‖ ≤ εD)
    (hsmallD : εD * T.pl.t 1 * (1 + Real.sqrt (b.kapC * T.pl.base.A0) * T.pl.t 1) ≤
      T.pl.psi0 1 ^ 2 * 1e-6)
    (ρ μbar κbar : ℝ) (hρℓ : 4 * ρ ≤ b.ell0) (hμbar : 0 ≤ μbar) (hκbar : 0 ≤ κbar)
    (hnode1 : ∀ t' ∈ Icc 0 (T.pl.t 1), ‖T.node 1 t'‖ ≤ ρ ∧ ‖T.nodeRel 1 t'‖ ≤ ρ)
    (hμ1 : ∀ t' ∈ Icc 0 (T.pl.t 1), |(T.nbg 1 (T.pl.t 1)).mu t'| ≤ μbar ∧
      |(T.nbg 1 (T.pl.t 1)).imu t'| ≤ μbar * T.pl.t 1)
    (hκ1 : ∀ t' ∈ Icc 0 (T.pl.t 1), |(T.nbg 1 (T.pl.t 1)).kappaC t' / b.kapC - 1| ≤ κbar)
    (hX01 : ∀ t' ∈ Icc 0 (T.pl.t 1),
      |T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t') (T.node 1 t' - T.xc t') + T.basePhaseOff t')| ≤ κbar)
    (hμ1c : ContinuousOn (T.nbg 1 (T.pl.t 1)).mu (Icc 0 (T.pl.t 1)))
    (hsmall1 : 4 * (μbar * T.pl.t 1 + κbar) + 2 * κbar ^ 2 ≤ 0.0004)
    (hsmall2 : 24 * μbar * T.pl.t 1 + 8 * (8 / T.pl.psi0 1) * (1 + 16 / T.pl.psi0 1) * εD /
          Real.sqrt (b.kapC * T.pl.base.A0) ≤ 0.0002) :
    ∃ tv : ℝ, T.pl.manStart 1 < tv ∧ tv < T.pl.t 1 ∧
      ∀ R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)),
          T.IsKinOnRing 1 (T.pl.t 1) R →
        Layer.HabRing R (T.pl.psi0 1) ((1e4 / T.pl.psi0 1) ^ 2) tv (T.pl.t 1) (T.pl.t 1) ∧
          Layer.HabSelDip R tv (T.pl.t 1) 0 := by
  have ht₀0 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have ht0 : T.pl.t 0 = 0 := hB.t_zero
  have htIn : T.pl.tIn 1 = 0 := by change T.pl.t 0 = 0; exact ht0
  have htIn₀ : T₀.pl.tIn 1 = 0 := by change T₀.pl.t 0 = 0; exact ht₀0
  have hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1 := by
    have h := hrun.tD_gt; rw [ht₀0] at h; exact h
  have ht1 : 0 < T.pl.t 1 := hms.1.trans hms.2
  have hagpl := hag.1
  have hmsEq : T₀.pl.manStart 1 = T.pl.manStart 1 := hagpl.2.2.2 (Or.inl le_rfl)
  have hbase' : T.pl.base = p := by rw [hbase, hT₀.base]
  have hκA : b.kapC * T.pl.base.A0 = 1e5 := hB.normalisation
  have hA0pos : 0 < T.pl.base.A0 := lt_of_lt_of_le one_pos T.pl.base.A0_ge
  have hκpos : 0 < b.kapC := (pos_iff_pos_of_mul_pos (by rw [hκA]; norm_num)).2 hA0pos
  set σ₀ : ℝ := Real.sqrt (b.kapC * T.pl.base.A0) with hσ₀
  have hσ₀val : σ₀ = Real.sqrt 1e5 := by rw [hσ₀, hκA]
  have hσ₀pos : 0 < σ₀ := by rw [hσ₀val]; positivity
  have hσ300 : (300 : ℝ) ≤ σ₀ := by
    rw [hσ₀val, show (300 : ℝ) = Real.sqrt (300 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpr : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (T.pl.t 1) :=
    isPartialRun_of_isStageRun_ring K hK χ₀ hχ η b T₀ T 0 c (1 / 80) _ _ hrun (le_of_eq ht₀0.symm)
      (le_of_eq (show (0 : ℝ) = T₀.pl.tIn 1 from htIn₀.symm))
      (fun a ha b' hb hab ↦ by
        simp only [Set.mem_ofPred_eq, Nat.le_zero] at ha hb; subst ha; subst hb; exact le_rfl) _
      ⟨by rw [ht₀0]; exact ht1.le, le_rfl⟩
  have hnode10 : T.node 1 0 = 0 := by
    have h := (hag.2.2 0 (by rw [hmsEq]; exact hms.1.le)).2.2.2 1 (by norm_num) (le_of_eq htIn₀)
    rw [← h]; exact hT₀.nodes_zero.2
  have hAflat : (T.nbg 1 (T.pl.t 1)).Aflat = T.pl.base.A0 :=
    base_reduced_ring_s_lit3_4_aux_habAflat Cg b p T hB hbase' hnode10 _ ht1.le htIn
  obtain ⟨hψpos, _, hψle, hσpos, hsig, -, hρ42, hsmallH⟩ :=
    base_hab_ring_aux_scalars Cg b T hB (T.pl.t 1) hAflat
  have hψ100 : T.pl.psi0 1 ≤ 1 / 100 := by linarith
  have hϖ : T.pl.varpiS 0 = T.pl.psi0 1 * σ₀ := by
    unfold Tower.TowerData.varpiS; rw [chain_drive_man_budget_aux_Agrad0]
  have hϖpos : 0 < T.pl.varpiS 0 := by rw [hϖ]; positivity
  obtain ⟨hwf, -, -, -⟩ := nbg_regular_along_run g b.kapC Pr K hK χ₀ hχ η b T₀ T 0 c (1 / 80) _ _
      (T.pl.t 1) hpr hreg 1 le_rfl le_rfl
    (by rw [htIn]; exact ht1)
  have hfree := base_hab_ring_aux_free Cg b p T₀ T Λ₁ hT₀ hB hag
  have hhi : ∀ u ∈ Icc 0 (T.pl.t 1), ‖T.pl.xiN 1 u‖ ≤ 8 / T.pl.psi0 1 :=
    fun u hu ↦ (hdrive.1 u hu).2.2.2.2.2
  have hlev0 : inner ℝ (perp (T.pl.xiN 1 (T₀.pl.t 0))) (T.pl.xiN 0 (T₀.pl.t 0)) = 1 := by
    rw [ht₀0]; exact (hfree 0 ⟨le_rfl, hms.1.le⟩).2.2.1
  have hLdef : ∀ s ∈ Icc 0 (T.pl.t 1), |inner ℝ (perp (T.pl.xiN 1 s)) (T.pl.xiN 0 s) - 1| ≤
      εD * (8 / T.pl.psi0 1) * s := by
    intro s hs
    have h := base_drive_level_ring Cg b K hK χ₀ hχ η T₀ T c (1 / 80) (T.pl.t 1) hpr hB hreg hlev0
        εD (8 / T.pl.psi0 1)
      (by positivity) (by rw [ht₀0]; exact hE) (by rw [ht₀0]; exact hhi) s (by rw [ht₀0]; exact hs)
    rwa [ht₀0, sub_zero] at h
  set εL : ℝ := εD * (8 / T.pl.psi0 1) * T.pl.t 1 with hεLdef
  have hεL0 : 0 ≤ εL := by positivity
  have hεDt : εD * T.pl.t 1 ≤ T.pl.psi0 1 ^ 2 * 1e-6 := by
    have h1 : εD * T.pl.t 1 ≤ εD * T.pl.t 1 * (1 + Real.sqrt (b.kapC * T.pl.base.A0) * T.pl.t 1) :=
      le_mul_of_one_le_right (by positivity) (by nlinarith [hσ₀pos, ht1])
    exact h1.trans hsmallD
  have hεLle : εL ≤ 1e-7 := by
    have : εL = εD * T.pl.t 1 * 8 / T.pl.psi0 1 := by rw [hεLdef]; ring
    rw [this, div_le_iff₀ hψpos]
    have h1 : εD * T.pl.t 1 * 8 ≤ T.pl.psi0 1 ^ 2 * 1e-6 * 8 :=
      mul_le_mul_of_nonneg_right hεDt (by norm_num)
    have h2 : T.pl.psi0 1 ^ 2 * 1e-6 * 8 = T.pl.psi0 1 * (T.pl.psi0 1 * 8e-6) := by ring
    have h3 : T.pl.psi0 1 * (T.pl.psi0 1 * 8e-6) ≤ T.pl.psi0 1 * 1e-7 :=
      mul_le_mul_of_nonneg_left (by linarith) hψpos.le
    linarith
  have hL : ∀ s ∈ Icc 0 (T.pl.t 1), |inner ℝ (perp (T.pl.xiN 1 s)) (T.pl.xiN 0 s) - 1| ≤
      εL := fun s hs ↦
    (hLdef s hs).trans (by rw [hεLdef]; exact mul_le_mul_of_nonneg_left hs.2 (by positivity))
  have hGnode := fun s hs ↦
      base_extend_ring_s_root_1_aux_node1G Cg b T hB ρ κbar (T.pl.t 1) (by linarith)
    (by linarith [b.ell0_le, g.R₀_pos]) s hs (hnode1 s hs).1 (hX01 s hs)
  obtain ⟨-, -, hκC1⟩ := manR_laws_aux_smoothK T 1 (T.pl.t 1) (hreg.nodes 1 le_rfl)
      (hreg.nodesOK 1 le_rfl)
    (hreg.site.mono (by rw [htIn])) hreg.gamBar
    (fun i hi ↦ (hreg.thL i (by omega)).mono
      (Set.prod_mono (Icc_subset_Icc (hreg.tIn_mono i 1 hi.le le_rfl) le_rfl) le_rfl))
  rw [htIn] at hκC1
  have hκC1' : ContDiffOn ℝ 1 (fun s ↦ (T.nbg 1 (T.pl.t 1)).kappaC s) (Icc 0 (T.pl.t 1)) :=
    hκC1.congr fun s hs ↦ (manR_laws_aux_kread T 1 (T.pl.t 1) s (by rw [htIn]; exact hs.1) hs.2).1
  have hBξ : (1 : ℝ) ≤ 8 / T.pl.psi0 1 := by rw [le_div_iff₀ hψpos]; linarith
  have hεR : 4 * (μbar * T.pl.t 1 + κbar) + 4 * εL + 4 * (κbar ^ 2 / 2) ≤ 0.0008 := by
    linarith [hsmall1, hεLle]
  have hηR : 4 * μbar * T.pl.t 1 * 6 + 8 * (8 / T.pl.psi0 1) * (1 + 2 * (8 / T.pl.psi0 1)) * εD /
      Real.sqrt (b.kapC * T.pl.base.A0) ≤ 0.0002 := by
    have : 4 * μbar * T.pl.t 1 * 6 + 8 * (8 / T.pl.psi0 1) * (1 + 2 * (8 / T.pl.psi0 1)) * εD /
        Real.sqrt (b.kapC * T.pl.base.A0) =
        24 * μbar * T.pl.t 1 + 8 * (8 / T.pl.psi0 1) * (1 + 16 / T.pl.psi0 1) * εD /
          Real.sqrt (b.kapC * T.pl.base.A0) := by ring
    rw [this]; exact hsmall2
  obtain ⟨dR, hdR, hbox, hsol, hinit⟩ := base_reduced_ring Cg b K hK χ₀ hχ η T₀ T c (T.pl.t 1)
    hpr hB (by rw [hmsEq]; exact hms.2.le) hag hreg εD (8 / T.pl.psi0 1) εL hεD hBξ hεL0
    (by linarith) hE hhi hL (κbar ^ 2 / 2) (by positivity) hGnode μbar κbar 0.0008 0.0002 hμ1 hκ1
      hκC1' hεR (by norm_num) hηR
  obtain ⟨ψref, href0, hrefd, hexc0⟩ := hrun.manoeuvre
  obtain ⟨sv, σv, hsv0, hbefore, hcross, hσ, hpe, hSD⟩ := hexc0
  have href : ∀ s ∈ Icc (T.pl.manStart 1) (T.pl.t 1), ψref s = 0 :=
    (base_drive_window_ring Cg b K hK χ₀ hχ η T₀ T c (1 / 80) (T.pl.t 1) hpr hB).2
      hms.2.le ψref href0
      (fun t' ht' ↦ by simpa using hrefd t' ht')
  have hslow : ∀ t', T.pl.slow 0 t' = T.pl.varpiS 0 * (t' - T.pl.manStart 1) := fun _ ↦ rfl
  have hsof : ∀ t', T.pl.ofSlow 0 (T.pl.slow 0 t') = t' := fun t' ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖpos.ne']; ring
  have hofmono : Monotone (T.pl.ofSlow 0) := fun a a' hab ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖpos.le]
  have hofsmono : StrictMono (T.pl.ofSlow 0) := fun a a' hab ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_lt_div_of_pos_right hab hϖpos]
  have hψeq : ∀ s ∈ Icc 0 (sv + c.D), T.pl.ψ (T.pl.ofSlow 0 s) =
      T.pl.psi0 1 * ReducedSystem.flatRealizedControl (T.pl.psi0 1) σv c.D sv (fun s' ↦
        T.pl.childC 0 (T.pl.ofSlow 0 s')) s := by
    intro s hs
    have h := hpe s hs.1
    simp only [zero_add] at h
    have hof : T.pl.ofSlow 0 s ∈ Icc (T.pl.manStart 1) (T.pl.t 1) := by
      refine ⟨by
          unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right
              (div_nonneg hs.1 hϖpos.le), ?_⟩
      have := hofmono hs.2; rwa [← hSD, hsof] at this
    rw [href _ hof, sub_zero] at h
    exact h
  have hcr : Evolution.Crossed T 0 sv := ⟨hsv0, hbefore, hcross⟩
  set tv := T.pl.ofSlow 0 sv with htv
  have htvms : T.pl.manStart 1 < tv := by
    have := hofsmono hsv0
    rwa [show T.pl.ofSlow 0 0 = T.pl.manStart 1 by unfold Tower.TowerData.ofSlow; simp] at this
  have htv1 : tv < T.pl.t 1 := by
    have h : T.pl.t 1 = T.pl.ofSlow 0 (sv + c.D) := by rw [← hSD, hsof]
    rw [htv, h]; exact hofsmono (by linarith [c.pos])
  have htv0 : 0 < tv := hms.1.trans htvms
  obtain ⟨-, -, -, hGms, hWms⟩ := hfree (T.pl.manStart 1) ⟨hms.1.le, le_rfl⟩
  have hσms : 2 ≤ σ₀ * T.pl.manStart 1 := by
    rw [hB.manStart1, mul_div_cancel₀ _ hσ₀pos.ne', hbase']; exact hT₀.two_le
  have hlam : T.pl.levelScale 0 = 1 := by
    have hV : (T.pl.zOf 0 0) 3 =
        T.pl.psi0 1 * T.pl.levelScale 0 * T.pl.whatD 1 (T.pl.ofSlow 0 0) := rfl
    rw [hinit, show T.pl.ofSlow 0 0 =
        T.pl.manStart 1 by unfold Tower.TowerData.ofSlow; simp, hWms] at hV
    simp only [rsInit, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at hV
    rw [hGms, Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos _).ne'] at hV
    have hsinh : 0 < Real.sinh (σ₀ * T.pl.manStart 1) := Real.sinh_pos_iff.2 (by positivity)
    have :=
      mul_left_cancel₀ hψpos.ne'
          (show T.pl.psi0 1 * (T.pl.levelScale 0 * Real.sinh (σ₀ * T.pl.manStart 1)) =
      T.pl.psi0 1 * (1 * Real.sinh (σ₀ * T.pl.manStart 1)) by rw [← mul_assoc, ← hV]; ring)
    exact mul_right_cancel₀ hsinh.ne' this
  obtain ⟨_, hσI, hσpin, _, hW6, hCsv, _, _, hΦsv⟩ :=
    base_sv_window_ring Cg b K hK χ₀ hχ η T₀ T c hW (T.pl.t 1)
    hpr hB (by rw [hmsEq]; exact hms.2.le) hag hϖpos hψpos hψ100 dR hdR 0.0008 0.0002 hbox
    (by norm_num) (by norm_num) hsol hinit sv hcr htv1.le
  have hrunz := base_hab_ring_aux_run b T c hψpos hψ100 hGms hσms hlam dR hdR 0.0008 0.0002 hbox
      (by norm_num) (by norm_num)
    hsol hinit sv σv hcr hψeq hSD hW6
  have hκ2 : 0 ≤ κbar ^ 2 := sq_nonneg _
  have hμt0 : 0 ≤ μbar * T.pl.t 1 := mul_nonneg hμbar ht1.le
  have hμt : μbar * T.pl.t 1 ≤ 1e-4 := by linarith
  have hκb : κbar ≤ 1e-4 := by linarith
  have hreadsR : ∀ R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)),
      T.IsKinOnRing 1 (T.pl.t 1) R →
      ∀ u ∈ Icc 0 (T.pl.t 1), ∃ fa fb : ℝ, |fa - 1| ≤ 1e-3 ∧ |fb - 1| ≤ 1e-3 ∧ 0 < fb ∧
        R.ac u = fa * (T.pl.psi0 1 ^ 2 / feedDen (T.pl.psi0 1) (T.pl.childC 0 u)) ∧
        R.bc u = fb * (Real.cos (T.pl.ψ u) - T.pl.childC 0 u / T.pl.psi0 1 * Real.sin (T.pl.ψ u)) ∧
        R.growth u = T.pl.growth 1 u ∧ R.whatDc u = T.pl.whatD 1 u := by
    intro R hK u hu
    obtain ⟨cG, hcG, hG⟩ := hGnode u hu
    set L : ℝ := inner ℝ (perp (T.pl.xiN 1 u)) (T.pl.xiN 0 u)
    have hLu : |L - 1| ≤ 1e-4 := (hL u hu).trans (by linarith)
    have hLne : L ≠ 0 := by intro h0; rw [h0] at hLu; norm_num at hLu
    obtain ⟨ha, hb, hg, hw⟩ :=
      base_reduced_ring_s_lit3_4_aux_habreads b T (T.pl.t 1) htIn hAflat R hK u hu cG hG hLne
          hψpos.ne' hκpos
    have hcG' : |cG - 1| ≤ 1e-4 := by
      have h1 : κbar ^ 2 ≤ κbar * 1e-4 := by rw [sq]; exact mul_le_mul_of_nonneg_left hκb hκbar
      exact hcG.trans (by linarith)
    have hκu : |(T.nbg 1 (T.pl.t 1)).kappaC u / b.kapC - 1| ≤ 1e-4 := (hκ1 u hu).trans hκb
    have hμu : |(T.nbg 1 (T.pl.t 1)).imu u| ≤ 1e-4 := (hμ1 u hu).2.trans hμt
    obtain ⟨hfa, -, _, -⟩ := base_hab_ring_aux_dress cG L ((T.nbg 1 (T.pl.t 1)).imu u) hcG' hLu hμu
    obtain ⟨-, hfb, -, hfbpos⟩ :=
      base_hab_ring_aux_dress ((T.nbg 1 (T.pl.t 1)).kappaC u / b.kapC) L
          ((T.nbg 1 (T.pl.t 1)).imu u) hκu hLu hμu
    refine ⟨cG / L * Real.exp ((T.nbg 1 (T.pl.t 1)).imu u),
        L * ((T.nbg 1 (T.pl.t 1)).kappaC u / b.kapC) * Real.exp (-(T.nbg 1 (T.pl.t 1)).imu u),
      hfa, hfb, hfbpos, ha, hb, hg, hw⟩
  have hms2 : 2 / σ₀ ≤ T.pl.manStart 1 := by rw [div_le_iff₀ hσ₀pos]; linarith [hσms]
  have hσϖ : (T.nbg 1 (T.pl.t 1)).sigma b.kapC * T.pl.psi0 1 = T.pl.varpiS 0 := by
    rw [hsig, hϖ, mul_comm]
  have hG1 : 1 ≤ T.pl.growth 1 (T.pl.manStart 1) := by rw [hGms]; exact Real.one_le_cosh _
  have hBtIn : (T.nbg 1 (T.pl.t 1)).tIn = 0 := htIn
  have hBτ : (T.nbg 1 (T.pl.t 1)).τ = T.pl.t 1 := rfl
  refine ⟨tv, htvms, htv1, fun R hK ↦ ?_⟩
  have hreads := hreadsR R hK
  obtain ⟨-, hGpre, ⟨hbpos, hbtv⟩, hsup, hinf, hh1'⟩ :=
    base_hab_ring_aux_pre b T c hψpos hψ100 hϖpos hms hσ₀pos hms2 hfree sv hcr hSD hrunz R hreads
  obtain ⟨hbt, hbt1⟩ := base_hab_ring_aux_post_b b T₀ T c hψpos hψ100 hϖpos hms hdrive dR 0.0008
      0.0002 hbox (by norm_num) (by norm_num)
    hsol sv σv hcr hσ hψeq hSD hσI hσpin hCsv hΦsv R hreads
  have hGd := base_hab_ring_aux_growth_deriv b T (T.pl.t 1) htIn ht1.le R hK hμ1c
  obtain ⟨hsign, hsize, hdur, hb0, hGpost, hmono, _, hpark⟩ :=
    base_hab_ring_aux_post b T c hψpos hϖpos hms hσϖ hland hwpos hG1 R hGd hreads sv
      hsv0 hSD hbt hbt1
  obtain ⟨hca, hcb⟩ := base_hab_ring_aux_cont b T (T.pl.t 1) htIn hκpos R hK hwf
  have hapos : ∀ t ∈ Icc 0 (T.pl.t 1), 0 < R.ac t ∧ R.ac t ≤ 1.32 := by
    intro t ht
    obtain ⟨fa, fb, hfa, -, -, ha, -, -, -⟩ := hreads t ht
    obtain ⟨h1, h2⟩ := abs_le.1 hfa
    rw [ha]
    have hfd : T.pl.psi0 1 ^ 2 ≤ feedDen (T.pl.psi0 1) (T.pl.childC 0 t) := by
      unfold feedDen; linarith only [sq_nonneg (T.pl.childC 0 t)]
    have hfdpos : 0 < feedDen (T.pl.psi0 1) (T.pl.childC 0 t) := lt_of_lt_of_le (by positivity) hfd
    have hq1 : T.pl.psi0 1 ^ 2 / feedDen (T.pl.psi0 1) (T.pl.childC 0 t) ≤ 1 :=
      (div_le_one hfdpos).2 hfd
    have hq0 : 0 < T.pl.psi0 1 ^ 2 / feedDen (T.pl.psi0 1) (T.pl.childC 0 t) :=
      div_pos (by positivity) hfdpos
    have h5 : fa * (T.pl.psi0 1 ^ 2 / feedDen (T.pl.psi0 1) (T.pl.childC 0 t)) ≤ 1.001 * 1 :=
      mul_le_mul (by linarith only [h2]) hq1 hq0.le (by norm_num)
    exact ⟨mul_pos (by linarith only [h1]) hq0, by linarith only [h5]⟩
  have hint0 : ∀ f : ℝ → ℝ, (T.nbg 1 (T.pl.t 1)).sigma b.kapC * ∫ t in T.pl.t 1..T.pl.t 1, f t =
      0 := fun f ↦ by
    rw [intervalIntegral.integral_same, mul_zero]
  refine ⟨?_, ⟨⟨le_rfl, by norm_num⟩, fun s t hs hst ht ↦ by
    rw [sub_zero, one_mul]; exact hmono ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst, hpark⟩⟩
  exact
    { times := ⟨by rw [hBtIn]; exact htv0, htv1, le_rfl, by rw [hBτ]⟩
      burnin_le := by rw [hBtIn, hsig, zero_add]; exact hms2.trans htvms.le
      psi0_range := ⟨hψpos, hψle⟩
      sigma_pos := hσpos
      rho_ge := hρ42
      smallness := hsmallH
      mu_cont := by rw [hBtIn, hBτ]; exact hμ1c
      cont := by rw [hBtIn, hBτ]; exact ⟨hca, hcb⟩
      a_pos := fun t ht ↦ by rw [hBtIn, hBτ] at ht; exact (hapos t ht).1
      a_le := fun t ht ↦ by rw [hBtIn, hBτ] at ht; exact (hapos t ht).2
      growth_pos := fun t ht ↦ by
        rw [hBtIn, hBτ] at ht
        rcases le_or_gt t tv with h | h
        · exact hGpre t ⟨ht.1, h⟩
        · exact hGpost t ⟨h.le, ht.2⟩
      h1_a := fun t ht ↦ by rw [hBtIn] at ht; exact (hapos t ⟨ht.1, ht.2.trans htv1.le⟩).1
      h1_b := ⟨fun t ht ↦ by rw [hBtIn] at ht; exact hbpos t ht, hbtv⟩
      h1_sup := fun t ht ↦ by rw [hBtIn] at ht; exact hsup t ht
      h1_inf := fun t ht ↦ by rw [hBtIn, hsig] at ht; exact hinf t ht
      h1' := fun t ht ↦ by rw [hBtIn, hsig] at ht; exact hh1' t ht
      h2_sign := hsign
      h2_size := hsize
      h2_dur := hdur
      h3_b := hb0
      h3_a := by rw [hint0]; positivity
      h4_b := by rw [hBτ, hint0]; positivity
      h4_ab := by rw [hBτ, hint0]; positivity
      h4_a := by rw [hBτ, hint0]; positivity
      h4_feed := by rw [hBτ, hint0]; positivity }

/-- With `|∫μ|` and the buoyancy error below `10⁻³`, the recipe coefficients of layer 1 are at most
`9/ψ₀` and the rate `σ ≤ 317`. -/
private theorem base_gain_le_LamHi0_aux_coef {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (T' : TowerData g b.kapC Pr)
    (hB' : T'.BaseOKRing Cg b) (t₁ : ℝ) (htIn : T'.pl.tIn 1 = 0) (ht₁ : 0 ≤ t₁)
    (hψ₀ : 0 < T'.pl.psi0 1) (hψ100 : T'.pl.psi0 1 ≤ 1 / 100)
    (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 t₁)) (hK : T'.IsKinOnRing 1 t₁ R)
    (hG : ∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ 5e-7 ∧ (T'.nbg 1 t₁).G s =
      (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s)
    (hstretch : ∀ u ∈ Icc 0 t₁, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN 1 u‖ ∧
      ‖T'.pl.xiN 1 u‖ ≤ 8 / T'.pl.psi0 1)
    (hclose : ∀ s ∈ Icc 0 t₁, |(T'.nbg 1 t₁).imu s| ≤ 1e-3 ∧
      |(T'.nbg 1 t₁).kappaC s / b.kapC - 1| ≤ 1e-3) :
    (∀ u ∈ Icc 0 t₁, |R.ac u| ≤ 9 / T'.pl.psi0 1 ∧ |R.bc u| ≤ 9 / T'.pl.psi0 1) ∧
    (T'.nbg 1 t₁).sigma b.kapC ≤ 317 := by
  have hκA : b.kapC * T'.pl.base.A0 = 1e5 := hB'.normalisation
  have hA0pos : 0 < T'.pl.base.A0 := lt_of_lt_of_le one_pos T'.pl.base.A0_ge
  have hκpos : 0 < b.kapC := (pos_iff_pos_of_mul_pos (by rw [hκA]; norm_num)).2 hA0pos
  have hΘ : T'.pl.base.Theta0 * T'.pl.base.N0 = -T'.pl.base.A0 := by
    unfold Tower.BaseParams.Theta0; field_simp [T'.pl.base.N0_pos.ne']
  have hx0 : ∀ u, ‖T'.pl.xiN 0 u‖ = 1 := fun u ↦ by
    have : T'.pl.xiN 0 u = frameE2 (T'.pl.ψ u) := by simp [Tower.TowerData.xiN]
    rw [this]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hGnorm : ∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ 5e-7 ∧ ‖(T'.nbg 1 t₁).G s‖ =
      |cG| * T'.pl.base.A0 ∧
      (T'.nbg 1 t₁).G s = (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s := by
    intro s hs
    obtain ⟨cG, hcG, hGs⟩ := hG s hs
    refine ⟨cG, hcG, ?_, hGs⟩
    rw [hGs, norm_smul, hx0, mul_one, hΘ, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hA0pos]
  obtain ⟨c0, hc0, hG0n, -⟩ := hGnorm 0 ⟨le_rfl, ht₁⟩
  have hAflat : (T'.nbg 1 t₁).Aflat = |c0| * T'.pl.base.A0 := by
    change ‖Layer.Background.G (T'.nbg 1 t₁).toBackground (T'.nbg 1 t₁).tIn‖ = _
    rw [show (T'.nbg 1 t₁).tIn = T'.pl.tIn 1 from rfl, htIn]; exact hG0n
  obtain ⟨hc0l, hc0u⟩ := abs_le.1 hc0
  have hc0lo : 1 - 5e-7 ≤ |c0| := by rw [abs_of_pos (by linarith)]; linarith
  have hc0hi : |c0| ≤ 1 + 5e-7 := by rw [abs_of_pos (by linarith)]; linarith
  have hAfpos : 0 < (T'.nbg 1 t₁).Aflat := by rw [hAflat]; exact mul_pos (by linarith) hA0pos
  have h9 : (900 : ℝ) ≤ 9 / T'.pl.psi0 1 := by rw [le_div_iff₀ hψ₀]; linarith
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · have huI : u ∈ Icc (T'.pl.tIn 1) t₁ := by rw [htIn]; exact hu
    obtain ⟨ha, hb⟩ := hK.exact u huI
    have hxiN : Layer.xiN R.Xt u = T'.pl.xiN 1 u := (hK.xiN_eq u huI).symm
    obtain ⟨hlo, hhi⟩ := hstretch u hu
    have hξpos : 0 < ‖T'.pl.xiN 1 u‖ := lt_of_lt_of_le (by positivity) hlo
    obtain ⟨himu, hκ⟩ := hclose u hu
    have hE1 : Real.exp ((T'.nbg 1 t₁).imu u) ≤ 1.01 := by cega
    have hE2 : Real.exp (-(T'.nbg 1 t₁).imu u) ≤ 1.01 := by cega
    constructor
    · obtain ⟨cG, hcG, hGn, -⟩ := hGnorm u hu
      have ha' : R.ad u = Layer.aCoef (T'.nbg 1 t₁).toBackground R.Xt u := ha
      have ha0 : |R.ad u| ≤ 1.5 := by
        rw [ha', Layer.aCoef, hxiN, abs_div, abs_neg, abs_mul,
            abs_of_nonneg (sq_nonneg ‖T'.pl.xiN 1 u‖),
          abs_of_nonneg (le_of_lt hAfpos)]
        have hcs : |inner ℝ (perp (T'.pl.xiN 1 u))
            (Layer.Background.G (T'.nbg 1 t₁).toBackground u)| ≤
            ‖T'.pl.xiN 1 u‖ * (|cG| * T'.pl.base.A0) := by
          have h := abs_real_inner_le_norm (perp (T'.pl.xiN 1 u))
              (Layer.Background.G (T'.nbg 1 t₁).toBackground u)
          rw [frame2D_facts_aux_norm_perp] at h
          exact h.trans
              (by rw [show Layer.Background.G (T'.nbg 1 t₁).toBackground u =
                   (T'.nbg 1 t₁).G u from rfl, hGn])
        rw [div_le_iff₀ (by positivity), hAflat]
        have hcGhi : |cG| ≤ 1 + 5e-7 := by grind
        have h7 : (0.7 : ℝ) ≤ ‖T'.pl.xiN 1 u‖ := by
          refine le_trans ?_ hlo
          have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hs0 : 0 < Real.sqrt 2 := by positivity
          rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, le_inv_comm₀ (by norm_num) hs0]
          nlinarith
        have hkey : |cG| ≤ 1.5 * (‖T'.pl.xiN 1 u‖ * |c0|) := by nlinarith
        calc |inner ℝ (perp (T'.pl.xiN 1 u)) (Layer.Background.G (T'.nbg 1 t₁).toBackground u)|
            ≤ ‖T'.pl.xiN 1 u‖ * (|cG| * T'.pl.base.A0) := hcs
          _ ≤ ‖T'.pl.xiN 1 u‖ * (1.5 * (‖T'.pl.xiN 1 u‖ * |c0|) * T'.pl.base.A0) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkey hA0pos.le) (norm_nonneg _)
          _ = 1.5 * (‖T'.pl.xiN 1 u‖ ^ 2 * (|c0| * T'.pl.base.A0)) := by ring
      change |R.ad u * Real.exp ((T'.nbg 1 t₁).imu u)| ≤ _
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |R.ad u| * Real.exp ((T'.nbg 1 t₁).imu u) ≤
            1.5 * 1.01 := mul_le_mul ha0 hE1 (Real.exp_pos _).le (by norm_num)
        _ ≤ 9 / T'.pl.psi0 1 := by linarith
    · have hb' : b.kapC * R.bd u = (T'.nbg 1 t₁).kappaC u * Layer.bCoef R.Xt u := hb
      have hb0 : |Layer.bCoef R.Xt u| ≤ ‖T'.pl.xiN 1 u‖ := by
        rw [Layer.bCoef, hxiN, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        refine Real.abs_le_sqrt ?_
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        nlinarith [sq_nonneg ((T'.pl.xiN 1 u) 1)]
      have hbd : R.bd u = (T'.nbg 1 t₁).kappaC u * Layer.bCoef R.Xt u / b.kapC := by grind
      have hκr : |(T'.nbg 1 t₁).kappaC u / b.kapC| ≤ 1.001 := by
        obtain ⟨h1, h2⟩ := abs_le.1 hκ; rw [abs_le]; constructor <;> linarith
      change |R.bd u * Real.exp (-(T'.nbg 1 t₁).imu u)| ≤ _
      rw [hbd, show (T'.nbg 1 t₁).kappaC u * Layer.bCoef R.Xt u / b.kapC =
          (T'.nbg 1 t₁).kappaC u / b.kapC * Layer.bCoef R.Xt u by ring,
        abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |(T'.nbg 1 t₁).kappaC u / b.kapC| * |Layer.bCoef R.Xt u| *
            Real.exp (-(T'.nbg 1 t₁).imu u)
          ≤ 1.001 * (8 / T'.pl.psi0 1) * 1.01 :=
            mul_le_mul (mul_le_mul hκr (hb0.trans hhi) (abs_nonneg _) (by norm_num)) hE2
              (Real.exp_pos _).le (by positivity)
        _ = 8.08808 / T'.pl.psi0 1 := by ring
        _ ≤ 9 / T'.pl.psi0 1 := div_le_div_of_nonneg_right (by norm_num) hψ₀.le
  · change Real.sqrt (b.kapC * Layer.Background.Aflat (T'.nbg 1 t₁).toBackground) ≤ 317
    rw [show Layer.Background.Aflat (T'.nbg 1 t₁).toBackground =
        (T'.nbg 1 t₁).Aflat from rfl, hAflat,
      show b.kapC * (|c0| * T'.pl.base.A0) = |c0| * (b.kapC * T'.pl.base.A0) by ring, hκA]
    rw [show (317 : ℝ) = Real.sqrt (317 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)

/-- The base gain stays below `exp(LamHi0)` along a base run with the closeness bounds. -/
theorem base_gain_le_LamHi0 (g : RingGeom) (Pr : Profiles) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K Cg b p Λ₁)
    (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (hreg : T'.RunRegular 0 t₁)
    (ht₁ : t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0)
    (ρ : ℝ)
    (hconf : ∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ ∧ T'.dTot 0 u ≤ ρ ∧ ‖T'.node 1 u‖ ≤ ρ ∧
      ‖T'.nodeRel 1 u‖ ≤ ρ ∧
      |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ)
    (hψ₀ : 0 < T'.pl.psi0 1)
    (hρℓ : 4 * ρ ≤ b.ell0)
    (hstretch : ∀ u ∈ Icc 0 t₁, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN 1 u‖ ∧
          ‖T'.pl.xiN 1 u‖ ≤ 8 / T'.pl.psi0 1)
    (hclose : ∀ s ∈ Icc 0 t₁, |(T'.nbg 1 t₁).imu s| ≤ 1e-3 ∧
          |(T'.nbg 1 t₁).kappaC s / b.kapC - 1| ≤ 1e-3 ∧
      |T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) (T'.node 1 s - T'.xc s) + T'.basePhaseOff s)| ≤
          1e-3) :
    ∀ u ∈ Icc 0 t₁, T'.pl.growth 1 u ≤ Real.exp (LamHi0 p) := by
  obtain ⟨hA, -, -, hkt₁, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := id hrun
  have ht₀0 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have ht0 : T'.pl.t 0 = 0 := hB'.t_zero
  have htIn : T'.pl.tIn 1 = 0 := by change T'.pl.t 0 = 0; exact ht0
  rw [ht₀0] at hkt₁
  have hbase : T'.pl.base = p := by rw [hA.pl.base, hT₀.base]
  have hκA : b.kapC * T'.pl.base.A0 = 1e5 := hB'.normalisation
  have hψ' : T'.pl.psi0 1 = basePsi0 := by
    unfold Tower.TowerData.psi0 LayerParams.psi0 basePsi0; rw [hB'.steer1, hB'.units1, hκA]
  have hψ100 : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψ']; exact base_drive_aux_psi0_small
  set σ₀ : ℝ := Real.sqrt (b.kapC * T'.pl.base.A0) with hσ₀
  have hσ₀val : σ₀ = Real.sqrt 1e5 := by rw [hσ₀, hκA]
  have hσ₀pos : 0 < σ₀ := by rw [hσ₀val]; positivity
  have hσ316 : (316 : ℝ) ≤ σ₀ := by cas
  have hms : T'.pl.manStart 1 = p.firstFreeLength / σ₀ := by rw [hB'.manStart1, hσ₀, hbase]
  have hms0 : 0 ≤ T'.pl.manStart 1 := by
    rw [hms]; exact div_nonneg (by linarith [hT₀.two_le]) hσ₀pos.le
  have hϖ' : T'.pl.varpiS 0 = T'.pl.psi0 1 * σ₀ := by
    unfold Tower.TowerData.varpiS; rw [chain_drive_man_budget_aux_Agrad0]
  set M : ℝ := p.firstFreeLength + 4 / T'.pl.psi0 1 with hM
  have hM0 : 0 ≤ M := by rw [hM]; have := hT₀.two_le; positivity
  have ht₁' : t₁ ≤ M / σ₀ := by
    have e : T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 = M / σ₀ := by grind
    rw [← e]; exact ht₁
  have hLam : LamHi0 p = 10 * M / T'.pl.psi0 1 := by unfold LamHi0; rw [hM, hψ']
  have hLam0 : 0 ≤ LamHi0 p := by rw [hLam]; positivity
  intro u hu
  rcases eq_or_lt_of_le hkt₁ with h0 | hpos
  · have hu0 : u = 0 := le_antisymm (by rw [h0]; exact hu.2) hu.1
    rw [hu0, (hB'.free_growth 0 ⟨le_rfl, hms0⟩).1, mul_zero, Real.cosh_zero]
    exact Real.one_le_exp hLam0
  · obtain ⟨R, hKin, -⟩ := hreal 1 le_rfl le_rfl
    obtain ⟨-, hμc, -, -⟩ := nbg_regular_along_run g b.kapC Pr K hK χ₀ hχ η b T₀ T' 0 c (1 / 80) _ _
        t₁ hrun hreg 1 le_rfl le_rfl
      (by rw [htIn]; exact hpos)
    have hG := fun s hs ↦ base_extend_ring_s_root_1_aux_node1G Cg b T' hB' ρ 1e-3 t₁ (by linarith)
      (by linarith [b.ell0_le, g.R₀_pos]) s hs (hconf s hs).2.2.1 (hclose s hs).2.2
    obtain ⟨hcoef, hσB⟩ := base_gain_le_LamHi0_aux_coef Cg b T' hB' t₁ htIn hpos.le hψ₀ hψ100 R hKin
      (fun s hs ↦ by obtain ⟨cG, h1, h2⟩ := hG s hs; exact ⟨cG, h1.trans (by norm_num), h2⟩)
        hstretch
      (fun s hs ↦ ⟨(hclose s hs).1, (hclose s hs).2.1⟩)
    have hσB0 : 0 ≤ (T'.nbg 1 t₁).sigma b.kapC := Real.sqrt_nonneg _
    have hK0 : 0 ≤ 9 / T'.pl.psi0 1 := by positivity
    have hgain :=
      (gain_le_apriori T₀ T' 0 hA t₁ (by rw [ht₀0]; exact hpos) R hKin hμc hσB0
          (9 / T'.pl.psi0 1) hK0
      (by rw [ht₀0]; exact hcoef) u (by rw [ht₀0]; exact hu)).1
    rw [ht₀0, sub_zero] at hgain
    refine (le_abs_self _).trans (hgain.trans (Real.exp_le_exp.2 ?_))
    rw [hLam]
    have h1 : 9 / T'.pl.psi0 1 * (T'.nbg 1 t₁).sigma b.kapC * u ≤
        9 / T'.pl.psi0 1 * 317 * (M / σ₀) := by
      have hu' : u ≤ M / σ₀ := hu.2.trans ht₁'
      exact mul_le_mul (mul_le_mul_of_nonneg_left hσB hK0) hu' hu.1 (by positivity)
    have h2 : M / σ₀ ≤ M / 316 := div_le_div_of_nonneg_left hM0 (by norm_num) hσ316
    have h3 : 9 / T'.pl.psi0 1 * 317 * (M / σ₀) ≤ 9 / T'.pl.psi0 1 * 317 * (M / 316) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 9 / T'.pl.psi0 1 * 317 * (M / 316) ≤ 10 * M / T'.pl.psi0 1 := by grind
    linarith

/-- At landing of the base stage `ρ₁ ≥ 2.8·10²³`, the sweep separation is at most `0.05`, and the
escalation condition holds with `β = 1/80`, for `N₁` large against the threshold and `κ_c`. -/
private theorem base_state_ring_aux_rho (g : RingGeom) (Pr : Profiles) (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ) (NStar : ℝ → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams)
    (hL : 2 ≤ p.firstFreeLength)
    (T : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (hbase : T.pl.base = p)
    (hB : T.BaseOKRing Cg b) (hβ : (T.pl.P 1).β = 1 / 80)
    (hrun : T.IsStageRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80)
      (T.pl.P 1).Λ (T.pl.P 1).aPrev)
    (hlam : Real.exp (T.pl.P 1).Λ ≤ T.pl.growth 1 (T.pl.t 1) ∧
      T.pl.growth 1 (T.pl.t 1) * (T.pl.P 1).thetaSeed ≤ 31 * (T.pl.P 1).thetaPark)
    (hland : T.pl.whatD 1 (T.pl.t 1) = 0 ∧ T.pl.clock 0 (T.pl.t 1) ∈ Icc (2.12 : ℝ) 2.42 ∧
      T.pl.delta 0 (T.pl.t 1) ∈ Icc (0.175 * T.pl.psi0 1) (0.311 * T.pl.psi0 1) ∧
      T.pl.psi0 1 * ‖T.pl.xiN 1 (T.pl.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7 ∧ T.pl.slow 0 (T.pl.t 1) ≤ 3.8 ∧
      T.pl.t 1 - T.pl.manStart 1 ≤ 3.8 / (T.pl.psi0 1 * Real.sqrt (b.kapC * T.pl.base.A0)) ∧
      0 < T.pl.growth 1 (T.pl.t 1))
    (hNA : (T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0)) ^
      2 ≤ Real.log (T.pl.N 1))
    (hNbig : (Real.log (NStar (1 / 80)) + |Real.log b.kapC| + 200) ^ 2 ≤ Real.log (T.pl.N 1)) :
    (2.8e23 : ℝ) ≤ T.pl.rho 1 ∧ T.pl.sweepSep 1 ≤ 0.05 ∧
    SolutionConstruction.Escalation.Esc NStar b.kapC T.pl.frakA T.pl.rho 1 (1 / 80) := by
  have ht0 : T.pl.t 0 = 0 := hB.t_zero
  have htIn : T.pl.tIn 1 = 0 := by change T.pl.t 0 = 0; exact ht0
  have hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1 := by
    have h := hrun.tD_gt; rw [ht0] at h; exact h
  have ht1 : 0 < T.pl.t 1 := hms.1.trans hms.2
  obtain ⟨_, hclock, _, hgam, _, _, hGpos⟩ := hland
  have hκA : b.kapC * T.pl.base.A0 = 1e5 := hB.normalisation
  have hA0pos : 0 < T.pl.base.A0 := lt_of_lt_of_le one_pos T.pl.base.A0_ge
  have hσ : Real.sqrt (b.kapC * T.pl.base.A0) = Real.sqrt 1e5 := by rw [hκA]
  have hσpos : 0 < Real.sqrt (1e5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hN0ge : Real.sqrt 1e5 / 2 ≤ T.pl.base.N0 := by rw [← hσ]; exact hB.N0_ge
  have hψ₀' : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hB.steer1, hB.units1, hκA]
  have hψpos : 0 < T.pl.psi0 1 := by rw [hψ₀']; positivity
  have hψsmall : T.pl.psi0 1 ≤ 1 / 100 := by rw [hψ₀']; exact base_drive_aux_psi0_small
  have hmsval : T.pl.manStart 1 = T.pl.base.firstFreeLength / Real.sqrt 1e5 := by
    rw [hB.manStart1, hκA]
  have hL' : 2 ≤ T.pl.base.firstFreeLength := by rw [hbase]; exact hL
  have hAg0 : ∀ t', T.pl.Agrad 0 t' = T.pl.base.A0 := chain_drive_man_budget_aux_Agrad0 T.pl
  have hAflat0 : T.pl.Aflat 0 = T.pl.base.A0 := by unfold Tower.TowerData.Aflat; exact hAg0 _
  have hN1 : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; rw [ite_eq_right one_ne_zero]
  have hN1pos : 0 < T.pl.N 1 := by rw [hN1]; exact Real.exp_pos _
  have hramp1 : T.pl.ramp 1 (T.pl.t 1) = 1 := by
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    rw [htIn, sub_zero]; unfold Tower.TowerData.N; rw [ite_eq_left rfl]
    have h1 : T.pl.base.firstFreeLength / Real.sqrt 1e5 ≤ T.pl.t 1 := by
      rw [← hmsval]; exact hms.2.le
    have h2 : Real.sqrt 1e5 * (T.pl.base.firstFreeLength / Real.sqrt 1e5) =
        T.pl.base.firstFreeLength := by field_simp
    have h3 : Real.sqrt 1e5 / 2 * T.pl.t 1 ≤ T.pl.base.N0 * T.pl.t 1 :=
      mul_le_mul_of_nonneg_right hN0ge ht1.le
    nlinarith [mul_le_mul_of_nonneg_left h1 hσpos.le]
  have hseed : 0 < (T.pl.P 1).thetaSeed := (T.pl.P 1).thetaSeed_pos
  have hΘ1 : T.pl.Theta 1 (T.pl.t 1) ≠ 0 := by
    unfold Tower.TowerData.Theta; rw [ite_eq_right one_ne_zero, hramp1, one_mul]
    unfold Tower.TowerData.sgnAmp
    exact mul_ne_zero (by norm_num) (mul_pos hseed hGpos).ne'
  have hξ1pos : 0 < ‖T.pl.xiN 1 (T.pl.t 1)‖ := by
    rcases (norm_nonneg (T.pl.xiN 1 (T.pl.t 1))).eq_or_lt with h0 | h0
    · have h := hgam.1; rw [← h0, mul_zero] at h; linarith
    · exact h0
  have hAflat1 : 0 < T.pl.Aflat 1 := by
    unfold Tower.TowerData.Aflat Tower.TowerData.Agrad Tower.TowerData.xi
    rw [norm_smul, Real.norm_of_nonneg hN1pos.le]
    exact mul_pos (abs_pos.2 hΘ1) (mul_pos hN1pos hξ1pos)
  have hm0 : (T.pl.P 1).m0 = 0 := by
    unfold LayerParams.m0; rw [hβ]; norm_num
  have hlogN1 : Real.log (T.pl.N 1) = 80 * (T.pl.P 1).Λ := by
    rw [hN1]; unfold LayerParams.N; rw [hm0, hβ, Real.log_exp]; push_cast; ring
  have hGlo : Real.exp (Real.log (T.pl.N 1) / 80) ≤ T.pl.growth 1 (T.pl.t 1) := by
    rw [hlogN1, show 80 * (T.pl.P 1).Λ / 80 = (T.pl.P 1).Λ by ring]; exact hlam.1
  have hseed1 : (T.pl.P 1).thetaSeed = (T.pl.N 1)⁻¹ := by
    unfold LayerParams.thetaSeed
    rw [hm0, ← hN1]
    simp only [Nat.cast_zero, sub_zero]
    exact Real.rpow_neg_one (T.pl.N 1)
  have hΘabs : |T.pl.Theta 1 (T.pl.t 1)| = (T.pl.N 1)⁻¹ * T.pl.growth 1 (T.pl.t 1) := by
    unfold Tower.TowerData.Theta
    rw [ite_eq_right one_ne_zero, hramp1, hseed1, one_mul]
    unfold Tower.TowerData.sgnAmp
    rw [abs_mul, show |(-1 : ℝ)| = 1 by norm_num, one_mul,
      abs_of_nonneg (mul_nonneg (inv_nonneg.2 hN1pos.le) hGpos.le)]
  have hAflat1eq : T.pl.Aflat 1 = T.pl.growth 1 (T.pl.t 1) * ‖T.pl.xiN 1 (T.pl.t 1)‖ := by
    unfold Tower.TowerData.Aflat Tower.TowerData.Agrad Tower.TowerData.xi
    rw [norm_smul, Real.norm_of_nonneg hN1pos.le, hΘabs]; field_simp
  have hlogN_nonneg : 0 ≤ Real.log (T.pl.N 1) := le_trans (sq_nonneg _) hNA
  set u := Real.sqrt (Real.log (T.pl.N 1))
  have hu2 : u ^ 2 = Real.log (T.pl.N 1) := Real.sq_sqrt hlogN_nonneg
  have h316 : (316 : ℝ) ≤ Real.sqrt 1e5 := by cega
  have hsum_le_u : T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) ≤ u :=
    (le_abs_self _).trans (Real.abs_le_sqrt hNA)
  have hu475 : (475 : ℝ) ≤ u := by
    rw [hσ] at hsum_le_u; linarith [T.pl.base.A0_ge]
  have hAu : T.pl.base.A0 ≤ u := by linarith
  set g' := ‖T.pl.xiN 1 (T.pl.t 1)‖
  have hψge : (0.0057 : ℝ) ≤ T.pl.psi0 1 := by rw [hψ₀']; exact base_child_records_aux_psi0_ge
  have hg320 : (320 : ℝ) ≤ g' := by
    have h1 : T.pl.psi0 1 * g' ≤ 1 / 100 * g' := mul_le_mul_of_nonneg_right hψsmall (norm_nonneg _)
    linarith [hgam.1]
  have hg1000 : g' ≤ 1000 := by
    have h1 : 0.0057 * g' ≤ T.pl.psi0 1 * g' := mul_le_mul_of_nonneg_right hψge (norm_nonneg _)
    linarith [hgam.2]
  have hrho_G : T.pl.rho 1 = T.pl.growth 1 (T.pl.t 1) * g' / T.pl.base.A0 := by
    unfold Tower.TowerData.rho; rw [show 1 - 1 = 0 from rfl, hAflat0, hAflat1eq]
  have hGposR : 0 < T.pl.growth 1 (T.pl.t 1) := hGpos
  have hlogG : u ^ 2 / 80 ≤ Real.log (T.pl.growth 1 (T.pl.t 1)) := by
    rw [hu2, ← Real.log_exp (Real.log (T.pl.N 1) / 80)]; exact Real.log_le_log (Real.exp_pos _) hGlo
  obtain ⟨u', hu'⟩ : ∃ u' : ℝ, u' = Real.sqrt (80 * Real.log (T.pl.growth 1 (T.pl.t 1))) := ⟨_, rfl⟩
  have hlogG0 : 0 ≤ 80 * Real.log (T.pl.growth 1 (T.pl.t 1)) := by linarith [sq_nonneg u, hlogG]
  have hu'2 : u' ^ 2 = 80 * Real.log (T.pl.growth 1 (T.pl.t 1)) := by
    rw [hu']; exact Real.sq_sqrt hlogG0
  have hu'2ge : u ^ 2 ≤ u' ^ 2 := by rw [hu'2]; linarith [hlogG]
  have huu' : u ≤ u' := by
    have h0 : 0 ≤ u' := by rw [hu']; exact Real.sqrt_nonneg _
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) h0).1 hu'2ge
  have hrho_eq : T.pl.rho 1 = Real.exp (u' ^ 2 / 80) * g' / T.pl.base.A0 := by
    rw [hrho_G, hu'2, show 80 * Real.log (T.pl.growth 1 (T.pl.t 1)) / 80 =
        Real.log (T.pl.growth 1 (T.pl.t 1)) by ring,
      Real.exp_log hGposR]
  obtain ⟨hAr1, hAr2, hAr3⟩ :=
    base_state_aux_arith u' g' T.pl.base.A0 (hu475.trans huu') T.pl.base.A0_ge
        (hAu.trans huu') hg320 hg1000
  have hrho : (2.8e23 : ℝ) ≤ T.pl.rho 1 := by rw [hrho_eq]; exact hAr1
  have hρpos : 0 < T.pl.rho 1 := by linarith
  have hsweep : T.pl.sweepSep 1 ≤ 0.05 := by
    have hfrak0 : T.pl.frakA 0 = 1e5 := by unfold Tower.TowerData.frakA; rw [hAflat0, hκA]
    have hst2 : T.pl.steerSched 2 = 0.45 / Real.sqrt 2 := by rfl
    unfold Tower.TowerData.sweepSep
    rw [show 1 - 1 = 0 from rfl, show 1 + 1 = 2 from rfl, hfrak0, hst2]
    have hc : T.pl.clock 0 (T.pl.t 1) ≤ 2.42 := hclock.2
    have h465 : (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤ 46.5 := by cega
    have h8000 : (8000 : ℝ) ≤ T.pl.rho 1 ^ (1 / 6 : ℝ) := by
      have : (8000 : ℝ) = ((8000 : ℝ) ^ (6 : ℕ)) ^ ((1 / 6 : ℝ)) := by norm_num
      rw [this]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num at hrho ⊢; linarith) (by norm_num)
    have hρ6 : T.pl.rho 1 ^ (-(1 / 6 : ℝ)) ≤ 1 / 8000 := by
      rw [Real.rpow_neg hρpos.le, ← one_div]; gcongr
    have hs2 : Real.sqrt 2 ≤ 1.415 := by cega
    rw [div_le_iff₀ (by positivity)]
    have hL : T.pl.clock 0 (T.pl.t 1) * (1e5 : ℝ) ^ (1 / 3 : ℝ) * T.pl.rho 1 ^ (-(1 / 6 : ℝ)) ≤
        2.42 * 46.5 * (1 / 8000) :=
      mul_le_mul (mul_le_mul hc h465 (by positivity) (by norm_num)) hρ6 (by positivity)
        (by positivity)
    have hR : 0.05 * (0.45 / 1.415) ≤ 0.05 * (0.45 / Real.sqrt 2) := by gcongr
    linarith
  have hqβ : SolutionConstruction.Escalation.qβ (1 / 80) = 1 := by
    unfold SolutionConstruction.Escalation.qβ SolutionConstruction.Escalation.m0; norm_num
  have hfrak1 : T.pl.frakA 1 = 1e5 * T.pl.rho 1 := by
    unfold Tower.TowerData.frakA Tower.TowerData.rho
    rw [show 1 - 1 = 0 from rfl, hAflat0, ← hκA]
    field_simp
  have hlogκ : |Real.log b.kapC| ≤ Real.log 1e5 + Real.log T.pl.base.A0 := by
    have hκeq : b.kapC = 1e5 / T.pl.base.A0 := by rw [← hκA]; field_simp
    have hlk : Real.log b.kapC = Real.log 1e5 - Real.log T.pl.base.A0 := by
      rw [← Real.log_div (by norm_num) hA0pos.ne', ← hκeq]
    have h1 : 0 ≤ Real.log 1e5 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log T.pl.base.A0 := Real.log_nonneg T.pl.base.A0_ge
    rw [hlk, abs_le]; constructor <;> linarith
  have hesc : SolutionConstruction.Escalation.Esc NStar b.kapC T.pl.frakA T.pl.rho 1 (1 / 80) := by
    refine ⟨?_, ?_⟩
    · rw [hqβ, one_mul, hfrak1, hrho_eq]
      have h6 : (5 * ((1 : ℕ) : ℝ) + 1) = 6 := by norm_num
      rw [h6]
      calc 6 * Real.log (1e5 * (Real.exp (u' ^ 2 / 80) * g' / T.pl.base.A0)) +
            4 * |Real.log b.kapC| + 104
          ≤ 6 * Real.log (1e5 * (Real.exp (u' ^ 2 / 80) * g' / T.pl.base.A0)) +
              4 * (Real.log 1e5 + Real.log T.pl.base.A0) + 104 := by gcongr
        _ ≤ _ := hAr3
    · rcases le_or_gt (Real.log (NStar (1 / 80))) 0 with h | h
      · exact h.trans (by positivity)
      · have hX0 : ∃ X, X = Real.log (NStar (1 / 80)) + |Real.log b.kapC| + 200 := ⟨_, rfl⟩
        obtain ⟨X, hX⟩ := hX0
        have habs : 0 ≤ |Real.log b.kapC| := abs_nonneg _
        have h1 : (1 : ℝ) ≤ X := by rw [hX]; linarith
        have h2 : X ≤ X ^ 2 := by
          calc X = X * 1 := (mul_one X).symm
            _ ≤ X * X := mul_le_mul_of_nonneg_left h1 (by linarith)
            _ = X ^ 2 := (sq X).symm
        have h3 : X ^ 2 ≤ u' ^ 2 := by rw [hX]; rw [hu2] at hu'2ge; exact hNbig.trans hu'2ge
        rw [hrho_eq]; linarith
  exact ⟨hrho, hsweep, hesc⟩

set_option maxHeartbeats 400000 in
-- 216125 heartbeats: 20 `simp`, 15 `norm_num`, 14 `linarith`; 293-line proof, 41-line statement
/-- The state at stage one: the landed base run has the ring state `State` through stage 1, is a
self run of stage 1, has `ρ₁ ≥ 2.8·10²³` and the escalation condition with `β = 1/80`. -/
theorem base_state_ring (g : RingGeom) (Pr : Profiles) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ) (NStar : ℝ → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams)
    (hL : 2 ≤ p.firstFreeLength)
    (T : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (hbase : T.pl.base = p)
    (hB : T.BaseOKRing Cg b) (hβ : (T.pl.P 1).β = 1 / 80)
    (hrun : T.IsStageRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80)
      (T.pl.P 1).Λ (T.pl.P 1).aPrev)
    (hlam : Real.exp (T.pl.P 1).Λ ≤ T.pl.growth 1 (T.pl.t 1) ∧
      T.pl.growth 1 (T.pl.t 1) * (T.pl.P 1).thetaSeed ≤ 31 * (T.pl.P 1).thetaPark)
    (hland : T.pl.whatD 1 (T.pl.t 1) = 0 ∧ T.pl.clock 0 (T.pl.t 1) ∈ Icc (2.12 : ℝ) 2.42 ∧
      T.pl.delta 0 (T.pl.t 1) ∈ Icc (0.175 * T.pl.psi0 1) (0.311 * T.pl.psi0 1) ∧
      T.pl.psi0 1 * ‖T.pl.xiN 1 (T.pl.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7 ∧ T.pl.slow 0 (T.pl.t 1) ≤ 3.8 ∧
      T.pl.t 1 - T.pl.manStart 1 ≤ 3.8 / (T.pl.psi0 1 * Real.sqrt (b.kapC * T.pl.base.A0)) ∧
      0 < T.pl.growth 1 (T.pl.t 1))
    (hD : Tower.TowerData.landingFn Tower.flatScheme 0 (fun _ ↦ T.pl) c.D = 0)
    (hover : ∃ ε > 0, T.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80)
      (T.pl.P 1).Λ (T.pl.P 1).aPrev (T.pl.t 1 + ε) ∧
      T.RunRegular 0 (T.pl.t 1 + ε) ∧
      ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t 1 + ε)) ∧
      ∀ t' ∈ Icc (T.pl.t 1) (T.pl.t 1 + ε),
        HasDerivWithinAt T.pl.ψ (-(T.StrueR 1 t')) (Icc (T.pl.t 1) (T.pl.t 1 + ε)) t')
    (hpde : T.StatePDE (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) Cg 1)
    (hvel : ∀ u ∈ Icc 0 (T.pl.t 1), |deriv T.pl.ψ u| ≤ 1)
    (hL0 : ∀ u ∈ Icc 0 (T.pl.t 1), |T.pl.Om0 u| ≤ 3.3 * Real.sqrt (b.kapC * T.pl.base.A0))
    (hexc : ∀ u ∈ Icc (T.pl.manStart 1) (T.pl.t 1), 0 ≤ T.pl.ψ u ∧ T.pl.ψ u ≤ 1.35 * T.pl.psi0 1)
    (hvert : T.pl.xiN 1 (T.pl.t 1) = (T.pl.xiN 1 (T.pl.t 1) 1) • e 1 ∧ 0 < T.pl.xiN 1 (T.pl.t 1) 1)
    (hNA : (T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0)) ^
      2 ≤ Real.log (T.pl.N 1))
    (hstrain : T.pl.strain 1 (T.pl.tIn 1) (T.pl.t 1) ≤ 2.2 + 5.7 / T.pl.psi0 1)
    (hNbig : (Real.log (NStar (1 / 80)) + |Real.log b.kapC| + 200) ^ 2 ≤ Real.log (T.pl.N 1))
    (hxc : ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t 1)))
    (hnodes : T.xc 0 = 0 ∧ T.node 0 0 = 0 ∧ T.node 1 (T.pl.tIn 1) = T.xc (T.pl.tIn 1) ∧
      T.node 2 (T.pl.t 1) = T.xc (T.pl.t 1))
    (hdtot : T.dTot 0 (T.pl.t 1) ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1)
    (hslowPark : 37 / 20 ≤ T.pl.slow 0 (T.pl.t 1))
    (hψhalf : |derivWithin T.pl.ψ (Icc 0 (T.pl.t 1)) (T.pl.t 1)| ≤ 1 / 2) :
    T.State (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) Cg 1 ∧
    T.SelfRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K 1 ∧
      (2.8e23 : ℝ) ≤ T.pl.rho 1 ∧
      SolutionConstruction.Escalation.Esc NStar b.kapC T.pl.frakA T.pl.rho 1 (1 / 80) := by
  obtain ⟨hrho, hsweep, hesc⟩ :=
    base_state_ring_aux_rho g Pr K hK χ₀ hχ η Cg NStar b p hL T c hbase hB hβ hrun hlam
        hland hNA hNbig
  have ht0 : T.pl.t 0 = 0 := hB.t_zero
  have htIn : T.pl.tIn 1 = 0 := by change T.pl.t 0 = 0; exact ht0
  have hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1 := by
    have h := hrun.tD_gt; rw [ht0] at h; exact h
  have ht1 : 0 < T.pl.t 1 := hms.1.trans hms.2
  obtain ⟨hW0, hclock, hdelta, hgam, _, hdur, hGpos⟩ := hland
  have hκA : b.kapC * T.pl.base.A0 = 1e5 := hB.normalisation
  have hA0pos : 0 < T.pl.base.A0 := lt_of_lt_of_le one_pos T.pl.base.A0_ge
  have hσ : Real.sqrt (b.kapC * T.pl.base.A0) = Real.sqrt 1e5 := by rw [hκA]
  have hσpos : 0 < Real.sqrt (1e5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hN0ge : Real.sqrt 1e5 / 2 ≤ T.pl.base.N0 := by rw [← hσ]; exact hB.N0_ge
  have hN0pos : 0 < T.pl.base.N0 := T.pl.base.N0_pos
  have hψ₀' : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hB.steer1, hB.units1, hκA]
  have hsteer' : (T.pl.P 1).steer = 0.45 / Real.sqrt 2 := hB.steer1
  have hψpos : 0 < T.pl.psi0 1 := by rw [hψ₀']; positivity
  have hψsmall : T.pl.psi0 1 ≤ 1 / 100 := by rw [hψ₀']; exact base_drive_aux_psi0_small
  have hmsval : T.pl.manStart 1 = T.pl.base.firstFreeLength / Real.sqrt 1e5 := by
    rw [hB.manStart1, hκA]
  have hL' : 2 ≤ T.pl.base.firstFreeLength := by rw [hbase]; exact hL
  have hwin : ∀ t' ∈ Icc 0 (T.pl.manStart 1), T.pl.ψ t' = 0 := fun t' ht' ↦
    hB.free_window t' ⟨ht'.1, by rw [← hB.manStart1]; exact ht'.2⟩
  have hdiff : ∀ s ∈ Icc 0 (T.pl.t 1), DifferentiableAt ℝ T.pl.ψ s := by
    intro s hs
    have hψC : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t 1)) := hrun.smooth
    have hends := hrun.smooth_ends
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, ← ht0]; exact hends.1
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1]; exact hends.2.1
    exact (hψC.differentiableOn (by simp) s hs).differentiableAt (Icc_mem_nhds h0 h1)
  have hderivW : ∀ s ∈ Icc 0 (T.pl.t 1), derivWithin T.pl.ψ (Icc 0 (T.pl.t 1)) s =
      deriv T.pl.ψ s := fun s hs ↦
    (hdiff s hs).derivWithin (uniqueDiffOn_Icc ht1 s hs)
  have hAg0 : ∀ t', T.pl.Agrad 0 t' = T.pl.base.A0 := chain_drive_man_budget_aux_Agrad0 T.pl
  have hAflat0 : T.pl.Aflat 0 = T.pl.base.A0 := by unfold Tower.TowerData.Aflat; exact hAg0 _
  have hN1 : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; rw [ite_eq_right one_ne_zero]
  have hN1pos : 0 < T.pl.N 1 := by rw [hN1]; exact Real.exp_pos _
  have hramp1 : T.pl.ramp 1 (T.pl.t 1) = 1 := by
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    rw [htIn, sub_zero]; unfold Tower.TowerData.N; rw [ite_eq_left rfl]
    have h1 : T.pl.base.firstFreeLength / Real.sqrt 1e5 ≤ T.pl.t 1 := by
      rw [← hmsval]; exact hms.2.le
    have h2 : Real.sqrt 1e5 * (T.pl.base.firstFreeLength / Real.sqrt 1e5) =
        T.pl.base.firstFreeLength := by field_simp
    have h3 : Real.sqrt 1e5 / 2 * T.pl.t 1 ≤ T.pl.base.N0 * T.pl.t 1 :=
      mul_le_mul_of_nonneg_right hN0ge ht1.le
    nlinarith [mul_le_mul_of_nonneg_left h1 hσpos.le]
  have hseed : 0 < (T.pl.P 1).thetaSeed := (T.pl.P 1).thetaSeed_pos
  have hΘ1 : T.pl.Theta 1 (T.pl.t 1) ≠ 0 := by
    unfold Tower.TowerData.Theta; rw [ite_eq_right one_ne_zero, hramp1, one_mul]
    unfold Tower.TowerData.sgnAmp
    exact mul_ne_zero (by norm_num) (mul_pos hseed hGpos).ne'
  have hξ1pos : 0 < ‖T.pl.xiN 1 (T.pl.t 1)‖ := by
    rcases (norm_nonneg (T.pl.xiN 1 (T.pl.t 1))).eq_or_lt with h0 | h0
    · have h := hgam.1; rw [← h0, mul_zero] at h; linarith
    · exact h0
  have hAflat1 : 0 < T.pl.Aflat 1 := by
    unfold Tower.TowerData.Aflat Tower.TowerData.Agrad Tower.TowerData.xi
    rw [norm_smul, Real.norm_of_nonneg hN1pos.le]
    exact mul_pos (abs_pos.2 hΘ1) (mul_pos hN1pos hξ1pos)
  have hσS2 : T.pl.sigmaS2 0 = Real.sqrt 1e5 := by unfold Tower.TowerData.sigmaS2; rw [hAg0, hκA]
  have hΩ0pos : 0 < T.pl.Omega 0 (T.pl.t 1) := by
    have h := hclock.1; unfold Tower.TowerData.clock at h; rw [hσS2, le_div_iff₀ hσpos] at h
    exact (mul_pos (by norm_num) hσpos).trans_le h
  have hΩ1 : T.pl.Omega 1 (T.pl.t 1) = 0 := by
    unfold Tower.TowerData.Omega; rw [ite_eq_right one_ne_zero, hW0]; simp
  have htau : ∀ t', |T.pl.ψ t'| < Real.pi → T.pl.tauTilt 0 t' = T.pl.ψ t' := by
    intro t' hψ
    unfold Tower.TowerData.tauTilt Tower.TowerData.zc Tower.TowerData.xiN
    simp only [ite_true]
    have hre : (frameE2 (T.pl.ψ t')) 0 = -Real.sin (T.pl.ψ t') := by simp [frameE2, e]
    have him : (frameE2 (T.pl.ψ t')) 1 = Real.cos (T.pl.ψ t') := by simp [frameE2, e]
    rw [hre, him]
    have hz : (⟨-Real.sin (T.pl.ψ t'), Real.cos (T.pl.ψ t')⟩ : ℂ) * (starRingEnd ℂ) Complex.I =
        Complex.cos (T.pl.ψ t') + Complex.sin (T.pl.ψ t') * Complex.I := by
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    rw [hz]
    have := Complex.arg_cos_add_sin_mul_I (θ := T.pl.ψ t')
        ⟨by linarith [(abs_lt.1 hψ).1], (abs_lt.1 hψ).2.le⟩
    exact_mod_cast this
  have hψbd : ∀ t' ∈ Icc 0 (T.pl.t 1), |T.pl.ψ t'| ≤ 1.35 * T.pl.psi0 1 := by
    intro t' ht'
    by_cases hms' : t' ≤ T.pl.manStart 1
    · rw [hwin t' ⟨ht'.1, hms'⟩, abs_zero]
      exact mul_nonneg (by norm_num) hψpos.le
    · obtain ⟨hψ0, hψhi⟩ := hexc t' ⟨(lt_of_not_ge hms').le, ht'.2⟩
      rw [abs_of_nonneg hψ0]
      exact hψhi
  have hm0 : (T.pl.P 1).m0 = 0 := by
    unfold LayerParams.m0; rw [hβ]; norm_num
  have hlogN_nonneg : 0 ≤ Real.log (T.pl.N 1) := le_trans (sq_nonneg _) hNA
  have hself : T.SelfRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K 1 := by
    refine ⟨c, ?_, hlam.1, hlam.2, hD, ?_⟩
    · show T.IsStageRun _ K T (1 - 1) c (T.pl.P 1).β (T.pl.P 1).Λ (T.pl.P 1).aPrev
      rw [hβ]; exact hrun
    · change ∃ ε > 0, T.IsPartialRun _ K T (1 - 1) c (T.pl.P 1).β (T.pl.P 1).Λ (T.pl.P 1).aPrev
          (T.pl.t 1 + ε) ∧
        T.RunRegular (1 - 1) (T.pl.t 1 + ε) ∧
        ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t 1 + ε)) ∧
        ∀ t' ∈ Icc (T.pl.t 1) (T.pl.t 1 + ε),
          HasDerivWithinAt T.pl.ψ (-(T.StrueR 1 t')) (Icc (T.pl.t 1) (T.pl.t 1 + ε)) t'
      rw [hβ]; exact hover
  refine ⟨⟨?_, hpde⟩, hself, hrho, hesc⟩
  exact
    { hk := le_rfl
      t_zero := ht0
      t_mono := by
        intro i hi j hj hij
        have hj1 : j = 1 := by simp only [Set.mem_ofPred_eq] at hi hj; omega
        have hi0 : i = 0 := by simp only [Set.mem_ofPred_eq] at hi hj; omega
        subst hj1; subst hi0; rw [ht0]; exact ht1
      man_mem := by
        intro m hm hm1
        obtain rfl : m = 1 := le_antisymm hm1 hm
        exact ⟨by change T.pl.t 0 < _; rw [ht0]; exact hms.1, hms.2⟩
      S1_sign := ⟨fun i hi ↦ by grind, hΩ1⟩
      S1_vertical := by
        unfold Tower.TowerData.phiAng Tower.TowerData.zc
        rw [Complex.arg_eq_pi_div_two_iff]
        have h0 : T.pl.xiN 1 (T.pl.t 1) 0 = 0 := by rw [hvert.1]; simp [e]
        exact ⟨h0, hvert.2⟩
      S1_order := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        have h1 := hdelta.1
        have h2 := hdelta.2
        have hd2 : T.pl.delta 0 (T.pl.t 1) < Real.pi / 2 := by linarith [Real.pi_gt_three]
        exact ⟨by linarith, hd2⟩
      S2_land := fun m hm ↦ by
        have hm0 : m = 0 := by omega
        subst hm0; exact hclock
      S2_incr := by
        intro m hm t' ht'
        obtain rfl : m = 0 := by omega
        have : t' = T.pl.t 1 := le_antisymm ht'.2 ht'.1
        subst this
        simp only [sub_self, le_refl, true_and]
        have : ∑ k' ∈ Finset.Ico (0 + 1) 1, T.pl.incrC 0 k' = 0 := by simp
        rw [this, mul_zero, zero_add]; norm_num
      S3_land := fun m hm ↦ by
        have hm0 : m = 0 := by omega
        subst hm0; exact hdelta
      S3_lower := by
        intro m hm t' ht'
        obtain rfl : m = 0 := by omega
        have ht'eq : t' = T.pl.t 1 := le_antisymm ht'.2 ht'.1
        rw [ht'eq]
        have he : Real.exp (-(0.008 * (1 + 1.1e-5) + 1e-7)) ≤ 1 :=
          Real.exp_le_one_iff.2 (by norm_num)
        have h1 : 0.175 * Real.exp (-(0.008 * (1 + 1.1e-5) + 1e-7)) - 1e-4 ≤ 0.175 := by linarith
        exact (mul_le_mul_of_nonneg_right h1 hψpos.le).trans hdelta.1
      S3_mono := by
        intro m hm t' ht' t'' ht''
        obtain rfl : m = 0 := by omega
        have h1 : t' = T.pl.t 1 := le_antisymm ht'.2 (by simpa using ht'.1)
        subst h1
        have h2 : t'' = T.pl.t 1 := le_antisymm ht''.2 (by simpa using ht''.1)
        subst h2
        linarith [hψpos]
      S4_grad := by
        intro m hm t' ht'
        have hηa : 0 ≤ Tower.TowerData.ηabs := by unfold Tower.TowerData.ηabs; norm_num
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
        · rw [hAg0, hAflat0, div_self hA0pos.ne']
          refine ⟨Real.exp_le_one_iff.2 (by norm_num), Real.one_le_exp_iff.2 ?_⟩
          have : ∑ k' ∈ Finset.Ico 0 1, T.pl.incrA 0 k' = 0 := by simp [Tower.TowerData.incrA]
          rw [this, mul_zero, zero_add]; exact hηa
        · have : t' = T.pl.t 1 := le_antisymm ht'.2 ht'.1
          subst this
          unfold Tower.TowerData.Aflat
          rw [div_self (by have := hAflat1; unfold Tower.TowerData.Aflat at this; exact this.ne')]
          refine ⟨Real.exp_le_one_iff.2 (by norm_num), Real.one_le_exp_iff.2 ?_⟩
          have : ∑ k' ∈ Finset.Ico 1 1, T.pl.incrA 1 k' = 0 := by simp
          rw [this, mul_zero, zero_add]; exact hηa
      S5_amp := by
        intro m hm t' ht'
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
        · rw [ite_eq_left rfl, add_zero]
          have hl : Real.exp (-(1e-8 * (1 + 1.1e-5))) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
          have hu' : (1 : ℝ) ≤ Real.exp (1e-8 * (1 + 1.1e-5)) := Real.one_le_exp_iff.2 (by norm_num)
          have : |T.pl.Theta 0 t'| / |T.pl.Theta 0 (T.pl.t 0)| = 1 := by
            unfold Tower.TowerData.Theta; simp only [ite_true]
            exact div_self (abs_ne_zero.2
                (by unfold Tower.BaseParams.Theta0; exact neg_ne_zero.2
                     (div_ne_zero hA0pos.ne' hN0pos.ne')))
          rw [this]; exact ⟨hl, hu'⟩
        · rw [ite_eq_right one_ne_zero]
          have hgauge : 0 ≤ T.pl.N 1 ^ (-(1 : ℝ)) * T.gaugeL Cg 1 := by
            change 0 ≤ T.pl.N 1 ^ (-(1 : ℝ)) * Real.log (T.pl.P 1).N ^ (Cg (T.pl.P 1).β)
            rw [← hN1]
            exact mul_nonneg (Real.rpow_nonneg hN1pos.le _) (Real.rpow_nonneg hlogN_nonneg _)
          have hl : Real.exp (-(1e-8 * (1 + 1.1e-5) + T.pl.N 1 ^ (-(1 : ℝ)) * T.gaugeL Cg 1)) ≤ 1 :=
            Real.exp_le_one_iff.2 (by linarith)
          have hu' : (1 : ℝ) ≤ Real.exp (1e-8 * (1 + 1.1e-5) +
              T.pl.N 1 ^ (-(1 : ℝ)) * T.gaugeL Cg 1) :=
            Real.one_le_exp_iff.2 (by positivity)
          have : t' = T.pl.t 1 := le_antisymm ht'.2 ht'.1
          subst this
          rw [div_self (abs_ne_zero.2 hΘ1)]; exact ⟨hl, hu'⟩
      Aflat_pos := fun m hm ↦ by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
        · rw [hAflat0]; exact hA0pos
        · exact hAflat1
      Theta_ne := fun m hm ↦ by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
        · unfold Tower.TowerData.Theta; simp only [ite_true]; unfold Tower.BaseParams.Theta0
          exact neg_ne_zero.2 (div_ne_zero hA0pos.ne' hN0pos.ne')
        · exact hΘ1
      S6_strain := by
        intro m hm hm1
        obtain rfl : m = 1 := le_antisymm hm1 hm
        have : ∑ k' ∈ Finset.Ico 1 1, T.pl.incrLambda 1 k' = 0 := by simp
        rw [this, mul_zero, add_zero]; linarith [hstrain]
      W3_stretch := fun m hm hm1 ↦ by grind
      stretch_mono := by
        intro m hm hm1 s hs u' hu'
        obtain rfl : m = 1 := le_antisymm hm1 hm
        have h1 : s = T.pl.t 1 := le_antisymm hs.2 hs.1
        have h2 : u' = T.pl.t 1 := le_antisymm hu'.2 (h1 ▸ hu'.1)
        rw [h1, h2]
        have : (1 : ℝ) ≤ Real.exp 1e-6 := Real.one_le_exp_iff.2 (by norm_num)
        exact le_mul_of_one_le_left (norm_nonneg _) this
      sched := by
        intro m hm hm1
        obtain rfl : m = 1 := le_antisymm hm1 hm
        refine ⟨?_, ?_⟩
        · rw [hsteer']; unfold Tower.TowerData.steerSched
              Schedule.steerR; rw [ite_eq_left (by norm_num)]
        · show (T.pl.P 1).aPrev = b.kapC * T.pl.Agrad (1 - 1) (T.pl.manStart 1)
          rw [hB.units1, show 1 - 1 = 0 from rfl, hAg0]
      ramp_end := by
        intro m hm hm1
        obtain rfl : m = 1 := le_antisymm hm1 hm
        rw [htIn, zero_add]; unfold Tower.TowerData.N; rw [ite_eq_left rfl]
        have h1 : (T.pl.base.N0)⁻¹ ≤ 2 / Real.sqrt 1e5 := by
          rw [inv_eq_one_div, div_le_div_iff₀ hN0pos hσpos]; linarith
        have h2 : 2 / Real.sqrt 1e5 ≤ T.pl.manStart 1 := by
          rw [hmsval]; exact div_le_div_of_nonneg_right hL' hσpos.le
        exact (h1.trans h2).trans hms.2.le
      lever_tilt := by
        intro m hm t' ht'
        obtain rfl : m = 0 := by omega
        have ht'' : t' ∈ Icc 0 (T.pl.t 1) := ⟨by rw [← ht0]; exact ht'.1, ht'.2⟩
        have hpi : |T.pl.ψ t'| < Real.pi := by
          have := hψbd t' ht''
          have h2 : 1.35 * T.pl.psi0 1 ≤ 1.35 * (1 / 100) := by gcongr
          linarith [Real.pi_gt_three]
        rw [htau t' hpi]
        refine ⟨fun h ↦ hwin t' ⟨ht''.1, h⟩, fun h ↦ ?_⟩
        obtain ⟨h1, h2⟩ := hexc t' ⟨h, ht'.2⟩; rw [abs_of_nonneg h1]; exact h2
      S9_sup := by
        intro t' ht'
        have h := hψbd t' ht'
        rw [Finset.Icc_self, Finset.sum_singleton]
        have hfrak0 : T.pl.frakA (1 - 1) = 1e5 := by
          rw [show 1 - 1 = 0 from rfl]; unfold Tower.TowerData.frakA; rw [hAflat0, hκA]
        have hst1 : T.pl.steerSched 1 = 0.45 / Real.sqrt 2 := by rfl
        rw [hfrak0, hst1, ← hψ₀']
        linarith
      S7_rho := fun i hi hi1 ↦ by obtain rfl : i = 1 := le_antisymm hi1 hi; linarith [hrho]
      S7_rho1 := by rw [hκA]; norm_num; linarith [hrho]
      S7_gap := fun i hi hi1 ↦ by omega
      S7_base := by rw [hκA]
      S7_sweep := ⟨hsweep, by linarith [hclock.2]⟩
      S7_gauge := fun n hn hn1 ↦ by omega
      S9_smooth := hrun.smooth
      S9_vel := fun t' ht' ↦ by rw [hderivW t' ht']; exact hvel t' ht'
      S9_half := hψhalf
      S9_rest := hB.rest
      abs_Om0_le := hL0
      lengths := fun j hj hj1 ↦ by omega
      dur1 := hdur
      man_dur := fun m hm hm1 ↦ by omega
      beta_dyadic := by
        intro i j hi hij hj
        obtain rfl : j = 1 := le_antisymm hj (hi.trans hij)
        obtain rfl : i = 1 := le_antisymm hij hi
        exact ⟨by rw [hβ]; norm_num, by rw [hβ], ⟨0, by simp⟩⟩
      S7_dtot := hdtot
      xc_zero := hnodes.1
      xc_smooth := hxc
      node_base := hnodes.2.1
      node_ins := by
        intro j hj hj2
        rcases Nat.le_succ_iff.1 hj2 with h | h
        · obtain rfl : j = 1 := le_antisymm h hj
          exact hnodes.2.2.1
        · subst h
          change T.node 2 (T.pl.t 1) = T.xc (T.pl.t 1)
          exact hnodes.2.2.2
      S9_slowPark := fun m hm1 hm ↦ by
        obtain rfl : m = 1 := le_antisymm hm hm1
        simpa using hslowPark }

/-- Agreement of runs is symmetric when the insertion times agree. -/
private theorem base_exists_cell_indep_aux_runsAgreeSymm {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T₁ T₂ : TowerData g κc Pr) (k : ℕ) (τ : ℝ)
    (htIn : ∀ m, m ≤ k + 1 → T₁.pl.tIn m = T₂.pl.tIn m) (h : Evolution.RunsAgreeUpTo T₁ T₂ k τ) :
      Evolution.RunsAgreeUpTo T₂ T₁ k τ := by
  obtain ⟨hpl, aG, aR⟩ := h
  refine ⟨Tower.RunsAgreeUpTo.symm_of_tIn (fun m hm ↦ (htIn m hm).symm) hpl, aG.symm, fun t ht ↦ ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := aR t ht
  exact ⟨c1.symm, c2.symm, c3.symm, fun j hj hle ↦ (c4 j hj (by rw [htIn j hj]; exact hle)).symm⟩

/-- Independence cell of the base run: base runs from prefixes that agree, both with the run facts
and small radius, agree up to the earlier of their end times before slow time `8/5`. -/
theorem base_exists_cell_indep (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (p : Tower.BaseParams) (Tref : TowerData g b.kapC Pr) (Λ₀ : ℝ)
    (hTref : Tref.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₀)
    (Bd : ℝ) (hBd : ∀ box : Evolution.Tower.PhaseBox, box.Valid → 1 / 4 ≤ box.Cfloor →
      ∀ pd : Evolution.Tower.PhaseData, pd.InBox box →
      ∀ u : ℝ, ∀ C ∈ Icc box.Cfloor box.Chi, |Evolution.Tower.dPsiC pd u C| ≤ Bd)
    (ρmax Nlo : ℝ)
    (hε : ∀ T : TowerData g b.kapC Pr, Nlo ≤ T.pl.N 1 → (T.pl.P 1).β = 1 / 80 →
      (T.pl.P 1).ell ≤ baseStepFrameEpsEll Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0)
    (hρmax : ρmax ≤ baseStepFrameRhoDen Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0 Bd hBd 1 zero_le_one
      le_rfl 1 zero_le_one le_rfl p rfl rfl)
    (hρR : 4 * ρmax ≤ g.R₀)
    (hnoX : ∀ (Λ₁ : ℝ) (T₀ : TowerData g b.kapC Pr),
      T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ →
      ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t μδ ρ κδ Kφ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t μδ ρ κδ Kφ →
      ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.ofSlow 0 sv ≤ t → 8 / 5 ≤ sv) :
    ∀ (Λ₁ : ℝ) (T₀ : TowerData g b.kapC Pr),
      T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ →
      T₀.AgreesUpTo Tref 0 → Evolution.RunsAgreeUpTo T₀ Tref 0 (T₀.pl.manStart 1) →
      (Tref.pl.P 1).steer = (T₀.pl.P 1).steer → (Tref.pl.P 1).aPrev = (T₀.pl.P 1).aPrev →
      Nlo ≤ T₀.pl.N 1 →
      ∀ (T₁ T₂ : TowerData g b.kapC Pr) (c₁ c₂ : ControlMember flatScheme) (t₁ t₂ μ₁ ρ₁
        κ₁ Kφ₁ μδ ρ κδ Kφ : ℝ),
      Tref.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T₁ c₁ t₁ μ₁ ρ₁ κ₁
        Kφ₁ → ρ₁ ≤ ρmax →
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T₂ c₂ t₂ μδ ρ κδ Kφ →
      ρ ≤ ρmax →
      min t₁ t₂ ≤ T₁.pl.ofSlow 0 (8 / 5) → min t₁ t₂ ≤ T₂.pl.ofSlow 0 (8 / 5) →
      Evolution.RunsAgreeUpTo T₁ T₂ 0 (min t₁ t₂) := by
  intro Λ₁ T₀ hT₀ hag0 hagM hst hap hNlo T₁ T₂ c₁ c₂ t₁ t₂ μ₁ ρ₁ κ₁ Kφ₁ μδ ρ κδ Kφ hF₁ hρ₁ hF₂
      hρ₂ hcap₁ hcap₂
  have hP₁ := hF₁.pre
  have hP₂ := hF₂.pre
  have ht0 : Tref.pl.t 0 = T₀.pl.t 0 := by rw [hT₀.t_zero, hTref.t_zero]
  have hmsR : Tref.pl.manStart 1 = T₀.pl.manStart 1 := by rw [hTref.manStart, hT₀.manStart]
  -- Both sides unfold to the same constant: closing this by `rfl` makes the kernel compare the two
  -- towers, which does not end when the bodies of Mathlib's definitions are visible.
  have hss : T₀.pl.steerSched (0 + 1) = Tref.pl.steerSched (0 + 1) := by
    unfold BoussinesqBlowup.Tower.TowerData.steerSched BoussinesqBlowup.Tower.Schedule.steerR
    simp
  have htInRT : ∀ m, m ≤ 0 + 1 → T₀.pl.tIn m = Tref.pl.tIn m := fun m hm ↦ by
    change T₀.pl.t (m - 1) = Tref.pl.t (m - 1); rw [show m - 1 = 0 by omega, ht0]
  have htIn21 : ∀ m, m ≤ 0 + 1 → T₂.pl.tIn m = T₁.pl.tIn m := fun m hm ↦ by
    change T₂.pl.t (m - 1) = T₁.pl.t (m - 1)
    rw [show m - 1 = 0 by omega, (hP₂.run.1.pl.times 0 le_rfl).1,
        (hP₁.run.1.pl.times 0 le_rfl).1, ht0]
  have hms0 : 0 < T₀.pl.manStart 1 := hT₀.manStart_pos
  have ht₂pos : 0 < t₂ := hms0.trans_le hP₂.manStart_le
  have hms₁ : T₀.pl.manStart 1 ≤ t₁ := by rw [← hmsR]; exact hP₁.manStart_le
  have ht₁pos : 0 < t₁ := hms0.trans_le hms₁
  have hℓ : (T₀.pl.P 1).ell ≤ baseStepFrameEpsEll Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0 :=
    hε T₀ hNlo hT₀.beta1
  have hprT : ∀ c : ControlMember flatScheme,
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₀ 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev (T₀.pl.manStart 1) := fun c ↦ by
        rw [hT₀.lam1]; exact hT₀.prefixRun c
  obtain ⟨ΓOf, -, -, hrle, hΓ⟩ :=
    (Classical.choose_spec ((Classical.choose_spec ((Classical.choose_spec
    (base_stepFacts_frame_ring Pr Cg b Kop hK χ₀ hχ η hη hηb p.N0 p.A0)).2 Bd hBd)).2 1 zero_le_one
      le_rfl 1 zero_le_one le_rfl p rfl rfl)).2
    T₀ hT₀.baseOK hT₀.base (fun t' ht' ↦ (hT₀.psi_zero t' ht').1)
      (by rw [hT₀.base]; exact hT₀.two_le) T₀.pl.base.A0_ge hT₀.beta1
    hprT (fun t' ht' ↦ ⟨(hT₀.frozen t' ht').2.2.2.1, (hT₀.frozen t' ht').2.1,
      (hT₀.frozen t' ht').1⟩) hT₀.xc_zero
    (by rw [hT₀.manStart]) (fun t' ht' s hs ↦ (hT₀.frozen t' ht').2.2.2.2 s hs) hT₀.rhat_free hℓ
  set Te : ℝ := max t₁ t₂ + 1 with hTe
  have hr1 : (ΓOf Te).r ≤ 1 := hrle Te
  have hC₂ : Evolution.StepFactsCore Kop χ₀ hχ T₀ T₂ b 0 (T₀.pl.P 1) c₂ t₂ (ΓOf Te) :=
    (hΓ c₂ T₂ t₂ Te ρ (T₀.pl.P 1).Λ (hρ₂.trans hρmax) (by linarith) hP₂.manStart_le hP₂.run
      hP₂.baseOK hP₂.regular hP₂.agree
      hF₂.drive hF₂.crossMargin hF₂.slowLand (fun s hs ↦ (hF₂.level s hs).trans (by norm_num))
      (fun s hs ↦ ⟨(hP₂.conf s hs).2.2.2.1, (hP₂.conf s hs).2.2.2.2.1⟩)
        (hP₂.muRows t₂ ⟨ht₂pos, le_rfl⟩).1 hP₂.mu_cont
      (fun s hs ↦ ⟨(hP₂.conf s hs).2.1, (hP₂.node0 s hs).1,
        (hP₂.node0 s hs).2.trans hP₂.le_one.2.2⟩)
      (by rw [hTe]; linarith [le_max_right t₁ t₂])).2 rfl
  have hrun₁ : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T₁ 0 c₁ (1 / 80)
      (Tref.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ := by
    rw [← hap]
    exact base_preCoupling_indep_ring_aux_runTransfer _ Kop T₀ Tref T₁ 0 c₁ _ _ _ _ hag0 hss hP₁.run
  have hag₁ : Evolution.RunsAgreeUpTo T₀ T₁ 0 (T₀.pl.manStart 1) :=
    base_preCoupling_indep_ring_aux_runsAgreeTrans T₀ Tref T₁ 0 _ htInRT hagM
      (by rw [← hmsR]; exact hP₁.agree)
  have hdr₁ : Tower.BaseDrive T₀.pl T₁.pl t₁ :=
    base_preCoupling_indep_ring_aux_baseDriveTransfer T₀.pl Tref.pl T₁.pl t₁ ht0 hF₁.drive
  have hFr₁ : Evolution.StepFactsFrame Kop χ₀ hχ T₀ T₁ b 0 (T₀.pl.P 1) c₁ t₁ (ΓOf Te) :=
    (hΓ c₁ T₁ t₁ Te ρ₁ (Tref.pl.P 1).Λ (hρ₁.trans hρmax) (by linarith) hms₁ hrun₁ hP₁.baseOK
      hP₁.regular hag₁
      hdr₁ hF₁.crossMargin hF₁.slowLand (fun s hs ↦ (hF₁.level s hs).trans (by norm_num))
      (fun s hs ↦ ⟨(hP₁.conf s hs).2.2.2.1, (hP₁.conf s hs).2.2.2.2.1⟩)
        (hP₁.muRows t₁ ⟨ht₁pos, le_rfl⟩).1 hP₁.mu_cont
      (fun s hs ↦ ⟨(hP₁.conf s hs).2.1, (hP₁.node0 s hs).1,
        (hP₁.node0 s hs).2.trans hP₁.le_one.2.2⟩)
      (by rw [hTe]; linarith [le_max_left t₁ t₂])).1
  have hX₂ := hnoX Λ₁ T₀ hT₀ T₂ c₂ t₂ μδ ρ κδ Kφ hF₂
  have h := base_preCoupling_indep_ring Cg Kop hK χ₀ hχ η b hηb T₀ Tref p Λ₁ Λ₀ hT₀ hTref hag0
      hst.symm hap.symm (ΓOf Te)
    T₂ T₁ c₂ c₁ t₂ t₁ hP₂.run hP₂.baseOK hC₂ hP₁.run hP₁.baseOK hFr₁ hX₂
      (by rw [min_comm]; exact hcap₂) (by rw [min_comm]; exact hcap₁)
  rw [min_comm] at h
  exact base_exists_cell_indep_aux_runsAgreeSymm T₂ T₁ 0 _ htIn21 h

end EulerBlowup.Ring.Tower
