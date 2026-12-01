/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Kit.Bootstrap
import BoussinesqBlowup.StageStep.ControlSmooth
import BoussinesqBlowup.StageStep.NextStage.ChildGauge.GaugeScalars
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.CovectorRates
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.NextStage.Drive.WindowEstimates

/-!
# The drive of the ring stage

`chainR_drive` proves the drive `StageDrive` of the stage from the facts of the free window
(`chainR_drive_window`): the window is short, the wave vectors of the parent and the child stay
transverse and the parent wave vector stays nearly constant. On the way it bounds the strain of the
child (`stage_strain_boundR`) and the integrated conjugated shear of the parent
(`stage_conjOmega_int_ring`), shows that after the manoeuvre start the tilt of layer `k` is the
steering excursion (`lever_tilt_eq_excursionR`), and that after parking the steering follows the
hold law (`holdR_is_window_law`). The free-window estimates and the facts `DressedManoeuvreRing`
are in `EulerBlowup.StageStep.NextStage.Drive.WindowEstimates`.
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

/-- The free window of the ring stage. Up to `min ts (manStart (k + 1))` the window lasts at most
`0.96 / sigmaFlat (k - 1)`, the child and parent wave vectors stay transverse
(`⟨perp xiN (k + 1), xiN k⟩ > 0`), and the height of the parent wave vector changes by a factor in
`[exp (-1.4·10⁻⁵), exp 0.00634]`. -/
theorem chainR_drive_window
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hjets : ∀ u ∈ Ico (T.pl.t k) ts, StageJets Cε T' k u)
    (hcar : ∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hcond : Tower.StageCond T.pl T'.pl k ts)
    (δE : ℝ) (hδE : 0 ≤ δE ∧ δE ≤ 1e-8 * T.pl.sigmaFlat (k - 1))
    (hEsep : ∀ u ∈ Ioo (T.pl.t k) ts, ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u -
      fderiv ℝ (T'.pl.uL k u) 0‖ ≤ δE)
    (hEk : ∀ u ∈ Ioo (T.pl.t k) ts, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ δE)
    (hτk0 : ∀ u ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0)
    (hΩk0 : ∀ u ∈ Ico (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0)
    (htr : ∀ u ∈ Ioo (T.pl.t k) ts, |Tower.tr2 ((T'.nbg k u).D u)| ≤ δE ∧
      |Tower.tr2 ((T'.nbg (k + 1) u).D u)| ≤ δE) :
    min ts (T'.pl.manStart (k + 1)) - T.pl.t k ≤ 0.96 / T.pl.sigmaFlat (k - 1) ∧
      (∀ u ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), 0 <
        inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u)) ∧
      (∀ u ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))),
        -1.4e-5 ≤ Real.log (T'.pl.xiN k u 1 / T'.pl.xiN k (T.pl.t k) 1) ∧
        Real.log (T'.pl.xiN k u 1 / T'.pl.xiN k (T.pl.t k) 1) ≤ 0.00634) := by
  obtain ⟨hκ, hk, _, ht0D, htks, htst, htInk1, htInk, htkm1, hlay, _, _, _, hσpos, _, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hrun' := hrun
  obtain ⟨hag, -, -, -, -, -, -, -, -, -, _, -, -, -, -, -, -, -, -, -⟩ := hrun'
  have hσeq : T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1) := (hlay (k - 1) (by omega)).2.2.2.1
  have hσT : 0 < T.pl.sigmaFlat (k - 1) := by rw [← hσeq]; exact hσpos
  set S := min ts (T'.pl.manStart (k + 1))
  have hSge : T.pl.t k ≤ S := le_min htks ht0D.le
  have hSts : S ≤ ts := min_le_left _ _
  have hSt1 : S ≤ t₁ := hSts.trans htst
  have hSC : ∀ u ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k u := by
    intro u hu
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]; exact hcond
    · exact (hcar u ⟨hu.1, h⟩).1.1
  have hSJ : ∀ u ∈ Ico (T.pl.t k) ts, StageJets Cε T' k u := hjets
  have hfacts := fun u (hu : u ∈ Icc (T.pl.t k) S) ↦
    chainR_drive_window_aux_facts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
      u hu (hSC u ⟨hu.1, hu.2.trans hSts⟩) (hτk0 u hu)
  obtain ⟨hvert0, hy0, -, -, -, -, -, _, -⟩ := hfacts (T.pl.t k) ⟨le_rfl, hSge⟩
  have hξ00 : T'.pl.xiN (k + 1) (T.pl.t k) 0 = 1 :=
    chainR_drive_window_aux_entry K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts hvert0 hy0
  have hlevel : ∀ u ∈ Icc (T.pl.t k) S, 0 < T'.pl.xiN (k + 1) u 0 →
      0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) := by
    intro u hu hpos
    obtain ⟨hvert, hy, -⟩ := hfacts u hu
    rw [hvert, inner_smul_right,
        (Tower.WindowKit.child_sweep_band_aux_frame (T'.pl.xiN (k + 1) u)).1]
    exact mul_pos hy hpos
  rcases eq_or_lt_of_le htks with hEq | htklt
  · have hS0 : S = T.pl.t k := le_antisymm (hSts.trans hEq.symm.le) hSge
    refine ⟨?_, ?_, ?_⟩
    · rw [hS0, sub_self]; positivity
    · intro u hu
      rw [hS0] at hu
      have hu' : u = T.pl.t k := le_antisymm hu.2 hu.1
      have h := hlevel (T.pl.t k) ⟨le_rfl, hSge⟩ (by rw [hξ00]; exact one_pos)
      rwa [hu']
    · intro u hu
      rw [hS0] at hu
      rw [le_antisymm hu.2 hu.1, div_self hy0.ne', Real.log_one]; norm_num
  have hψk : 0 < T'.pl.psi0 k ∧ T'.pl.psi0 k ≤ 0.01 := by
    have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
      stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k hag hD.state
    have h := (schedule_sizes_ring _ T' Cn k hS').1 k hk le_rfl
    exact ⟨h.1, h.2.1.trans (by norm_num)⟩
  have htIn1_lt : T'.pl.tIn (k + 1) < t₁ := by rw [htInk1]; exact htklt.trans_le htst
  have hξd := chainR_drive_window_aux_xi K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁ hrun hreg
      (k + 1) (by omega) le_rfl htIn1_lt
  rw [htInk1] at hξd
  have hξc : ContinuousOn (T'.pl.xiN (k + 1)) (Icc (T.pl.t k) S) :=
    fun t ht ↦ ((hξd t ⟨ht.1, ht.2.trans hSt1⟩).continuousWithinAt).mono
      (Icc_subset_Icc le_rfl hSt1)
  have htInk_lt : T'.pl.tIn k < t₁ := by rw [htInk]; exact htkm1.trans_le (htks.trans htst)
  have hηd := chainR_drive_window_aux_xi K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁ hrun hreg
      k hk (by omega) htInk_lt
  rw [htInk] at hηd
  have hyc : ContinuousOn (fun s ↦ T'.pl.xiN k s 1) (Icc (T.pl.t k) S) := by
    have h : ContinuousOn (T'.pl.xiN k) (Icc (T.pl.t k) S) :=
      fun t ht ↦ ((hηd t ⟨htkm1.le.trans ht.1, ht.2.trans hSt1⟩).continuousWithinAt).mono
        (Icc_subset_Icc htkm1.le hSt1)
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous).comp_continuousOn h
  have hint : ∀ τ ∈ Icc (T.pl.t k) S, (∀ t ∈ Icc (T.pl.t k) τ, 0 < T'.pl.xiN (k + 1) t 0) →
      (∀ t ∈ Icc (T.pl.t k) τ, -1 ≤ T'.pl.childZ k t ∧ T'.pl.childZ k t ≤ 1 ∧
        2.0987 * T'.pl.sigmaFlat (k - 1) * (t - T.pl.t k) ≤ T'.pl.childZ k t + 1) ∧
      |Real.log ((T'.pl.xiN (k + 1) τ 0 * T'.pl.xiN k τ 1) /
          (T'.pl.xiN (k + 1) (T.pl.t k) 0 * T'.pl.xiN k (T.pl.t k) 1))| ≤ 1.4e-5 ∧
      (-(1.4e-5 : ℝ) ≤ Real.log (T'.pl.xiN k τ 1 / T'.pl.xiN k (T.pl.t k) 1) ∧
        Real.log (T'.pl.xiN k τ 1 / T'.pl.xiN k (T.pl.t k) 1) ≤ 0.00634) := fun τ hτ hpos ↦
    chainR_drive_window_aux_interval K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
          aPrevNext c T' t₁ ts hD hrun hreg hts
      htklt hψk δE hδE hEsep hEk hSC hSJ hτk0 hΩk0 htr τ hτ hpos
  have hξc0 : ContinuousOn (fun t ↦ T'.pl.xiN (k + 1) t 0) (Icc (T.pl.t k) S) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous).comp_continuousOn hξc
  have hposAll : ∀ t ∈ Icc (T.pl.t k) S, 0 < T'.pl.xiN (k + 1) t 0 :=
    Kit.pos_on_Icc_of_abs_log_le hξc0 hyc (by rw [hξ00]; exact one_pos)
      (fun t ht ↦ (hfacts t ht).2.1) (fun τ hτ hpos ↦ (hint τ hτ hpos).2.1)
  obtain ⟨hzS, -, -⟩ := hint S ⟨hSge, le_rfl⟩ hposAll
  refine ⟨?_, fun u hu ↦ hlevel u hu (hposAll u hu), fun u hu ↦
      (hint u hu (fun t ht ↦ hposAll t ⟨ht.1, ht.2.trans hu.2⟩)).2.2⟩
  obtain ⟨-, hz2, hdur⟩ := hzS S ⟨hSge, le_rfl⟩
  have h1 : T'.pl.sigmaFlat (k - 1) * (S - T.pl.t k) ≤ 0.953 := by linarith
  rw [hσeq] at h1
  change S - T.pl.t k ≤ 0.96 / T.pl.sigmaFlat (k - 1)
  rw [le_div_iff₀ hσT]; linarith

/-- The rates `Omega m` of the layers `m ≤ k` are continuous on the step window. -/
theorem stage_strain_boundR_aux_cont (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (ht0 : 0 ≤ T.pl.t k) (htin : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k) :
    ∀ m, m ≤ k → ContinuousOn (T'.pl.Omega m) (Icc (T.pl.t k) t₁) := by
  obtain ⟨_, -, -, hkt₁, -, -, -, -, -, -, -, -, hsmooth, -, hkc, -⟩ := id hrun
  exact Tower.Omega_continuousOn_of_run T.pl T'.pl k t₁ ht0 htin hkt₁ hsmooth fun m hm1 hm ↦
      (hkc m hm1 hm).2.1

/-- The strain of the parent over the step is at most `2.3`, and at most `2.04` if the step ends
before the manoeuvre start. -/
private theorem stage_strain_boundR_aux_older
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (hwin : min ts (T'.pl.manStart (k + 1)) - T.pl.t k ≤ 0.96 / T.pl.sigmaFlat (k - 1))
    (hsweep : ∫ t' in (T.pl.t k)..(min ts (T'.pl.manStart (k + 1))),
      |T'.pl.Omega (k - 1) t'| ≤ 2.03)
    (hrho : T'.pl.manStart (k + 1) ≤ ts → T'.pl.sigmaFlat (k - 1) ≤
      0.02 * (T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1))) :
    T'.pl.strain k (T.pl.t k) ts ≤ 2.3 ∧
    (ts ≤ T'.pl.manStart (k + 1) → T'.pl.strain k (T.pl.t k) ts ≤ 2.04) := by
  obtain ⟨hκ, hk, _, ht0D, htks, htst, _, _, _, hlay, hsum, -, _, hσpos, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hSR := hD.state.1
  have hti : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hj ↦ by
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hSR.t_mono (show i ∈ {i | i ≤ k} by change i ≤ k; omega)
          (show j ∈ {i | i ≤ k} from hj) h).le
  have ht0 : 0 ≤ T.pl.t k := by rw [← hSR.t_zero]; exact hti 0 k (Nat.zero_le k) le_rfl
  have htin : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    change T'.pl.t (m - 1) ≤ T.pl.t k; rw [(hlay (m - 1) (by omega)).2.2.1]; exact hti (m - 1) k
        (by omega) le_rfl
  have hcont := stage_strain_boundR_aux_cont K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T'
      t₁ hrun ht0 htin
  have ht' : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i := fun i hi ↦ (hlay i hi).2.2.1
  have hAf : ∀ i, i ≤ k → 0 < T'.pl.Aflat i := fun i hi ↦ (hlay i hi).1
  have hΩ : ∀ u ∈ Icc (T.pl.t k) ts, ∀ i, i < k → |T'.pl.Omega i u| ≤ 2.63 * T'.pl.sigmaFlat i := by
    intro u hu i hi
    obtain ⟨hSC, -, -⟩ := hrec u hu
    have ht'le : ∀ i, i ≤ k → T'.pl.t i ≤ u := fun i hi ↦ by
      rw [ht' i hi]; exact (hti i k hi le_rfl).trans hu.1
    have htIn'le : ∀ i, i ≤ k + 1 → ∀ v, T.pl.t (i - 1) ≤ v → T'.pl.tIn i ≤ v := fun i hi v hv ↦ by
      change T'.pl.t (i - 1) ≤ v; rw [ht' (i - 1) (by omega)]; exact hv
    have hgradw : ∀ v, T.pl.t i ≤ v → v ≤ u →
        Real.exp (-(1e-6 : ℝ)) ≤ T'.pl.Agrad i v / T'.pl.Aflat i ∧ T'.pl.Agrad i v / T'.pl.Aflat i ≤
          Real.exp 0.123 := by
      intro v hv hvu
      have hmem : v ∈ Icc (T'.pl.tIn i) u :=
        ⟨htIn'le i (by omega) v ((hti (i - 1) i (by omega) (by omega)).trans hv), hvu⟩
      have hg : T'.pl.t i ≤ v := by rw [ht' i hi.le]; exact hv
      rcases Nat.lt_or_ge (i + 1) k with hi2 | hi1
      · exact (hSC.1 i hi2).grad v hmem hg
      · exact (hSC.2.1 i (by omega)).grad v hmem hg
    have hAfi := hAf i hi.le
    obtain ⟨hg1, hg2⟩ :=
      hgradw (T'.pl.t (i + 1))
          (by rw [ht' (i + 1) (by omega)]; exact hti i (i + 1) (by omega) (by omega))
      (ht'le (i + 1) (by omega))
    rw [div_le_iff₀ hAfi] at hg2
    rw [le_div_iff₀ hAfi] at hg1
    have hσS2 : T'.pl.sigmaS2 i ≤ Real.exp 0.0615 * T'.pl.sigmaFlat i := by
      unfold Tower.TowerData.sigmaS2 Tower.TowerData.sigmaFlat
      have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg2 hκ.le)
      rw [show κc * (Real.exp 0.123 * T'.pl.Aflat i) =
          Real.exp 0.123 * (κc * T'.pl.Aflat i) by ring,
        Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul,
        show (0.123 : ℝ) * (1 / 2) = 0.0615 by norm_num] at h
      exact h
    have hσS2pos : 0 < T'.pl.sigmaS2 i := by
      unfold Tower.TowerData.sigmaS2
      exact Real.sqrt_pos.2 (mul_pos hκ (lt_of_lt_of_le (by positivity) hg1))
    have hcl : T'.pl.clock i u ∈ Icc (2.12 : ℝ) 2.467 := by
      have hmem : u ∈ Icc (T'.pl.tIn i) u :=
        ⟨htIn'le i (by omega) u ((hti (i - 1) k (by omega) le_rfl).trans hu.1), le_rfl⟩
      rcases Nat.lt_or_ge (i + 1) k with hi2 | hi1
      · exact (hSC.1 i hi2).clock u hmem (ht'le (i + 1) (by omega))
      · exact (hSC.2.1 i (by omega)).clock u hmem (ht'le (i + 1) (by omega))
    have heq : T'.pl.Omega i u = T'.pl.clock i u * T'.pl.sigmaS2 i := by
      unfold Tower.TowerData.clock; rw [div_mul_cancel₀ _ hσS2pos.ne']
    have he615 : Real.exp 0.0615 ≤ 1.0656 := (Tower.chain_drive_man_budget_aux_expnum).2.2.2.1
    have hσf : 0 ≤ T'.pl.sigmaFlat i := Real.sqrt_nonneg _
    rw [heq, abs_mul, abs_of_pos hσS2pos, abs_of_nonneg (by linarith [hcl.1])]
    calc T'.pl.clock i u * T'.pl.sigmaS2 i ≤ 2.467 * (Real.exp 0.0615 * T'.pl.sigmaFlat i) :=
          mul_le_mul hcl.2 hσS2 hσS2pos.le (by norm_num)
      _ ≤ 2.63 * T'.pl.sigmaFlat i := by nlinarith
  set σ : ℝ := T'.pl.sigmaFlat (k - 1) with hσdef
  set m : ℝ := min ts (T'.pl.manStart (k + 1))
  have hkm : T.pl.t k ≤ m := le_min htks ht0D.le
  have hmts : m ≤ ts := min_le_left _ _
  have hdeep : ∀ u ∈ Icc (T.pl.t k) ts, (∑ i ∈ Finset.range (k - 1), |T'.pl.Omega i u|) ≤
      2.63 * (1.1e-5 * σ) := by
    intro u hu
    calc (∑ i ∈ Finset.range (k - 1), |T'.pl.Omega i u|) ≤ ∑ i ∈ Finset.range (k - 1),
          2.63 * T'.pl.sigmaFlat i :=
          Finset.sum_le_sum fun i hi ↦ hΩ u hu i (by have := Finset.mem_range.1 hi; omega)
      _ = 2.63 * ∑ i ∈ Finset.range (k - 1), T'.pl.sigmaFlat i := by rw [Finset.mul_sum]
      _ ≤ 2.63 * (1.1e-5 * σ) := mul_le_mul_of_nonneg_left hsum (by norm_num)
  have hsplit : ∀ u, (∑ i ∈ Finset.range k, |T'.pl.Omega i u|) =
      |T'.pl.Omega (k - 1) u| + ∑ i ∈ Finset.range (k - 1), |T'.pl.Omega i u| := by
    intro u
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hk1, Finset.sum_range_succ, Nat.add_sub_cancel, add_comm]
  have hall : ∀ u ∈ Icc (T.pl.t k) ts, (∑ i ∈ Finset.range k, |T'.pl.Omega i u|) ≤
      2.63 * (1 + 1.1e-5) * σ := by
    intro u hu
    rw [hsplit u]
    have h1 := hΩ u hu (k - 1) (by omega)
    have h2 := hdeep u hu
    linarith
  have hcI : ∀ i, i < k → ContinuousOn (fun τ ↦ |T'.pl.Omega i τ|) (Icc (T.pl.t k) ts) := fun i hi ↦
    continuous_abs.comp_continuousOn ((hcont i hi.le).mono (Icc_subset_Icc le_rfl htst))
  have hFc : ContinuousOn (fun τ ↦ ∑ i ∈ Finset.range k, |T'.pl.Omega i τ|) (Icc (T.pl.t k) ts) :=
    continuousOn_finsetSum (Finset.range k) (fun i hi ↦ hcI i (Finset.mem_range.mp hi))
  have hGc : ContinuousOn (fun τ ↦ ∑ i ∈ Finset.range (k - 1), |T'.pl.Omega i τ|)
      (Icc (T.pl.t k) ts) :=
    continuousOn_finsetSum (Finset.range (k - 1)) (fun i hi ↦
      hcI i (by have := Finset.mem_range.mp hi; omega))
  have hPc : ContinuousOn (fun τ ↦ |T'.pl.Omega (k - 1) τ|) (Icc (T.pl.t k) ts) :=
    hcI (k - 1) (by omega)
  have hF1 : IntervalIntegrable (fun τ ↦ ∑ i ∈ Finset.range k, |T'.pl.Omega i τ|) volume
      (T.pl.t k) m :=
    (hFc.mono (Icc_subset_Icc le_rfl hmts)).intervalIntegrable_of_Icc hkm
  have hF2 : IntervalIntegrable (fun τ ↦ ∑ i ∈ Finset.range k, |T'.pl.Omega i τ|) volume m ts :=
    (hFc.mono (Icc_subset_Icc hkm le_rfl)).intervalIntegrable_of_Icc hmts
  have hG1 : IntervalIntegrable (fun τ ↦ ∑ i ∈ Finset.range (k - 1), |T'.pl.Omega i τ|) volume
      (T.pl.t k) m :=
    (hGc.mono (Icc_subset_Icc le_rfl hmts)).intervalIntegrable_of_Icc hkm
  have hP1 : IntervalIntegrable (fun τ ↦ |T'.pl.Omega (k - 1) τ|) volume (T.pl.t k) m :=
    (hPc.mono (Icc_subset_Icc le_rfl hmts)).intervalIntegrable_of_Icc hkm
  have hwin' : m - T.pl.t k ≤ 0.96 / σ := by
    rw [hσdef, (hlay (k - 1) (by omega)).2.2.2.1]; exact hwin
  have hwinσ : (m - T.pl.t k) * σ ≤ 0.96 := by
    have := mul_le_mul_of_nonneg_right hwin' hσpos.le
    rwa [div_mul_cancel₀ _ hσpos.ne'] at this
  have hI1 : (∫ τ in (T.pl.t k)..m, ∑ i ∈ Finset.range k, |T'.pl.Omega i τ|) ≤
      2.03 + 2.63 * 1.1e-5 * 0.96 := by
    have heq : (∫ τ in (T.pl.t k)..m, ∑ i ∈ Finset.range k, |T'.pl.Omega i τ|) =
        (∫ τ in (T.pl.t k)..m, |T'.pl.Omega (k - 1) τ|) + ∫ τ in (T.pl.t k)..m,
          ∑ i ∈ Finset.range (k - 1), |T'.pl.Omega i τ| := by
      cas
    rw [heq]
    have hG : (∫ τ in (T.pl.t k)..m, ∑ i ∈ Finset.range (k - 1), |T'.pl.Omega i τ|) ≤
        2.63 * 1.1e-5 * 0.96 := by
      calc (∫ τ in (T.pl.t k)..m, ∑ i ∈ Finset.range (k - 1), |T'.pl.Omega i τ|) ≤
            ∫ _ in (T.pl.t k)..m, 2.63 * (1.1e-5 * σ) :=
            intervalIntegral.integral_mono_on hkm hG1 intervalIntegrable_const
              (fun u hu ↦ hdeep u ⟨hu.1, hu.2.trans hmts⟩)
        _ = (m - T.pl.t k) * (2.63 * (1.1e-5 * σ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = 2.63 * 1.1e-5 * ((m - T.pl.t k) * σ) := by ring
        _ ≤ 2.63 * 1.1e-5 * 0.96 := mul_le_mul_of_nonneg_left hwinσ (by norm_num)
    linarith [hsweep]
  have hσdur : σ * (ts - m) ≤ 0.076 := by
    rcases le_or_gt ts (T'.pl.manStart (k + 1)) with hle | hlt
    · have : m = ts := min_eq_left hle
      rw [this, sub_self, mul_zero]; norm_num
    · have hms := hlt.le
      have hm' : m = T'.pl.manStart (k + 1) := min_eq_right hms
      have hel := helapsed hms
      have hρ := hrho hms
      have hd0 : 0 ≤ ts - T'.pl.manStart (k + 1) := by linarith
      rw [hm']
      calc σ * (ts - T'.pl.manStart (k + 1)) ≤ 0.02 * (T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1)) *
            (ts - T'.pl.manStart (k + 1)) :=
            mul_le_mul_of_nonneg_right hρ hd0
        _ = 0.02 * ((ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k)) := by
          ring
        _ ≤ 0.02 * 3.8 := mul_le_mul_of_nonneg_left hel (by norm_num)
        _ = 0.076 := by norm_num
  have hI2 : (∫ τ in m..ts, ∑ i ∈ Finset.range k, |T'.pl.Omega i τ|) ≤
      2.63 * (1 + 1.1e-5) * (σ * (ts - m)) := by
    calc (∫ τ in m..ts, ∑ i ∈ Finset.range k, |T'.pl.Omega i τ|) ≤ ∫ _ in m..ts,
          2.63 * (1 + 1.1e-5) * σ :=
          intervalIntegral.integral_mono_on hmts hF2 intervalIntegrable_const (fun u hu ↦
            hall u ⟨hkm.trans hu.1, hu.2⟩)
      _ = (ts - m) * (2.63 * (1 + 1.1e-5) * σ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = 2.63 * (1 + 1.1e-5) * (σ * (ts - m)) := by ring
  have htot : T'.pl.strain k (T.pl.t k) ts =
      (∫ τ in (T.pl.t k)..m, ∑ i ∈ Finset.range k, |T'.pl.Omega i τ|) +
      ∫ τ in m..ts, ∑ i ∈ Finset.range k, |T'.pl.Omega i τ| := by
    change (∫ τ in (T.pl.t k)..ts, ∑ i ∈ Finset.range k, |T'.pl.Omega i τ|) = _
    rw [intervalIntegral.integral_add_adjacent_intervals hF1 hF2]
  refine ⟨?_, fun hle ↦ ?_⟩
  · have h2 : (∫ τ in m..ts, ∑ i ∈ Finset.range k, |T'.pl.Omega i τ|) ≤
        2.63 * (1 + 1.1e-5) * 0.076 :=
      hI2.trans (mul_le_mul_of_nonneg_left hσdur (by norm_num))
    have : (2.03 + 2.63 * 1.1e-5 * 0.96) + 2.63 * (1 + 1.1e-5) * 0.076 ≤ (2.3 : ℝ) := by norm_num
    linarith
  · have hm0 : m = ts := min_eq_left hle
    have h2 : (∫ τ in m..ts, ∑ i ∈ Finset.range k, |T'.pl.Omega i τ|) ≤ 0 := by cas
    have : (2.03 + 2.63 * 1.1e-5 * 0.96) ≤ (2.04 : ℝ) := by norm_num
    linarith

/-- The integral of `|Omega k|` from `tk` to `ts` is at most `(C + 0.009) / psi0 (k + 1)` when the
child coordinate ends below `C`. -/
theorem integral_abs_Omega_le_of_childC_le (T' : TowerData g κc Pr) (tk ts : ℝ) (htks : tk ≤ ts)
    (htkms : tk ≤ T'.pl.manStart (k + 1))
    (hκ : 0 < κc) (hψ0 : 0 < T'.pl.psi0 (k + 1))
    (hΩc : ContinuousOn (T'.pl.Omega k) (Icc tk ts)) (hΩ0 : ∀ u ∈ Icc tk ts, 0 ≤ T'.pl.Omega k u)
    (hwin0 : ∀ u ∈ Icc tk (min ts (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0)
    (hAms : T'.pl.manStart (k + 1) ≤ ts → 0 < T'.pl.Agrad k (T'.pl.manStart (k + 1)) ∧
      Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ≤ Real.exp 0.0032 * T'.pl.sigmaFlat k)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hCc : T'.pl.manStart (k + 1) ≤ ts →
      ContinuousOn (T'.pl.childC k) (Icc (T'.pl.manStart (k + 1)) ts))
    (hC7 : T'.pl.manStart (k + 1) ≤ ts → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
      |T'.pl.childC k u| ≤ 7)
    (hCms : T'.pl.manStart (k + 1) ≤ ts → 0 ≤ T'.pl.childC k (T'.pl.manStart (k + 1)))
    (C : ℝ) (hC : 0 ≤ C) (hCts : T'.pl.manStart (k + 1) ≤ ts → T'.pl.childC k ts ≤ C)
    (hid : T'.pl.manStart (k + 1) ≤ ts → T'.pl.Omega k (T'.pl.manStart (k + 1)) = 0 ∧
      ∃ Λf ηf : ℝ → ℝ, ContDiffOn ℝ 1 Λf (Icc (T'.pl.manStart (k + 1)) ts) ∧
      ContDiffOn ℝ 1 ηf (Icc (T'.pl.manStart (k + 1)) ts) ∧
      (∀ u ∈ Ioo (T'.pl.manStart (k + 1)) ts, DifferentiableAt ℝ (T'.pl.childC k) u ∧
        deriv (T'.pl.childC k) u / T'.pl.varpiS k -
            (T'.pl.Omega k u - T'.pl.Omega k (T'.pl.manStart (k + 1))) /
              Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) =
          Λf u * T'.pl.childC k u + ηf u) ∧
      (∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
        (k = 1 → |Λf u| ≤ 3.2e-4 ∧ |ηf u| ≤ 1e-10) ∧ (2 ≤ k → |Λf u| ≤ 4e-12 ∧ |ηf u| ≤ 1e-10)))
    (hk : 1 ≤ k) :
    ∫ τ in tk..ts, |T'.pl.Omega k τ| ≤ (C + 0.009) / T'.pl.psi0 (k + 1) := by
  set ms := T'.pl.manStart (k + 1)
  have hgoalpos : 0 < (C + 0.009) / T'.pl.psi0 (k + 1) := div_pos (by linarith) hψ0
  have habsc : ContinuousOn (fun τ ↦ |T'.pl.Omega k τ|) (Icc tk ts) :=
    continuous_abs.comp_continuousOn hΩc
  set m := min ts ms
  have hkm : tk ≤ m := le_min htks htkms
  have hmts : m ≤ ts := min_le_left _ _
  have hI1 : (∫ τ in tk..m, |T'.pl.Omega k τ|) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun u hu ↦ by
      rw [uIcc_of_le hkm] at hu
      change |T'.pl.Omega k u| = 0
      rw [hwin0 u hu, abs_zero])]
    exact intervalIntegral.integral_zero
  have hF1 : IntervalIntegrable (fun τ ↦ |T'.pl.Omega k τ|) volume tk m :=
    (habsc.mono (Icc_subset_Icc le_rfl hmts)).intervalIntegrable_of_Icc hkm
  have hF2 : IntervalIntegrable (fun τ ↦ |T'.pl.Omega k τ|) volume m ts :=
    (habsc.mono (Icc_subset_Icc hkm le_rfl)).intervalIntegrable_of_Icc hmts
  rw [← intervalIntegral.integral_add_adjacent_intervals hF1 hF2, hI1, zero_add]
  by_cases hms : ms ≤ ts
  swap
  · push Not at hms
    have : m = ts := min_eq_left hms.le
    rw [this, intervalIntegral.integral_same]; exact hgoalpos.le
  have hm : m = ms := min_eq_right hms
  rw [hm]
  obtain ⟨hApos, hσm_le⟩ := hAms hms
  obtain ⟨hΩms, Λf, ηf, hΛcd, hηcd, hidu, hbox⟩ := hid hms
  set σm := Real.sqrt (κc * T'.pl.Agrad k ms)
  have hσm_pos : 0 < σm := Real.sqrt_pos.2 (mul_pos hκ hApos)
  have hϖ : T'.pl.varpiS k = T'.pl.psi0 (k + 1) * σm := rfl
  have hϖpos : 0 < T'.pl.varpiS k := by rw [hϖ]; exact mul_pos hψ0 hσm_pos
  have hLf : ∀ u ∈ Icc ms ts, |Λf u| ≤ 3.2e-4 ∧ |ηf u| ≤ 1e-10 := by
    intro u hu
    by_cases hk1 : k = 1
    · exact (hbox u hu).1 hk1
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨hΛ, hη⟩ := (hbox u hu).2 hk2
      exact ⟨hΛ.trans (by norm_num), hη⟩
  set f' : ℝ → ℝ := fun u ↦
      T'.pl.varpiS k * ((T'.pl.Omega k u - T'.pl.Omega k ms) / σm + Λf u * T'.pl.childC k u + ηf u)
  have hCc' := hCc hms
  have hf'c : ContinuousOn f' (Icc ms ts) := by
    have hΩ' : ContinuousOn (T'.pl.Omega k) (Icc ms ts) := hΩc.mono (Icc_subset_Icc htkms le_rfl)
    have h1 : ContinuousOn (fun u ↦ (T'.pl.Omega k u - T'.pl.Omega k ms) / σm) (Icc ms ts) :=
      (hΩ'.sub continuousOn_const).div_const _
    exact continuousOn_const.mul ((h1.add (hΛcd.continuousOn.mul hCc')).add hηcd.continuousOn)
  have hderiv : ∀ u ∈ Ioo ms ts, HasDerivAt (T'.pl.childC k) (f' u) u := by
    intro u hu
    obtain ⟨hd, hidu'⟩ := hidu u hu
    have heq : deriv (T'.pl.childC k) u = f' u := by grind
    rw [← heq]; exact hd.hasDerivAt
  have hint : IntervalIntegrable f' volume ms ts := hf'c.intervalIntegrable_of_Icc hms
  have hFTC : (∫ u in ms..ts, f' u) = T'.pl.childC k ts - T'.pl.childC k ms :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hms hCc' hderiv hint
  have hΩeq : ∀ u ∈ Icc ms ts, T'.pl.Omega k u = (σm / T'.pl.varpiS k) * f' u -
      σm * (Λf u * T'.pl.childC k u + ηf u) := by
    grind
  have hσϖ : σm / T'.pl.varpiS k = 1 / T'.pl.psi0 (k + 1) := by grind
  have hrest_c : ContinuousOn (fun u ↦ Λf u * T'.pl.childC k u + ηf u) (Icc ms ts) :=
    (hΛcd.continuousOn.mul hCc').add hηcd.continuousOn
  have hrest_int : IntervalIntegrable (fun u ↦ Λf u * T'.pl.childC k u + ηf u) volume ms ts :=
    hrest_c.intervalIntegrable_of_Icc hms
  have habs_eq : (∫ τ in ms..ts, |T'.pl.Omega k τ|) = ∫ τ in ms..ts, T'.pl.Omega k τ :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hms] at hu; exact abs_of_nonneg (hΩ0 u ⟨htkms.trans hu.1, hu.2⟩)
  rw [habs_eq]
  have hsplit : (∫ τ in ms..ts, T'.pl.Omega k τ) =
      (σm / T'.pl.varpiS k) * (∫ u in ms..ts, f' u) - σm * ∫ u in ms..ts,
        (Λf u * T'.pl.childC k u + ηf u) := by
    rw [intervalIntegral.integral_congr (fun u hu ↦ hΩeq u (by rwa [uIcc_of_le hms] at hu)),
      intervalIntegral.integral_sub (hint.const_mul _) (hrest_int.const_mul _),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  rw [hsplit, hFTC, hσϖ]
  have hrest_bd : |∫ u in ms..ts, (Λf u * T'.pl.childC k u + ηf u)| ≤
      (3.2e-4 * 7 + 1e-10) * (ts - ms) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := ms) (b := ts)
        (C := 3.2e-4 * 7 + 1e-10)
      (f := fun u ↦ Λf u * T'.pl.childC k u + ηf u) (fun u hu ↦ by
        rw [uIoc_of_le hms] at hu
        have hu' : u ∈ Icc ms ts := ⟨hu.1.le, hu.2⟩
        obtain ⟨hL, hE⟩ := hLf u hu'
        have hC := hC7 hms u hu'
        rw [Real.norm_eq_abs]
        calc |Λf u * T'.pl.childC k u + ηf u| ≤ |Λf u| * |T'.pl.childC k u| + |ηf u| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ 3.2e-4 * 7 + 1e-10 := add_le_add (mul_le_mul hL hC (abs_nonneg _) (by norm_num)) hE)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ ts - ms)] at h
    exact h
  have hel := helapsed hms
  have hdur : σm * (ts - ms) ≤ Real.exp 0.0032 * 3.8 / T'.pl.psi0 (k + 1) := by
    rw [le_div_iff₀ hψ0]
    have hdt : 0 ≤ ts - ms := by linarith
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσm_le hdt) hψ0.le
    have h3 := mul_le_mul_of_nonneg_left hel (Real.exp_pos (0.0032 : ℝ)).le
    nlinarith
  have he : Real.exp 0.0032 ≤ 1.0033 := by cega
  have hsmall : |σm * ∫ u in ms..ts, (Λf u * T'.pl.childC k u + ηf u)| ≤
      0.009 / T'.pl.psi0 (k + 1) := by
    rw [abs_mul, abs_of_pos hσm_pos]
    calc σm * |∫ u in ms..ts, (Λf u * T'.pl.childC k u + ηf u)| ≤
          σm * ((3.2e-4 * 7 + 1e-10) * (ts - ms)) :=
          mul_le_mul_of_nonneg_left hrest_bd hσm_pos.le
      _ = (3.2e-4 * 7 + 1e-10) * (σm * (ts - ms)) := by ring
      _ ≤ (3.2e-4 * 7 + 1e-10) * (Real.exp 0.0032 * 3.8 / T'.pl.psi0 (k + 1)) :=
        mul_le_mul_of_nonneg_left hdur (by norm_num)
      _ ≤ 0.009 / T'.pl.psi0 (k + 1) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hψ0]; nlinarith [he]
  have hCts' := hCts hms
  have hCms' := hCms hms
  have hmain : 1 / T'.pl.psi0 (k + 1) * (T'.pl.childC k ts - T'.pl.childC k ms) ≤
      C / T'.pl.psi0 (k + 1) := by
    rw [one_div, inv_mul_eq_div, div_le_div_iff_of_pos_right hψ0]; linarith
  have habs := (abs_le.mp hsmall).1
  have : C / T'.pl.psi0 (k + 1) + 0.009 / T'.pl.psi0 (k + 1) = (C + 0.009) / T'.pl.psi0 (k + 1) :=
    (add_div _ _ _).symm
  linarith

/-- Lever bound on the integrated parent shear: from the window law of `childC` after the manoeuvre
start (`|childC| ≤ 7`, `childC ts ≤ 4.24`, the linear law with small `Λf`, `ηf`) and the elapsed
slow time `≤ 3.8`, `∫ |Omega k| ≤ 5.6 / psi0 (k + 1)` over `[tk, ts]`. -/
private theorem stage_strain_boundR_aux_lever (T' : TowerData g κc Pr) (tk ts : ℝ) (htks : tk ≤ ts)
    (htkms : tk ≤ T'.pl.manStart (k + 1))
    (hκ : 0 < κc) (hψ0 : 0 < T'.pl.psi0 (k + 1))
    (hΩc : ContinuousOn (T'.pl.Omega k) (Icc tk ts)) (hΩ0 : ∀ u ∈ Icc tk ts, 0 ≤ T'.pl.Omega k u)
    (hwin0 : ∀ u ∈ Icc tk (min ts (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0)
    (hAms : T'.pl.manStart (k + 1) ≤ ts → 0 < T'.pl.Agrad k (T'.pl.manStart (k + 1)) ∧
      Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ≤ Real.exp 0.0032 * T'.pl.sigmaFlat k)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hCc : T'.pl.manStart (k + 1) ≤ ts →
      ContinuousOn (T'.pl.childC k) (Icc (T'.pl.manStart (k + 1)) ts))
    (hC7 : T'.pl.manStart (k + 1) ≤ ts → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
      |T'.pl.childC k u| ≤ 7)
    (hCms : T'.pl.manStart (k + 1) ≤ ts → 0 ≤ T'.pl.childC k (T'.pl.manStart (k + 1)))
    (hCts : T'.pl.manStart (k + 1) ≤ ts → T'.pl.childC k ts ≤ 4.24)
    (hid : T'.pl.manStart (k + 1) ≤ ts → T'.pl.Omega k (T'.pl.manStart (k + 1)) = 0 ∧
      ∃ Λf ηf : ℝ → ℝ, ContDiffOn ℝ 1 Λf (Icc (T'.pl.manStart (k + 1)) ts) ∧
      ContDiffOn ℝ 1 ηf (Icc (T'.pl.manStart (k + 1)) ts) ∧
      (∀ u ∈ Ioo (T'.pl.manStart (k + 1)) ts, DifferentiableAt ℝ (T'.pl.childC k) u ∧
        deriv (T'.pl.childC k) u / T'.pl.varpiS k -
            (T'.pl.Omega k u - T'.pl.Omega k (T'.pl.manStart (k + 1))) /
              Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) =
          Λf u * T'.pl.childC k u + ηf u) ∧
      (∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
        (k = 1 → |Λf u| ≤ 3.2e-4 ∧ |ηf u| ≤ 1e-10) ∧ (2 ≤ k → |Λf u| ≤ 4e-12 ∧ |ηf u| ≤ 1e-10)))
    (hk : 1 ≤ k) :
    ∫ τ in tk..ts, |T'.pl.Omega k τ| ≤ 5.6 / T'.pl.psi0 (k + 1) :=
  (integral_abs_Omega_le_of_childC_le k T' tk ts htks htkms hκ hψ0 hΩc hΩ0 hwin0 hAms helapsed
    hCc hC7 hCms 4.24
    (by norm_num) hCts hid hk).trans
    (div_le_div_of_nonneg_right (by norm_num) hψ0.le)

/-- Strain bound for the child: given the free-window facts, the sweep bound
`∫ |Omega (k - 1)| ≤ 2.03` and the lever law after the manoeuvre start, the strain of layer `k + 1`
over the step is at most `2.2 + 5.7 / psi0 (k + 1)`. -/
theorem stage_strain_boundR
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (hW3 : T'.pl.psi0 (k + 1) * ‖T'.pl.xiN (k + 1) ts‖ ≤ 4.2) (hψ1 : T'.pl.psi0 (k + 1) ≤ 1)
    (hwin : min ts (T'.pl.manStart (k + 1)) - T.pl.t k ≤ 0.96 / T.pl.sigmaFlat (k - 1))
    (hsweep : ∫ t' in (T.pl.t k)..(min ts (T'.pl.manStart (k + 1))),
      |T'.pl.Omega (k - 1) t'| ≤ 2.03)
    (hwin0 : ∀ u ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0)
    (hrho : T'.pl.manStart (k + 1) ≤ ts → T'.pl.sigmaFlat (k - 1) ≤
      0.02 * (T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1)))
    (hexit : T'.pl.manStart (k + 1) ≤ ts → T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤
      Real.exp 0.0064 * T.pl.Aflat k)
    (hC7 : T'.pl.manStart (k + 1) ≤ ts → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
      |T'.pl.childC k u| ≤ 7)
    (hkhat : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts, 0.991 ≤ T'.pl.khat k u)
    (hcf : TowerEstimates.TowerData.ClassFacts T'.pl k ts)
    (hid : T'.pl.manStart (k + 1) ≤ ts → T'.pl.Omega k (T'.pl.manStart (k + 1)) = 0 ∧
      ∃ Λf ηf : ℝ → ℝ, ContDiffOn ℝ 1 Λf (Icc (T'.pl.manStart (k + 1)) ts) ∧
      ContDiffOn ℝ 1 ηf (Icc (T'.pl.manStart (k + 1)) ts) ∧
      (∀ u ∈ Ioo (T'.pl.manStart (k + 1)) ts, DifferentiableAt ℝ (T'.pl.childC k) u ∧
        deriv (T'.pl.childC k) u / T'.pl.varpiS k -
            (T'.pl.Omega k u - T'.pl.Omega k (T'.pl.manStart (k + 1))) /
              Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) =
          Λf u * T'.pl.childC k u + ηf u) ∧
      (∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
        (k = 1 → |Λf u| ≤ 3.2e-4 ∧ |ηf u| ≤ 1e-10) ∧ (2 ≤ k → |Λf u| ≤ 4e-12 ∧ |ηf u| ≤ 1e-10))) :
    T'.pl.strain (k + 1) (T.pl.t k) ts ≤ 2.2 + 5.7 / T'.pl.psi0 (k + 1) := by
  obtain ⟨hκ, hk, htk', ht0D, htks, htst, _, _, _, hlay, -, -, hψ0, _, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hSR := hD.state.1
  set ms := T'.pl.manStart (k + 1)
  have hold := stage_strain_boundR_aux_older K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext aPrevNext hD c T' t₁ hrun ts hts
    helapsed hrec hwin hsweep hrho
  have hti : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hj ↦ by
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hSR.t_mono (show i ∈ {i | i ≤ k} by change i ≤ k; omega)
          (show j ∈ {i | i ≤ k} from hj) h).le
  have ht0 : 0 ≤ T.pl.t k := by rw [← hSR.t_zero]; exact hti 0 k (Nat.zero_le k) le_rfl
  have htin : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    change T'.pl.t (m - 1) ≤ T.pl.t k; rw [(hlay (m - 1) (by omega)).2.2.1]; exact hti (m - 1) k
        (by omega) le_rfl
  have hcont := stage_strain_boundR_aux_cont K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T'
      t₁ hrun ht0 htin
  have hcI : ∀ i, i ≤ k → ContinuousOn (fun τ ↦ |T'.pl.Omega i τ|) (Icc (T.pl.t k) ts) := fun i hi ↦
    continuous_abs.comp_continuousOn ((hcont i hi).mono (Icc_subset_Icc le_rfl htst))
  have hF : IntervalIntegrable (fun τ ↦ ∑ i ∈ Finset.range k, |T'.pl.Omega i τ|) volume
      (T.pl.t k) ts :=
    (continuousOn_finsetSum (Finset.range k) (fun i hi ↦
      hcI i (Finset.mem_range.mp hi).le)).intervalIntegrable_of_Icc htks
  have hG : IntervalIntegrable (fun τ ↦ |T'.pl.Omega k τ|) volume (T.pl.t k) ts :=
    (hcI k le_rfl).intervalIntegrable_of_Icc htks
  have hsplit : T'.pl.strain (k + 1) (T.pl.t k) ts = T'.pl.strain k (T.pl.t k) ts +
      ∫ τ in (T.pl.t k)..ts, |T'.pl.Omega k τ| := by
    change (∫ τ in (T.pl.t k)..ts, ∑ i ∈ Finset.range (k + 1), |T'.pl.Omega i τ|) =
      (∫ τ in (T.pl.t k)..ts, ∑ i ∈ Finset.range k, |T'.pl.Omega i τ|) + ∫ τ in (T.pl.t k)..ts,
        |T'.pl.Omega k τ|
    rw [← intervalIntegral.integral_add hF hG]
    exact intervalIntegral.integral_congr fun u _ ↦ Finset.sum_range_succ _ _
  have hΩc : ContinuousOn (T'.pl.Omega k) (Icc (T.pl.t k) ts) :=
    (hcont k le_rfl).mono (Icc_subset_Icc le_rfl htst)
  have hΩ0 : ∀ u ∈ Icc (T.pl.t k) ts, 0 ≤ T'.pl.Omega k u :=
    fun u hu ↦ (hcf.leverClock u ⟨by rw [htk']; exact hu.1, hu.2⟩).1
  have hAms : ms ≤ ts → 0 < T'.pl.Agrad k ms ∧ Real.sqrt (κc * T'.pl.Agrad k ms) ≤
      Real.exp 0.0032 * T'.pl.sigmaFlat k := by
    intro hms
    obtain ⟨hSC, -, -⟩ := hrec ms ⟨ht0D.le, hms⟩
    have hAf : 0 < T'.pl.Aflat k := (hlay k le_rfl).1
    have hAfk : T'.pl.Aflat k = T.pl.Aflat k := (hlay k le_rfl).2.1
    obtain ⟨hlo, -⟩ := hSC.2.2.2.2.1 ms ⟨ht0D.le, le_rfl⟩
    rw [le_div_iff₀ hAf] at hlo
    have hApos : 0 < T'.pl.Agrad k ms := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hAf) hlo
    refine ⟨hApos, ?_⟩
    have h1 : κc * T'.pl.Agrad k ms ≤ Real.exp 0.0064 * (κc * T'.pl.Aflat k) := by
      rw [hAfk]; have := mul_le_mul_of_nonneg_left (hexit hms) hκ.le; linarith
    calc Real.sqrt (κc * T'.pl.Agrad k ms) ≤
          Real.sqrt (Real.exp 0.0064 * (κc * T'.pl.Aflat k)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (Real.exp 0.0064) * T'.pl.sigmaFlat k := by
        rw [Real.sqrt_mul (Real.exp_pos _).le]; rfl
      _ = Real.exp 0.0032 * T'.pl.sigmaFlat k := by rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
  have hxiNc : ∀ m, 1 ≤ m → m ≤ k + 1 → ContinuousOn (T'.pl.xiN m) (Icc (T.pl.t k) ts) := by
    intro m hm1 hm
    have h := (hreg.xi m hm1 hm).mono (Icc_subset_Icc (htin m hm) htst)
    have hNpos : 0 < T'.pl.N m := by
      unfold Tower.TowerData.N; split_ifs
      · exact T'.pl.base.N0_pos
      · unfold Layer.LayerParams.N; exact Real.exp_pos _
    have hfun : T'.pl.xiN m = fun t ↦ (T'.pl.N m)⁻¹ • T'.pl.xi m t := by
      funext t; unfold Tower.TowerData.xi
      rw [smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
    rw [hfun]; exact (continuousOn_const (c := (T'.pl.N m)⁻¹)).smul h
  have hCc : ms ≤ ts → ContinuousOn (T'.pl.childC k) (Icc ms ts) := by
    intro _
    have hI : Icc ms ts ⊆ Icc (T.pl.t k) ts := Icc_subset_Icc ht0D.le le_rfl
    have h1 := (hxiNc (k + 1) (by omega) le_rfl).mono hI
    have h2 := (hxiNc k hk (by omega)).mono hI
    have hperp_c : Continuous (fun v : R2 ↦ perp v) := Tower.frame2D_facts_aux_perp_continuous
    have hu : ContinuousOn (fun t ↦ (‖T'.pl.xiN k t‖)⁻¹ • T'.pl.xiN k t) (Icc ms ts) := by
      refine (ContinuousOn.inv₀ h2.norm fun t ht h0 ↦ ?_).smul h2
      have hk0 := hkhat t ht
      unfold Tower.TowerData.khat at hk0
      rw [norm_eq_zero.mp h0, norm_zero, inv_zero, zero_smul, inner_zero_right] at hk0
      linarith
    have hnum : ContinuousOn (fun t ↦
        inner ℝ (T'.pl.xiN (k + 1) t) ((‖T'.pl.xiN k t‖)⁻¹ • T'.pl.xiN k t)) (Icc ms ts) :=
      h1.inner hu
    have hden : ContinuousOn (fun t ↦
        inner ℝ (perp (T'.pl.xiN (k + 1) t)) ((‖T'.pl.xiN k t‖)⁻¹ • T'.pl.xiN k t)) (Icc ms ts) :=
      (hperp_c.comp_continuousOn h1).inner hu
    have hden0 : ∀ t ∈ Icc ms ts,
        inner ℝ (perp (T'.pl.xiN (k + 1) t)) ((‖T'.pl.xiN k t‖)⁻¹ • T'.pl.xiN k t) ≠ 0 := by
      intro t ht h0; have hk0 :=
        hkhat t ht; unfold Tower.TowerData.khat at hk0; rw [h0] at hk0; linarith
    unfold Tower.TowerData.childC
    exact (continuousOn_const.mul hnum).div hden hden0
  have hCms : ms ≤ ts → 0 ≤ T'.pl.childC k ms := by
    intro hms
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hout, -⟩ := id hrun
    rw [hout (hms.trans htst)]
    exact mul_nonneg (by unfold Tower.TowerData.entryXOf; split_ifs <;> norm_num) hψ0.le
  have hCts : ms ≤ ts → T'.pl.childC k ts ≤ 4.24 := by
    intro hms
    have hk0 := hkhat ts ⟨hms, le_rfl⟩
    have hkpos : 0 < T'.pl.khat k ts := by linarith
    have hu1 : ‖(‖T'.pl.xiN k ts‖)⁻¹ • T'.pl.xiN k ts‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm]
      rcases eq_or_ne (‖T'.pl.xiN k ts‖) 0 with h0 | h0
      · rw [h0, inv_zero, zero_mul]; norm_num
      · rw [inv_mul_cancel₀ h0]
    have hnum : T'.pl.psi0 (k + 1) * inner ℝ (T'.pl.xiN (k + 1) ts)
        ((‖T'.pl.xiN k ts‖)⁻¹ • T'.pl.xiN k ts) ≤ 4.2 := by
      have h1 := real_inner_le_norm (T'.pl.xiN (k + 1) ts) ((‖T'.pl.xiN k ts‖)⁻¹ • T'.pl.xiN k ts)
      have h2 : ‖T'.pl.xiN (k + 1) ts‖ * ‖(‖T'.pl.xiN k ts‖)⁻¹ • T'.pl.xiN k ts‖ ≤
          ‖T'.pl.xiN (k + 1) ts‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hu1
      nlinarith [hψ0, norm_nonneg (T'.pl.xiN (k + 1) ts)]
    change T'.pl.psi0 (k + 1) * inner ℝ (T'.pl.xiN (k + 1) ts)
        ((‖T'.pl.xiN k ts‖)⁻¹ • T'.pl.xiN k ts) /
        inner ℝ (perp (T'.pl.xiN (k + 1) ts)) ((‖T'.pl.xiN k ts‖)⁻¹ • T'.pl.xiN k ts) ≤ 4.24
    have hkeq : inner ℝ (perp (T'.pl.xiN (k + 1) ts)) ((‖T'.pl.xiN k ts‖)⁻¹ • T'.pl.xiN k ts) =
        T'.pl.khat k ts := rfl
    rw [hkeq, div_le_iff₀ hkpos]
    nlinarith
  have hlev := stage_strain_boundR_aux_lever k T' (T.pl.t k) ts htks ht0D.le hκ hψ0 hΩc hΩ0 hwin0
      hAms helapsed hCc hC7 hCms hCts hid hk
  rw [hsplit]
  rcases le_or_gt ms ts with _ | hlt
  · have hgap : (0.1 : ℝ) ≤ 5.7 / T'.pl.psi0 (k + 1) - 5.6 / T'.pl.psi0 (k + 1) := by
      rw [← sub_div, le_div_iff₀ hψ0]; nlinarith
    linarith [hold.1]
  · have hmono : 5.6 / T'.pl.psi0 (k + 1) ≤
        5.7 / T'.pl.psi0 (k + 1) := div_le_div_of_nonneg_right (by norm_num) hψ0.le
    linarith [hold.2 hlt.le]

/-- The rotation rate of the unit wave vector of layer `m` under the background field `D` is the
steering rate plus the true shear: `-⟨û, D (perp û)⟩ = ψ' + StrueR m`. -/
private theorem lever_tilt_eq_excursionR_aux_StrueR (T' : TowerData g κc Pr) (m : ℕ)
    (hm : m ≠ 0) (τ' u : ℝ)
    (hl : T'.pl.tIn m ≤ u) (hu : u ≤ τ') (h0 : T'.pl.xiN m u ≠ 0) :
    -inner ℝ (Tower.unitVec (T'.pl.xiN m u))
      (((T'.nbg m τ').D u) (perp (Tower.unitVec (T'.pl.xiN m u)))) =
      deriv T'.pl.ψ u + T'.StrueR m u := by
  have hnb : (T'.nbg m τ').D u = fderiv ℝ (T'.Vlt m u) (T'.nodeRel m u) := by
    simp only [Tower.TowerData.nbg, Layer.Background.D, min_eq_left hu, max_eq_left hl]
    rw [fderiv_sub_const, fderiv_comp_add_left, add_zero]
  have h1 :=
    (TowerEstimates.argRate_unit (fderiv ℝ (T'.Vlt m u) (T'.nodeRel m u)) (T'.pl.xiN m u) h0).1
  unfold TowerData.StrueR
  rw [ite_eq_right hm, hnb, ← h1, Layer.perp_perp, smul_neg,
      sub_neg_eq_add, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- After the manoeuvre start the tilt of layer `k` is the steering excursion: for any reference
angle `ψref` that starts at `ψ (manStart (k + 1))` and follows `-StrueR k`, `tauTilt k = ψ -
ψref`. -/
theorem lever_tilt_eq_excursionR (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
    (t₁ : ℝ) (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (hpe : ∃ ψref : ℝ → ℝ, ψref (T'.pl.manStart (k + 1)) = T'.pl.ψ (T'.pl.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.StrueR k t')) (Icc (T'.pl.manStart (k + 1)) t₁) t') ∧
      ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁, |T'.pl.ψ t' - ψref t'| < Real.pi / 2) :
    (∀ t' ∈ Icc (T.pl.t k) (min t₁ (T'.pl.manStart (k + 1))), T'.pl.tauTilt k t' = 0) ∧
    ContinuousOn (T'.pl.tauTilt k) (Icc (T.pl.t k) t₁) ∧
    (∀ t' ∈ Ioo (T.pl.t k) t₁,
      HasDerivAt (T'.pl.tauTilt k) (deriv T'.pl.ψ t' + T'.StrueR k t') t') ∧
    (T'.pl.manStart (k + 1) ≤ t₁ → ∀ ψref : ℝ → ℝ, ψref (T'.pl.manStart (k + 1)) =
      T'.pl.ψ (T'.pl.manStart (k + 1)) →
      (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.StrueR k t')) (Icc (T'.pl.manStart (k + 1)) t₁) t') →
      ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁, T'.pl.tauTilt k t' = T'.pl.ψ t' - ψref t') := by
  obtain ⟨hA, -, -, hkt₁, hkms, -, -, -, -, -, -, hwin, hsmooth, ⟨hdiffk, hdifft₁, -⟩, -⟩ := id hrun
  have hk : 1 ≤ k := hSR.hk
  exact Tower.lever_tilt_eq_excursion_of_frame T.pl T'.pl k hk t₁ T'.StrueR (T'.nbg k t₁).D
      hSR.toStateCore hA.pl hkt₁
    hkms hwin hsmooth hdiffk hdifft₁
    (fun hlt ↦ chainR_drive_window_aux_xi K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁ hrun
      hreg k hk (by omega) hlt)
    (fun hlt ↦ Layer.NodeBackground.WellFormed.continuousOn_D
      (nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun
        hreg k hk (by omega) hlt).1)
    (fun u hu h0u ↦ lever_tilt_eq_excursionR_aux_StrueR T' k (by omega) t₁ u hu.1 hu.2 h0u) hpe

/-- In the hold phase after `t (k + 1)` the tilt of layer `k` is
`arctan (psi0 (k + 1) / childC k t)`. -/
theorem tauTilt_hold_eq_arctan (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hSR : T.StateRed Cn k)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (hpart : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (ht₁ : T'.pl.t (k + 1) < t₁)
    (hψ₀le : T'.pl.psi0 (k + 1) ≤ 0.01) :
    ∀ t ∈ Icc (T'.pl.t (k + 1)) t₁, T'.pl.tauTilt k t =
      Real.arctan (T'.pl.psi0 (k + 1) / T'.pl.childC k t) := by
  have hpart' := hpart
  obtain ⟨_, _, -, _, _, -, -, -, -, -, -, -, _, -, -, hman, -, -, -, -⟩ := hpart
  obtain ⟨_, hms2⟩ := hrun.tD_gt
  have hmst₁ : T'.pl.manStart (k + 1) ≤ t₁ := (hms2.trans ht₁).le
  obtain ⟨ψref, pe, C, SD, hinit, hrefder, hexc, hCψ⟩ := hman hmst₁
  obtain ⟨ψref₀, _, -, hexc₀⟩ := hrun.manoeuvre
  obtain ⟨sv, σv, hsv, hbefore, hcross, -, hpe, hSD⟩ := hexc
  obtain ⟨sv₀, σv₀, hsv₀, hbefore₀, hcross₀, -, -, hSD₀⟩ := hexc₀
  have hD : (0.2 : ℝ) ≤ c.D := c.lo
  have hslow_eq : ∀ t, T'.pl.slow k t = T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)) := fun t ↦ rfl
  have hϖ : 0 < T'.pl.varpiS k := by
    have h1 : 0 < T'.pl.slow k (T'.pl.t (k + 1)) := by rw [hSD₀]; linarith
    rw [hslow_eq] at h1
    rcases mul_pos_iff.1 h1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · linarith
  have hψ₀pos : 0 < T'.pl.psi0 (k + 1) := by
    have h : T'.pl.varpiS k =
        T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) := rfl
    rw [h] at hϖ
    rcases mul_pos_iff.1 hϖ with ⟨h', -⟩ | ⟨-, h'⟩
    · exact h'
    · exact absurd h' (not_lt.2 (Real.sqrt_nonneg _))
  have hψ₀0 : T'.pl.psi0 (k + 1) ≠ 0 := hψ₀pos.ne'
  have hinv : ∀ t, T'.pl.ofSlow k (T'.pl.slow k t) = t := by
    intro t
    have hϖ' := hϖ.ne'
    unfold Tower.TowerData.varpiS at hϖ'
    unfold Tower.TowerData.ofSlow Tower.TowerData.slow Tower.TowerData.varpiS
    rw [mul_div_cancel_left₀ _ hϖ']
    ring
  have hinv' : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := by
    intro s
    rw [hslow_eq]
    unfold Tower.TowerData.ofSlow
    field_simp
    ring
  have hslow_le : ∀ t t', t ≤ t' → T'.pl.slow k t ≤ T'.pl.slow k t' := fun t t' h ↦ by cas
  have hCagree : ∀ s ∈ Icc 0 (T'.pl.slow k t₁), C s = T'.pl.childC k (T'.pl.ofSlow k s) := by
    intro s hs
    have hlo : T'.pl.manStart (k + 1) ≤ T'.pl.ofSlow k s := by
      unfold Tower.TowerData.ofSlow; have := div_nonneg hs.1 hϖ.le; linarith
    have hhi : T'.pl.ofSlow k s ≤ t₁ := by
      have h : T'.pl.ofSlow k s ≤ T'.pl.ofSlow k (T'.pl.slow k t₁) := by
        unfold Tower.TowerData.ofSlow
        have := div_le_div_of_nonneg_right hs.2 hϖ.le
        linarith
      rwa [hinv] at h
    have h := (hCψ (T'.pl.ofSlow k s) ⟨hlo, hhi⟩).1
    rwa [hinv'] at h
  have hsvt₁ : sv₀ ≤ T'.pl.slow k t₁ := by
    have hslow := hslow_le _ _ ht₁.le
    rw [hSD₀] at hslow
    linarith only [hslow, hD]
  have hsv_eq : sv = sv₀ := by grind
  have hSD' : SD = T'.pl.slow k (T'.pl.t (k + 1)) := by rw [hSD, hsv_eq, hSD₀]
  have hpe_hold : ∀ t ∈ Icc (T'.pl.t (k + 1)) t₁, pe (T'.pl.slow k t) =
      Real.arctan (T'.pl.psi0 (k + 1) / T'.pl.childC k t) := by
    intro t ht
    have hmt : T'.pl.manStart (k + 1) ≤ t := hms2.le.trans ht.1
    have hCt := (hCψ t ⟨hmt, ht.2⟩).1
    have hge : sv + c.D ≤ T'.pl.slow k t := by rw [← hSD, hSD']; exact hslow_le _ _ ht.1
    have hs0 : 0 ≤ T'.pl.slow k t := by linarith
    rw [hpe _ hs0]
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (by linarith)]
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [ite_eq_left heq.symm.le, ← heq]
      unfold ReducedSystem.flatOverTiltControl ReducedSystem.flatBeta ReducedSystem.flatHump
      have hu : flatStep ((sv + c.D - sv) / ReducedSystem.u0) = 1 := by
        apply ReducedSystem.flatStep_of_one_le
        rw [le_div_iff₀ (by unfold ReducedSystem.u0; norm_num)]
        unfold ReducedSystem.u0; linarith
      have hu' : flatStep ((sv + c.D - sv - c.D + ReducedSystem.u0) / ReducedSystem.u0) = 1 := by
        apply ReducedSystem.flatStep_of_one_le
        rw [show sv + c.D - sv - c.D + ReducedSystem.u0 = ReducedSystem.u0 by ring,
            div_self (by unfold ReducedSystem.u0; norm_num)]
      rw [← heq] at hCt
      rw [hu, hu', hCt]
      simp only [sub_self, mul_zero, add_zero, zero_add, mul_one]
      field_simp
    · rw [ite_eq_right (not_le.2 hgt)]
      unfold holdControl
      rw [hCt]
      field_simp
  have hpeH : ∃ ψr : ℝ → ℝ, ψr (T'.pl.manStart (k + 1)) = T'.pl.ψ (T'.pl.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁,
        HasDerivWithinAt ψr (-(T'.StrueR k t')) (Icc (T'.pl.manStart (k + 1)) t₁) t') ∧
      ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁, |T'.pl.ψ t' - ψr t'| < Real.pi / 2 := by
    refine ⟨ψref, hinit, hrefder, fun t' ht' ↦ ?_⟩
    have hs0 : 0 ≤ T'.pl.slow k t' := by rw [hslow_eq]; exact mul_nonneg hϖ.le (by linarith [ht'.1])
    rw [(hCψ t' ht').2, add_sub_cancel_left, hpe _ hs0]
    exact Tower.hold_is_window_law_aux_pe_lt _ _ _ _ _ hψ₀pos hψ₀le _
  have hlt :=
    (lever_tilt_eq_excursionR K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T' t₁
        hSR hpart' hreg hpeH).2.2.2 hmst₁ ψref hinit hrefder
  have htilt : ∀ t ∈ Icc (T'.pl.t (k + 1)) t₁, T'.pl.tauTilt k t =
      Real.arctan (T'.pl.psi0 (k + 1) / T'.pl.childC k t) := by
    grind
  exact htilt

/-- After parking the steering follows the hold law: on `[t (k + 1), t₁]` the steering angle has
derivative `-StrueR (k + 1)`, as a two-sided derivative inside and one-sided at the parking time. -/
theorem holdR_is_window_law (hk : 1 ≤ k) (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hSR : T.StateRed Cn k)
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext)
    (hpart : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (ht₁ : T'.pl.t (k + 1) < t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) t₁,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s)
    (hψ₀le : T'.pl.psi0 (k + 1) ≤ 0.01) :
    (∀ t' ∈ Ioo (T'.pl.t (k + 1)) t₁, HasDerivAt T'.pl.ψ (-(T'.StrueR (k + 1) t')) t') ∧
    HasDerivWithinAt T'.pl.ψ (-(T'.StrueR (k + 1) (T'.pl.t (k + 1)))) (Ici (T'.pl.t (k + 1)))
      (T'.pl.t (k + 1)) ∧
    (∀ t' ∈ Icc (T'.pl.t (k + 1)) t₁,
      HasDerivWithinAt T'.pl.ψ (-(T'.StrueR (k + 1) t')) (Icc (T'.pl.t (k + 1)) t₁) t') := by
  have hpart' := hpart
  obtain ⟨hagree, _, -, _, _, -, -, -, -, -, -, -, hsmooth, -, -, hman, -, -, -, -⟩ := hpart
  obtain ⟨hms1, hms2⟩ := hrun.tD_gt
  have hTk : T'.pl.t k = T.pl.t k := (hagree.pl.times k le_rfl).1
  have htk0 : 0 < T.pl.t k := by
    have h := hSR.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by simp)
        (show k ∈ {i | i ≤ k} by simp) (by omega)
    rwa [hSR.t_zero] at h
  have hmst₁ : T'.pl.manStart (k + 1) ≤ t₁ := (hms2.trans ht₁).le
  have htk1 : T'.pl.t k < T'.pl.t (k + 1) := by rw [hTk]; exact hms1.trans hms2
  have hin := BoussinesqBlowup.inner_coord
  have hdiff : ∀ t' ∈ Ioo (T.pl.t k) t₁, DifferentiableAt ℝ T'.pl.ψ t' := by
    intro t' ht'
    have h0 : 0 < t' := htk0.trans ht'.1
    exact ((hsmooth.differentiableOn (by simp)) t' ⟨h0.le, ht'.2.le⟩).differentiableAt
        (Icc_mem_nhds h0 ht'.2)
  obtain ⟨ψref, pe, C, SD, hinit, hrefder, hexc, hCψ⟩ := hman hmst₁
  obtain ⟨ψref₀, _, -, hexc₀⟩ := hrun.manoeuvre
  obtain ⟨sv, σv, hsv, hbefore, hcross, -, hpe, hSD⟩ := hexc
  obtain ⟨sv₀, σv₀, hsv₀, hbefore₀, hcross₀, -, -, hSD₀⟩ := hexc₀
  have hD : (0.2 : ℝ) ≤ c.D := c.lo
  have hslow_eq : ∀ t, T'.pl.slow k t = T'.pl.varpiS k * (t - T'.pl.manStart (k + 1)) := fun t ↦ rfl
  have hϖ : 0 < T'.pl.varpiS k := by
    have h1 : 0 < T'.pl.slow k (T'.pl.t (k + 1)) := by rw [hSD₀]; linarith
    rw [hslow_eq] at h1
    rcases mul_pos_iff.1 h1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · linarith
  have hψ₀pos : 0 < T'.pl.psi0 (k + 1) := by
    have h : T'.pl.varpiS k =
        T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) := rfl
    rw [h] at hϖ
    rcases mul_pos_iff.1 hϖ with ⟨h', -⟩ | ⟨-, h'⟩
    · exact h'
    · exact absurd h' (not_lt.2 (Real.sqrt_nonneg _))
  have hψ₀0 : T'.pl.psi0 (k + 1) ≠ 0 := hψ₀pos.ne'
  have hinv : ∀ t, T'.pl.ofSlow k (T'.pl.slow k t) = t := by
    intro t
    have hϖ' := hϖ.ne'
    unfold Tower.TowerData.varpiS at hϖ'
    unfold Tower.TowerData.ofSlow Tower.TowerData.slow Tower.TowerData.varpiS
    rw [mul_div_cancel_left₀ _ hϖ']
    ring
  have hinv' : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := by
    intro s
    rw [hslow_eq]
    unfold Tower.TowerData.ofSlow
    field_simp
    ring
  have hslow_le : ∀ t t', t ≤ t' → T'.pl.slow k t ≤ T'.pl.slow k t' := fun t t' h ↦ by cas
  have hCagree : ∀ s ∈ Icc 0 (T'.pl.slow k t₁), C s = T'.pl.childC k (T'.pl.ofSlow k s) := by
    intro s hs
    have hlo : T'.pl.manStart (k + 1) ≤ T'.pl.ofSlow k s := by
      unfold Tower.TowerData.ofSlow; have := div_nonneg hs.1 hϖ.le; linarith
    have hhi : T'.pl.ofSlow k s ≤ t₁ := by
      have h : T'.pl.ofSlow k s ≤ T'.pl.ofSlow k (T'.pl.slow k t₁) := by
        unfold Tower.TowerData.ofSlow
        have := div_le_div_of_nonneg_right hs.2 hϖ.le
        linarith
      rwa [hinv] at h
    have h := (hCψ (T'.pl.ofSlow k s) ⟨hlo, hhi⟩).1
    rwa [hinv'] at h
  have hsvt₁ : sv₀ ≤ T'.pl.slow k t₁ := by
    have hslow := hslow_le _ _ ht₁.le
    rw [hSD₀] at hslow
    linarith only [hslow, hD]
  have hsv_eq : sv = sv₀ := by grind
  have hSD' : SD = T'.pl.slow k (T'.pl.t (k + 1)) := by rw [hSD, hsv_eq, hSD₀]
  have hpe_hold : ∀ t ∈ Icc (T'.pl.t (k + 1)) t₁, pe (T'.pl.slow k t) =
      Real.arctan (T'.pl.psi0 (k + 1) / T'.pl.childC k t) := by
    intro t ht
    have hmt : T'.pl.manStart (k + 1) ≤ t := hms2.le.trans ht.1
    have hCt := (hCψ t ⟨hmt, ht.2⟩).1
    have hge : sv + c.D ≤ T'.pl.slow k t := by rw [← hSD, hSD']; exact hslow_le _ _ ht.1
    have hs0 : 0 ≤ T'.pl.slow k t := by linarith
    rw [hpe _ hs0]
    unfold ReducedSystem.flatRealizedControl
    rw [ite_eq_right (by linarith)]
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [ite_eq_left heq.symm.le, ← heq]
      unfold ReducedSystem.flatOverTiltControl ReducedSystem.flatBeta ReducedSystem.flatHump
      have hu : flatStep ((sv + c.D - sv) / ReducedSystem.u0) = 1 := by
        apply ReducedSystem.flatStep_of_one_le
        rw [le_div_iff₀ (by unfold ReducedSystem.u0; norm_num)]
        unfold ReducedSystem.u0; linarith
      have hu' : flatStep ((sv + c.D - sv - c.D + ReducedSystem.u0) / ReducedSystem.u0) = 1 := by
        apply ReducedSystem.flatStep_of_one_le
        rw [show sv + c.D - sv - c.D + ReducedSystem.u0 = ReducedSystem.u0 by ring,
            div_self (by unfold ReducedSystem.u0; norm_num)]
      rw [← heq] at hCt
      rw [hu, hu', hCt]
      simp only [sub_self, mul_zero, add_zero, zero_add, mul_one]
      field_simp
    · rw [ite_eq_right (not_le.2 hgt)]
      unfold holdControl
      rw [hCt]
      field_simp
  have hpeH : ∃ ψr : ℝ → ℝ, ψr (T'.pl.manStart (k + 1)) = T'.pl.ψ (T'.pl.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁,
        HasDerivWithinAt ψr (-(T'.StrueR k t')) (Icc (T'.pl.manStart (k + 1)) t₁) t') ∧
      ∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁, |T'.pl.ψ t' - ψr t'| < Real.pi / 2 := by
    refine ⟨ψref, hinit, hrefder, fun t' ht' ↦ ?_⟩
    have hs0 : 0 ≤ T'.pl.slow k t' := by rw [hslow_eq]; exact mul_nonneg hϖ.le (by linarith [ht'.1])
    rw [(hCψ t' ht').2, add_sub_cancel_left, hpe _ hs0]
    exact Tower.hold_is_window_law_aux_pe_lt _ _ _ _ _ hψ₀pos hψ₀le _
  have hlt :=
    (lever_tilt_eq_excursionR K hK χ₀ hχ η Cn b T k βnext Λnext aPrevNext c T' t₁
        hSR hpart' hreg hpeH).2.2.2 hmst₁ ψref hinit hrefder
  have htilt : ∀ t ∈ Icc (T'.pl.t (k + 1)) t₁, T'.pl.tauTilt k t =
      Real.arctan (T'.pl.psi0 (k + 1) / T'.pl.childC k t) := by
    grind
  have hvert : ∀ t ∈ Icc (T'.pl.t (k + 1)) t₁, T'.pl.xiN (k + 1) t 0 = 0 ∧
      T'.pl.xiN (k + 1) t 1 ≠ 0 := by
    intro t ht
    have hmt : T'.pl.manStart (k + 1) ≤ t := hms2.le.trans ht.1
    have htI : t ∈ Icc (T.pl.t k) t₁ := ⟨hms1.le.trans hmt, ht.2⟩
    have hdrive := (hrec t htI).2.1
    obtain ⟨-, -, hfloor, hlevel, -, -⟩ := hdrive
    have hfl : T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ T'.pl.childC k t := by
      apply hfloor hmt
      refine ⟨sv₀, ⟨hsv₀.le, ?_⟩, hcross₀⟩
      have hslow := hslow_le _ _ ht.1
      rw [hSD₀] at hslow
      linarith only [hslow, hD]
    have htanψ : 0 < Real.tan (T'.pl.psi0 (k + 1)) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hψ₀pos (by linarith [Real.pi_gt_three])
    have hCpos : 0 < T'.pl.childC k t := lt_of_lt_of_le (div_pos hψ₀pos htanψ) hfl
    have htan1 : Real.tan (T'.pl.tauTilt k t) = T'.pl.psi0 (k + 1) / T'.pl.childC k t := by
      rw [htilt t ht, Real.tan_arctan]
    have htan2 : Real.tan (T'.pl.tauTilt k t) = -(T'.pl.xiN k t 0) / T'.pl.xiN k t 1 := by
      unfold Tower.TowerData.tauTilt Tower.TowerData.zc
      rw [Complex.tan_arg]
      simp
    have hx0 : T'.pl.xiN (k + 1) t 0 = 0 :=
      Tower.hold_is_window_law_aux_vertical (T'.pl.xiN (k + 1) t) (T'.pl.xiN k t)
        (T'.pl.psi0 (k + 1)) _ hψ₀0 hlevel
        (by unfold Tower.TowerData.childC at hCpos; exact hCpos)
          (by unfold Tower.TowerData.childC at htan1; exact htan1) htan2
    refine ⟨hx0, fun h1 ↦ ?_⟩
    rw [hin, (Tower.frame2D_facts_aux_perp_coord _).1,
        (Tower.frame2D_facts_aux_perp_coord _).2, hx0, h1] at hlevel
    simp at hlevel
  have htIn1 : T'.pl.tIn (k + 1) = T'.pl.t k := by
    unfold Tower.TowerData.tIn; rw [Nat.add_sub_cancel]
  have hξ : ∀ t ∈ Icc (T'.pl.t k) t₁, HasDerivWithinAt (T'.pl.xiN (k + 1))
      (-(ContinuousLinearMap.adjoint ((T'.nbg (k + 1) t₁).D t) (T'.pl.xiN (k + 1) t)))
        (Icc (T'.pl.t k) t₁) t := by
    have h := chainR_drive_window_aux_xi K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁ hpart'
        hreg (k + 1) (by omega) le_rfl
      (by rw [htIn1, hTk]; exact hms1.trans (hms2.trans ht₁))
    rw [htIn1] at h
    exact h
  have hξ0 : ∀ t ∈ Icc (T'.pl.t k) t₁, HasDerivWithinAt (fun s ↦ T'.pl.xiN (k + 1) s 0)
      (-(ContinuousLinearMap.adjoint ((T'.nbg (k + 1) t₁).D t) (T'.pl.xiN (k + 1) t)) 0)
        (Icc (T'.pl.t k) t₁) t := by
    intro t ht
    exact (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t (hξ t ht)
  have hcoord :
      ∀ t, (ContinuousLinearMap.adjoint ((T'.nbg (k + 1) t₁).D t) (T'.pl.xiN (k + 1) t)) 0 =
      inner ℝ ((T'.nbg (k + 1) t₁).D t (e 0)) (T'.pl.xiN (k + 1) t) := by
    intro t
    have h1 := EuclideanSpace.inner_single_left (𝕜 := ℝ) (0 : Fin 2) (1 : ℝ)
      (ContinuousLinearMap.adjoint ((T'.nbg (k + 1) t₁).D t) (T'.pl.xiN (k + 1) t))
    simp only [map_one, one_mul] at h1
    rw [← h1, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hshear : ∀ t ∈ Icc (T'.pl.t (k + 1)) t₁,
      -(ContinuousLinearMap.adjoint ((T'.nbg (k + 1) t₁).D t) (T'.pl.xiN (k + 1) t)) 0 = 0 →
      ((T'.nbg (k + 1) t₁).D t (e 0)) 1 = 0 := by
    intro t ht h
    obtain ⟨hx0, hx1⟩ := hvert t ht
    rw [hcoord, hin, hx0] at h
    have : ((T'.nbg (k + 1) t₁).D t (e 0)) 1 * T'.pl.xiN (k + 1) t 1 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hx1
  have hStrue : ∀ t ∈ Icc (T'.pl.t (k + 1)) t₁, ((T'.nbg (k + 1) t₁).D t (e 0)) 1 = 0 →
      T'.StrueR (k + 1) t = -(deriv T'.pl.ψ t) := by
    intro t ht hD1
    obtain ⟨hx0, hx1⟩ := hvert t ht
    have hnb : (T'.nbg (k + 1) t₁).D t = fderiv ℝ (T'.Vlt (k + 1) t) (T'.nodeRel (k + 1) t) := by
      have hl : T'.pl.tIn (k + 1) ≤ t := by rw [htIn1]; exact htk1.le.trans ht.1
      simp only [Tower.TowerData.nbg, Layer.Background.D, min_eq_left ht.2, max_eq_left hl]
      rw [fderiv_sub_const, fderiv_comp_add_left, add_zero]
    unfold TowerData.StrueR
    rw [ite_eq_right (by omega : k + 1 ≠ 0), ← hnb]
    exact Tower.hold_is_window_law_aux_strue _ _ _ hx0 hx1 hD1
  have hopen : ∀ t' ∈ Ioo (T'.pl.t (k + 1)) t₁,
      HasDerivAt T'.pl.ψ (-(T'.StrueR (k + 1) t')) t' := by
    intro t' ht'
    have hI : t' ∈ Icc (T'.pl.t k) t₁ := ⟨(htk1.trans ht'.1).le, ht'.2.le⟩
    have hg0 : HasDerivAt (fun s ↦ T'.pl.xiN (k + 1) s 0) 0 t' := by
      apply (hasDerivAt_const t' (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
      exact (hvert s ⟨hs.1.le, hs.2.le⟩).1
    have hg1 : HasDerivAt (fun s ↦ T'.pl.xiN (k + 1) s 0)
        (-(ContinuousLinearMap.adjoint ((T'.nbg (k + 1) t₁).D t') (T'.pl.xiN (k + 1) t')) 0) t' :=
      (hξ0 t' hI).hasDerivAt (Icc_mem_nhds (htk1.trans ht'.1) ht'.2)
    have heq := hg0.unique hg1
    have hD1 := hshear t' ⟨ht'.1.le, ht'.2.le⟩ heq.symm
    rw [hStrue t' ⟨ht'.1.le, ht'.2.le⟩ hD1, neg_neg]
    exact (hdiff t' ⟨by rw [← hTk]; exact htk1.trans ht'.1, ht'.2⟩).hasDerivAt
  have hleft : HasDerivWithinAt T'.pl.ψ (-(T'.StrueR (k + 1) (T'.pl.t (k + 1))))
      (Ici (T'.pl.t (k + 1))) (T'.pl.t (k + 1)) := by
    have hI : T'.pl.t (k + 1) ∈ Icc (T'.pl.t k) t₁ := ⟨htk1.le, ht₁.le⟩
    have hev : (fun s ↦ T'.pl.xiN (k + 1) s 0) =ᶠ[𝓝[Ici (T'.pl.t (k + 1))] (T'.pl.t (k + 1))]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ico_mem_nhdsGE ht₁] with s hs
      exact (hvert s ⟨hs.1, hs.2.le⟩).1
    have hg0 : HasDerivWithinAt (fun s ↦ T'.pl.xiN (k + 1) s 0) 0 (Ici (T'.pl.t (k + 1)))
        (T'.pl.t (k + 1)) :=
      (hasDerivWithinAt_const (T'.pl.t (k + 1)) (Ici (T'.pl.t (k + 1)))
        (0 : ℝ)).congr_of_eventuallyEq hev
        (hvert _ ⟨le_rfl, ht₁.le⟩).1
    have hg1 : HasDerivWithinAt (fun s ↦ T'.pl.xiN (k + 1) s 0)
        (-(ContinuousLinearMap.adjoint ((T'.nbg (k + 1) t₁).D (T'.pl.t (k + 1)))
          (T'.pl.xiN (k + 1) (T'.pl.t (k + 1)))) 0)
        (Ici (T'.pl.t (k + 1))) (T'.pl.t (k + 1)) :=
      ((hξ0 _ hI).hasDerivAt (Icc_mem_nhds htk1 ht₁)).hasDerivWithinAt
    have heq := (uniqueDiffWithinAt_Ici (T'.pl.t (k + 1))).eq_deriv _ hg0 hg1
    have hD1 := hshear _ ⟨le_rfl, ht₁.le⟩ heq.symm
    rw [hStrue _ ⟨le_rfl, ht₁.le⟩ hD1, neg_neg]
    exact (hdiff _ ⟨hms1.trans hms2, ht₁⟩).hasDerivAt.hasDerivWithinAt
  have hright : HasDerivWithinAt T'.pl.ψ (-(T'.StrueR (k + 1) t₁))
      (Icc (T'.pl.t (k + 1)) t₁) t₁ := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, hdifft₁, -⟩, -, -, -, -, -, -⟩ := hpart'
    have hI : t₁ ∈ Icc (T'.pl.t k) t₁ := ⟨(htk1.trans ht₁).le, le_rfl⟩
    have hsubI : Icc (T'.pl.t (k + 1)) t₁ ⊆ Icc (T'.pl.t k) t₁ := Icc_subset_Icc_left htk1.le
    have hg0 : HasDerivWithinAt (fun s ↦ T'.pl.xiN (k + 1) s 0) 0 (Icc (T'.pl.t (k + 1)) t₁) t₁ :=
      (hasDerivWithinAt_const t₁ (Icc (T'.pl.t (k + 1)) t₁) (0 : ℝ)).congr
        (fun s hs ↦ (hvert s hs).1) (hvert _ ⟨ht₁.le, le_rfl⟩).1
    have hg1 : HasDerivWithinAt (fun s ↦ T'.pl.xiN (k + 1) s 0)
        (-(ContinuousLinearMap.adjoint ((T'.nbg (k + 1) t₁).D t₁) (T'.pl.xiN (k + 1) t₁)) 0)
          (Icc (T'.pl.t (k + 1)) t₁) t₁ :=
      (hξ0 _ hI).mono hsubI
    have heq := (uniqueDiffOn_Icc ht₁ t₁ ⟨ht₁.le, le_rfl⟩).eq_deriv _ hg0 hg1
    have hD1 := hshear _ ⟨ht₁.le, le_rfl⟩ heq.symm
    rw [hStrue _ ⟨ht₁.le, le_rfl⟩ hD1, neg_neg]
    exact hdifft₁.hasDerivAt.hasDerivWithinAt
  refine ⟨hopen, hleft, fun t' ht' ↦ ?_⟩
  rcases eq_or_lt_of_le ht'.1 with h1 | h1
  · rw [← h1]; exact hleft.mono fun y hy ↦ hy.1
  rcases eq_or_lt_of_le ht'.2 with h2 | h2
  · rw [h2]; exact hright
  · exact (hopen t' ⟨h1, h2⟩).hasDerivWithinAt

/-- The drive of the ring stage. Given the carried conditions, the dressed manoeuvre after its
start, the free-window facts (zero tilt and shear, vertical parent, `childZ ∈ [-1, 1]`, `khat` near
1) and a steering rate at most `1/2`, the stage drive `Tower.StageDrive` holds up to `ts`. -/
theorem chainR_drive
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hdm : T'.pl.manStart (k + 1) ≤ ts → DressedManoeuvreRing T' k ts t₁)
    (hwinF : ∀ s ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))),
      T'.pl.tauTilt k s = 0 ∧ T'.pl.Omega k s = 0 ∧ T'.pl.xiN k s = (T'.pl.xiN k s 1) • e 1 ∧
      0 < T'.pl.xiN k s 1 ∧
      0 < inner ℝ (perp (T'.pl.xiN (k + 1) s)) (T'.pl.xiN k s) ∧ -1 ≤ T'.pl.childZ k s ∧
      T'.pl.childZ k s ≤ 1 ∧
      0.993 ≤ T'.pl.khat k s ∧ T'.pl.khat k s ≤ 1.0001)
    (hwinlow : T'.pl.manStart (k + 1) ≤ ts → T.pl.t k + 0.7 / T'.pl.sigmaFlat (k - 1) ≤
      T'.pl.manStart (k + 1))
    (hsteerHalf : ∀ u ∈ Icc (T.pl.t k) ts, |deriv T'.pl.ψ u| ≤ 1 / 2) :
    Tower.StageDrive T.pl T'.pl k ts := by
  obtain ⟨_, hk, _, ht0D, htks, _, _, _, _, hlay, -, -, hψ0, _, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  set ms := T'.pl.manStart (k + 1)
  have hσeq : T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1) := (hlay (k - 1) (by omega)).2.2.2.1
  have hX : Tower.TowerData.entryXOf (k + 1) = 1 := by
    unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hLen := (hcar ts ⟨htks, le_rfl⟩).1.2.2.2.2.2
  have hwinC : ∀ u ∈ Icc (T.pl.t k) (min ts ms),
      -(Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) ≤ T'.pl.childC k u := by
    intro u hu
    have hz := (hwinF u hu).2.2.2.2.2.1
    have hC : T'.pl.childC k u = T'.pl.psi0 (k + 1) * T'.pl.childZ k u := by
      unfold Tower.TowerData.childZ; field_simp
    rw [hX, one_mul, hC]; nlinarith
  refine ⟨fun _ hlt ↦ ?_, fun hms ↦ (hdm hms).2.1, fun hms ↦ (hdm hms).2.2.1 ts ⟨hms, le_rfl⟩, ?_,
    fun hms ↦ (hdm hms).2.2.2.1, fun _ hms ↦ by rw [← hσeq]; exact hwinlow hms, fun u hu ↦
      ⟨fun hum ↦ ?_, fun hum ↦ ?_⟩,
    fun u hu hmsu hslow ↦ ?_, hsteerHalf⟩
  · have h := hLen.1
    rw [min_eq_left hlt.le] at h
    linarith
  · rcases le_or_gt ms ts with hms | hlt
    · exact (hdm hms).2.2.2.2.1 ts ⟨hms, le_rfl⟩
    · exact (hwinF ts ⟨htks, le_min le_rfl hlt.le⟩).2.2.2.2.1
  · exact hwinC u ⟨hu.1, le_min hu.2 hum.le⟩
  · exact (hdm (hum.trans hu.2)).2.2.2.2.2.2.2.2.1 u ⟨hum, hu.2⟩
  · exact (hdm (hmsu.trans hu.2)).2.2.2.2.2.2.2.1 u ⟨hmsu, hu.2⟩ hslow

/-- Integrated conjugated shear of the parent: on every carried PDE window where the parent shear
vanishes before the manoeuvre start, `conjFactor k · Omega k` is continuous and its absolute value
integrates to at most `12 / psi0 (k + 1)`. -/
private theorem stage_conjOmega_int_ring
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) :
    ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      TowerEstimates.TowerData.ClassFacts T'.pl k w →
      (∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0) →
      ContinuousOn (T'.pl.Omega k) (Icc (T.pl.t k) w) →
      ContinuousOn (T'.conjFactor k) (Icc (T.pl.t k) w) →
      ContinuousOn (fun u ↦ T'.conjFactor k u * T'.pl.Omega k u) (Icc (T.pl.t k) w) ∧
        ∀ w' ∈ Icc (T.pl.t k) w, ∫ u in (T.pl.t k)..w', |T'.conjFactor k u * T'.pl.Omega k u| ≤
          12 / T'.pl.psi0 (k + 1) := by
  intro w hw _ hpre hcf hwin hΩc hcc
  obtain ⟨_, _, htk, ht0D, _, _, _, _, _, _, -, -, hψ0, _, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hprodC : ContinuousOn (fun u ↦ T'.conjFactor k u * T'.pl.Omega k u) (Icc (T.pl.t k) w) :=
    hcc.mul hΩc
  refine ⟨hprodC, fun w' hw' ↦ ?_⟩
  set ms := T'.pl.manStart (k + 1)
  have hσk0 : 0 ≤ T'.pl.sigmaFlat k := Real.sqrt_nonneg _
  have hexp : Real.exp (1e-7 : ℝ) ≤ 1.001 := by cega
  have hpt : ∀ u ∈ Icc (T.pl.t k) w, |T'.conjFactor k u * T'.pl.Omega k u| ≤
      3.003 * T'.pl.sigmaFlat k := by
    intro u hu
    have hc : |T'.conjFactor k u| ≤ Real.exp 1e-7 := by
      have h := ((hpre u hu).2.2.1 k le_rfl).conj
      rw [abs_le]; constructor
      · linarith [Real.exp_pos (-1e-7 : ℝ), h.1]
      · exact h.2
    have hΩ := hcf.leverClock u ⟨by rw [htk]; exact hu.1, hu.2⟩
    rw [abs_mul, abs_of_nonneg hΩ.1]
    calc |T'.conjFactor k u| * T'.pl.Omega k u ≤
          1.001 * (3.0 * T'.pl.sigmaFlat k) := mul_le_mul (hc.trans hexp) hΩ.2 hΩ.1 (by norm_num)
      _ ≤ 3.003 * T'.pl.sigmaFlat k := by nlinarith [hσk0]
  have hzero : ∀ u ∈ Icc (T.pl.t k) (min w' ms), |T'.conjFactor k u * T'.pl.Omega k u| = 0 := by
    grind
  set p : ℝ := max (T.pl.t k) (min w' ms) with hp
  have hp1 : T.pl.t k ≤ p := le_max_left _ _
  have hp2 : p ≤ w' := max_le hw'.1 (min_le_left _ _)
  have hIcc : Icc (T.pl.t k) w' ⊆ Icc (T.pl.t k) w := Icc_subset_Icc_right hw'.2
  have hint : IntervalIntegrable (fun u ↦ |T'.conjFactor k u * T'.pl.Omega k u|) volume
      (T.pl.t k) w' :=
    ((continuous_abs.comp_continuousOn hprodC).mono hIcc).intervalIntegrable_of_Icc hw'.1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by rw [uIcc_of_le hp1, uIcc_of_le hw'.1]; exact Icc_subset_Icc_right hp2))
    (hint.mono_set (by rw [uIcc_of_le hp2, uIcc_of_le hw'.1]; exact Icc_subset_Icc_left hp1))
  rw [← hsplit]
  have h1 : ∫ u in (T.pl.t k)..p, |T'.conjFactor k u * T'.pl.Omega k u| = 0 := by
    rcases le_or_gt (min w' ms) (T.pl.t k) with hle | hlt
    · have : p = T.pl.t k := max_eq_left hle
      rw [this, intervalIntegral.integral_same]
    · have hpeq : p = min w' ms := max_eq_right hlt.le
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun u hu ↦ by
        rw [uIcc_of_le hp1] at hu; exact hzero u ⟨hu.1, by rw [← hpeq]; exact hu.2⟩)]
      simp
  have h2 : ∫ u in p..w', |T'.conjFactor k u * T'.pl.Omega k u| ≤
      3.003 * T'.pl.sigmaFlat k * (w' - p) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := w')
        (C := 3.003 * T'.pl.sigmaFlat k)
      (f := fun u ↦ |T'.conjFactor k u * T'.pl.Omega k u|) (fun x hx ↦ by
        rw [uIoc_of_le hp2] at hx
        rw [Real.norm_eq_abs, abs_abs]; exact hpt x ⟨hp1.trans hx.1.le, hx.2.trans hw'.2⟩)
    have hnn : 0 ≤ ∫ u in p..w', |T'.conjFactor k u * T'.pl.Omega k u| :=
      intervalIntegral.integral_nonneg hp2 (fun u _ ↦ abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (by linarith : (0 : ℝ) ≤ w' - p)] at hb
    exact hb
  have hlen : T'.pl.sigmaFlat k * (w' - p) ≤ 3.8 / T'.pl.psi0 (k + 1) := by
    rcases le_or_gt w' ms with hle | hlt
    · have : min w' ms = w' := min_eq_left hle
      have hp' : p = w' := by rw [hp, this, max_eq_right hw'.1]
      rw [hp', sub_self, mul_zero]; positivity
    · have hmin : min w' ms = ms := min_eq_right hlt.le
      have hp' : ms ≤ p := by rw [hp, hmin]; exact le_max_right _ _
      have hel := hcf.elapsed.2 (hlt.le.trans hw'.2)
      have h3 : T'.pl.sigmaFlat k * (w' - p) ≤ T'.pl.sigmaFlat k * (w - ms) :=
        mul_le_mul_of_nonneg_left (by linarith [hw'.2]) hσk0
      refine h3.trans ?_
      rw [le_div_iff₀ hψ0]
      nlinarith
  calc (∫ u in (T.pl.t k)..p, |T'.conjFactor k u * T'.pl.Omega k u|) + ∫ u in p..w',
        |T'.conjFactor k u * T'.pl.Omega k u|
      ≤ 0 + 3.003 * T'.pl.sigmaFlat k * (w' - p) := by rw [h1]; linarith [h2]
    _ = 3.003 * (T'.pl.sigmaFlat k * (w' - p)) := by ring
    _ ≤ 3.003 * (3.8 / T'.pl.psi0 (k + 1)) := mul_le_mul_of_nonneg_left hlen (by norm_num)
    _ = (3.003 * 3.8) / T'.pl.psi0 (k + 1) := by ring
    _ ≤ 12 / T'.pl.psi0 (k + 1) := div_le_div_of_nonneg_right (by norm_num) hψ0.le

/-- The primitive form of `stage_conjOmega_int_ring`: a monotone `Λk` with `Λk (t k) = 0`,
derivative `|conjFactor k · Omega k|` and `Λk w ≤ 12 / psi0 (k + 1)`. -/
theorem stage_conjOmega_prim_ring
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) :
    ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      TowerEstimates.TowerData.ClassFacts T'.pl k w →
      (∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0) →
      ContinuousOn (T'.pl.Omega k) (Icc (T.pl.t k) w) →
      ContinuousOn (T'.conjFactor k) (Icc (T.pl.t k) w) →
      ∃ Λk : ℝ → ℝ, MonotoneOn Λk (Icc (T.pl.t k) w) ∧ Λk (T.pl.t k) = 0 ∧
        (∀ u ∈ Icc (T.pl.t k) w, HasDerivWithinAt Λk |T'.conjFactor k u *
          T'.pl.Omega k u| (Icc (T.pl.t k) w) u) ∧
        Λk w ≤ 12 / T'.pl.psi0 (k + 1) := by
  intro w hw hcar hpre hcf hwin hΩc hcc
  obtain ⟨hC, hI⟩ := stage_conjOmega_int_ring K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext aPrevNext hD c T' t₁ hrun
    w hw hcar hpre hcf hwin hΩc hcc
  set f : ℝ → ℝ := fun u ↦ |T'.conjFactor k u * T'.pl.Omega k u|
  have hfC : ContinuousOn f (Icc (T.pl.t k) w) := continuous_abs.comp_continuousOn hC
  have hf0 : ∀ u, 0 ≤ f u := fun u ↦ abs_nonneg _
  refine ⟨fun u ↦ ∫ v in (T.pl.t k)..u, f v, ?_, by simp, ?_, hI w ⟨hw.1, le_rfl⟩⟩
  · intro a ha b' hb hab
    change ∫ v in (T.pl.t k)..a, f v ≤ ∫ v in (T.pl.t k)..b', f v
    have hia : IntervalIntegrable f volume (T.pl.t k) a :=
      (hfC.mono (Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc ha.1
    have hab' : IntervalIntegrable f volume a b' :=
      (hfC.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_add_adjacent_intervals hia hab']
    have : 0 ≤ ∫ v in a..b', f v := intervalIntegral.integral_nonneg hab (fun u _ ↦ hf0 u)
    linarith
  · intro u hu
    have hint : IntervalIntegrable f volume (T.pl.t k) u :=
      (hfC.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1
    have hmeas : StronglyMeasurableAtFilter f (𝓝[Icc (T.pl.t k) w] u) volume :=
      hfC.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u
    have hcont : ContinuousWithinAt f (Icc (T.pl.t k) w) u := hfC u hu
    have : Fact (u ∈ Icc (T.pl.t k) w) := ⟨hu⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont

end Chain
end Tower
end EulerBlowup.Ring
