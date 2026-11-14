/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.TowerData.RunClass.Basic

/-!
# Transport of ring states

A ring state through stage `k` passes to any tower that agrees with it through stage `k`, for local
partial differential equation predicates (`stateR_transport`): the schedule, the base, the control,
the site and node records are read off the agreement one by one. The stage runs, the stage records
and the hypotheses of the stage system are in `EulerBlowup.TowerData.RunClass.Basic`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer

/-- A ring state through stage `k` passes to any tower that agrees with it through stage `k`, for
local PDE predicates. -/
theorem stateR_transport {g : RingGeom} {κc : ℝ} {Pr : Profiles} (pde : PDEIface g κc Pr)
    (hloc : pde.IsLocal) (Cn : ℝ → ℝ)
    (T T' : TowerData g κc Pr) (k : ℕ) (hA : T.AgreesUpTo T' k) (hS : T.State pde Cn k) :
      T'.State pde Cn k := by
  obtain ⟨hSR, hPDE⟩ := hS
  obtain ⟨hsc, hsched, hvs, hbase, hctl, hsite, hclk, hstrain, hkin, hincrC, hincrAL, hsweep⟩ :=
    Tower.state_transport_aux_dict T.pl T'.pl k hA.pl hSR.hk hSR.t_zero hSR.t_mono
  have hk := hSR.hk
  have hmonoT : ∀ a b, a ≤ b → b ≤ k → T.pl.t a ≤ T.pl.t b := fun a b hab hbk ↦
    (hSR.t_mono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  have ht : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i := fun i hi ↦ (hsc i hi).1
  have hman : ∀ i, i ≤ k → T'.pl.manStart i = T.pl.manStart i := fun i hi ↦ (hsc i hi).2.1
  have hP : ∀ i, i ≤ k → T'.pl.P i = T.pl.P i := fun i hi ↦ (hsc i hi).2.2.1
  have hN : ∀ i, i ≤ k → T'.pl.N i = T.pl.N i := fun i hi ↦ (hsc i hi).2.2.2.1
  have hAflat : ∀ i, i ≤ k → T'.pl.Aflat i = T.pl.Aflat i := fun i hi ↦ (hsc i hi).2.2.2.2.1
  have hfrakA : ∀ i, i ≤ k → T'.pl.frakA i = T.pl.frakA i := fun i hi ↦ (hsc i hi).2.2.2.2.2.1
  have hrho : ∀ i, i ≤ k → T'.pl.rho i = T.pl.rho i := fun i hi ↦ (hsc i hi).2.2.2.2.2.2.1
  have hσ : ∀ i, i ≤ k → T'.pl.sigmaFlat i = T.pl.sigmaFlat i :=
    fun i hi ↦ (hsc i hi).2.2.2.2.2.2.2.1
  have hψ0 : ∀ i, i ≤ k → T'.pl.psi0 i = T.pl.psi0 i := fun i hi ↦ (hsc i hi).2.2.2.2.2.2.2.2.1
  have htIn : ∀ i, i ≤ k + 1 → T'.pl.tIn i = T.pl.tIn i := fun i hi ↦ (hsched i hi).2
  have htIn_le : ∀ i, i ≤ k + 1 → T.pl.tIn i ≤ T.pl.t k :=
    fun i hi ↦ hmonoT (i - 1) k (by omega) le_rfl
  have hψ : ∀ t', t' ≤ T.pl.t k → T'.pl.ψ t' = T.pl.ψ t' := fun t' ht' ↦ (hctl t' ht').1
  have htk : T'.pl.t k = T.pl.t k := ht k le_rfl
  have ht0 : 0 ≤ T.pl.t k := by have h := hmonoT 0 k (Nat.zero_le _) le_rfl; rwa [hSR.t_zero] at h
  have hman_le : ∀ m, 1 ≤ m → m ≤ k → T.pl.manStart m ≤ T.pl.t k := fun m hm1 hmk ↦
    ((hSR.man_mem m hm1 hmk).2.le).trans (hmonoT m k hmk le_rfl)
  have hψset : EqOn T'.pl.ψ T.pl.ψ (Icc 0 (T.pl.t k)) := fun t' ht' ↦ hψ t' ht'.2
  have hmonoK : ∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k := fun i hi ↦ hmonoT i k hi le_rfl
  have hxc : ∀ t', t' ≤ T.pl.t k → T'.xc t' = T.xc t' := hA.site
  have hbetaL : ∀ i, i ≤ k → T'.betaL i = T.betaL i := fun i hi ↦ by
    unfold Tower.TowerData.betaL; rw [hP i hi]
  have hgaugeL : ∀ i, i ≤ k → T'.gaugeL Cn i = T.gaugeL Cn i := fun i hi ↦ by
    unfold Tower.TowerData.gaugeL; rw [hP i hi]
  have hxcDot : ∀ u, u ≤ T.pl.t k → T'.xcDot u = T.xcDot u := by
    intro u hu
    rcases eq_or_lt_of_le hu with h | h
    · rw [h]; exact hA.site_deriv
    · unfold Tower.TowerData.xcDot nodeVel
      refine Filter.EventuallyEq.derivWithin_eq ?_ (hxc u hu)
      exact (Filter.eventuallyEq_of_mem (Iic_mem_nhds h) fun y hy ↦ hxc y hy).filter_mono
          nhdsWithin_le_nhds
  have hnodeRel : ∀ m, m ≤ k → ∀ u, u ≤ T.pl.t k → T'.nodeRel m u = T.nodeRel m u :=
    fun m hm u hu ↦ by
    unfold Tower.TowerData.nodeRel; rw [hA.nodes m hm u hu, hxc u hu]
  have hvNode : ∀ m, m ≤ k → ∀ u, u ≤ T.pl.t k → T'.vNode m u = T.vNode m u := fun m hm u hu ↦ by
    unfold Tower.TowerData.vNode; rw [hnodeRel m hm u hu, (hA.pl.fields m hm u hu).2.2.1]
  have hNprime : ∀ m, m ≤ k → ∀ u, u ≤ T.pl.t k → T'.Nprime m u = T.Nprime m u := fun m hm u hu ↦ by
    unfold Tower.TowerData.Nprime; rw [(hsite m hm u hu).2.1]
  have hxiHat : ∀ m, m ≤ k → ∀ u, u ≤ T.pl.t k → T'.xiHat m u = T.xiHat m u := fun m hm u hu ↦ by
    unfold Tower.TowerData.xiHat; rw [hNprime m hm u hu, (hsite m hm u hu).2.1]
  have hnode' : ∀ m, m ≤ k + 1 → ∀ u, u ≤ T.pl.t k → (m ≤ k ∨ u = T.pl.t k) →
      T'.node m u = T.node m u := by
    intro m hm u hu h
    rcases Nat.lt_or_ge m (k + 1) with hlt | hge
    · exact hA.nodes m (by omega) u hu
    · have hmk : m = k + 1 := by omega
      rcases h with h | h
      · omega
      · subst hmk; rw [h]; exact hA.node_succ
  have hsepVec : ∀ m, m ≤ k → ∀ u, u ≤ T.pl.t k → (m + 1 ≤ k ∨ u = T.pl.t k) →
      T'.sepVec m u = T.sepVec m u :=
    fun m hm u hu h ↦ by
    unfold Tower.TowerData.sepVec; rw [hA.nodes m hm u hu, hnode' (m + 1) (by omega) u hu h]
  have hsepPerp : ∀ m, m ≤ k → ∀ u, u ≤ T.pl.t k → (m + 1 ≤ k ∨ u = T.pl.t k) →
      T'.sepPerp m u = T.sepPerp m u :=
    fun m hm u hu h ↦ by
    unfold Tower.TowerData.sepPerp; rw [hxiHat m hm u hu, hsepVec m hm u hu h]
  have hWlt : ∀ m, m ≤ k → ∀ u, u ≤ T.pl.t k → T'.Wlt m u = T.Wlt m u := fun m hm u hu ↦ by
    funext x
    unfold Tower.TowerData.Wlt Tower.TowerData.omStS
    rw [(hA.steer u hu).2, hxc u hu]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [(hA.pl.fields i (by have := Finset.mem_range.1 hi; omega) u hu).2.1]
  have hGamFlat : ∀ m, m ≤ k → ∀ u, u ≤ T.pl.t k → T'.GamFlat m u = T.GamFlat m u :=
    fun m hm u hu ↦ by
    funext x
    unfold Tower.TowerData.GamFlat Tower.TowerData.GamBarS
    rw [hA.gamBar, hxc u hu]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [(hA.pl.fields i (by have := Finset.mem_range.1 hi; omega) u hu).1]
  have hVtil : ∀ m, m ≤ k → ∀ u, u ≤ T.pl.t k → T'.Vtil m u = T.Vtil m u := fun m hm u hu ↦ by
    funext x
    unfold Tower.TowerData.Vtil Tower.TowerData.Vlt Tower.TowerData.vStS
    rw [(hA.steer u hu).1, hxc u hu, hxcDot u hu]
    congr 2
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [(hA.pl.fields i (by have := Finset.mem_range.1 hi; omega) u hu).2.2.1]
  refine ⟨?_, ?_⟩
  · exact {
      hk := hk
      t_zero := by rw [ht 0 (Nat.zero_le _)]; exact hSR.t_zero
      t_mono := fun a ha b hb hab ↦ by
        change T'.pl.t a < T'.pl.t b
        rw [ht a (by simpa using ha), ht b (by simpa using hb)]; exact hSR.t_mono ha hb hab
      man_mem := fun m hm1 hmk ↦ by
        rw [hman m hmk, ht (m - 1) (by omega), ht m hmk]; exact hSR.man_mem m hm1 hmk
      S1_sign := by
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · rw [htk, (hsite i hi.le _ le_rfl).2.2.2.2.1]; exact hSR.S1_sign.1 i hi
        · rw [htk, (hsite k le_rfl _ le_rfl).2.2.2.2.1]; exact hSR.S1_sign.2
      S1_vertical := by rw [htk, (hsite k le_rfl _ le_rfl).2.2.2.2.2.2.1]; exact hSR.S1_vertical
      S1_order := fun i hi ↦ by
        rw [htk, (hclk i hi).2 _ le_rfl |>.2, (hsite 0 (Nat.zero_le _) _ le_rfl).2.2.2.2.2.1,
          (hsite k le_rfl _ le_rfl).2.2.2.2.2.1]
        exact hSR.S1_order i hi
      S2_land := fun m hm ↦ by
        rw [ht (m + 1) (by omega), ((hclk m hm).2 _ (hmonoT (m + 1) k (by omega) le_rfl)).1]
        exact hSR.S2_land m hm
      S2_incr := fun m hm t' ht' ↦ by
        rw [ht (m + 1) (by omega), htk] at ht'
        rw [ht (m + 1) (by omega), ((hclk m hm).2 t' ht'.2).1,
          ((hclk m hm).2 _ (hmonoT (m + 1) k (by omega) le_rfl)).1,
          Finset.sum_congr rfl fun k' hk' ↦ hincrC m k' (by omega)
            (by have := (Finset.mem_Ico.1 hk').2; omega)]
        exact hSR.S2_incr m hm t' ht'
      S3_land := fun m hm ↦ by
        rw [ht (m + 1) (by omega), ((hclk m hm).2 _ (hmonoT (m + 1) k (by omega) le_rfl)).2,
            hψ0 (m + 1) (by omega)]
        exact hSR.S3_land m hm
      S3_lower := fun m hm t' ht' ↦ by
        rw [ht (m + 1) (by omega), htk] at ht'
        rw [((hclk m hm).2 t' ht'.2).2, hψ0 (m + 1) (by omega)]
        exact hSR.S3_lower m hm t' ht'
      S3_mono := fun m hm t' ht' t'' ht'' ↦ by
        rw [ht (m + 1) (by omega), htk] at ht'
        rw [ht (m + 1) (by omega)] at ht''
        rw [((hclk m hm).2 t' ht'.2).2, ((hclk m hm).2 t'' (ht''.2.trans ht'.2)).2,
            hψ0 (m + 1) (by omega)]
        exact hSR.S3_mono m hm t' ht' t'' ht''
      S4_grad := fun m hm t' ht' ↦ by
        rw [ht m hm, htk] at ht'
        rw [(hsite m hm t' ht'.2).2.2.2.1, hAflat m hm,
          Finset.sum_congr rfl fun k' hk' ↦
            (hincrAL m k' hm (by have := (Finset.mem_Ico.1 hk').2; omega)).1]
        exact hSR.S4_grad m hm t' ht'
      S5_amp := fun m hm t' ht' ↦ by
        rw [ht m hm, htk] at ht'
        rw [ht m hm, (hsite m hm t' ht'.2).2.2.1,
            (hsite m hm _ (hmonoT m k hm le_rfl)).2.2.1, hN m hm,
          hgaugeL m hm]
        exact hSR.S5_amp m hm t' ht'
      Aflat_pos := fun m hm ↦ by rw [hAflat m hm]; exact hSR.Aflat_pos m hm
      Theta_ne := fun m hm ↦ by
        rw [ht m hm, (hsite m hm _ (hmonoT m k hm le_rfl)).2.2.1]; exact hSR.Theta_ne m hm
      S6_strain := fun m hm1 hmk ↦ by
        rw [htIn m (by omega), htk,
            hstrain m (by omega) _ _ (htIn_le m (by omega)) le_rfl, hψ0 m hmk,
          Finset.sum_congr rfl fun k' hk' ↦
            (hincrAL m k' hmk (by have := (Finset.mem_Ico.1 hk').2; omega)).2]
        exact hSR.S6_strain m hm1 hmk
      W3_stretch := fun m hm1 hmk ↦ by
        rw [hψ0 m hmk, ht m hmk, (hsite m hmk _ (hmonoT m k hmk le_rfl)).1];
            exact hSR.W3_stretch m hm1 hmk
      stretch_mono := fun m hm1 hmk s hs u hu ↦ by
        rw [ht m hmk, htk] at hs
        rw [htk] at hu
        rw [(hsite m hmk s hs.2).2.1, (hsite m hmk u hu.2).2.1]
        exact hSR.stretch_mono m hm1 hmk s hs u hu
      sched := fun m hm1 hmk ↦ by
        rw [hP m hmk, (hsched m (by omega)).1, hman m hmk,
          (hsite (m - 1) (by omega) _ (hman_le m hm1 hmk)).2.2.2.1]
        exact hSR.sched m hm1 hmk
      ramp_end := fun m hm1 hmk ↦ by
        rw [htIn m (by omega), hN (m - 1) (by omega), ht m hmk]; exact hSR.ramp_end m hm1 hmk
      lever_tilt := fun m hm t' ht' ↦ by
        rw [ht m (by omega), ht (m + 1) hm] at ht'
        rw [hman (m + 1) hm,
            (hsite m (by omega) t' (ht'.2.trans (hmonoT (m + 1) k hm le_rfl))).2.2.2.2.2.2.2.1,
          hψ0 (m + 1) hm]
        exact hSR.lever_tilt m hm t' ht'
      S9_sup := fun t' ht' ↦ by
        rw [htk] at ht'
        rw [hψ t' ht'.2, Finset.sum_congr rfl fun j hj ↦ by
          rw [(hsched j (by have := (Finset.mem_Icc.1 hj).2; omega)).1,
            hfrakA (j - 1) (by have := (Finset.mem_Icc.1 hj).2; omega)]]
        exact hSR.S9_sup t' ht'
      S7_rho := fun i hi1 hik ↦ by rw [hrho i hik]; exact hSR.S7_rho i hi1 hik
      S7_rho1 := by rw [hrho 1 hk, hbase]; exact hSR.S7_rho1
      S7_gap := fun i hi2 hik ↦ by
        rw [hfrakA (i - 1) (by omega), hrho i hik]; exact hSR.S7_gap i hi2 hik
      S7_base := by rw [hbase]; exact hSR.S7_base
      S7_sweep := by
        rw [hsweep, htk, ((hclk (k - 1) (by omega)).2 _ le_rfl).1]; exact hSR.S7_sweep
      S7_gauge := fun n hn1 hnk ↦ by
        rw [hP (n + 1) hnk, hrho n (by omega), hN (n + 1) hnk, hN n (by omega),
            hP n (by omega), hfrakA n (by omega)]
        exact hSR.S7_gauge n hn1 hnk
      S9_smooth := by rw [htk]; exact hSR.S9_smooth.congr fun t' ht' ↦ hψ t' ht'.2
      S9_vel := fun t' ht' ↦ by
        rw [htk] at ht' ⊢
        rw [derivWithin_congr hψset (hψ t' ht'.2)]; exact hSR.S9_vel t' ht'
      S9_half := by
        rw [htk, derivWithin_congr hψset (hψ _ le_rfl)]; exact hSR.S9_half
      S9_rest := by
        rw [htk, hψ 0 ht0, derivWithin_congr hψset (hψ 0 ht0)]; exact hSR.S9_rest
      abs_Om0_le := fun t' ht' ↦ by
        rw [htk] at ht'
        rw [(hctl t' ht'.2).2, hbase]; exact hSR.abs_Om0_le t' ht'
      lengths := fun j hj1 hjk ↦ by
        rw [ht (j + 1) hjk, ht j (by omega), hvs j (by omega)]; exact hSR.lengths j hj1 hjk
      dur1 := by rw [ht 1 hk, hman 1 hk, hψ0 1 hk, hbase]; exact hSR.dur1
      man_dur := fun m hm1 hmk ↦ by
        rw [ht (m + 1) hmk, hman (m + 1) hmk, hψ0 (m + 1) hmk, hσ m (by omega)];
            exact hSR.man_dur m hm1 hmk
      beta_dyadic := fun i j hi1 hij hjk ↦ by
        rw [hP i (by omega), hP j hjk]; exact hSR.beta_dyadic i j hi1 hij hjk
      S7_dtot := by
        rw [htk]
        have hI : T'.dTot 0 (T.pl.t k) = T.dTot 0 (T.pl.t k) := by
          unfold Tower.TowerData.dTot
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          rw [uIcc_of_le ht0] at hu
          show ‖T'.xcDot u‖ = ‖T.xcDot u‖
          rw [hxcDot u hu.2]
        rw [hI, hN 1 hk, hbetaL 1 hk, hgaugeL 1 hk]
        exact hSR.S7_dtot
      xc_zero := by rw [hxc 0 ht0]; exact hSR.xc_zero
      xc_smooth := by rw [htk]; exact hSR.xc_smooth.congr fun t' ht' ↦ hxc t' ht'.2
      node_base := by rw [hA.nodes 0 (Nat.zero_le _) 0 ht0]; exact hSR.node_base
      node_ins := fun j hj1 hjk ↦ by
        rw [htIn j hjk, hnode' j hjk _ (htIn_le j hjk) (by
          rcases Nat.lt_or_ge j (k + 1) with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by rw [show j = k + 1 by omega]; simp [Tower.TowerData.tIn])),
          hxc _ (htIn_le j hjk)]; exact hSR.node_ins j hj1 hjk
      S9_slowPark := fun m hm1 hmk ↦ by
        have hAg := (hsite (m - 1) (by omega) _ (hman_le m hm1 hmk)).2.2.2.1
        have e : T'.pl.slow (m - 1) (T'.pl.t m) = T.pl.slow (m - 1) (T.pl.t m) := by
          unfold Tower.TowerData.slow
          rw [show m - 1 + 1 = m by omega, ht m hmk, hman m hmk, hψ0 m hmk, hAg]
        rw [e]; exact hSR.S9_slowPark m hm1 hmk }
  · refine ⟨fun m hm1 hmk ↦ ?_, fun m hm1 hmk r hr ↦ ?_, fun m hm1 hmk ↦ ?_, fun m hm1 hmk ↦ ?_,
      fun m hm1 hmk ↦ ?_, ?_, fun m hm1 hmk ↦ ?_, fun m hm1 hmk ↦ ?_, fun m hm ↦ ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hPDE.recipes m hm1 hmk
      rw [htk]
      exact ⟨hloc.stagePDE T T' k hA hmonoK Cn m hmk _ le_rfl h1,
          hloc.sizes T T' k hA hmonoK Cn m hmk _ le_rfl h2,
        hloc.forceOK T T' k hA hmonoK m hmk _ le_rfl h3⟩
    · rw [htk]
      exact hloc.carriedPiece T T' k hA hmonoK Cn m hmk r _ le_rfl (hPDE.carried m hm1 hmk r hr)
    · obtain ⟨hAw, hΩ, hst, hdef⟩ := hPDE.L m hm1 hmk
      refine ⟨fun u hu hg ↦ ?_, fun u hu hg ↦ ?_, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
      · rw [htIn m (by omega), htk] at hu
        rw [ht m hmk] at hg
        rw [hAflat m hmk, (hsite m hmk u hu.2).2.2.2.1]; exact hAw u hu hg
      · rw [htIn m (by omega), htk] at hu
        rw [ht m hmk] at hg
        rw [(hsite m hmk u hu.2).2.2.2.2.1, hσ m hmk]; exact hΩ u hu hg
      · rw [htIn m (by omega), htk] at hu
        rw [(hsite m hmk u hu.2).2.1, hP m hmk, hN m hmk]; exact hst u hu
      · rw [htIn m (by omega), htk] at hu hv
        rw [(hkin m hmk u hu.2 v hv.2).1, hP m hmk]; exact hdef u hu v hv
    · obtain ⟨hv, hvn, hvnf, hsn, hsp, hdm⟩ := hPDE.Lnode m hm1 hmk
      refine ⟨fun hpk u hu ↦ ?_, fun hpk u hu ↦ ?_, fun hpk u hu ↦ ?_, fun u hu hg ↦
          ?_, fun u hu hg ↦ ?_,
        fun u hu ↦ ?_⟩ <;> rw [htIn m (by omega), htk] at hu
      · rw [ht m hmk, htk] at hpk
        rw [hvNode m hmk u hu.2, hσ m hmk, hN m hmk, hbetaL m hmk, hgaugeL m hmk]; exact hv hpk u hu
      · rw [ht m hmk, htk] at hpk
        rw [hxiHat m hmk u hu.2, hvNode m hmk u hu.2, hσ m hmk, hN m hmk,
            hbetaL m hmk, hgaugeL m hmk]
        exact hvn hpk u hu
      · rw [ht m hmk, htk] at hpk
        rw [hxiHat m hmk u hu.2, hvNode m hmk u hu.2, hσ m hmk, hN m hmk,
            hbetaL m hmk, hgaugeL m hmk]
        exact hvnf hpk u hu
      · rw [htIn (m + 1) (by omega)] at hg
        have hdisj : m + 1 ≤ k ∨ u = T.pl.t k := by
          rcases Nat.lt_or_ge (m + 1) (k + 1) with h | h
          · exact Or.inl (by omega)
          · right
            have hg2 := hg
            rw [show m + 1 = k + 1 by omega] at hg2
            have hg' : T.pl.t k ≤ u := by simpa [Tower.TowerData.tIn] using hg2
            exact le_antisymm hu.2 hg'
        rw [hNprime m hmk u hu.2, hsepPerp m hmk u hu.2 hdisj, hN m hmk,
            hbetaL m hmk, hgaugeL m hmk]
        exact hsn u hu hg
      · rw [htIn (m + 1) (by omega)] at hg
        have hdisj : m + 1 ≤ k ∨ u = T.pl.t k := by
          rcases Nat.lt_or_ge (m + 1) (k + 1) with h | h
          · exact Or.inl (by omega)
          · right
            have hg2 := hg
            rw [show m + 1 = k + 1 by omega] at hg2
            have hg' : T.pl.t k ≤ u := by simpa [Tower.TowerData.tIn] using hg2
            exact le_antisymm hu.2 hg'
        rw [hsepVec m hmk u hu.2 hdisj, hN m hmk, hbetaL m hmk, hgaugeL m hmk]
        exact hsp u hu hg
      · rw [hnodeRel m hmk u hu.2, hN m hmk, hbetaL m hmk, hgaugeL m hmk]; exact hdm u hu
    · obtain ⟨hw, hsw, hve, hcu⟩ := hPDE.Ljets m hm1 hmk
      refine ⟨fun u hu j hj ↦ ?_, fun u hu j hj ↦ ?_, fun u hu j hj i ↦ ?_, fun u hu ↦ ?_⟩ <;>
        rw [htIn m (by omega), htk] at hu
      · rw [hP m hmk] at hj
        rw [hWlt m hmk u hu.2, hgaugeL m hmk]; exact hw u hu j hj
      · rw [hP m hmk] at hj
        rw [hGamFlat m hmk u hu.2, hgaugeL m hmk]; exact hsw u hu j hj
      · rw [hP m hmk] at hj
        rw [hVtil m hmk u hu.2, hgaugeL m hmk]; exact hve u hu j hj i
      · rw [(hA.pl.fields m hmk u hu.2).2.2.2, hgaugeL m hmk]; exact hcu u hu
    · obtain ⟨hv, hsp, hdist⟩ := hPDE.Lnode0
      refine ⟨fun u hu ↦ ?_, fun u hu hg ↦ ?_, fun u hu ↦ ?_⟩ <;> rw [htk] at hu
      · rw [hvNode 0 (Nat.zero_le _) u hu.2, (hctl u hu.2).2, hN 1 hk,
            hbetaL 1 hk, hgaugeL 1 hk]; exact hv u hu
      · rw [htIn 1 (by omega)] at hg
        have hdisj : 0 + 1 ≤ k ∨ u = T.pl.t k := by omega
        rw [hsepVec 0 (Nat.zero_le _) u hu.2 hdisj, hN 1 hk, hbetaL 1 hk, hgaugeL 1 hk];
            exact hsp u hu hg
      · rw [hnodeRel 0 (Nat.zero_le _) u hu.2, hN 1 hk, hbetaL 1 hk, hgaugeL 1 hk]; exact hdist u hu
    · obtain ⟨C, hC0, hCg, hH1, hH2⟩ := hPDE.H1own m hm1 hmk
      have htm : T.pl.t m ≤ T.pl.t k := hmonoT m k hmk le_rfl
      refine ⟨C, hC0, by rw [hP m hmk]; exact hCg, fun s hs u hu ↦ ?_, fun s hs u hu ↦ ?_⟩
      · rw [htIn m (by omega), ht m hmk] at hs
        rw [ht m hmk] at hu
        rw [(hkin m hmk s (hs.2.trans htm) u (hu.2.trans htm)).2,
          (hsite m hmk s (hs.2.trans htm)).2.2.2.2.2.2.2.2.1,
            (hsite m hmk u (hu.2.trans htm)).2.2.2.2.2.2.2.2.1]
        exact hH1 s hs u hu
      · rw [htIn m (by omega), htk] at hs
        rw [htk] at hu
        rw [(hkin m hmk s hs.2 u hu.2).2, (hsite m hmk s hs.2).2.2.2.2.2.2.2.2.1,
            (hsite m hmk u hu.2).2.2.2.2.2.2.2.2.1]
        exact hH2 s hs u hu
    · obtain ⟨tv, h1, h2, h3, h4, h5, h6, h7⟩ := hPDE.birth m hm1 hmk
      have htm : T.pl.t m ≤ T.pl.t k := hmonoT m k hmk le_rfl
      have hre : T.pl.tIn m + (T.pl.N (m - 1))⁻¹ ≤ T.pl.t m := hSR.ramp_end m hm1 hmk
      refine ⟨tv, by rw [htIn m (by omega)]; exact h1, by rw [ht m hmk]; exact h2, fun t' ht' ↦
          ?_, ?_, fun t' ht' ↦ ?_, ?_, ?_⟩
      · rw [htIn m (by omega), hN (m - 1) (by omega)] at ht'
        rw [htIn m (by omega),
            (hkin m hmk _ (htIn_le m (by omega)) t' (ht'.2.trans (hre.trans htm))).2]
        exact h3 t' ht'
      · rw [ht m hmk]
        exact h4.congr fun t' ht' ↦ ((hsite m hmk t' (ht'.2.trans htm)).2.2.2.2.2.2.2.2.1).symm
      · rw [ht m hmk] at ht'
        rw [(hsite m hmk t' (ht'.2.le.trans htm)).2.2.2.2.2.2.2.2.2]; exact h5 t' ht'
      · rw [ht m hmk, (hsite m hmk _ htm).2.2.2.2.2.2.2.2.2]; exact h6
      · rw [hP m hmk, ht m hmk, (hsite m hmk _ htm).2.2.2.2.2.2.2.2.1]; exact h7
    · obtain ⟨htilt⟩ := hPDE.abandoned m hm
      refine ⟨fun u hu ↦ ?_⟩
      rw [ht (m + 1) hm, htk] at hu
      rw [(hsite m (by omega) u hu.2).2.2.2.2.2.2.2.1, hψ0 (m + 1) hm]
      exact htilt u hu

end Tower
end EulerBlowup.Ring
