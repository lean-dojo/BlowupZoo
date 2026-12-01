/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.Evolution.PDE.BackgroundRows.Propagators
import EulerBlowup.StageStep.NextStage.CentreRows.GrowingNode
import Mathlib.Analysis.Complex.ExponentialBounds

public import EulerBlowup.StageStep.NextStage.ChainPde
import CAS.CEGA

/-!
# The recipe hypotheses of the growing layer

The growing child satisfies its recipe hypotheses at a time `w` of the stage, and its size bounds
once it has landed (`pdeR_growing_ring`), whenever the carried facts, the rows of the older layers
and the H2 bounds of the child hold on `[t k, w]`.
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

/-- Size bounds of a layer `m` once it has parked: from the regularity of its layer velocity and the
ramp facts, the layer satisfies `StageSizesAtRing` at `w`. -/
private theorem pdeR_growing_ring_s_asm_4_aux_sizes (Cr : ℝ → ℝ) (T' : TowerData g κc Pr)
    (m : ℕ) (w : ℝ)
    (hCr : 0 ≤ Cr (T'.pl.P m).β)
    (hthr : NthrRingOf g K hK Pr (T'.pl.P m).β (Cr (T'.pl.P m).β) χ₀ hχ ≤ (T'.pl.P m).N)
    (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m w)) (hKin : T'.IsKinOnRing m w R)
    (hθ : ∀ t' ∈ Icc (T'.pl.tIn m) w, ∀ x, T'.pl.θL m t' x =
      Layer.gamLayer Pr (T'.pl.P m) R (T'.pl.N (m - 1)) t' (x - T'.nodeRel m t'))
    (hω : ∀ t' ∈ Icc (T'.pl.tIn m) w, ∀ x,
      T'.pl.omL m t' x = Layer.omegaLayerR Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ t'
        (x - T'.nodeRel m t'))
    (hu : ∀ t' ∈ Icc (T'.pl.tIn m) w, ∀ x,
      T'.pl.uL m t' x = Layer.vLayer K Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ t'
        (x - T'.nodeRel m t'))
    (hσn : T'.pl.t m ≤ w → Layer.sigmaNext κc Pr (T'.pl.P m) R (T'.pl.N (m - 1))
      (T'.pl.t m) = T'.pl.sigmaFlat m)
    (hΩ : 1 ≤ m → ∀ t' ∈ Icc (T'.pl.tIn m) w,
      T'.pl.Omega m t' = Tower.TowerData.sgnAmp * Real.exp (-(T'.nbg m w).imu t') *
        R.Omega (T'.pl.P m).N (Layer.ramp Pr (T'.nbg m w) (T'.pl.N (m - 1)))
          (T'.pl.P m).thetaSeed t')
    (hsm : ∀ t' ∈ Icc (T'.pl.tIn m) w,
      ContDiff ℝ ∞ (Layer.gamLayer Pr (T'.pl.P m) R (T'.pl.N (m - 1)) t') ∧
      ContDiff ℝ ∞ (Layer.omegaLayerR Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ t') ∧
      ContDiffOn ℝ ∞ (Layer.vLayer K Pr (T'.pl.P m) R (T'.pl.N (m - 1)) χ₀ t')
        (Layer.halfPlaneN g ((T'.nbg m w).xc t')))
    (Kc : S4Const) (hH : Layer.RecipeHyp (T'.pl.P m) R Kc (T'.pl.N (m - 1)) (Cr (T'.pl.P m).β))
    (hGl : Layer.S4GlobalHypRing (T'.nbg m w) (T'.pl.P m) Kc) (hAmp : Layer.AmpBound (T'.pl.P m) R)
    (tv δ : ℝ)
    (hRtil : ∀ t ∈ Icc (T'.nbg m w).tIn (T'.nbg m w).τ, t ≤ (T'.nbg m w).tIn + (T'.pl.N (m - 1))⁻¹ →
      ‖R.Rtil t (T'.nbg m w).tIn‖ ≤ Real.exp 3)
    (hsel : Layer.HabSelDip R tv (T'.pl.t m) δ)
    (hΛ : Layer.ReadsOffLambdaR (T'.pl.P m) R (T'.pl.t m))
    (hgap : (T'.pl.N (m - 1))⁻¹ ≤ 2 / (T'.nbg m w).sigma κc)
    (hramp : (T'.nbg m w).tIn + (T'.pl.N (m - 1))⁻¹ ≤ T'.pl.t m) (hpark : T'.pl.t m ≤ w) :
    T'.StageSizesAtRing K hK χ₀ hχ Cr m w := by
  set β := (T'.pl.P m).β
  have hmax : max (Cr β) 0 = Cr β := max_eq_left hCr
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Layer.exists_stageOutputRing g K hK Pr β (max (Cr β) 0) (le_max_right (Cr β) 0) χ₀ hχ)))
  have hout : Layer.StageOutputRing K Pr (T'.pl.P m) (T'.nbg m w) R (T'.pl.N (m - 1))
      χ₀ tv (T'.pl.t m)
      (CszRingOf g K hK Pr β (Cr β) χ₀ hχ) (CshRingOf g K hK Pr β (Cr β) χ₀ hχ) := by
    have h := hspec (T'.pl.P m) rfl hthr R Kc (T'.pl.N (m - 1)) tv (T'.pl.t m) δ
        (by rw [hmax]; exact hH) hGl hAmp hRtil hsel hΛ
      hgap hramp hpark
    exact h
  exact ⟨R, hKin, tv, hout, hσn, hΩ, hθ, hω, hu, hsm⟩

section PotTwoRun
variable {c : Tower.ControlMember Tower.flatScheme} {T' : TowerData g κc Pr} {t₁ ts : ℝ}
  (hhyps : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
    (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
  (hrunP : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁)
  (hts_mem : ts ∈ Icc (T.pl.t k) t₁)
  (hcarried : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
  (hlamAdm : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
    Real.log ((T'.pl.P (k + 1)).N) ∧
    T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
    Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
    T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β))
  (hlogN4c : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j))
  (hlower1 : ∀ j, 1 ≤ j → j < k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts ∧
    (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' j ts ∧
    (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
include hrunP hts_mem

include hhyps in
/-- Times of the growing-layer argument: `t k` of the run is the tower time, the child is born then,
and `0 ≤ t k ≤ ts ≤ t₁`. -/
private theorem pdeR_growing_ring_s_pot_8_aux_ra_s_pot_2_aux_ts0 :
    T'.pl.t k = T.pl.t k ∧ T'.pl.tIn (k + 1) = T.pl.t k ∧ 0 ≤ T.pl.t k ∧
    T.pl.t k ≤ ts ∧ ts ≤ t₁ := by
  obtain ⟨hag, -⟩ := (id hrunP)
  have htk : T'.pl.t k = T.pl.t k := (hag.pl.times k le_rfl).1
  have h0 : 0 ≤ T.pl.t k := by
    have hm := hhyps.state.1.t_mono.monotoneOn
    have := hm (show (0 : ℕ) ∈ {i | i ≤ k} by simp) (show k ∈ {i | i ≤ k} by simp) (Nat.zero_le k)
    rw [hhyps.state.1.t_zero] at this
    exact this
  exact ⟨htk, by change T'.pl.t (k + 1 - 1) = T.pl.t k; exact htk, h0, hts_mem.1, hts_mem.2⟩

/-- The steering follows the run up to `ts`. -/
private theorem pdeR_growing_ring_s_pot_8_aux_ra_s_pot_2_aux_c10 : T'.SteerAlongRun η ts := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsteer, -, -, -⟩ := (id hrunP)
  exact ⟨hsteer.1, fun t ht ↦ hsteer.2 t ⟨ht.1, ht.2.trans hts_mem.2⟩⟩

/-- The layers up to `k` use the operator `K` up to `ts`. -/
private theorem pdeR_growing_ring_s_pot_8_aux_ra_s_pot_2_aux_c12 : T'.UsesKOn K k ts := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK'⟩ := (id hrunP)
  exact ⟨fun m hm t ht htin y hy ↦ hK'.1 m hm t ⟨ht.1, ht.2.trans hts_mem.2⟩ htin y hy,
    fun t ht y hy ↦ hK'.2 t ⟨ht.1, ht.2.trans hts_mem.2⟩ y hy⟩

include hhyps in
/-- The run has node kinematics up to `ts`. -/
private theorem pdeR_growing_ring_s_pot_8_aux_ra_s_pot_2_aux_c15 : T'.NodeKinematics k ts := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnode, -⟩ := (id hrunP)
  obtain ⟨_, htIn, h0, hkts, hts⟩ :=
    pdeR_growing_ring_s_pot_8_aux_ra_s_pot_2_aux_ts0 (hhyps := hhyps) (hrunP := hrunP)
        (hts_mem := hts_mem)
  exact nodeKinematics_restrict T' k t₁ ts hnode ⟨by rw [htIn]; exact hkts, hts⟩ (h0.trans hkts)

include hhyps hcarried hlamAdm hlogN4c hlower1 in
/-- Schedule facts for the older layers against the child: each `i ≤ k` has `N i ≥ e`,
`N i ≥ Nrow β`, the size conditions against `log N (k + 1)`, quadratic growth and
`β i = 2^h β (k + 1)`. -/
private theorem pdeR_growing_ring_s_pot_8_aux_ra_s_pot_2_aux_c13
    (hS7k : T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
      (4 / (T.pl.P k).β)) :
    ∀ i, 1 ≤ i → i < k + 1 → Real.exp 1 ≤ T'.pl.N i ∧ Nrow (T'.pl.P i).β ≤ T'.pl.N i ∧
      T'.pl.N i ≤ (Real.log (T'.pl.N (k + 1)) / (2 * (T'.pl.P (i + 1)).β)) ^ (4 / (T'.pl.P i).β) ∧
      T'.pl.N i ^ 2 ≤ T'.pl.N (i + 1) ∧ 0 < (T'.pl.P i).β ∧ (T'.pl.P i).β ≤ 1 / 80 ∧
      ∃ h : ℕ, (T'.pl.P i).β = 2 ^ h * (T'.pl.P (k + 1)).β := by
  intro i hi1 hik
  have hik' : i ≤ k := by omega
  obtain ⟨hag, hβ, -⟩ := (id hrunP)
  have hst := hhyps.state.1
  have hP : ∀ j, j ≤ k → T'.pl.P j = T.pl.P j := fun j hj ↦ (hag.pl.params j hj).1
  have hN : ∀ j, 1 ≤ j → j ≤ k → T'.pl.N j = T.pl.N j := by
    intro j hj1 hj
    simp only [Tower.TowerData.N, ite_eq_right (show j ≠ 0 by omega), hP j hj]
  have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
  have hPNpos : ∀ q : Layer.LayerParams, 0 < q.N := fun q ↦ by
    unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hNpos : ∀ j, 1 ≤ j → 0 < T.pl.N j := by
    intro j hj1; simp only [Tower.TowerData.N, ite_eq_right (show j ≠ 0 by omega)]; exact hPNpos _
  have hlog0 : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ Real.log (T.pl.N j) := by grind
  have hstep : ∀ n, 1 ≤ n → n + 1 ≤ k → Real.log (T.pl.N n) ≤ Real.log (T.pl.N (n + 1)) := by
    intro n hn1 hn
    have h2 := (hst.S7_gauge n hn1 hn).2.2.2
    linarith [hlog0 n hn1 (by omega)]
  have hchain : ∀ d : ℕ, ∀ j, 1 ≤ j → j + d ≤ k → Real.log (T.pl.N j) ≤
      Real.log (T.pl.N (j + d)) := by
    intro d
    induction d with
    | zero => intro j _ _; simp
    | succ d ih =>
        intro j hj1 hjd
        have h1 := ih j hj1 (by omega)
        have h2 := hstep (j + d) (by omega) (by omega)
        rw [show j + (d + 1) = j + d + 1 by omega]
        exact h1.trans h2
  have hmono : ∀ j, 1 ≤ j → j ≤ k → Real.log (T.pl.N j) ≤ Real.log (T.pl.N k) := by
    intro j hj1 hjk
    have := hchain (k - j) j hj1 (by omega)
    rwa [show j + (k - j) = k by omega] at this
  have hlogk1 : Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N) := by grind
  obtain ⟨hβpos, hβle, e, he⟩ := hst.beta_dyadic i k hi1 hik' le_rfl
  refine ⟨?_, ?_, ?_, ?_, by rw [hP i hik']; exact hβpos, by rw [hP i hik']; exact hβle, ?_⟩
  · rw [hN i hi1 hik']
    have h4 := hlogN4c i hi1 (by omega)
    rw [hN i hi1 hik'] at h4
    calc Real.exp 1 ≤ Real.exp (Real.log (T.pl.N i)) := Real.exp_le_exp.2 (by linarith)
      _ = T.pl.N i := Real.exp_log (hNpos i hi1)
  · rw [hN i hi1 hik', hP i hik']
    exact (hhyps.nrow _ hβpos).trans (hhyps.thr i hi1 hik')
  · rw [hN i hi1 hik', hP i hik', hNk1]
    by_cases hik2 : i + 1 ≤ k
    · rw [hP (i + 1) hik2]
      have hg := (hst.S7_gauge i hi1 hik2).2.1
      refine hg.trans ?_
      have hβ1 : 0 < (T.pl.P (i + 1)).β := (hst.beta_dyadic (i + 1) k (by omega) hik2 le_rfl).1
      have hb0 : 0 ≤ Real.log (T.pl.N (i + 1)) / (2 * (T.pl.P (i + 1)).β) :=
        div_nonneg (hlog0 (i + 1) (by omega) hik2) (by positivity)
      refine Real.rpow_le_rpow hb0 ?_ (div_nonneg (by norm_num) hβpos.le)
      exact div_le_div_of_nonneg_right ((hmono (i + 1) (by omega) hik2).trans hlogk1)
          (by positivity)
    · have hieq : i = k := by omega
      subst hieq
      exact hS7k
  · by_cases hik2 : i + 1 ≤ k
    · rw [hN i hi1 hik', hN (i + 1) (by omega) hik2]
      have h2 := (hst.S7_gauge i hi1 hik2).2.2.2
      have hpos := hNpos i hi1
      have hl : Real.log (T.pl.N i ^ 2) ≤ Real.log (T.pl.N (i + 1)) := by
        rw [Real.log_pow]; push_cast; linarith
      exact (Real.log_le_log_iff (pow_pos hpos 2) (hNpos (i + 1) (by omega))).1 hl
    · have hieq : i = k := by omega
      subst hieq
      rw [hN _ hi1 le_rfl, hNk1]
      have hpos := hNpos _ hi1
      have hl : Real.log (T.pl.N i ^ 2) ≤ Real.log ((T'.pl.P (i + 1)).N) := by
        rw [Real.log_pow]; push_cast; linarith
      exact (Real.log_le_log_iff (pow_pos hpos 2) (hPNpos _)).1 hl
  · rw [hP i hik', hβ]
    rcases hhyps.beta with hb | hb
    · exact ⟨e, by rw [he, hb]⟩
    · exact ⟨e + 1, by rw [he, hb, pow_succ]; ring⟩

end PotTwoRun

/-- `Cr ≤ Cn`, and every layer up to `k + 1` has `gaugeL Cn j ≤ N j ^ (β / 4)`. -/
private theorem pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_SL {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    {K : KOp} {hK : Ring3D.KaxiFacts g.r₀ K} {χ₀ : R2 → ℝ}
    {hχ : Layer.IsCorrectorBumpN g χ₀} {η : ℝ → ℝ} {b : RingBaseParams g}
    {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ}
    {Kc : ThrConsts} {T T' : TowerData g κc Pr} {k : ℕ} {βnext Λnext aPrevNext : ℝ}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ : ℝ}
    (hhyps : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrunP : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hlamAdm : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β))
    (hk : 1 ≤ k) :
    (∀ β, Cr β ≤ Cn β) ∧ ∀ j, 1 ≤ j → j ≤ k + 1 →
    T'.gaugeL Cn j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) := by
  refine ⟨hhyps.cn, fun j hj hjk ↦ ?_⟩
  have hag : T.AgreesUpTo T' k := (id hrunP).1
  rcases Nat.lt_or_ge j (k + 1) with hlt | hge
  · have hjk' : j ≤ k := by omega
    obtain ⟨-, hAbs, -⟩ := hhyps.absRing j hj hjk'
    have hPj : T'.pl.P j = T.pl.P j := (hag.pl.params j hjk').1
    have hNj : T'.pl.N j = T.pl.N j := by simp [Tower.TowerData.N, hPj, show j ≠ 0 by omega]
    have hNpos : 0 < T.pl.N j := by
      have : T.pl.N j = (T.pl.P j).N := by simp [Tower.TowerData.N, show j ≠ 0 by omega]
      rw [this]; exact Real.exp_pos _
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn j (by omega), hNj, hPj]
    exact pdeR_row4_interval_form_s_cyl_6_aux_SL hNpos hAbs
  · have hj' : j = k + 1 := by omega
    subst hj'
    have hβ' : (T'.pl.P (k + 1)).β = βnext := (id hrunP).2.1
    have hSR := hhyps.state.1
    obtain ⟨hβk0, hβk80, -⟩ := hSR.beta_dyadic k k hk le_rfl le_rfl
    have hβn0 : 0 < βnext := lt_of_lt_of_le (by positivity) hhyps.betafloor
    have hβn80 : βnext ≤ 1 / 80 := by
      rcases hhyps.beta with hb | hb <;> rw [hb] <;> linarith
    have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
    have hNk1pos : 0 < T'.pl.N (k + 1) := by rw [hNk1]; exact Real.exp_pos _
    have hCr0 : 0 < Cr βnext := by
      have h1 := hhyps.cg βnext hβn0 hβn80
      have : 0 < 8 / βnext := by positivity
      linarith
    have hCn0 : 0 < Cn βnext := lt_of_lt_of_le hCr0 (hhyps.cn βnext)
    have hNS : NStarRing (thr4RingOf g K hK Pr Cr χ₀ hχ) Cn Kc βnext ≤ T'.pl.N (k + 1) :=
      ((hhyps.ndom βnext hβn0 hβn80).2).trans (by rw [hNk1]; exact hlamAdm.1)
    obtain ⟨-, hAbs⟩ := nstarRing_spec _ Cn Kc βnext _ hβn0 hβn80 hCn0 hNS
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn (k + 1) (by omega), hβ']
    exact pdeR_row4_interval_form_s_cyl_6_aux_SL hNk1pos hAbs

/-- The motion part of the row antecedents of the child: its node stays close to the centre, the
centre and the node stay in the `R₀ / 4` ball, `xcDot` is continuous and the total drift is
small. -/
private theorem pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_motion {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} {K : KOp} {hK : Ring3D.KaxiFacts g.r₀ K} {χ₀ : R2 → ℝ}
    {hχ : Layer.IsCorrectorBumpN g χ₀} {η : ℝ → ℝ} {b : RingBaseParams g}
    {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ}
    {Kc : ThrConsts} {T T' : TowerData g κc Pr} {k : ℕ} {βnext Λnext aPrevNext : ℝ}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (hhyps : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrunP : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hbaseRun : T'.BaseOKRing Cn b) (hts_mem : ts ∈ Icc (T.pl.t k) t₁)
    (hcarried : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hlamAdm : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β))
    (hk : 1 ≤ k) :
    (∀ j, 1 ≤ j → j < k + 1 → T'.Lnode Cn j (T'.pl.tIn j) ts) ∧ T'.Lnode0 Cn 0 ts ∧
    (∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts, ‖T'.nodeRel (k + 1) u‖ ≤
      T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1)) ∧
    (∀ u ∈ Icc 0 ts, ‖T'.xc u‖ ≤ g.R₀ / 4) ∧
    (∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts, ‖T'.node (k + 1) u‖ ≤ g.R₀ / 4) ∧
    ContinuousOn T'.xcDot (Icc 0 ts) ∧
    (∀ u ∈ Icc 0 ts, T'.dTot 0 u ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) := by
  have hrun := (id hrunP)
  have hag : T.AgreesUpTo T' k := hrun.1
  have hSR := hhyps.state.1
  have htk : T'.pl.t k = T.pl.t k := (hag.pl.times k le_rfl).1
  have ht0 : 0 ≤ T.pl.t k := by
    rw [← hSR.t_zero]; exact hSR.t_mono.monotoneOn (by simp) (by simp) (Nat.zero_le k)
  have hts0 : 0 ≤ ts := ht0.trans hts_mem.1
  have hcar := hcarried ts ⟨hts_mem.1, le_rfl⟩
  have hkin : T'.NodeKinematics k ts :=
    nodeKinematics_restrict T' k t₁ ts hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ⟨by change T'.pl.t k ≤ ts; rw [htk]; exact hts_mem.1, hts_mem.2⟩ hts0
  have hx0 : T'.xc 0 = 0 := hbaseRun.xc_zero
  have hsite := chainR_burnin_aux_site T' k ts hkin hx0
  have hdTts : T'.dTot 0 ts ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 :=
    hcar.2.2.2.2.2.2.1
  have hdT : ∀ u ∈ Icc 0 ts, T'.dTot 0 u ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 :=
    fun u hu ↦ ((hsite u hu).2).trans hdTts
  obtain ⟨_, hSL⟩ := pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_SL hhyps hrunP hlamAdm hk
  have hP1 : T'.pl.P 1 = T.pl.P 1 := (hag.pl.params 1 hk).1
  have hN1 : T'.pl.N 1 = T.pl.N 1 := by simp [Tower.TowerData.N, hP1]
  have hN1pos : 0 < T.pl.N 1 := by
    have : T.pl.N 1 = (T.pl.P 1).N := by simp [Tower.TowerData.N]
    rw [this]; exact Real.exp_pos _
  obtain ⟨-, hAbs1, -⟩ := hhyps.absRing 1 le_rfl hk
  have hkg := hhyps.kgeom
  have hsmall : ∀ (β C N : ℝ), 1 ≤ N → 0 < β → β ≤ 1 / 2 → AbsExplicitRing β C N Kc →
      N ^ (-2 + 2 * β) * Real.log N ^ C ≤ g.R₀ / 20 := by
    intro β C N hN hβ hβ2 hA
    have h0 := hA.abs0R
    unfold Tower.gammaStarGauge Tower.gaugeP ell0Ring at h0
    rw [hkg.2] at h0
    have h1 : 10 * Real.log N ^ C * N ^ (-(2 * β)) ≤ g.R₀ / 2 := h0.trans (min_le_left _ _)
    have hlog : 0 ≤ Real.log N ^ C := Real.rpow_nonneg (Real.log_nonneg hN) _
    have h2 : N ^ (-2 + 2 * β) ≤ N ^ (-(2 * β)) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h2 hlog,
        Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ N) (-(2 * β))]
  obtain ⟨hβ10, hβ180, -⟩ := hSR.beta_dyadic 1 k le_rfl hk le_rfl
  have he1 : 1 ≤ T.pl.N 1 := by
    have := hhyps.basesmall.2.2.1
    have h316 : (0 : ℝ) ≤ Real.log (T.pl.N 1) := le_trans (Real.sqrt_nonneg _) this
    rwa [Real.log_nonneg_iff hN1pos] at h316
  have hR1 : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ g.R₀ / 20 := by
    have hβL1 : T'.betaL 1 = (T.pl.P 1).β := by unfold TowerData.betaL; rw [hP1]
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn 1 one_ne_zero, hN1, hP1, hβL1]
    exact hsmall _ _ _ he1 hβ10 (by linarith) hAbs1
  have hβ' : (T'.pl.P (k + 1)).β = βnext := hrun.2.1
  have hβn0 : 0 < βnext := lt_of_lt_of_le (by positivity) hhyps.betafloor
  have hβn80 : βnext ≤ 1 / 80 := by
    obtain ⟨_, hβk80, -⟩ := hSR.beta_dyadic k k hk le_rfl le_rfl
    rcases hhyps.beta with hb | hb <;> rw [hb] <;> linarith
  have hNk1 : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
  have hNk1pos : 0 < T'.pl.N (k + 1) := by rw [hNk1]; exact Real.exp_pos _
  have hCr0 : 0 < Cr βnext := by
    have h1 := hhyps.cg βnext hβn0 hβn80
    have : 0 < 8 / βnext := by positivity
    linarith
  have hCn0 : 0 < Cn βnext := lt_of_lt_of_le hCr0 (hhyps.cn βnext)
  have hNS : NStarRing (thr4RingOf g K hK Pr Cr χ₀ hχ) Cn Kc βnext ≤ T'.pl.N (k + 1) :=
    ((hhyps.ndom βnext hβn0 hβn80).2).trans (by rw [hNk1]; exact hlamAdm.1)
  obtain ⟨_, hAbsk⟩ := nstarRing_spec _ Cn Kc βnext _ hβn0 hβn80 hCn0 hNS
  have hek1 : 1 ≤ T'.pl.N (k + 1) := by
    have := (hSL (k + 1) (by omega) le_rfl)
    have h2 := hlamAdm.2.1
    have hlogk : 0 ≤ Real.log (T.pl.N k) := by
      have hl1 := Real.log_nonneg he1
      have hmono : ∀ n : ℕ, 1 ≤ n → n ≤ k → Real.log (T.pl.N 1) ≤ Real.log (T.pl.N n) := by
        intro n hn hnk
        induction n with
        | zero => omega
        | succ n ih =>
          rcases Nat.eq_zero_or_pos n with h0 | hpos
          · subst h0; exact le_rfl
          · have h1 := ih hpos (by omega)
            have h3 := (hSR.S7_gauge n hpos hnk).2.2.2
            linarith
      exact ((Real.log_nonneg he1)).trans (hmono k hk le_rfl)
    have : 0 ≤ Real.log ((T'.pl.P (k + 1)).N) := by linarith
    rw [← hNk1] at this
    rwa [Real.log_nonneg_iff hNk1pos] at this
  have hRk1 : T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1) ≤
      g.R₀ / 20 := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn (k + 1) (by omega), hβ']
    exact hsmall _ _ _ hek1 hβn0 (by linarith) hAbsk
  have hR0 := g.R₀_pos
  refine ⟨fun j hj hjk ↦ hcar.2.1 j hj (by omega), hcar.2.2.2.2.1, fun u hu ↦
      hcar.2.2.1 u hu, fun u hu ↦ ?_, fun u hu ↦ ?_,
    hkin.centre_cont, hdT⟩
  · exact ((hsite u hu).1.trans (hdT u hu)).trans (by linarith)
  · have hu0 : 0 ≤ u := by
      have : T'.pl.tIn (k + 1) = T'.pl.t k := rfl
      rw [this, htk] at hu; exact ht0.trans hu.1
    have e : T'.node (k + 1) u = T'.xc u + T'.nodeRel (k + 1) u := by unfold TowerData.nodeRel; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := ((hsite u ⟨hu0, hu.2⟩).1.trans (hdT u ⟨hu0, hu.2⟩)).trans hR1
    have h2 := (hcar.2.2.1 u hu).trans (le_of_eq_of_le (by simp [TowerData.betaL]) hRk1)
    linarith

/-- The size part of the row antecedents of the child: the older layer fields are supported in the
`R₀` ball, smooth, and have `C^k'` norms bounded by the explicit size constants. -/
private theorem pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_sizes {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} {K : KOp} {hK : Ring3D.KaxiFacts g.r₀ K} {χ₀ : R2 → ℝ}
    {hχ : Layer.IsCorrectorBumpN g χ₀} {η : ℝ → ℝ} {b : RingBaseParams g}
    {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ}
    {Kc : ThrConsts} {T T' : TowerData g κc Pr} {k : ℕ} {βnext Λnext aPrevNext : ℝ}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (hhyps : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrunP : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts_mem : ts ∈ Icc (T.pl.t k) t₁)
    (hcarried : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hlamAdm : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β))
    (hlogN4c : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j))
    (hlower1 : ∀ j, 1 ≤ j → j < k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' j ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts) (hk : 1 ≤ k)
    (hkout : ∀ u ∈ Icc (T.pl.t k) ts, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr k u ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' k u ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr k u)
    (hsupp : ∀ i, 1 ≤ i → i < k + 1 → ∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts,
      tsupport (T'.pl.θL i u) ⊆ Metric.closedBall (0 : R2) g.R₀ ∧ tsupport (T'.pl.omL i u) ⊆
        Metric.closedBall (0 : R2) g.R₀) :
    ∀ i, 1 ≤ i → i < k + 1 → ∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts,
      1 ≤ (T'.nbg i u).Aflat ∧
      tsupport (T'.pl.θL i u) ⊆ Metric.closedBall (0 : R2) g.R₀ ∧ tsupport (T'.pl.omL i u) ⊆
        Metric.closedBall (0 : R2) g.R₀ ∧
      ContDiff ℝ ∞ (T'.pl.omL i u) ∧ ContDiff ℝ ∞ (T'.pl.θL i u) ∧
      ∀ k' ≤ (T'.pl.P (k + 1)).m0 + 2 + ((T'.pl.P (k + 1)).M + 1) * (2 * (T'.pl.P (k + 1)).M + 2),
        Analysis.cnorm k' (T'.pl.θL i u) ≤ ENNReal.ofReal
          (CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ k' *
              Real.log (T'.pl.N i) ^ CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ k' *
            (T'.pl.P i).thetaPark * T'.pl.N i ^ (k' : ℝ)) ∧
        Analysis.cnorm k' (T'.pl.omL i u) ≤ ENNReal.ofReal
          (CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ k' *
              Real.log (T'.pl.N i) ^ CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ k' *
            (T'.nbg i u).nu κc (T'.pl.N i) * (T'.pl.P i).thetaPark * T'.pl.N i ^ (k' : ℝ)) := by
  have hrun := (id hrunP)
  have hag : T.AgreesUpTo T' k := hrun.1
  have hSR := hhyps.state.1
  have htk : T'.pl.t k = T.pl.t k := (hag.pl.times k le_rfl).1
  intro i hi hik u hu
  have hik' : i ≤ k := by omega
  have htIn_le : T'.pl.tIn i ≤ T'.pl.t k := by
    change T'.pl.t (i - 1) ≤ T'.pl.t k
    rw [(hag.pl.times (i - 1) (by omega)).1, htk]
    exact hSR.t_mono.monotoneOn (by simp; omega) (by simp) (by omega)
  have htInk1 : T'.pl.tIn (k + 1) = T'.pl.t k := rfl
  rw [htInk1] at hu
  have hu' : u ∈ Icc (T'.pl.tIn i) ts := ⟨htIn_le.trans hu.1, hu.2⟩
  have hts' : ts ∈ Icc (T.pl.t k) ts := ⟨hts_mem.1, le_rfl⟩
  have hrec : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr i ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr i ts := by
    rcases Nat.lt_or_ge i k with hlt | hge
    · exact ⟨(hlower1 i hi hlt).1, (hlower1 i hi hlt).2.2⟩
    · have : i = k := by omega
      subst this
      exact ⟨(hkout ts hts').1, (hkout ts hts').2.2⟩
  obtain ⟨⟨R0, _, -, Kc0, hRH0, -⟩, hsz⟩ := hrec
  obtain ⟨R, _, tv, hout, -, -, hθ, hω, -, hsm⟩ := hsz
  have hPN : (T'.pl.P i).N = T'.pl.N i := by simp [Tower.TowerData.N, show i ≠ 0 by omega]
  have huB : u ∈ Icc (T'.nbg i ts).tIn (T'.nbg i ts).τ := hu'
  have hA1 : 1 ≤ (T'.nbg i u).Aflat := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_Aflat_horizon T' i u ts hu'.1 (hu'.1.trans hu'.2)]
    exact hRH0.gauge.Aflat.1
  have hnu : (T'.nbg i u).nu κc (T'.pl.N i) = (T'.nbg i ts).nu κc (T'.pl.N i) := by
    unfold Layer.Background.nu
    rw [pdeR_row4_interval_form_s_cyl_6_aux_Aflat_horizon T' i u ts hu'.1 (hu'.1.trans hu'.2)]
  have hθfun : T'.pl.θL i u = fun x ↦
      Layer.gamLayer Pr (T'.pl.P i) R (T'.pl.N (i - 1)) u (x + (-T'.nodeRel i u)) := by
    funext x; rw [hθ u hu' x, sub_eq_add_neg]
  have hωfun : T'.pl.omL i u = fun x ↦
      Layer.omegaLayerR Pr (T'.pl.P i) R (T'.pl.N (i - 1)) χ₀ u (x + (-T'.nodeRel i u)) := by
    funext x; rw [hω u hu' x, sub_eq_add_neg]
  obtain ⟨hsmγ, hsmω, -⟩ := hsm u hu'
  refine ⟨hA1, (hsupp i hi hik u (htInk1 ▸ hu)).1, (hsupp i hi hik u (htInk1 ▸ hu)).2, ?_,
      ?_, fun k' _ ↦ ⟨?_, ?_⟩⟩
  · rw [hωfun]; exact hsmω.comp ((contDiff_id).add contDiff_const)
  · rw [hθfun]; exact hsmγ.comp ((contDiff_id).add contDiff_const)
  · have hb := hout.size_gam k' u huB
    rw [hPN] at hb
    rw [hθfun]
    exact pdeR_row4_interval_form_s_cyl_6_aux_cnorm_translate' hb _
  · have hb := hout.size_om k' u huB
    rw [hPN] at hb
    rw [hωfun, hnu]
    exact pdeR_row4_interval_form_s_cyl_6_aux_cnorm_translate' hb _

/-- The older layer fields are supported in the ball of radius `R₀` on the life of the child. -/
private theorem pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_supp {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    {K : KOp} {hK : Ring3D.KaxiFacts g.r₀ K} {χ₀ : R2 → ℝ}
    {hχ : Layer.IsCorrectorBumpN g χ₀} {η : ℝ → ℝ} {b : RingBaseParams g}
    {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ}
    {Kc : ThrConsts} {T T' : TowerData g κc Pr} {k : ℕ} {βnext Λnext aPrevNext : ℝ}
    {c : Tower.ControlMember Tower.flatScheme} {t₁ ts : ℝ}
    (hhyps : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrunP : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts_mem : ts ∈ Icc (T.pl.t k) t₁)
    (hcarried : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hlamAdm : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β))
    (hlogN4c : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j))
    (hlower1 : ∀ j, 1 ≤ j → j < k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' j ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts) (hk : 1 ≤ k)
    (hkout : ∀ u ∈ Icc (T.pl.t k) ts, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr k u ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' k u ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr k u) :
    ∀ i, 1 ≤ i → i < k + 1 → ∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts,
      tsupport (T'.pl.θL i u) ⊆ Metric.closedBall (0 : R2) g.R₀ ∧ tsupport (T'.pl.omL i u) ⊆
        Metric.closedBall (0 : R2) g.R₀ := by
  have hrun := (id hrunP)
  have hag : T.AgreesUpTo T' k := hrun.1
  have hSR := hhyps.state.1
  have htk : T'.pl.t k = T.pl.t k := (hag.pl.times k le_rfl).1
  have hts' : ts ∈ Icc (T.pl.t k) ts := ⟨hts_mem.1, le_rfl⟩
  have hcar := hcarried ts hts'
  have hkg := hhyps.kgeom
  have hR0 := g.R₀_pos
  have hrec : ∀ i, 1 ≤ i → i < k + 1 →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr i ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr i ts := by
    intro i hi hik
    rcases Nat.lt_or_ge i k with hlt | hge
    · exact ⟨(hlower1 i hi hlt).1, (hlower1 i hi hlt).2.2⟩
    · have : i = k := by omega
      subst this
      exact ⟨(hkout ts hts').1, (hkout ts hts').2.2⟩
  have hscale : ∀ i, 1 ≤ i → i < k + 1 →
      T'.pl.N i ^ (-(2 * (T'.pl.P i).β)) * Real.log (T'.pl.N i) ^ Cn (T'.pl.P i).β ≤ g.R₀ / 20 ∧
      1 ≤ T'.pl.N i := by
    intro i hi hik
    have hik' : i ≤ k := by omega
    obtain ⟨-, hAbs, -⟩ := hhyps.absRing i hi hik'
    have hPi : T'.pl.P i = T.pl.P i := (hag.pl.params i hik').1
    have hNi : T'.pl.N i = T.pl.N i := by simp [Tower.TowerData.N, hPi, show i ≠ 0 by omega]
    rw [hNi, hPi]
    refine ⟨pdeR_row4_interval_form_s_cyl_6_aux_abs0 hkg.2 _ _ _ hAbs, ?_⟩
    obtain ⟨⟨R0, _, -, Kc0, hRH0, -⟩, -⟩ := hrec i hi hik
    have := hRH0.gauge.N_ge
    have hPN : (T'.pl.P i).N = T.pl.N i := by
      rw [hPi]; simp [Tower.TowerData.N, show i ≠ 0 by omega]
    rw [hPN] at this
    exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) this
  refine layer_tsupport_ring K hK χ₀ hχ (hχ.supp.trans Metric.ball_subset_closedBall) T' Cr k ts
    (fun i hi hik ↦ (hrec i hi hik).2) (fun i hik ↦ ?_) (fun i hik u hu ↦ ?_) (fun i hi hik ↦ ?_)
  · change T'.pl.t (i - 1) ≤ T'.pl.t (k + 1 - 1)
    rw [(hag.pl.times (i - 1) (by omega)).1, show k + 1 - 1 = k by omega, htk]
    exact hSR.t_mono.monotoneOn (by simp; omega) (by simp) (by omega)
  · have htInk1 : T'.pl.tIn (k + 1) = T'.pl.t k := rfl
    rw [htInk1] at hu
    have ht0 : 0 ≤ T.pl.t k := by
      rw [← hSR.t_zero]; exact hSR.t_mono.monotoneOn (by simp) (by simp) (Nat.zero_le k)
    have hu0 : u ∈ Icc 0 ts := ⟨ht0.trans (htk ▸ hu.1), hu.2⟩
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have hd := hcar.2.2.2.2.1.dist u hu0
      have h1 := (hscale 1 le_rfl (by omega)).1
      have hβ1 : T'.betaL 1 = (T'.pl.P 1).β := rfl
      have hg : T'.gaugeL Cn 1 = Real.log (T'.pl.N 1) ^ Cn (T'.pl.P 1).β :=
        pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn 1 one_ne_zero
      rw [hβ1, hg] at hd
      have hN1 : 1 ≤ T'.pl.N 1 := (hscale 1 le_rfl (by omega)).2
      obtain ⟨hβ10, hβ180, -⟩ := hSR.beta_dyadic 1 k le_rfl hk le_rfl
      have hP1 : T'.pl.P 1 = T.pl.P 1 := (hag.pl.params 1 hk).1
      have hβb : (T'.pl.P 1).β ≤ 1 / 80 := by rw [hP1]; exact hβ180
      have h2 : T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) ≤ T'.pl.N 1 ^ (-(2 * (T'.pl.P 1).β)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hlog : 0 ≤ Real.log (T'.pl.N 1) ^ Cn (T'.pl.P 1).β :=
        Real.rpow_nonneg (Real.log_nonneg hN1) _
      nlinarith [mul_le_mul_of_nonneg_right h2 hlog]
    · have hik' : i ≤ k := by omega
      have htIni : T'.pl.tIn i ≤ u := by
        change T'.pl.t (i - 1) ≤ u
        rw [(hag.pl.times (i - 1) (by omega)).1]
        exact le_trans (hSR.t_mono.monotoneOn (by simp; omega) (by simp) (by omega)) (htk ▸ hu.1)
      have hd := (hcar.2.1 i hpos hik').dist u ⟨htIni, hu.2⟩
      have h1 := (hscale i hpos hik).1
      have hg : T'.gaugeL Cn i = Real.log (T'.pl.N i) ^ Cn (T'.pl.P i).β :=
        pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn i (by omega)
      have hβi : T'.betaL i = (T'.pl.P i).β := rfl
      rw [hβi, hg] at hd
      have hNi : 1 ≤ T'.pl.N i := (hscale i hpos hik).2
      obtain ⟨hβi0, hβi80, -⟩ := hSR.beta_dyadic i k hpos hik' le_rfl
      have hPi : T'.pl.P i = T.pl.P i := (hag.pl.params i hik').1
      have hβb : (T'.pl.P i).β ≤ 1 / 80 := by rw [hPi]; exact hβi80
      have h2 : T'.pl.N i ^ (-2 + 2 * (T'.pl.P i).β) ≤ T'.pl.N i ^ (-(2 * (T'.pl.P i).β)) :=
        Real.rpow_le_rpow_of_exponent_le hNi (by linarith)
      have hlog : 0 ≤ Real.log (T'.pl.N i) ^ Cn (T'.pl.P i).β :=
        Real.rpow_nonneg (Real.log_nonneg hNi) _
      nlinarith [mul_le_mul_of_nonneg_right h2 hlog]
  · obtain ⟨⟨R0, _, -, Kc0, hRH0, -⟩, -⟩ := hrec i hi hik
    have hG := hRH0.gauge
    have hPN : (T'.pl.P i).N = T'.pl.N i := by simp [Tower.TowerData.N, show i ≠ 0 by omega]
    have hγ : (T'.pl.P i).gammaStar ≤ (T'.pl.P i).gauge (Cr (T'.pl.P i).β) := hG.gammaStar
    have hNe : Real.exp 1 ≤ (T'.pl.P i).N := hG.N_ge
    have hNpos : 0 < (T'.pl.P i).N := (T'.pl.P i).N_pos
    have hlog1 : 1 ≤ Real.log ((T'.pl.P i).N) := (Real.le_log_iff_exp_le hNpos).2 hNe
    have hCrCn : Cr (T'.pl.P i).β ≤ Cn (T'.pl.P i).β := hhyps.cn _
    have hgg : (T'.pl.P i).gauge (Cr (T'.pl.P i).β) ≤ (T'.pl.P i).gauge (Cn (T'.pl.P i).β) := by
      unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog1 hCrCn
    have h1 := (hscale i hi hik).1
    rw [← hPN] at h1
    have hell : (T'.pl.P i).ell = (T'.pl.P i).N ^ (-(2 * (T'.pl.P i).β)) := rfl
    have hell0 : 0 ≤ (T'.pl.P i).ell := by rw [hell]; exact Real.rpow_nonneg hNpos.le _
    calc (T'.pl.P i).gammaStar * (T'.pl.P i).ell ≤
          (T'.pl.P i).gauge (Cn (T'.pl.P i).β) * (T'.pl.P i).ell :=
          mul_le_mul_of_nonneg_right (hγ.trans hgg) hell0
      _ = (T'.pl.P i).N ^ (-(2 * (T'.pl.P i).β)) * Real.log ((T'.pl.P i).N) ^ Cn (T'.pl.P i).β := by
          unfold Layer.LayerParams.gauge; rw [hell, mul_comm]
      _ ≤ g.R₀ / 2 := by linarith

/-- The row antecedents `RowAnteRing` of the child at `ts`, from the rows of the older layers and of
the parent on the step. -/
theorem pdeR_growing_ring_s_pot_8_aux_rowAnte {c : Tower.ControlMember Tower.flatScheme}
    {T' : TowerData g κc Pr} {t₁ ts : ℝ}
    (hhyps : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrunP : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hbaseRun : T'.BaseOKRing Cn b) (hts_mem : ts ∈ Icc (T.pl.t k) t₁)
    (hcarried : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hlamAdm : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β))
    (hlogN4c : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j))
    (hlower1 : ∀ j, 1 ≤ j → j < k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' j ts ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j ts)
    (hkout : ∀ u ∈ Icc (T.pl.t k) ts, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr k u ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' k u ∧
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr k u) :
    T'.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cn Nrow b k (k + 1) ts := by
  have hS7k : T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^
      (4 / (T.pl.P k).β) :=
    hlamAdm.2.2.2.2
  obtain ⟨hA, hβeq, -, _, -, -, -, -, -, -, -, -, -, -, -, -, _, -, _, _⟩ := (id hrunP)
  have hyps := hhyps
  have hk : 1 ≤ k := hyps.hk
  have hSR := hyps.state.1
  have htk : T'.pl.t k = T.pl.t k := (hA.pl.times k le_rfl).1
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by cas
  have hmonoT : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  have ht0 : 0 ≤ T.pl.t k := by have h0 := hmonoT 0 k (Nat.zero_le _) le_rfl; rwa [hSR.t_zero] at h0
  have hβpos : 0 < βnext := lt_of_lt_of_le (by positivity) hyps.betafloor
  have hN' : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
  have hL4 : 4 ≤ Real.log (T'.pl.N (k + 1)) := hlogN4c (k + 1) (by omega) le_rfl
  have hbase : T'.pl.base = T.pl.base := hA.pl.base
  have hPi : ∀ i, i ≤ k → T'.pl.P i = T.pl.P i := fun i hi ↦ (hA.pl.params i hi).1
  have hNi : ∀ i, 1 ≤ i → i ≤ k → T'.pl.N i = T.pl.N i := fun i hi hik ↦ by
    have h1 : i ≠ 0 := by omega
    simp [Tower.TowerData.N, h1, hPi i hik]
  have hlogmono : ∀ n, 1 ≤ n → n ≤ k → Real.log (T.pl.N 1) ≤ Real.log (T.pl.N n) := by
    intro n hn hnk
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; exact le_rfl
      · have hprev := ih hpos (by omega)
        have hg := (hSR.S7_gauge n hpos (by omega)).2.2.2
        have hn4 : 4 ≤ Real.log (T.pl.N n) := by
          rw [← hNi n hpos (by omega)]; exact hlogN4c n hpos (by omega)
        linarith
  have hlog1 : Real.log (T.pl.N 1) ≤ Real.log (T'.pl.N (k + 1)) := by grind
  obtain ⟨hbN0, hbA0, hbsq, hbG, hbrinv, hbr⟩ := hyps.basesmall
  unfold TowerData.RowAnteRing
  refine ⟨by omega, hbaseRun, ?c3, ?c4, ?c5, ?c6, ?c7,
      ⟨?c8a, ?c8b, ?c8c, ?c8d, ?c8e, ?c8f, ?c8g, ?c8h⟩, ?c9, ?c10, ?c11, ?c12, ?c13,
    ?c14, ?c15, ?c16, ?c17, ?c18, ?c19, ?c20, ?c21, ?c21b, ?c22, ?c23⟩
  case c3 => rw [hβeq, hN']; exact (hyps.nrow βnext hβpos).trans hlamAdm.1
  case c4 => rw [hβeq]; exact hβpos
  case c5 =>
    rw [hβeq]
    obtain ⟨_, hβk1, -⟩ := hSR.beta_dyadic k k hk le_rfl le_rfl
    rcases hyps.beta with h1 | h1 <;> rw [h1] <;> linarith
  case c6 => rw [htIn]; exact ht0
  case c7 =>
    intro i hi
    rw [htIn]
    change T'.pl.t (i - 1) ≤ T.pl.t k
    rw [(hA.pl.times (i - 1) (by omega)).1]
    exact hmonoT (i - 1) k (by omega) le_rfl
  case c8a => linarith
  case c8b => rw [hbase]; exact hbN0.trans hlog1
  case c8c => rw [hbase]; exact hbA0.trans hlog1
  case c8d => rw [hbase]; exact hbsq.trans hlog1
  case c8e => exact hbG.trans hlog1
  case c8f => exact hbr.trans hlog1
  case c8g => exact hbrinv.trans hlog1
  case c8h =>
    rw [htIn]
    exact pdeR_row4_interval_form_s_cyl_6_aux_Om0 Cn T T' k hk hA.pl hSR
        (fun s hs ↦ (hcarried s hs).1.1)
  case c9 =>
    intro u hu
    rw [htIn] at hu
    exact (hcarried u hu).1.2.1.trans (by linarith)
  case c14 => exact le_rfl
  case c11 =>
    have hsupp : ∀ i, 1 ≤ i → i < k + 1 → ∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts,
        tsupport (T'.pl.θL i u) ⊆ Metric.closedBall (0 : R2) g.R₀ ∧ tsupport (T'.pl.omL i u) ⊆
          Metric.closedBall (0 : R2) g.R₀ :=
      pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_supp hhyps hrunP hts_mem hcarried hlamAdm hlogN4c
        hlower1 hk hkout
    exact pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_sizes hhyps hrunP hts_mem hcarried hlamAdm
        hlogN4c hlower1 hk hkout hsupp
  case c16 =>
      exact (pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_motion hhyps hrunP hbaseRun
        hts_mem hcarried hlamAdm hk).1
  case c17 =>
      exact (pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_motion hhyps hrunP hbaseRun
        hts_mem hcarried hlamAdm hk).2.1
  case c18 =>
      exact (pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_motion hhyps hrunP hbaseRun
        hts_mem hcarried hlamAdm hk).2.2.1
  case c19 => exact (pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_SL hhyps hrunP hlamAdm hk).1
  case c20 => exact (pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_SL hhyps hrunP hlamAdm hk).2
  case c21 =>
      exact (pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_motion hhyps hrunP hbaseRun
        hts_mem hcarried hlamAdm hk).2.2.2.1
  case c21b =>
      exact (pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_motion hhyps hrunP hbaseRun
        hts_mem hcarried hlamAdm hk).2.2.2.2.1
  case c22 =>
      exact (pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_motion hhyps hrunP hbaseRun
        hts_mem hcarried hlamAdm hk).2.2.2.2.2.1
  case c23 =>
      exact (pdeR_growing_ring_s_pot_8_aux_ra_s_unq_3_aux_motion hhyps hrunP hbaseRun
        hts_mem hcarried hlamAdm hk).2.2.2.2.2.2
  case c10 =>
      exact pdeR_growing_ring_s_pot_8_aux_ra_s_pot_2_aux_c10 (hrunP := hrunP) (hts_mem := hts_mem)
  case c12 =>
      exact pdeR_growing_ring_s_pot_8_aux_ra_s_pot_2_aux_c12 (hrunP := hrunP) (hts_mem := hts_mem)
  case c15 =>
      exact pdeR_growing_ring_s_pot_8_aux_ra_s_pot_2_aux_c15 (hhyps := hhyps) (hrunP := hrunP)
       (hts_mem := hts_mem)
  case c13 =>
      exact pdeR_growing_ring_s_pot_8_aux_ra_s_pot_2_aux_c13 (hhyps := hhyps) (hrunP := hrunP)
       (hts_mem := hts_mem) (hcarried := hcarried) (hlamAdm := hlamAdm) (hlogN4c := hlogN4c)
       (hlower1 := hlower1) (hS7k := hS7k)

/-- Along a regular run the accumulated stretching of the child background is at most 1. -/
private theorem pdeR_growing_ring_s_pot_8_aux_imu_le_one {c : Tower.ControlMember Tower.flatScheme}
    {T' : TowerData g κc Pr} {t₁ : ℝ}
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (w : ℝ) (hw : w ∈ Icc (T'.pl.tIn (k + 1)) t₁) :
    ∀ u ∈ Icc (T'.pl.tIn (k + 1)) w, |(T'.nbg (k + 1) w).imu u| ≤ 1 := by
  intro u hu
  have hcf := conjFactor_eq_exp_imu K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg
      (k + 1) le_rfl w hw u hu
  have hr := g.r₀_pos
  obtain ⟨hlo1, hhi1⟩ := pdeR_row4_interval_form_s_asm_2_aux_rad_band g _
      (hreg.nodesOK (k + 1) le_rfl u ⟨hu.1, hu.2.trans hw.2⟩)
  obtain ⟨hlo0, hhi0⟩ := pdeR_row4_interval_form_s_asm_2_aux_rad_band g _
      (hreg.nodesOK (k + 1) le_rfl (T'.pl.tIn (k + 1)) ⟨le_rfl, hw.1.trans hw.2⟩)
  have hpos1 : 0 < g.rad (T'.node (k + 1) u) := by linarith
  have hpos0 : 0 < g.rad (T'.node (k + 1) (T'.pl.tIn (k + 1))) := by linarith
  have hratio_pos : 0 < T'.conjFactor (k + 1) u := by unfold TowerData.conjFactor; positivity
  have heq : (T'.nbg (k + 1) w).imu u = Real.log (T'.conjFactor (k + 1) u) := by cas
  rw [heq, abs_le]
  have hup : T'.conjFactor (k + 1) u ≤ 9 / 7 := by
    unfold TowerData.conjFactor; rw [div_le_div_iff₀ hpos0 (by norm_num : (0 : ℝ) < 7)]; nlinarith
  have hlo : 7 / 9 ≤ T'.conjFactor (k + 1) u := by
    unfold TowerData.conjFactor; rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 9) hpos0]; nlinarith
  have hexp1 : (9 / 7 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hexpm1 : Real.exp (-1) ≤ (7 / 9 : ℝ) := by cega
  constructor
  · have h := Real.log_le_log (Real.exp_pos _) (hexpm1.trans hlo)
    rwa [Real.log_exp] at h
  · have h := Real.log_le_log hratio_pos (hup.trans hexp1)
    rwa [Real.log_exp] at h

/-- The parent frequency is below the child gauge: `Nk ≤ (log N / (2β))^(4/βk)` gives
`Nk ≤ log N ^ C` for `C ≥ 8 / β + 4`. -/
private theorem pdeR_growing_ring_s_cyl_7_aux_Nprev_le_gauge (N Nk β βk C : ℝ) (hβ : 0 < β)
    (hβ1 : β ≤ 1 / 80) (hβk : β ≤ βk)
    (hroom : (2 * β)⁻¹ ≤ Real.log N) (hC : 8 / β + 4 ≤ C)
    (hNk : Nk ≤ (Real.log N / (2 * β)) ^ (4 / βk)) :
    Nk ≤ Real.log N ^ C := by
  have hβk0 : 0 < βk := hβ.trans_le hβk
  have h2β : 0 < (2 * β)⁻¹ := by positivity
  have hL0 : 0 < Real.log N := h2β.trans_le hroom
  have hq : Real.log N / (2 * β) ≤ Real.log N ^ (2 : ℝ) := by
    rw [div_eq_mul_inv, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    exact mul_le_mul_of_nonneg_left hroom hL0.le
  have hq0 : 0 ≤ Real.log N / (2 * β) := by positivity
  have h1 : (Real.log N / (2 * β)) ^ (4 / βk) ≤ (Real.log N ^ (2 : ℝ)) ^ (4 / βk) :=
    Real.rpow_le_rpow hq0 hq (by positivity)
  have h2 : (Real.log N ^ (2 : ℝ)) ^ (4 / βk) = Real.log N ^ (8 / βk) := by cas
  have hL1' : 1 ≤ Real.log N := by
    have : (1 : ℝ) ≤ (2 * β)⁻¹ := by
      rw [le_inv_comm₀ one_pos (by positivity), inv_one]; linarith
    exact this.trans hroom
  have hexp : 8 / βk ≤ C := by
    have : 8 / βk ≤ 8 / β := div_le_div_of_nonneg_left (by norm_num) hβ hβk
    linarith [show (0 : ℝ) ≤ 8 / β from by positivity]
  calc Nk ≤ (Real.log N / (2 * β)) ^ (4 / βk) := hNk
    _ ≤ Real.log N ^ (8 / βk) := h1.trans_eq h2
    _ ≤ Real.log N ^ C := Real.rpow_le_rpow_of_exponent_le hL1' hexp

/-- The explicit absorption condition gives `log N ≥ 1 / (2β)`. -/
private theorem pdeR_growing_ring_s_cyl_7_aux_hroom_of_abs (β C N : ℝ) (K : ThrConsts) (hβ : 0 < β)
    (hβ1 : β ≤ 1 / 80)
    (hC : 8 / β + 4 ≤ C) (hN : 0 < N) (hN4 : 4 ≤ Real.log N) (h : AbsExplicitRing β C N K) :
    (2 * β)⁻¹ ≤ Real.log N := by
  have hL0 : 0 < Real.log N := by linarith
  have hC0 : 0 < C := by have : 0 < 8 / β := by positivity
                         linarith
  have h1 : N ^ (-β) * Real.log N ^ C ≤ 1e-6 := h.abs5R_drift.2.2.2
  have hP : Real.log N ^ C ≤ N ^ β := by
    have hNβ : 0 < N ^ β := Real.rpow_pos_of_pos hN β
    have e : N ^ β * (N ^ (-β) * Real.log N ^ C) = Real.log N ^ C := by cas
    calc Real.log N ^ C = N ^ β * (N ^ (-β) * Real.log N ^ C) := e.symm
      _ ≤ N ^ β * 1e-6 := mul_le_mul_of_nonneg_left h1 hNβ.le
      _ ≤ N ^ β := by nlinarith
  have hlog : C * Real.log (Real.log N) ≤ β * Real.log N := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hL0 C) hP
    rwa [Real.log_rpow hL0, Real.log_rpow hN] at this
  have hll : 1 ≤ Real.log (Real.log N) := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) (le_trans ?_ hN4)
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hCβ : C ≤ β * Real.log N := le_trans (by nlinarith) hlog
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have h8 : 8 / β ≤ C := by linarith
  have : 8 ≤ β * C := by rwa [div_le_iff₀ hβ, mul_comm] at h8
  nlinarith [mul_le_mul_of_nonneg_left hCβ hβ.le]

/-- The growing-layer property of the child: at a time `w` of the stage, if the carried facts, the
rows of the older layers and the H2 bounds of the child hold on `[t k, w]`, then
`layerPropOn T' Cg k w` holds. -/
theorem pdeR_growing_ring
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hB' : T'.BaseOKRing Cn b) (hreg : T'.RunRegular k t₁)
    (hrestrict : ∀ t₁' ∈ Icc (T.pl.t k) t₁, DifferentiableAt ℝ T'.pl.ψ t₁' →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext t₁')
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k + 1 → 4 ≤ Real.log (T'.pl.N j))
    (hlen : t₁ - T.pl.t k ≤ 2)
    (Cg : ℝ → ℝ) (hCg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hthr4g : ∀ (β N : ℝ), 0 < β → β ≤ 1 / 80 → NStar β ≤ N → thr4RingOf g K hK Pr Cg χ₀ hχ β ≤ N)
    (hpsi0 : 0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1 / 100 ∧
      10 / (T'.pl.P (k + 1)).psi0 ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β))
    (hAflat : 1 ≤ T'.pl.Aflat4 (k + 1) ∧ T'.pl.Aflat4 (k + 1) ≤
      (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β))
    (hmuS : ∀ w ∈ Ioc (T.pl.t k) t₁, ∫ t in (T'.nbg (k + 1) w).tIn..(T'.nbg (k + 1) w).τ,
      |(T'.nbg (k + 1) w).mu t| ≤ 1e-7)
    (hthrκ : 12 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 +
      T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k +
          T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) / g.r₀ +
        (T'.pl.base.A0 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) +
          T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k +
            T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) +
          ∑ i ∈ Finset.Icc 1 k, |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ
              0| * (T'.pl.P i).thetaPark) / b.Gbar0 ≤ 5e-7)
    (hH1c : ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
      ∀ s ∈ Icc (T.pl.t k) t₁, T'.pl.H1m (k + 1) C s)
    (hphase : ∃ CX : ℝ, 0 < CX ∧ CX ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
      ∀ s ∈ Icc (T.pl.t k) t₁,
      ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) s),
        T'.IsKinOnRing (k + 1) s R →
        ∀ t ∈ Icc (T.pl.t k) s, Layer.PhaseRegimeRing g (R.X t) (T'.pl.P (k + 1)).M
          (T'.pl.P (k + 1)).gammaStar CX
          ((T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell))
    (hampwin : ∀ u ∈ Icc (T.pl.t k) t₁, T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤
      32 * (T'.pl.P (k + 1)).thetaPark)
    (hgrowth : ∀ u ∈ Icc (T.pl.t k) t₁, 0 < T'.pl.growth (k + 1) u) :
    ∀ w ∈ Icc (T.pl.t k) t₁, T.pl.t k < w → (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ s ∈ Icc (T.pl.t k) w, ∀ j, 1 ≤ j → j ≤ k →
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr j s ∧
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).forceOK T' j s ∧
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cr j s) →
      (∀ s ∈ Icc (T.pl.t k) w, T'.pl.H2m (k + 1) s) →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cg k w := by
  intro w hw hlt0 hcarW hbuiltW hH2W
  have hm : 1 ≤ k + 1 := by omega
  obtain ⟨hAgree, hβeq, -, htk1, -, -, -, -, -, -, -, -, hψsm, hψends,
      _, -, -, hreal, hNK, -⟩ := id hrun
  have hSR := hD.state.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hAgree.pl hSR.t_mono
  have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
    unfold Tower.TowerData.tIn; rw [Nat.add_sub_cancel, htk]
  have hreal1 : T'.RealisedAtRing K χ₀ (k + 1) t₁ := hreal (k + 1) hm le_rfl
  have hrealW : T'.RealisedAtRing K χ₀ (k + 1) w := by
    have hlt := hlt0
    have hnd : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) t₁,
        DifferentiableWithinAt ℝ (T'.node (k + 1)) (Icc (T'.pl.tIn (k + 1)) t₁) u :=
      fun u hu ↦ ((hreg.nodes (k + 1) le_rfl).differentiableOn (by simp)) u hu
    exact realisedAtRing_restrict K χ₀ T' (k + 1) t₁ w ⟨by rw [htIn]; exact hw.1, hw.2⟩
        (by rw [htIn]; exact hlt) hnd hreal1
  obtain ⟨R, hKin, hθ, hω, hu, hσn, hΩ, hsm⟩ := hrealW
  have hψdiff : DifferentiableAt ℝ T'.pl.ψ w := by
    rcases eq_or_lt_of_le hw.2 with hEq | hlt
    · rw [hEq]; exact hψends.2.1
    · have htkpos : 0 < T.pl.t k := by
        have h := hSR.t_mono (show 0 ≤ k by omega) (le_refl k) (by linarith [hD.hk] : 0 < k)
        rwa [hSR.t_zero] at h
      exact (hψsm.differentiableOn (by simp)).differentiableAt
          (Icc_mem_nhds (htkpos.trans_le hw.1) hlt)
  have hrunW := hrestrict w hw hψdiff
  have htkpos : 0 < T.pl.t k := by
    have h := hSR.t_mono (show 0 ≤ k by omega) (le_refl k) (by linarith [hD.hk] : 0 < k)
    rwa [hSR.t_zero] at h
  have hregW : T'.RunRegular k w := hreg.mono hw.2
  have hβ0 : 0 < (T'.pl.P (k + 1)).β := (T'.pl.P (k + 1)).β_pos
  have hβ1 : (T'.pl.P (k + 1)).β ≤ 1 / 80 := (T'.pl.P (k + 1)).β_le
  have hCrpos : 0 < Cr (T'.pl.P (k + 1)).β := by
    have h1 := hD.cg _ hβ0 hβ1
    have h2 : 0 < 8 / (T'.pl.P (k + 1)).β := by positivity
    linarith
  have hNS : NStar (T'.pl.P (k + 1)).β ≤ (T'.pl.P (k + 1)).N := by rw [hβeq]; exact hlam.1
  have hthrg : NthrRingOf g K hK Pr (T'.pl.P (k + 1)).β (Cg (T'.pl.P (k + 1)).β) χ₀ hχ ≤
      (T'.pl.P (k + 1)).N :=
    (thr4RingOf_spec g K hK Pr Cg χ₀ hχ _ _ (hthr4g _ _ hβ0 hβ1 hNS)).1
  have hCg0 : 0 ≤ Cg (T'.pl.P (k + 1)).β := hCrpos.le.trans (hCg _ hβ0 hβ1)
  have hPDE : ∃ Kc : S4Const,
      Layer.RecipeHyp (T'.pl.P (k + 1)) R Kc (T'.pl.N (k + 1 - 1)) (Cg (T'.pl.P (k + 1)).β) ∧
      Layer.S4GlobalHypRing (T'.nbg (k + 1) w) (T'.pl.P (k + 1)) Kc ∧ ∃ ε : ℝ, ε ≤ 1e-5 ∧
      Layer.DressHyp R ε := by
    have hlt := hlt0
    obtain ⟨C, hC0, hCg2, hH1m⟩ := hH1c
    obtain ⟨CX, hCX0, hCXg, hphR⟩ := hphase
    have hNk1 : (T'.pl.P (k + 1)).N = T'.pl.N (k + 1) := by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hNpos : 0 < T'.pl.N (k + 1) := by
      rw [← hNk1]; exact lt_of_lt_of_le (Real.exp_pos 1) hlam.2.2.2.1
    have hgaugeP : T'.gaugeL Cr (k + 1) = (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) := rfl
    have hlogN : 4 ≤ Real.log (T'.pl.P (k + 1)).N := by
      rw [hNk1]; exact hlogN4 (k + 1) (by omega) le_rfl
    have hGF := pdeR_row4_interval_form_s_tr_1_aux_gauge_floor (Real.log (T'.pl.P (k + 1)).N)
        (Cr (T'.pl.P (k + 1)).β)
      (T'.pl.P (k + 1)).β hlogN hβ0 hβ1 (hD.cg _ hβ0 hβ1)
    have hgauge1 : 1 ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) := hGF.2.2.2.2
    obtain ⟨Kc₁, hKcCR, hKcP, hKcT, hKcX⟩ : ∃ Kc₁ : S4Const, Kc₁.CR' = C * Real.exp 2e-7 ∧
        Kc₁.P = T'.gaugeL Cr (k + 1) ∧
        Kc₁.Tera = 2 ∧ Kc₁.CX = CX :=
      ⟨⟨C * Real.exp 2e-7, T'.gaugeL Cr (k + 1), 2, CX, by positivity,
        by rw [hgaugeP]; exact hgauge1, by norm_num, hCX0⟩,
        rfl, rfl, rfl, rfl⟩
    have hlt' : T'.pl.tIn (k + 1) < w := by rw [htIn]; exact hlt
    have hWF := nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext w hrunW
        hregW (k + 1) hm le_rfl hlt'
    have hwf : (T'.nbg (k + 1) w).WellFormed := hWF.1
    have hph : ∀ t ∈ Icc (T'.pl.tIn (k + 1)) w,
        Layer.PhaseRegimeRing g (R.X t) (T'.pl.P (k + 1)).M (T'.pl.P (k + 1)).gammaStar Kc₁.CX
          ((T'.pl.P (k + 1)).gammaStar * (T'.pl.P (k + 1)).ell) := fun t ht ↦ by
      rw [hKcX]; exact hphR w hw R hKin t (by rw [← htIn]; exact ht)
    have hH2 := row2_deform_stretch_ring T' (k + 1) hm w R hKin (hH2W w ⟨hw.1, le_rfl⟩) hNpos
    have hgeo : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) w, Metric.ball (0 : R2) 2 ⊆
        Layer.halfPlaneN g ((T'.nbg (k + 1) w).xc u) := by
      intro u hu x hx
      have hok := hwf.node_ok u hu
      refine (Layer.FgParts_reg_ring_aux_hp g _ hok).2.1 ?_
      rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hx
      have := g.one_le_R₀; linarith
    have hH6 : w - T'.pl.tIn (k + 1) ≤ Kc₁.Tera := by cas
    have hexact : Layer.ExactSiteCoeffs (T'.pl.P (k + 1)) R := hKin.exact
    have hgrowthR : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) w, 0 < R.growth u := fun u hu ↦ by
      rw [← (K0h_growth_eq T' (k + 1) w R hKin u hu).1]
      exact hgrowth u ⟨by rw [← htIn]; exact hu.1, hu.2.trans hw.2⟩
    have hrows : (∀ u ∈ Icc (T'.pl.tIn (k + 1)) w,
        ∀ kk ≤ (T'.pl.P (k + 1)).m0 + 2 + ((T'.pl.P (k + 1)).M + 1) * (2 * (T'.pl.P (k + 1)).M + 2),
        (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩
          Layer.halfPlaneN g ((T'.nbg (k + 1) w).xc u)) kk
            (fun x ↦ (T'.nbg (k + 1) w).U u x i) ≤ ENNReal.ofReal (Kc₁.P ^ (kk + 1))) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) 2) kk ((T'.nbg (k + 1) w).Th u) ≤
          ENNReal.ofReal (Kc₁.P ^ (kk + 1)) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T'.nbg (k + 1) w).xc u)) kk
          ((T'.nbg (k + 1) w).Om u) ≤
          ENNReal.ofReal (Kc₁.P ^ (kk + 1))) ∧
      Layer.S4GlobalHypRing (T'.nbg (k + 1) w) (T'.pl.P (k + 1)) Kc₁ ∧
      (g.r₀ ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
        g.r₀⁻¹ ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β)) ∧
      (∀ t ∈ Icc (T'.pl.tIn (k + 1)) w, |(T'.nbg (k + 1) w).mu t| ≤
        (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β)) := by
      have hA := pdeR_growing_ring_s_pot_8_aux_rowAnte (hhyps := hD) (hrunP := hrun)
          (hbaseRun := hB') (hts_mem := hw)
        (hcarried := hcarW)
          (hlamAdm := ⟨hlam.1, hlam.2.1, hlam.2.2.1, hlam.2.2.2.1, hlam.2.2.2.2.1⟩)
          (hlogN4c := hlogN4)
        (hlower1 := fun j hj hjk ↦ hbuiltW w ⟨hw.1, le_rfl⟩ j hj (le_of_lt hjk))
          (hkout := fun u hu ↦ hbuiltW u hu k hD.hk le_rfl)
      have hBG : BackgroundGaugeRowsRing g κc Pr K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) b Cr
          Nrow := hD.rows.1
      exact pdeR_growing_ring_s_unq_3_aux_rows_of_ante K hK χ₀ hχ _ b Cr Cn Nrow hBG T' k
          (k + 1) w hA Kc₁ hKcP
    obtain ⟨hH4, hGl, hr0', hmu'⟩ := hrows
    have hgmono : (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ≤
        (T'.pl.P (k + 1)).gauge (Cg (T'.pl.P (k + 1)).β) :=
      pdeR_growing_ring_s_asm_4_aux_gauge_mono _ (by linarith [hlogN]) (hCg _ hβ0 hβ1)
    have hr0 : g.r₀ ≤ (T'.pl.P (k + 1)).gauge (Cg (T'.pl.P (k + 1)).β) ∧
        g.r₀⁻¹ ≤ (T'.pl.P (k + 1)).gauge (Cg (T'.pl.P (k + 1)).β) :=
      ⟨hr0'.1.trans hgmono, hr0'.2.trans hgmono⟩
    have hmu : ∀ t ∈ Icc (T'.pl.tIn (k + 1)) w, |(T'.nbg (k + 1) w).mu t| ≤
        (T'.pl.P (k + 1)).gauge (Cg (T'.pl.P (k + 1)).β) :=
      fun t ht ↦ (hmu' t ht).trans hgmono
    have himu : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) w, |(T'.nbg (k + 1) w).imu u| ≤ 1 :=
      pdeR_growing_ring_s_pot_8_aux_imu_le_one (hrun := hrun) (hreg := hreg) (w := w)
        (hw := ⟨hlt'.le, hw.2⟩)
    have hdress : ∃ ε : ℝ, ε ≤ 1e-5 ∧ Layer.DressHyp R ε := by
      obtain ⟨D1, hD1⟩ : ∃ D1 : ℝ, D1 = T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 :=
        ⟨_, rfl⟩
      obtain ⟨Dk, hDk⟩ : ∃ Dk : ℝ, Dk = T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k :=
        ⟨_, rfl⟩
      obtain ⟨Dc, hDc⟩ : ∃ Dc : ℝ, Dc = T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) *
          T'.gaugeL Cn (k + 1) := ⟨_, rfl⟩
      have hcarw := hcarW w ⟨hw.1, le_rfl⟩
      have hdTot : T'.dTot 0 w ≤ D1 := by rw [hD1]; exact hcarw.2.2.2.2.2.2.1
      have hxcont : ContinuousOn T'.xcDot (Icc 0 t₁) := hNK.centre_cont
      have hdmono : ∀ a b', 0 ≤ a → a ≤ b' → b' ≤ t₁ → T'.dTot 0 a ≤ T'.dTot 0 b' := by
        intro a b' h0 hab hb
        unfold Tower.TowerData.dTot
        refine intervalIntegral.integral_mono_interval le_rfl h0 hab ?_ ?_
        · exact Filter.Eventually.of_forall fun x ↦ norm_nonneg _
        · exact (hxcont.norm.mono
              ((Set.uIcc_of_le (h0.trans hab)).subset.trans
                (Icc_subset_Icc_right hb))).intervalIntegrable
      have hdTotv : ∀ v ∈ Icc (0 : ℝ) w, T'.dTot 0 v ≤ D1 :=
        fun v hv ↦ (hdmono v w hv.1 hv.2 hw.2).trans hdTot
      have hsiteD : ∀ v ∈ Icc (0 : ℝ) w, ‖T'.xc v‖ ≤ D1 := by
        intro v hv
        have hC1 : ContDiffOn ℝ 1 T'.xc (Icc 0 v) :=
          (hreg.site.of_le (by simp)).mono (Icc_subset_Icc_right (hv.2.trans hw.2))
        exact (site_within_dTot T' v hv.1 hB'.xc_zero hC1).1.trans (hdTotv v hv)
      obtain ⟨rA, hrA⟩ : ∃ rA : ℕ → ℝ, rA = fun i ↦
          |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
          Real.log (T'.pl.P i).N ^ |CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0| *
            (T'.pl.P i).thetaPark := ⟨_, rfl⟩
      obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = T'.pl.base.A0 * (2 * D1 + Dk + Dc) + ∑ i ∈ Finset.Icc 1 k,
          rA i := ⟨_, rfl⟩
      have hsmall : 12 * (D1 + Dk + Dc) / g.r₀ + S / b.Gbar0 ≤ 5e-7 := by
        rw [hSdef, hrA, hD1, hDk, hDc]; exact hthrκ
      have htIn_le : T'.pl.tIn k ≤ T.pl.t k := by
        have hPk' := hreg.tIn_mono k (k + 1) (by omega) le_rfl
        rw [htIn] at hPk'; exact hPk'
      have hkcu : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) w, |(T'.nbg (k + 1) w).kappaC u / κc -
          1| ≤ 1.2e-6 := by
        intro u hu'
        have hu : u ∈ Icc (T.pl.t k) w := ⟨by rw [← htIn]; exact hu'.1, hu'.2⟩
        have hu0 : u ∈ Icc (0 : ℝ) w := ⟨htkpos.le.trans hu.1, hu.2⟩
        have hut : u ≤ t₁ := hu.2.trans hw.2
        have hdistk : ‖T'.nodeRel k u‖ ≤ Dk := by
          rw [hDk]; exact (hcarw.2.1 k hD.hk le_rfl).dist u ⟨htIn_le.trans hu.1, hu.2⟩
        have hdistc : ‖T'.nodeRel (k + 1) u‖ ≤ Dc := by rw [hDc]; exact hcarw.2.2.1 u ⟨hu'.1, hu.2⟩
        have hD10 : 0 ≤ D1 := (norm_nonneg _).trans (hsiteD u hu0)
        have hDk0 : 0 ≤ Dk := (norm_nonneg _).trans hdistk
        have hDc0 : 0 ≤ Dc := (norm_nonneg _).trans hdistc
        have hsite : ‖T'.xc u‖ ≤ D1 + Dk + Dc := by linarith [hsiteD u hu0]
        have hbase : ∀ x : R2, |T'.pl.θL 0 u x| ≤ T'.pl.base.A0 * (‖x‖ + D1) := fun x ↦
          (theta0_at_site_le T' hB' t₁ hψsm.continuousOn hxcont u ⟨hu0.1, hut⟩ x).trans
            (mul_le_mul_of_nonneg_left (by linarith [hdTotv u hu0])
              (by linarith [T'.pl.base.A0_ge]))
        have hrA0 : ∀ i, 1 ≤ i → i ≤ k → 0 ≤ rA i := by
          intro i hi1 hik
          obtain ⟨Ri, _, -, Kci, hRHi, -⟩ := ((hbuiltW u hu) i hi1 hik).1
          have hlog : 0 ≤ Real.log (T'.pl.P i).N := by
            have he := hRHi.gauge.N_ge
            exact Real.log_nonneg (le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he)
          have hθp : 0 < (T'.pl.P i).thetaPark := by
            unfold Layer.LayerParams.thetaPark; exact Real.rpow_pos_of_pos
                (by unfold Layer.LayerParams.N; exact Real.exp_pos _) _
          rw [hrA]
          exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hlog _)) hθp.le
        have hpark : ∀ i, 1 ≤ i → i ≤ k → ∀ x : R2, |T'.pl.θL i u x| ≤ rA i := by
          intro i hi1 hik x
          obtain ⟨R', _, tv, hOut, -, -, hθL, -, -, -⟩ := ((hbuiltW u hu) i hi1 hik).2.2
          obtain ⟨Ri, _, -, Kci, hRHi, -⟩ := ((hbuiltW u hu) i hi1 hik).1
          have htIni : T'.pl.tIn i ≤ u :=
            (hreg.tIn_mono i k hik (by omega)).trans (htIn_le.trans hu.1)
          have huI : u ∈ Icc (T'.pl.tIn i) u := ⟨htIni, le_rfl⟩
          rw [hθL u huI x]
          have hsz := hOut.size_gam 0 u huI
          simp only [Nat.cast_zero, Real.rpow_zero, mul_one] at hsz
          set C0 : ℝ := CszRingOf g K hK Pr (T'.pl.P i).β (Cr (T'.pl.P i).β) χ₀ hχ 0
          set r : ℝ := C0 * Real.log (T'.pl.P i).N ^ C0 * (T'.pl.P i).thetaPark
          have hlog : 0 ≤ Real.log (T'.pl.P i).N := by
            have he := hRHi.gauge.N_ge
            exact Real.log_nonneg (le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he)
          have hθp : 0 < (T'.pl.P i).thetaPark := by
            unfold Layer.LayerParams.thetaPark; exact Real.rpow_pos_of_pos
                (by unfold Layer.LayerParams.N; exact Real.exp_pos _) _
          have hr_le : max r 0 ≤ rA i := by
            refine max_le ?_ (hrA0 i hi1 hik)
            rw [hrA]
            change C0 * Real.log (T'.pl.P i).N ^ C0 * (T'.pl.P i).thetaPark ≤
                |C0| * Real.log (T'.pl.P i).N ^ |C0| * (T'.pl.P i).thetaPark
            rcases le_or_gt 0 C0 with hc | hc
            · rw [abs_of_nonneg hc]
            · have h1 : C0 * Real.log (T'.pl.P i).N ^ C0 * (T'.pl.P i).thetaPark ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg hlog _)) hθp.le
              have h2 : 0 ≤ |C0| * Real.log (T'.pl.P i).N ^ |C0| * (T'.pl.P i).thetaPark :=
                mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hlog _)) hθp.le
              linarith
          have hsz' : Analysis.cnorm 0 (Layer.gamLayer Pr (T'.pl.P i) R' (T'.pl.N (i - 1)) u) ≤
              ENNReal.ofReal (max r 0) :=
            hsz.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
          have h := Analysis.abs_iterPartial_le_of_cnorm_le (le_max_right _ _) hsz' [] (by simp)
              (x - T'.nodeRel i u)
          exact h.trans hr_le
        have hSsum0 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, rA i := Finset.sum_nonneg fun i hi ↦ by
          have := Finset.mem_Icc.1 hi; exact hrA0 i this.1 this.2
        have hS0 : 0 ≤ S := by
          have : 0 ≤ T'.pl.base.A0 * (2 * D1 + Dk + Dc) :=
            mul_nonneg (by linarith [T'.pl.base.A0_ge]) (by linarith)
          rw [hSdef]; linarith
        have hsumθ : ∑ i ∈ Finset.range (k + 1), |T'.pl.θL i u (T'.nodeRel (k + 1) u)| ≤ S := by
          rw [hSdef, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
          have h0 : |T'.pl.θL 0 u (T'.nodeRel (k + 1) u)| ≤ T'.pl.base.A0 * (2 * D1 + Dk + Dc) := by
            refine (hbase _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [T'.pl.base.A0_ge]))
            linarith
          have h1 : ∑ i ∈ Finset.Ico (0 + 1) (k + 1), |T'.pl.θL i u (T'.nodeRel (k + 1) u)| ≤
              ∑ i ∈ Finset.Icc 1 k, rA i := by
            have hsub : Finset.Ico 1 (k + 1) ⊆ Finset.Icc 1 k := by rfl
            calc ∑ i ∈ Finset.Ico (0 + 1) (k + 1), |T'.pl.θL i u (T'.nodeRel (k + 1) u)| ≤
                  ∑ i ∈ Finset.Ico 1 (k + 1), rA i :=
                  Finset.sum_le_sum fun i hi ↦ by
                    rw [Finset.mem_Ico] at hi; exact hpark i hi.1 (by omega) _
              _ ≤ ∑ i ∈ Finset.Icc 1 k, rA i :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ ↦ by
                    have := Finset.mem_Icc.1 hi; exact hrA0 i this.1 this.2
          linarith
        have hconj := conjFactor_eq_exp_imu K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun
            hreg (k + 1) le_rfl w ⟨hlt'.le, hw.2⟩ u hu'
        have himu7 : |(T'.nbg (k + 1) w).imu u| ≤ 1e-7 :=
          pdeR_row4_interval_form_s_asm_2_aux_imu_abs_le_of (T'.nbg (k + 1) w) hWF.2.1
            (hmuS w ⟨hlt0, hw.2⟩) u hu'
        have hcf : 0 < T'.conjFactor (k + 1) u ∧ |Real.log (T'.conjFactor (k + 1) u)| ≤ 1e-7 := by
          rw [hconj, Real.log_exp]; exact ⟨Real.exp_pos _, himu7⟩
        have hpt := pdeR_row4_interval_form_s_asm_2_aux_kc_pointwise T' hB' (k + 1) u hu'.1
            (hreg.nodesOK (k + 1) le_rfl u ⟨hu'.1, hut⟩)
          (D1 + Dk + Dc) S (by linarith) hS0 hsite (by linarith [hdistc]) hsumθ hcf hsmall
        have hread : (T'.nbg (k + 1) w).kappaC u = (T'.nbg (k + 1) u).kappaC u := by
          rw [nbg_kappaC_close_ring_aux_read T' (k + 1) w u hu',
              (pdeR_row4_interval_form_s_asm_2_aux_kc_read T' (k + 1) u hu'.1).2.2]
        rw [hread]
        exact pdeR_row4_interval_form_s_asm_2_aux_unconj _ κc _ _ hD.kpos hconj himu7 hpt
      refine ⟨1.2e-6, by norm_num, ?_⟩
      exact pdeR_row4_interval_form_s_asm_2_aux_dressHyp_of_exact R hD.kpos hexact
          hkcu hWF.2.1 hlt'.le
        (hmuS w ⟨hlt0, hw.2⟩)
    obtain ⟨ε, hε, hDr⟩ := hdress
    have hcoef : ContDiffOn ℝ ∞ R.ad (Icc (T'.pl.tIn (k + 1)) w) ∧
        ContDiffOn ℝ ∞ R.bd (Icc (T'.pl.tIn (k + 1)) w) ∧
        ContDiffOn ℝ ∞ (T'.nbg (k + 1) w).mu (Icc (T'.pl.tIn (k + 1)) w) := by
      have hM : 1 ≤ (T'.pl.P (k + 1)).M := by
        unfold Layer.LayerParams.M
        have : (0 : ℝ) < 1 / (T'.pl.P (k + 1)).β ^ 2 := by positivity
        exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 this))
      obtain ⟨had, hbd⟩ := pdeR_row4_interval_form_s_asm_2_aux_exact_smooth hwf (T'.pl.P (k + 1))
          hD.kpos.ne' hM R hexact
      refine ⟨had, hbd, ?_⟩
      exact pdeR_row4_interval_form_s_asm_2_aux_mu_smooth T' (k + 1) w hlt'
          (by rw [htIn]; exact htkpos.le)
        ((hreg.nodes (k + 1) le_rfl).mono (Icc_subset_Icc le_rfl hw.2)) (fun u hu ↦
          hreg.nodesOK (k + 1) le_rfl u ⟨hu.1, hu.2.trans hw.2⟩)
    have hgk : (T'.pl.P (k + 1)).gauge (Cg (T'.pl.P (k + 1)).β) =
        Real.log (T'.pl.P (k + 1)).N ^ Cg (T'.pl.P (k + 1)).β := rfl
    have hGFg := pdeR_row4_interval_form_s_tr_1_aux_gauge_floor (Real.log (T'.pl.P (k + 1)).N)
        (Cg (T'.pl.P (k + 1)).β)
      (T'.pl.P (k + 1)).β hlogN hβ0 hβ1 ((hD.cg _ hβ0 hβ1).trans (hCg _ hβ0 hβ1))
    have hgmono' : (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ≤
        (T'.pl.P (k + 1)).gauge (Cg (T'.pl.P (k + 1)).β) :=
      pdeR_growing_ring_s_asm_4_aux_gauge_mono _ (by linarith [hlogN]) (hCg _ hβ0 hβ1)
    have hNk : T'.pl.N k = T.pl.N k := (hsc k le_rfl).2.2.2.1
    have hAeq : (T'.nbg (k + 1) w).Aflat = T'.pl.Aflat4 (k + 1) := by
      have htk0 : T'.pl.tIn (k + 1) ∈ Icc (0 : ℝ) t₁ := by rw [htIn]; exact ⟨htkpos.le, htk1⟩
      have hflat := chainR_burnin_aux_flat b T' hB'.GamBar_eq (T'.xc (T'.pl.tIn (k + 1)))
          (hreg.siteOK _ htk0)
      refine (K0e_nbg_Aflat T' (k + 1) w hlt'.le hflat.fderiv hflat.differentiableAt (fun i hi ↦ ?_)
        (hNK.insert (k + 1) hm le_rfl (by rw [htIn]; exact htk1))).1
      have hjt := hreg.thL i (by omega)
      have hmem : (T'.pl.tIn (k + 1), (0 : R2)) ∈ Icc (T'.pl.tIn i) t₁ ×ˢ (univ : Set R2) :=
        ⟨⟨hreg.tIn_mono i (k + 1) (by omega) le_rfl, by rw [htIn]; exact htk1⟩, mem_univ _⟩
      have hslice : ContDiffWithinAt ℝ ∞ (fun x : R2 ↦ T'.pl.θL i (T'.pl.tIn (k + 1)) x) univ 0 :=
        (hjt (T'.pl.tIn (k + 1), 0) hmem).comp 0
          ((contDiffWithinAt_const.prodMk contDiffWithinAt_id)) (fun x _ ↦ ⟨hmem.1, mem_univ _⟩)
      exact (hslice.differentiableWithinAt (by simp)).differentiableAt Filter.univ_mem
    have hgaugeH : Layer.GaugeHyp κc (T'.pl.P (k + 1)) (T'.nbg (k + 1) w).toBackground Kc₁
        (T'.pl.N (k + 1 - 1))
        (Cg (T'.pl.P (k + 1)).β) := by
      have hκlog := hD.klog
      have hκpos := hD.kpos
      have hκ1 : κc ≤ Real.exp 30 := by
        have h := (abs_le.1 hκlog).2
        calc κc = Real.exp (Real.log κc) := (Real.exp_log hκpos).symm
          _ ≤ Real.exp 30 := Real.exp_le_exp.2 h
      have hκ2 : Real.exp (-30) ≤ κc := by
        have h := (abs_le.1 hκlog).1
        calc Real.exp (-30) ≤ Real.exp (Real.log κc) := Real.exp_le_exp.2 h
          _ = κc := Real.exp_log hκpos
      have hg30 : Real.exp 30 ≤ (T'.pl.P (k + 1)).gauge (Cg (T'.pl.P (k + 1)).β) := by
        rw [hgk]; exact hGFg.1
      have hβk : (T'.pl.P (k + 1)).β ≤ (T.pl.P k).β := by
        rcases hD.beta with h | h
        · rw [hβeq, h]
        · rw [hβeq, h]; linarith [(T.pl.P k).β_pos]
      have hroom := pdeR_growing_ring_s_cyl_7_aux_hroom_of_abs (T'.pl.P (k + 1)).β
          (Cr (T'.pl.P (k + 1)).β) (T'.pl.P (k + 1)).N Kc
        hβ0 hβ1 (hD.cg _ hβ0 hβ1) (lt_of_lt_of_le (Real.exp_pos 1) hlam.2.2.2.1) hlogN
        (nstarRing_spec _ Cr Kc _ _ hβ0 hβ1 hCrpos ((hD.ndom _ hβ0 hβ1).1.trans hNS)).2
      have hNprev : T.pl.N k ≤ (T'.pl.P (k + 1)).gauge (Cg (T'.pl.P (k + 1)).β) := by
        rw [hgk]
        exact pdeR_growing_ring_s_cyl_7_aux_Nprev_le_gauge (T'.pl.P (k + 1)).N (T.pl.N k)
            (T'.pl.P (k + 1)).β (T.pl.P k).β
          (Cg (T'.pl.P (k + 1)).β) hβ0 hβ1 hβk hroom
            ((hD.cg _ hβ0 hβ1).trans (hCg _ hβ0 hβ1)) hlam.2.2.2.2.1
      have hNkP : T.pl.N k = (T.pl.P k).N := by
        unfold Tower.TowerData.N; rw [ite_eq_right (by linarith [hD.hk] : k ≠ 0)]
      have hNkpos : 0 < T.pl.N k := by rw [hNkP]; exact Real.exp_pos _
      have hNk1' : 1 ≤ T.pl.N k := by
        have h4 := hlogN4 k hD.hk (by omega)
        rw [hNk] at h4
        have h := (Real.le_log_iff_exp_le hNkpos).1 h4
        exact le_trans (Real.one_le_exp (by norm_num)) h
      have he2 : Real.exp 2e-7 ≤ 2 := by cega
      have hNprev' : T'.pl.N (k + 1 - 1) = T.pl.N k := by rw [Nat.add_sub_cancel]; exact hNk
      exact
        { N_ge := hlam.2.2.2.1
          psi0_le := by
            have h := hpsi0.2.1
            change (T'.pl.P (k + 1)).psi0 ≤ 0.01
            have : T'.pl.psi0 (k + 1) = (T'.pl.P (k + 1)).psi0 := rfl
            rw [← this]; linarith
          CR' := by
            rw [hKcCR]
            calc C * Real.exp 2e-7 ≤ C * 2 := mul_le_mul_of_nonneg_left he2 hC0.le
              _ = 2 * C := by ring
              _ ≤ _ := hCg2.trans hgmono'
          P := by rw [hKcP, hgaugeP]; exact hgmono'
          Tera := by rw [hKcT, hgk]; exact hGFg.2.1
          CX := by rw [hKcX]; exact hCXg.trans hgmono'
          gammaStar := by unfold Layer.LayerParams.gammaStar; exact hpsi0.2.2.trans hgmono'
          psi0_pos := hpsi0.1
          Aflat := by
            show 1 ≤ (T'.nbg (k + 1) w).Aflat ∧ (T'.nbg (k + 1) w).Aflat ≤ _
            rw [hAeq]; exact ⟨hAflat.1, hAflat.2.trans hgmono'⟩
          kappa := by
            refine ⟨hκpos, hκ1.trans hg30, ?_⟩
            have hinv : ((T'.pl.P (k + 1)).gauge (Cg (T'.pl.P (k + 1)).β))⁻¹ ≤ (Real.exp 30)⁻¹ :=
              inv_anti₀ (Real.exp_pos 30) hg30
            rw [← Real.exp_neg] at hinv
            exact hinv.trans hκ2
          Nprev := by rw [hNprev']; exact ⟨hNk1', hNprev⟩ }
    have hpl : ∀ s' ∈ Icc (T'.pl.tIn (k + 1)) w, ∀ u ∈ Icc (T'.pl.tIn (k + 1)) w, s' ≤ u →
        ‖T'.pl.Rhat (k + 1) u s'‖ * T'.pl.growth (k + 1) s' ≤ C * T'.pl.growth (k + 1) u := by
      intro s' hs' u hu hsu
      have h := hH1m w hw
      exact h s' (by exact hs') u ⟨hsu, hu.2⟩
    have hH1 := row3_propagator_ring T' (k + 1) w C ε R hKin hDr hpl
    refine ⟨Kc₁, recipeHyp_on_era T' (k + 1) w R Kc₁ (Cg (T'.pl.P (k + 1)).β) hwf hph hH2 hgeo hH4
      (fun s' hs' u hu hsu ↦ by rw [hKcCR]; exact hH1 s' hs' u hu hsu) hH6 hcoef hexact hgrowthR
        himu hgaugeH hr0 hmu, hGl, ε, hε, hDr⟩
  have hAmp : Layer.AmpBound (T'.pl.P (k + 1)) R := by
    intro t ht
    have ht' : t ∈ Icc (T'.pl.tIn (k + 1)) w := ht
    have htT : t ∈ Icc (T.pl.t k) t₁ := ⟨by rw [← htIn]; exact ht'.1, ht'.2.trans hw.2⟩
    have hg := (K0h_growth_eq T' (k + 1) w R hKin t ht').1
    rw [← hg]
    exact ⟨(hgrowth t htT).le, hampwin t htT⟩
  obtain ⟨Kc₁, hH, hGl, ε, hε, hDr⟩ := hPDE
  refine ⟨⟨R, hKin, hAmp, Kc₁, hH, hGl, ε, hε, hDr⟩, fun hL hpark ↦ ?_⟩
  obtain ⟨hrampL, tv, htv1, htv2, hRhat, hmono, -, hpk, hΛL, -⟩ := id hL
  have hgap : (T'.pl.N k)⁻¹ ≤ 2 / (T'.nbg (k + 1) w).sigma κc :=
    (chainR_burnin_succ (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun) (hB' := hB')
      (ts := w) (hts := hw)
      (hcar := hcarW w ⟨hw.1, le_rfl⟩) (hA4 := by linarith [hAflat.1])).2
  have htin : T'.pl.tIn (k + 1) ≤ T'.pl.t (k + 1) := by linarith
  have hRhat' : ∀ t' ∈ Icc (T'.pl.tIn (k + 1)) (T'.pl.tIn (k + 1) + (T'.pl.N k)⁻¹),
      ‖T'.pl.Rhat (k + 1) t' (T'.pl.tIn (k + 1))‖ ≤ Real.exp 3 := by
    simpa only [Nat.add_sub_cancel] using hRhat
  have hramp : (T'.nbg (k + 1) w).tIn + (T'.pl.N k)⁻¹ ≤ T'.pl.t (k + 1) := by
    change T'.pl.tIn (k + 1) + (T'.pl.N k)⁻¹ ≤ T'.pl.t (k + 1)
    simpa only [Nat.add_sub_cancel] using hrampL
  obtain ⟨hsel, hΛR⟩ := pdeR_row6_sizes_birth_aux T' (k + 1) w R hKin tv htv1.le hpark
      htin hmono hpk hΛL
  have hRtil : ∀ t ∈ Icc (T'.nbg (k + 1) w).tIn (T'.nbg (k + 1) w).τ, t ≤ (T'.nbg (k + 1) w).tIn +
      (T'.pl.N (k + 1 - 1))⁻¹ →
      ‖R.Rtil t (T'.nbg (k + 1) w).tIn‖ ≤ Real.exp 3 := by
    intro t ht htb
    have htInB : (T'.nbg (k + 1) w).tIn = T'.pl.tIn (k + 1) := rfl
    rw [htInB] at ht htb ⊢
    rw [Nat.add_sub_cancel] at htb
    rw [hKin.Rtil_eq (T'.pl.tIn (k + 1)) ⟨le_rfl, ht.1.trans ht.2⟩ t ht]
    exact hRhat' t ⟨ht.1, htb⟩
  exact pdeR_growing_ring_s_asm_4_aux_sizes K hK χ₀ hχ Cg T' (k + 1) w hCg0 hthrg R hKin hθ hω hu
      hσn hΩ hsm Kc₁ hH hGl hAmp tv 0
    hRtil hsel hΛR hgap hramp hpark

end Chain
end Tower
end EulerBlowup.Ring
