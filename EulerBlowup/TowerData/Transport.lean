/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import EulerBlowup.TowerData.Specification

/-!
# Transport between agreeing ring towers

Two ring towers that agree through stage `K` (`TowerData.AgreesUpTo`) have agreeing planar towers,
the same background swirl, and the same steering, centre and nodes up to `t_K`, so the facts of one
tower up to that time hold for the other. This module transports them: the dictionary of shared
quantities (`selfRunR_transport_s_cyl_1_aux_dict`), run regularity
(`selfRunR_transport_s_cyl_1_aux_reg`), node kinematics (`nodeKinematics_of_agreesUpTo`), stage runs
(`selfRunR_transport_s_cyl_1_aux_run`), partial runs (`isPartialRun_of_agreesUpTo`), regular partial
self runs (`selfRunR_transport`) and ring site jet bounds (`siteJetBoundsRing_transport`). The
prefix induction of the tower and the selection of a stage member use them.

## Main results

* `EulerBlowup.Ring.Tower.isPartialRun_of_agreesUpTo`: a partial run up to `t₁ ≤ t_K` passes to
  every tower that agrees through stage `K`, when `t₁ < t_K` or the endpoint derivatives of the new
  tower are given.
* `EulerBlowup.Ring.Tower.selfRunR_transport`: a regular partial self run of stage `k` passes to
  every tower that agrees through stage `k + 1`.
* `EulerBlowup.Ring.Tower.siteJetBoundsRing_transport`: the ring site jet bounds of a layer `i ≤ k`
  at a time `s ≤ t_k` pass to every tower that agrees through stage `k`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- Dictionary for transporting facts between towers that agree through stage `K`: centre velocity,
node velocities, separations, stretched frequencies, backgrounds `Wlt`, `GamFlat`, `Vtil`, layer
parameters and the base shear coincide before `t_K`. -/
theorem selfRunR_transport_s_cyl_1_aux_dict {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} (Cg : ℝ → ℝ)
    (S T : Tower.TowerData g κc Pr) (K : ℕ) (hA : S.AgreesUpTo T K)
    (hmo : StrictMonoOn S.pl.t {i | i ≤ K})
    (h0 : 0 ≤ S.pl.t 0) :
    (∀ u, u ≤ S.pl.t K → T.xcDot u = S.xcDot u) ∧
    (∀ m, m ≤ K → ∀ u, u ≤ S.pl.t K → T.vNode m u = S.vNode m u) ∧
    (∀ m, m + 1 ≤ K → ∀ u, u ≤ S.pl.t K → T.sepVec m u = S.sepVec m u) ∧
    (∀ m, m + 1 ≤ K → ∀ u, u ≤ S.pl.t K → T.Nprime m u = S.Nprime m u ∧ T.xiHat m u = S.xiHat m u ∧
      T.sepPerp m u = S.sepPerp m u) ∧
    (∀ m, m ≤ K → ∀ u, u ≤ S.pl.t K → T.Wlt m u = S.Wlt m u ∧ T.GamFlat m u = S.GamFlat m u ∧
      T.Vtil m u = S.Vtil m u) ∧
    (∀ m, m ≤ K → T.betaL m = S.betaL m ∧ T.gaugeL Cg m = S.gaugeL Cg m ∧ T.pl.N m = S.pl.N m ∧
      T.pl.sigmaFlat m = S.pl.sigmaFlat m ∧ T.pl.P m = S.pl.P m) ∧
    (∀ u, u ≤ S.pl.t K → T.pl.Om0 u = S.pl.Om0 u) := by
  have htK : 0 ≤ S.pl.t K := h0.trans (hmo.monotoneOn (by simp) (by simp) (Nat.zero_le K))
  obtain ⟨hψ, hpt, -, -, -, -⟩ := Tower.glue_pins S.pl T.pl K hA.pl hmo h0
  obtain ⟨hsc, -, -, hb⟩ :=
    BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S.pl T.pl K hA.pl hmo
  have hdot : ∀ u, u ≤ S.pl.t K → T.xcDot u = S.xcDot u := by
    intro u hu
    unfold Tower.TowerData.xcDot
    rcases eq_or_lt_of_le hu with h | h
    · rw [h]; exact hA.site_deriv
    · unfold nodeVel
      apply Filter.EventuallyEq.derivWithin_eq
      · have hev : T.xc =ᶠ[nhds u] S.xc := by
          filter_upwards [Iio_mem_nhds h] with v hv
          exact hA.site v (le_of_lt hv)
        exact hev.filter_mono nhdsWithin_le_nhds
      · exact hA.site u hu
  have hsc' : ∀ m, m ≤ K → T.betaL m = S.betaL m ∧ T.gaugeL Cg m = S.gaugeL Cg m ∧
      T.pl.N m = S.pl.N m ∧
      T.pl.sigmaFlat m = S.pl.sigmaFlat m ∧ T.pl.P m = S.pl.P m := by
    intro m hm
    have hP : T.pl.P m = S.pl.P m := (hsc m hm).2.2.1
    refine ⟨by unfold Tower.TowerData.betaL; rw [hP], by unfold Tower.TowerData.gaugeL; rw [hP],
        (hsc m hm).2.2.2.1,
      (hsc m hm).2.2.2.2.2.2.2.1, hP⟩
  have hvNode : ∀ m, m ≤ K → ∀ u, u ≤ S.pl.t K → T.vNode m u = S.vNode m u := by
    intro m hm u hu
    unfold Tower.TowerData.vNode Tower.TowerData.nodeRel
    rw [(hA.pl.fields m hm u hu).2.2.1, hA.nodes m hm u hu, hA.site u hu]
  have hsep : ∀ m, m + 1 ≤ K → ∀ u, u ≤ S.pl.t K → T.sepVec m u = S.sepVec m u := by
    intro m hm u hu
    unfold Tower.TowerData.sepVec
    rw [hA.nodes m (by omega) u hu, hA.nodes (m + 1) hm u hu]
  have hxi : ∀ m, m + 1 ≤ K → ∀ u, u ≤ S.pl.t K → T.Nprime m u = S.Nprime m u ∧
      T.xiHat m u = S.xiHat m u ∧
      T.sepPerp m u = S.sepPerp m u := by
    intro m hm u hu
    have h1 : T.pl.xi m u = S.pl.xi m u := (hpt m (by omega) u hu).2.1
    have hN : T.Nprime m u = S.Nprime m u := by unfold Tower.TowerData.Nprime; rw [h1]
    have hX : T.xiHat m u = S.xiHat m u := by unfold Tower.TowerData.xiHat; rw [hN, h1]
    exact ⟨hN, hX, by unfold Tower.TowerData.sepPerp; rw [hX, hsep m hm u hu]⟩
  have hbg : ∀ m, m ≤ K → ∀ u, u ≤ S.pl.t K → T.Wlt m u = S.Wlt m u ∧
      T.GamFlat m u = S.GamFlat m u ∧
      T.Vtil m u = S.Vtil m u := by
    intro m hm u hu
    refine ⟨?_, ?_, ?_⟩
    · funext x
      unfold Tower.TowerData.Wlt Tower.TowerData.omStS
      rw [hA.site u hu, (hA.steer u hu).2]
      congr 1
      exact Finset.sum_congr rfl (fun i hi ↦ by
        rw [(hA.pl.fields i ((Finset.mem_range.mp hi).le.trans hm) u hu).2.1])
    · funext x
      unfold Tower.TowerData.GamFlat Tower.TowerData.GamBarS
      rw [hA.site u hu, hA.gamBar]
      congr 1
      exact Finset.sum_congr rfl (fun i hi ↦ by
        rw [(hA.pl.fields i ((Finset.mem_range.mp hi).le.trans hm) u hu).1])
    · funext x
      unfold Tower.TowerData.Vtil Tower.TowerData.Vlt Tower.TowerData.vStS
      rw [hA.site u hu, (hA.steer u hu).1, hdot u hu]
      congr 2
      exact Finset.sum_congr rfl (fun i hi ↦ by
        rw [(hA.pl.fields i ((Finset.mem_range.mp hi).le.trans hm) u hu).2.2.1])
  have hOm0 : ∀ u, u ≤ S.pl.t K → T.pl.Om0 u = S.pl.Om0 u := by
    intro u hu
    unfold Tower.TowerData.Om0
    rw [hb]
    congr 1
    apply intervalIntegral.integral_congr
    intro τ hτ
    have hτ' : τ ≤ S.pl.t K := by
      rcases le_total 0 u with h | h
      · rw [uIcc_of_le h] at hτ; exact hτ.2.trans hu
      · rw [uIcc_of_ge h] at hτ; exact hτ.2.trans htK
    change Real.sin (T.pl.ψ τ) = Real.sin (S.pl.ψ τ)
    rw [(hψ τ hτ').1]
  exact ⟨hdot, hvNode, hsep, hxi, hbg, hsc', hOm0⟩

/-- Run regularity up to `t₁ ≤ t_K` passes to any tower that agrees through stage `K`. -/
theorem selfRunR_transport_s_cyl_1_aux_reg {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (S T : Tower.TowerData g κc Pr) (Kx k' : ℕ) (hA : S.AgreesUpTo T Kx)
    (hmo : StrictMonoOn S.pl.t {i | i ≤ Kx}) (h00 : 0 ≤ S.pl.t 0)
    (hk : k' + 1 ≤ Kx) (t₁ : ℝ) (ht₁ : t₁ ≤ S.pl.t Kx) (h : S.RunRegular k' t₁) :
      T.RunRegular k' t₁ := by
  obtain ⟨-, hpt, -, -, -, -⟩ := Tower.glue_pins S.pl T.pl Kx hA.pl hmo h00
  have ht : ∀ i, i ≤ Kx → T.pl.t i = S.pl.t i := fun i hi ↦ (hA.pl.times i hi).1
  have htIn : ∀ m, m ≤ Kx + 1 → T.pl.tIn m = S.pl.tIn m := fun m hm ↦ by
    unfold Tower.TowerData.tIn; exact ht (m - 1) (by omega)
  have huL : ∀ m, m ≤ Kx → ∀ u, u ≤ S.pl.t Kx → T.pl.uL m u = S.pl.uL m u :=
    fun m hm u hu ↦ (hA.pl.fields m hm u hu).2.2.1
  have hθL : ∀ m, m ≤ Kx → ∀ u, u ≤ S.pl.t Kx → T.pl.θL m u = S.pl.θL m u :=
    fun m hm u hu ↦ (hA.pl.fields m hm u hu).1
  have homL : ∀ m, m ≤ Kx → ∀ u, u ≤ S.pl.t Kx → T.pl.omL m u = S.pl.omL m u :=
    fun m hm u hu ↦ (hA.pl.fields m hm u hu).2.1
  have hX : ∀ m, m ≤ Kx → ∀ u, u ≤ S.pl.t Kx → T.pl.X m u = S.pl.X m u :=
    fun m hm u hu ↦ (hA.pl.fields m hm u hu).2.2.2
  have huLr := h.uL; have homLr := h.omL; have hthLr := h.thL; have hvSt := h.vSt; have homSt :=
    h.omSt; have hgam := h.gamBar
  have hsite := h.site; have hsiteOK := h.siteOK; have hnodes := h.nodes; have hnodesOK :=
    h.nodesOK; have hxi := h.xi
  have htIn0 := h.tIn_nonneg; have htInm := h.tIn_mono; have htnext := h.t_next; have hadm :=
    h.adm; have hadmSt := h.admSt
  have hX2 := h.X2
  have hsetU : ∀ m, m ≤ k' + 1 →
      {z : ℝ × R2 | z.1 ∈ Icc (T.pl.tIn m) t₁ ∧ z.2 ∈ Layer.halfPlaneN g (T.xc z.1)} =
      {z : ℝ × R2 | z.1 ∈ Icc (S.pl.tIn m) t₁ ∧ z.2 ∈ Layer.halfPlaneN g (S.xc z.1)} := by
    intro m hm; ext z; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; rw [htIn m (by omega)] at h1; exact ⟨h1,
          by rwa [hA.site z.1 (h1.2.trans ht₁)] at h2⟩
    · rintro ⟨h1, h2⟩; refine ⟨by rwa [htIn m (by omega)], ?_⟩; rwa [hA.site z.1 (h1.2.trans ht₁)]
  refine
    { uL := fun m hm ↦ ?_
      omL := fun m hm ↦ ?_
      thL := fun m hm ↦ ?_
      vSt := ?_
      omSt := ?_
      gamBar := by rw [hA.gamBar]; exact hgam
      site := hsite.congr fun u hu ↦ hA.site u (hu.2.trans ht₁)
      siteOK := fun u hu ↦ by rw [hA.site u (hu.2.trans ht₁)]; exact hsiteOK u hu
      nodes := fun m hm ↦ ?_
      nodesOK := fun m hm u hu ↦ ?_
      xi := fun m hm1 hm ↦ ?_
      tIn_nonneg := fun i hi ↦ by rw [htIn i (by omega)]; exact htIn0 i hi
      tIn_mono := fun i j hij hj ↦ by
        rw [htIn i (by omega), htIn j (by omega)]; exact htInm i j hij hj
      t_next := by rw [ht k' (by omega), ht (k' + 1) hk]; exact htnext
      adm := fun m hm t ht' ↦ ?_
      admSt := fun t ht' ↦ ?_
      X2 := fun m hm1 hm ↦ ?_ }
  · rw [hsetU m hm]
    exact (huLr m hm).congr fun z hz ↦ by
      simp only [Set.mem_ofPred_eq] at hz; rw [huL m (by omega) z.1 (hz.1.2.trans ht₁)]
  · rw [htIn m (by omega)]
    exact (homLr m hm).congr fun z hz ↦ by
      rw [homL m (by omega) z.1 ((mem_prod.mp hz).1.2.trans ht₁)]
  · rw [htIn m (by omega)]
    exact (hthLr m hm).congr fun z hz ↦ by
      rw [hθL m (by omega) z.1 ((mem_prod.mp hz).1.2.trans ht₁)]
  · exact hvSt.congr fun z hz ↦ by
     simp only [Set.mem_ofPred_eq] at hz; rw [(hA.steer z.1 (hz.1.2.trans ht₁)).1]
  · exact homSt.congr fun z hz ↦ by rw [(hA.steer z.1 ((mem_prod.mp hz).1.2.trans ht₁)).2]
  · rw [htIn m (by omega)]
    exact (hnodes m hm).congr fun u hu ↦ hA.nodes m (by omega) u (hu.2.trans ht₁)
  · rw [htIn m (by omega)] at hu
    rw [hA.nodes m (by omega) u (hu.2.trans ht₁)]
    exact hnodesOK m hm u hu
  · rw [htIn m (by omega)]
    exact (hxi m hm1 hm).congr fun u hu ↦ (hpt m (by omega) u (hu.2.trans ht₁)).2.1
  · rw [htIn m (by omega)] at ht'
    have e : (fun y ↦ T.pl.omL m t (y - T.xc t)) = fun y ↦ S.pl.omL m t (y - S.xc t) := by
      funext y; rw [homL m (by omega) t (ht'.2.trans ht₁), hA.site t (ht'.2.trans ht₁)]
    rw [e]; exact hadm m hm t ht'
  · rw [(hA.steer t (ht'.2.trans ht₁)).2]; exact hadmSt t ht'
  · have hset : {z : ℝ × R2 | z.1 ∈ Icc (T.pl.tIn m) t₁} =
        {z : ℝ × R2 | z.1 ∈ Icc (S.pl.tIn m) t₁} := by
      ext z; simp only [Set.mem_ofPred_eq, htIn m (by omega)]
    rw [hset]
    exact (hX2 m hm1 hm).congr fun z hz ↦ by
      simp only [Set.mem_ofPred_eq] at hz; rw [hX m (by omega) z.1 (hz.2.trans ht₁)]

/-- Node kinematics up to `t₁` carry over to a tower that agrees up to stage `Kx`, when `t₁` is
before the end of the agreement or the endpoint derivatives of the new tower are given. -/
private theorem nodeKinematics_of_agreesUpTo {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (S T : Tower.TowerData g κc Pr) (Kx k' : ℕ) (hA : S.AgreesUpTo T Kx)
    (hmo : StrictMonoOn S.pl.t {i | i ≤ Kx}) (h00 : 0 ≤ S.pl.t 0)
    (hman : ∀ m, 1 ≤ m → m ≤ Kx → S.pl.manStart m ≤ S.pl.t m)
    (hk : k' + 1 ≤ Kx) (t₁ : ℝ) (ht₁K : t₁ ≤ S.pl.t Kx) (h : S.NodeKinematics k' t₁)
    (hend : t₁ < S.pl.t Kx ∨
      HasDerivWithinAt T.xc (∑ m ∈ Finset.range (k' + 2), if T.pl.tIn m ≤
        t₁ then T.cwt m t₁ • T.pl.uL m t₁ 0 else 0) (Ici 0) t₁ ∧
        ∀ j, j ≤ k' + 1 → T.pl.tIn j < t₁ →
        HasDerivWithinAt (T.node j) (T.Vlt j t₁ (T.nodeRel j t₁)) (Ici 0) t₁) :
    T.NodeKinematics k' t₁ := by
  obtain ⟨-, -, -, -, -, hch⟩ := Tower.glue_pins S.pl T.pl Kx hA.pl hmo h00
  have htleK : ∀ i, i ≤ Kx → S.pl.t i ≤ S.pl.t Kx :=
    fun i hi ↦ hmo.monotoneOn (by simpa using hi) (by simp) hi
  have hcwt : ∀ m, m ≤ Kx → ∀ u, T.cwt m u = S.cwt m u := by
    intro m hm u
    unfold Tower.TowerData.cwt Tower.TowerData.chiK
    by_cases hm0 : m = 0
    · simp [hm0]
    · simp only [hm0, ite_false]
      have hsl := ((hch (m - 1) (by omega)).2 (by grind)).2.2 u
      rw [hsl]
  have ht : ∀ i, i ≤ Kx → T.pl.t i = S.pl.t i := fun i hi ↦ (hA.pl.times i hi).1
  have htIn : ∀ m, m ≤ Kx + 1 → T.pl.tIn m = S.pl.tIn m := fun m hm ↦ by
    unfold Tower.TowerData.tIn; exact ht (m - 1) (by omega)
  have huL : ∀ m, m ≤ Kx → ∀ u, u ≤ S.pl.t Kx → T.pl.uL m u = S.pl.uL m u :=
    fun m hm u hu ↦ (hA.pl.fields m hm u hu).2.2.1
  have hVlt : ∀ j, j ≤ Kx → ∀ u, u ≤ S.pl.t Kx → T.Vlt j u = S.Vlt j u := by
    intro j hj u hu
    funext x
    unfold Tower.TowerData.Vlt Tower.TowerData.vStS
    rw [hA.site u hu, (hA.steer u hu).1]
    congr 1
    exact Finset.sum_congr rfl (fun i hi ↦ by
      rw [huL i ((Finset.mem_range.mp hi).le.trans hj) u hu])
  have hxcDot : ∀ u, u ≤ S.pl.t Kx → T.xcDot u = S.xcDot u :=
    (selfRunR_transport_s_cyl_1_aux_dict (fun _ ↦ (0 : ℝ)) S T Kx hA hmo h00).1
  obtain ⟨hcen, hnod, hins, hccont, hncont, hnC1, hcenAt, hnodAt⟩ := h
  have hsumEq : ∀ t', t' ≤ t₁ →
      (∑ m ∈ Finset.range (k' + 2), if T.pl.tIn m ≤ t' then T.cwt m t' • T.pl.uL m t' 0 else 0) =
      ∑ m ∈ Finset.range (k' + 2), if S.pl.tIn m ≤
        t' then S.cwt m t' • S.pl.uL m t' 0 else 0 := fun t' ht' ↦
    Finset.sum_congr rfl (fun m hm ↦ by grind)
  have hnodeVal : ∀ j, j ≤ k' + 1 → ∀ t', t' ≤ t₁ → T.Vlt j t' (T.nodeRel j t') =
      S.Vlt j t' (S.nodeRel j t') := by
    intro j hj t' ht'
    unfold Tower.TowerData.nodeRel
    rw [hVlt j (by omega) t' (ht'.trans ht₁K), hA.nodes j (by omega) t' (ht'.trans ht₁K),
        hA.site t' (ht'.trans ht₁K)]
  have hevT : t₁ < S.pl.t Kx → ∀ᶠ u in 𝓝 t₁, u ≤ S.pl.t Kx := fun hlt ↦ by
    filter_upwards [Iio_mem_nhds hlt] with u hu using le_of_lt hu
  refine ⟨fun t' ht' ↦ ?_, fun j hj t' ht' h0t' ↦ ?_, fun j hj1 hj2 hjin ↦ ?_, ?_, fun j hj ↦
      ?_, fun j hj ↦ ?_, ?_, fun j hj hjlt ↦ ?_⟩
  · rw [hsumEq t' ht'.2]
    exact (hcen t' ht').congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun v hv ↦
        hA.site v (hv.2.trans ht₁K))
      (hA.site t' (ht'.2.trans ht₁K))
  · rw [htIn j (by omega)] at ht' ⊢
    rw [hnodeVal j hj t' ht'.2]
    exact (hnod j hj t' ht' h0t').congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun v hv ↦
        hA.nodes j (by omega) v (hv.2.trans ht₁K))
      (hA.nodes j (by omega) t' (ht'.2.trans ht₁K))
  · rw [htIn j (by omega)] at hjin ⊢
    rw [hA.nodes j (by omega) _ (hjin.trans ht₁K), hA.site _ (hjin.trans ht₁K)]
    exact hins j hj1 hj2 hjin
  · exact hccont.congr fun u hu ↦ hxcDot u (hu.2.trans ht₁K)
  · rw [htIn j (by omega)]
    exact (hncont j hj).congr fun u hu ↦ hnodeVal j hj u hu.2
  · rw [htIn j (by omega)]
    exact (hnC1 j hj).congr fun u hu ↦ hA.nodes j (by omega) u (hu.2.trans ht₁K)
  · rcases hend with hlt | ⟨hcenT, -⟩
    · rw [hsumEq t₁ le_rfl]
      exact hcenAt.congr_of_eventuallyEq
          (mem_nhdsWithin_of_mem_nhds ((hevT hlt).mono fun v hv ↦ hA.site v hv)) (hA.site t₁ ht₁K)
    · exact hcenT
  · rcases hend with hlt | ⟨-, hnodT⟩
    · rw [htIn j (by omega)] at hjlt
      rw [hnodeVal j hj t₁ le_rfl]
      exact (hnodAt j hj hjlt).congr_of_eventuallyEq
          (mem_nhdsWithin_of_mem_nhds ((hevT hlt).mono fun v hv ↦ hA.nodes j (by omega) v hv))
        (hA.nodes j (by omega) t₁ ht₁K)
    · exact hnodT j hj hjlt

/-- A stage run of `S` from stage `k` passes to a tower `T` that agrees with `S` through `k + 1`,
provided `T`'s steering angle, centre and nodes are differentiable at `t_{k+1}`. -/
theorem selfRunR_transport_s_cyl_1_aux_run {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (pde : PDEIface g κc Pr)
    (hloc : pde.IsLocal) (K : (R2 → ℝ) → R2 → R2) (S T : Tower.TowerData g κc Pr) (k : ℕ)
    (hA : S.AgreesUpTo T (k + 1))
    (hmo : StrictMonoOn S.pl.t {i | i ≤ k + 1}) (h0 : 0 ≤ S.pl.t 0)
    (hman : ∀ m, 1 ≤ m → m ≤ k + 1 → S.pl.manStart m ≤ S.pl.t m)
    (c : Tower.ControlMember Tower.flatScheme) (β Λ aP : ℝ)
    (h : S.IsStageRun pde K S k c β Λ aP) (hdiff : DifferentiableAt ℝ T.pl.ψ (S.pl.t (k + 1)))
    (hxcT : DifferentiableWithinAt ℝ T.xc (Ici 0) (S.pl.t (k + 1)))
    (hndT : ∀ j, j ≤ k + 1 → T.pl.tIn j < S.pl.t (k + 1) →
      DifferentiableWithinAt ℝ (T.node j) (Ici 0) (S.pl.t (k + 1))) :
    T.IsStageRun pde K T k c β Λ aP := by
  obtain ⟨hψd, hpt, -, -, hSt, hch⟩ := Tower.glue_pins S.pl T.pl (k + 1) hA.pl hmo h0
  obtain ⟨hsc, hss, -, _⟩ :=
    BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S.pl T.pl (k + 1) hA.pl hmo
  have htle : ∀ i, i ≤ k + 1 → S.pl.t i ≤ S.pl.t (k + 1) := fun i hi ↦
    hmo.monotoneOn (by simpa using hi) (by simp) hi
  have ht : ∀ i, i ≤ k + 1 → T.pl.t i = S.pl.t i := fun i hi ↦ (hA.pl.times i hi).1
  have hms : T.pl.manStart (k + 1) = S.pl.manStart (k + 1) := (hA.pl.times (k + 1) le_rfl).2
  have hP : ∀ i, i ≤ k + 1 → T.pl.P i = S.pl.P i := fun i hi ↦ (hA.pl.params i hi).1
  have htIn : ∀ m, m ≤ k + 2 → T.pl.tIn m = S.pl.tIn m := fun m hm ↦ by
    unfold Tower.TowerData.tIn; exact ht (m - 1) (by omega)
  have htInle : ∀ m, m ≤ k + 2 → S.pl.tIn m ≤ S.pl.t (k + 1) := fun m hm ↦ by
    unfold Tower.TowerData.tIn; exact htle (m - 1) (by omega)
  have hψ0 : T.pl.psi0 (k + 1) = S.pl.psi0 (k + 1) := (hsc (k + 1) le_rfl).2.2.2.2.2.2.2.2
  have hmsS : S.pl.manStart (k + 1) < S.pl.t (k + 1) := h.tD_gt.2
  have hmsle : S.pl.manStart (k + 1) ≤ S.pl.t (k + 1) := hmsS.le
  have htk : S.pl.t k ≤ S.pl.t (k + 1) := htle k (by omega)
  obtain ⟨hchC, hslow⟩ := hch k le_rfl
  obtain ⟨hvarpi, hofSlow, hslow'⟩ := hslow hmsle
  have hψ : ∀ t', t' ≤ S.pl.t (k + 1) → T.pl.ψ t' = S.pl.ψ t' := fun t' ht' ↦ (hψd t' ht').1
  have hcwt : ∀ m, m ≤ k + 1 → ∀ u, T.cwt m u = S.cwt m u := by
    intro m hm u
    unfold Tower.TowerData.cwt Tower.TowerData.chiK
    by_cases hm0 : m = 0
    · simp [hm0]
    · simp only [hm0, ite_false]
      have hsl := ((hch (m - 1) (by omega)).2 (by grind)).2.2 u
      rw [hsl]
  have hVltA : ∀ j, j ≤ k + 1 → ∀ u, u ≤ S.pl.t (k + 1) → T.Vlt j u = S.Vlt j u := by
    intro j hj u hu
    funext x
    unfold Tower.TowerData.Vlt Tower.TowerData.vStS
    rw [hA.site u hu, (hA.steer u hu).1]
    congr 1
    exact Finset.sum_congr rfl (fun i hi ↦ by
      rw [(hA.pl.fields i ((Finset.mem_range.mp hi).le.trans hj) u hu).2.2.1])
  have hStR : ∀ t', t' ≤ S.pl.t (k + 1) → T.StrueR k t' = S.StrueR k t' := by
    intro t' ht'
    by_cases hk0 : k = 0
    · subst hk0
      change T.pl.Strue 0 t' = S.pl.Strue 0 t'
      exact hSt 0 (by omega) t' ht'
    · unfold Tower.TowerData.StrueR
      simp only [ite_eq_right hk0]
      unfold Tower.TowerData.nodeRel
      rw [(hpt k (by omega) t' ht').1, hVltA k (by omega) t' ht', (hψd t' ht').2,
          hA.nodes k (by omega) t' ht', hA.site t' ht']
  have hPhi : ∀ m, m ≤ k + 1 → ∀ s, s ≤ S.pl.t (k + 1) → ∀ t', t' ≤ S.pl.t (k + 1) →
      T.pl.Phi m t' s = S.pl.Phi m t' s := fun m hm s hs t' ht' ↦ (hA.pl.kin m hm s hs t' ht').1
  have hRhat : ∀ m, m ≤ k + 1 → ∀ s, s ≤ S.pl.t (k + 1) → ∀ t', t' ≤ S.pl.t (k + 1) →
      T.pl.Rhat m t' s = S.pl.Rhat m t' s := fun m hm s hs t' ht' ↦ (hA.pl.kin m hm s hs t' ht').2
  refine
    { agrees := ⟨⟨rfl, fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl, rfl,
        fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩, rfl, fun _ _ ↦
          ⟨rfl, rfl⟩, fun _ _ ↦ rfl, rfl,
        fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, rfl⟩
      tD_gt := by rw [ht k (by omega), hms, ht (k + 1) le_rfl]; exact h.tD_gt
      beta := by rw [hP (k + 1) le_rfl]; exact h.beta
      dsel := by rw [(hA.pl.params k (by omega)).2 (by omega)]; exact h.dsel
      sched := ?_
      aman := ?_
      lam := ?_
      window_law := ?_
      slope_in := ?_
      slope_first := ?_
      slope_out := ?_
      manoeuvre := ?_
      smooth := ?_
      smooth_ends := ?_
      kin_cont := ?_
      steering := ?_
      kin_realised := ?_
      nodeKin := ?_
      usesK := ?_ }
  · rw [hP (k + 1) le_rfl, (hss (k + 1) (by omega)).1]
    exact h.sched
  · have hfa : T.pl.frakAman k = S.pl.frakAman k := by
      unfold Tower.TowerData.frakAman
      rw [hms, (hpt k (by omega) _ hmsle).2.2.2.2.2.2.1]
    rw [hfa]
    exact h.aman
  · rw [hP (k + 1) le_rfl]
    exact h.lam
  · rw [ht k (by omega), hms]
    intro t' ht'
    have ht'le : t' ≤ S.pl.t (k + 1) := ht'.2.trans hmsle
    rw [hStR t' ht'le]
    exact (h.window_law t' ht').congr (fun u hu ↦ hψ u (hu.2.trans hmsle)) (hψ t' ht'le)
  · rw [ht k (by omega), hchC _ htk, hψ0]
    exact h.slope_in
  · intro hk t' ht'
    rw [ht k (by omega), hms] at ht'
    rw [hchC t' (ht'.2.le.trans hmsle), hψ0]
    exact h.slope_first hk t' ht'
  · rw [hms, hchC _ hmsle, hψ0]
    exact h.slope_out
  · obtain ⟨ψref, href0, hrefd, hexc⟩ := h.manoeuvre
    obtain ⟨sv, σv, hsv, h1, h2, h3, h4, h5⟩ := hexc
    have hSD : S.pl.slow k (S.pl.t (k + 1)) =
        S.pl.varpiS k * (S.pl.t (k + 1) - S.pl.manStart (k + 1)) := by
      rfl
    have hϖ : 0 < S.pl.varpiS k := by
      have hpos : 0 < S.pl.slow k (S.pl.t (k + 1)) := by rw [h5]; linarith [c.pos]
      rw [hSD] at hpos
      exact pos_of_mul_pos_left hpos (by linarith)
    have hof_le : ∀ s, s ≤ S.pl.slow k (S.pl.t (k + 1)) → S.pl.ofSlow k s ≤ S.pl.t (k + 1) := by
      intro s hs
      unfold Tower.TowerData.ofSlow
      rw [hSD] at hs
      have : s / S.pl.varpiS k ≤ S.pl.t (k + 1) - S.pl.manStart (k + 1) := by
        rw [div_le_iff₀ hϖ]; linarith
      linarith
    have hslow_of : ∀ s, S.pl.slow k (S.pl.ofSlow k s) = s := by
      intro s
      have e : S.pl.slow k (S.pl.ofSlow k s) =
          S.pl.varpiS k * (S.pl.ofSlow k s - S.pl.manStart (k + 1)) := by
        rfl
      rw [e]
      unfold Tower.TowerData.ofSlow
      have hne := hϖ.ne'
      field_simp
      ring
    have hC : ∀ s, s ≤ S.pl.slow k (S.pl.t (k + 1)) → T.pl.childC k (T.pl.ofSlow k s) =
        S.pl.childC k (S.pl.ofSlow k s) := by
      grind
    have hSDv : sv ≤ S.pl.slow k (S.pl.t (k + 1)) := by rw [h5]; linarith [c.pos]
    have hfrc : ∀ s, s ≤ S.pl.slow k (S.pl.t (k + 1)) →
        ReducedSystem.flatRealizedControl (S.pl.psi0 (k + 1)) σv c.D sv (fun s ↦
          T.pl.childC k (T.pl.ofSlow k s)) s =
          ReducedSystem.flatRealizedControl (S.pl.psi0 (k + 1)) σv c.D sv (fun s ↦
            S.pl.childC k (S.pl.ofSlow k s)) s := by
      intro s hs; simp only [ReducedSystem.flatRealizedControl, hC s hs]
    refine ⟨fun t' ↦ if t' ≤ S.pl.t (k + 1) then ψref t' else
      T.pl.ψ t' - S.pl.psi0 (k + 1) * ReducedSystem.flatRealizedControl
          (S.pl.psi0 (k + 1)) σv c.D sv
        (fun s ↦ T.pl.childC k (T.pl.ofSlow k s)) (S.pl.slow k t'), ?_, ?_, ?_⟩
    · rw [hms]; simp only [ite_eq_left hmsle]; rw [hψ _ hmsle]; exact href0
    · rw [hms, ht (k + 1) le_rfl]
      intro t' ht'
      rw [hStR t' ht'.2]
      refine (hrefd t' ht').congr (fun u hu ↦ ?_) ?_
      · simp only [ite_eq_left hu.2]
      · simp only [ite_eq_left ht'.2]
    · rw [hψ0, ht (k + 1) le_rfl, hslow']
      refine ⟨sv, σv, hsv, fun s hs ↦ ?_, ?_, ?_, fun s hs ↦ ?_, h5⟩
      · beta_reduce; rw [hC s (hs.2.le.trans hSDv)]; exact h1 s hs
      · beta_reduce; rw [hC sv hSDv]; exact h2
      · refine h3.congr (fun s hs ↦ ?_) ?_
        · change overTilt _ _ (T.pl.childC k (T.pl.ofSlow k s)) = _; rw [hC s (le_trans hs hSDv)]
        · change overTilt _ _ (T.pl.childC k (T.pl.ofSlow k sv)) = _; rw [hC sv hSDv]
      · change T.pl.ψ (T.pl.ofSlow k s) -
            (if T.pl.ofSlow k s ≤ S.pl.t (k + 1) then ψref (T.pl.ofSlow k s) else
            T.pl.ψ (T.pl.ofSlow k s) - S.pl.psi0 (k + 1) * ReducedSystem.flatRealizedControl
                (S.pl.psi0 (k + 1)) σv c.D sv
              (fun s ↦ T.pl.childC k (T.pl.ofSlow k s)) (S.pl.slow k (T.pl.ofSlow k s))) = _
        by_cases hsl : s ≤ S.pl.slow k (S.pl.t (k + 1))
        · rw [ite_eq_left (by rw [hofSlow]; exact hof_le s hsl), hofSlow,
              hψ _ (hof_le s hsl), hfrc s hsl]
          exact h4 s hs
        · have hgt : ¬ T.pl.ofSlow k s ≤ S.pl.t (k + 1) := by
            intro hle
            apply hsl
            rw [hofSlow] at hle
            unfold Tower.TowerData.ofSlow at hle
            rw [hSD]
            have h' : s / S.pl.varpiS k ≤ S.pl.t (k + 1) - S.pl.manStart (k + 1) := by linarith
            rw [div_le_iff₀ hϖ] at h'
            linarith
          rw [ite_eq_right hgt, hofSlow, hslow_of]
          ring
  · rw [ht (k + 1) le_rfl]
    exact h.smooth.congr (fun u hu ↦ hψ u hu.2)
  · refine ⟨?_, by rw [ht (k + 1) le_rfl]; exact hdiff, ?_⟩
    · rw [ht k (by omega)]
      refine h.smooth_ends.1.congr_of_eventuallyEq ?_
      have hlt : S.pl.t k < S.pl.t (k + 1) := h.tD_gt.1.trans hmsS
      filter_upwards [Iio_mem_nhds hlt] with u hu
      exact hψ u (le_of_lt hu)
    · rw [ht k (by omega), (hψd _ htk).2, hStR _ htk]
      exact h.smooth_ends.2.2
  · intro m hm1 hm2
    obtain ⟨hc1, hc2, hc3⟩ := h.kin_cont m hm1 hm2
    rw [htIn m (by omega), ht (k + 1) le_rfl]
    have hinle := htInle m (by omega)
    refine ⟨hc1.congr (fun p hp ↦ ?_), hc2.congr (fun p hp ↦ ?_), fun s hs t' ht' ↦ ?_⟩
    · obtain ⟨hp1, hp2⟩ := Set.mem_prod.1 hp
      exact hPhi m hm2 _ hp2.2 _ hp1.2
    · obtain ⟨hp1, hp2⟩ := Set.mem_prod.1 hp
      exact hRhat m hm2 _ hp2.2 _ hp1.2
    · obtain ⟨u1, u2, u3, u4⟩ := hc3 s hs t' ht'
      rw [hPhi m hm2 _ hinle _ hs.2, hPhi m hm2 _ hs.2 _ ht'.2, hPhi m hm2 _ hinle _ ht'.2,
        hRhat m hm2 _ hinle _ hs.2, hRhat m hm2 _ hs.2 _ ht'.2, hRhat m hm2 _ hinle _ ht'.2]
      exact ⟨u1, u2, u3, u4⟩
  · rw [ht (k + 1) le_rfl]
    exact hloc.steering S T (k + 1) hA htle _ le_rfl h.steering
  · intro m hm1 hm2
    rw [ht (k + 1) le_rfl]
    exact hloc.realised S T (k + 1) hA htle m hm2 _ le_rfl (h.kin_realised m hm1 hm2)
  · obtain ⟨hcen, hnod, hins, hccont, hncont, hnC1, hcenAt, hnodAt⟩ := h.nodeKin
    have hVlt : ∀ j, j ≤ k + 1 → ∀ u, u ≤ S.pl.t (k + 1) → T.Vlt j u = S.Vlt j u := by omega
    rw [ht (k + 1) le_rfl]
    obtain ⟨hdotD, -, -, -, -, -, -⟩ :=
      selfRunR_transport_s_cyl_1_aux_dict (fun _ ↦ (0 : ℝ)) S T (k + 1) hA hmo h0
    refine ⟨fun t' ht' ↦ ?_, fun j hj t' ht' h0t' ↦ ?_, fun j hj1 hj2 hjin ↦ ?_, ?_, fun j hj ↦
        ?_, fun j hj ↦ ?_, ?_,
      fun j hj hjlt ↦ ?_⟩
    rotate_left 3
    · exact hccont.congr fun u hu ↦ hdotD u hu.2
    · rw [htIn j (by omega)]
      refine (hncont j hj).congr fun u hu ↦ ?_
      change T.Vlt j u (T.nodeRel j u) = S.Vlt j u (S.nodeRel j u)
      unfold Tower.TowerData.nodeRel
      rw [hVlt j hj u hu.2, hA.nodes j (by omega) u hu.2, hA.site u hu.2]
    · rw [htIn j (by omega)]
      exact (hnC1 j hj).congr fun u hu ↦ hA.nodes j (by omega) u hu.2
    · have hval : (∑ m ∈ Finset.range (k + 2), if T.pl.tIn m ≤
          S.pl.t (k + 1) then T.cwt m (S.pl.t (k + 1)) • T.pl.uL m (S.pl.t (k + 1)) 0 else 0) =
          ∑ m ∈ Finset.range (k + 2), if S.pl.tIn m ≤
            S.pl.t (k + 1) then S.cwt m (S.pl.t (k + 1)) • S.pl.uL m (S.pl.t (k + 1)) 0 else 0 :=
        Finset.sum_congr rfl (fun m hm ↦ by
          have hm' := Finset.mem_range.mp hm
          rw [htIn m (by omega), (hA.pl.fields m (by omega) _ le_rfl).2.2.1, hcwt m (by omega)])
      have hsd : nodeVel T.xc (S.pl.t (k + 1)) = nodeVel S.xc (S.pl.t (k + 1)) := hA.site_deriv
      unfold nodeVel at hsd
      have hU : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) (S.pl.t (k + 1)) :=
        (uniqueDiffOn_Ici 0) _ (h0.trans (hmo.monotoneOn (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) (Nat.zero_le _)))
      have hS := hcenAt.derivWithin hU
      rw [hval, ← hS, ← hsd]
      exact hxcT.hasDerivWithinAt
    · rw [htIn j (by omega)] at hjlt
      have hval : T.Vlt j (S.pl.t (k + 1)) (T.nodeRel j (S.pl.t (k + 1))) =
          S.Vlt j (S.pl.t (k + 1)) (S.nodeRel j (S.pl.t (k + 1))) := by
        unfold Tower.TowerData.nodeRel
        rw [hVlt j hj _ le_rfl, hA.nodes j (by omega) _ le_rfl, hA.site _ le_rfl]
      have hsd : nodeVel (T.node j) (S.pl.t (k + 1)) = nodeVel (S.node j) (S.pl.t (k + 1)) :=
        hA.nodes_deriv j (by omega) hjlt
      unfold nodeVel at hsd
      have hU : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) (S.pl.t (k + 1)) :=
        (uniqueDiffOn_Ici 0) _ (h0.trans (hmo.monotoneOn (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) (Nat.zero_le _)))
      have hS := (hnodAt j hj hjlt).derivWithin hU
      rw [hval, ← hS, ← hsd]
      exact (hndT j hj (by rw [htIn j (by omega)]; exact hjlt)).hasDerivWithinAt
    · have hval : (∑ m ∈ Finset.range (k + 2), if T.pl.tIn m ≤
          t' then T.cwt m t' • T.pl.uL m t' 0 else 0) =
          ∑ m ∈ Finset.range (k + 2), if S.pl.tIn m ≤ t' then S.cwt m t' • S.pl.uL m t' 0 else 0 :=
        Finset.sum_congr rfl (fun m hm ↦ by
          have hm' := Finset.mem_range.mp hm
          rw [htIn m (by omega), (hA.pl.fields m (by omega) t' ht'.2).2.2.1, hcwt m (by omega)])
      rw [hval]
      exact (hcen t' ht').congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun v hv ↦ hA.site v hv.2) (hA.site t' ht'.2)
    · rw [htIn j (by omega)] at ht' ⊢
      have hval : T.Vlt j t' (T.nodeRel j t') = S.Vlt j t' (S.nodeRel j t') := by
        unfold Tower.TowerData.nodeRel
        rw [hVlt j hj t' ht'.2, hA.nodes j (by omega) t' ht'.2, hA.site t' ht'.2]
      rw [hval]
      exact (hnod j hj t' ht' h0t').congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun v hv ↦ hA.nodes j (by omega) v hv.2)
          (hA.nodes j (by omega) t' ht'.2)
    · rw [htIn j (by omega)] at hjin ⊢
      rw [hA.nodes j (by omega) _ hjin, hA.site _ hjin]
      exact hins j hj1 hj2 hjin
  · obtain ⟨hU1, hU2⟩ := h.usesK
    rw [ht (k + 1) le_rfl]
    refine ⟨fun m hm t ht hin y hy ↦ ?_, fun t ht y hy ↦ ?_⟩
    · have hf := hA.pl.fields m hm t ht.2
      rw [hA.site t ht.2, hf.2.2.1]
      have hom : (fun y' ↦ T.pl.omL m t (y' - S.xc t)) = fun y' ↦ S.pl.omL m t (y' - S.xc t) := by
        cas
      rw [hom]
      exact hU1 m hm t ht (by rw [← htIn m (by omega)]; exact hin) y hy
    · rw [(hA.steer t ht.2).1, (hA.steer t ht.2).2]
      exact hU2 t ht y hy

/-- A partial run up to `t₁` carries over to a tower that agrees up to stage `Kx`, when `t₁` is
before the end of the agreement or the endpoint derivatives of the new tower are given. -/
theorem isPartialRun_of_agreesUpTo {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (pde : PDEIface g κc Pr) (hloc : pde.IsLocal) (K : (R2 → ℝ) → R2 → R2)
    (S T : Tower.TowerData g κc Pr) (Kx k' : ℕ) (hA : S.AgreesUpTo T Kx)
    (hmo : StrictMonoOn S.pl.t {i | i ≤ Kx}) (h00 : 0 ≤ S.pl.t 0)
    (hman : ∀ m, 1 ≤ m → m ≤ Kx → S.pl.manStart m ≤ S.pl.t m)
    (hk : k' + 1 ≤ Kx) (c : Tower.ControlMember Tower.flatScheme) (β Λ aP t₁ : ℝ)
    (ht₁K : t₁ ≤ S.pl.t Kx)
    (h : S.IsPartialRun pde K S k' c β Λ aP t₁)
    (hend : t₁ < S.pl.t Kx ∨ DifferentiableAt ℝ T.pl.ψ t₁ ∧
      HasDerivWithinAt T.xc (∑ m ∈ Finset.range (k' + 2), if T.pl.tIn m ≤
        t₁ then T.cwt m t₁ • T.pl.uL m t₁ 0 else 0) (Ici 0) t₁ ∧
        ∀ j, j ≤ k' + 1 → T.pl.tIn j < t₁ →
        HasDerivWithinAt (T.node j) (T.Vlt j t₁ (T.nodeRel j t₁)) (Ici 0) t₁) :
    T.IsPartialRun pde K T k' c β Λ aP t₁ := by
  obtain ⟨hψd, hpt, -, -, hSt, hch⟩ := Tower.glue_pins S.pl T.pl Kx hA.pl hmo h00
  obtain ⟨hsc, hss, -, _⟩ :=
    BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S.pl T.pl Kx hA.pl hmo
  have htle : ∀ i, i ≤ Kx → S.pl.t i ≤ S.pl.t Kx :=
    fun i hi ↦ hmo.monotoneOn (by simpa using hi) (by simp) hi
  have ht : ∀ i, i ≤ Kx → T.pl.t i = S.pl.t i := fun i hi ↦ (hA.pl.times i hi).1
  have hmsEq : ∀ i, i ≤ Kx → T.pl.manStart i = S.pl.manStart i := fun i hi ↦ (hA.pl.times i hi).2
  have hP : ∀ i, i ≤ Kx → T.pl.P i = S.pl.P i := fun i hi ↦ (hA.pl.params i hi).1
  have htIn : ∀ m, m ≤ Kx + 1 → T.pl.tIn m = S.pl.tIn m := fun m hm ↦ by
    unfold Tower.TowerData.tIn; exact ht (m - 1) (by omega)
  have hψ : ∀ t', t' ≤ S.pl.t Kx → T.pl.ψ t' = S.pl.ψ t' := fun t' ht' ↦ (hψd t' ht').1
  have hψ0 : T.pl.psi0 (k' + 1) = S.pl.psi0 (k' + 1) := (hsc (k' + 1) (by omega)).2.2.2.2.2.2.2.2
  have hms : T.pl.manStart (k' + 1) = S.pl.manStart (k' + 1) := hmsEq (k' + 1) (by omega)
  obtain ⟨hchC, hslow⟩ := hch k' (by omega)
  obtain ⟨-, hβ, hsteer, htk, htm, hland, hΛ, haP, hsin, hsfirst, hsout, hwl, hsm, hends, hkin,
      hmanv, hste, hreal, hNK, hUK⟩ := h
  have huL : ∀ m, m ≤ Kx → ∀ u, u ≤ S.pl.t Kx → T.pl.uL m u = S.pl.uL m u :=
    fun m hm u hu ↦ (hA.pl.fields m hm u hu).2.2.1
  have hVltA : ∀ j, j ≤ Kx → ∀ u, u ≤ S.pl.t Kx → T.Vlt j u = S.Vlt j u := by
    intro j hj u hu
    funext x
    unfold Tower.TowerData.Vlt Tower.TowerData.vStS
    rw [hA.site u hu, (hA.steer u hu).1]
    congr 1
    exact Finset.sum_congr rfl (fun i hi ↦ by
      rw [huL i ((Finset.mem_range.mp hi).le.trans hj) u hu])
  have hStR : ∀ t', t' ≤ S.pl.t Kx → T.StrueR k' t' = S.StrueR k' t' := by
    intro t' ht'
    by_cases hk0 : k' = 0
    · subst hk0
      change T.pl.Strue 0 t' = S.pl.Strue 0 t'
      exact hSt 0 (by omega) t' ht'
    · unfold Tower.TowerData.StrueR
      simp only [ite_eq_right hk0]
      unfold Tower.TowerData.nodeRel
      rw [(hpt k' (by omega) t' ht').1, hVltA k' (by omega) t' ht', (hψd t' ht').2,
          hA.nodes k' (by omega) t' ht', hA.site t' ht']
  have hPhi : ∀ m, m ≤ Kx → ∀ s, s ≤ S.pl.t Kx → ∀ t', t' ≤ S.pl.t Kx →
      T.pl.Phi m t' s = S.pl.Phi m t' s :=
    fun m hm s hs t' ht' ↦ (hA.pl.kin m hm s hs t' ht').1
  have hRhat : ∀ m, m ≤ Kx → ∀ s, s ≤ S.pl.t Kx → ∀ t', t' ≤ S.pl.t Kx →
      T.pl.Rhat m t' s = S.pl.Rhat m t' s :=
    fun m hm s hs t' ht' ↦ (hA.pl.kin m hm s hs t' ht').2
  refine ⟨⟨⟨rfl, fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl, rfl,
        fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩, rfl, fun _ _ ↦
          ⟨rfl, rfl⟩, fun _ _ ↦ rfl, rfl,
        fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP (k' + 1) (by omega)]; exact hβ
  · rw [hP (k' + 1) (by omega), (hss (k' + 1) (by omega)).1]; exact hsteer
  · rw [ht k' (by omega)]; exact htk
  · rw [ht k' (by omega), hms]; exact htm
  · intro hlt
    rw [ht (k' + 1) (by omega)] at hlt
    have hL := hland hlt
    unfold Tower.TowerData.landingFn at hL ⊢
    by_cases hD : Tower.flatScheme.u0 ≤ c.D ∧ c.D ≤ Tower.flatScheme.Dhi
    · rw [dite_eq_left hD] at hL ⊢
      simp only at hL ⊢
      rw [ht (k' + 1) (by omega), (hpt (k' + 1) (by omega) _ (htle (k' + 1) (by omega))).2.2.2.1]
      exact hL
    · rw [dite_eq_right hD]
  · rw [hP (k' + 1) (by omega)]; exact hΛ
  · rw [hP (k' + 1) (by omega)]; exact haP
  · rw [ht k' (by omega), hchC _ (htle k' (by omega)), hψ0]; exact hsin
  · intro hk1 t' ht' hlt
    rw [ht k' (by omega)] at ht'
    rw [hms] at hlt
    rw [hchC t' (ht'.2.trans ht₁K), hψ0]
    exact hsfirst hk1 t' ht' hlt
  · intro hle
    rw [hms] at hle ⊢
    rw [hchC _ (hle.trans ht₁K), hψ0]
    exact hsout hle
  · rw [ht k' (by omega), hms]
    intro t' ht'
    have ht'le : t' ≤ S.pl.t Kx := (ht'.2.trans (min_le_left _ _)).trans ht₁K
    rw [hStR t' ht'le]
    exact (hwl t' ht').congr (fun u hu ↦
        hψ u ((hu.2.trans (min_le_left _ _)).trans ht₁K)) (hψ t' ht'le)
  · exact hsm.congr fun u hu ↦ hψ u (hu.2.trans ht₁K)
  · obtain ⟨hd1, hd2, hd3⟩ := hends
    have hev : ∀ s, s < S.pl.t Kx → T.pl.ψ =ᶠ[𝓝 s] S.pl.ψ := fun s hs ↦ by
      filter_upwards [Iio_mem_nhds hs] with u hu; exact hψ u (le_of_lt hu)
    have htk' : S.pl.t k' < S.pl.t Kx :=
      hmo (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; exact le_rfl) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [ht k' (by omega)]; exact hd1.congr_of_eventuallyEq (hev _ htk')
    · exact hend.elim (fun hlt ↦ hd2.congr_of_eventuallyEq (hev _ hlt)) And.left
    · rw [ht k' (by omega), (hev _ htk').deriv_eq, hStR _ htk'.le]; exact hd3
  · intro m hm1 hm2
    obtain ⟨hc1, hc2, hc3⟩ := hkin m hm1 hm2
    rw [htIn m (by omega)]
    have hinle : S.pl.tIn m ≤ S.pl.t Kx := by
      unfold Tower.TowerData.tIn; exact htle (m - 1) (by omega)
    refine ⟨hc1.congr (fun p hp ↦ ?_), hc2.congr (fun p hp ↦ ?_), fun s hs t' ht' ↦ ?_⟩
    · obtain ⟨hp1, hp2⟩ := Set.mem_prod.1 hp
      exact hPhi m (by omega) _ (hp2.2.trans ht₁K) _ (hp1.2.trans ht₁K)
    · obtain ⟨hp1, hp2⟩ := Set.mem_prod.1 hp
      exact hRhat m (by omega) _ (hp2.2.trans ht₁K) _ (hp1.2.trans ht₁K)
    · obtain ⟨u1, u2, u3, u4⟩ := hc3 s hs t' ht'
      rw [hPhi m (by omega) _ hinle _ (hs.2.trans ht₁K),
          hPhi m (by omega) _ (hs.2.trans ht₁K) _ (ht'.2.trans ht₁K),
        hPhi m (by omega) _ hinle _ (ht'.2.trans ht₁K),
        hRhat m (by omega) _ hinle _ (hs.2.trans ht₁K),
          hRhat m (by omega) _ (hs.2.trans ht₁K) _ (ht'.2.trans ht₁K),
        hRhat m (by omega) _ hinle _ (ht'.2.trans ht₁K)]
      exact ⟨u1, u2, u3, u4⟩
  · intro hle
    rw [hms] at hle
    obtain ⟨ψref, pe, C, SD, href0, hrefd, hexc, hrel⟩ := hmanv hle
    obtain ⟨_, _, hslow'⟩ := hslow (hle.trans ht₁K)
    refine ⟨ψref, pe, C, SD, ?_, ?_, ?_, fun t' ht' ↦ ?_⟩
    · rw [hms, hψ _ (hle.trans ht₁K)]; exact href0
    · rw [hms]; intro t' ht'; rw [hStR t' (ht'.2.trans ht₁K)]; exact hrefd t' ht'
    · rw [hψ0]; exact hexc
    · rw [hms] at ht'
      obtain ⟨h1, h2⟩ := hrel t' ht'
      rw [hslow', hchC t' (ht'.2.trans ht₁K), hψ t' (ht'.2.trans ht₁K)]
      exact ⟨h1, h2⟩
  · exact hloc.steering S T Kx hA htle _ ht₁K hste
  · intro m hm1 hm2; exact hloc.realised S T Kx hA htle m (by omega) _ ht₁K (hreal m hm1 hm2)
  · exact nodeKinematics_of_agreesUpTo S T Kx k' hA hmo h00 hman (by omega) t₁ ht₁K hNK
        (hend.imp_right And.right)
  · obtain ⟨hU1, hU2⟩ := hUK
    refine ⟨fun m hm t ht' hin y hy ↦ ?_, fun t ht' y hy ↦ ?_⟩
    · rw [htIn m (by omega)] at hin
      rw [hA.site t (ht'.2.trans ht₁K), huL m (by omega) t (ht'.2.trans ht₁K),
          (hA.pl.fields m (by omega) t (ht'.2.trans ht₁K)).2.1]
      exact hU1 m hm t ht' hin y hy
    · rw [(hA.steer t (ht'.2.trans ht₁K)).1, (hA.steer t (ht'.2.trans ht₁K)).2]
      exact hU2 t ht' y hy

/-- A regular partial self run of stage `k` passes from `S` to a tower `T` that agrees with `S`
through stage `k + 1`. -/
theorem selfRunR_transport {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (pde : PDEIface g κc Pr)
    (hloc : pde.IsLocal)
    (K : (R2 → ℝ) → R2 → R2) (S T : Tower.TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (hag : S.AgreesUpTo T (k + 1))
    (hmono : StrictMonoOn S.pl.t {i | i ≤ k + 1}) (h0 : 0 ≤ S.pl.t 0)
    (hman : ∀ m, 1 ≤ m → m ≤ k + 1 → S.pl.manStart m ≤ S.pl.t m)
    (hself : ∃ (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ), S.pl.t k ≤ t₁ ∧
      t₁ < S.pl.t (k + 1) ∧
        S.IsPartialRun pde K S (k - 1) c (S.pl.P k).β (S.pl.P k).Λ (S.pl.P k).aPrev t₁ ∧
        S.RunRegular (k - 1) t₁) :
    ∃ (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ), T.pl.t k ≤ t₁ ∧
      T.IsPartialRun pde K T (k - 1) c (T.pl.P k).β (T.pl.P k).Λ (T.pl.P k).aPrev t₁ ∧
      T.RunRegular (k - 1) t₁ := by
  obtain ⟨c, t₁, hle, hlt, hpr, hrg⟩ := hself
  have htk : T.pl.t k = S.pl.t k := (hag.pl.times k (by omega)).1
  have hPk : T.pl.P k = S.pl.P k := (hag.pl.params k (by omega)).1
  refine ⟨c, t₁, by rw [htk]; exact hle, ?_, ?_⟩
  · rw [hPk]
    exact isPartialRun_of_agreesUpTo pde hloc K S T (k + 1) (k - 1) hag hmono h0 hman (by omega) c _
        _ _ _ hlt.le hpr (.inl hlt)
  · exact selfRunR_transport_s_cyl_1_aux_reg S T (k + 1) (k - 1) hag hmono h0
        (by omega) _ hlt.le hrg

/-- Ring site jet bounds of a layer `i ≤ k` at a time `s ≤ t_k` pass to any tower that agrees
through stage `k`. -/
theorem siteJetBoundsRing_transport {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T T' : Tower.TowerData g κc Pr) (k : ℕ)
    (h : T.AgreesUpTo T' k) (hmo : StrictMonoOn T.pl.t {i | i ≤ k}) (h0 : 0 ≤ T.pl.t 0) (hk : 1 ≤ k)
    (Cε : ℝ → ℝ) (i : ℕ) (hi : i ≤ k)
    (s : ℝ) (hs : s ≤ T.pl.t k) (hJ : SiteJetBoundsRing T (T.epsJRing Cε) i s) :
      SiteJetBoundsRing T' (T'.epsJRing Cε) i s := by
  obtain ⟨-, hpt, -, -, -, -⟩ := Tower.glue_pins T.pl T'.pl k h.pl hmo h0
  obtain ⟨hsc, -, -, -⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars T.pl
      T'.pl k h.pl hmo
  have hP1 : T'.pl.P 1 = T.pl.P 1 := (hsc 1 hk).2.2.1
  have hN1 : T'.pl.N 1 = T.pl.N 1 := (hsc 1 hk).2.2.2.1
  have hPi : T'.pl.P i = T.pl.P i := (hsc i hi).2.2.1
  have hNi : T'.pl.N i = T.pl.N i := (hsc i hi).2.2.2.1
  have hσi : T'.pl.sigmaFlat i = T.pl.sigmaFlat i := (hsc i hi).2.2.2.2.2.2.2.1
  have hθ : T'.pl.θL i s = T.pl.θL i s := (h.pl.fields i hi s hs).1
  have hu : T'.pl.uL i s = T.pl.uL i s := (h.pl.fields i hi s hs).2.2.1
  have heps : T'.epsJRing Cε i = T.epsJRing Cε i := by
    unfold Tower.TowerData.epsJRing Tower.TowerData.betaL Tower.TowerData.gaugeL
    rw [hN1, hP1, hNi, hPi]
  obtain ⟨-, hxi, -, -, hTh, hOm, hAg, -, -⟩ := hpt i hi s hs
  have hcf : T'.conjFactor i s = T.conjFactor i s := by
    unfold Tower.TowerData.conjFactor
    have htIn : T'.pl.tIn i = T.pl.tIn i := by
      unfold Tower.TowerData.tIn; exact (h.pl.times (i - 1) (by omega)).1
    have hin : T.pl.tIn i ≤ T.pl.t k := by
      unfold Tower.TowerData.tIn
      exact hmo.monotoneOn (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) (by omega)
    rw [h.nodes i hi s hs, htIn, h.nodes i hi _ hin]
  refine ⟨by rw [hθ]; exact hJ.diffθ, by rw [hu]; exact hJ.diffu, ?_,
      by rw [hcf]; exact hJ.conj, ?_⟩
  · rw [hθ, hTh, hxi, heps, hAg]; exact hJ.theta
  · rw [hu, hcf, hOm, hxi, heps, hσi]; exact hJ.vel

end Tower
end EulerBlowup.Ring
