/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit

public import EulerBlowup.SolutionConstruction.LayerRows.BgTimeData.NodeRows

/-!
# Crude time data of the background

A first crude form of the background time data `BgTimeDataRing` for a layer
(`timeReg_bgTimeDataCrude_ring`), from bounds on the time derivatives of the base fields. The time
data from the rows of the older layers (`timeReg_bgTimeData_ring`) are in
`EulerBlowup.SolutionConstruction.LayerRows.BgTimeData.NodeRows`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- A first crude form of the background time data for layer `m`. -/
theorem timeReg_bgTimeDataCrude_ring (NStar Cr Cg : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n : ℕ)
    (Ψ X : ℕ → ℝ) (hΨ1 : ∀ i, 1 ≤ Ψ i) (hX0 : ∀ i, 0 ≤ X i)
    (hbase : ∀ j' ≤ n, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k) ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k) ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k))
    (hsteer : ∀ j' ≤ n, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤
        ENNReal.ofReal (EsteerKinR g b η Ψ X j' k) ∧
      ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (EsteerKinR g b η Ψ X j' k))
    (hxcRows : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X j')
    (hnode : ∀ j' ≤ n + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ C)
    (hVel0 : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ T.pl.N (m - 1)) :
    ∀ (m : ℕ), 1 ≤ m →
      (∀ l, 1 ≤ l → l < m → ∃ L Ls Ls' Lv Lv' : ℝ, SolutionConstruction.Reg.rate T.pl Cg l ≤ L ∧
        LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n l L Ls Ls' Lv Lv') →
      ∃ L : ℝ, 1 ≤ L ∧ SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
            T.IsKinOnRing m t' R →
            Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
            Layer.AmpBound (T.pl.P m) R →
            Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
            T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L := by
  classical
  intro m hm holder
  obtain ⟨Kn, hKn⟩ : ∃ Kn : ℝ, 1 ≤ Kn := ⟨1, le_rfl⟩
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hCg0 : ∀ β : ℝ, 0 < β → 0 ≤ Cg β := fun β hβ ↦ (hCg β hβ).le
  have hNg : ∀ l, 1 ≤ l → Real.log (T.pl.N l) ^ Cg (T.pl.P l).β ≤
      T.pl.N l ^ ((T.pl.P l).β / 4) := by
    intro l hl
    have hNl : T.pl.N l = (T.pl.P l).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have h := (SolutionConstruction.nthrReg_spec Pr Cg (T.pl.P l).β (T.pl.N l) (T.pl.P l).β_pos
      ((hNreg _ (T.pl.P l).β_pos).trans (hT.thresholds l hl))).2
    exact h
  obtain ⟨hlog100, _, hN1all, hlogmono, -, _⟩ :=
    junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  set Xb : ℝ := ∑ j' ∈ Finset.range (n + 2), X j' with hXb
  have hXb0 : 0 ≤ Xb := Finset.sum_nonneg fun j _ ↦ hX0 j
  have hXle : ∀ j' ≤ n + 1, X j' ≤ Xb := fun j' hj' ↦
    Finset.single_le_sum (f := X) (fun j _ ↦ hX0 j) (Finset.mem_range.2 (by omega))
  have hnode' : ∀ j', ∃ C : ℝ, 0 ≤ C ∧
      (j' ≤ n + 1 → ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ C) := by
    intro j'
    by_cases hj : j' ≤ n + 1
    · obtain ⟨C, hC⟩ := hnode j' hj
      exact ⟨max C 0, le_max_right _ _, fun _ t ht m hm1 hm ↦
          (hC t ht m hm1 hm).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hj⟩
  choose Cnd hCnd0 hCnd using hnode'
  set Dn : ℝ := 2 * ∑ q ∈ Finset.range (n + 2), (Cnd q + X q) with hDndef
  have hDn0 : 0 ≤ Dn := by rw [hDndef]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun q _ ↦
      add_nonneg (hCnd0 q) (hX0 q))
  have hDnle : ∀ q ≤ n + 1, 2 * (Cnd q + X q) ≤ Dn := by
    intro q hq; rw [hDndef]
    have := Finset.single_le_sum (f := fun q ↦ Cnd q + X q) (fun q _ ↦ add_nonneg (hCnd0 q) (hX0 q))
        (Finset.mem_range.2 (by omega : q < n + 2))
    linarith
  have hch : ∀ l, ∃ L : ℝ, (1 ≤ l → l < m → SolutionConstruction.Reg.rate T.pl Cg l ≤ L ∧
      ∃ Ls Ls' Lv Lv', LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n l L Ls Ls' Lv Lv') := by
    intro l
    by_cases h : 1 ≤ l ∧ l < m
    · obtain ⟨L, Ls, Ls', Lv, Lv', h1, h3⟩ := holder l h.1 h.2
      exact ⟨L, fun _ _ ↦ ⟨h1, Ls, Ls', Lv, Lv', h3⟩⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose Lf hLf using hch
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  have hmono : StrictMono T.pl.t := hSF.t_strictMono
  obtain ⟨Y, hYDn⟩ : ∃ Y : ℝ, Y = Dn := ⟨Dn, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hYDn]; exact hDn0
  have hYq : ∀ q ≤ n + 1, Cnd q + Xb ≤ Y := by
    intro q hq
    have h1 : Cnd q ≤ ∑ q' ∈ Finset.range (n + 2), Cnd q' :=
      Finset.single_le_sum (f := Cnd) (fun q _ ↦ hCnd0 q) (Finset.mem_range.2 (by omega))
    have h2 : ∑ q' ∈ Finset.range (n + 2), (Cnd q' + X q') =
        (∑ q' ∈ Finset.range (n + 2), Cnd q') + Xb := by
      rw [hXb, Finset.sum_add_distrib]
    rw [hYDn, hDndef, h2]; linarith
  obtain ⟨Λ, hΛ1, hΛle1⟩ : ∃ Λ : ℝ, 1 ≤ Λ ∧ Λ ≤ 1 := ⟨1, le_rfl, le_rfl⟩
  set C0 : ℕ → ℝ := fun k ↦ ∑ j' ∈ Finset.range (n + 1), CbaseRT Pr g b κc T Ψ X j' k
  have hC0 : ∀ k, 0 ≤ C0 k := fun k ↦ Finset.sum_nonneg fun j _ ↦ CbaseRT_nonneg Pr g b κc T Ψ X j k
  have hC0le : ∀ j' ≤ n, ∀ k, CbaseRT Pr g b κc T Ψ X j' k ≤ C0 k := fun j' hj' k ↦
    Finset.single_le_sum (f := fun j ↦ CbaseRT Pr g b κc T Ψ X j k)
      (fun j _ ↦ CbaseRT_nonneg Pr g b κc T Ψ X j k) (Finset.mem_range.2 (by omega))
  set CSt : ℕ → ℝ := fun k ↦ ∑ j' ∈ Finset.range (n + 1), EsteerKinR g b η Ψ X j' k
  have hEst0 : ∀ j k, 0 ≤ EsteerKinR g b η Ψ X j k := by
    intro j k
    have h1 := timeReg_bgTimeData_ring_s_for_3_aux_CsteerKinR_nonneg g η j k
    have h2 : 0 ≤ Ψ (j + 1) := le_trans zero_le_one (hΨ1 _)
    have h3 : 0 ≤ CgamR g b (k + j + 2) := ENNReal.toReal_nonneg
    have h4 : 0 ≤ X (j + 1) := hX0 _
    unfold EsteerKinR; positivity
  have hCSt : ∀ k, 0 ≤ CSt k := fun k ↦ Finset.sum_nonneg fun j _ ↦ hEst0 j k
  have hCStle : ∀ j' ≤ n, ∀ k, EsteerKinR g b η Ψ X j' k ≤ CSt k := fun j' hj' k ↦
    Finset.single_le_sum (f := fun j ↦ EsteerKinR g b η Ψ X j k) (fun j _ ↦ hEst0 j k)
      (Finset.mem_range.2 (by omega))
  set CΓ : ℕ → ℝ := fun k ↦ CgamR g b k
  have hCΓ0 : ∀ k, 0 ≤ CΓ k := fun k ↦ ENNReal.toReal_nonneg
  have hΓfin : ∀ k, Analysis.cnorm k b.GamBar < ⊤ := fun k ↦
    Analysis.cnorm_lt_top ((timeReg_layer_ampRows_ring_s_pot_12_aux_bg_gamBar_smooth b).of_le
      (by exact_mod_cast le_top))
      (timeReg_bgTimeData_ring_s_tr_1_aux_gamBar_supp b)
  have hCΓ : ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n + n,
      Analysis.cnorm k T.GamBar ≤ ENNReal.ofReal (CΓ k) := by
    intro k _
    rw [hT.base.GamBar_eq, ← cnorm_eq_cm24,
        cnorm_gamBar_eq g b k (by rw [cnorm_eq_cm24]; exact hΓfin k)]
  have hbase0 :
      ∀ j' ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n,
      ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (C0 k) ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (C0 k) := by
    intro j' hj' k _ t ht
    obtain ⟨h1, -, h3⟩ := hbase j' hj' k t ht
    exact ⟨h1.trans (ENNReal.ofReal_le_ofReal (hC0le j' hj' k)), fun i ↦
        (h3 i).trans (ENNReal.ofReal_le_ofReal (hC0le j' hj' k))⟩
  have hsteer0 :
      ∀ j' ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n + n,
      ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (CSt k) := by
    intro j' hj' k _ t ht i
    have h := ((hsteer j' hj' k t ht).2 i).trans (ENNReal.ofReal_le_ofReal (hCStle j' hj' k))
    rwa [cnorm_eq_cm24] at h
  have hLr0 : ∀ l, 1 ≤ l → l < m → 0 ≤ Lf l := by
    intro l hl hlm
    have h := (hLf l hl hlm).1
    refine le_trans ?_ h
    unfold SolutionConstruction.Reg.rate Tower.TowerData.gaugeJ
    exact add_nonneg (Real.rpow_nonneg (Real.log_nonneg (hN1all l)) _) (Real.sqrt_nonneg _)
  have hrec : ∀ l, ∃ Ls Ls' Lv Lv' : ℝ, 1 ≤ l → l < m →
      LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n l (Lf l) Ls Ls' Lv Lv' := by
    intro l
    by_cases h : 1 ≤ l ∧ l < m
    · obtain ⟨Ls, Ls', Lv, Lv', hr⟩ := (hLf l h.1 h.2).2; exact ⟨Ls, Ls', Lv, Lv', fun _ _ ↦ hr⟩
    · exact ⟨0, 0, 0, 0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose Lsf Ls'f Lvf Lv'f hLTR using hrec
  have hInle : ∀ l, l < m → T.pl.tIn l ≤ T.pl.tIn m := fun l hl ↦ by
    unfold Tower.TowerData.tIn; exact hmono.monotone (by omega)
  have hInlt : ∀ l, 1 ≤ l → l < m → T.pl.tIn l < T.pl.tIn m := fun l hl hlm ↦ by
    unfold Tower.TowerData.tIn; exact hmono (by omega)
  have hN1 : ∀ l, 1 ≤ l → l < m → 1 ≤ T.pl.N l := fun l _ _ ↦ hN1all l
  have hxc8 : ∀ s ∈ Ico 0 T.pl.Tstar, ‖T.xc s‖ ≤ g.r₀ / 8 := by
    intro s hs
    have hex : ∃ k : ℕ, s < T.pl.t (k + 1) :=
      fanBridge_base_jointSmooth_aux_horizon NStar Cr Cg T hT s hs
    classical
    let k := Nat.find hex
    have hk1 : s < T.pl.t (k + 1) := Nat.find_spec hex
    have hk0 : T.pl.t k ≤ s := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0, ht0]; exact hs.1
      · have := Nat.find_min hex (m := k - 1) (by omega)
        push Not at this
        have e : k - 1 + 1 = k := by omega
        rw [e] at this; exact this
    have hI : s ∈ T.pl.I k := ⟨hk0, hk1.le⟩
    have hd := hT.dtot k s hI
    have hsm : ContDiffOn ℝ 1 T.xc (Icc 0 s) :=
      (hΘ.xc.of_le (by exact_mod_cast le_top)).mono fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hs.2⟩
    have h1 := (Tower.site_within_dTot T s hs.1 hT.base.xc_zero hsm).1
    have hc := hΘ.core0
    have hl := b.ell0_le
    have hR := g.R₀_le
    have hR1 := g.one_le_R₀
    linarith
  have hTr := fun {a b : ℝ} (hab : a < b) ↦
      @timeReg_bgTimeData_ring_s_for_3_aux_rowTransportOnTriE n
      (((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n) a b hab
  have hTrW := fun {a b : ℝ} (hab : a < b) ↦
      @rowTransportWsplit_ring n ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) *
        (2 * (T.pl.P m).M + 2)) a b hab
  have hgauge : ∀ l, 1 ≤ l → l ≤ m → κc ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) ∧ 1 ≤ T.pl.Aflat4 l ∧
      T.pl.Aflat4 l ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) := by
    intro l hl _
    have hIl : T.pl.t l ∈ T.pl.I l := ⟨le_rfl, hmono.monotone (Nat.le_succ _)⟩
    obtain ⟨-, -, ⟨R, _, -, Kc, hH, -⟩, -, -⟩ := hT.older l hl (T.pl.t l) hIl l hl le_rfl
    have htIn0 : 0 ≤ T.pl.tIn l := by
      unfold Tower.TowerData.tIn; rw [← ht0]; exact hmono.monotone (Nat.zero_le _)
    have htlt : T.pl.tIn l < T.pl.t l := by unfold Tower.TowerData.tIn; exact hmono (by omega)
    have htInT : T.pl.tIn l < T.pl.Tstar := htlt.trans (hSF.t_lt l)
    have hc0 := hΘ.core (T.pl.tIn l) htIn0 htInT
    have hdiff : ∀ i < l, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn l)) 0 := by
      intro i hi
      obtain ⟨Cε, -, hjets⟩ := hT.jets
      exact (hjets i (T.pl.tIn l) (show T.pl.t i ≤
          T.pl.t (l - 1) from hmono.monotone (by omega)) htInT).diffθ
    have hins : T.node l (T.pl.tIn l) = T.xc (T.pl.tIn l) :=
      (hT.state l hl).1.node_ins l hl (by omega)
    obtain ⟨hAf, -, -⟩ := Tower.K0e_nbg_Aflat T l (T.pl.t l) htlt.le hc0.fderiv
        hc0.differentiableAt hdiff hins
    have hG := hH.gauge
    have hβl : 0 < (T.pl.P l).β := (T.pl.P l).β_pos
    have hβl1 : (T.pl.P l).β ≤ 1 / 80 :=
      (junkRatio_eventually_ring_aux_beta NStar Cr Cg T hT l l hl le_rfl).2.2.1
    have hNl : T.pl.N l = (T.pl.P l).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hlg1 : 1 ≤ Real.log (T.pl.P l).N := by rw [← hNl]; have := hlogmono 1 l le_rfl hl; linarith
    have hgm : (T.pl.P l).gauge (Cr (T.pl.P l).β) ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) := by
      unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlg1 (hCrle _ hβl hβl1)
    have hA := hG.Aflat
    rw [hAf] at hA
    exact ⟨hG.kappa.2.1.trans hgm, hA.1, hA.2.trans hgm⟩
  have hν : ∀ l, 1 ≤ l → l < m → 0 ≤ T.pl.nu l ∧
      T.pl.nu l ≤ T.pl.N l * Real.sqrt (Real.log (T.pl.N l) ^ Cg (T.pl.P l).β) := by
    intro l hl hlm
    obtain ⟨hκ, hA1, -⟩ := hgauge l hl hlm.le
    have hNl : T.pl.N l = (T.pl.P l).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hN0 : 0 ≤ T.pl.N l := le_trans zero_le_one (hN1all l)
    unfold Tower.TowerData.nu
    refine ⟨mul_nonneg hN0 (Real.sqrt_nonneg _),
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hN0⟩
    unfold Layer.LayerParams.gauge at hκ
    rw [← hNl] at hκ
    have hg0 : 0 ≤ Real.log (T.pl.N l) ^ Cg (T.pl.P l).β :=
      Real.rpow_nonneg (Real.log_nonneg (hN1all l)) _
    by_cases hk : 0 ≤ κc
    · exact (div_le_self hk hA1).trans hκ
    · push Not at hk
      exact le_trans (div_nonpos_of_nonpos_of_nonneg hk.le (by linarith)) hg0
  obtain ⟨B, hB1, hBle1⟩ : ∃ B : ℝ, 1 ≤ B ∧ B ≤ 1 := ⟨1, le_rfl, le_rfl⟩
  have henvU1 : ∀ l, 1 ≤ l → 1 ≤ envU Cg T n l := by
    intro l hl
    unfold envU
    have hlgl : 1 ≤ Real.log (T.pl.N l) := by have := hlogmono 1 l le_rfl hl; linarith
    have hK1 : 1 ≤ Layer.Kreg n (T.pl.P l).β := by
      unfold Layer.Kreg; exact one_le_pow₀
          (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤
               (Layer.kmaxβ (T.pl.P l).β : ℝ) := Nat.cast_nonneg _; linarith)
    have hE1 : 1 ≤ SolutionConstruction.EregS7 Pr Cg n (T.pl.P l).β := by
      obtain ⟨h1, h2, -⟩ := timeReg_bgTimeData_ring_s_tr_1_aux_E NStar Cr Cg T hT n l l hl le_rfl
      have hC : 0 ≤ Cg (T.pl.P l).β := hCg0 _ (T.pl.P l).β_pos
      linarith
    have hN3 : 1 ≤ T.pl.N (l - 1) ^ 3 := one_le_pow₀ (hN1all _)
    have h0 : 1 ≤ Real.log (T.pl.N l) ^ SolutionConstruction.EregS7 Pr Cg n (T.pl.P l).β :=
      Real.one_le_rpow hlgl (le_trans zero_le_one hE1)
    have hK0 : 0 ≤ Layer.Kreg n (T.pl.P l).β := le_trans zero_le_one hK1
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Layer.Kreg n (T.pl.P l).β * Real.log (T.pl.N l) ^ SolutionConstruction.EregS7 Pr Cg
          n (T.pl.P l).β *
          T.pl.N (l - 1) ^ 3 :=
          mul_le_mul (mul_le_mul hK1 h0 zero_le_one hK0) hN3 zero_le_one
            (mul_nonneg hK0 (le_trans zero_le_one h0))
  have henv1 : 1 ≤ envU Cg T n m := henvU1 m hm
  have hBenv : B ≤ envU Cg T n m := hBle1.trans henv1
  set y : ℝ := Y * T.pl.N (m - 1) with hydef
  set S : ℝ := T.pl.psi0 (m + 1) * T.pl.sigmaFlat m with hSdef
  have hYy : Y * T.pl.N (m - 1) ≤ y := le_of_eq hydef.symm
  have hy0 : 0 ≤ y := by rw [hydef]; exact mul_nonneg hY0 (le_trans zero_le_one (hN1all _))
  have hYley : Y ≤ y := by rw [hydef]; exact le_mul_of_one_le_right hY0 (hN1all _)
  have hS0 : 0 ≤ S := by
    rw [hSdef]; unfold Tower.TowerData.sigmaFlat
    exact mul_nonneg (timeReg_bgTimeData_ring_s_for_3_aux_psi0_pos NStar Cr Cg K hK χ₀ hχ η T
        hT (m + 1) (by omega)).le (Real.sqrt_nonneg _)
  set Θ : ℝ := 1 + y + Y * B + Y + ∑ s ∈ Finset.range (n + 1), y * (2 * Kn * S) ^ s with hΘdef
  have hΘsum0 : 0 ≤ ∑ s ∈ Finset.range (n + 1), y * (2 * Kn * S) ^ s :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg hy0 (pow_nonneg (by positivity) _)
  have hYB0 : 0 ≤ Y * B := mul_nonneg hY0 (le_trans zero_le_one hB1)
  have hΘ1 : 1 ≤ Θ := by rw [hΘdef]; linarith
  have hy1 : y ≤ Θ := by rw [hΘdef]; linarith
  have hYB : Y * B ≤ Θ := by rw [hΘdef]; linarith
  have hsupp' : ∀ s, 1 ≤ s → s ≤ n → y * (2 * Kn * S) ^ s ≤ Θ := by
    intro s _ hs
    have h1 : y * (2 * Kn * S) ^ s ≤ ∑ s' ∈ Finset.range (n + 1), y * (2 * Kn * S) ^ s' :=
      Finset.single_le_sum (f := fun s' ↦ y * (2 * Kn * S) ^ s') (fun s' _ ↦
        mul_nonneg hy0 (pow_nonneg (by positivity) _))
        (Finset.mem_range.2 (by omega))
    rw [hΘdef]; linarith
  obtain ⟨Cμ, Cκ, hCμ0, hCκ0, hnodeLin⟩ := timeReg_bgTimeData_ring_s_cyl_7_aux_nodeLin g (κc := κc)
      (Pr := Pr) n (Xb + Θ) (by linarith)
  set cK : ℝ := ∑ j ∈ Finset.range (n + Layer.kmaxβ (T.pl.P m).β + 3),
      (C0 j + CSt j + CΓ j) with hcKdef
  have hcK0 : 0 ≤ cK := by
    rw [hcKdef]; exact Finset.sum_nonneg fun j _ ↦ add_nonneg (add_nonneg (hC0 j) (hCSt j)) (hCΓ0 j)
  have hcKle : ∀ j < n + Layer.kmaxβ (T.pl.P m).β + 3, C0 j ≤ cK ∧ CSt j ≤ cK ∧ CΓ j ≤ cK := by
    intro j hj
    have h : C0 j + CSt j + CΓ j ≤ cK := by
      rw [hcKdef]
      exact Finset.single_le_sum (f := fun j ↦ C0 j + CSt j + CΓ j)
        (fun j _ ↦ add_nonneg (add_nonneg (hC0 j) (hCSt j)) (hCΓ0 j)) (Finset.mem_range.2 hj)
    have h1 := hC0 j; have h2 := hCSt j; have h3 := hCΓ0 j
    exact ⟨by linarith, by linarith, by linarith⟩
  set cX : ℝ := 1 + Cμ + 4 * Cκ + (Xb + Θ) + cK with hcX
  have hcX1 : 1 ≤ cX := by rw [hcX]; linarith
  have hcXμ : Cμ ≤ cX := by rw [hcX]; linarith
  have hcXκ : 4 * Cκ ≤ cX := by rw [hcX]; linarith
  have hcXb : Xb + Θ ≤ cX := by rw [hcX]; linarith
  have hptw : ∀ j < n + Layer.kmaxβ (T.pl.P m).β + 3, C0 j ≤ cX * B ∧ CSt j ≤ cX * B ∧
      CΓ j ≤ cX * B := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hcKle j hj
    have hcXB : cX ≤ cX * B := le_mul_of_one_le_right (le_trans zero_le_one hcX1) hB1
    exact ⟨by linarith, by linarith, by linarith⟩
  have hΛle : Λ ≤ 2 * Kn * (envU Cg T n m + S) := by
    have h1 : (1 : ℝ) ≤ 2 * Kn := by linarith
    have h2 : (1 : ℝ) ≤ envU Cg T n m + S := by linarith
    calc Λ ≤ 1 := hΛle1
      _ = 1 * 1 := by ring
      _ ≤ 2 * Kn * (envU Cg T n m + S) := mul_le_mul h1 h2 zero_le_one (by linarith)
  set K₀ : ℝ := 1 + ∑ l ∈ Finset.range m, |Lf l| with hK₀def
  have hK₀sum : 0 ≤ ∑ l ∈ Finset.range m, |Lf l| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hK₀ : 1 ≤ K₀ := by rw [hK₀def]; linarith
  have hLfb : ∀ l, 1 ≤ l → l < m → 0 ≤ Lf l ∧ Lf l ≤ K₀ * envU Cg T n l := by
    intro l hl hlm
    refine ⟨hLr0 l hl hlm, ?_⟩
    have h1 : |Lf l| ≤ ∑ l' ∈ Finset.range m, |Lf l'| :=
      Finset.single_le_sum (f := fun l' ↦ |Lf l'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 hlm)
    have h2 : Lf l ≤ K₀ := by rw [hK₀def]; have := le_abs_self (Lf l); linarith
    exact h2.trans (le_mul_of_one_le_right (le_trans zero_le_one hK₀) (henvU1 l hl))
  obtain ⟨K', hK'1, _, hK'cX, _, hA⟩ :=
    timeReg_bgTimeData_ring_s_tr_1_aux_A2iiiD K hK χ₀ hχ NStar Cr Cg T hT n hCg0 hCrle hNg Kn Xb cX
        Dn Θ hKn hXb0 hcX1 hDn0 hΘ1
  set L : ℝ := 1 / 2 * max K₀ K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T n m) * envU Cg T n m) with hL
  obtain ⟨hrate, hrest⟩ := hA m hm hν C0 CSt CΓ (fun k ↦ ⟨hC0 k, hCSt k, hCΓ0 k⟩) B hB1 hBenv hptw
      (hgauge m hm le_rfl).1
    (hgauge m hm le_rfl).2.1 (hgauge m hm le_rfl).2.2 Y y S Λ hY0 hYy hy1 hYB hS0 hΛ1 hΛle
      hsupp' K₀ hK₀ Lf hLfb
  have hJ0 : 0 ≤ JunkRatioR Cr K hK χ₀ hχ T n m :=
    junkRatio_nonneg_ring NStar Cr Cg K hK χ₀ hχ η T hT n m
  have hL1 : 1 ≤ L := by
    have henv0 : 0 ≤ envU Cg T n m := le_trans zero_le_one henv1
    have h1 : K' ≤ max K₀ K' := le_max_right _ _
    have h2 : (1 : ℝ) ≤ (1 + JunkRatioR Cr K hK χ₀ hχ T n m) * envU Cg T n m := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (1 + JunkRatioR Cr K hK χ₀ hχ T n m) * envU Cg T n m :=
          mul_le_mul (by linarith) henv1 zero_le_one (by linarith)
    have h3 : (2 : ℝ) ≤ K' := by linarith
    calc (1 : ℝ) ≤ 1 / 2 * 2 * 1 := by norm_num
      _ ≤ 1 / 2 * max K₀ K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T n m) * envU Cg T n m) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h3.trans h1) (by norm_num)) h2 zero_le_one
            (mul_nonneg (by norm_num) (le_trans (le_trans zero_le_one hK'1) h1))
      _ = L := by rw [hL]
  refine ⟨L, hL1, hrate, fun k₁ hk₁ t' ht' R K₄ _ hH _ hGl hKP ↦ ?_⟩
  have ha0 : 0 ≤ T.pl.tIn m := by
    unfold Tower.TowerData.tIn; rw [← ht0]; exact hmono.monotone (Nat.zero_le _)
  have htIn_lt : T.pl.tIn m < T.pl.t m := by unfold Tower.TowerData.tIn; exact hmono (by omega)
  have hab : T.pl.tIn m < t' := lt_of_lt_of_le (htIn_lt.trans_le (hmono.monotone hk₁)) ht'.1
  have hb : t' < T.pl.t (k₁ + 2) := lt_of_le_of_lt ht'.2 (hmono (by omega))
  have hT2 : T.pl.t (k₁ + 2) < T.pl.Tstar := hSF.t_lt (k₁ + 2)
  have ht'T : t' < T.pl.Tstar := hb.trans hT2
  have hera : ∀ s ∈ Icc (T.pl.tIn m) t', s ∈ Ico 0 T.pl.Tstar :=
    fun s hs ↦ ⟨ha0.trans hs.1, lt_of_le_of_lt hs.2 ht'T⟩
  have hk1 : 1 ≤ k₁ := le_trans hm hk₁
  obtain ⟨_, -, _, -, -⟩ := hT.older k₁ hk1 t' ht' m hm hk₁
  have hN4 : ∀ l, 1 ≤ l → (4 : ℝ) ≤ T.pl.N l := by
    intro l hl
    have hlg : 100 ≤ Real.log (T.pl.N l) := le_trans hlog100 (hlogmono 1 l le_rfl hl)
    by_contra hlt; push Not at hlt
    have h0 : 0 < T.pl.N l := lt_of_lt_of_le one_pos (hN1all l)
    have : Real.log (T.pl.N l) ≤ Real.log 4 := Real.log_le_log h0 hlt.le
    have : Real.log 4 < 2 := by cega
    linarith
  have hr4 : 4 ≤ g.r₀ := by have h₁ := g.one_le_R₀; have h₂ := g.R₀_le; linarith
  have hrelGen : ∀ l, 1 ≤ l → l ≤ m → ∀ s ∈ Icc (T.pl.tIn m) t', ‖T.nodeRel l s‖ ≤ g.r₀ / 16 := by
    intro l hl hlm s hs
    have hIL' := (hT.older k₁ hk1 t' ht' l hl (hlm.trans hk₁)).1
    have hs' : s ∈ Icc (T.pl.tIn l) t' :=
      ⟨le_trans (by unfold Tower.TowerData.tIn; exact hmono.monotone (by omega)) hs.1, hs.2⟩
    refine (hIL'.Lnode.dist s hs').trans ?_
    have hNl : T.pl.N l = (T.pl.P l).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hg : T.gaugeL Cg l ≤ T.pl.N l ^ ((T.pl.P l).β / 4) := by
      unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge; rw [← hNl]; exact hNg l hl
    exact timeReg_bgTimeData_ring_s_for_3_aux_relSmall (T.pl.N l) (T.pl.P l).β (T.gaugeL Cg l)
        g.r₀ (hN4 l hl) hg
      (junkRatio_eventually_ring_aux_beta NStar Cr Cg T hT l l hl le_rfl).2.2.1 hr4
  have hrel : ∀ s ∈ Icc (T.pl.tIn m) t', ‖T.nodeRel m s‖ ≤ g.r₀ / 8 := fun s hs ↦ by
    have := hrelGen m hm le_rfl s hs; have hr0 : 0 < g.r₀ := by linarith
    linarith
  have hxcSm0 : ContDiffOn ℝ ∞ T.xc (Ici 0 ∩ Iio T.pl.Tstar) := by
    have : (Ici 0 ∩ Iio T.pl.Tstar : Set ℝ) = Ico 0 T.pl.Tstar := by ext x; simp [mem_Ico]
    rw [this]; exact hΘ.xc
  have hndSm0 : ContDiffOn ℝ ∞ (T.node m) (Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar) := hΘ.node m
  have hsubx : Icc (T.pl.tIn m) t' ⊆ Ici 0 ∩ Iio T.pl.Tstar :=
    fun x hx ↦ ⟨ha0.trans hx.1, hx.2.trans_lt ht'T⟩
  have hsubn : Icc (T.pl.tIn m) t' ⊆ Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar :=
    fun x hx ↦ ⟨hx.1, hx.2.trans_lt ht'T⟩
  have hxcSm : ContDiffOn ℝ ∞ T.xc (Icc (T.pl.tIn m) t') := hxcSm0.mono hsubx
  have hnodeSm : ContDiffOn ℝ ∞ (T.node m) (Icc (T.pl.tIn m) t') := hndSm0.mono hsubn
  have hrelSm : ContDiffOn ℝ ∞ (T.nodeRel m) (Icc (T.pl.tIn m) t') := hnodeSm.sub hxcSm
  have hxcEra : ∀ q ≤ n + 1, ∀ s ∈ Icc (T.pl.tIn m) t',
      iteratedDerivWithin q T.xc (Icc (T.pl.tIn m) t') s = iteratedDerivWithin q T.xc (Ici 0) s :=
    fun q _ ↦ timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra T.xc ha0 hab ht'T hxcSm0 q
  have hxcRowsEra : ∀ q, 1 ≤ q → q ≤ n + 1 → ∀ s ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin q T.xc (Icc (T.pl.tIn m) t') s‖ ≤ Xb := by
    intro q _ hq s hs
    rw [hxcEra q hq s hs]
    exact (hxcRows q hq s (hera s hs)).trans (hXle q hq)
  have hrelRows : ∀ q, 1 ≤ q → q ≤ n + 1 → ∀ s ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin q (T.nodeRel m) (Icc (T.pl.tIn m) t') s‖ ≤ Y * Λ ^ (q - 1) := by
    intro q hq1 hq s hs
    have hU := uniqueDiffOn_Icc hab
    have e : T.nodeRel m = T.node m - T.xc := by
      funext s; simp only [Pi.sub_apply, Tower.TowerData.nodeRel]
    rw [e, iteratedDerivWithin_sub hs hU ((hnodeSm s hs).of_le (by exact_mod_cast le_top))
        ((hxcSm s hs).of_le (by exact_mod_cast le_top))]
    have h1 : ‖iteratedDerivWithin q (T.node m) (Icc (T.pl.tIn m) t') s‖ ≤ Cnd q := by
      rw [timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (T.node m) le_rfl hab ht'T hndSm0 q s hs]
      exact hCnd q (by omega) s (hera s hs) m hm hs.1
    have h2 : ‖iteratedDerivWithin q T.xc (Icc (T.pl.tIn m) t') s‖ ≤ Xb := hxcRowsEra q hq1 hq s hs
    have h3 : 1 ≤ Λ ^ (q - 1) := one_le_pow₀ hΛ1
    calc ‖iteratedDerivWithin q (T.node m) (Icc (T.pl.tIn m) t') s -
          iteratedDerivWithin q T.xc (Icc (T.pl.tIn m) t') s‖
        ≤ Cnd q + Xb := (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ ≤ Y := hYq q hq
      _ ≤ Y * Λ ^ (q - 1) := le_mul_of_one_le_right hY0 h3
  have htInl0 : ∀ l, 0 ≤ T.pl.tIn l := fun l ↦ by
    unfold Tower.TowerData.tIn; rw [← ht0]; exact hmono.monotone (Nat.zero_le _)
  have hrelSmL : ∀ l, 1 ≤ l → l < m →
      ContDiffOn ℝ ∞ (T.nodeRel l) (Ici (T.pl.tIn l) ∩ Iio T.pl.Tstar) := fun l _ _ ↦
    (hΘ.node l).sub (hxcSm0.mono fun x hx ↦ ⟨le_trans (htInl0 l) hx.1, hx.2⟩)
  have hInle' : ∀ l, l < m → T.pl.tIn l ≤ T.pl.tIn m := fun l hl ↦ by
    unfold Tower.TowerData.tIn; exact hmono.monotone (by omega)
  have hrelSmLera : ∀ l, 1 ≤ l → l < m → ContDiffOn ℝ ∞ (T.nodeRel l) (Icc (T.pl.tIn m) t') :=
    fun l hl hlm ↦
    (hrelSmL l hl hlm).mono fun x hx ↦ ⟨(hInle' l hlm).trans hx.1, hx.2.trans_lt ht'T⟩
  have hαlSm : ∀ l, 1 ≤ l → l < m →
      ContDiffOn ℝ ∞ (fun s ↦ T.nodeRel m s - T.nodeRel l s) (Icc (T.pl.tIn m) t') :=
    fun l hl hlm ↦ hrelSm.sub (hrelSmLera l hl hlm)
  have hrelL16 : ∀ l, 1 ≤ l → l < m → ∀ s ∈ Icc (T.pl.tIn m) t', ‖T.nodeRel l s‖ ≤ g.r₀ / 16 :=
    fun l hl hlm ↦ hrelGen l hl hlm.le
  have hαl : ∀ l, 1 ≤ l → l < m → ∀ q, 1 ≤ q → q ≤ n → ∀ t ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin q (fun s ↦ T.nodeRel m s - T.nodeRel l s) (Icc (T.pl.tIn m) t') t‖ ≤
        Dn := by
    intro l hl hlm q _ hq t ht
    have hU := uniqueDiffOn_Icc hab
    have e : (fun s ↦ T.nodeRel m s - T.nodeRel l s) = (T.node m) - (T.node l) := by
      funext s; simp only [Pi.sub_apply, Tower.TowerData.nodeRel]; abel
    have hndl : ContDiffOn ℝ ∞ (T.node l) (Ici (T.pl.tIn l) ∩ Iio T.pl.Tstar) := hΘ.node l
    have hnlEra : ContDiffOn ℝ ∞ (T.node l) (Icc (T.pl.tIn m) t') := hndl.mono fun x hx ↦
        ⟨(hInle' l hlm).trans hx.1, hx.2.trans_lt ht'T⟩
    rw [e, iteratedDerivWithin_sub ht hU ((hnodeSm t ht).of_le (by exact_mod_cast le_top))
        ((hnlEra t ht).of_le (by exact_mod_cast le_top))]
    have h1 : ‖iteratedDerivWithin q (T.node m) (Icc (T.pl.tIn m) t') t‖ ≤ Cnd q := by
      rw [timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (T.node m) le_rfl hab
          ht'T (hΘ.node m) q t ht]
      exact hCnd q (by omega) t (hera t ht) m hm ht.1
    have h2 : ‖iteratedDerivWithin q (T.node l) (Icc (T.pl.tIn m) t') t‖ ≤ Cnd q := by
      rw [timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (T.node l) (hInle' l hlm)
          hab ht'T hndl q t ht]
      exact hCnd q (by omega) t (hera t ht) l hl ((hInle' l hlm).trans ht.1)
    have h3 := hDnle q (by omega)
    have hX := hX0 q
    calc ‖iteratedDerivWithin q (T.node m) (Icc (T.pl.tIn m) t') t -
          iteratedDerivWithin q (T.node l) (Icc (T.pl.tIn m) t') t‖
        ≤ Cnd q + Cnd q := (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ ≤ Dn := by linarith
  have hTrC := fun {a b : ℝ} (hab : a < b) ↦
      @timeReg_bgTimeData_ring_s_for_3_aux_rowTransportCsplit n ((T.pl.P m).m0 + 2 +
        ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) a b hab
  obtain ⟨hstOm, hstV⟩ := timeReg_bgTimeData_ring_s_unq_2_aux_steerSmooth NStar Cr Cg K hK χ₀ hχ η T
      hT hΘ (k₁ + 1) (by omega)
  have hv1 : T.pl.N (m - 1) ≤ K₄.P := hKP
  have hP1 : 1 ≤ K₄.P := le_trans (hN1all _) hKP
  have hPg : K₄.P ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := hH.gauge.P
  obtain ⟨hPL, hP2L, hTs, hUs⟩ := hrest K₄.P hKP hP1 hPg
  have hplanar := timeReg_bgTimeData_ring_s_tr_5_aux_planarD NStar Cr Cg thr4 Kc hKc hNring
      hCg K hK χ₀ hχ η
    hΘ.cutR T hT hΘ hT.base m hm k₁ hk₁ t' ha0 hab hb hT2 n R K₄ hH hGl Lf Lsf Ls'f Lvf Lv'f hLr0
      (fun l hl hlm ↦ hLTR l hl hlm)
    hInle hInlt hN1 C0 hC0 hbase0 CSt hCSt hsteer0 hstV CΓ hCΓ0 hCΓ hnodeSm hxcSm hrelSm Λ Y
      Xb hΛ1 hY0 hXb0
    hrelRows hxcRowsEra hrel hxc8 Dn hDn0 hαl hαlSm hrelSmL hrelL16 hTrC hTr hTrW L hPL hP2L hTs hUs
  have hbase0ω :
      ∀ j' ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n,
      ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal (C0 k) := by
    intro j' hj' k _ t ht
    exact (hbase j' hj' k t ht).2.1.trans (ENNReal.ofReal_le_ofReal (hC0le j' hj' k))
  have hsteer0ω : ∀ j' ≤ n,
      ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n + n,
      ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤
        ENNReal.ofReal (CSt k) := by
    intro j' hj' k _ t ht
    have h := (hsteer j' hj' k t ht).1.trans (ENNReal.ofReal_le_ofReal (hCStle j' hj' k))
    rwa [cnorm_eq_cm24] at h
  have hOm_sum : ∀ i, 1 ≤ i → i ≤ n →
      ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)),
      ((n : ℝ) + 3) ^ n *
        ((((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
          ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i) +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
              ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) * Y ^ q * Λ ^
            (i - p)) * (max 1 Y) ^ i +
        (((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          C0 (k + q) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i +
        ∑ l ∈ Finset.Ico 1 m, ((n : ℝ) + 3) ^ n *
          (CfR Cr K hK χ₀ hχ T l (i + k) * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l
            (i + k) * Lf l ^ i *
              T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ^ ((i + k : ℕ) : ℝ) +
            ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
              CfR Cr K hK χ₀ hχ T l (p + (k + q)) * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l
                (p + (k + q)) * Lf l ^ p *
                T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ^ ((p + (k + q) : ℕ) : ℝ) *
                  (1 + Dn) ^ (i - p))) ≤
      K₄.P ^ (k + 1) * L ^ i := by
    intro i hi1 hi k hk
    have h := hUs i hi1 hi k hk
    have hnn : 0 ≤ Xb + Y * Λ ^ i :=
      add_nonneg hXb0 (mul_nonneg hY0 (pow_nonneg (le_trans zero_le_one hΛ1) _))
    linarith
  have hom := timeReg_bgTimeData_ring_s_tr_5_aux_omD NStar Cr Cg thr4 Kc hKc hNring hCg K hK χ₀ hχ η
    hΘ.cutR T hT hΘ hT.base m hm k₁ hk₁ t' ha0 hab hb hT2 n K₄ hGl Lf Lsf Ls'f Lvf Lv'f hLr0
      (fun l hl hlm ↦ hLTR l hl hlm)
    hInle hInlt hN1 C0 hC0 hbase0ω CSt hCSt hsteer0ω hstOm hnodeSm hxcSm hrelSm Λ Y Xb hΛ1 hY0 hXb0
    hrelRows hxcRowsEra Dn hDn0 hαl hαlSm hrelSmL hTrC hTr hTrW L hOm_sum
  set Λ₁ : ℝ := 16 * Kn * (envU Cg T n m + 1) with hΛ₁def
  have henv1 : 1 ≤ envU Cg T n m := le_trans hB1 hBenv
  have hΛ₁1 : 1 ≤ Λ₁ := by
    rw [hΛ₁def]
    have h1 : (1 : ℝ) ≤ 16 * Kn := by linarith
    have h2 : (1 : ℝ) ≤ envU Cg T n m + 1 := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ 16 * Kn * (envU Cg T n m + 1) := mul_le_mul h1 h2 zero_le_one (by linarith)
  have hLbig : 4 * cX * Λ₁ ≤ L := by
    have henv0 : 0 ≤ envU Cg T n m := le_trans zero_le_one henv1
    have h1 : K' ≤ max K₀ K' := le_max_right _ _
    have h2 : envU Cg T n m ≤ (1 + JunkRatioR Cr K hK χ₀ hχ T n m) * envU Cg T n m :=
      le_mul_of_one_le_left henv0 (by linarith)
    have h3 : envU Cg T n m + 1 ≤ 2 * envU Cg T n m := by linarith
    calc 4 * cX * Λ₁ = 64 * (cX * Kn) * (envU Cg T n m + 1) := by rw [hΛ₁def]; ring
      _ ≤ 64 * (cX * Kn) * (2 * envU Cg T n m) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 1 / 2 * (2 ^ 8 * cX * Kn) * envU Cg T n m := by ring
      _ ≤ 1 / 2 * K' * envU Cg T n m := by
          apply mul_le_mul_of_nonneg_right _ henv0; exact mul_le_mul_of_nonneg_left
              hK'cX (by norm_num)
      _ ≤ 1 / 2 * max K₀ K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T n m) * envU Cg T n m) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 henv0
          exact mul_nonneg (by norm_num) (le_trans (le_trans zero_le_one hK'1) h1)
      _ = L := by rw [hL]
  have hΛ₁L : Λ₁ ≤ L := by
    have : Λ₁ ≤ 4 * cX * Λ₁ := le_mul_of_one_le_left (le_trans zero_le_one hΛ₁1) (by linarith)
    exact this.trans hLbig
  have hYΛ : ∀ i ≤ n, Y * Λ ^ i ≤ Θ * Λ₁ ^ i := by
    rw [hΛ₁def]
    exact timeReg_bgTimeData_ring_s_for_3_aux_YΛ Kn Y y Λ (envU Cg T n m) S Θ n hKn hY0
      hYley hΘ1 hy1 hΛ1 hΛle henv1 hS0 hsupp'
  have hnode_eq : ∀ q, ∀ t ∈ Icc (T.pl.tIn m) t',
      iteratedDerivWithin q (T.node m) (Icc (T.pl.tIn m) t') t =
      iteratedDerivWithin q T.xc (Icc (T.pl.tIn m) t') t +
        iteratedDerivWithin q (T.nodeRel m) (Icc (T.pl.tIn m) t') t := by
    intro q t ht
    have hU := uniqueDiffOn_Icc hab
    have e : T.node m = T.xc + T.nodeRel m := by
      funext s; simp only [Pi.add_apply, Tower.TowerData.nodeRel]; abel
    rw [e]
    exact iteratedDerivWithin_add ht hU ((hxcSm t ht).of_le (by exact_mod_cast le_top))
        ((hrelSm t ht).of_le (by exact_mod_cast le_top))
  have hnodeRow1 : ∀ t ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin 1 (T.node m) (Icc (T.pl.tIn m) t') t‖ ≤ T.pl.N (m - 1) := by
    intro t ht
    rw [timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (T.node m) le_rfl hab ht'T hndSm0 1 t ht]
    exact hVel0 t (hera t ht) m hm ht.1
  have hnodeRows2 : ∀ i ≤ n, ∀ t ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin (i + 1) (T.node m) (Icc (T.pl.tIn m) t') t‖ ≤ (Xb + Θ) * Λ₁ ^ i := by
    intro i hi t ht
    rw [hnode_eq (i + 1) t ht]
    refine (norm_add_le _ _).trans ?_
    have h1 := hxcRowsEra (i + 1) (by omega) (by omega) t ht
    have h2 := hrelRows (i + 1) (by omega) (by omega) t ht
    simp only [Nat.add_sub_cancel] at h2
    have h3 := hYΛ i hi
    have hΛ₁i : 1 ≤ Λ₁ ^ i := one_le_pow₀ hΛ₁1
    have h4 : Xb ≤ Xb * Λ₁ ^ i := le_mul_of_one_le_right hXb0 hΛ₁i
    calc ‖iteratedDerivWithin (i + 1) T.xc (Icc (T.pl.tIn m) t') t‖ +
          ‖iteratedDerivWithin (i + 1) (T.nodeRel m) (Icc (T.pl.tIn m) t') t‖
        ≤ Xb + Y * Λ ^ i := add_le_add h1 h2
      _ ≤ Xb * Λ₁ ^ i + Θ * Λ₁ ^ i := add_le_add h4 h3
      _ = (Xb + Θ) * Λ₁ ^ i := by ring
  have hnode_r : ∀ t ∈ Icc (T.pl.tIn m) t', ‖T.node m t‖ ≤ g.r₀ / 2 := by
    intro t ht
    have h1 := hxc8 t (hera t ht); have h2 := hrel t ht
    have : T.node m t = T.xc t + T.nodeRel m t := by simp only [Tower.TowerData.nodeRel]; abel
    rw [this]; have := norm_add_le (T.xc t) (T.nodeRel m t); have := g.one_le_R₀; have :=
      g.R₀_le; linarith
  have hΘ0sm : ContDiffOn ℝ ∞ (fun s ↦ (T.nbg m t').toBackground.Th s 0) (Icc (T.pl.tIn m) t') := by
    have hJ := timeReg_layer_ampRows_ring_s_pot_12_aux_bg_thJoint NStar Cr Cg thr4 Kc hKc hNring
        hCg K hK χ₀ hχ η
      hΘ.cutR T hT hΘ hT.base m k₁ hk₁ t' ha0 hab hb hT2 hInle hnodeSm hrelSm
    exact hJ.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hΘ0rows : ∀ i ≤ n, ∀ t ∈ Icc (T.pl.tIn m) t',
      |iteratedDerivWithin i (fun s ↦ (T.nbg m t').toBackground.Th s 0) (Icc (T.pl.tIn m) t') t| ≤
          K₄.P * L ^ i := by
    intro i hi t ht
    have h := hplanar.dtThG i hi t ht 0 (Nat.zero_le _)
    rw [show K₄.P ^ (0 + 1) * L ^ i = K₄.P * L ^ i by ring] at h
    have hPL0 : 0 ≤ K₄.P * L ^ i := by have := hP1; have := hPL; positivity
    rw [← Analysis.cnormOn_univ] at h
    have h2 := (BoussinesqBlowup.Evolution.cnormOn_zero_le_iff hPL0).1 h 0 (mem_univ _)
    exact h2
  have hV10 : 0 ≤ T.pl.N (m - 1) := le_trans zero_le_one (hN1all _)
  obtain ⟨hμs, hμ0, hμi, hκs, hκ0, hκi, hxs, hx1, hxi⟩ :=
    hnodeLin T m t' ha0 hab (T.pl.N (m - 1)) K₄.P L Λ₁ hV10 (by linarith) hΛ₁1 hΛ₁L
    hnodeSm hnodeRow1 hnodeRows2 hnode_r hΘ0sm hΘ0rows
  obtain ⟨hom1, hom2⟩ := hom
  have hr4 : 4 ≤ g.r₀ := by have h₁ := g.one_le_R₀; have h₂ := g.R₀_le; linarith
  have hXbΘ0 : 0 ≤ Xb + Θ := by linarith
  have hdtMu : ∀ i ≤ n, ∀ t ∈ Icc (T.nbg m t').tIn (T.nbg m t').τ,
      |iteratedDerivWithin i (T.nbg m t').mu (Icc (T.nbg m t').tIn (T.nbg m t').τ) t| ≤
          K₄.P * L ^ i := by
    intro i hi t ht
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one]
      refine (hμ0 t ht).trans ?_
      have h2r : 2 / g.r₀ ≤ 1 :=
        (timeReg_bgTimeData_ring_s_for_3_aux_nodeTail g.r₀ K₄.P L Λ₁ cX Cμ Cκ (Xb + Θ) hr4 hP1 hΛ₁1
            hΛ₁L hLbig hCμ0 hcXμ hcXκ hcXb hXbΘ0 0).2.2.2.1
      calc 2 / g.r₀ * T.pl.N (m - 1) ≤ 1 * T.pl.N (m - 1) := mul_le_mul_of_nonneg_right h2r hV10
        _ ≤ K₄.P := by rw [one_mul]; exact hv1
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact (hμi _ hi t ht).trans (timeReg_bgTimeData_ring_s_for_3_aux_nodeTail g.r₀ K₄.P L Λ₁ cX Cμ
          Cκ (Xb + Θ) hr4 hP1 hΛ₁1 hΛ₁L hLbig hCμ0 hcXμ hcXκ hcXb hXbΘ0 i').1
  have hdtK : ∀ i ≤ n, ∀ t ∈ Icc (T.nbg m t').tIn (T.nbg m t').τ,
      |iteratedDerivWithin i (T.nbg m t').kappaC (Icc (T.nbg m t').tIn (T.nbg m t').τ) t| ≤
          K₄.P * L ^ i := by
    intro i hi t ht
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one]
      refine (hκ0 t ht).trans ?_
      have h16 : 16 / g.r₀ ^ 3 ≤ 1 :=
        (timeReg_bgTimeData_ring_s_for_3_aux_nodeTail g.r₀ K₄.P L Λ₁ cX Cμ Cκ (Xb + Θ) hr4 hP1 hΛ₁1
            hΛ₁L hLbig hCμ0 hcXμ hcXκ hcXb hXbΘ0 0).2.2.2.2
      calc 16 / g.r₀ ^ 3 * K₄.P ≤ 1 * K₄.P := mul_le_mul_of_nonneg_right h16 (by linarith)
        _ = K₄.P := one_mul _
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact (hκi _ hpos hi t ht).trans (timeReg_bgTimeData_ring_s_for_3_aux_nodeTail g.r₀ K₄.P L Λ₁
          cX Cμ Cκ (Xb + Θ) hr4 hP1 hΛ₁1 hΛ₁L hLbig hCμ0 hcXμ hcXκ hcXb hXbΘ0 i').2.1
  have hdtX : ∀ i ≤ n, ∀ t ∈ Icc (T.nbg m t').tIn (T.nbg m t').τ,
      ‖iteratedDerivWithin (i + 1) (T.nbg m t').xc (Icc (T.nbg m t').tIn (T.nbg m t').τ) t‖ ≤
        K₄.P * L ^ i := by
    intro i hi t ht
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp only [zero_add, pow_zero, mul_one]; exact (hx1 t ht).trans hv1
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact (hxi _ hi t ht).trans (timeReg_bgTimeData_ring_s_for_3_aux_nodeTail g.r₀ K₄.P L Λ₁ cX Cμ
          Cκ (Xb + Θ) hr4 hP1 hΛ₁1 hΛ₁L hLbig hCμ0 hcXμ hcXκ hcXb hXbΘ0 i').2.2.1
  exact { planar := hplanar, dtOm' := hom1, dtOmG := hom2, smoothMu := hμs, dtMu := hdtMu,
           smoothKappaC := hκs,
          dtKappaC := hdtK, smoothXc := hxs, dtXc := hdtX }

end SolutionConstruction
end Ring
end EulerBlowup
