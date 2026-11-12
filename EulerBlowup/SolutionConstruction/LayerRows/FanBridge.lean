/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.SolutionConstruction.LayerRows.SiteGradDisp.Brackets

public import EulerBlowup.SolutionConstruction.LayerRows.FanBridgeRows

/-!
# The rows of the fan bridge

The rows of the layer gradients `MgradLayers` and `MgradG` between consecutive times of the fan
(`fanBridge_E_rows`).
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

/-- A vector family jointly smooth on `[a, b] × V` is differentiable in space at points of `V`. -/
private theorem fanBridge_E_rows_s_cyl_0_aux_diffAt {a b : ℝ} (hab : a < b) {V : Set R2}
    (hV : IsOpen V)
    (u : ℝ → R2 → R2)
    (hsm : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ u z.1 z.2 c) (Icc a b ×ˢ V)) (s : ℝ)
    (hs : s ∈ Icc a b)
    (y : R2) (hy : y ∈ V) : DifferentiableAt ℝ (u s) y := by
  rw [differentiableAt_euclidean]
  intro c
  exact ((Kit.fderiv_slice_contDiffOn_open (fun s x ↦ u s x c) a b hab V hV (hsm c)).1 s hs y
      hy).differentiableAt

/-- The entries of `MgradLayers` split into the base layer and the older layers. -/
private theorem fanBridge_E_rows_s_cyl_0_aux_entrySplit (T : Tower.TowerData g κc Pr)
    (l : ℕ) (s : ℝ)
    (i₁ j₁ : Fin 2)
    (h0 : DifferentiableAt ℝ (T.pl.uL 0 s) 0 ∧ DifferentiableAt ℝ (T.pl.uL 0 s) (T.nodeRel l s))
    (hi : ∀ i ∈ Finset.Ico 1 l, DifferentiableAt ℝ (T.pl.uL i s) 0 ∧
      DifferentiableAt ℝ (T.pl.uL i s) (T.nodeRel l s))
    (hl : 1 ≤ l) :
    inner ℝ (e i₁) ((MgradLayers T l s) (e j₁)) =
      ((fderiv ℝ (T.pl.uL 0 s) (T.nodeRel l s) (e j₁)) i₁ - (fderiv ℝ (T.pl.uL 0 s) 0 (e j₁)) i₁) +
      ∑ i ∈ Finset.Ico 1 l, ((fderiv ℝ (T.pl.uL i s) (T.nodeRel l s) (e j₁)) i₁ -
        (fderiv ℝ (T.pl.uL i s) 0 (e j₁)) i₁) := by
  classical
  have hinner : ∀ v : R2, inner ℝ (e i₁) v = v i₁ := fun v ↦ by
    simp [e, EuclideanSpace.inner_single_left]
  have hall : ∀ x : R2, (DifferentiableAt ℝ (T.pl.uL 0 s) x ∧ ∀ i ∈ Finset.Ico 1 l,
      DifferentiableAt ℝ (T.pl.uL i s) x) →
      ∀ i ∈ Finset.range l, DifferentiableAt ℝ (T.pl.uL i s) x := by grind
  have hsum : ∀ x : R2, (∀ i ∈ Finset.range l, DifferentiableAt ℝ (T.pl.uL i s) x) →
      fderiv ℝ (fun y ↦ ∑ i ∈ Finset.range l, T.pl.uL i s y) x = ∑ i ∈ Finset.range l,
        fderiv ℝ (T.pl.uL i s) x := by
    intro x hx
    exact fderiv_fun_sum hx
  have hsplit : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range l, f i = f 0 + ∑ i ∈ Finset.Ico 1 l, f i := by
    intro f
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hl]
  unfold MgradLayers
  rw [hsum _ (hall _ ⟨h0.2, fun i hi' ↦ (hi i hi').2⟩),
      hsum _ (hall _ ⟨h0.1, fun i hi' ↦ (hi i hi').1⟩)]
  simp only [sub_apply, sum_apply, inner_sub_right, inner_sum]
  simp only [hinner]
  rw [hsplit (fun i ↦ ((fderiv ℝ (T.pl.uL i s) (T.nodeRel l s)) (e j₁)) i₁),
      hsplit (fun i ↦ ((fderiv ℝ (T.pl.uL i s) 0) (e j₁)) i₁),
    Finset.sum_sub_distrib]
  ring

/-- The entries of `MgradLayers` are smooth with weighted rows `C ψ₀ varpiS`. -/
private theorem fanBridge_E_rows_s_cyl_0_aux_conj2 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (n : ℕ) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n)
    (hbase : ∀ j' ≤ n + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal C)
    (Csr : ℝ) (hCsr : 0 ≤ Csr) (hSR : ∀ k, 1 ≤ k → SiteRowsRing Cg T Csr k n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ MgradLayers T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (n + 1)
          (fun s ↦ inner ℝ (e i₁) ((MgradLayers T l s) (e j₁))) (Icc a' b') := by
  classical
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hR1 := g.one_le_R₀
  have hRr := g.R₀_le
  obtain ⟨-, _, _, -, -, ⟨CU, hU⟩, -, _, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hN1 : ∀ i, 1 ≤ i → 1 ≤ T.pl.N i := by
    intro i hi
    have h := (Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle i hi).1
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    exact he1.trans h
  obtain ⟨C₁, hC₁0, hER⟩ := fanBridge_E_rows_s_asm_7_aux_entryRowsN (g := g) (κc := κc) (Pr := Pr) n
  obtain ⟨Kc, hKc1, Lf, B, Ab, _, hAbeq, _, hAb0eq, hrowsI, hrows0, hB0, hAb0, _,
      hΛ1, hLrec, hdom0, hdomI⟩ :=
    fanBridge_E_rows_s_asm_7_aux_tables Cr Cg K hK χ₀ hχ T n hsites hbase hN1
  obtain ⟨D₁, hD₁0, δ₁, hδ₁bd, hδ₁N, hD⟩ :=
    fanBridge_E_rows_s_asm_7_aux_disp NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle n Csr hCsr hSR
  have hδf0 : ∀ l, 1 ≤ l → 0 ≤ T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l + δ₁ l :=
    fun l hl ↦
    add_nonneg (fanBridge_E_rows_s_unq_4_aux_delta0_small NStar Cr Cg K hK χ₀ hχ
      η T hT hΘ hCrle l hl).1 (hδ₁bd l).1
  have hδfN : ∀ l, 1 ≤ l → n ≤ Tower.m0β (T.pl.P l).β →
      T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l + δ₁ l ≤
        (1 + D₁) * T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2 := by
    intro l hl hn
    have h1 :=
      (fanBridge_E_rows_s_unq_4_aux_delta0_small NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle l hl).2
    have h2 := hδ₁N l hl hn
    nlinarith
  set C₁' : ℝ := C₁ * (max 1 CU) ^ (n + 1) * (max 1 D₁) ^ (2 * (n + 1)) with hC₁'
  have hC₁'0 : 0 ≤ C₁' := by rw [hC₁']; positivity
  obtain ⟨Cfin, hCfin0, hBB⟩ :=
    fanBridge_E_rows_s_unq_4_aux_bracketBoundAE25 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hcore
        n Kc hKc1 Lf Ab
    (fun i hi ↦ (hLrec i hi).2.1) hAbeq hAb0eq hAb0 C₁' CU hC₁'0 _ (1 + D₁) (by linarith) hδf0 hδfN
  refine ⟨Cfin * (max 1 D₁) ^ (2 * (n + 1)),
      mul_nonneg hCfin0 (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _), ?_⟩
  intro k hk lam hlam a' b' hka hab hbk l hl1 hlk hguard
  obtain ⟨ha0, hTst, hOK, htIn0, hsm0, hsmI, -, hW1⟩ :=
    fanBridge_E_rows_s_asm_7_aux_stage NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle k hk lam
      hlam hka hbk l hlk
  obtain ⟨hdC, hd0, hδ0pos, hδ0lt, hdrows⟩ := hD k hk lam hlam a' b' hka hab hbk l hl1 hlk hguard
  have hδ₁0 : 0 ≤ δ₁ l := (hδ₁bd l).1
  have hδ₁D : δ₁ l ≤ D₁ := (hδ₁bd l).2
  have hT1 : 0 < T.pl.t (k + 1) := ha0.trans (hab.trans hbk)
  have hV : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    have : Ring3D.halfPlane (3 * g.r₀ / 4) = {x : R2 | -(3 * g.r₀ / 4) < x 1} := rfl
    rw [this]; exact isOpen_lt continuous_const
        ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous)
  have h0V : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    change -(3 * g.r₀ / 4) < (0 : R2) 1
    simp; linarith
  have hdV : ∀ s ∈ Icc a' b', T.nodeRel l s ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro s hs
    change -(3 * g.r₀ / 4) < T.nodeRel l s 1
    have h1 : |T.nodeRel l s 1| ≤ ‖T.nodeRel l s‖ := by
      have := PiLp.norm_apply_le (T.nodeRel l s) 1; rwa [Real.norm_eq_abs] at this
    have h2 := hd0 s hs
    have h3 := abs_le.1 (h1.trans h2)
    linarith
  have hdiff0 : ∀ s ∈ Icc a' b', DifferentiableAt ℝ (T.pl.uL 0 s) 0 ∧
      DifferentiableAt ℝ (T.pl.uL 0 s) (T.nodeRel l s) := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) (T.pl.t (k + 1)) := ⟨ha0.le.trans hs.1, hs.2.trans hbk.le⟩
    have hsm : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        (fun s y ↦ if T.pl.tIn 0 ≤ s then T.pl.uL 0 s y else 0) z.1 z.2 c)
        (Icc 0 (T.pl.t (k + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := fun c ↦
      (hsm0 c).congr fun z _ ↦ by simp only; split_ifs <;> rfl
    have hcut : (fun y ↦ if T.pl.tIn 0 ≤ s then T.pl.uL 0 s y else 0) = T.pl.uL 0 s := by
      funext y; rw [ite_eq_left (htIn0.trans hs'.1)]
    have hA := fun y hy ↦ fanBridge_E_rows_s_cyl_0_aux_diffAt hT1 hV (fun s y ↦
        if T.pl.tIn 0 ≤ s then T.pl.uL 0 s y else 0) hsm s hs' y hy
    refine ⟨?_, ?_⟩
    · have := hA 0 h0V; rwa [hcut] at this
    · have := hA _ (hdV s hs); rwa [hcut] at this
  have hdiffI : ∀ s ∈ Icc a' b', ∀ i ∈ Finset.Ico 1 l,
      DifferentiableAt ℝ (T.pl.uL i s) 0 ∧ DifferentiableAt ℝ (T.pl.uL i s) (T.nodeRel l s) := by
    intro s hs i hi
    obtain ⟨_, htia, hsmi⟩ := hsmI i hi
    have htis : T.pl.tIn i < T.pl.t (k + 1) := htia.trans (hab.trans hbk)
    have hs' : s ∈ Icc (T.pl.tIn i) (T.pl.t (k + 1)) := ⟨htia.le.trans hs.1, hs.2.trans hbk.le⟩
    have hsm : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        (fun s y ↦ if T.pl.tIn i ≤ s then T.pl.uL i s y else 0) z.1 z.2 c)
        (Icc (T.pl.tIn i) (T.pl.t (k + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := fun c ↦
      (hsmi c).congr fun z _ ↦ by simp only; split_ifs <;> rfl
    have hcut : (fun y ↦ if T.pl.tIn i ≤ s then T.pl.uL i s y else 0) = T.pl.uL i s := by
      funext y; rw [ite_eq_left hs'.1]
    have hA := fun y hy ↦ fanBridge_E_rows_s_cyl_0_aux_diffAt htis hV (fun s y ↦
        if T.pl.tIn i ≤ s then T.pl.uL i s y else 0) hsm s hs' y hy
    refine ⟨?_, ?_⟩
    · have := hA 0 h0V; rwa [hcut] at this
    · have := hA _ (hdV s hs); rwa [hcut] at this
  have main : ∀ i₁ j₁ : Fin 2,
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i₁) ((MgradLayers T l s) (e j₁))) (Icc a' b') ∧
      ∀ m ≤ n + 1, ∀ t ∈ Icc a' b',
        |iteratedDerivWithin m (fun s ↦ inner ℝ (e i₁) ((MgradLayers T l s) (e j₁)))
            (Icc a' b') t| ≤
          C₁ * (max 1 CU) ^ (m + (n + 1)) * (max 1 D₁) ^ (2 * (n + 1)) * (max 1 (δ₁ l)) ^ (2 * m) *
            (T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l + δ₁ l) * T.pl.Ufan lam k m *
            ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') + ∑ i ∈ Finset.Ico 1 l,
              (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * max (Lf i) 1 ^ m) := by
    intro i₁ j₁
    have ha₀0 : 0 ≤ (T.pl.t k + a') / 2 := by
      have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; linarith
    have ha₀a : (T.pl.t k + a') / 2 < a' := by linarith
    have ha₀k : T.pl.t k < (T.pl.t k + a') / 2 := by linarith
    have hb₀b : b' < (b' + T.pl.t (k + 1)) / 2 := by linarith
    have hb₀k : (b' + T.pl.t (k + 1)) / 2 < T.pl.t (k + 1) := by linarith
    have hsm0' : ∀ c' : Fin 2,
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn 0 ≤ z.1 then T.pl.uL 0 z.1 z.2 c' else 0)
        (Icc 0 ((b' + T.pl.t (k + 1)) / 2) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := fun c' ↦
      (hsm0 c').mono (Set.prod_mono (Icc_subset_Icc le_rfl hb₀k.le) subset_rfl)
    have hsmI' : ∀ i ∈ Finset.Ico 1 l, T.pl.tIn i ≤ (T.pl.t k + a') / 2 ∧
        ∀ c' : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          if T.pl.tIn i ≤ z.1 then T.pl.uL i z.1 (T.nodeRel i z.1 + z.2) c' else 0)
          (Icc ((T.pl.t k + a') / 2) ((b' + T.pl.t (k + 1)) / 2) ×ˢ
            Metric.ball (0 : R2) (2 * g.R₀)) := by
      intro i hi
      obtain ⟨hi1, hil⟩ := Finset.mem_Ico.1 hi
      obtain ⟨_, _, hsmi⟩ := hsmI i hi
      have htik : T.pl.tIn i ≤ T.pl.t k := by
        rw [show T.pl.tIn i = T.pl.t (i - 1) from rfl]; exact hSF.t_strictMono.monotone (by omega)
      obtain ⟨hαC, hα0, -, hαlt, -⟩ :=
        hD k hk lam hlam _ _ ha₀k (ha₀a.trans (hab.trans hb₀b)) hb₀k i hi1 (by omega)
            (fun h ↦ absurd h (by omega))
      refine ⟨htik.trans ha₀k.le, fun c' ↦ ?_⟩
      refine fanBridge_E_rows_s_asm_7_aux_shiftU T i c'
          ((hsmi c').mono (Set.prod_mono (Icc_subset_Icc (htik.trans ha₀k.le) hb₀k.le) subset_rfl))
          hαC ?_
      intro τ hτ; exact (hα0 τ hτ).trans_lt hαlt
    have hαI : ∀ i ∈ Finset.Ico 1 l, ContDiffOn ℝ ∞ (T.nodeRel i) (Icc a' b') ∧
        (∀ t ∈ Icc a' b', ‖T.nodeRel i t‖ < 1 / 6) ∧
        ∀ a, 1 ≤ a → a ≤ n + 1 → ∀ t ∈ Icc a' b',
          ‖iteratedDerivWithin a (T.nodeRel i) (Icc a' b') t‖ ≤ D₁ * T.pl.Ufan lam k a := by
      intro i hi
      obtain ⟨hi1, hil⟩ := Finset.mem_Ico.1 hi
      obtain ⟨hαC, hα0, -, hαlt, hαr⟩ :=
        hD k hk lam hlam a' b' hka hab hbk i hi1 (by omega) (fun h ↦ absurd h (by omega))
      refine ⟨hαC, fun t ht ↦ (hα0 t ht).trans_lt hαlt, fun a ha1 han t ht ↦
          (hαr a ha1 han t ht).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (hδ₁bd i).2 (zero_le_one.trans (hW1 a))
    refine hER T l i₁ j₁ ha₀0 ha₀a hab hb₀b hOK htIn0 hsm0' hsmI' B hB0 ?_ ?_ CU
        (fun m ↦ T.pl.Ufan lam k m) (hU lam k hlam) Ab hAb0
      (fun i ↦ max (Lf i) 1) hΛ1 ?_ ?_ D₁ hD₁0 hαI (T.nodeRel l) hdC _ (δ₁ l) hδ0pos hδ0lt hδ₁0
        hd0 hdrows _ ?_
    · intro p hp k' hk' t ht
      exact hrows0 p hp k' hk' t ⟨ha0.le.trans ht.1, (ht.2.trans_lt hbk).trans hTst⟩ i₁
    · intro i hi p hp k' hk' t ht
      obtain ⟨hi1, -⟩ := Finset.mem_Ico.1 hi
      exact hrowsI i hi1 p hp k' hk' t ⟨ha0.le.trans ht.1, (ht.2.trans_lt hbk).trans hTst⟩
          ((hsmI i hi).2.1.trans_le ht.1) i₁
    · intro p hp k' hk'; exact hdom0 p hp k' hk' _ (hW1 p)
    · intro i hi p hp k' hk'
      obtain ⟨hi1, -⟩ := Finset.mem_Ico.1 hi
      exact hdomI i hi1 p hp k' hk' _ (hW1 p)
    · intro s hs
      exact fanBridge_E_rows_s_cyl_0_aux_entrySplit T l s i₁ j₁ (hdiff0 s hs) (hdiffI s hs) hl1
  refine ⟨fanBridge_E_rows_s_cyl_1_aux_clmSmooth_inner (fun p q ↦ (main p q).1), fun i₁ j₁ ↦ ?_⟩
  intro m hm t ht
  refine ((main i₁ j₁).2 m hm t ht).trans ?_
  have hM1 : 1 ≤ max 1 D₁ := le_max_left _ _
  have hmaxδ : max 1 (δ₁ l) ≤ max 1 D₁ := max_le_max le_rfl hδ₁D
  have hpowδ : (max 1 (δ₁ l)) ^ (2 * m) ≤ (max 1 D₁) ^ (2 * (n + 1)) :=
    (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hmaxδ _).trans
      (pow_le_pow_right₀ hM1 (by omega))
  have hW0 : 0 ≤ T.pl.Ufan lam k m := zero_le_one.trans (hW1 m)
  have hbr0 : 0 ≤ (∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') + ∑ i ∈ Finset.Ico 1 l,
      (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * max (Lf i) 1 ^ m :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ hAb0 _ _)
      (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ hAb0 _ _)
        (pow_nonneg (zero_le_one.trans (hΛ1 i)) _))
  have hCU0' : 0 ≤ C₁' * (max 1 CU) ^ m :=
    mul_nonneg hC₁'0 (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have hsplit : C₁ * (max 1 CU) ^ (m + (n + 1)) * (max 1 D₁) ^ (2 * (n + 1)) =
      C₁' * (max 1 CU) ^ m := by rw [hC₁', pow_add]; ring
  have hδ00 : 0 ≤ T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l + δ₁ l :=
    add_nonneg hδ0pos.le hδ₁0
  have hδsum : T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l + δ₁ l ≤
      T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l + δ₁ l := le_rfl
  have hB := hBB k hk l hl1 hlk m hm
  have hP0 : 0 ≤ (max 1 D₁) ^ (2 * (n + 1)) := pow_nonneg (zero_le_one.trans hM1) _
  calc C₁ * (max 1 CU) ^ (m + (n + 1)) * (max 1 D₁) ^ (2 * (n + 1)) * (max 1 (δ₁ l)) ^ (2 * m) *
        (T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l + δ₁ l) * T.pl.Ufan lam k m *
        ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') + ∑ i ∈ Finset.Ico 1 l,
          (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * max (Lf i) 1 ^ m)
      = (C₁' * (max 1 CU) ^ m * (T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l + δ₁ l) *
          ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') + ∑ i ∈ Finset.Ico 1 l,
            (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * max (Lf i) 1 ^ m)) *
          (max 1 (δ₁ l)) ^ (2 * m) * T.pl.Ufan lam k m := by rw [← hsplit]; ring
    _ ≤ (C₁' * (max 1 CU) ^ m *
          (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * T.gaugeL Cg l + δ₁ l) *
          ((∑ k' ∈ Finset.range (2 * n + 5), Ab 0 k') + ∑ i ∈ Finset.Ico 1 l,
            (∑ k' ∈ Finset.range (2 * n + 5), Ab i k') * max (Lf i) 1 ^ m)) *
          (max 1 D₁) ^ (2 * (n + 1)) * T.pl.Ufan lam k m := by
        apply mul_le_mul_of_nonneg_right _ hW0
        apply mul_le_mul _ hpowδ (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
        · exact mul_nonneg (mul_nonneg hCU0' (hδ00.trans hδsum)) hbr0
        apply mul_le_mul_of_nonneg_right _ hbr0
        exact mul_le_mul_of_nonneg_left hδsum hCU0'
    _ ≤ (Cfin * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k)) * (max 1 D₁) ^ (2 * (n + 1)) *
        T.pl.Ufan lam k m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hP0) hW0
    _ = _ := by ring

/-- The rows of the fan bridge: on stage windows, `MgradLayers` and `MgradG` are smooth with
weighted rows of sizes `C ψ₀ varpiS` and `C ψ₀² A_grad`. -/
theorem fanBridge_E_rows (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (n : ℕ) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n)
    (Ψ X : ℕ → ℝ)
    (hbase : ∀ j' ≤ n + 1, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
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
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hxcRows : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X j')
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k n) :
    (∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (fun u ↦ -inner ℝ (unitVec (T.pl.xiN k u))
        (((T.nbg k u).D u - T.pl.Dlt k u) (perp (unitVec (T.pl.xiN k u))))) (Icc (T.pl.t k)
          (T.pl.t (k + 1)))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ MgradLayers T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (n + 1)
          (fun s ↦ inner ℝ (e i₁) ((MgradLayers T l s) (e j₁))) (Icc a' b')) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k →
        ContDiffOn ℝ ∞ (fun s ↦ MgradG T l s) (Icc a' b') ∧ ∀ i₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l a')
          (fun m ↦ T.pl.Ufan lam k m) (n + 1)
          (fun s ↦ inner ℝ (e i₁) (MgradG T l s)) (Icc a' b')) := by
  classical
  obtain ⟨Csr, hCsr0, hSR⟩ := hsiteRows
  have hbase' : ∀ j' ≤ n + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal C := by
    intro j' hj' k
    refine ⟨max (CbaseRT Pr g b κc T Ψ X j' k) 0, le_max_right _ _, fun t ht ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hbase j' hj' k t ht
    have hm : ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k) ≤
        ENNReal.ofReal (max (CbaseRT Pr g b κc T Ψ X j' k) 0) :=
      ENNReal.ofReal_le_ofReal (le_max_left _ _)
    exact ⟨h1.trans hm, h2.trans hm, fun i ↦ (h3 i).trans hm⟩
  have hxcRows' : ∀ j' ≤ n + 1, ∃ X' : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X' :=
    fun j' hj' ↦ ⟨X j', fun t ht ↦ hxcRows j' hj' t ht⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    exact fanBridge_E_rows_s_cyl_1_aux_eSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ k hk
      (fanBridge_E_rows_s_asm_7_aux_relSmall NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle k hk
        k hk (Nat.le_succ k))
  · exact fanBridge_E_rows_s_cyl_0_aux_conj2 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hcore n hsites
        hbase' Csr hCsr0 hSR
  · exact fanBridge_E_rows_s_asm_6_aux_conj3 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hcore n hsites
        hbase' hxc hxcRows' Csr hCsr0 hSR

end SolutionConstruction
end Ring
end EulerBlowup
