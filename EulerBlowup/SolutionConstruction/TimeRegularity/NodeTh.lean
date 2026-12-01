/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import EulerBlowup.SolutionConstruction.LayerRows.BaseFields.BaseRows
import EulerBlowup.SolutionConstruction.LayerRows.FanBridgeRows
import EulerBlowup.SolutionConstruction.LayerRows.FanBridgeRows.SlabRows
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsWired

public import EulerBlowup.SolutionConstruction.TimeRegularity.NodeTh.RelativeNode
public import EulerBlowup.Layer.TimeRates.CoMovingBall

/-!
# Node rows of the older swirl

The swirl of every older layer, read at the node of a newer one, has time rows
(`nodeTh_rows_ring`): it is smooth on each stage with weighted bound `C thetaPark_i` for the fan
weights `Ufan`. The proof transports rows along the node path
(`nodeTh_rows_ring_s_asm_7_aux_transport`) and treats the layers below a fixed one by crude bounds
and the later ones by the structured bounds (`nodeTh_rows_ring_s_asm_7_aux_mainCrude`,
`nodeTh_rows_ring_s_asm_7_aux_mainStr`). The rows of the relative node position `nodeRel_rows_zero`
are in `EulerBlowup.SolutionConstruction.TimeRegularity.NodeTh.RelativeNode`.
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
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- The older layer swirl `θL i` read at the node of layer `l > i` is smooth on each stage. -/
private theorem nodeTh_rows_ring_s_asm_7_aux_smooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (n : ℕ) {Csr : ℝ} (hCsr : 0 ≤ Csr)
    (hSR : ∀ k, 1 ≤ k → SiteRowsRing Cg T Csr k n)
    (k : ℕ) (hk : 1 ≤ k) {a' b' : ℝ} (hka : T.pl.t k < a') (hab : a' < b')
    (hbk : b' < T.pl.t (k + 1))
    (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ k) (i : ℕ) (hil : i < l) :
    ContDiffOn ℝ ∞ (fun s ↦ T.pl.θL i s (T.nodeRel l s)) (Icc a' b') := by
  classical
  have hCrle := hΘ.crle
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨ha0, hTst, -, htIn0, -, hsmI, -, -⟩ :=
    fanBridge_E_rows_s_asm_7_aux_stage NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle k hk k le_rfl hka
      hbk l (by omega)
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  have hk0 : 0 ≤ T.pl.t k := by rw [← ht0]; exact hSF.t_strictMono.monotone (Nat.zero_le k)
  have htIn : T.pl.tIn l ≤ T.pl.t k := by
    rw [show T.pl.tIn l = T.pl.t (l - 1) from rfl]; exact hSF.t_strictMono.monotone (by omega)
  have hdC : ContDiffOn ℝ ∞ (T.nodeRel l) (Icc a' b') :=
    (by
      have hCrle := hΘ.crle
      have hN1 : ∀ i, 1 ≤ i → 1 ≤ T.pl.N i := by
        intro i hi
        have h := (Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle i hi).1
        have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
        exact he1.trans h
      have hgL0 : ∀ i, 1 ≤ i → 0 ≤ T.gaugeL Cg i := by
        intro i hi
        have hNiP : T.pl.N i = (T.pl.P i).N := by simp [Tower.TowerData.N]; omega
        change 0 ≤ (T.pl.P i).gauge _
        unfold Layer.LayerParams.gauge
        exact Real.rpow_nonneg (Real.log_nonneg (by rw [← hNiP]; exact hN1 i hi)) _
      have hU0 : ∀ l' k' a', l' ≤ k' → 0 ≤ T.pl.Ufan l' k' a' :=
          fun l' k' a' h ↦
            ((SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_pos l' k' a' h).le
      exact (fanBridge_E_rows_s_cyl_1_aux_dispRows T (hSR k hk) hCsr hN1 hgL0 hU0 hTst hk0 hΘ.node
            hΘ.xc l (by omega) htIn hka hab hbk
        (fun h ↦ absurd h (by omega))).1)
  have hT1 : 0 < T.pl.t (k + 1) := ha0.trans (hab.trans hbk)
  obtain ⟨thr4, Kc9, hKc9, hNring⟩ := hΘ.nring
  have key : ∃ t₀ : ℝ, t₀ < a' ∧ T.pl.tIn i ≤ t₀ ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn i ≤ z.1 then T.pl.θL i z.1 z.2 else 0)
        (Icc t₀ (T.pl.t (k + 1)) ×ˢ univ) := by
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨0, ha0, htIn0, ?_⟩
      have h :=
        (fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT (T.pl.t (k + 1)) hT1 hTst).1
      refine h.congr fun z hz ↦ ?_
      have hz1 : 0 ≤ z.1 := (mem_prod.1 hz).1.1
      simp only [ite_eq_left (htIn0.trans hz1)]
    · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 hi0
      have hi : i ∈ Finset.Ico 1 l := Finset.mem_Ico.2 ⟨hi1, hil⟩
      obtain ⟨-, htia, -⟩ := hsmI i hi
      refine ⟨T.pl.tIn i, htia, le_rfl, ?_⟩
      have h := (fanBridge_layer_cut NStar Cr Cg thr4 Kc9 hKc9 hNring hΘ.cg K hK χ₀ hχ η hΘ.cutR
        T hT hΘ i hi1 (k + 1) (by omega) (by omega)).1
      exact h.mono (prod_mono Icc_subset_Iic_self le_rfl)
  obtain ⟨t₀, ht₀a, ht₀i, hF⟩ := key
  have hφ : ContDiffOn ℝ ∞ (fun s ↦ ((s, T.nodeRel l s) : ℝ × R2)) (Icc a' b') :=
    contDiffOn_id.prodMk hdC
  have hmaps : MapsTo (fun s ↦ ((s, T.nodeRel l s) : ℝ × R2)) (Icc a' b')
      (Icc t₀ (T.pl.t (k + 1)) ×ˢ univ) :=
    fun s hs ↦ mk_mem_prod ⟨ht₀a.le.trans hs.1, hs.2.trans hbk.le⟩ (mem_univ _)
  have hcomp := hF.comp hφ hmaps
  refine hcomp.congr fun s hs ↦ ?_
  change T.pl.θL i s (T.nodeRel l s) =
      (fun z : ℝ × R2 ↦ if T.pl.tIn i ≤ z.1 then T.pl.θL i z.1 z.2 else 0) (s, T.nodeRel l s)
  simp only [ite_eq_left (ht₀i.trans (ht₀a.le.trans hs.1))]

/-- On the disc of radius `2 N^(-2+2β) P` the swirl layer is at most `65 thetaPark` after the burn
in, and its mixed derivatives are at most `thetaPark L^a N^(b+β/8)`. -/
private theorem nodeTh_rows_ring_s_asm_7_aux_thrSpec (Cg : ℝ → ℝ) (β : ℝ) (hCg : 0 ≤ Cg β)
    {p : Layer.LayerParams} (hpβ : p.β = β) (hN : Layer.NthrNodeThRing g Pr Cg β ≤ p.N)
    {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
    (K : Layer.S4Const) (Nprev : ℝ)
    (hH : Layer.RecipeHyp p R K Nprev (Cg β)) (hA : Layer.AmpBound p R)
    (jt : ℕ) (L : ℝ) (hBT : Layer.BgTimeDataRing κ p B K jt L) (hjt : jt ≤ p.m0) (hNL : Nprev ≤ L)
    (t₁ : ℝ) (ht₁ : B.tIn + Nprev⁻¹ ≤ t₁) (ht₁τ : t₁ < B.τ) :
    (∀ s ∈ Icc t₁ B.τ, ∀ y ∈ Metric.closedBall (0 : R2) (2 * p.N ^ (-2 + 2 * p.β) * p.gauge (Cg β)),
        |Layer.gamLayer Pr p R Nprev s y| ≤ 65 * p.thetaPark) ∧
    ∀ a ≤ jt + 1, ∀ b ≤ jt + 2, ∀ s ∈ Icc t₁ B.τ,
      Analysis.cnormOn (Metric.closedBall (0 : R2) (2 * p.N ^ (-2 + 2 * p.β) * p.gauge (Cg β))) b
          (fun y ↦ iteratedDerivWithin a (fun s' ↦
            Layer.gamLayer Pr p R Nprev s' y) (Icc t₁ B.τ) s) ≤
        ENNReal.ofReal (p.thetaPark * L ^ a * p.N ^ ((b : ℝ) + p.β / 8)) := by
  have hmax : max (Cg β) 0 = Cg β := max_eq_left hCg
  have h0 := Classical.choose_spec (Layer.nodeTh_thr_ring g Pr β (max (Cg β) 0) (le_max_right _ _))
  have hN' : Classical.choose (Layer.nodeTh_thr_ring g Pr β (max (Cg β) 0) (le_max_right _ _)) ≤
      p.N := by
    simpa only [Layer.NthrNodeThRing] using hN
  have h1 := h0 p hpβ hN' R K Nprev (by rw [hmax]; exact hH) hA jt L hBT hjt hNL t₁ ht₁ ht₁τ
  rw [hmax] at h1
  exact h1

/-- Time rows of `F(s, α(s))` from the rows of `F` and of the path `α`. -/
private theorem nodeTh_rows_ring_s_asm_7_aux_transport (j : ℕ)
    {a b : ℝ} (hab : a < b) (F : ℝ → R2 → ℝ) (α : ℝ → R2) (ρ : ℝ) (hρ : 0 < ρ)
    (hF : Layer.EnvSmooth (Icc a b) F) (hα : ContDiffOn ℝ ∞ α (Icc a b))
    (hαρ : ∀ s ∈ Icc a b, ‖α s‖ < 3 * ρ / 4)
    (Kw : ℝ) (Wt : ℕ → ℝ) (hW : Kit.Weight.SubMult Kw Wt) (hW1 : ∀ m, 1 ≤ Wt m)
    (θ N Nε CΘ : ℝ) (hθ : 0 ≤ θ) (hN : 1 ≤ N) (hNε : 1 ≤ Nε) (hCΘ : 0 ≤ CΘ)
    (h0 : ∀ s ∈ Icc a b, ∀ y ∈ Metric.closedBall (0 : R2) ρ, |F s y| ≤ 65 * θ)
    (hq : ∀ q, 1 ≤ q → q ≤ j + 1 → ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.closedBall (0 : R2) ρ) q (fun y ↦
        iteratedDerivWithin 0 (fun s ↦ F s y) (Icc a b) t) ≤
        ENNReal.ofReal (θ * N ^ q * Nε))
    (hp : ∀ p, 1 ≤ p → p ≤ j + 1 → ∀ q ≤ j + 1, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.closedBall (0 : R2) ρ) q (fun y ↦
        iteratedDerivWithin p (fun s ↦ F s y) (Icc a b) t) ≤
        ENNReal.ofReal (CΘ * θ * N ^ q * Wt p))
    (Y : ℝ) (hY : 0 ≤ Y) (hYr : ∀ l, 1 ≤ l → l ≤ j + 1 →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Y * Wt l)
    (m : ℕ) (hm : m ≤ j + 1) (t : ℝ) (ht : t ∈ Icc a b) :
    |iteratedDerivWithin m (fun s ↦ F s (α s)) (Icc a b) t| ≤
      ((j : ℝ) + 4) ^ (j + 1) * θ *
        (65 + (m + 1) * CΘ + m * (Nε + CΘ) * (∑ q ∈ Finset.Icc 1 m, (N * Y) ^ q)) *
        (max 1 Y) ^ m * (max 1 Kw) ^ m * Wt m := by
  classical
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hNε0 : 0 ≤ Nε := zero_le_one.trans hNε
  set A : ℕ → ℕ → ℝ := fun p q ↦
      if p = 0 then (if q = 0 then 65 * θ else θ * N ^ q * Nε) else CΘ * θ * N ^ q with hA
  have hA0 : ∀ p q, 0 ≤ A p q := by
    intro p q; simp only [hA]; split_ifs <;> positivity
  have hVo : IsOpen (Metric.ball (0 : R2) ρ) := Metric.isOpen_ball
  have hWo : IsOpen (Metric.ball (0 : R2) (ρ / 4)) := Metric.isOpen_ball
  have hVW : ∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) (ρ / 4), x + α s ∈
      Metric.ball (0 : R2) ρ := by
    intro s hs x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    calc ‖x + α s‖ ≤ ‖x‖ + ‖α s‖ := norm_add_le _ _
      _ < ρ / 4 + 3 * ρ / 4 := add_lt_add hx (hαρ s hs)
      _ = ρ := by ring
  have hFV : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ Metric.ball (0 : R2) ρ) :=
    hF.mono (prod_mono le_rfl (subset_univ _))
  have hsub : Metric.ball (0 : R2) ρ ⊆ Metric.closedBall (0 : R2) ρ := Metric.ball_subset_closedBall
  have hrows : ∀ p ≤ j + 1, ∀ k ≤ 0 + (j + 1), ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) ρ) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k * Wt p) := by
    intro p hp' k hk t ht
    refine (Analysis.cnormOn_mono_set hsub k _).trans ?_
    rcases Nat.eq_zero_or_pos p with hp0 | hp1
    · subst hp0
      rcases Nat.eq_zero_or_pos k with hk0 | hk1
      · subst hk0
        have hA00 : A 0 0 = 65 * θ := by simp [hA]
        rw [hA00]
        refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)
        subst hw0
        simp only [iteratedPartialDeriv_word, iteratedDerivWithin_zero]
        exact (h0 t ht x hx).trans (le_mul_of_one_le_right (by positivity) (hW1 0))
      · have hA0k : A 0 k = θ * N ^ k * Nε := by simp [hA, Nat.pos_iff_ne_zero.1 hk1]
        rw [hA0k]
        exact (hq k hk1 (by omega) t ht).trans
            (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity) (hW1 0)))
    · have hApk : A p k = CΘ * θ * N ^ k := by simp [hA, Nat.pos_iff_ne_zero.1 hp1]
      rw [hApk]
      exact hp p hp1 hp' k (by omega) t ht
  have hE := rowTransportW_ring (j + 1) 0 hab F α (Metric.ball (0 : R2) ρ)
      (Metric.ball (0 : R2) (ρ / 4)) hVo hWo hVW hFV hα Kw Wt hW A hA0
    hrows Y hY hYr m hm 0 le_rfl t ht
  simp only [zero_add] at hE
  have hNY0 : 0 ≤ N * Y := mul_nonneg hN0 hY
  set S₁ : ℝ := ∑ q ∈ Finset.Icc 1 m, (N * Y) ^ q with hS₁
  have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun q _ ↦ pow_nonneg hNY0 _
  have hsharp0 : 0 ≤ A m 0 + ∑ p ∈ Finset.range m, ∑ q ∈ Finset.Icc 1 (m - p), A p q * Y ^ q :=
    add_nonneg (hA0 _ _) (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg (hA0 _ _) (pow_nonneg hY _))
  have hpos : 0 ≤ (((j + 1 : ℕ) : ℝ) + 3) ^ (j + 1) * (A m 0 + ∑ p ∈ Finset.range m,
      ∑ q ∈ Finset.Icc 1 (m - p), A p q * Y ^ q) *
      (max 1 Y) ^ m * (max 1 Kw) ^ m * Wt m := by
    have := hW1 m; positivity
  have hval := Evolution.abs_iterPartial_le_of_cnormOn hpos hE [] (by simp) 0
      (Metric.mem_ball_self (by positivity))
  simp only [iteratedPartialDeriv_word, zero_add] at hval
  refine hval.trans ?_
  have hAm0 : A m 0 ≤ 65 * θ + ((m : ℝ) + 1) * CΘ * θ := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · subst hm0; simp only [hA, ↓reduceIte, CharP.cast_eq_zero, zero_add, one_mul,
          le_add_iff_nonneg_right]; positivity
    · have : A m 0 = CΘ * θ * N ^ 0 := by simp [hA, Nat.pos_iff_ne_zero.1 hm1]
      rw [this, pow_zero, mul_one]
      nlinarith [mul_nonneg hCΘ hθ]
  have hApq : ∀ p q, 1 ≤ q → A p q ≤ (Nε + CΘ) * θ * N ^ q := by
    intro p q hq1
    have hq0 : q ≠ 0 := by omega
    rcases Nat.eq_zero_or_pos p with hp0 | hp1
    · subst hp0
      have : A 0 q = θ * N ^ q * Nε := by simp [hA, hq0]
      rw [this]; nlinarith [mul_nonneg hCΘ hθ, pow_nonneg hN0 q,
          mul_nonneg (mul_nonneg hCΘ hθ) (pow_nonneg hN0 q)]
    · have : A p q = CΘ * θ * N ^ q := by simp [hA, Nat.pos_iff_ne_zero.1 hp1]
      rw [this]; nlinarith [mul_nonneg hNε0 hθ, pow_nonneg hN0 q,
          mul_nonneg (mul_nonneg hNε0 hθ) (pow_nonneg hN0 q)]
  have hinner : ∀ p ∈ Finset.range m, ∑ q ∈ Finset.Icc 1 (m - p), A p q * Y ^ q ≤
      (Nε + CΘ) * θ * S₁ := by
    intro p _
    calc ∑ q ∈ Finset.Icc 1 (m - p), A p q * Y ^ q ≤ ∑ q ∈ Finset.Icc 1 m, A p q * Y ^ q := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le m p))
          intro q _ _; exact mul_nonneg (hA0 _ _) (pow_nonneg hY _)
      _ ≤ ∑ q ∈ Finset.Icc 1 m, (Nε + CΘ) * θ * (N * Y) ^ q := by
          apply Finset.sum_le_sum; intro q hq
          have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
          rw [mul_pow]
          calc A p q * Y ^ q ≤ ((Nε + CΘ) * θ * N ^ q) * Y ^ q := mul_le_mul_of_nonneg_right
                (hApq p q hq1) (pow_nonneg hY _)
            _ = (Nε + CΘ) * θ * (N ^ q * Y ^ q) := by ring
      _ = (Nε + CΘ) * θ * S₁ := by rw [hS₁, Finset.mul_sum]
  have hsharp : A m 0 + ∑ p ∈ Finset.range m, ∑ q ∈ Finset.Icc 1 (m - p), A p q * Y ^ q ≤
      θ * (65 + ((m : ℝ) + 1) * CΘ + (m : ℝ) * (Nε + CΘ) * S₁) := by
    have h1 : ∑ p ∈ Finset.range m, ∑ q ∈ Finset.Icc 1 (m - p), A p q * Y ^ q ≤
        (m : ℝ) * ((Nε + CΘ) * θ * S₁) := by
      calc ∑ p ∈ Finset.range m, ∑ q ∈ Finset.Icc 1 (m - p), A p q * Y ^ q ≤ ∑ _ ∈ Finset.range m,
            (Nε + CΘ) * θ * S₁ :=
            Finset.sum_le_sum hinner
        _ = (m : ℝ) * ((Nε + CΘ) * θ * S₁) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc A m 0 + ∑ p ∈ Finset.range m, ∑ q ∈ Finset.Icc 1 (m - p), A p q * Y ^ q
        ≤ (65 * θ + ((m : ℝ) + 1) * CΘ * θ) + (m : ℝ) * ((Nε + CΘ) * θ * S₁) := add_le_add hAm0 h1
      _ = θ * (65 + ((m : ℝ) + 1) * CΘ + (m : ℝ) * (Nε + CΘ) * S₁) := by ring
  have hjc : (((j + 1 : ℕ) : ℝ) + 3) ^ (j + 1) = ((j : ℝ) + 4) ^ (j + 1) := by push_cast; ring
  have hrest0 : 0 ≤ (max 1 Y) ^ m * (max 1 Kw) ^ m * Wt m := by have := hW1 m; positivity
  have hjc0 : 0 ≤ ((j : ℝ) + 4) ^ (j + 1) := by positivity
  calc (((j + 1 : ℕ) : ℝ) + 3) ^ (j + 1) * (A m 0 + ∑ p ∈ Finset.range m,
        ∑ q ∈ Finset.Icc 1 (m - p), A p q * Y ^ q) *
        (max 1 Y) ^ m * (max 1 Kw) ^ m * Wt m
      = ((j : ℝ) + 4) ^ (j + 1) * (A m 0 + ∑ p ∈ Finset.range m,
        ∑ q ∈ Finset.Icc 1 (m - p), A p q * Y ^ q) *
        ((max 1 Y) ^ m * (max 1 Kw) ^ m * Wt m) := by rw [hjc]; ring
    _ ≤ ((j : ℝ) + 4) ^ (j + 1) * (θ * (65 + ((m : ℝ) + 1) * CΘ + (m : ℝ) * (Nε + CΘ) * S₁)) *
        ((max 1 Y) ^ m * (max 1 Kw) ^ m * Wt m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsharp hjc0) hrest0
    _ = ((j : ℝ) + 4) ^ (j + 1) * θ * (65 + (m + 1) * CΘ + m * (Nε + CΘ) * S₁) * (max 1 Y) ^ m *
        (max 1 Kw) ^ m * Wt m := by ring

/-- Crude time rows of `θL i (s, d(s))` along a path `d` with rows `δ₁ W l`. -/
private theorem nodeTh_rows_ring_s_asm_7_aux_crudeVal (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : Tower.TowerData g κc Pr) (i : ℕ) {a₀ b₀ a' b' : ℝ}, 0 ≤ a₀ → a₀ < a' →
    a' < b' → b' < b₀ →
    T.pl.tIn i ≤ a₀ →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn i ≤ z.1 then T.pl.θL i z.1 z.2 else 0)
      (Icc a₀ b₀ ×ˢ univ) →
    ∀ (B : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ B p k) →
    (∀ p ≤ n + 1, ∀ k ≤ n + 2, ∀ t ∈ Icc a' b',
      Analysis.cnorm k (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if T.pl.tIn i ≤ τ then T.pl.θL i τ y else 0) t) ≤
        ENNReal.ofReal (B p k)) →
    ∀ (Kw : ℝ) (W : ℕ → ℝ), Kit.Weight.SubMult Kw W → (∀ p, 1 ≤ W p) →
    ∀ (d : ℝ → R2), ContDiffOn ℝ ∞ d (Icc a' b') → ∀ (δ₀ δ₁ : ℝ), 0 < δ₀ → δ₀ < 1 / 6 → 0 ≤ δ₁ →
    (∀ t ∈ Icc a' b', ‖d t‖ ≤ δ₀) →
    (∀ l, 1 ≤ l → l ≤ n + 1 → ∀ t ∈ Icc a' b', ‖iteratedDerivWithin l d (Icc a' b') t‖ ≤ δ₁ * W l) →
    ∀ m ≤ n + 1, ∀ t ∈ Icc a' b',
      |iteratedDerivWithin m (fun s ↦ T.pl.θL i s (d s)) (Icc a' b') t| ≤
        C * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m + 1) * (∑ p ∈ Finset.range (n + 2),
          ∑ k ∈ Finset.range (n + 3), B p k) * W m := by
  classical
  obtain ⟨C1, hC10, hL⟩ := fanBridge_E_rows_s_asm_3_aux_E1p (n + 1)
  refine ⟨2 * C1 + 1, by positivity, ?_⟩
  intro T i a₀ b₀ a' b' h₀ ha hab hb htIn hjs B hB0 hrows Kw W hW hW1 d hd δ₀ δ₁ hδ₀ hδ6 hδ₁
      hd0 hd1 m hm t ht
  have hW0 : ∀ p, 0 ≤ W p := fun p ↦ (hW.pos p).le
  set G : ℝ → R2 → ℝ := fun τ y ↦ if T.pl.tIn i ≤ τ then T.pl.θL i τ y else 0 with hGdef
  have hwin : Icc a' b' ×ˢ (univ : Set R2) ⊆ Icc a₀ b₀ ×ˢ univ :=
    prod_mono (Icc_subset_Icc ha.le hb.le) le_rfl
  have hGw : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc a' b' ×ˢ univ) := hjs.mono hwin
  have hsliceAt : ∀ x : R2, ∀ t ∈ Icc a' b', ContDiffAt ℝ ∞ (fun s ↦ G s x) t := by
    intro x t ht
    have hφ : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s, x) : ℝ × R2)) := contDiff_id.prodMk contDiff_const
    have hmem : Icc a₀ b₀ ×ˢ (univ : Set R2) ∈ 𝓝 ((t, x) : ℝ × R2) := by
      apply prod_mem_nhds (Icc_mem_nhds (ha.trans_le ht.1) (lt_of_le_of_lt ht.2 hb)) univ_mem
    exact (hjs.contDiffAt hmem).comp t hφ.contDiffAt
  have hwrows : ∀ p ≤ n + 1, ∀ k ≤ n + 1 + 1, ∀ t ∈ Icc a' b',
      Analysis.cnormOn (Metric.ball (0 : R2) 1) k (fun x ↦
        iteratedDerivWithin p (fun s ↦ G s x) (Icc a' b') t) ≤
        ENNReal.ofReal ((∑ p' ∈ Finset.range (n + 2), B p' k) * W p) := by
    intro p hp k hk t ht
    have heq : (fun x ↦ iteratedDerivWithin p (fun s ↦ G s x) (Icc a' b') t) =
        SolutionConstruction.Designed.dtj p G t := by
      funext x
      exact fanBridge_E_rows_s_asm_6_aux_IciIcc (h₀.trans ha.le) hab (fun s ↦ G s x)
          (hsliceAt x) p t ht
    rw [heq]
    refine (Analysis.cnormOn_mono_set (subset_univ _) _ _).trans ?_
    rw [Analysis.cnormOn_univ]
    refine (hrows p hp k (by omega) t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : B p k ≤ ∑ p' ∈ Finset.range (n + 2), B p' k :=
      Finset.single_le_sum (f := fun p' ↦ B p' k) (fun p' _ ↦ hB0 p' k)
        (Finset.mem_range.2 (by omega))
    exact h1.trans (le_mul_of_one_le_right (Finset.sum_nonneg fun p' _ ↦ hB0 p' k) (hW1 p))
  obtain ⟨-, hbd⟩ := hL hab G d 1 one_pos hGw hd Kw W hW (fun k ↦
      ∑ p' ∈ Finset.range (n + 2), B p' k)
    (fun k ↦ Finset.sum_nonneg fun p' _ ↦ hB0 p' k) hwrows δ₀ δ₁ hδ₀ (by linarith) hδ₁ hd0 hd1
  have hsite : |iteratedDerivWithin m (fun s ↦ G s 0) (Icc a' b') t| ≤
      (∑ p ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 3), B p k) * W m := by
    have heq : iteratedDerivWithin m (fun s ↦ G s 0) (Icc a' b') t =
        SolutionConstruction.Designed.dtj m G t 0 :=
      fanBridge_E_rows_s_asm_6_aux_IciIcc (h₀.trans ha.le) hab (fun s ↦ G s 0) (hsliceAt 0) m t ht
    rw [heq]
    have h1 := Analysis.abs_iterPartial_le_of_cnorm_le (hB0 m 0) (hrows m hm 0 (by omega) t ht)
        [] (by simp) 0
    simp only [iteratedPartialDeriv_word] at h1
    refine h1.trans ?_
    have h2 : B m 0 ≤ ∑ p ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 3), B p k :=
      (Finset.single_le_sum (f := fun k ↦ B m k) (fun k _ ↦ hB0 m k)
        (Finset.mem_range.2 (by omega))).trans
        (Finset.single_le_sum (f := fun p ↦ ∑ k ∈ Finset.range (n + 3), B p k) (fun p _ ↦
          Finset.sum_nonneg fun k _ ↦ hB0 p k)
          (Finset.mem_range.2 (by omega)))
    exact h2.trans (le_mul_of_one_le_right (Finset.sum_nonneg fun p _ ↦
        Finset.sum_nonneg fun k _ ↦ hB0 p k) (hW1 m))
  have hEq : EqOn (fun s ↦ T.pl.θL i s (d s)) (fun s ↦ (G s (d s) - G s 0) + G s 0)
      (Icc a' b') := by
    intro s hs
    have hs' : T.pl.tIn i ≤ s := htIn.trans (ha.le.trans hs.1)
    change T.pl.θL i s (d s) = (G s (d s) - G s 0) + G s 0
    simp only [hGdef, ite_eq_left hs']; ring
  rw [iteratedDerivWithin_congr hEq ht]
  have hdiffS : ContDiffOn ℝ ∞ (fun s ↦ G s (d s) - G s 0) (Icc a' b') :=
    (hL hab G d 1 one_pos hGw hd Kw W hW (fun k ↦ ∑ p' ∈ Finset.range (n + 2), B p' k)
      (fun k ↦ Finset.sum_nonneg fun p' _ ↦ hB0 p' k) hwrows δ₀ δ₁ hδ₀ (by linarith) hδ₁ hd0 hd1).1
  have hsiteS : ContDiffOn ℝ ∞ (fun s ↦ G s 0) (Icc a' b') := by
    have hφ : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc a' b') :=
      (contDiffOn_id.prodMk contDiffOn_const)
    exact hGw.comp hφ fun s hs ↦ mk_mem_prod hs (mem_univ _)
  have huniq : UniqueDiffOn ℝ (Icc a' b') := uniqueDiffOn_Icc hab
  have hc1 : ContDiffWithinAt ℝ (m : ℕ) (fun s ↦ G s (d s) - G s 0) (Icc a' b') t :=
    (hdiffS.contDiffWithinAt ht).of_le (by exact_mod_cast le_top)
  have hc2 : ContDiffWithinAt ℝ (m : ℕ) (fun s ↦ G s 0) (Icc a' b') t :=
    (hsiteS.contDiffWithinAt ht).of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_fun_add ht huniq hc1 hc2]
  refine (abs_add_le _ _).trans ?_
  have hS0 : 0 ≤ ∑ p ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 3), B p k :=
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun k _ ↦ hB0 p k
  have hsumA : ∑ k ∈ Finset.range (n + 1 + 2), ∑ p' ∈ Finset.range (n + 2), B p' k ≤
      ∑ p ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 3), B p k := by
    rw [Finset.sum_comm]
  have hKw1 : 1 ≤ (max 1 Kw) ^ m := one_le_pow₀ (le_max_left _ _)
  have hm1 : 1 ≤ (max 1 δ₁) ^ (2 * m + 1) := one_le_pow₀ (le_max_left _ _)
  have hδsum : δ₀ + δ₁ ≤ 2 * max 1 δ₁ := by grind
  calc |iteratedDerivWithin m (fun s ↦ G s (d s) - G s 0) (Icc a' b') t| +
        |iteratedDerivWithin m (fun s ↦ G s 0) (Icc a' b') t|
      ≤ C1 * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (∑ k ∈ Finset.range (n + 1 + 2),
        ∑ p' ∈ Finset.range (n + 2), B p' k) * (δ₀ + δ₁) * W m
        + (∑ p ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 3), B p k) * W m :=
          add_le_add (hbd m hm t ht) hsite
    _ ≤ C1 * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m) * (∑ p ∈ Finset.range (n + 2),
        ∑ k ∈ Finset.range (n + 3), B p k) * (2 * max 1 δ₁) * W m
        + (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m + 1) * (∑ p ∈ Finset.range (n + 2),
          ∑ k ∈ Finset.range (n + 3), B p k) * W m := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ (hW0 m)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsumA (by positivity)) hδsum (by linarith)
              (by positivity)
        · calc (∑ p ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 3), B p k) * W m
              = 1 * 1 * (∑ p ∈ Finset.range (n + 2),
                ∑ k ∈ Finset.range (n + 3), B p k) * W m := by ring
            _ ≤ (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m + 1) * (∑ p ∈ Finset.range (n + 2),
                ∑ k ∈ Finset.range (n + 3), B p k) * W m := by
                apply mul_le_mul_of_nonneg_right _ (hW0 m)
                exact mul_le_mul_of_nonneg_right
                    (mul_le_mul hKw1 hm1 zero_le_one (by positivity)) hS0
    _ = (2 * C1 + 1) * (max 1 Kw) ^ m * (max 1 δ₁) ^ (2 * m + 1) * (∑ p ∈ Finset.range (n + 2),
        ∑ k ∈ Finset.range (n + 3), B p k) * W m := by
        ring

/-- The older swirls `θL i` with `i` below a fixed layer have weighted bound `C thetaPark_i` at the
node of every newer layer. -/
private theorem nodeTh_rows_ring_s_asm_7_aux_mainCrude (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T j)
    (hbase : ∀ j' ≤ j + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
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
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k j) (l₁ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam → ∀ i, i < l → i < l₁ →
        Kit.Weight.Bdd (C * (T.pl.P i).thetaPark) (fun m ↦ T.pl.Ufan lam k m) (j + 1) (fun s ↦
          T.pl.θL i s (T.nodeRel l s)) (Icc a' b') := by
  classical
  have hCrle := hΘ.crle
  obtain ⟨thr4, Kc9, hKc9, hNring⟩ := hΘ.nring
  have hN1 : ∀ i, 1 ≤ i → 1 ≤ T.pl.N i := by
    intro i hi
    have h := (Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle i hi).1
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    exact he1.trans h
  obtain ⟨Kc, _, Lf, B, Ab, -, -, -, -, hrowsI, hrows0, hB0, -, -, -, -, -, -⟩ :=
    fanBridge_E_rows_s_asm_7_aux_tablesG Cr Cg K hK χ₀ hχ T j hsites hbase hN1
  obtain ⟨-, -, -, -, -, ⟨CU, hCU⟩, -, -, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨Csr, hCsr, hSR⟩ := hsiteRows
  obtain ⟨D₁, _, δ₁, hδ₁bd, -, hD⟩ :=
    fanBridge_E_rows_s_asm_7_aux_disp NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle j Csr hCsr hSR
  obtain ⟨Cc, hCc0, hCV⟩ := nodeTh_rows_ring_s_asm_7_aux_crudeVal (g := g) (κc := κc) (Pr := Pr) j
  have hθpos : ∀ i, 0 < (T.pl.P i).thetaPark := fun i ↦ by
    unfold Layer.LayerParams.thetaPark; exact Real.rpow_pos_of_pos
        (by unfold Layer.LayerParams.N; exact Real.exp_pos _) _
  set SB : ℕ → ℝ := fun i ↦ ∑ p ∈ Finset.range (j + 2), ∑ k ∈ Finset.range (2 * j + 5), B i p k
  have hSB0 : ∀ i, 0 ≤ SB i := fun i ↦ Finset.sum_nonneg fun p _ ↦
      Finset.sum_nonneg fun k _ ↦ hB0 i p k
  have hBle : ∀ i, ∀ p ≤ j + 1, ∀ k' ≤ 2 * j + 4, B i p k' ≤ SB i := fun i p hp k' hk' ↦
    (Finset.single_le_sum (f := fun k ↦ B i p k) (fun _ _ ↦ hB0 _ _ _)
      (Finset.mem_range.2 (by omega))).trans
      (Finset.single_le_sum (f := fun p ↦ ∑ k ∈ Finset.range (2 * j + 5), B i p k) (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ hB0 _ _ _)
        (Finset.mem_range.2 (by omega)))
  set Y₂ : ℝ := max 1 (2 * D₁) with hY₂
  have hY₂1 : 1 ≤ Y₂ := le_max_left _ _
  set Kfac : ℝ := Cc * (max 1 CU) ^ (j + 1) * (max 1 D₁) ^ (2 * (j + 1) + 1) +
    (((j : ℝ) + 4) ^ (j + 1)) *
      (65 + ((j : ℝ) + 2) + ((j : ℝ) + 1) * 2 * (((j : ℝ) + 1) * Y₂ ^ (j + 1))) * Y₂ ^ (j + 1) *
      (max 1 CU) ^ (j + 1)
    with hKfac
  have hKfac0 : 0 ≤ Kfac := by rw [hKfac]; positivity
  set C : ℝ := Kfac * ∑ i ∈ Finset.range l₁, SB i / (T.pl.P i).thetaPark with hC
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range l₁, SB i / (T.pl.P i).thetaPark := Finset.sum_nonneg fun i _ ↦
      div_nonneg (hSB0 i) (hθpos i).le
  refine ⟨C, by positivity, ?_⟩
  intro k hk lam hlam a' b' hka hab hbk l hl1 hllam i hil hil₁
  have hlk : l ≤ k := hllam.trans hlam
  obtain ⟨ha0, hTst, -, htIn00, -, hsmI, -, hU1⟩ :=
    fanBridge_E_rows_s_asm_7_aux_stage NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle k hk lam hlam hka
      hbk l (by omega)
  have hw : Kit.Weight.SubMult CU (fun m ↦ T.pl.Ufan lam k m) := hCU lam k hlam
  obtain ⟨hdS, hd0, hδpos, hδ6, hdrows⟩ :=
    hD k hk lam hlam a' b' hka hab hbk l hl1 (by omega) (fun h ↦ absurd h (by omega))
  have hfinal : ∀ m ≤ j + 1, ∀ t ∈ Icc a' b', ∀ (v : ℝ), v ≤ Kfac * SB i * T.pl.Ufan lam k m →
      v ≤ C * (T.pl.P i).thetaPark * T.pl.Ufan lam k m := by
    intro m _ t _ v hv
    refine hv.trans ?_
    have hU0 : 0 ≤ T.pl.Ufan lam k m := zero_le_one.trans (hU1 m)
    have h3 : SB i ≤ (∑ i' ∈ Finset.range l₁, SB i' / (T.pl.P i').thetaPark) *
        (T.pl.P i).thetaPark := by
      have hmem : i ∈ Finset.range l₁ := Finset.mem_range.2 hil₁
      have h := Finset.single_le_sum (f := fun i' ↦ SB i' / (T.pl.P i').thetaPark) (fun i' _ ↦
          div_nonneg (hSB0 i') (hθpos i').le) hmem
      have : SB i = SB i / (T.pl.P i).thetaPark * (T.pl.P i).thetaPark :=
        (div_mul_cancel₀ (SB i) (ne_of_gt (hθpos i))).symm
      rw [this]
      exact mul_le_mul_of_nonneg_right h (hθpos i).le
    calc Kfac * SB i * T.pl.Ufan lam k m ≤
          Kfac * ((∑ i' ∈ Finset.range l₁, SB i' / (T.pl.P i').thetaPark) * (T.pl.P i).thetaPark) *
          T.pl.Ufan lam k m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hKfac0) hU0
      _ = C * (T.pl.P i).thetaPark * T.pl.Ufan lam k m := by rw [hC]; ring
  intro m hm t ht
  apply hfinal m hm t ht
  have hU0 : 0 ≤ T.pl.Ufan lam k m := zero_le_one.trans (hU1 m)
  rcases Nat.eq_zero_or_pos i with hi0 | hi1
  · subst hi0
    have hjsB := (fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT (T.pl.t (k + 1))
      (ha0.trans (hab.trans hbk)) hTst).1
    have hslab : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn 0 ≤ z.1 then T.pl.θL 0 z.1 z.2 else 0)
        (Icc 0 (T.pl.t (k + 1)) ×ˢ univ) :=
      hjsB.congr fun z hz ↦ by
        have hz1 : 0 ≤ z.1 := (mem_prod.1 hz).1.1
        change (if T.pl.tIn 0 ≤ z.1 then T.pl.θL 0 z.1 z.2 else 0) = T.pl.θL 0 z.1 z.2
        rw [ite_eq_left (htIn00.trans hz1)]
    have hval := hCV T 0 le_rfl ha0 hab hbk htIn00 hslab (B 0) (hB0 0)
      (fun p hp k' hk' t ht ↦ hrows0 p hp k' (by omega) t ⟨ha0.le.trans ht.1,
        lt_of_le_of_lt ht.2 (hbk.trans hTst)⟩)
      CU (fun m ↦ T.pl.Ufan lam k m) hw hU1 (T.nodeRel l) hdS _ (δ₁ l) hδpos hδ6 (hδ₁bd l).1 hd0
        hdrows m hm t ht
    refine hval.trans ?_
    have h1 : (max 1 CU) ^ m ≤ (max 1 CU) ^ (j + 1) := pow_le_pow_right₀ (le_max_left _ _) hm
    have h2 : (max 1 (δ₁ l)) ^ (2 * m + 1) ≤ (max 1 D₁) ^ (2 * (j + 1) + 1) :=
      (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl (hδ₁bd l).2) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))
    have hS' : (∑ p ∈ Finset.range (j + 2), ∑ k ∈ Finset.range (j + 3), B 0 p k) ≤ SB 0 :=
      Finset.sum_le_sum fun p _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ hB0 _ _ _
    have hS0' : 0 ≤ ∑ p ∈ Finset.range (j + 2), ∑ k ∈ Finset.range (j + 3), B 0 p k :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hB0 _ _ _
    calc Cc * (max 1 CU) ^ m * (max 1 (δ₁ l)) ^ (2 * m + 1) * (∑ p ∈ Finset.range (j + 2),
          ∑ k ∈ Finset.range (j + 3), B 0 p k) * T.pl.Ufan lam k m
        ≤ Cc * (max 1 CU) ^ (j + 1) * (max 1 D₁) ^ (2 * (j + 1) + 1) * SB 0 *
          T.pl.Ufan lam k m := by
          apply mul_le_mul_of_nonneg_right _ hU0
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hCc0) h2
              (by positivity) (by positivity)) hS' hS0' (by positivity)
      _ ≤ Kfac * SB 0 * T.pl.Ufan lam k m := by
          apply mul_le_mul_of_nonneg_right _ hU0
          apply mul_le_mul_of_nonneg_right _ (hSB0 0)
          rw [hKfac]
          have : 0 ≤ (((j : ℝ) + 4) ^ (j + 1)) *
              (65 + ((j : ℝ) + 2) + ((j : ℝ) + 1) * 2 * (((j : ℝ) + 1) * Y₂ ^ (j + 1))) * Y₂ ^
              (j + 1) * (max 1 CU) ^ (j + 1) := by positivity
          linarith
  · have hik : i ≤ k := by omega
    have himem : i ∈ Finset.Ico 1 l := Finset.mem_Ico.2 ⟨hi1, hil⟩
    obtain ⟨_, htia, -⟩ := hsmI i himem
    have ha₀a : (T.pl.t k + a') / 2 < a' := by linarith
    have ha₀k : T.pl.t k < (T.pl.t k + a') / 2 := by linarith
    have hb₀b : b' < (b' + T.pl.t (k + 1)) / 2 := by linarith
    have hb₀k : (b' + T.pl.t (k + 1)) / 2 < T.pl.t (k + 1) := by linarith
    obtain ⟨hαC0, -, -, -, -⟩ :=
      hD k hk lam hlam _ _ ha₀k (ha₀a.trans (hab.trans hb₀b)) hb₀k i hi1 (by omega)
          (fun h ↦ absurd h (by omega))
    have hsite := (fanBridge_layer_cut NStar Cr Cg thr4 Kc9 hKc9 hNring hΘ.cg K hK χ₀ hχ η hΘ.cutR
      T hT hΘ i hi1 (k + 1) (by omega) (by omega)).1
    have hnode : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        if T.pl.tIn i ≤ z.1 then T.pl.θL i z.1 (T.nodeRel i z.1 + z.2) else 0)
        (Icc ((T.pl.t k + a') / 2) ((b' + T.pl.t (k + 1)) / 2) ×ˢ univ) :=
      fanBridge_E_rows_s_asm_7_aux_shiftTh T i
        (hsite.mono (prod_mono (fun u hu ↦ le_trans hu.2 hb₀k.le) le_rfl)) hαC0
    set F : ℝ → R2 → ℝ := fun s y ↦ T.pl.θL i s (T.nodeRel i s + y)
    have hcut_eq : ∀ s, a' ≤ s →
        ∀ y, (if T.pl.tIn i ≤ s then T.pl.θL i s (T.nodeRel i s + y) else 0) = F s y :=
      fun s hs y ↦ by
      rw [ite_eq_left (htia.le.trans hs)]
    have hFwin : Layer.EnvSmooth (Icc a' b') F :=
      (hnode.mono (Set.prod_mono (Icc_subset_Icc ha₀a.le hb₀b.le) subset_rfl)).congr fun z hz ↦
        (hcut_eq z.1 (Set.mem_prod.1 hz).1.1 z.2).symm
    have hsliceAt : ∀ y : R2, ∀ t ∈ Icc a' b',
        ContDiffAt ℝ ∞ (fun s ↦ if T.pl.tIn i ≤
          s then T.pl.θL i s (T.nodeRel i s + y) else 0) t := by
      intro y t ht
      have hφ : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s, y) : ℝ × R2)) := contDiff_id.prodMk contDiff_const
      have hmem : Icc ((T.pl.t k + a') / 2) ((b' + T.pl.t (k + 1)) / 2) ×ˢ (univ : Set R2) ∈
          𝓝 ((t, y) : ℝ × R2) :=
        prod_mem_nhds (Icc_mem_nhds (ha₀a.trans_le ht.1) (lt_of_le_of_lt ht.2 hb₀b)) univ_mem
      exact (hnode.contDiffAt hmem).comp t hφ.contDiffAt
    have hwrows : ∀ p ≤ j + 1, ∀ q ≤ 2 * j + 4, ∀ t ∈ Icc a' b',
        Analysis.cnormOn (Metric.closedBall (0 : R2) (1 / 2)) q (fun y ↦
          iteratedDerivWithin p (fun s ↦ F s y) (Icc a' b') t) ≤ ENNReal.ofReal (SB i) := by
      intro p hp q hq t ht
      have heq : (fun y ↦ iteratedDerivWithin p (fun s ↦ F s y) (Icc a' b') t) =
          SolutionConstruction.Designed.dtj p (fun τ y ↦
            if T.pl.tIn i ≤ τ then T.pl.θL i τ (T.nodeRel i τ + y) else 0) t := by
        funext y
        have h2 : iteratedDerivWithin p (fun s ↦ F s y) (Icc a' b') t =
            iteratedDerivWithin p (fun s ↦
              if T.pl.tIn i ≤ s then T.pl.θL i s (T.nodeRel i s + y) else 0) (Icc a' b') t :=
          iteratedDerivWithin_congr (fun s hs ↦ (hcut_eq s (And.left hs) y).symm) ht
        rw [h2]; exact fanBridge_E_rows_s_asm_6_aux_IciIcc ha0.le hab _ (hsliceAt y) p t ht
      rw [heq]
      refine (Analysis.cnormOn_mono_set (subset_univ _) _ _).trans ?_
      rw [Analysis.cnormOn_univ]
      refine (hrowsI i hi1 p hp q hq t ⟨ha0.le.trans ht.1, lt_of_le_of_lt ht.2 (hbk.trans hTst)⟩
          (lt_of_lt_of_le htia ht.1)).trans ?_
      exact ENNReal.ofReal_le_ofReal (hBle i p hp q hq)
    obtain ⟨hdSi, hd0i, -, hδ6i, hdrowsi⟩ :=
      hD k hk lam hlam a' b' hka hab hbk i hi1 (by omega) (fun h ↦ absurd h (by omega))
    set α : ℝ → R2 := fun s ↦ T.nodeRel l s - T.nodeRel i s
    have hαS : ContDiffOn ℝ ∞ α (Icc a' b') := hdS.sub hdSi
    set Y : ℝ := δ₁ l + δ₁ i with hYdef
    have hY0 : 0 ≤ Y := add_nonneg (hδ₁bd l).1 (hδ₁bd i).1
    have hYK : Y ≤ Y₂ := by
      have := (hδ₁bd l).2; have := (hδ₁bd i).2; rw [hYdef, hY₂]; exact le_trans (by linarith)
          (le_max_right _ _)
    have hYrows : ∀ a, 1 ≤ a → a ≤ j + 1 →
        ∀ t ∈ Icc a' b', ‖iteratedDerivWithin a α (Icc a' b') t‖ ≤ Y * T.pl.Ufan lam k a := by
      intro a ha1 haj t ht
      have huniq : UniqueDiffOn ℝ (Icc a' b') := uniqueDiffOn_Icc hab
      have h1 : ContDiffWithinAt ℝ (a : ℕ) (T.nodeRel l) (Icc a' b') t :=
        (hdS.contDiffWithinAt ht).of_le (by exact_mod_cast le_top)
      have h2 : ContDiffWithinAt ℝ (a : ℕ) (T.nodeRel i) (Icc a' b') t :=
        (hdSi.contDiffWithinAt ht).of_le (by exact_mod_cast le_top)
      have h := iteratedDerivWithin_sub ht huniq h1 h2
      change ‖iteratedDerivWithin a (T.nodeRel l - T.nodeRel i) (Icc a' b') t‖ ≤ _
      rw [h]
      refine (norm_sub_le _ _).trans ?_
      have := hdrows a ha1 haj t ht; have := hdrowsi a ha1 haj t ht
      rw [hYdef]; linarith
    have hαρ : ∀ s ∈ Icc a' b', ‖α s‖ < 3 * (1 / 2 : ℝ) / 4 := by
      intro s hs
      calc ‖α s‖ ≤ ‖T.nodeRel l s‖ + ‖T.nodeRel i s‖ := norm_sub_le _ _
        _ < 1 / 6 + 1 / 6 := add_lt_add ((hd0 s hs).trans_lt hδ6) ((hd0i s hs).trans_lt hδ6i)
        _ < 3 * (1 / 2 : ℝ) / 4 := by norm_num
    have hEq : EqOn (fun s ↦ T.pl.θL i s (T.nodeRel l s)) (fun s ↦ F s (α s)) (Icc a' b') := by
      intro s _
      change T.pl.θL i s (T.nodeRel l s) =
          T.pl.θL i s (T.nodeRel i s + (T.nodeRel l s - T.nodeRel i s))
      congr 1; abel
    have hSB1 : 0 ≤ SB i := hSB0 i
    have h0' : ∀ s ∈ Icc a' b', ∀ y ∈ Metric.closedBall (0 : R2) (1 / 2), |F s y| ≤ 65 * SB i := by
      intro s hs y hy
      have hv :=
        Evolution.abs_iterPartial_le_of_cnormOn hSB1
          (hwrows 0 (Nat.zero_le _) 0 (Nat.zero_le _) s hs)
            [] (by simp) y hy
      simp only [iteratedPartialDeriv_word, iteratedDerivWithin_zero] at hv
      linarith
    have hq' : ∀ q, 1 ≤ q → q ≤ j + 1 → ∀ t ∈ Icc a' b',
        Analysis.cnormOn (Metric.closedBall (0 : R2) (1 / 2)) q (fun y ↦
          iteratedDerivWithin 0 (fun s ↦ F s y) (Icc a' b') t) ≤
          ENNReal.ofReal (SB i * (1 : ℝ) ^ q * 1) := by
      intro q hq1 hq t ht
      rw [one_pow, mul_one, mul_one]; exact hwrows 0 (Nat.zero_le _) q (by omega) t ht
    have hp' : ∀ p, 1 ≤ p → p ≤ j + 1 → ∀ q ≤ j + 1, ∀ t ∈ Icc a' b',
        Analysis.cnormOn (Metric.closedBall (0 : R2) (1 / 2)) q (fun y ↦
          iteratedDerivWithin p (fun s ↦ F s y) (Icc a' b') t) ≤
          ENNReal.ofReal (1 * SB i * (1 : ℝ) ^ q * T.pl.Ufan lam k p) := by
      intro p _ hp q hq t ht
      refine (hwrows p hp q (by omega) t ht).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [one_pow, one_mul, mul_one]; exact le_mul_of_one_le_right hSB1 (hU1 p)
    have hval := nodeTh_rows_ring_s_asm_7_aux_transport j hab F α (1 / 2) (by norm_num) hFwin hαS
        hαρ CU (fun m ↦ T.pl.Ufan lam k m) hw hU1
      (SB i) 1 1 1 hSB1 le_rfl le_rfl zero_le_one h0' hq' hp' Y hY0 hYrows m hm t ht
    rw [iteratedDerivWithin_congr hEq ht]
    refine hval.trans ?_
    have hmj : (m : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hm
    have hYq : ∀ q ∈ Finset.Icc 1 m, ((1 : ℝ) * Y) ^ q ≤ Y₂ ^ (j + 1) := by
      intro q hq
      obtain ⟨-, hqm⟩ := Finset.mem_Icc.1 hq
      rw [one_mul]
      exact (pow_le_pow_left₀ hY0 hYK q).trans (pow_le_pow_right₀ hY₂1 (by omega))
    have hS : ∑ q ∈ Finset.Icc 1 m, ((1 : ℝ) * Y) ^ q ≤ (m : ℝ) * Y₂ ^ (j + 1) := by
      calc ∑ q ∈ Finset.Icc 1 m, ((1 : ℝ) * Y) ^ q ≤ ∑ _ ∈ Finset.Icc 1 m,
            Y₂ ^ (j + 1) := Finset.sum_le_sum hYq
        _ = (m : ℝ) * Y₂ ^ (j + 1) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
    have hY₂0 : 0 ≤ Y₂ ^ (j + 1) := by positivity
    have hbr : 65 + ((m : ℝ) + 1) * 1 + (m : ℝ) * (1 + 1) *
        (∑ q ∈ Finset.Icc 1 m, ((1 : ℝ) * Y) ^ q) ≤
        65 + ((j : ℝ) + 2) + ((j : ℝ) + 1) * 2 * (((j : ℝ) + 1) * Y₂ ^ (j + 1)) := by
      have h1 : (m : ℝ) * (1 + 1) * (∑ q ∈ Finset.Icc 1 m, ((1 : ℝ) * Y) ^ q) ≤
          ((j : ℝ) + 1) * 2 * (((j : ℝ) + 1) * Y₂ ^ (j + 1)) := by
        calc (m : ℝ) * (1 + 1) * (∑ q ∈ Finset.Icc 1 m, ((1 : ℝ) * Y) ^ q) ≤
              (m : ℝ) * (1 + 1) * ((m : ℝ) * Y₂ ^ (j + 1)) :=
              mul_le_mul_of_nonneg_left hS (by positivity)
          _ ≤ ((j : ℝ) + 1) * 2 * (((j : ℝ) + 1) * Y₂ ^ (j + 1)) := by
              have : (m : ℝ) * Y₂ ^ (j + 1) ≤ ((j : ℝ) + 1) * Y₂ ^ (j + 1) :=
                mul_le_mul_of_nonneg_right hmj hY₂0
              nlinarith
      linarith
    have hYle : max 1 Y ≤ Y₂ := max_le hY₂1 hYK
    have hmaxY : (max 1 Y) ^ m ≤ Y₂ ^ (j + 1) :=
      (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hYle m).trans
        (pow_le_pow_right₀ hY₂1 (by omega))
    have hmaxCU : (max 1 CU) ^ m ≤ (max 1 CU) ^ (j + 1) :=
      pow_le_pow_right₀ (le_max_left _ _) (by omega)
    have hY₂0 : 0 ≤ Y₂ := le_trans zero_le_one hY₂1
    have hjc0 : 0 ≤ ((j : ℝ) + 4) ^ (j + 1) := by positivity
    have hBc0 : 0 ≤ ((j : ℝ) + 4) ^ (j + 1) * SB i *
        (65 + ((j : ℝ) + 2) + ((j : ℝ) + 1) * 2 * (((j : ℝ) + 1) * Y₂ ^ (j + 1))) := by
      have := hSB0 i; positivity
    have hmaxY0 : 0 ≤ (max 1 Y) ^ m := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
    calc ((j : ℝ) + 4) ^ (j + 1) * SB i *
          (65 + ((m : ℝ) + 1) * 1 + (m : ℝ) * (1 + 1) * (∑ q ∈ Finset.Icc 1 m, ((1 : ℝ) * Y) ^ q)) *
          (max 1 Y) ^ m * (max 1 CU) ^ m * T.pl.Ufan lam k m
        ≤ ((j : ℝ) + 4) ^ (j + 1) * SB i *
          (65 + ((j : ℝ) + 2) + ((j : ℝ) + 1) * 2 * (((j : ℝ) + 1) * Y₂ ^ (j + 1))) *
          Y₂ ^ (j + 1) * (max 1 CU) ^ (j + 1) * T.pl.Ufan lam k m := by
          apply mul_le_mul_of_nonneg_right _ hU0
          apply mul_le_mul _ hmaxCU (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
              (mul_nonneg hBc0 (pow_nonneg hY₂0 _))
          apply mul_le_mul _ hmaxY hmaxY0 hBc0
          exact mul_le_mul_of_nonneg_left hbr (mul_nonneg hjc0 hSB1)
      _ ≤ Kfac * SB i * T.pl.Ufan lam k m := by
          apply mul_le_mul_of_nonneg_right _ hU0
          have hA : 0 ≤ Cc * (max 1 CU) ^ (j + 1) * (max 1 D₁) ^ (2 * (j + 1) + 1) * SB i := by
            have := hSB0 i; positivity
          have hre : ((j : ℝ) + 4) ^ (j + 1) * SB i *
              (65 + ((j : ℝ) + 2) + ((j : ℝ) + 1) * 2 * (((j : ℝ) + 1) * Y₂ ^ (j + 1))) *
              Y₂ ^ (j + 1) * (max 1 CU) ^ (j + 1) =
            (((j : ℝ) + 4) ^ (j + 1)) *
              (65 + ((j : ℝ) + 2) + ((j : ℝ) + 1) * 2 * (((j : ℝ) + 1) * Y₂ ^ (j + 1))) * Y₂ ^
              (j + 1) * (max 1 CU) ^ (j + 1) * SB i := by
            linarith
          rw [hre, hKfac, add_mul]
          linarith [hA]

/-- Iterated time derivatives within `[a, b']` and within `[a, τ]` agree on `[a, b']`. -/
private theorem nodeTh_rows_ring_s_asm_7_aux_winShrink {F : ℝ → R2 → ℝ} {a b' τ : ℝ}
    (hF : Layer.EnvSmooth (Icc a τ) F)
    (hab : a < b') (hbτ : b' ≤ τ) (p : ℕ) (s : ℝ) (hs : s ∈ Icc a b') (y : R2) :
    iteratedDerivWithin p (fun σ ↦ F σ y) (Icc a b') s =
      iteratedDerivWithin p (fun σ ↦ F σ y) (Icc a τ) s := by
  have hslice : ContDiffOn ℝ ∞ (fun σ ↦ F σ y) (Icc a τ) := by
    have hφ : ContDiffOn ℝ ∞ (fun σ : ℝ ↦ ((σ, y) : ℝ × R2)) (Icc a τ) :=
      (contDiffOn_id.prodMk contDiffOn_const)
    exact hF.comp hφ fun σ hσ ↦ mk_mem_prod hσ (mem_univ _)
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset (Icc_subset_Icc_right hbτ) (uniqueDiffOn_Icc hab)
      (uniqueDiffOn_Icc (lt_of_lt_of_le hab hbτ))
      (hslice.of_le (by exact_mod_cast le_top)) hs]

/-- The node scale `N^(-2+2β) P` of a newer layer is less than half that of an older one. -/
private theorem nodeTh_rows_ring_s_asm_7_aux_olderSmall (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (i l : ℕ) (hi : 1 ≤ i) (hil : i < l) :
    T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l <
      1 / 2 * (T.pl.N i ^ (-2 + 2 * T.betaL i) * T.gaugeL Cg i) := by
  have hCrle := hΘ.crle
  obtain ⟨hNe_l, -, -, hgl, hNprev, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle l (by omega)
  obtain ⟨hNe_i, -, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle i hi
  have hmono := fanBridge_E_rows_s_unq_4_aux_Nmono NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle i
      (l - 1) (by omega)
  set Nl : ℝ := T.pl.N l
  set Ni : ℝ := T.pl.N i
  set βl : ℝ := (T.pl.P l).β
  set βi : ℝ := (T.pl.P i).β
  have he1 : (1 : ℝ) < Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hNl1 : 1 < Nl := he1.trans_le hNe_l
  have hNi1 : 1 < Ni := he1.trans_le hNe_i
  have hNl0 : 0 < Nl := by linarith
  have hNi0 : 0 < Ni := by linarith
  have hβl0 : 0 < βl := (T.pl.P l).β_pos
  have hβl1 : βl ≤ 1 / 80 := (T.pl.P l).β_le
  have hβi0 : 0 < βi := (T.pl.P i).β_pos
  have hgL_l : T.gaugeL Cg l ≤ Nl ^ (βl / 4) := hgl
  have hgL_i : 1 ≤ T.gaugeL Cg i := by
    change 1 ≤ (T.pl.P i).gauge (Cg (T.pl.P i).β)
    have hlog : 1 ≤ Real.log (T.pl.P i).N := by
      have hNiP : T.pl.N i = (T.pl.P i).N := by simp [Tower.TowerData.N]; omega
      have hpos : 0 < (T.pl.P i).N := by rw [← hNiP]; linarith
      have he : Real.exp 1 ≤ (T.pl.P i).N := by rw [← hNiP]; exact hNe_i
      exact (Real.le_log_iff_exp_le hpos).2 he
    exact Real.one_le_rpow hlog (hΘ.cg _ hβi0).le
  have hNiNl : Ni ≤ Nl ^ (βl / 4) := hmono.trans hNprev
  have hL : Nl ^ (-2 + 2 * βl) * T.gaugeL Cg l ≤ Nl ^ (-2 + 9 / 4 * βl) := by
    calc Nl ^ (-2 + 2 * βl) * T.gaugeL Cg l ≤ Nl ^ (-2 + 2 * βl) * Nl ^ (βl / 4) :=
          mul_le_mul_of_nonneg_left hgL_l (Real.rpow_nonneg hNl0.le _)
      _ = Nl ^ (-2 + 9 / 4 * βl) := by rw [← Real.rpow_add hNl0]; ring_nf
  have hR : 1 / 2 * Ni ^ (-2 : ℝ) ≤ 1 / 2 * (Ni ^ (-2 + 2 * βi) * T.gaugeL Cg i) := by
    have h1 : Ni ^ (-2 : ℝ) ≤ Ni ^ (-2 + 2 * βi) :=
      Real.rpow_le_rpow_of_exponent_le hNi1.le (by linarith)
    have h2 : Ni ^ (-2 + 2 * βi) ≤ Ni ^ (-2 + 2 * βi) * T.gaugeL Cg i :=
      le_mul_of_one_le_right (Real.rpow_nonneg hNi0.le _) hgL_i
    linarith
  have hNi2 : Ni ^ (2 : ℝ) ≤ Nl ^ (βl / 2) := by
    calc Ni ^ (2 : ℝ) ≤ (Nl ^ (βl / 4)) ^ (2 : ℝ) := Real.rpow_le_rpow hNi0.le hNiNl (by norm_num)
      _ = Nl ^ (βl / 2) := by rw [← Real.rpow_mul hNl0.le]; ring_nf
  have hkey : Nl ^ (-2 + 9 / 4 * βl) < 1 / 2 * Ni ^ (-2 : ℝ) := by
    have hNi2pos : 0 < Ni ^ (2 : ℝ) := Real.rpow_pos_of_pos hNi0 _
    have hprod : Nl ^ (-2 + 9 / 4 * βl) * Ni ^ (2 : ℝ) < 1 / 2 := by
      calc Nl ^ (-2 + 9 / 4 * βl) * Ni ^ (2 : ℝ) ≤ Nl ^ (-2 + 9 / 4 * βl) * Nl ^ (βl / 2) :=
            mul_le_mul_of_nonneg_left hNi2 (Real.rpow_nonneg hNl0.le _)
        _ = Nl ^ (-2 + 11 / 4 * βl) := by rw [← Real.rpow_add hNl0]; ring_nf
        _ ≤ Nl ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNl1.le (by linarith)
        _ ≤ (Real.exp 1) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hNe_l (by norm_num)
        _ < 1 / 2 := by cega
    have hinv : Ni ^ (-2 : ℝ) = (Ni ^ (2 : ℝ))⁻¹ := by norm_num
    rw [hinv, show (1 : ℝ) / 2 * (Ni ^ (2 : ℝ))⁻¹ =
        (1 / 2) / Ni ^ (2 : ℝ) by ring, lt_div_iff₀ hNi2pos]
    exact hprod
  exact (hL.trans_lt hkey).trans_le hR

/-- `N_i^(β/8) N_i (δ₁ l + δ₁ i) ≤ 2 D₁` for `δ₁ ≤ D₁ N^(-5/4) P²`. -/
private theorem nodeTh_rows_ring_s_asm_7_aux_ySmall (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (i l : ℕ) (hi : 1 ≤ i) (hil : i < l)
    (D₁ : ℝ) (hD₁ : 0 ≤ D₁) (δ₁ : ℕ → ℝ)
    (hl : δ₁ l ≤ D₁ * T.pl.N l ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2)
    (hi' : δ₁ i ≤ D₁ * T.pl.N i ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg i ^ 2) :
    T.pl.N i ^ ((T.pl.P i).β / 8) * T.pl.N i * (δ₁ l + δ₁ i) ≤ 2 * D₁ := by
  have hCrle := hΘ.crle
  obtain ⟨hNe_l, -, -, hgl, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle l (by omega)
  obtain ⟨hNe_i, -, -, hgi, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle i hi
  have hmono := fanBridge_E_rows_s_unq_4_aux_Nmono NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg
      hCrle i l hil.le
  set Nl : ℝ := T.pl.N l
  set Ni : ℝ := T.pl.N i
  set βl : ℝ := (T.pl.P l).β
  set βi : ℝ := (T.pl.P i).β
  have he1 : (1 : ℝ) < Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hNl1 : 1 ≤ Nl := (he1.trans_le hNe_l).le
  have hNi1 : 1 ≤ Ni := (he1.trans_le hNe_i).le
  have hNl0 : 0 < Nl := by linarith
  have hNi0 : 0 < Ni := by linarith
  have hβl1 : βl ≤ 1 / 80 := (T.pl.P l).β_le
  have hβi1 : βi ≤ 1 / 80 := (T.pl.P i).β_le
  have hβi0 : 0 < βi := (T.pl.P i).β_pos
  have hgL_l : T.gaugeL Cg l ≤ Nl ^ (βl / 4) := hgl
  have hgL_i : T.gaugeL Cg i ≤ Ni ^ (βi / 4) := hgi
  have hNlP : T.pl.N l = (T.pl.P l).N := by simp [Tower.TowerData.N]; omega
  have hNiP : T.pl.N i = (T.pl.P i).N := by simp [Tower.TowerData.N]; omega
  have hlogl : 0 ≤ Real.log (T.pl.P l).N := Real.log_nonneg (by rw [← hNlP]; exact hNl1)
  have hlogi : 0 ≤ Real.log (T.pl.P i).N := Real.log_nonneg (by rw [← hNiP]; exact hNi1)
  have hg0l : 0 ≤ T.gaugeL Cg l := by
    change 0 ≤ (T.pl.P l).gauge _; unfold Layer.LayerParams.gauge; exact Real.rpow_nonneg hlogl _
  have hg0i : 0 ≤ T.gaugeL Cg i := by
    change 0 ≤ (T.pl.P i).gauge _; unfold Layer.LayerParams.gauge; exact Real.rpow_nonneg hlogi _
  have hP : Ni ^ (βi / 8) * Ni = Ni ^ (1 + βi / 8) := by cas
  have hPl : Ni ^ (1 + βi / 8) ≤ Nl ^ (1 + βi / 8) := Real.rpow_le_rpow hNi0.le hmono (by linarith)
  have hgi2 : T.gaugeL Cg i ^ 2 ≤ Ni ^ (βi / 2) := by
    calc T.gaugeL Cg i ^ 2 ≤ (Ni ^ (βi / 4)) ^ 2 := pow_le_pow_left₀ hg0i hgL_i 2
      _ = Ni ^ (βi / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNi0.le]; norm_num; ring_nf
  have hgl2 : T.gaugeL Cg l ^ 2 ≤ Nl ^ (βl / 2) := by
    calc T.gaugeL Cg l ^ 2 ≤ (Nl ^ (βl / 4)) ^ 2 := pow_le_pow_left₀ hg0l hgL_l 2
      _ = Nl ^ (βl / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNl0.le]; norm_num; ring_nf
  have hTi : Ni ^ (1 + βi / 8) * (D₁ * Ni ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg i ^ 2) ≤ D₁ := by
    have h1 : Ni ^ (1 + βi / 8) * (Ni ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg i ^ 2) ≤ 1 := by
      calc Ni ^ (1 + βi / 8) * (Ni ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg i ^ 2)
          ≤ Ni ^ (1 + βi / 8) * (Ni ^ (-(5 / 4 : ℝ)) * Ni ^ (βi / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgi2 (Real.rpow_nonneg hNi0.le _))
              (Real.rpow_nonneg hNi0.le _)
        _ = Ni ^ (1 + βi / 8 + (-(5 / 4 : ℝ)) + βi / 2) := by
          rw [← Real.rpow_add hNi0, ← Real.rpow_add hNi0]; congr 1; ring
        _ ≤ Ni ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNi1 (by linarith)
        _ = 1 := Real.rpow_zero _
    calc Ni ^ (1 + βi / 8) * (D₁ * Ni ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg i ^ 2)
        = D₁ * (Ni ^ (1 + βi / 8) * (Ni ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg i ^ 2)) := by ring
      _ ≤ D₁ * 1 := mul_le_mul_of_nonneg_left h1 hD₁
      _ = D₁ := mul_one _
  have hTl : Ni ^ (1 + βi / 8) * (D₁ * Nl ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2) ≤ D₁ := by
    have h1 : Nl ^ (1 + βi / 8) * (Nl ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2) ≤ 1 := by
      calc Nl ^ (1 + βi / 8) * (Nl ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2)
          ≤ Nl ^ (1 + βi / 8) * (Nl ^ (-(5 / 4 : ℝ)) * Nl ^ (βl / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgl2 (Real.rpow_nonneg hNl0.le _))
              (Real.rpow_nonneg hNl0.le _)
        _ = Nl ^ (1 + βi / 8 + (-(5 / 4 : ℝ)) + βl / 2) := by
          rw [← Real.rpow_add hNl0, ← Real.rpow_add hNl0]; congr 1; ring
        _ ≤ Nl ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNl1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have h2 : 0 ≤ Nl ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hNl0.le _) (pow_nonneg hg0l _)
    calc Ni ^ (1 + βi / 8) * (D₁ * Nl ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2)
        ≤ Nl ^ (1 + βi / 8) * (D₁ * Nl ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2) :=
          mul_le_mul_of_nonneg_right hPl (by rw [mul_assoc]; exact mul_nonneg hD₁ h2)
      _ = D₁ * (Nl ^ (1 + βi / 8) * (Nl ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2)) := by ring
      _ ≤ D₁ * 1 := mul_le_mul_of_nonneg_left h1 hD₁
      _ = D₁ := mul_one _
  have hP0 : 0 ≤ Ni ^ (1 + βi / 8) := Real.rpow_nonneg hNi0.le _
  calc Ni ^ (βi / 8) * Ni * (δ₁ l + δ₁ i) = Ni ^ (1 + βi / 8) * δ₁ l + Ni ^ (1 + βi / 8) *
        δ₁ i := by rw [hP]; ring
    _ ≤ Ni ^ (1 + βi / 8) * (D₁ * Nl ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg l ^ 2) + Ni ^ (1 + βi / 8) *
        (D₁ * Ni ^ (-(5 / 4 : ℝ)) * T.gaugeL Cg i ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hl hP0) (mul_le_mul_of_nonneg_left hi' hP0)
    _ ≤ D₁ + D₁ := add_le_add hTl hTi
    _ = 2 * D₁ := by ring

/-- The older swirls `θL i` with `i ≥ l₀` have weighted bound `C thetaPark_i` at the node of every
newer layer. -/
private theorem nodeTh_rows_ring_s_asm_7_aux_mainStr (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ)
    (hbg : ∃ Kb : ℝ, 1 ≤ Kb ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ L : ℝ, SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
      L ≤ Kb * envU Cg T j m ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
            (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R → Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
          T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ j L)
    (hNnodeThR : ∀ β : ℝ, 0 < β → Layer.NthrNodeThRing g Pr Cg β ≤ NStar β)
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k j)
    (l₀ : ℕ) (hl₀ : ∀ m, l₀ ≤ m → j ≤ Tower.m0β (T.pl.P m).β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam → ∀ i, 1 ≤ i → i < l → l₀ ≤ i →
        Kit.Weight.Bdd (C * (T.pl.P i).thetaPark) (fun m ↦ T.pl.Ufan lam k m) (j + 1) (fun s ↦
          T.pl.θL i s (T.nodeRel l s)) (Icc a' b') := by
  classical
  have hκ := hT.kpos
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hCrle := hΘ.crle
  obtain ⟨Kb, hKb1, hbgm⟩ := hbg
  obtain ⟨CΘ, hCΘ0, hRF⟩ :=
    nodeTh_rows_ring_s_unq_4_aux_rateFanU NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle j Kb (by linarith)
  obtain ⟨Csr, hCsr, hSR⟩ := hsiteRows
  obtain ⟨D₁, hD₁0, δ₁, hδ₁bd, hδ₁N, hD⟩ :=
    fanBridge_E_rows_s_asm_7_aux_disp NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle j Csr hCsr hSR
  obtain ⟨-, -, -, -, -, ⟨CU, hCU⟩, -, -, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  set Ct : ℝ := ((j : ℝ) + 4) ^ (j + 1)
  have hCt0 : 0 ≤ Ct := by positivity
  set K₀ : ℝ := max 1 (2 * D₁)
  have hK₀1 : 1 ≤ K₀ := le_max_left _ _
  set Bstr : ℝ := 65 + ((j : ℝ) + 2) * CΘ + ((j : ℝ) + 1) ^ 2 * ((1 + CΘ) * K₀ ^ (j + 1)) with hBstr
  set C : ℝ := Ct * Bstr * K₀ ^ (j + 1) * (max 1 CU) ^ (j + 1) with hC
  refine ⟨C, by positivity, ?_⟩
  intro k hk lam hlam a' b' hka hab hbk l hl1 hllam i hi1 hil hl₀i
  have hik : i ≤ k := by omega
  have hilam : i < lam := lt_of_lt_of_le hil hllam
  obtain ⟨_, _, -, -, -, -, hN1, hU1⟩ :=
    fanBridge_E_rows_s_asm_7_aux_stage NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle k hk lam hlam hka
      hbk l (by omega)
  have hw : Kit.Weight.SubMult CU (fun m ↦ T.pl.Ufan lam k m) := hCU lam k hlam
  have htk1 : T.pl.t k < T.pl.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  have hI : T.pl.t (k + 1) ∈ T.pl.I k := ⟨htk1.le, le_rfl⟩
  have hAf :=
    (siteRows_of_nodeRows_ring_s_pot_12_aux_hAf NStar Cr Cg K hK χ₀ hχ η T hT
        hΘ.core i hi1 k hik _ hI).1
  obtain ⟨R, hKin, hAmp, ⟨K₄, hH, hGl⟩, -, htInB, hτB, hNi, -, -, hident⟩ :=
    timeReg_layer_ring_s_pot_12_aux_siteIdent NStar Cr Cg K hK χ₀ hχ η T hT i hi1 k hik _ hI hAf
  obtain ⟨L, -, hLenv, hbgL⟩ := hbgm i hi1
  obtain ⟨K₅, hH5, _, -, hBT5, hNL5, hman1, -, hman3, -, -⟩ :=
    timeReg_layer_ring_s_pot_12_aux_siteIdent2 NStar Cr Cg K hK χ₀ hχ η T hT j i hi1 _ L
      (hbgL k hik _ hI)
      R hKin K₄ hH hAmp hGl
  obtain ⟨hβpos, hβle, -⟩ := (hT.state i hi1).1.beta_dyadic i i hi1 le_rfl le_rfl
  have hCgβ : 0 ≤ Cg (T.pl.P i).β := (hΘ.cg _ hβpos).le
  have hH5' := Layer.targets_ring_s_cyl_8_aux_recipeMono _ R K₅ (T.pl.N (i - 1))
      (hCrle _ hβpos hβle) hH5
  have hNthr : Layer.NthrNodeThRing g Pr Cg (T.pl.P i).β ≤ (T.pl.P i).N := by
    rw [← hNi]; exact (hNnodeThR _ hβpos).trans (hT.thresholds i hi1)
  have hjm : j ≤ (T.pl.P i).m0 := hl₀ i hl₀i
  have htki : T.pl.t (i + 1) ≤ T.pl.t k := hSF.t_strictMono.monotone (by omega)
  have htB : (T.nbg i (T.pl.t (k + 1))).tIn + (T.pl.N (i - 1))⁻¹ ≤ a' :=
    hman1.trans (hman3.le.trans (htki.trans hka.le))
  have hτ : a' < (T.nbg i (T.pl.t (k + 1))).τ := by rw [hτB]; exact hab.trans hbk
  obtain ⟨h0rows, hrows⟩ :=
    nodeTh_rows_ring_s_asm_7_aux_thrSpec Cg (T.pl.P i).β hCgβ rfl hNthr R K₅
        (T.pl.N (i - 1)) hH5' hAmp
    j L hBT5 hjm hNL5 a' htB hτ
  rw [hτB] at h0rows hrows
  set F : ℝ → R2 → ℝ := Layer.gamLayer Pr (T.pl.P i) R (T.pl.N (i - 1))
  have hFera :
      Layer.EnvSmooth (Icc (T.nbg i (T.pl.t (k + 1))).tIn (T.nbg i (T.pl.t (k + 1))).τ) F :=
    Layer.coMovingBallRows_ring_s_asm_7_aux_gamEnv Pr (T.pl.P i).β (Cg (T.pl.P i).β) rfl R K₅
      (T.pl.N (i - 1)) hH5'
  rw [htInB, hτB] at hFera
  have htIn_a : T.pl.tIn i ≤ a' := by
    have h1 : T.pl.tIn i ≤ T.pl.t i := by
      change T.pl.t (i - 1) ≤ T.pl.t i; exact hSF.t_strictMono.monotone (by omega)
    exact h1.trans ((hSF.t_strictMono.monotone (by omega : i ≤ k)).trans hka.le)
  have hFbig : Layer.EnvSmooth (Icc a' (T.pl.t (k + 1))) F :=
    hFera.mono (prod_mono (Icc_subset_Icc_left htIn_a) le_rfl)
  have hFwin : Layer.EnvSmooth (Icc a' b') F :=
    hFera.mono (prod_mono (Icc_subset_Icc htIn_a hbk.le) le_rfl)
  obtain ⟨hdSl, hd0l, -, -, hdrowsl⟩ :=
    hD k hk lam hlam a' b' hka hab hbk l hl1 (by omega) (fun h ↦ absurd h (by omega))
  obtain ⟨hdSi, hd0i, hδposi, -, hdrowsi⟩ :=
    hD k hk lam hlam a' b' hka hab hbk i hi1 (by omega) (fun h ↦ absurd h (by omega))
  set α : ℝ → R2 := fun s ↦ T.nodeRel l s - T.nodeRel i s
  have hαS : ContDiffOn ℝ ∞ α (Icc a' b') := hdSl.sub hdSi
  set Y : ℝ := δ₁ l + δ₁ i with hYdef
  have hY0 : 0 ≤ Y := add_nonneg (hδ₁bd l).1 (hδ₁bd i).1
  have hYK : Y ≤ 2 * D₁ := by have := (hδ₁bd l).2; have := (hδ₁bd i).2; linarith
  have hYrows : ∀ a, 1 ≤ a → a ≤ j + 1 → ∀ t ∈ Icc a' b', ‖iteratedDerivWithin a α (Icc a' b') t‖ ≤
      Y * T.pl.Ufan lam k a := by
    intro a ha1 haj t ht
    have huniq : UniqueDiffOn ℝ (Icc a' b') := uniqueDiffOn_Icc hab
    have h1 : ContDiffWithinAt ℝ (a : ℕ) (T.nodeRel l) (Icc a' b') t :=
      (hdSl.contDiffWithinAt ht).of_le (by exact_mod_cast le_top)
    have h2 : ContDiffWithinAt ℝ (a : ℕ) (T.nodeRel i) (Icc a' b') t :=
      (hdSi.contDiffWithinAt ht).of_le (by exact_mod_cast le_top)
    have h := iteratedDerivWithin_sub ht huniq h1 h2
    change ‖iteratedDerivWithin a (T.nodeRel l - T.nodeRel i) (Icc a' b') t‖ ≤ _
    rw [h]
    refine (norm_sub_le _ _).trans ?_
    have := hdrowsl a ha1 haj t ht; have := hdrowsi a ha1 haj t ht
    rw [hYdef]; linarith
  set ρ : ℝ := 2 * (T.pl.P i).N ^ (-2 + 2 * (T.pl.P i).β) *
      (T.pl.P i).gauge (Cg (T.pl.P i).β) with hρdef
  have hρhalf : T.pl.N i ^ (-2 + 2 * T.betaL i) * T.gaugeL Cg i = ρ / 2 := by
    rw [hρdef, hNi]; change (T.pl.P i).N ^ (-2 + 2 * (T.pl.P i).β) *
        (T.pl.P i).gauge (Cg (T.pl.P i).β) = _; ring
  have hρpos : 0 < ρ := by have h := hδposi; rw [hρhalf] at h; linarith
  have holder := nodeTh_rows_ring_s_asm_7_aux_olderSmall NStar Cr Cg K hK χ₀ hχ η T
      hT hΘ i l hi1 hil
  have hαρ : ∀ s ∈ Icc a' b', ‖α s‖ < 3 * ρ / 4 := by
    intro s hs
    have h1 := hd0l s hs
    have h2 := hd0i s hs
    rw [hρhalf] at h2 holder
    calc ‖α s‖ ≤ ‖T.nodeRel l s‖ + ‖T.nodeRel i s‖ := norm_sub_le _ _
      _ < 1 / 2 * (ρ / 2) + ρ / 2 := add_lt_add_of_lt_of_le (h1.trans_lt holder) h2
      _ = 3 * ρ / 4 := by ring
  have hEq : EqOn (fun s ↦ T.pl.θL i s (T.nodeRel l s)) (fun s ↦ F s (α s)) (Icc a' b') := by
    intro s hs
    have hs' : s ∈ Icc (T.pl.tIn i) (T.pl.t (k + 1)) := ⟨htIn_a.trans hs.1, hs.2.trans hbk.le⟩
    exact (hident s hs').2.1 (T.nodeRel l s)
  have hNpos : 0 < (T.pl.P i).N := (T.pl.P i).N_pos
  have hN1' : 1 ≤ (T.pl.P i).N := by rw [← hNi]; exact hN1 i hi1
  have hNε1 : 1 ≤ (T.pl.P i).N ^ ((T.pl.P i).β / 8) :=
    Real.one_le_rpow hN1' (by have := hβpos; positivity)
  have hθ0 : 0 ≤ (T.pl.P i).thetaPark := (T.pl.P i).thetaPark_pos.le
  have hNnn : 0 ≤ T.pl.N (i - 1) := by
    rcases Nat.eq_zero_or_pos (i - 1) with h0 | hpos
    · rw [h0]; simp only [TowerData.N, ↓reduceIte]; exact T.pl.base.N0_pos.le
    · have := hN1 (i - 1) hpos; linarith
  have hL0 : 0 ≤ L := hNnn.trans hNL5
  have hsub_win : Icc a' b' ⊆ Icc a' (T.pl.t (k + 1)) := Icc_subset_Icc_right hbk.le
  have h0' : ∀ s ∈ Icc a' b', ∀ y ∈ Metric.closedBall (0 : R2) ρ, |F s y| ≤
      65 * (T.pl.P i).thetaPark :=
    fun s hs y hy ↦ h0rows s (hsub_win hs) y hy
  have hNsplit : ∀ q : ℕ, (T.pl.P i).N ^ (((q : ℕ) : ℝ) + (T.pl.P i).β / 8) =
      (T.pl.P i).N ^ q * (T.pl.P i).N ^ ((T.pl.P i).β / 8) :=
    fun q ↦ by rw [Real.rpow_add hNpos, Real.rpow_natCast]
  have hq' : ∀ q, 1 ≤ q → q ≤ j + 1 → ∀ t ∈ Icc a' b',
      Analysis.cnormOn (Metric.closedBall (0 : R2) ρ) q (fun y ↦
        iteratedDerivWithin 0 (fun s ↦ F s y) (Icc a' b') t) ≤
        ENNReal.ofReal ((T.pl.P i).thetaPark * (T.pl.P i).N ^ q *
          (T.pl.P i).N ^ ((T.pl.P i).β / 8)) := by
    intro q _ hqj t ht
    have h := hrows 0 (Nat.zero_le _) q (by omega) t (hsub_win ht)
    have hfun : (fun y ↦ iteratedDerivWithin 0 (fun s ↦ F s y) (Icc a' b') t) =
        (fun y ↦ iteratedDerivWithin 0 (fun s' ↦
          Layer.gamLayer Pr (T.pl.P i) R (T.pl.N (i - 1)) s' y)
          (Icc a' (T.pl.t (k + 1))) t) := by
      rfl
    rw [hfun]
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [pow_zero, mul_one, hNsplit q]; ring
  have hp' : ∀ p, 1 ≤ p → p ≤ j + 1 → ∀ q ≤ j + 1, ∀ t ∈ Icc a' b',
      Analysis.cnormOn (Metric.closedBall (0 : R2) ρ) q (fun y ↦
        iteratedDerivWithin p (fun s ↦ F s y) (Icc a' b') t) ≤
        ENNReal.ofReal (CΘ * (T.pl.P i).thetaPark * (T.pl.P i).N ^ q * T.pl.Ufan lam k p) := by
    intro p hp1 hpj q hqj t ht
    have h := hrows p hpj q (by omega) t (hsub_win ht)
    have hfun : (fun y ↦ iteratedDerivWithin p (fun s ↦ F s y) (Icc a' b') t) =
        (fun y ↦ iteratedDerivWithin p (fun s' ↦
          Layer.gamLayer Pr (T.pl.P i) R (T.pl.N (i - 1)) s' y)
          (Icc a' (T.pl.t (k + 1))) t) := by
      funext y
      exact nodeTh_rows_ring_s_asm_7_aux_winShrink hFbig hab hbk.le p t ht y
    rw [hfun]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hrate := hRF k hk lam hlam i hi1 hilam L hL0 hLenv p hp1 hpj
    rw [hNi] at hrate
    rw [hNsplit q]
    have hNq0 : 0 ≤ (T.pl.P i).N ^ q := pow_nonneg hNpos.le _
    calc (T.pl.P i).thetaPark * L ^ p * ((T.pl.P i).N ^ q * (T.pl.P i).N ^ ((T.pl.P i).β / 8))
        = (T.pl.P i).thetaPark * (T.pl.P i).N ^ q *
          (L ^ p * (T.pl.P i).N ^ ((T.pl.P i).β / 8)) := by ring
      _ ≤ (T.pl.P i).thetaPark * (T.pl.P i).N ^ q * (CΘ * T.pl.Ufan lam k p) :=
        mul_le_mul_of_nonneg_left hrate (mul_nonneg hθ0 hNq0)
      _ = CΘ * (T.pl.P i).thetaPark * (T.pl.P i).N ^ q * T.pl.Ufan lam k p := by ring
  intro m hm t ht
  rw [iteratedDerivWithin_congr hEq ht]
  have hval := nodeTh_rows_ring_s_asm_7_aux_transport j hab F α ρ hρpos hFwin hαS hαρ CU
      (fun m ↦ T.pl.Ufan lam k m) hw hU1
    (T.pl.P i).thetaPark (T.pl.P i).N ((T.pl.P i).N ^ ((T.pl.P i).β / 8)) CΘ hθ0 hN1' hNε1 hCΘ0 h0'
      hq' hp' Y hY0 hYrows m hm t ht
  refine hval.trans ?_
  set N : ℝ := (T.pl.P i).N
  set Nε : ℝ := (T.pl.P i).N ^ ((T.pl.P i).β / 8)
  have hsmall : Nε * N * Y ≤ 2 * D₁ := by
    have h := nodeTh_rows_ring_s_asm_7_aux_ySmall NStar Cr Cg K hK χ₀ hχ η T hT hΘ i l
        hi1 hil D₁ hD₁0 δ₁
      (hδ₁N l (by omega) (hl₀ l (by omega))) (hδ₁N i hi1 (hl₀ i hl₀i))
    rw [hNi] at h; exact h
  have hNY0 : 0 ≤ N * Y := mul_nonneg hNpos.le hY0
  have hNY : N * Y ≤ K₀ := by
    have h1 : N * Y ≤ Nε * N * Y := by
      have := mul_le_mul_of_nonneg_right hNε1 hNY0
      calc N * Y = 1 * (N * Y) := (one_mul _).symm
        _ ≤ Nε * (N * Y) := this
        _ = Nε * N * Y := by ring
    exact h1.trans (hsmall.trans (le_max_right _ _))
  have hterm : ∀ q ∈ Finset.Icc 1 m, (Nε + CΘ) * (N * Y) ^ q ≤ (1 + CΘ) * K₀ ^ (j + 1) := by
    intro q hq
    obtain ⟨hq1, hqm⟩ := Finset.mem_Icc.1 hq
    have hpowK : (N * Y) ^ q ≤ K₀ ^ (j + 1) :=
      (pow_le_pow_left₀ hNY0 hNY q).trans (pow_le_pow_right₀ hK₀1 (by omega))
    have hpowK' : (N * Y) ^ (q - 1) ≤ K₀ ^ j :=
      (pow_le_pow_left₀ hNY0 hNY (q - 1)).trans (pow_le_pow_right₀ hK₀1 (by omega))
    have hεterm : Nε * (N * Y) ^ q ≤ K₀ ^ (j + 1) := by
      have hsplit : (N * Y) ^ q = (N * Y) * (N * Y) ^ (q - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hsplit]
      calc Nε * (N * Y * (N * Y) ^ (q - 1)) = (Nε * N * Y) * (N * Y) ^ (q - 1) := by ring
        _ ≤ (2 * D₁) * K₀ ^ j := mul_le_mul hsmall hpowK' (pow_nonneg hNY0 _) (by positivity)
        _ ≤ K₀ * K₀ ^ j := mul_le_mul_of_nonneg_right (le_max_right _ _)
            (pow_nonneg (zero_le_one.trans hK₀1) _)
        _ = K₀ ^ (j + 1) := by rw [pow_succ']
    calc (Nε + CΘ) * (N * Y) ^ q = Nε * (N * Y) ^ q + CΘ * (N * Y) ^ q := by ring
      _ ≤ K₀ ^ (j + 1) + CΘ * K₀ ^ (j + 1) :=
        add_le_add hεterm (mul_le_mul_of_nonneg_left hpowK hCΘ0)
      _ = (1 + CΘ) * K₀ ^ (j + 1) := by ring
  have hS₁ : (Nε + CΘ) * (∑ q ∈ Finset.Icc 1 m, (N * Y) ^ q) ≤
      (m : ℝ) * ((1 + CΘ) * K₀ ^ (j + 1)) := by
    rw [Finset.mul_sum]
    calc ∑ q ∈ Finset.Icc 1 m, (Nε + CΘ) * (N * Y) ^ q
        ≤ ∑ q ∈ Finset.Icc 1 m, (1 + CΘ) * K₀ ^ (j + 1) := Finset.sum_le_sum hterm
      _ = (m : ℝ) * ((1 + CΘ) * K₀ ^ (j + 1)) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  have hmj : (m : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hK0 : 0 ≤ (1 + CΘ) * K₀ ^ (j + 1) := by positivity
  have hbracket : 65 + ((m : ℝ) + 1) * CΘ + (m : ℝ) * (Nε + CΘ) *
      (∑ q ∈ Finset.Icc 1 m, (N * Y) ^ q) ≤ Bstr := by
    rw [hBstr]
    have h1 : (m : ℝ) * (Nε + CΘ) * (∑ q ∈ Finset.Icc 1 m, (N * Y) ^ q) ≤
        (m : ℝ) * ((m : ℝ) * ((1 + CΘ) * K₀ ^ (j + 1))) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hS₁ hm0
    have h2 : (m : ℝ) * ((m : ℝ) * ((1 + CΘ) * K₀ ^ (j + 1))) ≤
        ((j : ℝ) + 1) ^ 2 * ((1 + CΘ) * K₀ ^ (j + 1)) := by
      rw [← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0 hmj 2) hK0
    have h3 : ((m : ℝ) + 1) * CΘ ≤ ((j : ℝ) + 2) * CΘ :=
      mul_le_mul_of_nonneg_right (by linarith) hCΘ0
    linarith
  have hmaxY : (max 1 Y) ^ m ≤ K₀ ^ (j + 1) :=
    (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl hYK) m).trans
      (pow_le_pow_right₀ hK₀1 (by omega))
  have hmaxCU : (max 1 CU) ^ m ≤ (max 1 CU) ^ (j + 1) :=
    pow_le_pow_right₀ (le_max_left _ _) (by omega)
  have hU0 : 0 ≤ T.pl.Ufan lam k m := zero_le_one.trans (hU1 m)
  calc Ct * (T.pl.P i).thetaPark *
        (65 + ((m : ℝ) + 1) * CΘ + (m : ℝ) * (Nε + CΘ) * (∑ q ∈ Finset.Icc 1 m, (N * Y) ^ q)) *
        (max 1 Y) ^ m * (max 1 CU) ^ m * T.pl.Ufan lam k m
      ≤ Ct * (T.pl.P i).thetaPark * Bstr * K₀ ^ (j + 1) * (max 1 CU) ^ (j + 1) *
        T.pl.Ufan lam k m := by
        apply mul_le_mul_of_nonneg_right _ hU0
        apply mul_le_mul _ hmaxCU (by positivity) (by positivity)
        apply mul_le_mul _ hmaxY (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hbracket (mul_nonneg hCt0 hθ0)
    _ = C * (T.pl.P i).thetaPark * T.pl.Ufan lam k m := by rw [hC]; ring

/-- Every older swirl `θL i`, `i < l`, read at the node of layer `l`, is smooth on each stage with
weighted bound `C thetaPark_i` for the fan weights `Ufan`. -/
private theorem nodeTh_rows_ring_s_asm_7_aux_mainTest (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T j)
    (hbase : ∀ j' ≤ j + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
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
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k j)
    (hbg : ∃ Kb : ℝ, 1 ≤ Kb ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ L : ℝ, SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
      L ≤ Kb * envU Cg T j m ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
            (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R → Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
          T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ j L)
    (hNnodeThR : ∀ β : ℝ, 0 < β → Layer.NthrNodeThRing g Pr Cg β ≤ NStar β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam → ∀ i, i < l →
        ContDiffOn ℝ ∞ (fun s ↦ T.pl.θL i s (T.nodeRel l s)) (Icc a' b') ∧
        Kit.Weight.Bdd (C * (T.pl.P i).thetaPark) (fun m ↦ T.pl.Ufan lam k m) (j + 1) (fun s ↦
          T.pl.θL i s (T.nodeRel l s)) (Icc a' b') := by
  classical
  obtain ⟨l₀, hl₀⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).exceptional j
  obtain ⟨C₁, hC₁0, h₁⟩ := nodeTh_rows_ring_s_asm_7_aux_mainCrude NStar Cr Cg K hK χ₀ hχ η T hT hΘ j
      hsites hbase hsiteRows (max l₀ 1)
  obtain ⟨C₂, hC₂0, h₂⟩ := nodeTh_rows_ring_s_asm_7_aux_mainStr NStar Cr Cg K hK χ₀ hχ η T hT hΘ j
      hbg hNnodeThR hsiteRows l₀ hl₀
  obtain ⟨Csr, hCsr0, hSR⟩ := hsiteRows
  have hθ0 : ∀ i, 0 ≤ (T.pl.P i).thetaPark := fun i ↦ by
    unfold Layer.LayerParams.thetaPark; exact Real.rpow_nonneg
        (by unfold Layer.LayerParams.N; exact (Real.exp_pos _).le) _
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro k hk lam hlam a' b' hka hab hbk l hl1 hllam i hil
  refine ⟨nodeTh_rows_ring_s_asm_7_aux_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hCsr0 hSR k hk hka
      hab hbk l hl1 (by omega) i hil, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, hU1⟩ :=
    fanBridge_E_rows_s_asm_7_aux_stage NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.crle k hk lam hlam hka
      hbk l (by omega)
  intro m hm t ht
  have hW0 : 0 ≤ T.pl.Ufan lam k m := zero_le_one.trans (hU1 m)
  by_cases hi : i < max l₀ 1
  · refine (h₁ k hk lam hlam a' b' hka hab hbk l hl1 hllam i hil hi m hm t ht).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (hθ0 i)) hW0
  · push Not at hi
    have hi1 : 1 ≤ i := le_trans (le_max_right _ _) hi
    have hl₀i : l₀ ≤ i := le_trans (le_max_left _ _) hi
    refine (h₂ k hk lam hlam a' b' hka hab hbk l hl1 hllam i hi1 hil hl₀i m hm t ht).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (hθ0 i)) hW0

/-- The swirl of every older layer, read at the node of a newer one, has time rows: it is smooth on
each stage with weighted bound `C thetaPark_i` for the fan weights `Ufan`. -/
theorem nodeTh_rows_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T j)
    (Ψ X : ℕ → ℝ)
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k j)
    (hbase : ∀ j' ≤ j + 1, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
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
    (hbg : ∃ Kb : ℝ, 1 ≤ Kb ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ L : ℝ, SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
      L ≤ Kb * envU Cg T j m ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
            (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R → Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
          T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ j L)
    (hNnodeThR : ∀ β : ℝ, 0 < β → Layer.NthrNodeThRing g Pr Cg β ≤ NStar β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam → ∀ i, i < l →
        ContDiffOn ℝ ∞ (fun s ↦ T.pl.θL i s (T.nodeRel l s)) (Icc a' b') ∧
        Kit.Weight.Bdd (C * (T.pl.P i).thetaPark) (fun m ↦ T.pl.Ufan lam k m) (j + 1) (fun s ↦
          T.pl.θL i s (T.nodeRel l s)) (Icc a' b') := by
  classical
  have hbase' : ∀ j' ≤ j + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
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
  exact nodeTh_rows_ring_s_asm_7_aux_mainTest NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hsites hbase'
      hsiteRows hbg hNnodeThR

end SolutionConstruction
end Ring
end EulerBlowup
