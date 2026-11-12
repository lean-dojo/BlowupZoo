/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.TimeRates.Shear.NonlocalShear
import EulerBlowup.Layer.TimeRates.Amplitudes
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows

import EulerBlowup.Layer.TimeRates.MovingNode
public import EulerBlowup.Layer.TimeRates.Sources
import CAS.CEGA
import BoussinesqBlowup.Layer.TimeRates.Shear.StructuredShear.CorrectorRows

/-!
# Time rows of the corrector coefficient and of the shear remainder

Helpers for the time rows of the corrector coefficient and for the nonlocal part of the shear
decomposition at the node. A non-stationary phase bound with explicit constants gives the time rows
of the correction coefficient after `t₁` (`corrCoeff_timeRows_ring_s_asm_5_aux_main`). The
remainder `r_K` of the local expansion is written in real form
(`shearDecomp_nonlocal_rows_ring_s_pot_1_aux_rK_re`), and its time rows at a moving node carry the
factor `(λ / (N l)) ^ (K + 1)`, which bounds the gradient at the node of the velocity law of
`r_K / r`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {g : RingGeom}

/-- Non-stationary phase with explicit constants: the integrals of `g cos(N X + ϑ)` and
`g sin(N X + ϑ)` are at most `|N|^-Kt` times the area of the unit ball times an explicit power times
`A`. -/
private theorem corrCoeff_timeRows_ring_s_asm_5_aux_term (rg : RingGeom) (Kt : ℕ) {Qt : ℝ}
    (hQt : 0 ≤ Qt) {et : ℕ}
    (hsetup : ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
      ∃ qt : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) qt ∧
        (∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), qt y = (Layer.gradSq X y)⁻¹) ∧
        (∀ w : List (Fin 2), w.length ≤ Kt + 1 → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
          |iteratedPartialDeriv w qt y| ≤ Qt * (γ + CX) ^ et))
    {X : R2 → ℝ} {M : ℕ} {γ CX ℓ' : ℝ} (hph : PhaseRegimeRing rg X M γ CX ℓ')
    {g : R2 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgs : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    {A : ℝ} (hA : 0 ≤ A) (hgb : ∀ v : List (Fin 2), v.length ≤ Kt →
              ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv v g y| ≤ A) {N : ℝ} (hN : N ≠ 0) (ϑ : ℝ) :
    |∫ x, g x * Real.cos (N * X x + ϑ)| ≤ |N|⁻¹ ^ Kt *
        (volume.real (Metric.closedBall (0 : R2) 1) *
          ((2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et))) ^ Kt * A)) ∧
    |∫ x, g x * Real.sin (N * X x + ϑ)| ≤ |N|⁻¹ ^ Kt *
        (volume.real (Metric.closedBall (0 : R2) 1) *
          ((2 ^ (Kt + 2) * (2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et))) ^ Kt * A)) := by
  obtain ⟨qt, hqts, hqtV, hqtb⟩ := hsetup X M γ CX ℓ' hph
  obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' hph
  have hℓ0 := hph.ℓ'_pos
  have hℓ1 : ℓ' ≤ 1 := hph.ℓ'_le.trans (min_le_left _ _)
  have hγ0 : 0 ≤ γ := zero_le_one.trans hph.one_le_γ
  have hCX0 : 0 ≤ CX := hph.CX_pos.le
  have hgrad : ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), Layer.gradSq X y ≠ 0 := fun y hy ↦
    (lt_of_lt_of_le (by norm_num) (one_ninth_le_gradSq_ring rg X M γ CX ℓ' hph y hy)).ne'
  have hV2 : Metric.ball (0 : R2) (3 / 2 * ℓ') ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.ball_subset_ball (by linarith)
  have hqb : ∀ (i : Fin 2) (v : List (Fin 2)), v.length ≤ Kt + 1 →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv v (fun y ↦ pd i X y * qt y) y| ≤
            2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et) := by
    intro i
    refine Layer.abs_iteratedPartialDeriv_mul_le _ (Kt + 1) (pd i X) qt _ _
        (contDiff_top_partialDeriv (i := i) hXs) hqts ?_ hqtb
    intro v _ y hy
    have e1 : iteratedPartialDeriv v (pd i X) y = iteratedPartialDeriv (v ++ [i]) X y := by
      rw [Analysis.iterPartial_append]; rfl
    rw [e1]
    exact hXb (v ++ [i]) (by simp) y (hV2 hy)
  have hQq : 0 ≤ 2 ^ (Kt + 1) * (2 * γ + CX) * (Qt * (γ + CX) ^ et) := by positivity
  exact Layer.corrector_small_osc_aux Kt hℓ0 hℓ1 hXs hgrad hqts hqtV hQq hqb hg hgs hA hgb hN ϑ

/-- For `n ≥ 1`, `0 ≤ envScale n ≤ growth θ_seed`. -/
theorem corrCoeff_timeRows_ring_s_asm_5_aux_envScale (p : Layer.LayerParams) {κ : ℝ} {rg : RingGeom}
    {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B)
    (n : ℕ) (t : ℝ) (hN1 : 1 ≤ p.N) (hn : 1 ≤ n) (h0 : 0 ≤ R.growth t * p.thetaSeed) :
    0 ≤ envScale p R n t ∧ envScale p R n t ≤ R.growth t * p.thetaSeed := by
  have hb : 0 < p.β := p.β_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : -(p.β * ((n : ℝ) - 1)) ≤ 0 := by nlinarith
  have h1 : p.N ^ (-(p.β * ((n : ℝ) - 1))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 hexp
  have h2 : 0 ≤ p.N ^ (-(p.β * ((n : ℝ) - 1))) := Real.rpow_nonneg (zero_le_one.trans hN1) _
  unfold envScale
  exact ⟨mul_nonneg h0 h2, (mul_le_mul_of_nonneg_left h1 h0).trans_eq (mul_one _)⟩

/-- Time rows of the correction coefficient after `t₁`: it is smooth and its `j'`-th derivative is
at most `Cc (L + b σ) ^ j' N ^ (-Kexp) ν growth θ_seed`, for every `Kexp`. -/
theorem corrCoeff_timeRows_ring_s_asm_5_aux_main (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) (Kexp : ℕ) :
    ∃ Cc : ℕ → ℝ, (∀ n, 0 ≤ Cc n) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K' : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K' Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K' i L → i ≤ p.m0 →
      ∀ (t₁ bbar : ℝ), B.tIn ≤ t₁ → t₁ < B.τ →
      Nprev ≤ L → 0 ≤ bbar → (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ContDiffOn ℝ ∞ (corrCoeffN Pr p R Nprev) (Icc t₁ B.τ) ∧
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (corrCoeffN Pr p R Nprev) (Icc t₁ B.τ) t| ≤
          Cc j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(Kexp : ℝ)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, 0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set imax : ℕ := 2 * (m0β + 1) + 2 * Kexp + 4
  obtain ⟨Cω, hCω0, Nω, hω⟩ := envTimeRows_pieces_ring g Pr β Cg hCg imax
  obtain ⟨cX, hcX1, NX, hXrows⟩ := timeRows_phaseFactors_ring g β Cg
  have hpj := piece_jointSmooth_ring Pr β Cg
  choose CPL hCPL0 hCPL using Layer.phaseLeibniz_rows
  choose Qt hQt et hsetup using exists_smooth_inv_gradSq_ring g
  obtain ⟨Nar, hNar⟩ := Layer.corrCoeff_timeRows_aux_arith β hβ0 hβ1 Kexp (m0β + 1) Cg Qt et hQt Cω
      hCω0 CPL hCPL0 cX hcX1
    ((((Nat.ceil (1 / β ^ 2) : ℕ) + 1 : ℕ) : ℝ) *
      ((2 ^ (Nat.ceil (1 / β ^ 2) : ℕ) + 1 : ℕ) : ℝ) * 2)
    (volume.real (Metric.closedBall (0 : R2) 1)) (by positivity) measureReal_nonneg
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, max (max Nω NX) Nar, ?_⟩
  intro p hpβ hpN κ B R K' Nprev hH hA i L hBg hi t₁ bbar ht₁ ht₁τ hNL hbbar hamp
  have hG := hH.gauge
  have hNω : Nω ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpN
  have hNX : NX ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpN
  have hNar' : Nar ≤ p.N := le_trans (le_max_right _ _) hpN
  have hm0 : p.m0 = m0β := by simp [Layer.LayerParams.m0, hm0β, hpβ]
  have hwf := hH.wf
  have hτ : B.tIn < B.τ := hwf.tIn_lt
  set J := Icc B.tIn B.τ
  set J' := Icc t₁ B.τ
  have hNprev1 : 1 ≤ Nprev := hG.Nprev.1
  have ht₁0 : B.tIn ≤ t₁ := ht₁
  have hJ'J : J' ⊆ J := Icc_subset_Icc ht₁0 le_rfl
  have hU' : UniqueDiffOn ℝ J' := uniqueDiffOn_Icc ht₁τ
  have hL1 : 1 ≤ L := hNprev1.trans hNL
  set N := p.N with hNdef
  set ℓ' := p.gammaStar * p.ell
  have hNpos : 0 < p.N := p.N_pos
  have hν0 : 0 ≤ B.nu κ p.N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  set H : ℝ → R2 → ℝ := fun t x ↦ omegaPiecesR Pr p R Nprev t x
  set pk : ℕ → ℕ → Fin 2 → ℝ → R2 → ℝ := fun n l q s x ↦
    (piece Pr p R Nprev n).om.g l q s x * Real.cos (Layer.Pres2.phase R.X N l q s x) with hpkdef
  have hHsum : ∀ s x, H s x = ∑ n ∈ Finset.range p.M,
      ∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1),
      ∑ q : Fin 2, pk (n + 1) l q s x := fun s x ↦ rfl
  have hMX : ∀ s ∈ J, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 := Xt_le_gauge_ring g Cg p R K' Nprev hH
  have hX : Layer.EnvSmooth J R.X := (hXrows p hpβ hNX R K' Nprev hH hA i L hBg _ hMX hL1).1
  have hgS : ∀ (n l : ℕ) (q : Fin 2), 1 ≤ n →
      Layer.EnvSmooth J ((piece Pr p R Nprev n).om.g l q) := by
    intro n l q hn
    exact (hpj p hpβ R K' Nprev hH n hn l q).2.1
  have hphS : ∀ (l : ℕ) (q : Fin 2),
      Layer.EnvSmooth J (fun s x ↦ Real.cos (Layer.Pres2.phase R.X N l q s x)) := by
    intro l q
    exact Real.contDiff_cos.comp_contDiffOn ((hX.const_smul (N * (l : ℝ))).add contDiffOn_const)
  have hpkS : ∀ n l q, 1 ≤ n → Layer.EnvSmooth J (pk n l q) :=
    fun n l q hn ↦ (hgS n l q hn).mul (hphS l q)
  have hHS : Layer.EnvSmooth J H := by
    have hfun : (fun z : ℝ × R2 ↦ H z.1 z.2) = fun z ↦ ∑ n ∈ Finset.range p.M,
        ∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1), ∑ q : Fin 2,
          pk (n + 1) l q z.1 z.2 := by
      rfl
    unfold Layer.EnvSmooth
    rw [hfun]
    exact ContDiffOn.sum fun n _ ↦ ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦
        hpkS (n + 1) l q (by omega)
  have hgz : ∀ (n l : ℕ) (q : Fin 2), 1 ≤ n → ∀ s ∈ J, ∀ x ∉ Metric.closedBall (0 : R2) ℓ',
      (piece Pr p R Nprev n).om.g l q s x = 0 := by
    intro n l q hn s hs x hx
    obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K' Nprev Cg hH s hs
    exact image_eq_zero_of_notMem_tsupport fun h ↦
      hx (Metric.ball_subset_closedBall (hball ((hsp n hn l q).2.1 h)))
  have hpkz : ∀ n l q, 1 ≤ n → ∀ s ∈ J, ∀ x ∉ Metric.closedBall (0 : R2) ℓ', pk n l q s x = 0 := by
    intro n l q hn s hs x hx; simp only [hpkdef, hgz n l q hn s hs x hx, zero_mul]
  have hHz : ∀ s ∈ J, ∀ x ∉ Metric.closedBall (0 : R2) ℓ', H s x = 0 := by
    intro s hs x hx
    rw [hHsum]
    exact Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦
        hpkz (n + 1) l q (by omega) s hs x hx
  have hHS' : Layer.EnvSmooth J' H := hHS.mono (prod_mono hJ'J le_rfl)
  obtain ⟨hFC, hFid⟩ := Layer.corrCoeff_timeRows_aux_int H hHS' ℓ' (fun s hs x hx ↦
      hHz s (hJ'J hs) x hx)
  have hcorr : corrCoeffN Pr p R Nprev = fun t ↦ -(∫ x, H t x) := rfl
  refine ⟨by rw [hcorr]; exact hFC.neg, fun j' hj' t ht ↦ ?_⟩
  rw [hcorr, iteratedDerivWithin_fun_neg, hFid j' t ht, abs_neg, one_mul]
  have htJ : t ∈ J := hJ'J ht
  have hj'm : j' ≤ m0β + 1 := by omega
  set D : ℕ → ℕ → Fin 2 → R2 → ℝ :=
    fun n l q x ↦ iteratedDerivWithin j' (fun s ↦ pk n l q s x) J' t with hDdef
  have hpkS' : ∀ n l q, 1 ≤ n → Layer.EnvSmooth J' (pk n l q) :=
    fun n l q hn ↦ (hpkS n l q hn).mono (prod_mono hJ'J le_rfl)
  have hslice : ∀ n l q (x : R2), 1 ≤ n → ContDiffOn ℝ ∞ (fun s ↦ pk n l q s x) J' :=
    fun n l q x hn ↦
    (hpkS' n l q hn).comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hDsum : ∀ x, iteratedDerivWithin j' (fun s ↦ H s x) J' t =
      ∑ n ∈ Finset.range p.M, ∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1),
        ∑ q : Fin 2, D (n + 1) l q x := by
    intro x
    simp only [hHsum]
    rw [(Layer.shearDecomp_node_rows_aux_sum ht₁τ _ _ (fun n _ ↦ ContDiffOn.sum fun l _ ↦
        ContDiffOn.sum fun q _ ↦ hslice (n + 1) l q x (by omega)) j' _ ht).2]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [(Layer.shearDecomp_node_rows_aux_sum ht₁τ _ _ (fun l _ ↦ ContDiffOn.sum fun q _ ↦
        hslice (n + 1) l q x (by omega)) j' _ ht).2]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(Layer.shearDecomp_node_rows_aux_sum ht₁τ _ _ (fun q _ ↦
        hslice (n + 1) l q x (by omega)) j' _ ht).2]
  have hDint : ∀ n l q, 1 ≤ n → Integrable (D n l q) volume := by
    intro n l q hn
    have hDn := Layer.phaseLeibniz_rows_aux_dtn ht₁τ j' _ (hpkS' n l q hn)
    refine (Layer.timeRows_recip_aux_slice ht₁τ _ hDn t
        ht).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : R2) ℓ') fun x hx ↦ ?_)
    by_contra h
    exact hx (Layer.corrCoeff_timeRows_aux_zero (pk n l q) ℓ' (fun s hs x hx ↦
        hpkz n l q hn s (hJ'J hs) x hx) j' t ht x h)
  set T₀ : ℝ := ((p.M + 1 : ℕ) : ℝ) * ((2 ^ p.M + 1 : ℕ) : ℝ) * 2 with hT₀
  set bnd : ℝ := (L + bbar * B.sigma κ) ^ j' * N ^ (-(Kexp : ℝ)) *
      (B.nu κ N * (R.growth t * p.thetaSeed)) / T₀ with hbnd
  have hT₀pos : 0 < T₀ := by positivity
  have hgr : 0 ≤ R.growth t := (hA t htJ).1
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLb : L ≤ L + bbar * B.sigma κ := le_add_of_nonneg_right (mul_nonneg hbbar hσ0)
  have hbnd0 : 0 ≤ bnd := by positivity
  have hpacket : ∀ n, 1 ≤ n → n ≤ p.M →
      ∀ l ∈ Finset.range ((piece Pr p R Nprev n).om.L + 1), ∀ q : Fin 2,
      |∫ x, D n l q x| ≤ bnd := by
    intro n hn1 hnM l hl q
    rcases Nat.eq_zero_or_pos l with rfl | hl1
    · have hD0 : D n 0 q = fun _ ↦ 0 := by
        funext x
        have h0 := (piece_bands_ring Pr p R Nprev n hn1).2.2.2.2.2.1 q
        have : (fun s ↦ pk n 0 q s x) = fun _ ↦ 0 := by cas
        simp only [hDdef, this, iteratedDerivWithin_const]; simp
      rw [hD0, integral_zero, abs_zero]; exact hbnd0
    set Kt : ℕ := 2 * j' + 2 * Kexp + 4
    have hKt : Kt ≤ imax := by omega
    set Lb := L + bbar * B.sigma κ
    set gE : ℝ → R2 → ℝ := fun s x ↦ (piece Pr p R Nprev n).om.g l q s x
    have hET : Layer.EnvTimeRows J' gE ℓ' (fun n' t ↦
        B.nu κ N * l * (Cω n' * Real.log N ^ Cω n' * Lb ^ n' *
        envScale p R n t * Layer.lamPow p n')) (N ^ (2 * p.β)) (N * l) (i + 1) imax :=
      (Layer.phaseTimeRows_restrict ht₁τ ht₁0 le_rfl).2 _ _ _ _ _ _ _
        (hω p hpβ hNω R K' Nprev hH hA i L hBg hNL bbar hbbar hamp n hn1 hnM l hl1 q).2
    have hBg' : BgTimeDataRing κ p B K' (j' - 1) L := bgTimeDataRing_mono hBg (by omega)
    obtain ⟨hXS', hΞ1, hP1, hΘX1, hXr⟩ :=
      (Layer.phaseTimeRows_restrict ht₁τ ht₁0 le_rfl).1 _ _ _ _ _ _
      (hXrows p hpβ hNX R K' Nprev hH hA (j' - 1) L hBg' _ hMX hL1)
    set Ξ₀ : ℝ := cX * (1 + |p.gauge Cg ^ 2|)
    set P : ℝ := K'.P
    set ΘX : ℝ := Layer.rowG cX (j' - 1 + 1) * (L + P ^ 2)
    have hΞ0 : 0 ≤ Ξ₀ := zero_le_one.trans hΞ1
    have hphase := hH.phase t htJ
    have hℓpos : 0 < ℓ' := hphase.ℓ'_pos
    set V : Set R2 := Metric.ball (0 : R2) (3 / 2 * ℓ')
    have hVopen : IsOpen V := Metric.isOpen_ball
    have hV2 : V ⊆ Metric.ball (0 : R2) (2 * ℓ') := Metric.ball_subset_ball (by linarith)
    have hNl0 : 0 ≤ N * (l : ℝ) := by positivity
    have hPL := fun a (ha : a ≤ j') ↦
        hCPL j' Kt ht₁τ R.X (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (0 : ℝ)) (N * l)
      hXS' contDiffOn_const contDiffOn_const hNl0 a ha
    have hphaseRows : ∀ n', 1 ≤ n' → n' ≤ j' → ∀ s ∈ J', ∀ w : List (Fin 2),
        w.length ≤ Kt → ∀ y ∈ V,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ R.X s x) J' s) y| ≤
            Ξ₀ * P ^ w.length * ΘX ^ n' := by
      intro n' hn' hn'j s hs w _ y hy
      refine (hXr n' hn' (by omega) s hs w y (hV2 hy)).trans ?_
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (Nat.sub_le _ _)) hΞ0)
        (pow_nonneg (zero_le_one.trans hΘX1) _)
    have hTrows : ∀ n' ≤ j', ∀ s ∈ J', ∀ w : List (Fin 2), w.length ≤ Kt → ∀ y ∈ V,
        |iteratedPartialDeriv w (fun _ ↦ iteratedDerivWithin n' (fun _ ↦ (1 : ℝ)) J' s) y| ≤
            1 * P ^ w.length * ΘX ^ n' ∧
        |iteratedPartialDeriv w (fun _ ↦ iteratedDerivWithin n' (fun _ ↦ (0 : ℝ)) J' s) y| ≤
            1 * P ^ w.length * ΘX ^ n' :=
      fun n' _ s _ w _ y _ ↦
            ⟨Layer.corrCoeff_timeRows_aux_constRows 1 P ΘX (by simp) hP1 hΘX1 n' s w y,
        Layer.corrCoeff_timeRows_aux_constRows 0 P ΘX (by simp) hP1 hΘX1 n' s w y⟩
    set Pa : ℕ → R2 → ℝ := fun a ↦
        Layer.twistRe J' (N * l) R.X (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (0 : ℝ)) a t
    set Qa : ℕ → R2 → ℝ := fun a ↦
        Layer.twistIm J' (N * l) R.X (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (0 : ℝ)) a t
    have hPQs : ∀ a ≤ j', ContDiff ℝ ∞ (Pa a) ∧ ContDiff ℝ ∞ (Qa a) := fun a ha ↦
      ⟨Layer.timeRows_recip_aux_slice ht₁τ _ (hPL a ha).1 t ht,
        Layer.timeRows_recip_aux_slice ht₁τ _ (hPL a ha).2.1 t ht⟩
    have hPQb : ∀ a ≤ j', ∀ w : List (Fin 2), w.length ≤ Kt → ∀ y ∈ V,
        |iteratedPartialDeriv w (Pa a) y| ≤ CPL j' Kt * (1 + N * l * Ξ₀) ^ a * 1 * P ^ Kt * ΘX ^ a ∧
        |iteratedPartialDeriv w (Qa a) y| ≤ CPL j' Kt * (1 + N * l * Ξ₀) ^ a * 1 * P ^
            Kt * ΘX ^ a := by
      intro a ha w hw y hy
      have h := (hPL a ha).2.2.2.2 V Ξ₀ P ΘX 1 hVopen hΞ0 hP1 hΘX1 zero_le_one hphaseRows
          hTrows t ht w hw y hy
      have hPw : P ^ w.length ≤ P ^ Kt := pow_le_pow_right₀ hP1 hw
      have hc : 0 ≤ CPL j' Kt * (1 + N * l * Ξ₀) ^ a * 1 := by have := hCPL0 j' Kt; positivity
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPw hc)
          (pow_nonneg (zero_le_one.trans hΘX1) _)),
        h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPw hc)
          (pow_nonneg (zero_le_one.trans hΘX1) _))⟩
    set ga : ℕ → R2 → ℝ := fun a x ↦ iteratedDerivWithin a (fun s ↦ gE s x) J' t with hgadef
    have hga : ∀ a ≤ j', Layer.EnvHyp (ga a) ℓ' (B.nu κ N * l * (Cω a * Real.log N ^ Cω a * Lb ^ a *
        envScale p R n t * Layer.lamPow p a)) (N ^ (2 * p.β)) (N * l) imax := fun a ha ↦
          hET.2 a (by omega) t ht
    set Gb : ℕ → ℝ := fun a ↦
        B.nu κ N * l * (Cω a * Real.log N ^ Cω a * Lb ^ a * envScale p R n t * N ^ (2 * β * a))
      with hGbdef
    have hGfb : ∀ a, B.nu κ N * l *
        (Cω a * Real.log N ^ Cω a * Lb ^ a * envScale p R n t * Layer.lamPow p a) = Gb a := by
      intro a; simp only [hGbdef, Layer.lamPow, hpβ, ← hNdef]
    have hlamβ : (N : ℝ) ^ (2 * p.β) = N ^ (2 * β) := by rw [hpβ]
    have hGf0 : ∀ a ≤ j', 0 ≤ Gb a := fun a ha ↦ hGfb a ▸ (hga a ha).G0_nonneg
    have hlam1 : (1 : ℝ) ≤ N ^ (2 * β) := hlamβ ▸ (hga 0 (Nat.zero_le _)).one_le_lam
    have hgab : ∀ a ≤ j', ∀ v : List (Fin 2), v.length ≤ Kt → ∀ y ∈ V,
        |iteratedPartialDeriv v (ga a) y| ≤ Gb a * (N ^ (2 * β)) ^ Kt := by
      intro a ha v hv y _
      have h1 := Analysis.abs_iterPartial_le_of_cnorm_le
          (by have := (hga a ha).G0_nonneg; positivity)
        ((hga a ha).bound v.length (hv.trans hKt)) v le_rfl y
      rw [hGfb a, hlamβ] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam1 hv) (hGf0 a ha))
    set Ac : R2 → ℝ := fun y ↦ ∑ a ∈ Finset.range (j' + 1),
        (j'.choose a : ℝ) * (ga a y * Pa (j' - a) y) with hAcdef
    set As : R2 → ℝ := fun y ↦ ∑ a ∈ Finset.range (j' + 1),
        (j'.choose a : ℝ) * (ga a y * Qa (j' - a) y) with hAsdef
    have hmemr : ∀ {a}, a ∈ Finset.range (j' + 1) → a ≤ j' :=
      fun ha ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hDeq : ∀ y, D n l q y = Ac y * Real.cos (N * l * R.X t y + Analysis.slotPhase q) -
        As y * Real.sin (N * l * R.X t y + Analysis.slotPhase q) := by
      intro y
      have hgy : ContDiffWithinAt ℝ j' (fun s ↦ gE s y) J' t :=
        (((hgS n l q hn1).mono (prod_mono hJ'J le_rfl)).comp (contDiffOn_id.prodMk contDiffOn_const)
          (fun s hs ↦ ⟨hs, mem_univ _⟩) t ht).of_le (by exact_mod_cast le_top)
      have hcy : ContDiffWithinAt ℝ j' (fun s ↦ Real.cos (Layer.Pres2.phase R.X N l q s y)) J' t :=
        (((hphS l q).mono (prod_mono hJ'J le_rfl)).comp (contDiffOn_id.prodMk contDiffOn_const)
          (fun s hs ↦ ⟨hs, mem_univ _⟩) t ht).of_le (by exact_mod_cast le_top)
      have hmul := iteratedDerivWithin_mul ht hU' hgy hcy
      have hcos : ∀ a ≤ j', iteratedDerivWithin a (fun s ↦
          Real.cos (Layer.Pres2.phase R.X N l q s y)) J' t =
          Real.cos (N * l * R.X t y + Analysis.slotPhase q) * Pa a y -
            Real.sin (N * l * R.X t y + Analysis.slotPhase q) * Qa a y := by
        intro a ha
        have := (hPL a ha).2.2.1 (Analysis.slotPhase q) t ht y
        simpa [Layer.Pres2.phase] using this
      change iteratedDerivWithin j' (fun s ↦
          gE s y * Real.cos (Layer.Pres2.phase R.X N l q s y)) J' t = _
      rw [show (fun s ↦ gE s y * Real.cos (Layer.Pres2.phase R.X N l q s y)) =
        (fun s ↦ gE s y) * (fun s ↦ Real.cos (Layer.Pres2.phase R.X N l q s y)) from rfl, hmul]
      simp only [hAcdef, hAsdef, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hcos (j' - a) (Nat.sub_le _ _)]
      simp only [hgadef]
      ring
    have hPQsj : ∀ a ∈ Finset.range (j' + 1), ContDiff ℝ ∞ (Pa (j' - a)) ∧
        ContDiff ℝ ∞ (Qa (j' - a)) :=
      fun a _ ↦ hPQs (j' - a) (Nat.sub_le _ _)
    have hAcS : ContDiff ℝ (⊤ : ℕ∞) Ac := ContDiff.sum fun a ha ↦
      contDiff_const.mul (((hga a (hmemr ha)).smooth).mul (hPQsj a ha).1)
    have hAsS : ContDiff ℝ (⊤ : ℕ∞) As := ContDiff.sum fun a ha ↦
      contDiff_const.mul (((hga a (hmemr ha)).smooth).mul (hPQsj a ha).2)
    set Kc : Set R2 := ⋃ a ∈ Finset.range (j' + 1), tsupport (ga a)
    have hKcl : IsClosed Kc := isClosed_biUnion_finset fun a _ ↦ isClosed_tsupport _
    have hKball : Kc ⊆ Metric.ball (0 : R2) ℓ' := Set.iUnion₂_subset fun a ha ↦
        (hga a (hmemr ha)).supp
    have hzero : ∀ (F : ℕ → R2 → ℝ) (y : R2), y ∉ Kc →
        (∑ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ) * (ga a y * F a y)) = 0 := by
      intro F y hy
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have : ga a y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (Set.mem_biUnion ha h)
      rw [this, zero_mul, mul_zero]
    have hAcsupp : tsupport Ac ⊆ Metric.ball (0 : R2) ℓ' :=
      (closure_minimal (fun y hy ↦ by
        by_contra h; exact hy (hzero (fun a ↦ Pa (j' - a)) y h)) hKcl).trans hKball
    have hAssupp : tsupport As ⊆ Metric.ball (0 : R2) ℓ' :=
      (closure_minimal (fun y hy ↦ by
        by_contra h; exact hy (hzero (fun a ↦ Qa (j' - a)) y h)) hKcl).trans hKball
    set A : ℝ := ∑ a ∈ Finset.range (j' + 1),
        (j'.choose a : ℝ) * (2 ^ Kt * (Gb a * (N ^ (2 * β)) ^ Kt) *
      (CPL j' Kt * (1 + N * l * Ξ₀) ^ (j' - a) * 1 * P ^ Kt * ΘX ^ (j' - a)))
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun a ha ↦ by
      have := hGf0 a (hmemr ha); have := hCPL0 j' Kt; have := zero_le_one.trans hΘX1; positivity
    have hAmp : ∀ (F : ℕ → R2 → ℝ), (∀ a ≤ j', ContDiff ℝ ∞ (F a)) →
        (∀ a ≤ j', ∀ w : List (Fin 2), w.length ≤ Kt → ∀ y ∈ V,
          |iteratedPartialDeriv w (F a) y| ≤
              CPL j' Kt * (1 + N * l * Ξ₀) ^ a * 1 * P ^ Kt * ΘX ^ a) →
        ∀ v : List (Fin 2), v.length ≤ Kt → ∀ y ∈ V,
          |iteratedPartialDeriv v (fun y ↦ ∑ a ∈ Finset.range (j' + 1),
              (j'.choose a : ℝ) * (ga a y * F (j' - a) y)) y| ≤ A := by
      intro F hFs hFb v hv y hy
      rw [Analysis.iterPartial_finset_sum _ _ (fun a ha ↦ contDiff_const.mul
        (((hga a (hmemr ha)).smooth).mul (hFs (j' - a) (Nat.sub_le _ _)))) v]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
      rw [Analysis.iterPartial_const_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j'.choose a : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Layer.abs_iteratedPartialDeriv_mul_le V Kt (ga a) (F (j' - a)) _ _
          (hga a (hmemr ha)).smooth
        (hFs (j' - a) (Nat.sub_le _ _)) (hgab a (hmemr ha))
          (hFb (j' - a) (Nat.sub_le _ _)) v hv y hy
    have hAcb := hAmp (fun a ↦ Pa a) (fun a ha ↦ (hPQs a ha).1) (fun a ha w hw y hy ↦
        (hPQb a ha w hw y hy).1)
    have hAsb := hAmp (fun a ↦ Qa a) (fun a ha ↦ (hPQs a ha).2) (fun a ha w hw y hy ↦
        (hPQb a ha w hw y hy).2)
    have hNl : N * (l : ℝ) ≠ 0 := mul_ne_zero hNpos.ne' (by positivity)
    have htermC :=
      (corrCoeff_timeRows_ring_s_asm_5_aux_term g Kt (hQt (Kt + 1)) (hsetup (Kt + 1)) hphase hAcS
          hAcsupp hA0 hAcb hNl
      (Analysis.slotPhase q)).1
    have htermS :=
      (corrCoeff_timeRows_ring_s_asm_5_aux_term g Kt (hQt (Kt + 1)) (hsetup (Kt + 1)) hphase hAsS
          hAssupp hA0 hAsb hNl
      (Analysis.slotPhase q)).2
    have hcont : ∀ {f : R2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → tsupport f ⊆ Metric.ball (0 : R2) ℓ' →
        ∀ (φ : R2 → ℝ), Continuous φ → Integrable (fun y ↦ f y * φ y) volume := by
      intro f hf hfs φ hφ
      refine (hf.continuous.mul hφ).integrable_of_hasCompactSupport ?_
      exact (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) ℓ')
        ((subset_tsupport f).trans (hfs.trans Metric.ball_subset_closedBall))).mul_right
    have hXc : Continuous (R.X t) := (Layer.timeRows_recip_aux_slice hτ _ hX t htJ).continuous
    have hθc : Continuous fun y ↦ N * l * R.X t y + Analysis.slotPhase q := by fun_prop
    have hI1 : Integrable (fun y ↦
        Ac y * Real.cos (N * l * R.X t y + Analysis.slotPhase q)) volume :=
      hcont hAcS hAcsupp (fun y ↦ Real.cos (N * l * R.X t y + Analysis.slotPhase q))
        (Real.continuous_cos.comp hθc)
    have hI2 : Integrable (fun y ↦
        As y * Real.sin (N * l * R.X t y + Analysis.slotPhase q)) volume :=
      hcont hAsS hAssupp (fun y ↦ Real.sin (N * l * R.X t y + Analysis.slotPhase q))
        (Real.continuous_sin.comp hθc)
    have hsplit : (∫ x, D n l q x) =
        (∫ y, Ac y * Real.cos (N * l * R.X t y + Analysis.slotPhase q)) -
        ∫ y, As y * Real.sin (N * l * R.X t y + Analysis.slotPhase q) := by
      rw [← integral_sub hI1 hI2]
      exact integral_congr_ae (Filter.Eventually.of_forall hDeq)
    rw [hsplit]
    refine (abs_sub _ _).trans ((add_le_add htermC htermS).trans ?_)
    have hT₀eq :
        T₀ = ((((Nat.ceil (1 / β ^ 2) : ℕ) + 1 : ℕ) : ℝ) *
          ((2 ^ (Nat.ceil (1 / β ^ 2) : ℕ) + 1 : ℕ) : ℝ) * 2) := by
      have hM : p.M = Nat.ceil (1 / β ^ 2) := by simp [Layer.LayerParams.M, hpβ]
      simp [hT₀, hM]
    have hN1 : (1 : ℝ) ≤ p.N := (Real.one_le_exp zero_le_one).trans hG.N_ge
    obtain ⟨hES0, hES⟩ := corrCoeff_timeRows_ring_s_asm_5_aux_envScale p R n t hN1 hn1
        (mul_nonneg hgr hΘ.le)
    have hMXle : |p.gauge Cg ^ 2| ≤ (Real.log N ^ Cg) ^ 2 := by
      rw [abs_of_nonneg (by positivity), hNdef]; exact le_rfl
    have hfin := hNar j' hj'm N p.gammaStar K'.CX P L Lb Ξ₀ (p.gauge Cg ^ 2) (B.nu κ N)
        (R.growth t * p.thetaSeed)
      (envScale p R n t) l hNar' hG.N_ge hG.gammaStar hG.CX (zero_le_one.trans hphase.one_le_γ)
        hphase.CX_pos.le
      hP1 hG.P hBg.planar.P2_le hL1 hLb rfl hMXle hν0 (mul_nonneg hgr hΘ.le) hES0 hES
      (by exact_mod_cast hl1)
    rw [← two_mul, hbnd, hT₀eq]
    exact hfin
  rw [funext hDsum, integral_finsetSum _ (fun n _ ↦ integrable_finsetSum _ fun l _ ↦
    integrable_finsetSum _ fun q _ ↦ hDint (n + 1) l q (by omega))]
  have hbands : ∀ n ∈ Finset.range p.M, ((piece Pr p R Nprev (n + 1)).om.L + 1 : ℕ) ≤
      2 ^ p.M + 1 := by
    intro n hn
    have h1 := (piece_bands_ring Pr p R Nprev (n + 1) (by omega)).2.1
    have h2 : 2 ^ (n + 1) ≤ 2 ^ p.M :=
      Nat.pow_le_pow_right (by norm_num) (by have := Finset.mem_range.1 hn; omega)
    omega
  calc |∑ n ∈ Finset.range p.M, ∫ x, ∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1),
        ∑ q : Fin 2,
        D (n + 1) l q x|
      ≤ ∑ n ∈ Finset.range p.M, |∫ x, ∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1),
        ∑ q : Fin 2,
          D (n + 1) l q x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range p.M, ((2 ^ p.M + 1 : ℕ) : ℝ) * (2 * bnd) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn1 : 1 ≤ n + 1 := by omega
        have hnM : n + 1 ≤ p.M := by have := Finset.mem_range.1 hn; omega
        rw [integral_finsetSum _ (fun l _ ↦ integrable_finsetSum _ fun q _ ↦ hDint (n + 1) l q hn1)]
        calc |∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1), ∫ x, ∑ q : Fin 2,
              D (n + 1) l q x|
            ≤ ∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1), |∫ x, ∑ q : Fin 2,
              D (n + 1) l q x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).om.L + 1), 2 * bnd := by
              refine Finset.sum_le_sum fun l hl ↦ ?_
              rw [integral_finsetSum _ (fun q _ ↦ hDint (n + 1) l q hn1)]
              calc |∑ q : Fin 2, ∫ x, D (n + 1) l q x| ≤ ∑ q : Fin 2, |∫ x, D (n + 1) l q x| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _q : Fin 2, bnd := Finset.sum_le_sum fun q _ ↦ hpacket (n + 1) hn1 hnM l hl q
                _ = 2 * bnd := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, Nat.cast_ofNat]
          _ = (((piece Pr p R Nprev (n + 1)).om.L + 1 : ℕ) : ℝ) * (2 * bnd) := by simp
          _ ≤ ((2 ^ p.M + 1 : ℕ) : ℝ) * (2 * bnd) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hbands n hn) (by positivity)
    _ = (p.M : ℝ) * (((2 ^ p.M + 1 : ℕ) : ℝ) * (2 * bnd)) := by norm_num
    _ ≤ ((p.M + 1 : ℕ) : ℝ) * (((2 ^ p.M + 1 : ℕ) : ℝ) * (2 * bnd)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ p.M) (by positivity)
    _ = T₀ * bnd := by simp only [hT₀]; ring
    _ = (L + bbar * B.sigma κ) ^ j' * N ^ (-(Kexp : ℝ)) *
        (B.nu κ N * (R.growth t * p.thetaSeed)) := by
        rw [hbnd]; field_simp

/-- The remainder `r_K` in real form:
`cos(Nφ + ϑ) N² |∇φ|² Re a_{K+1} - sin(Nφ + ϑ) N² |∇φ|² Im a_{K+1}`. -/
theorem shearDecomp_nonlocal_rows_ring_s_pot_1_aux_rK_re (rg : RingGeom) (xc : R2) (N : ℝ)
    (φl : R2 → ℝ) (ϑ : ℝ)
    (g : R2 → ℝ) (K : ℕ) (x : R2) :
    rKRing rg xc N φl ϑ g K x =
      Real.cos (N * φl x + ϑ) * (N ^ 2 * Layer.gradSq φl x * (aRing rg xc N φl g (K + 1) x).re) -
        Real.sin (N * φl x + ϑ) *
          (N ^ 2 * Layer.gradSq φl x * (aRing rg xc N φl g (K + 1) x).im) := by
  unfold rKRing
  rw [mul_assoc, Complex.mul_re, Complex.exp_re, Complex.exp_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, zero_add, add_zero, Real.exp_zero, one_mul]

/-- `∑ binom(n, i) U ^ i W ^ (n - i) ≤ (2 U) ^ n` for `0 ≤ W ≤ U`. -/
theorem shearDecomp_nonlocal_rows_ring_s_pot_1_aux_binom (n : ℕ) (U W : ℝ) (hW : 0 ≤ W)
    (hWU : W ≤ U) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * U ^ i * W ^ (n - i) ≤ (2 * U) ^ n := by
  have hU : 0 ≤ U := hW.trans hWU
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * U ^ i * W ^ (n - i)
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * U ^ n := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc (n.choose i : ℝ) * U ^ i * W ^ (n - i) ≤ (n.choose i : ℝ) * U ^ i * U ^ (n - i) := by
              gcongr
          _ = (n.choose i : ℝ) * U ^ n := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi']
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * U ^ n := by rw [Finset.sum_mul]
    _ = (2 * U) ^ n := by
        rw [mul_pow]
        congr 1
        exact_mod_cast Nat.sum_range_choose n

/-- Time rows of the remainder `r_K` at a moving node, with the factor `(λ / (N l)) ^ (K + 1)`. -/
private theorem shearDecomp_nonlocal_rows_ring_s_pot_1_aux_hrows (rg : RingGeom) (jm imax K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      jm + 2 + 2 * (K + 1) ≤ imax →
    ∀ (ϑ : ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ rKRing rg (xc z.1) N (Layer.phiL l (X z.1)) ϑ (g z.1) K z.2)
        (Icc a b ×ˢ univ) ∧
      (∀ s ∈ Icc a b, tsupport (fun y ↦ rKRing rg (xc s) N (Layer.phiL l (X s)) ϑ (g s) K y) ⊆
        Metric.ball (0 : R2) ℓ') ∧
      ∀ (Gc Θ₂ : ℝ), 0 ≤ Gc → μ * Θ ≤ Θ₂ →
      (∀ n ≤ jm, ∀ t ∈ Icc a b, Layer.phaseConv G (μ * Θ) n t ≤ Gc * Θ₂ ^ n) →
      ∀ n ≤ jm, ∀ w : List (Fin 2), n + w.length ≤ jm + 2 → ∀ t ∈ Icc a b, ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ rKRing rg (xc s) N (Layer.phiL l (X s)) ϑ (g s) K x) (Icc a b) t) y| ≤
          (C * (γ + CX + Ξ₀ + Ξc) ^ e * Gc * (lam / (N * l)) ^ (K + 1)) *
            (2 * ((1 + 4 * N * l * Ξ₀ * ℓ') * Θ₂)) ^ n *
              (2 * (lam + N * l * (2 * γ + CX + Ξ₀))) ^ w.length := by
  obtain ⟨CT, hCT0, eT, hT⟩ := timeRows_rK_envelope_ring_s_asm_5_aux_main rg jm imax K
  refine ⟨2 * 2 ^ ((jm + 2) ^ 2) * CT, by positivity, eT, ?_⟩
  intro a b hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hrate N hN l hl g G lam hg
      hμlam hr0lam hKi ϑ
  obtain ⟨_, hlam1, hlamN, _, _, -, -⟩ := Layer.timeRows_parA_aux_grows hab hg
  have hXs := hXr.1
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hℓ : 0 < ℓ' := (hX a ha).ℓ'_pos
  have hγ := (hX a ha).one_le_γ
  have hCX := (hX a ha).CX_pos
  have hN0 : 0 < N := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hNl : 0 < N * l := mul_pos hN0 hl0
  have hlam0 : 0 ≤ lam := by linarith
  have hΘ0 : 0 ≤ Θ := by linarith
  have hX0 : ∀ s ∈ Icc a b, X s 0 = 0 := fun s hs ↦ (hX s hs).hx.zero
  obtain ⟨hTrs, hTis, _, hTrows⟩ :=
    hT hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hrate N hN l hl g G lam hg hμlam hr0lam
  set Tr : ℝ → R2 → ℝ := fun s x ↦ N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
    (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (K + 1) x).re with hTr
  set Ti : ℝ → R2 → ℝ := fun s x ↦ N ^ 2 * Layer.gradSq (Layer.phiL l (X s)) x *
    (aRing rg (xc s) N (Layer.phiL l (X s)) (g s) (K + 1) x).im with hTi
  set Cf : ℝ → R2 → ℝ := fun s y ↦ Real.cos ((N * l) * X s y + ϑ) with hCfd
  set Sf : ℝ → R2 → ℝ := fun s y ↦ Real.sin ((N * l) * X s y + ϑ) with hSfd
  set om : ℝ → R2 → ℝ := fun s y ↦ rKRing rg (xc s) N (Layer.phiL l (X s)) ϑ (g s) K y with hom
  have homeq : ∀ s y, om s y = Cf s y * Tr s y - Sf s y * Ti s y := by
    intro s y
    simp only [hom, hTr, hTi, hCfd, hSfd,
        shearDecomp_nonlocal_rows_ring_s_pot_1_aux_rK_re, Layer.phiL]
    ring_nf
  have homfun : om = fun s y ↦ Cf s y * Tr s y + (-1) * (Sf s y * Ti s y) := by
    funext s y; rw [homeq]; ring
  have hphase : Layer.EnvSmooth (Icc a b) (fun s y ↦ (N * l) * X s y + ϑ) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (N * l) * X z.1 z.2 + ϑ) (Icc a b ×ˢ univ)
    exact (contDiffOn_const.mul hXs).add contDiffOn_const
  have hCfs : Layer.EnvSmooth (Icc a b) Cf := hphase.cos
  have hSfs : Layer.EnvSmooth (Icc a b) Sf := hphase.sin
  have homs : Layer.EnvSmooth (Icc a b) om := by
    rw [homfun]; exact (hCfs.mul hTrs).add (contDiffOn_const.mul (hSfs.mul hTis))
  have hgsl := fun s hs ↦ Layer.timeRows_parA_aux_gslice hg s hs
  have hsupp : ∀ s ∈ Icc a b, tsupport (om s) ⊆ Metric.ball (0 : R2) ℓ' := by
    intro s hs
    have hks :=
      (contDiff_aRing_tsupport_subset rg (xc s) (hxc s hs) (X s) M γ CX ℓ' (hX s hs)
          N hN l hl (g s)
      (hgsl s hs).1 (hgsl s hs).2 (K + 1)).2
    refine (closure_mono ?_).trans (hks.trans (hgsl s hs).2)
    intro y hy
    rw [Function.mem_support] at hy ⊢
    intro h0
    apply hy
    change rKRing rg (xc s) N (Layer.phiL l (X s)) ϑ (g s) K y = 0
    unfold rKRing; rw [h0, mul_zero, Complex.zero_re]
  refine ⟨homs, hsupp, ?_⟩
  intro Gc Θ₂ hGc0 hΘ₂ hGgeo n hn w hnw t ht y
  have hΘΘ : Θ ≤ Θ₂ := le_trans (by nlinarith) hΘ₂
  have hΘ20 : 0 ≤ Θ₂ := hΘ0.trans hΘΘ
  set Λ : ℝ := lam + N * l * (2 * γ + CX + Ξ₀) with hΛ
  set τ : ℝ := (1 + 4 * N * l * Ξ₀ * ℓ') * Θ₂ with hτ
  have hΛlam : lam ≤ Λ := by
    have h0 : 0 ≤ N * l * (2 * γ + CX + Ξ₀) := by positivity
    rw [hΛ]; linarith
  have hΛ1 : 1 ≤ Λ := hlam1.trans hΛlam
  have hμΛ : μ ≤ Λ := hμlam.trans hΛlam
  have hτΘ : Θ₂ ≤ τ := by
    have h0 : 0 ≤ 4 * N * l * Ξ₀ * ℓ' * Θ₂ := by positivity
    rw [hτ]; linarith
  have hτ0 : 0 ≤ τ := hΘ20.trans hτΘ
  set A : ℝ := CT * (γ + CX + Ξ₀ + Ξc) ^ eT * Gc * (lam / (N * l)) ^ (K + 1) with hA
  set S : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
  have hSo : IsOpen S := Metric.isOpen_ball
  have hrowX1 : ∀ m, 1 ≤ m → m ≤ jm → ∀ (i : Fin 2), ∀ z ∈ S,
      |iteratedPartialDeriv [i] (fun x ↦ iteratedDerivWithin m (fun s' ↦ X s' x) (Icc a b) t) z| ≤
          Ξ₀ * Θ ^ m := by
    intro m hm1 hm i z hz
    have h := hXr.2.2.2.2 m hm1 hm t ht [i] z hz
    simpa using h
  have hDt : ∀ m, 1 ≤ m → m ≤ jm → ∀ (v : List (Fin 2)), ∀ z ∈ S,
      |(N * l) * iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin m (fun s' ↦ X s' x) (Icc a b) t) z| ≤
        1 * τ ^ m * Λ ^ v.length := by
    intro m hm1 hm v z hz
    rw [abs_mul, abs_of_pos hNl, one_mul]
    have hτm : (4 * N * l * Ξ₀ * ℓ') * Θ₂ ^ m ≤ τ ^ m := by
      rw [hτ, mul_pow]
      have h1 : 4 * N * l * Ξ₀ * ℓ' ≤ (1 + 4 * N * l * Ξ₀ * ℓ') ^ m := by
        calc 4 * N * l * Ξ₀ * ℓ' ≤ (1 + 4 * N * l * Ξ₀ * ℓ') ^ 1 := by rw [pow_one]; linarith
          _ ≤ (1 + 4 * N * l * Ξ₀ * ℓ') ^ m :=
              pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ 4 * N * l * Ξ₀ * ℓ' by positivity]) hm1
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    rcases v with _ | ⟨i, v'⟩
    · have hnode := Layer.shearDecomp_nonlocal_rows_aux_node hab X hXs hX0 m t ht (2 * ℓ')
          (Ξ₀ * Θ ^ m) (by linarith)
        (by positivity) (hrowX1 m hm1 hm) z hz
      simp only [iteratedPartialDeriv_word, List.length_nil, pow_zero, mul_one]
      calc N * l * |iteratedDerivWithin m (fun s' ↦ X s' z) (Icc a b) t| ≤
            N * l * (2 * (Ξ₀ * Θ ^ m) * (2 * ℓ')) :=
            mul_le_mul_of_nonneg_left hnode hNl.le
        _ = (4 * N * l * Ξ₀ * ℓ') * Θ ^ m := by ring
        _ ≤ (4 * N * l * Ξ₀ * ℓ') * Θ₂ ^ m := by gcongr
        _ ≤ τ ^ m := hτm
    · have hb := hXr.2.2.2.2 m hm1 hm t ht (i :: v') z hz
      simp only [List.length_cons, Nat.add_sub_cancel] at hb
      have hΘm : Θ ^ m ≤ τ ^ m := pow_le_pow_left₀ hΘ0 (hΘΘ.trans hτΘ) m
      have hNlΞ : N * l * Ξ₀ ≤ Λ := by rw [hΛ]; nlinarith [hlam0, hγ, hCX.le, hNl.le]
      calc N * l * |iteratedPartialDeriv (i :: v') (fun x ↦
            iteratedDerivWithin m (fun s' ↦ X s' x) (Icc a b) t) z|
          ≤ N * l * (Ξ₀ * μ ^ v'.length * Θ ^ m) := mul_le_mul_of_nonneg_left hb hNl.le
        _ = (N * l * Ξ₀) * μ ^ v'.length * Θ ^ m := by ring
        _ ≤ Λ * Λ ^ v'.length * τ ^ m := by
            have hμv : μ ^ v'.length ≤ Λ ^ v'.length := pow_le_pow_left₀ (by linarith) hμΛ _
            gcongr
        _ = τ ^ m * Λ ^ (i :: v').length := by rw [List.length_cons, pow_succ]; ring
  have hDx : ∀ (v : List (Fin 2)), 1 ≤ v.length → ∀ z ∈ S,
      |(N * l) * iteratedPartialDeriv v (fun x ↦ X t x) z| ≤ 1 * Λ ^ v.length := by
    intro v hv z hz
    rw [abs_mul, abs_of_pos hNl, one_mul]
    have hb := (timeRows_aRing_ring_aux_phase0 rg X M γ CX ℓ' hX t ht).2.1 v hv z hz
    have h1 : N * l * (2 * γ + CX) ≤ Λ := by rw [hΛ]; nlinarith [hlam0, hΞ, hNl.le]
    calc N * l * |iteratedPartialDeriv v (X t) z| ≤
          N * l * (2 * γ + CX) := mul_le_mul_of_nonneg_left hb hNl.le
      _ ≤ Λ := h1
      _ ≤ Λ ^ v.length := by
          calc Λ = Λ ^ 1 := (pow_one Λ).symm
            _ ≤ Λ ^ v.length := pow_le_pow_right₀ hΛ1 hv
  have htrig := Layer.timeRows_realPacket_aux_trig hab S X hXs (N * l) ϑ ht hΛ1 hτ0
      (fun _ ↦ (1 : ℝ))
      (fun _ ↦ le_rfl)
    (fun _ _ _ ↦ le_rfl) jm hDt hDx (jm + 2)
  have hKeq : ((2 : ℝ) ^ (jm + 2) * 1) ^ (jm + 2) = 2 ^ ((jm + 2) ^ 2) := by
    rw [mul_one, ← pow_mul, pow_two]
  have hCfb : ∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s' ↦ Cf s' x) (Icc a b) t) z| ≤
        (2 ^ ((jm + 2) ^ 2) * τ ^ m) * Λ ^ v.length := by
    intro m hm v hv z hz
    have h := (htrig m (hm.trans hn) v (by omega) z hz).2
    rw [hKeq] at h
    simpa [hCfd, mul_assoc] using h
  have hSfb : ∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s' ↦ Sf s' x) (Icc a b) t) z| ≤
        (2 ^ ((jm + 2) ^ 2) * τ ^ m) * Λ ^ v.length := by
    intro m hm v hv z hz
    have h := (htrig m (hm.trans hn) v (by omega) z hz).1
    rw [hKeq] at h
    simpa [hSfd, mul_assoc] using h
  have hTb : ∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s' ↦ Tr s' x) (Icc a b) t) z| ≤
          (A * Θ₂ ^ m) * Λ ^ v.length ∧
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s' ↦ Ti s' x) (Icc a b) t) z| ≤
          (A * Θ₂ ^ m) * Λ ^ v.length := by
    intro m hm v hv z hz
    obtain ⟨h1, h2⟩ := hTrows m (hm.trans hn) t ht v (by omega) z hz
    have hpc := hGgeo m (hm.trans hn) t ht
    have hbound : CT * (γ + CX + Ξ₀ + Ξc) ^ eT *
        (Layer.phaseConv G (μ * Θ) m t * (lam / (N * l)) ^ (K + 1)) * lam ^ v.length ≤
        (A * Θ₂ ^ m) * Λ ^ v.length := by
      have hlw : lam ^ v.length ≤ Λ ^ v.length := pow_le_pow_left₀ hlam0 hΛlam _
      have hc0 : 0 ≤ CT * (γ + CX + Ξ₀ + Ξc) ^ eT := by positivity
      have hr0 : 0 ≤ (lam / (N * l)) ^ (K + 1) := by positivity
      calc CT * (γ + CX + Ξ₀ + Ξc) ^ eT *
            (Layer.phaseConv G (μ * Θ) m t * (lam / (N * l)) ^ (K + 1)) * lam ^ v.length
          ≤ CT * (γ + CX + Ξ₀ + Ξc) ^ eT * ((Gc * Θ₂ ^ m) * (lam / (N * l)) ^ (K + 1)) *
            Λ ^ v.length :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpc hr0) hc0) hlw
              (pow_nonneg hlam0 _) (by positivity)
        _ = (A * Θ₂ ^ m) * Λ ^ v.length := by rw [hA]; ring
    exact ⟨h1.trans hbound, h2.trans hbound⟩
  have hprod : ∀ (P T : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc a b) P → Layer.EnvSmooth (Icc a b) T →
      (∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
        |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s' ↦ P s' x) (Icc a b) t) z| ≤
          (2 ^ ((jm + 2) ^ 2) * τ ^ m) * Λ ^ v.length) →
      (∀ m ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
        |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s' ↦ T s' x) (Icc a b) t) z| ≤
          (A * Θ₂ ^ m) * Λ ^ v.length) →
      ∀ z ∈ S, |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s' ↦ P s' x * T s' x) (Icc a b) t) z| ≤
        (2 ^ ((jm + 2) ^ 2) * A) * (2 * τ) ^ n * (2 * Λ) ^ w.length := by
    intro P T hPs hTs hPb hTb' z hz
    have hL := Layer.timeRows_quad_pres_aux_leib2 hab hSo P T hPs hTs n w.length (fun m ↦
        2 ^ ((jm + 2) ^ 2) * τ ^ m)
      (fun m ↦ A * Θ₂ ^ m) Λ t ht hPb hTb' w le_rfl z hz
    refine hL.trans ?_
    have hsum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 ^ ((jm + 2) ^ 2) * τ ^ i) *
        (A * Θ₂ ^ (n - i)) ≤
        2 ^ ((jm + 2) ^ 2) * A * (2 * τ) ^ n := by
      have e : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 ^ ((jm + 2) ^ 2) * τ ^ i) *
          (A * Θ₂ ^ (n - i)) =
          2 ^ ((jm + 2) ^ 2) * A * ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * τ ^ i * Θ₂ ^ (n - i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left
          (shearDecomp_nonlocal_rows_ring_s_pot_1_aux_binom n τ Θ₂ hΘ20 hτΘ) (by positivity)
    calc 2 ^ w.length * (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (2 ^ ((jm + 2) ^ 2) * τ ^ i) * (A * Θ₂ ^ (n - i))) *
          Λ ^ w.length
        ≤ 2 ^ w.length * (2 ^ ((jm + 2) ^ 2) * A * (2 * τ) ^ n) * Λ ^ w.length := by gcongr
      _ = (2 ^ ((jm + 2) ^ 2) * A) * (2 * τ) ^ n * (2 * Λ) ^ w.length := by rw [mul_pow 2 Λ]; ring
  have hP1 := hprod Cf Tr hCfs hTrs hCfb (fun m hm v hv z hz ↦ (hTb m hm v hv z hz).1)
  have hP2 := hprod Sf Ti hSfs hTis hSfb (fun m hm v hv z hz ↦ (hTb m hm v hv z hz).2)
  have hRHS0 : 0 ≤ (2 * 2 ^ ((jm + 2) ^ 2) * CT * (γ + CX + Ξ₀ + Ξc) ^ eT * Gc *
      (lam / (N * l)) ^ (K + 1)) *
      (2 * ((1 + 4 * N * l * Ξ₀ * ℓ') * Θ₂)) ^ n * (2 * (lam + N * l * (2 * γ + CX + Ξ₀))) ^
        w.length := by positivity
  have hom0 : ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' → om s x = 0 := fun s hs x hx ↦
    image_eq_zero_of_notMem_tsupport (f := om s) fun h' ↦ hx (hsupp s hs h')
  by_cases hyV : y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ')
  swap
  · rw [show (fun x ↦ iteratedDerivWithin n (fun s ↦
        rKRing rg (xc s) N (Layer.phiL l (X s)) ϑ (g s) K x) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin n (fun s ↦ om s x) (Icc a b) t from rfl,
      Layer.timeRows_parA_aux_offV om ℓ' hℓ hom0 n t ht w y hyV, abs_zero]
    exact hRHS0
  have hyS : y ∈ S := Metric.ball_subset_ball (by linarith) hyV
  rw [show (fun x ↦ iteratedDerivWithin n (fun s ↦
      rKRing rg (xc s) N (Layer.phiL l (X s)) ϑ (g s) K x) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ om s x) (Icc a b) t from rfl, homfun,
    timeRows_aRing_ring_aux_add2 hab (fun s x ↦ Cf s x * Tr s x) (fun s x ↦
      (-1) * (Sf s x * Ti s x))
      (hCfs.mul hTrs) (show Layer.EnvSmooth (Icc a b) (fun s x ↦ (-1) * (Sf s x * Ti s x)) from
        contDiffOn_const.mul (hSfs.mul hTis)) n t ht w y,
    Layer.timeRows_parA_aux_cmul]
  calc |iteratedPartialDeriv w (fun x ↦
        iteratedDerivWithin n (fun s ↦ Cf s x * Tr s x) (Icc a b) t) y +
        -1 * iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ Sf s x * Ti s x) (Icc a b) t) y|
      ≤ |iteratedPartialDeriv w (fun x ↦
        iteratedDerivWithin n (fun s ↦ Cf s x * Tr s x) (Icc a b) t) y| +
          |iteratedPartialDeriv w (fun x ↦
              iteratedDerivWithin n (fun s ↦ Sf s x * Ti s x) (Icc a b) t) y| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_neg, abs_one, one_mul]
    _ ≤ (2 ^ ((jm + 2) ^ 2) * A) * (2 * τ) ^ n * (2 * Λ) ^ w.length +
          (2 ^ ((jm + 2) ^ 2) * A) * (2 * τ) ^ n * (2 * Λ) ^ w.length :=
            add_le_add (hP1 y hyS) (hP2 y hyS)
    _ = _ := by rw [hA, hτ, hΛ]; ring

/-- Time rows of the gradient at the node of the velocity law of `r_K / r`, the nonlocal part of the
shear. -/
theorem shearDecomp_nonlocal_rows_ring_s_cyl_4_aux_BS (rg : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop) (jm imax K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
      ℓ' ≤ rg.R₀ / 2 →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      jm + 2 + 2 * (K + 1) ≤ imax →
    ∀ (ϑ : ℝ) (Gc Θ₂ : ℝ), 0 ≤ Gc → μ * Θ ≤ Θ₂ →
    (∀ n ≤ jm, ∀ t ∈ Icc a b, Layer.phaseConv G (μ * Θ) n t ≤ Gc * Θ₂ ^ n) →
      ∀ (Ξc' : ℝ), 0 ≤ Ξc' →
        (∀ n, 1 ≤ n → n ≤ jm → ∀ t ∈ Icc a b,
          ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤
            Ξc' * (2 * ((1 + 4 * N * l * Ξ₀ * ℓ') * Θ₂)) ^ n) →
      ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (fun x ↦ KN Kop (xc s)
          (fun y ↦ rKRing rg (xc s) N (Layer.phiL l (X s)) ϑ (g s) K y / rg.radN (xc s) y)
            x) 0) (Icc a b) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b,
        ‖iteratedDerivWithin n (fun s ↦ fderiv ℝ (fun x ↦ KN Kop (xc s)
            (fun y ↦ rKRing rg (xc s) N (Layer.phiL l (X s)) ϑ (g s) K y / rg.radN (xc s) y) x)
              0) (Icc a b) t‖ ≤
          C * (γ + CX + Ξ₀ + Ξc) ^ e * Gc * (lam / (N * l)) ^ (K + 1) *
            (2 * (lam + N * l * (2 * γ + CX + Ξ₀))) *
            ((1 + Ξc' * (2 * (lam + N * l * (2 * γ + CX + Ξ₀)))) ^ 2 *
              (2 * ((1 + 4 * N * l * Ξ₀ * ℓ') * Θ₂))) ^ n := by
  obtain ⟨Ch, hCh0, e, hH⟩ := shearDecomp_nonlocal_rows_ring_s_pot_1_aux_hrows rg jm imax K
  obtain ⟨CK, hCK0, hKN⟩ := KN_movingNode_siteGrad_rows rg Kop hK jm
  refine ⟨CK * Ch, by positivity, e, ?_⟩
  intro a b hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hPh hXr hΞc hpath hℓR N hN l hl g G lam hg hμ hr0
      himax ϑ Gc Θ₂ hGc hΘ₂ hconv
    Ξc' hΞc' hpath'
  obtain ⟨hhs, hhsupp, hhrows⟩ :=
    hH hab xc hxc hxcs X M γ CX ℓ' Ξ₀ μ Θ Ξc hPh hXr hΞc hpath N hN l hl g G lam hg hμ hr0 himax ϑ
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hℓ : 0 < ℓ' := (hPh a ha).ℓ'_pos
  have hγ : 1 ≤ γ := (hPh a ha).one_le_γ
  have hCX : 0 < CX := (hPh a ha).CX_pos
  obtain ⟨-, hΞ₀1, hμ1, hΘ1, -⟩ := hXr
  have hlam0 : 0 ≤ lam := le_trans (inv_pos.mpr rg.r₀_pos).le hr0
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set Λ : ℝ := 2 * (lam + N * l * (2 * γ + CX + Ξ₀)) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ]
    have : 1 ≤ N * l * (2 * γ + CX + Ξ₀) := by
      have h1 : 1 ≤ N * l := by nlinarith
      nlinarith
    nlinarith
  set Θ' : ℝ := 2 * ((1 + 4 * N * l * Ξ₀ * ℓ') * Θ₂) with hΘ'
  have hΘ₂0 : 0 ≤ Θ₂ := le_trans (by positivity) hΘ₂
  have hΘ'0 : 0 ≤ Θ' := by rw [hΘ']; positivity
  set A : ℝ := Ch * (γ + CX + Ξ₀ + Ξc) ^ e * Gc * (lam / (N * l)) ^ (K + 1) with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hrowsA : ∀ n ≤ jm, ∀ w : List (Fin 2), n + w.length ≤ jm + 2 → ∀ s ∈ Icc a b, ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
          (fun σ ↦ rKRing rg (xc σ) N (Layer.phiL l (X σ)) ϑ (g σ) K x) (Icc a b) s) y| ≤
            A * Θ' ^ n * Λ ^ w.length := by
    intro n hn w hw s hs y
    have := hhrows Gc Θ₂ hGc hΘ₂ hconv n hn w hw s hs y
    rw [hA, hΘ', hΛ]; exact this
  have hres := hKN hab xc hxc hxcs (fun s y ↦
      rKRing rg (xc s) N (Layer.phiL l (X s)) ϑ (g s) K y) ℓ'
      hℓ hℓR hhs hhsupp
    A Θ' Λ Ξc' hA0 hΘ'0 hΛ1 hΞc' hrowsA
      (by intro n hn1 hn s hs; rw [hΘ']; exact hpath' n hn1 hn s hs)
  refine ⟨hres.1, fun n hn t ht ↦ (hres.2 n hn t ht).trans (le_of_eq ?_)⟩
  rw [hA, hΘ', hΛ]; ring

/-- Arithmetic bringing the nonlocal shear time rows to `A (L + b σ) ^ j' N ^ (-(4β + β/2))`. -/
theorem shearDecomp_nonlocal_rows_ring_s_cyl_4_aux_arith (_rg : RingGeom)
    (β : ℝ) (hβ : 0 < β)
    (Cg c : ℝ) (hc : 1 ≤ c)
    (K j' eB : ℕ) (CB CΩ : ℝ) (hCB : 0 ≤ CB) (hCΩ : 0 ≤ CΩ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N γ CX MX P L bs : ℝ) (l : ℕ), β ≤ 1 / 80 → 2 * j' + 3 ≤ K →
    Real.exp 1 ≤ N →
      1 ≤ γ → γ ≤ Real.log N ^ Cg → 0 < CX → CX ≤ Real.log N ^ Cg → 0 ≤ MX →
      MX ≤ (Real.log N ^ Cg) ^ 2 →
      1 ≤ P → P ≤ Real.log N ^ Cg → P ^ 2 ≤ L → 0 ≤ bs → 1 ≤ l →
      CB * (γ + CX + c * (1 + |MX|) + 1) ^ eB *
        ((((j' : ℝ) + 1) * l * CΩ * Real.log N ^ CΩ) *
          (N ^ (2 * β) / (N * l)) ^ (K + 1) *
          (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|)))) *
          ((1 + (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|))))) ^ 2 *
            (2 * ((1 + 4 * N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β)))) *
              ((L + bs) * N ^ (2 * β) + P * (Layer.rowG c (j' - 1 + 1) * (L + P ^ 2)))))) ^ j') ≤
      A * (L + bs) ^ j' * N ^ (-(4 * β + β / 2)) := by
  obtain ⟨C₁, hC₁1, hC₁⟩ :=
    Layer.shearDecomp_nonlocal_rows_aux_logpow (Cg * ((2 * eB + 2 + 8 * j' : ℕ) : ℝ)) 1 one_pos
  obtain ⟨C₂, hC₂1, hC₂⟩ := Layer.shearDecomp_nonlocal_rows_aux_logpow CΩ 1 one_pos
  set r : ℝ := Layer.rowG c (j' - 1 + 1) with hr
  have hr1 : 1 ≤ r := by rw [hr]; unfold Layer.rowG; exact one_le_pow₀ hc
  set D : ℝ := 4 * (8 + 4 * c) ^ 2 * (6 * r * (1 + 8 * c)) with hD
  set A : ℝ := CB * (3 + 2 * c) ^ eB * (((j' : ℝ) + 1) * CΩ) * (8 + 4 * c) * D ^ j' *
      C₁ * C₂ with hA
  refine ⟨A, by positivity, ?_⟩
  intro N γ CX MX P L bs l hβ' hK hN hγ1 hγg hCX0 hCXg hMX0 hMXg hP1 hPg hPL hbs hl
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hN
  have hN0 : 0 < N := by linarith
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  set g : ℝ := Real.log N ^ Cg with hg
  have hg1 : 1 ≤ g := hP1.trans hPg
  have hg0 : 0 ≤ g := by linarith
  have hlog1 : 1 ≤ Real.log N := by rw [Real.le_log_iff_exp_le hN0]; exact hN
  have hlog0 : 0 ≤ Real.log N := by linarith
  set n2 : ℝ := N ^ (2 * β) with hn2
  set m : ℝ := N ^ (1 - 2 * β) with hm
  have hn2_1 : 1 ≤ n2 := Real.one_le_rpow hN1 (by linarith)
  have hm_1 : 1 ≤ m := Real.one_le_rpow hN1 (by linarith)
  have hn2_0 : 0 < n2 := by linarith
  have hL1 : 1 ≤ L := le_trans (one_le_pow₀ hP1) hPL
  have hNℓ : N * (γ * N ^ (-(2 * β))) = γ * m := by
    rw [hm, Real.rpow_sub hN0, Real.rpow_one, Real.rpow_neg hN0.le]; ring
  have hmn : m * n2 = N := by
    rw [hm, hn2, ← Real.rpow_add hN0]; norm_num
  have hgg : g ≤ g ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hg0 hg1
  have hg2_1 : 1 ≤ g ^ 2 := one_le_pow₀ hg1
  have hΞ : c * (1 + |MX|) ≤ 2 * c * g ^ 2 := by
    rw [abs_of_nonneg hMX0]
    have h1 : 1 + MX ≤ 2 * g ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ c)
    linarith
  have hΞ0 : 0 ≤ c * (1 + |MX|) := by positivity
  have hG1 : γ + CX + c * (1 + |MX|) + 1 ≤ (3 + 2 * c) * g ^ 2 := by linarith
  have hG1e : (γ + CX + c * (1 + |MX|) + 1) ^ eB ≤ (3 + 2 * c) ^ eB * (g ^ 2) ^ eB := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hG1 eB
  have hS : 2 * γ + CX + c * (1 + |MX|) ≤ (3 + 2 * c) * g ^ 2 := by linarith
  have hn2N : n2 ≤ N * l := by
    calc n2 ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N * 1 := by rw [Real.rpow_one, mul_one]
      _ ≤ N * l := mul_le_mul_of_nonneg_left hl1 hN0.le
  have hΛ : 2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|))) ≤
      N * l * ((8 + 4 * c) * g ^ 2) := by
    rw [← hn2]
    have h1 : N * l * (2 * γ + CX + c * (1 + |MX|)) ≤ N * l * ((3 + 2 * c) * g ^ 2) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    have h2 : n2 ≤ N * l * g ^ 2 := hn2N.trans (by
      have := mul_le_mul_of_nonneg_left hg2_1 (show (0 : ℝ) ≤ N * l by positivity)
      simpa using this)
    calc 2 * (n2 + N * l * (2 * γ + CX + c * (1 + |MX|))) ≤
          2 * (N * l * g ^ 2 + N * l * ((3 + 2 * c) * g ^ 2)) := by
          linarith
      _ = N * l * ((8 + 4 * c) * g ^ 2) := by ring
  have hsq : (1 + (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|))))) ^ 2 ≤
      4 * ((8 + 4 * c) * g ^ 2) ^ 2 := by
    have h1 : (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|)))) ≤
        (8 + 4 * c) * g ^ 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]; exact hΛ
    have h0 : 0 ≤ (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|)))) := by
      positivity
    have h2 : 1 + (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|)))) ≤
        2 * ((8 + 4 * c) * g ^ 2) := by
      linarith
    calc _ ≤ (2 * ((8 + 4 * c) * g ^ 2)) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
      _ = _ := by ring
  have h5 : (L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2)) ≤ (L + bs) * ((3 * r) * g * n2) := by
    have hPL2 : P * (r * (L + P ^ 2)) ≤ g * (r * (2 * (L + bs))) := by
      have : L + P ^ 2 ≤ 2 * (L + bs) := by linarith
      gcongr
    have hn : (L + bs) * n2 ≤ (L + bs) * (r * g * n2) := by
      have : n2 ≤ r * g * n2 :=
        le_mul_of_one_le_left hn2_0.le (one_le_mul_of_one_le_of_one_le hr1 hg1)
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have hn' : g * (r * (2 * (L + bs))) ≤ (L + bs) * (2 * r * g * n2) := by
      have : g * (r * (2 * (L + bs))) = (L + bs) * (2 * r * g) * 1 := by ring
      rw [this]
      have : (L + bs) * (2 * r * g * n2) = (L + bs) * (2 * r * g) * n2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hn2_1 (by positivity)
    calc (L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2)) =
          (L + bs) * n2 + P * (r * (L + P ^ 2)) := by rw [hn2]
      _ ≤ (L + bs) * (r * g * n2) + (L + bs) * (2 * r * g * n2) := add_le_add hn (hPL2.trans hn')
      _ = (L + bs) * ((3 * r) * g * n2) := by ring
  have h3 : 1 + 4 * N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β))) ≤
      l * ((1 + 8 * c) * g ^ 3) * m := by
    have heq : 4 * N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β))) =
        4 * l * (c * (1 + |MX|)) * (γ * m) := by
      grind
    rw [heq]
    have ha : 4 * l * (c * (1 + |MX|)) * (γ * m) ≤ 4 * l * (2 * c * g ^ 2) * (g * m) := by gcongr
    have hb : (1 : ℝ) ≤ l * g ^ 3 * m := by
      have : (1 : ℝ) ≤ g ^ 3 := one_le_pow₀ hg1
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ l * g ^ 3 * m := mul_le_mul (mul_le_mul hl1 this zero_le_one (by positivity)) hm_1
            zero_le_one (by positivity)
    have hsplit : (l : ℝ) * ((1 + 8 * c) * g ^ 3) * m =
        l * g ^ 3 * m + 8 * c * (l * g ^ 3 * m) := by ring
    rw [hsplit]; linarith
  have hbase : (1 + (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|))))) ^ 2 *
      (2 * ((1 + 4 * N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β)))) *
        ((L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2))))) ≤
      (L + bs) * (D * (g ^ 8 * (l * (m * n2)))) := by
    calc _ ≤ (4 * ((8 + 4 * c) * g ^ 2) ^ 2) *
          (2 * ((l * ((1 + 8 * c) * g ^ 3) * m) * ((L + bs) * ((3 * r) * g * n2)))) := by
          gcongr
      _ = (L + bs) * (D * (g ^ 8 * (l * (m * n2)))) := by rw [hD]; ring
  have hbase0 :
      0 ≤ (1 + (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|))))) ^ 2 *
      (2 * ((1 + 4 * N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β)))) *
        ((L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2))))) := by positivity
  have hX : ((1 + (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|))))) ^ 2 *
      (2 * ((1 + 4 * N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β)))) *
        ((L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2)))))) ^ j' ≤
      (L + bs) ^ j' * (D ^ j' * ((g ^ 8) ^ j' * ((l : ℝ) ^ j' * (m ^ j' * n2 ^ j')))) := by
    calc _ ≤ ((L + bs) * (D * (g ^ 8 * (l * (m * n2))))) ^ j' := pow_le_pow_left₀ hbase0 hbase j'
      _ = _ := by simp only [mul_pow]
  set q : ℝ := N ^ (2 * β - 1) with hq
  have hlinv1 : (l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl1
  have hlinv0 : 0 ≤ (l : ℝ)⁻¹ := by positivity
  have hlne : (l : ℝ) ≠ 0 := hl0.ne'
  have hratio : N ^ (2 * β) / (N * l) = q * (l : ℝ)⁻¹ := by
    rw [hq, Real.rpow_sub hN0, Real.rpow_one]; field_simp
  have hratio1 : N ^ (2 * β) / (N * l) ≤ 1 := by
    rw [div_le_one (by positivity)]; rw [← hn2]; exact hn2N
  have hratio0 : 0 ≤ N ^ (2 * β) / (N * l) := by positivity
  have h6 : (N ^ (2 * β) / (N * l)) ^ (K + 1) ≤ q ^ (2 * j' + 4) * ((l : ℝ)⁻¹) ^ (j' + 2) := by
    calc (N ^ (2 * β) / (N * l)) ^ (K + 1) ≤ (N ^ (2 * β) / (N * l)) ^ (2 * j' + 4) :=
          pow_le_pow_of_le_one hratio0 hratio1 (by omega)
      _ = q ^ (2 * j' + 4) * ((l : ℝ)⁻¹) ^ (2 * j' + 4) := by rw [hratio, mul_pow]
      _ ≤ q ^ (2 * j' + 4) * ((l : ℝ)⁻¹) ^ (j' + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hlinv0 hlinv1 (by omega)) (by positivity)
  have hlcancel : (l : ℝ) ^ (j' + 2) * ((l : ℝ)⁻¹) ^ (j' + 2) = 1 := by cas
  have hNpow : q ^ (2 * j' + 4) * N * (m ^ j' * n2 ^ j') * N ^ (1 : ℝ) * N ^ (1 : ℝ) =
      N ^ ((2 * β - 1) * ((2 * j' + 4 : ℕ) : ℕ) + 1 + (j' : ℕ) + 1 + 1) := by
    have e1 : q ^ (2 * j' + 4) = N ^ ((2 * β - 1) * ((2 * j' + 4 : ℕ) : ℕ)) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    have e2 : m ^ j' * n2 ^ j' = N ^ ((j' : ℕ) : ℝ) := by rw [← mul_pow, hmn, Real.rpow_natCast]
    rw [e1, e2]
    calc N ^ ((2 * β - 1) * ((2 * j' + 4 : ℕ) : ℕ)) * N * N ^ ((j' : ℕ) : ℝ) * N ^
          (1 : ℝ) * N ^ (1 : ℝ)
        = N ^ ((2 * β - 1) * ((2 * j' + 4 : ℕ) : ℕ)) * N ^ (1 : ℝ) * N ^ ((j' : ℕ) : ℝ) * N ^
          (1 : ℝ) * N ^ (1 : ℝ) := by
          norm_num
      _ = _ := by simp only [← Real.rpow_add hN0]
  have hgE : (g ^ 2) ^ eB * g ^ 2 * (g ^ 8) ^ j' ≤ C₁ * N ^ (1 : ℝ) := by
    have heq : (g ^ 2) ^ eB * g ^ 2 * (g ^ 8) ^ j' = g ^ (2 * eB + 2 + 8 * j') := by ring
    rw [heq, hg, ← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    exact hC₁ N hN
  have hΩ : Real.log N ^ CΩ ≤ C₂ * N ^ (1 : ℝ) := hC₂ N hN
  have hexp : N ^ ((2 * β - 1) * ((2 * j' + 4 : ℕ) : ℕ) + 1 + (j' : ℕ) + 1 + 1) ≤
      N ^ (-(4 * β + β / 2)) := by
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have hj0 : (0 : ℝ) ≤ j' := Nat.cast_nonneg _
    have hjb : 0 ≤ (j' : ℝ) * (1 - 4 * β) := mul_nonneg hj0 (by linarith)
    push_cast
    linarith
  have step1 : CB * (γ + CX + c * (1 + |MX|) + 1) ^ eB *
        ((((j' : ℝ) + 1) * l * CΩ * Real.log N ^ CΩ) *
          (N ^ (2 * β) / (N * l)) ^ (K + 1) *
          (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|)))) *
          ((1 + (N * l)⁻¹ * (2 * (N ^ (2 * β) + N * l * (2 * γ + CX + c * (1 + |MX|))))) ^ 2 *
            (2 * ((1 + 4 * N * l * (c * (1 + |MX|)) * (γ * N ^ (-(2 * β)))) *
              ((L + bs) * N ^ (2 * β) + P * (r * (L + P ^ 2)))))) ^ j') ≤
      CB * ((3 + 2 * c) ^ eB * (g ^ 2) ^ eB) *
        ((((j' : ℝ) + 1) * l * CΩ * (C₂ * N ^ (1 : ℝ))) *
          (q ^ (2 * j' + 4) * ((l : ℝ)⁻¹) ^ (j' + 2)) *
          (N * l * ((8 + 4 * c) * g ^ 2)) *
          ((L + bs) ^ j' * (D ^ j' * ((g ^ 8) ^ j' * ((l : ℝ) ^ j' * (m ^ j' * n2 ^ j')))))) := by
    gcongr
  refine step1.trans ?_
  have hfinal : CB * ((3 + 2 * c) ^ eB * (g ^ 2) ^ eB) *
        ((((j' : ℝ) + 1) * l * CΩ * (C₂ * N ^ (1 : ℝ))) *
          (q ^ (2 * j' + 4) * ((l : ℝ)⁻¹) ^ (j' + 2)) *
          (N * l * ((8 + 4 * c) * g ^ 2)) *
          ((L + bs) ^ j' * (D ^ j' * ((g ^ 8) ^ j' * ((l : ℝ) ^ j' * (m ^ j' * n2 ^ j')))))) =
      (CB * (3 + 2 * c) ^ eB * (((j' : ℝ) + 1) * CΩ) * (8 + 4 * c) * D ^ j' * C₂) *
        ((g ^ 2) ^ eB * g ^ 2 * (g ^ 8) ^ j') *
        ((l : ℝ) ^ (j' + 2) * ((l : ℝ)⁻¹) ^ (j' + 2)) *
        (q ^ (2 * j' + 4) * N * (m ^ j' * n2 ^ j') * N ^ (1 : ℝ)) * (L + bs) ^ j' := by ring
  rw [hfinal, hlcancel, mul_one]
  calc (CB * (3 + 2 * c) ^ eB * (((j' : ℝ) + 1) * CΩ) * (8 + 4 * c) * D ^ j' * C₂) *
        ((g ^ 2) ^ eB * g ^ 2 * (g ^ 8) ^ j') *
          (q ^ (2 * j' + 4) * N * (m ^ j' * n2 ^ j') * N ^ (1 : ℝ)) * (L + bs) ^ j'
      ≤ (CB * (3 + 2 * c) ^ eB * (((j' : ℝ) + 1) * CΩ) * (8 + 4 * c) * D ^ j' * C₂) *
        (C₁ * N ^ (1 : ℝ)) * (q ^ (2 * j' + 4) * N * (m ^ j' * n2 ^ j') * N ^ (1 : ℝ)) * (L + bs) ^
          j' := by gcongr
    _ = A * (q ^ (2 * j' + 4) * N * (m ^ j' * n2 ^ j') * N ^ (1 : ℝ) * N ^ (1 : ℝ)) * (L + bs) ^
        j' := by rw [hA]; ring
    _ = A * N ^ ((2 * β - 1) * ((2 * j' + 4 : ℕ) : ℕ) + 1 + (j' : ℕ) + 1 + 1) * (L + bs) ^ j' := by
      rw [hNpow]
    _ ≤ A * N ^ (-(4 * β + β / 2)) * (L + bs) ^ j' := by gcongr
    _ = A * (L + bs) ^ j' * N ^ (-(4 * β + β / 2)) := by ring

end Layer
end Ring
end EulerBlowup
