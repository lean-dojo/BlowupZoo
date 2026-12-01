/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Evolution.Tower.Layers
import BoussinesqBlowup.Kit.MixedBounds
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStepSlow.Riccati
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsAbsorb.BoxTerms
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsWired
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsWired.Estimates

public import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsNodeRel.SiteVelocity

/-!
# Rows of the node relative position

Helpers for `siteRows_of_nodeRows_ring`: the relative node position has weighted rows on every
stage, `|nodeRel l| ≤ C N^(-2+2β) P` with matching bounds on its derivatives
(`siteRows_of_nodeRows_ring_s_tr_5_aux_nodeRelW`), with the layer row constants packaged in
`siteRows_of_nodeRows_ring_s_tr_5_aux_AFpack`. The equation of `nodeRel` and its bootstrap are in
`EulerBlowup.SolutionConstruction.LayerRows.SiteRowsNodeRel.NodeODE`, the bounds on the site
velocity in `EulerBlowup.SolutionConstruction.LayerRows.SiteRowsNodeRel.SiteVelocity`.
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

/-- The layer row constants `AF` in a packaged form, with logarithmic factors `Fj` of size
`N_l^(1/5)` and the base constant `Cb`. -/
private theorem siteRows_of_nodeRows_ring_s_tr_5_aux_AFpack (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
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
    (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hnodeRel : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1)))
    (hnodeRelCrude : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n → ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ C) :
    ∃ (Kc : ℝ) (Lf : ℕ → ℝ) (AF : ℕ → ℕ → ℕ → ℝ) (Chat : ℝ) (Fj : ℕ → ℝ) (Cb Jc : ℝ),
      1 ≤ Kc ∧ 0 ≤ Chat ∧ 0 ≤ Cb ∧ 0 ≤ Jc ∧
      (∀ i, 1 ≤ i → 0 ≤ Lf i ∧ Lf i ≤ Kc * envU Cg T n i) ∧
      (∀ i p kk, 0 ≤ AF i p kk) ∧ (∀ i, 1 ≤ i → 0 ≤ Fj i) ∧
      (∀ k, 1 ≤ k → ∀ i ≤ k, ∀ c : Fin 2, ∀ p ≤ n, ∀ kk ≤ n + 2,
        ∀ t ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
        Analysis.cnormOn (Metric.ball (0 : R2) (8 * (g.r₀ / 20))) kk
          (fun x ↦ iteratedDerivWithin p (fun s ↦ T.pl.uL i s x c)
            (Icc (T.pl.t k) (T.pl.t (k + 1))) t) ≤ ENNReal.ofReal (AF i p kk)) ∧
      (∀ i, 1 ≤ i → ∀ p ≤ n, ∀ kk ≤ n + 2,
        AF i p kk ≤ Chat * Fj i * (1 + Lf i) ^ n * (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^
          (((3 * n + 2 : ℕ)) : ℝ)) ∧
      (∀ p ≤ n, ∀ kk ≤ n + 2, AF 0 p kk ≤ Cb) ∧
      (∀ l, 1 ≤ l → ∀ i, 1 ≤ i → i < l →
        Fj i ≤ ((3 * (n : ℝ) + 5) * Jc) * T.pl.N l ^ (1 / 5 : ℝ)) := by
  have hNreg := hΘ.nreg
  have hCrle := hΘ.crle
  have hCg := hΘ.cg
  obtain ⟨Jc, hJc, hCf⟩ := exists_cfR_mul_log_rpow_le_N_rpow_one_fifth NStar Cr Cg K hK χ₀ hχ η
      hNreg hΘ.regR T hT hCrle (3 * n + 4)
  have hxc16 := siteRows_of_nodeRows_ring_s_unq_2_aux_siteSmall NStar Cr Cg T hT hΘ
  have hxc4 : ∀ t ∈ Ico 0 T.pl.Tstar, ‖T.xc t‖ ≤ g.r₀ / 4 :=
    fun t ht ↦ (hxc16 t ht).trans (by linarith [g.r₀_pos])
  obtain ⟨Kc, hKc1, hsitesm⟩ := hsites
  set Ls : ℕ → ℝ := fun m ↦
      if hm : 1 ≤ m then Classical.choose (Classical.choose_spec (hsitesm m hm)) else 0 with hLsdef
  set Ls' : ℕ → ℝ := fun m ↦
      if hm : 1 ≤
      m then
      Classical.choose (Classical.choose_spec
        (Classical.choose_spec (hsitesm m hm))) else 0 with hLs'def
  set Lv : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m then
    Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (hsitesm m hm)))) else 0 with hLvdef
  set Lv' : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m then
    Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsitesm m hm))))) else
        0 with hLv'def
  set Lf : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m then Classical.choose (hsitesm m hm) else 0 with hLfdef
  have hLf : ∀ m (_ : 1 ≤ m), 0 ≤ Lf m ∧ Lf m ≤ Kc * envU Cg T n m ∧
      LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n m (Lf m) (Ls m) (Ls' m) (Lv m) (Lv' m) := by
    intro m hm
    have hspec :=
      Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsitesm m hm)))))
    obtain ⟨hrate, -, -, -, -, hL, -, -, -, -, hrows⟩ := hspec
    have hL0 : 0 ≤ Classical.choose (hsitesm m hm) := by
      refine le_trans ?_ hrate
      unfold SolutionConstruction.Reg.rate TowerData.gaugeJ
      have hNe := (Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg m hm).1
      have hlog : 0 ≤ Real.log (T.pl.N m) :=
        Real.log_nonneg ((Real.one_lt_exp_iff.2 one_pos).le.trans hNe)
      exact add_nonneg (Real.rpow_nonneg hlog _) (Real.sqrt_nonneg _)
    simp only [hLfdef, hLsdef, hLs'def, hLvdef, hLv'def, dite_eq_left hm]
    exact ⟨hL0, hL, hrows⟩
  obtain ⟨Ab, hAb0, hAb⟩ :=
    siteRows_of_nodeRows_ring_s_tr_5_aux_baseRows NStar Cr Cg K hK χ₀ hχ η T hT hxc4 n hbase
  obtain ⟨Nn, hNn0, hNrows⟩ :=
    siteRows_of_nodeRows_ring_s_tr_5_aux_nodeRelRows_uniformV2u NStar Cr Cg K hK χ₀ hχ η T hT hNreg
        hCrle hCg n Kn hKn
    (fun m hm j' h1 h2 h3 t ht htin ↦ by
      simpa only [Snd, SndGrow, Rnd, RndGrow] using hnodeRel m hm j' h1 h2 h3 t ht htin)
          hnodeRelCrude
  obtain ⟨Crt, hCrt0, hLR⟩ :=
    siteRows_of_nodeRows_ring_s_tr_5_aux_layerRows NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hΘ.core n
  set AF : ℕ → ℕ → ℕ → ℝ := fun i p kk ↦ if i = 0 then Ab p kk else
    Crt * (∑ p' ∈ Finset.range (p + 1), ∑ q ∈ Finset.range (p + 1),
      CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
        (p' + (kk + q)) * Lf i ^ p' *
        T.pl.nu i * (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ)) * (1 +
          Nn) ^ p with hAFdef
  set Fj : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.range (3 * n + 5),
      CfR Cr K hK χ₀ hχ T i j * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j with hFjdef
  have hCfR0 : ∀ i m', 0 ≤ CfR Cr K hK χ₀ hχ T i m' := fun i m' ↦ by
    unfold CfR
    exact ((Classical.choose_spec
        (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P i).β (max (Cr (T.pl.P i).β) 0)
          (le_max_right _ _) χ₀ hχ)).choose_spec.1 m').1
  have hAF0 : ∀ i p kk, 0 ≤ AF i p kk := by
    intro i p kk
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [hAFdef, ite_true]; exact hAb0 p kk
    · simp only [hAFdef, ite_eq_right (show i ≠ 0 by omega)]
      obtain ⟨hNe, hlog1, -, -⟩ :=
        Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg i hi
      have hN : 0 < T.pl.N i := lt_of_lt_of_le (Real.exp_pos 1) hNe
      have hν0 : 0 ≤ T.pl.nu i := by unfold TowerData.nu; have := hT.kpos; positivity
      have hθp : 0 ≤ (T.pl.P i).thetaPark := by
        unfold LayerParams.thetaPark; exact Real.rpow_nonneg (by unfold LayerParams.N; positivity) _
      have hL0 := (hLf i hi).1
      refine mul_nonneg (mul_nonneg hCrt0 (Finset.sum_nonneg fun p' _ ↦
          Finset.sum_nonneg fun q _ ↦ ?_)) (pow_nonneg (by linarith) _)
      have := hCfR0 i (p' + (kk + q))
      have : 0 ≤ Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) :=
        Real.rpow_nonneg (by linarith) _
      have : 0 ≤ T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ) := Real.rpow_nonneg hN.le _
      positivity
  have hAF : ∀ k, 1 ≤ k → ∀ i ≤ k, ∀ c : Fin 2, ∀ p ≤ n, ∀ kk ≤ n + 2,
      ∀ t ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      Analysis.cnormOn (Metric.ball (0 : R2) (8 * (g.r₀ / 20))) kk
        (fun x ↦ iteratedDerivWithin p (fun s ↦ T.pl.uL i s x c)
          (Icc (T.pl.t k) (T.pl.t (k + 1))) t) ≤ ENNReal.ofReal (AF i p kk) := by
    intro k hk i hik c p hp kk hkk t ht
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [hAFdef, ite_true]; exact hAb k hk c p hp kk t ht
    · simp only [hAFdef, ite_eq_right (show i ≠ 0 by omega)]
      exact hLR i hi (Lf i) (Ls i) (Ls' i) (Lv i) (Lv' i) (hLf i hi).1 (hLf i hi).2.2 Nn hNn0
          (fun j' h1 h2 t' ht' hlt ↦ hNrows i hi j' h1 h2 t' ht' hlt.le) k hk hik c p hp kk hkk t ht
  set Cb : ℝ := ∑ p ∈ Finset.range (n + 1), ∑ kk ∈ Finset.range (n + 3), Ab p kk
  have hCb0 : 0 ≤ Cb := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hAb0 _ _
  have hAFbase : ∀ p ≤ n, ∀ kk ≤ n + 2, AF 0 p kk ≤ Cb := by
    intro p hp kk hkk
    simp only [hAFdef, ite_true]
    have h1 : Ab p kk ≤ ∑ kk' ∈ Finset.range (n + 3), Ab p kk' :=
      Finset.single_le_sum (f := fun kk' ↦ Ab p kk') (fun _ _ ↦ hAb0 _ _)
        (Finset.mem_range.2 (by omega))
    exact h1.trans (Finset.single_le_sum (f := fun p' ↦ ∑ kk' ∈ Finset.range (n + 3), Ab p' kk')
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hAb0 _ _) (Finset.mem_range.2 (by omega)))
  set Chat : ℝ := Crt * (1 + Nn) ^ n * (((n : ℝ) + 1) ^ 2) with hChat
  have hChat0 : 0 ≤ Chat := by positivity
  have hFj0 : ∀ i, 1 ≤ i → 0 ≤ Fj i := fun i hi ↦ Finset.sum_nonneg fun j _ ↦ by
    obtain ⟨-, hlog1, -, -⟩ := Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg i hi
    exact mul_nonneg (hCfR0 i j) (Real.rpow_nonneg (by linarith) _)
  have hAFle : ∀ i, 1 ≤ i → ∀ p ≤ n, ∀ kk ≤ n + 2,
      AF i p kk ≤ Chat * Fj i * (1 + Lf i) ^ n * (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^
        (((3 * n + 2 : ℕ)) : ℝ) := by
    intro i hi p hp kk hkk
    simp only [hAFdef, ite_eq_right (show i ≠ 0 by omega)]
    obtain ⟨hNe, hlog1, -, -⟩ :=
      Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg i hi
    have hN1 : 1 ≤ T.pl.N i := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hν0 : 0 ≤ T.pl.nu i := by unfold TowerData.nu; have := hT.kpos; positivity
    have hθp : 0 ≤ (T.pl.P i).thetaPark := by
      unfold LayerParams.thetaPark; exact Real.rpow_nonneg (by unfold LayerParams.N; positivity) _
    have hL0 := (hLf i hi).1
    have hL1 : 1 ≤ 1 + Lf i := by linarith
    have hterm : ∀ p' ∈ Finset.range (p + 1), ∀ q ∈ Finset.range (p + 1),
        CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
          (p' + (kk + q)) * Lf i ^ p' *
          T.pl.nu i * (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ) ≤
        Fj i * (1 + Lf i) ^ n * (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^
          (((3 * n + 2 : ℕ)) : ℝ) := by
      intro p' hp' q hq
      have hp'' := Finset.mem_range.1 hp'; have hq' := Finset.mem_range.1 hq
      have h1 : CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
          (p' + (kk + q)) ≤ Fj i := by
        rw [hFjdef]
        exact Finset.single_le_sum (f := fun j ↦
            CfR Cr K hK χ₀ hχ T i j * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i j)
          (fun j _ ↦ mul_nonneg (hCfR0 i j) (Real.rpow_nonneg (by linarith) _))
            (Finset.mem_range.2 (by omega))
      have h2 : Lf i ^ p' ≤ (1 + Lf i) ^ n :=
        (pow_le_pow_left₀ hL0 (by linarith) p').trans (pow_le_pow_right₀ hL1 (by omega))
      have h3 : T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ) ≤ T.pl.N i ^ (((3 * n + 2 : ℕ)) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1
          (by exact_mod_cast (by omega : p' + (kk + q) ≤ 3 * n + 2))
      have hF0 := hFj0 i hi
      calc CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
            (p' + (kk + q)) * Lf i ^ p' *
            T.pl.nu i * (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ)
          = (CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) * Real.log (T.pl.N i) ^
            CfR Cr K hK χ₀ hχ T i (p' + (kk + q))) * Lf i ^ p' *
            (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ) := by ring
        _ ≤ Fj i * (1 + Lf i) ^ n * (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^
            (((3 * n + 2 : ℕ)) : ℝ) := by
            gcongr
    have hsum : ∑ p' ∈ Finset.range (p + 1), ∑ q ∈ Finset.range (p + 1),
        CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
          (p' + (kk + q)) * Lf i ^ p' *
          T.pl.nu i * (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ) ≤
        ((n : ℝ) + 1) ^ 2 * (Fj i * (1 + Lf i) ^ n * (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^
          (((3 * n + 2 : ℕ)) : ℝ)) := by
      refine (Finset.sum_le_sum fun p' hp' ↦
          Finset.sum_le_sum fun q hq ↦ hterm p' hp' q hq).trans ?_
      rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
      have hp1 : ((p + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : p + 1 ≤ n + 1)
      have hY : 0 ≤ Fj i * (1 + Lf i) ^ n * (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^
          (((3 * n + 2 : ℕ)) : ℝ) := by
        have := hFj0 i hi; positivity
      calc ((p + 1 : ℕ) : ℝ) * (((p + 1 : ℕ) : ℝ) *
          (Fj i * (1 + Lf i) ^ n * (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^
            (((3 * n + 2 : ℕ)) : ℝ)))
          ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) *
            (Fj i * (1 + Lf i) ^ n * (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^
              (((3 * n + 2 : ℕ)) : ℝ))) := by
            gcongr
        _ = _ := by ring
    have hpow : (1 + Nn) ^ p ≤ (1 + Nn) ^ n := pow_le_pow_right₀ (by linarith) hp
    have hY : 0 ≤ Fj i * (1 + Lf i) ^ n * (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^
        (((3 * n + 2 : ℕ)) : ℝ) := by
      have := hFj0 i hi; positivity
    calc Crt * (∑ p' ∈ Finset.range (p + 1), ∑ q ∈ Finset.range (p + 1),
          CfR Cr K hK χ₀ hχ T i (p' + (kk + q)) * Real.log (T.pl.N i) ^ CfR Cr K hK χ₀ hχ T i
            (p' + (kk + q)) * Lf i ^ p' *
            T.pl.nu i * (T.pl.P i).thetaPark * T.pl.N i ^ ((p' + (kk + q) : ℕ) : ℝ)) * (1 + Nn) ^ p
        ≤ Crt * (((n : ℝ) + 1) ^ 2 * (Fj i * (1 + Lf i) ^ n * (T.pl.nu i * (T.pl.P i).thetaPark) *
          T.pl.N i ^ (((3 * n + 2 : ℕ)) : ℝ))) * (1 + Nn) ^ n := by
          gcongr
      _ = Chat * Fj i * (1 + Lf i) ^ n * (T.pl.nu i * (T.pl.P i).thetaPark) * T.pl.N i ^
          (((3 * n + 2 : ℕ)) : ℝ) := by rw [hChat]; ring
  have hFsum := siteRows_of_nodeRows_ring_s_cyl_6_auxv_FsumBound Cr K hK χ₀ hχ T n Jc hCf
  exact ⟨Kc, Lf, AF, Chat, Fj, Cb, Jc, hKc1, hChat0, hCb0, hJc, fun i hi ↦
      ⟨(hLf i hi).1, (hLf i hi).2.1⟩, hAF0, hFj0, hAF, hAFle, hAFbase,
    fun l hl i hi hil ↦ by simpa [hFjdef] using hFsum l hl i hi hil⟩

set_option maxHeartbeats 800000 in
-- 238979 heartbeats: 61 `omega`, 31 `simp`, 14 `positivity`; 732-line proof, 67-line statement
/-- Weighted rows of the relative node position on every stage: `|nodeRel l| ≤ C N^(-2+2β) P` and
its derivatives are at most `C` times the node velocity times `Ufan`. -/
theorem siteRows_of_nodeRows_ring_s_tr_5_aux_nodeRelW (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n : ℕ) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n) (hfan : FanBoundsR T n)
    (hconjOm : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun m ↦ T.pl.Ufan lam k m) n (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun m ↦ T.pl.Ufan lam k m) n
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b'))
    (hsteer : ∀ j' ≤ n, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤ ENNReal.ofReal C ∧
      ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal C)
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
    (hctrl : ∀ j' ≤ n + 1, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ ψbar)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hxcRows : ∀ j' ≤ n + 1, ∃ X : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X)
    (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hnodeRel : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1)))
    (hnodeRelCrude : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n → ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ C)
    (d : ℕ) (hd : d ≤ 1)
    (Cself : ℝ) (hCself : 0 ≤ Cself)
    (hselfD : d = 1 → ∀ k, 1 ≤ k → ∀ {a b' : ℝ}, T.pl.manStart (k + 1) < a → a < b' →
      b' < T.pl.t (k + 1) → b' < T.pl.Tstar → ∀ c c' : Fin 2,
      Kit.Weight.Bdd (Cself * T.pl.sigmaFlat k) (T.pl.Ufan k k) n
        (fun s ↦ (SolutionConstruction.Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
          Layer.shearCLM (T.pl.xi k s)) (e c') c) (Icc a b'))
 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k →
      ∀ l, l ≤ k + d → ∀ u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar → T.pl.tIn l ≤ u →
          ‖T.nodeRel l u‖ ≤ C * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
            T.gaugeL Cg (max l 1)) ∧
          ∀ a, 1 ≤ a → a ≤ n + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ u) →
            ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
              C *
                (if l ≤
                  k then T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 +
                          17 / 8 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1)
                    else T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-(7 / 4 : ℝ)) *
                          T.gaugeL Cg (max l 1)) *
                T.pl.Ufan l (max l k) (a - 1) := by
  have hNreg := hΘ.nreg
  have hCrle := hΘ.crle
  have hCg := hΘ.cg
  have hFC := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hϖ1 : ∀ l, 1 ≤ T.pl.varpiS l := fun l ↦
    (siteRows_of_nodeRows_ring_s_cyl_1_aux_varpi0 T hT.base).trans (hFC.2.1 0 l (Nat.zero_le _))
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  choose CU hCU using hFS.U_varpi
  set Wmax : ℕ → ℝ := fun l ↦ ∑ a ∈ Finset.range (n + 1), |CU a| * T.pl.varpiS l ^ a
  have hWmax : ∀ k l, 1 ≤ k → l ≤ k + 1 → ∀ m ≤ n, T.pl.Ufan l (max l k) m ≤ Wmax l := by
    intro k l _ _ m hm
    have h1 := hCU m l (max l k) (le_max_left _ _)
    have hϖ0 : 0 ≤ T.pl.varpiS l := (hFC.2.2.1 l).2.1.le
    refine h1.trans (((le_abs_self _).trans (le_of_eq (abs_mul _ _))).trans ?_)
    rw [abs_of_nonneg (pow_nonneg hϖ0 m)]
    exact Finset.single_le_sum (f := fun a ↦ |CU a| * T.pl.varpiS l ^ a) (fun a _ ↦ by positivity)
        (Finset.mem_range.2 (by omega))
  have hρ20 : ∀ l, 2 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1)) ≤
      g.r₀ / 20 := by
    intro l
    obtain ⟨-, h2, -⟩ :=
      (siteRows_of_nodeRows_ring_s_pot_1_aux_delta0 NStar Cr Cg K hK χ₀ hχ η T hT hΘ).2 (max l 1)
          (le_max_right _ _)
    have h3 := (le_min_iff.1 h2).2
    have h4 := g.R₀_le
    have h5 := g.r₀_pos
    nlinarith [h3, h4, h5]
  obtain ⟨hTstar', hstair'⟩ :=
    siteRows_of_nodeRows_ring_s_pot_1_aux_stage NStar Cr Cg K hK χ₀ hχ η T hT
  have hstair : ∀ k, 1 ≤ k → T.pl.t k < T.pl.t (k + 1) := fun k _ ↦ hstair' k
  have hTstar : ∀ k, 1 ≤ k → T.pl.t (k + 1) < T.pl.Tstar := fun k _ ↦ hTstar' k
  have htmono : Monotone T.pl.t := (strictMono_nat_of_lt_succ hstair').monotone
  have htIn : ∀ k l, 1 ≤ k → l ≤ k + 1 → T.pl.tIn l ≤ T.pl.t k := fun k l hk hl ↦ by
    change T.pl.t (l - 1) ≤ T.pl.t k; exact htmono (by omega)
  have ht0 : T.pl.t 0 = 0 := hT.base.t_zero
  have htk0 : ∀ k, 0 ≤ T.pl.t k := fun k ↦ by rw [← ht0]; exact htmono (Nat.zero_le _)
  have hms : ∀ k, 1 ≤ k → T.pl.t k < T.pl.manStart (k + 1) ∧ T.pl.manStart (k + 1) <
      T.pl.t (k + 1) := by
    intro k hk
    have hmm := (hT.state (k + 1) (by omega)).1.man_mem (k + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hmm
    exact ⟨hmm.1, hmm.2⟩
  set aL : ℕ → ℕ → ℝ := fun k l ↦ if l ≤ k then T.pl.t k else T.pl.manStart (k + 1) with haLdef
  have haL : ∀ k l, 1 ≤ k → l ≤ k + 1 → T.pl.t k ≤ aL k l ∧ aL k l < T.pl.t (k + 1) := by
    intro k l hk _
    by_cases hlk : l ≤ k
    · simp only [haLdef, ite_eq_left hlk]; exact ⟨le_rfl, hstair k hk⟩
    · simp only [haLdef, ite_eq_right hlk]; exact ⟨(hms k hk).1.le, (hms k hk).2⟩
  have haLsub : ∀ k l, 1 ≤ k → l ≤ k + 1 → Icc (aL k l) (T.pl.t (k + 1)) ⊆
      Icc (T.pl.t k) (T.pl.t (k + 1)) :=
    fun k l hk hl ↦ Icc_subset_Icc_left (haL k l hk hl).1
  obtain ⟨Kw, hKw1, hFW⟩ := siteRows_of_nodeRows_ring_s_unq_2_aux_fanWeight NStar Cr Cg T hT
  have hyC : ∀ l, ContDiffOn ℝ ∞ (T.nodeRel l) (Ici (T.pl.tIn l) ∩ Iio T.pl.Tstar) := fun l ↦
    siteRows_of_nodeRows_ring_s_pot_1_aux_nodeRelSmooth NStar Cr Cg K hK χ₀ hχ T hΘ l
      (by change 0 ≤ T.pl.t (l - 1); exact htk0 _)
  have hyCslab : ∀ k l, 1 ≤ k → l ≤ k + 1 →
      ContDiffOn ℝ ∞ (T.nodeRel l) (Icc (T.pl.t k) (T.pl.t (k + 1))) := fun k l hk hl ↦
    (hyC l).mono fun s hs ↦ ⟨(htIn k l hk hl).trans hs.1, lt_of_le_of_lt hs.2 (hTstar k hk)⟩
  have hN1 : ∀ k, 1 ≤ k → ∀ l, l ≤ k + 1 → ∀ t' ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      HasDerivWithinAt (T.nodeRel l)
      (T.vStS t' (T.nodeRel l t') +
        (∑ i ∈ Finset.range l, (T.pl.uL i t' (T.nodeRel l t') - T.pl.uL i t' 0))
        - (∑ i ∈ Finset.Ico l (k + 1), T.pl.uL i t' 0 + T.cwt (k + 1) t' • T.pl.uL (k + 1) t' 0))
          (Icc (T.pl.tIn l) (T.pl.t (k + 1))) t' :=
    fun k hk l hl t' ht' ↦
      (siteRows_of_nodeRows_ring_s_for_2_aux_nodeRel_deriv_old' NStar Cr Cg K hK χ₀ hχ η
        T hT k hk l hl t' ht').congr_deriv (by rw [sub_sub])
  have hxc16 := siteRows_of_nodeRows_ring_s_unq_2_aux_siteSmall NStar Cr Cg T hT hΘ
  have hxc4 : ∀ t ∈ Ico 0 T.pl.Tstar, ‖T.xc t‖ ≤ g.r₀ / 4 :=
    fun t ht ↦ (hxc16 t ht).trans (by linarith [g.r₀_pos])
  obtain ⟨Vb, CvU, CvU3, hCvU0, hCvU30, hVb, hVbU17, hVbU3, hVW⟩ :=
    siteRows_of_nodeRows_ring_s_tr_5_aux_velW NStar Cr Cg K hK χ₀ hχ η T hT hΘ n hsites hbase
      hctrl hxc hxcRows
  have hsites2 := hsites
  obtain ⟨Kc, Lf, AF, Chat, Fj, Cb, Jc, hKc1, hChat0, hCb0, hJc, hLf, hAF0, _, hAF,
      hAFle, hAFbase, hFjle⟩ :=
    siteRows_of_nodeRows_ring_s_tr_5_aux_AFpack NStar Cr Cg K hK χ₀ hχ η T hT hΘ n hsites hbase Kn
      hKn hnodeRel hnodeRelCrude
  have hballe : Metric.ball (0 : R2) (8 * (g.r₀ / 16)) = Metric.ball (0 : R2) (g.r₀ / 2) := by
    congr 1; ring
  have hFsm : ∀ k, 1 ≤ k → ∀ i ≤ k, ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL i z.1 z.2 c)
        (Icc (T.pl.t k) (T.pl.t (k + 1)) ×ˢ Metric.ball (0 : R2) (g.r₀ / 2)) := by
    intro k hk i hik c
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · have h := (siteRows_of_nodeRows_ring_s_for_2_aux_basePartialRows NStar Cr Cg K hK χ₀ hχ η T
          hT hxc4 n hbase k hk).1 c
      rw [hballe] at h; exact h
    · obtain ⟨thr4, Kc4, hKc4, hNring⟩ := hΘ.nring
      have hcut := (fanBridge_layer_cut NStar Cr Cg thr4 Kc4 hKc4 hNring hΘ.cg K hK χ₀ hχ η hΘ.cutR
        T hT hΘ i hi1 (k + 1) (by omega) (by omega)).2.2 c
      have hballH : Metric.ball (0 : R2) (g.r₀ / 2) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := by
        intro x hx
        change -(3 * g.r₀ / 4) < x 1
        have h1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
        have h2 : ‖x‖ < g.r₀ / 2 := by simpa using hx
        have := neg_abs_le (x 1); have := g.r₀_pos; linarith
      refine (hcut.mono (Set.prod_mono (fun s hs ↦
          show s ∈ Iic (T.pl.t (k + 1)) from (And.right hs)) hballH)).congr fun z hz ↦ ?_
      have hs : T.pl.tIn i ≤ z.1 := (htIn k i hk (by omega)).trans (Set.mem_prod.1 hz).1.1
      simp only [ite_eq_left hs]
  obtain ⟨thr4, Kc', hKc', hNring⟩ := hΘ.nring
  have huCchild : ∀ k, 1 ≤ k →
      ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL (k + 1) s 0) (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    intro k hk
    obtain ⟨-, -, hu⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc' hKc' hNring hΘ.cg K hK
        χ₀ hχ η hΘ.cutR
      T hT hΘ (k + 1) (by omega) (k + 2) (by omega) (by omega)
    have hsl : ∀ c, ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL (k + 1) s 0 c)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
      intro c
      have h0U : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
        change -(3 * g.r₀ / 4) < (0 : R2) 1; simp; linarith [g.r₀_pos]
      have h1 := (hu c).comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun s (hs : s ∈ Icc (T.pl.t k) (T.pl.t (k + 1))) ↦
          (⟨hs.2.trans (hstair (k + 1) (by omega)).le, h0U⟩ : (s, (0 : R2)) ∈
            Iic (T.pl.t (k + 2)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)))
      refine h1.congr fun s hs ↦ ?_
      change T.pl.uL (k + 1) s 0 c = if T.pl.tIn (k + 1) ≤ s then T.pl.uL (k + 1) s 0 c else 0
      rw [ite_eq_left (show T.pl.tIn (k + 1) ≤
          s from by change T.pl.t (k + 1 - 1) ≤ s; rw [show k + 1 - 1 = k by omega]; exact hs.1)]
    rw [show (fun s ↦ T.pl.uL (k + 1) s 0) = fun s ↦ T.pl.uL (k + 1) s 0 from rfl,
        contDiffOn_euclidean]
    exact hsl
  have huC : ∀ k, 1 ≤ k → ∀ i ∈ Finset.range (k + 2),
      ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL i s 0) (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    intro k hk i hi
    have hi' := Finset.mem_range.1 hi
    rcases Nat.lt_or_ge i (k + 1) with hik | hik
    · have hsl : ∀ c, ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL i s 0 c)
          (Icc (T.pl.t k) (T.pl.t (k + 1))) := fun c ↦
        (hFsm k hk i (by omega) c).comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦
          ⟨hs, Metric.mem_ball_self (by linarith [g.r₀_pos])⟩)
      rw [show (fun s ↦ T.pl.uL i s 0) = fun s ↦ T.pl.uL i s 0 from rfl, contDiffOn_euclidean]
      exact hsl
    · have : i = k + 1 := by omega
      subst this; exact huCchild k hk
  have hvSt0 : ∀ k, 1 ≤ k → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), T.vSt s (T.xc s) = 0 :=
    fun k hk s hs ↦
    siteRows_of_nodeRows_ring_s_pot_1_aux_vSt0 NStar Cr Cg K hK χ₀ hχ η T hT (fun t ht ↦
      (hxc16 t ht).trans (by linarith [g.r₀_pos]))
      k hk s hs (lt_of_le_of_lt hs.2 (hTstar k hk))
  have hdist := siteRows_of_nodeRows_ring_s_asm_5_aux_dist (Cg := Cg) hT
  have hdistI : ∀ k, 1 ≤ k → ∀ l, l ≤ k + 1 → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      ‖T.nodeRel l s‖ ≤ 2 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
        T.gaugeL Cg (max l 1)) := by
    intro k hk l hl s hs
    rcases lt_or_eq_of_le hs.2 with h | h
    · exact hdist k hk l hl s ⟨hs.1, h⟩ (h.trans (hTstar k hk)) ((htIn k l hk hl).trans hs.1)
    · rw [h]
      exact hdist (k + 1) (by omega) l (by omega) _ ⟨le_rfl,
          hstair (k + 1) (by omega)⟩ (hTstar k hk)
        ((htIn k l hk hl).trans (hstair k hk).le)
  have hysmall : ∀ k l, 1 ≤ k → l ≤ k + 1 → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      ‖T.nodeRel l s‖ ≤ g.r₀ / 20 :=
    fun k l hk hl s hs ↦ (hdistI k hk l hl s hs).trans (hρ20 l)
  set W : ℕ → ℕ → ℕ → ℝ := fun l k m ↦ T.pl.Ufan l (max l k) m with hWdef
  have hWsub : ∀ k l, 1 ≤ k → l ≤ k + 1 → Kit.Weight.SubMult Kw (W l k) :=
    fun k l _ _ ↦ (hFW l (max l k) (le_max_left _ _)).1
  have hW1 : ∀ k l, 1 ≤ k → l ≤ k + 1 → ∀ m, 1 ≤ W l k m := by
    intro k l _ _ m
    obtain ⟨-, hpos, h0, hsh, -, -⟩ := hFW l (max l k) (le_max_left _ _)
    induction m with
    | zero => exact h0
    | succ m ih =>
      have h1 := hsh l le_rfl m
      have h2 : T.pl.Ufan l (max l k) m ≤ T.pl.varpiS l * T.pl.Ufan l (max l k) m :=
        le_mul_of_one_le_left (hpos m).le (hϖ1 l)
      exact ih.trans (h2.trans h1)
  have hshift : ∀ k l, 1 ≤ k → l ≤ k + 1 → ∀ m, T.pl.varpiS l * W l k m ≤ W l k (m + 1) :=
    fun k l _ _ m ↦
    (hFW l (max l k) (le_max_left _ _)).2.2.2.1 l le_rfl m
  have hϖpos : ∀ l, 0 < T.pl.varpiS l := fun l ↦ lt_of_lt_of_le one_pos (hϖ1 l)
  have hxcC : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ T.xc (Icc (T.pl.t k) (T.pl.t (k + 1))) := fun k _ ↦
    (hxc k).mono (Icc_subset_Icc_left (htk0 k))
  choose Xr hXr using hxcRows
  set Np : ℝ := ∑ j' ∈ Finset.range (n + 2), (if h : j' ≤ n + 1 then |Xr j' h| else 0)
  have hNp0 : 0 ≤ Np := Finset.sum_nonneg fun j' _ ↦ by split_ifs <;> simp
  have hNp : ∀ k, 1 ≤ k → ∀ q, 1 ≤ q → q ≤ n → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin q T.xc (Icc (T.pl.t k) (T.pl.t (k + 1))) s‖ ≤ Np := by
    intro k hk q _ hqn s hs
    have hsm : ContDiffOn ℝ ∞ T.xc (Ici 0 ∩ Iio (T.pl.t (k + 2))) :=
      (hxc (k + 1)).mono fun u hu ↦ ⟨hu.1, hu.2.le⟩
    rw [timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra T.xc (htk0 k) (hstair k hk)
        (hstair (k + 1) (by omega)) hsm q s hs]
    have h1 := hXr q (by omega) s ⟨(htk0 k).trans hs.1, lt_of_le_of_lt hs.2 (hTstar k hk)⟩
    refine h1.trans ((le_abs_self _).trans ?_)
    have hmem : q ∈ Finset.range (n + 2) := Finset.mem_range.2 (by omega)
    refine (Finset.single_le_sum (f := fun j' ↦ if h : j' ≤ n + 1 then |Xr j' h| else 0)
        (fun j' _ ↦ by split_ifs <;> simp) hmem).trans' ?_
    simp only [dite_eq_left (show q ≤ n + 1 by omega)]; exact le_rfl
  obtain ⟨Cχ, _, hcwt⟩ := cwt_rows_ring NStar Cr Cg T hT (n + 1)
  have hcwtSm : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (T.cwt (k + 1)) (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
    fun k hk ↦
    (hcwt (k + 1) (by omega)).1.mono fun s hs ↦
      ⟨(htk0 k).trans hs.1, lt_of_le_of_lt hs.2 (hTstar k hk)⟩
  have hstV : ∀ k, 1 ≤ k → ∀ c : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 c) (Icc 0 (T.pl.t (k + 2)) ×ˢ univ) :=
    fun k hk c ↦
      (timeReg_bgTimeData_ring_s_unq_2_aux_steerSmooth NStar Cr Cg K hK χ₀ hχ η T hT
        hΘ (k + 1) (by omega)).2 c
  have hstVslab : ∀ k, 1 ≤ k →
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 c)
      (Icc (T.pl.t k) (T.pl.t (k + 1)) ×ˢ univ) :=
    fun k hk c ↦
      (hstV k hk c).mono (prod_mono (Icc_subset_Icc (htk0 k) (hstair (k + 1) (by omega)).le) le_rfl)
  choose CS hCS0 hCS using hsteer
  set AS : ℕ → ℕ → ℝ := fun p kk ↦ if h : p ≤ n then CS p h (kk + 1) else 0 with hASdef
  have hAS0 : ∀ p kk, 0 ≤ AS p kk := fun p kk ↦ by
    simp only [hASdef]; split_ifs with h; exacts [hCS0 p h _, le_rfl]
  have hAS : ∀ k, 1 ≤ k → ∀ c c' : Fin 2, ∀ p ≤ n, ∀ kk ≤ n, ∀ t ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
      Analysis.cnorm kk (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (fun x ↦ T.vSt s x c) x)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) t) ≤ ENNReal.ofReal (AS p kk) := by
    intro k hk c c' p hp kk _ t ht
    have hF := hstV k hk c
    have e1 :
        (fun x ↦ iteratedDerivWithin p (fun s ↦ ∂[c'] (fun x ↦ T.vSt s x c) x)
          (Icc (T.pl.t k) (T.pl.t (k + 1))) t) =
        ∂[c'] (fun y ↦ iteratedDerivWithin p (fun s ↦ T.vSt s y c)
          (Icc (T.pl.t k) (T.pl.t (k + 1))) t) := by
      funext x
      exact Kit.norm_iteratedFDerivWithin_le_of_mixed_aux_comm _ _ (hstair k hk)
          (fun z ↦ T.vSt z.1 z.2 c) (hstVslab k hk c) c' p t ht x
    rw [e1]
    have hpd := Evolution.cnormOn_partialDeriv_le (S := (univ : Set R2)) kk (fun y ↦
        iteratedDerivWithin p (fun s ↦ T.vSt s y c) (Icc (T.pl.t k) (T.pl.t (k + 1))) t) c'
    rw [Analysis.cnormOn_univ, Analysis.cnormOn_univ] at hpd
    refine hpd.trans ?_
    obtain ⟨-, hdtj, -⟩ := SolutionConstruction.timeReg_bgTimeData_aux_A2ii_pack
        (fun s y ↦ T.vSt s y c)
        (fun s y ↦ T.vSt s y c) (T.pl.t (k + 2))
      (T.pl.t k) (T.pl.t (k + 1)) (htk0 k) (hstair k hk) (hstair (k + 1) (by omega)) hF
        (fun _ _ _ ↦ rfl) p t ht
    have e2 :
        (fun y ↦ iteratedDerivWithin p (fun s ↦ T.vSt s y c) (Icc (T.pl.t k) (T.pl.t (k + 1))) t) =
        SolutionConstruction.Designed.dtj p (fun s y ↦ T.vSt s y c) t := funext fun y ↦ hdtj y
    rw [e2]
    have h := (hCS p hp (kk + 1) t ⟨(htk0 k).trans ht.1, lt_of_le_of_lt ht.2 (hTstar k hk)⟩).2 c
    have hcn : ∀ (j : ℕ) (u : R2 → ℝ), _root_.BoussinesqBlowup.cnorm j u = Analysis.cnorm j u :=
      fun j u ↦ Analysis.cnormOn_univ j u
    rw [hcn] at h
    simp only [hASdef, dite_eq_left hp]
    exact h
  have hV : ∀ k, 1 ≤ k → ∀ l, l ≤ k + 1 → ∀ c : Fin 2, Kit.Weight.Bdd (Vb l k) (W l k) n
      (fun s ↦ ∑ i ∈ Finset.Ico l (k + 1),
        T.pl.uL i s 0 c + T.cwt (k + 1) s * T.pl.uL (k + 1) s 0 c)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
    fun k hk l hl c ↦ by simp only [hWdef]; exact hVW k hk l hl c
  have hsiteDsm : ∀ k, 1 ≤ k → ∀ i ≤ k, ∀ c c' : Fin 2,
      ContDiffOn ℝ ∞ (fun s ↦ (SolutionConstruction.Reg.siteD T.pl i s) (e c') c)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    intro k hk i hik c c'
    have hab := hstair k hk
    have hr := g.r₀_pos
    set ρ : ℝ := g.r₀ / 20 with hρ
    have hρ0 : 0 < ρ := by positivity
    have hballU : Metric.closedBall (0 : R2) (9 * ρ) ⊆ Metric.ball (0 : R2) (g.r₀ / 2) :=
      Metric.closedBall_subset_ball (by rw [hρ]; linarith [g.r₀_pos])
    obtain ⟨Ft, H, _, hagree, -, hdFt, -, -, _⟩ :=
      siteRows_of_nodeRows_ring_s_asm_5_aux_hadamard hab _ Metric.isOpen_ball ρ hρ0 hballU
      (fun s x ↦ T.pl.uL i s x c) (hFsm k hk i hik c)
    have h1 : ContDiffOn ℝ ∞ (fun s ↦ ∂[c'] (Ft s) 0) (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
      (hdFt c').comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
    refine h1.congr fun s hs ↦ ?_
    have hd : DifferentiableAt ℝ (T.pl.uL i s) 0 := by
      have hsl : ∀ q : Fin 2, ContDiffOn ℝ ∞ (fun y ↦ T.pl.uL i s y q)
          (Metric.ball (0 : R2) (g.r₀ / 2)) := fun q ↦
        (hFsm k hk i hik q).comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy ↦ ⟨hs, hy⟩)
      rw [show T.pl.uL i s = fun y ↦ T.pl.uL i s y from rfl, differentiableAt_euclidean]
      exact fun q ↦ ((hsl q).differentiableOn (by simp)).differentiableAt
          (Metric.ball_mem_nhds _ (by linarith [g.r₀_pos]))
    have h2 : fderiv ℝ (fun y ↦ T.pl.uL i s y c) 0 =
        (EuclideanSpace.proj c).comp (fderiv ℝ (T.pl.uL i s) 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp (0 : R2) hd.hasFDerivAt).fderiv
    have hev : (fun y ↦ Ft s y) =ᶠ[𝓝 (0 : R2)] (fun y ↦ T.pl.uL i s y c) := by
      filter_upwards [Metric.ball_mem_nhds (0 : R2) (show 0 < 17 * ρ / 2 by positivity)] with y hy
      exact hagree s y hy
    change (SolutionConstruction.Reg.siteD T.pl i s) (e c') c =
        fderiv ℝ (Ft s) 0 (EuclideanSpace.single c' (1 : ℝ))
    rw [hev.fderiv_eq, h2]; rfl
  obtain ⟨CG0, hCG0, hG0⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_1_aux_baseSiteGradRows NStar Cr Cg K hK χ₀ hχ η T hT hΘ n
        hsites2 hfan hconjOm hctrl hxc
  set CUs : ℝ := ∑ a ∈ Finset.range (n + 1), |CU a|
  have hCUs0 : 0 ≤ CUs := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrew : ∀ k l, 1 ≤ k → l ≤ k + 1 → ∀ m ≤ n, T.pl.Ufan 0 k m ≤
      CUs * T.pl.Ufan l (max l k) m := by
    intro k l _ _ m hm
    have h1 := hCU m 0 k (Nat.zero_le _)
    have hϖ0 : 0 ≤ T.pl.varpiS 0 := (hFC.2.2.1 0).2.1.le
    have h2 : T.pl.varpiS 0 ^ m ≤ T.pl.varpiS l ^ m :=
      pow_le_pow_left₀ hϖ0 (hFC.2.1 0 l (Nat.zero_le _)) m
    have h3 : T.pl.varpiS l ^ m ≤ T.pl.Ufan l (max l k) m :=
      hFS.U_own l (max l k) m (le_max_left _ _)
    have hU0 : 0 ≤ T.pl.Ufan l (max l k) m := (hFS.U_pos l (max l k) m (le_max_left _ _)).le
    calc T.pl.Ufan 0 k m ≤ CU m * T.pl.varpiS 0 ^ m := h1
      _ ≤ |CU m| * T.pl.varpiS 0 ^ m :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hϖ0 m)
      _ ≤ |CU m| * T.pl.Ufan l (max l k) m := mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg _)
      _ ≤ CUs * T.pl.Ufan l (max l k) m :=
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun a ↦ |CU a|) (fun _ _ ↦ abs_nonneg _)
              (Finset.mem_range.2 (by omega))) hU0
  have hGb0B : ∀ k, 1 ≤ k → ∀ l ≤ k + d, 1 ≤ l → ∀ c c' : Fin 2,
      Kit.Weight.Bdd (CG0 * CUs * T.pl.sigmaFlat 1) (W l k) n (fun s ↦
        (SolutionConstruction.Reg.siteD T.pl 0 s) (e c') c) (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
    intro k hk l hl _ c c'
    have hcl : Kit.Weight.Bdd (CG0 * T.pl.sigmaFlat 1) (fun m ↦ T.pl.Ufan 0 k m) n (fun s ↦
        (SolutionConstruction.Reg.siteD T.pl 0 s) (e c') c)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
      siteRows_of_nodeRows_ring_s_tr_5_aux_bddClosure (hstair k hk)
        (hsiteDsm k hk 0 (Nat.zero_le _) c c')
        fun a' b' ha' hab' hb' ↦ (hG0 k hk a' b' ha' hab' hb' c c').2
    intro m hm x hx
    have h := hcl m hm x hx
    have hσ1 : 0 ≤ T.pl.sigmaFlat 1 := by unfold TowerData.sigmaFlat; exact Real.sqrt_nonneg _
    calc |iteratedDerivWithin m (fun s ↦ (SolutionConstruction.Reg.siteD T.pl 0 s) (e c') c)
          (Icc (T.pl.t k) (T.pl.t (k + 1))) x|
        ≤ CG0 * T.pl.sigmaFlat 1 * T.pl.Ufan 0 k m := h
      _ ≤ CG0 * T.pl.sigmaFlat 1 * (CUs * T.pl.Ufan l (max l k) m) :=
          mul_le_mul_of_nonneg_left (hrew k l hk (hl.trans (by omega)) m hm) (mul_nonneg hCG0 hσ1)
      _ = CG0 * CUs * T.pl.sigmaFlat 1 * W l k m := by simp only [hWdef]; ring
  have hσ0 : ∀ i, 0 ≤ T.pl.sigmaFlat i := fun i ↦ by
    unfold TowerData.sigmaFlat; exact Real.sqrt_nonneg _
  obtain ⟨CUm, hCUm⟩ := hFS.U_mono
  set Ξ₀ : ℝ := max CUm 1 - 1 with hΞ₀
  have hΞ0 : 0 ≤ Ξ₀ := by rw [hΞ₀]; have := le_max_right CUm 1; linarith
  have hUmono : ∀ i l k, i ≤ l → l ≤ k → ∀ a ≤ n, T.pl.Ufan i k a ≤ (1 + Ξ₀) * T.pl.Ufan l k a := by
    intro i l k hil hlk a _
    have h1 := hCUm i l k a hil hlk
    have h2 : CUm ≤ 1 + Ξ₀ := by rw [hΞ₀]; have := le_max_left CUm 1; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (hFS.U_pos l k a hlk).le)
  obtain ⟨Bϖ, hBϖ1, hBϖ⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_varpi_le_sigma NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨Mc, hMc0, hMc⟩ := hconjOm
  have hconjG : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ l', l' ≤ lam → ∀ {a b' : ℝ}, T.pl.t k < a → a < b' →
      b' < T.pl.t (k + 1) → b' < T.pl.Tstar →
      ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a b') ∧
      Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (T.pl.Ufan lam k) n (fun s ↦
        T.conjFactor l' s * T.pl.Omega l' s) (Icc a b') :=
    fun k hk lam hlam l' hl' a b' ha hab hb _ ↦
      ⟨(hMc k hk lam hlam a b' ha hab hb l' hl').2.1,
        (hMc k hk lam hlam a b' ha hab hb l' hl').2.2.2⟩
  have hconj : ∀ m, 1 ≤ m → ∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, ∀ s ∈ Icc (T.pl.tIn m) t',
      T.conjFactor m s = Real.exp ((T.nbg m t').imu s) :=
    fun m _ k₁ _ t' ht' s hs ↦
      conjFactor_eq_exp_imu_fan NStar Cr Cg K hK χ₀ hχ η T hT m s t' hs.1 hs.2
      (lt_of_le_of_lt ht'.2 (hTstar' k₁))
  have hsmG : ∀ k, 1 ≤ k → ∀ i, 1 ≤ i → i ≤ k →
      ContDiffOn ℝ ∞ (fun s ↦ SolutionConstruction.Reg.siteD T.pl i s -
        (T.conjFactor i s * T.pl.Omega i s) •
        Layer.shearCLM (T.pl.xi i s)) (Icc (T.pl.tIn i) (T.pl.t (k + 1))) :=
    fun k hk i hi hik ↦
      (siteRows_of_nodeRows_ring_s_pot_12_aux_hDsm NStar Cr Cg K hK χ₀ hχ η T hT hΘ
        hconj i hi k hik
      (T.pl.t (k + 1)) ⟨(hstair k hk).le, le_rfl⟩).1
  obtain ⟨CSh, hCSh, hSh⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_1_aux_shearRows NStar Cr Cg K hK χ₀ hχ η T hT hΘ n hfan
  have hShear : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ i, 1 ≤ i → i ≤ lam → ∀ {a b' : ℝ}, T.pl.t k < a →
      a < b' → b' < T.pl.t (k + 1) → b' < T.pl.Tstar →
      ∀ c c' : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ (Layer.shearCLM (T.pl.xi i s)) (e c') c) (Icc a b') ∧
        Kit.Weight.Bdd CSh (T.pl.Ufan lam k) n (fun s ↦
          (Layer.shearCLM (T.pl.xi i s)) (e c') c) (Icc a b') :=
    fun k hk lam hlam i hi hil a b' ha hab hb hbT c c' ↦
      hSh k hk lam hlam i hi hil ha.le hab hb hbT c c'
  obtain ⟨CGl, hCGl, hGlt⟩ :=
    siteRows_of_nodeRows_ring_s_pot_1_aux_Golder_lt NStar Cr Cg K hK χ₀ hχ η T hT n
        hfan Kw Ξ₀ hKw1 hΞ0
    (fun l k hlk ↦ ⟨(hFW l k hlk).1, (hFW l k hlk).2.2.1⟩) hUmono hσ0 (fun i ↦ (hFC.2.2.1 i).1)
      (fun i ↦ (hFC.2.2.1 i).2.1)
    Bϖ (by linarith) (fun i _ ↦ (hBϖ i).2) Mc hMc0 hconjG CSh hCSh hShear hsmG
  have hGself : ∃ CGs : ℝ, 0 ≤ CGs ∧ (d = 1 → ∀ k, 1 ≤ k → ∀ {a b' : ℝ}, T.pl.manStart (k + 1) < a →
      a < b' → b' < T.pl.t (k + 1) → b' < T.pl.Tstar →
      ∀ c c' : Fin 2, Kit.Weight.Bdd (CGs * T.pl.sigmaFlat k) (T.pl.Ufan k k) n (fun s ↦
        (SolutionConstruction.Reg.siteD T.pl k s) (e c') c) (Icc a b')) := by
    by_cases hd1 : d = 1
    · obtain ⟨CGs, h0, h⟩ := siteRows_of_nodeRows_ring_s_pot_1_aux_Golder_self NStar Cr Cg K hK χ₀
          hχ η T hT n Kw hKw1
        (fun l k hlk ↦ ⟨(hFW l k hlk).1, (hFW l k hlk).2.2.1⟩) Mc hMc0 hconjG CSh hCSh hShear Cself
          hCself (hselfD hd1) hsmG
      exact ⟨CGs, h0, fun _ k hk a b' ha hab hb hbT c c' ↦ h k hk ha hab hb hbT c c'⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hd1⟩
  obtain ⟨CGs, _, hGs⟩ := hGself
  set CG : ℝ := max CGl CGs
  have hCG : 0 ≤ CG := hCGl.trans (le_max_left _ _)
  have hBmono : ∀ {F F' : ℝ} {Wt : ℕ → ℝ} {f : ℝ → ℝ} {s : Set ℝ}, (∀ m, 0 ≤ Wt m) → F ≤ F' →
      Kit.Weight.Bdd F Wt n f s → Kit.Weight.Bdd F' Wt n f s :=
    fun hWt hFF h m hm x hx ↦ (h m hm x hx).trans (mul_le_mul_of_nonneg_right hFF (hWt m))
  have hUnn : ∀ l k, l ≤ k → ∀ m, 0 ≤ T.pl.Ufan l k m := fun l k hlk m ↦ (hFS.U_pos l k m hlk).le
  have hUkk : ∀ k m, T.pl.Ufan k k m ≤ T.pl.Ufan (k + 1) (k + 1) m := by
    intro k m
    have h1 : T.pl.Ufan k k m = T.pl.varpiS k ^ m := by
      change (∑ m' ∈ Finset.Icc k k, T.pl.psi0 (m' + 1) * T.pl.varpiS m' ^ m) /
          T.pl.psi0 (k + 1) = _
      rw [Finset.Icc_self, Finset.sum_singleton, mul_div_cancel_left₀ _ (ne_of_gt (hFC.2.2.1 k).1)]
    rw [h1]
    exact (pow_le_pow_left₀ (hFC.2.2.1 k).2.1.le (hFC.2.1 k (k + 1) (by omega)) m).trans
        (hFS.U_own (k + 1) (k + 1) m le_rfl)
  have hGbB : ∀ k, 1 ≤ k → ∀ l ≤ k + d, ∀ i, 1 ≤ i → i < l → ∀ c c' : Fin 2,
      Kit.Weight.Bdd (CG * T.pl.sigmaFlat i) (W l k) n (fun s ↦
        (SolutionConstruction.Reg.siteD T.pl i s) (e c') c)
        (Icc (aL k l) (T.pl.t (k + 1))) := by
    intro k hk l hl i hi hil c c'
    have hik : i ≤ k := by omega
    rcases Nat.lt_or_ge k l with hkl | hkl
    · have e : l = k + 1 := by omega
      subst e
      have hd1 : d = 1 := by omega
      have haLe : aL k (k + 1) = T.pl.manStart (k + 1) := by
        simp only [haLdef, ite_eq_right (show ¬ (k + 1 ≤ k) by omega)]
      rw [haLe]
      have hkk : Kit.Weight.Bdd (CG * T.pl.sigmaFlat i) (T.pl.Ufan k k) n (fun s ↦
          (SolutionConstruction.Reg.siteD T.pl i s) (e c') c)
          (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) := by
        refine siteRows_of_nodeRows_ring_s_tr_5_aux_bddClosure (hms k hk).2
            ((hsiteDsm k hk i hik c c').mono (Icc_subset_Icc_left (hms k hk).1.le))
          fun a' b' ha' hab' hb' ↦ ?_
        rcases Nat.lt_or_ge i k with hik' | hik'
        · exact hBmono (hUnn k k le_rfl) (mul_le_mul_of_nonneg_right (le_max_left _ _) (hσ0 i))
            (hGlt k hk k hk le_rfl i hi hik' ((hms k hk).1.trans ha') hab' hb'
              (hb'.trans (hTstar k hk)) c c')
        · have ei : i = k := by omega
          subst ei
          exact hBmono (hUnn i i le_rfl) (mul_le_mul_of_nonneg_right (le_max_right _ _) (hσ0 i))
            (hGs hd1 i hk ha' hab' hb' (hb'.trans (hTstar i hk)) c c')
      intro m hm x hx
      refine (hkk m hm x hx).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCG (hσ0 i)))
      change T.pl.Ufan k k m ≤ T.pl.Ufan (k + 1) (max (k + 1) k) m
      rw [max_eq_left (by omega : k ≤ k + 1)]; exact hUkk k m
    · have haLe : aL k l = T.pl.t k := by simp only [haLdef, ite_eq_left hkl]
      rw [haLe]
      change Kit.Weight.Bdd _ (fun m ↦ T.pl.Ufan l (max l k) m) n _ _
      rw [max_eq_right hkl]
      refine siteRows_of_nodeRows_ring_s_tr_5_aux_bddClosure (hstair k hk)
          (hsiteDsm k hk i hik c c') fun a' b' ha' hab' hb' ↦ ?_
      exact hBmono (hUnn l k hkl) (mul_le_mul_of_nonneg_right (le_max_left _ _) (hσ0 i))
        (hGlt k hk l (by omega) hkl i hi hil ha' hab' hb' (hb'.trans (hTstar k hk)) c c')
  set Gb : ℕ → ℕ → ℝ := fun i _ ↦
      if i = 0 then CG0 * CUs * T.pl.sigmaFlat 1 else CG * T.pl.sigmaFlat i with hGbdef
  have hGb : ∀ k, 1 ≤ k → ∀ l ≤ k + d, ∀ i < l, ∀ c c' : Fin 2,
      Kit.Weight.Bdd (Gb i l) (W l k) n (fun s ↦ (SolutionConstruction.Reg.siteD T.pl i s) (e c') c)
        (Icc (aL k l) (T.pl.t (k + 1))) := by
    intro k hk l hl i hil c c'
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [hGbdef, ite_true]
      have hl1 : l ≤ k + 1 := hl.trans (by omega)
      exact siteRows_of_nodeRows_ring_s_tr_5_aux_bddRestrict (haL k l hk hl1).1 (haL k l hk hl1).2
          (hsiteDsm k hk 0 (Nat.zero_le _) c c')
        (hGb0B k hk l hl (by omega) c c')
    · simp only [hGbdef, ite_eq_right (show i ≠ 0 by omega)]; exact hGbB k hk l hl i hi hil c c'
  obtain ⟨αN, hαN0, hαNl⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_alphaN NStar Cr Cg K hK χ₀ hχ η T hT CG (CG0 * CUs) hCG
        (mul_nonneg hCG0 hCUs0)
  have hαN : ∀ l, ∑ i ∈ Finset.range l, Gb i l ≤ αN * T.pl.varpiS l := fun l ↦
    hαNl l (fun i ↦ Gb i l) (fun i hi _ ↦ by
      simp only [hGbdef, ite_eq_right (show i ≠ 0 by omega)]; exact le_rfl)
      (fun _ ↦ by simp only [hGbdef, ite_true]; exact le_rfl)
  obtain ⟨Cq, hCq0, hbr⟩ :=
    siteRows_of_nodeRows_ring_s_tr_5_aux_hDbridge T n d hd aL haL W Kw hKw1 hWsub hW1 Wmax hWmax
        hstVslab AS hAS0 hAS
    hxcC Np hNp0 hNp hFsm AF hAF0 hAF Gb hGb hyCslab hysmall
  set SAF : ℕ → ℝ := fun i ↦ ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), AF i p (q + 2)
  set A : ℕ → ℕ → ℝ → ℝ := fun l j δ ↦
    Cq * (1 + Np + 2 * (max δ 0) * Wmax l) ^ n * Kw * (∑ p ∈ Finset.range (n + 1),
      ∑ q ∈ Finset.range (n + 1), AS p q) +
      ∑ i ∈ Finset.range l, 2 * (2 ^ n * Kw *
        (Gb i l + Cq * (1 + 2 * (max δ 0) * Wmax l) ^ n * Kw * SAF i * (max δ 0)))
    with hA
  have hWmax0 : ∀ l, 0 ≤ Wmax l := fun l ↦ by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact (hW1 1 0 le_rfl (by omega) 0).trans (hWmax 1 0 le_rfl (by omega) 0 (Nat.zero_le _)) |>
          (zero_le_one.trans ·)
    · exact (hW1 l l hl (by omega) 0).trans (hWmax l l hl (by omega) 0 (Nat.zero_le _)) |>
          (zero_le_one.trans ·)
  have hD : ∀ k, 1 ≤ k → ∀ l, l ≤ k + d → ∀ j ≤ n, ∀ δ : ℝ, 0 < δ →
      (∀ c : Fin 2, Kit.Weight.Bdd δ (W l k) j (fun s ↦ T.nodeRel l s c)
        (Icc (aL k l) (T.pl.t (k + 1)))) →
      ∀ c : Fin 2, Kit.Weight.Bdd (A l j δ * δ) (W l k) j
        (fun s ↦ (T.vSt s (T.xc s + T.nodeRel l s) - T.vSt s (T.xc s)) c +
          ∑ i ∈ Finset.range l, (T.pl.uL i s (T.nodeRel l s) - T.pl.uL i s 0) c) (Icc (aL k l)
            (T.pl.t (k + 1))) := by
    intro k hk l hl j hj δ hδ hy c
    have h := hbr k hk l hl j hj δ hδ hy c
    have e : max δ 0 = δ := max_eq_left hδ.le
    simp only [hA, e]
    exact h
  have hδpos : ∀ l, 0 < 2 *
      (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1)) := by
    intro l
    obtain ⟨hNe, -, hg1, -⟩ :=
      Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg (max l 1) (le_max_right _ _)
    have hN : 0 < T.pl.N (max l 1) := lt_of_lt_of_le (Real.exp_pos 1) hNe
    have := Real.rpow_pos_of_pos hN (-2 + 2 * T.betaL (max l 1))
    positivity
  set δ0 : ℕ → ℝ := fun l ↦
      2 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1))
  have hscale17 : ∀ l, 0 ≤ T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^
      (-2 + 17 / 8 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1) := by
    intro l
    obtain ⟨hNe, -, -, hg0⟩ :=
      Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg (max l 1) (le_max_right _ _)
    have hN : 0 < T.pl.N (max l 1) := lt_of_lt_of_le (Real.exp_pos 1) hNe
    have hσ : 0 ≤ T.pl.sigmaFlat (max l 1) := by
      unfold TowerData.sigmaFlat; exact Real.sqrt_nonneg _
    exact mul_nonneg (mul_nonneg hσ (Real.rpow_nonneg hN.le _)) hg0
  have hscale3 : ∀ l, 0 ≤ T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-(7 / 4 : ℝ)) *
      T.gaugeL Cg (max l 1) := by
    intro l
    obtain ⟨hNe, -, -, hg0⟩ :=
      Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg (max l 1) (le_max_right _ _)
    have hN : 0 < T.pl.N (max l 1) := lt_of_lt_of_le (Real.exp_pos 1) hNe
    have hσ : 0 ≤ T.pl.sigmaFlat (max l 1) := by
      unfold TowerData.sigmaFlat; exact Real.sqrt_nonneg _
    exact mul_nonneg (mul_nonneg hσ (Real.rpow_nonneg hN.le _)) hg0
  set E : ℕ → ℕ → ℝ := fun l k ↦
      if l ≤
      k then T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 +
              17 / 8 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1)
    else T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-(7 / 4 : ℝ)) *
          T.gaugeL Cg (max l 1) with hEdef
  have hE0 : ∀ l k, 0 ≤ E l k := fun l k ↦ by
    simp only [hEdef]; split_ifs; exacts [hscale17 l, hscale3 l]
  obtain ⟨MN1, hMN10, hMNl1⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_MN NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n CvU hCvU0
  obtain ⟨MN3, _, hMNl3⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_MN74 NStar Cr Cg K hK χ₀ hχ η T hT hNreg
        hCrle n CvU3 hCvU30
  obtain ⟨CfN1, _, hCfNl1⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_CfN NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle CvU hCvU0
  obtain ⟨CfN3, _, hCfNl3⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_CfN74 NStar Cr Cg K hK χ₀ hχ η T hT hNreg
        hCrle CvU3 hCvU30
  set MN : ℝ := max MN1 MN3
  have hMN0' : 0 ≤ MN := hMN10.trans (le_max_left _ _)
  set CfN : ℝ := max CfN1 CfN3
  have hMN : ∀ l k, ∀ a ≤ n, (δ0 l + Vb l k / T.pl.varpiS l) * T.pl.varpiS l ^ a ≤ MN := by
    intro l k a ha
    by_cases hlk : l ≤ k
    · exact (hMNl1 l a ha (Vb l k) (hVb l k) (hVbU17 l k hlk)).trans (le_max_left _ _)
    · exact (hMNl3 l a ha (Vb l k) (hVb l k) (hVbU3 l k hlk)).trans (le_max_right _ _)
  have hCfN : ∀ l k, T.pl.varpiS l * δ0 l + Vb l k ≤ CfN * E l k := by
    intro l k
    by_cases hlk : l ≤ k
    · simp only [hEdef, ite_eq_left hlk]
      exact (hCfNl1 l (Vb l k) (hVbU17 l k hlk)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hscale17 l))
    · simp only [hEdef, ite_eq_right hlk]
      exact (hCfNl3 l (Vb l k) (hVbU3 l k hlk)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (hscale3 l))
  have hA4 : ∀ i, 1 ≤ i → 1 ≤ T.pl.Aflat4 i := fun i hi ↦
    (fanBridge_dict NStar Cr Cg K hK χ₀ hχ η T hT hCrle hΘ.core i hi i hi le_rfl (T.pl.t i)
      ⟨le_rfl, (hstair' i).le⟩).2.2.2.1
  obtain ⟨HcN1, hHcN10, hHc1⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_HcNT NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n Kc CvU
        Cb ((3 * (n : ℝ) + 5) * Jc) hKc1 hCvU0 hCb0 (by positivity)
    Lf hLf AF hAF0 Chat hChat0 Fj hAFle hAFbase hA4 hFjle
  obtain ⟨HcN3, _, hHc3⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_HcN74 NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n Kc CvU3
        Cb ((3 * (n : ℝ) + 5) * Jc) hKc1 hCvU30 hCb0 (by positivity)
    Lf hLf AF hAF0 Chat hChat0 Fj hAFle hAFbase hA4 hFjle
  set HcN : ℝ := max HcN1 HcN3
  have hHcNl : ∀ l k, (∑ i ∈ Finset.range l, SAF i) * (δ0 l + Vb l k / T.pl.varpiS l) ≤ HcN := by
    intro l k
    by_cases hlk : l ≤ k
    · exact (hHc1 l (Vb l k) (hVb l k) (hVbU17 l k hlk)).trans (le_max_left _ _)
    · exact (hHc3 l (Vb l k) (hVb l k) (hVbU3 l k hlk)).trans (le_max_right _ _)
  set SAS : ℝ := ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), AS p q
  have hSAS0 : 0 ≤ SAS := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hAS0 _ _
  set bN : ℝ := Cq * (1 + Np) ^ n * Kw * SAS with hbN
  have hbN0 : 0 ≤ bN := by positivity
  set aN : ℕ → ℝ := fun l ↦ ∑ i ∈ Finset.range l, 2 * (2 ^ n * Kw * Gb i l) with haN
  set hN : ℕ → ℝ := fun l ↦ 2 * (2 ^ n * Kw * (Cq * Kw)) * ∑ i ∈ Finset.range l, SAF i with hhN
  have hAenv : ∀ l, ∀ δ, 0 ≤ δ → A l 0 δ ≤ aN l + bN * (1 + 2 * δ * Wmax l) ^ n +
      hN l * (1 + 2 * δ * Wmax l) ^ n * δ := by
    intro l δ hδ
    have e : max δ 0 = δ := max_eq_left hδ
    simp only [hA, e]
    have hW0 := hWmax0 l
    have hpow : (1 + Np + 2 * δ * Wmax l) ^ n ≤ (1 + Np) ^ n * (1 + 2 * δ * Wmax l) ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
          (by nlinarith [mul_nonneg hNp0 (mul_nonneg (mul_nonneg zero_le_two hδ) hW0)]) n
    have h1 : Cq * (1 + Np + 2 * δ * Wmax l) ^ n * Kw * SAS ≤ bN * (1 + 2 * δ * Wmax l) ^ n := by
      rw [hbN]
      have := mul_le_mul_of_nonneg_left hpow (show 0 ≤ Cq * Kw * SAS by positivity)
      calc Cq * (1 + Np + 2 * δ * Wmax l) ^ n * Kw * SAS =
            (Cq * Kw * SAS) * (1 + Np + 2 * δ * Wmax l) ^ n := by ring
        _ ≤ (Cq * Kw * SAS) * ((1 + Np) ^ n * (1 + 2 * δ * Wmax l) ^ n) := this
        _ = Cq * (1 + Np) ^ n * Kw * SAS * (1 + 2 * δ * Wmax l) ^ n := by ring
    have h2 : ∑ i ∈ Finset.range l,
        2 * (2 ^ n * Kw * (Gb i l + Cq * (1 + 2 * δ * Wmax l) ^ n * Kw * SAF i * δ)) =
        aN l + hN l * (1 + 2 * δ * Wmax l) ^ n * δ := by
      simp only [haN, hhN, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h2]; linarith
  set MN' : ℝ := MN * ∑ a ∈ Finset.range (n + 1), |CU a|
  have hBs : ∀ l k, ∃ C : ℕ → ℝ, C 0 = 1 ∧
      (∀ j, C (j + 1) = (αN * (2 * (2 ^ n * Kw)) + bN * (1 + 2 * C j * MN') ^ n +
        1 * (2 * (2 ^ n * Kw * (Cq * Kw)) * HcN) * C j * (1 + 2 * C j * MN') ^ n) * C j + 1) ∧
        (∀ j, 1 ≤ C j) ∧
      δ0 l ≤ C 0 * (δ0 l + Vb l k / T.pl.varpiS l) ∧
      (∀ j, (A l 0 (C j * (δ0 l + Vb l k / T.pl.varpiS l)) *
        (C j * (δ0 l + Vb l k / T.pl.varpiS l)) + Vb l k) / T.pl.varpiS l ≤
          C (j + 1) * (δ0 l + Vb l k / T.pl.varpiS l) ∧
          δ0 l ≤ C (j + 1) * (δ0 l + Vb l k / T.pl.varpiS l)) ∧
      (∀ j, A l 0 (C j * (δ0 l + Vb l k / T.pl.varpiS l)) *
        (C j * (δ0 l + Vb l k / T.pl.varpiS l)) + Vb l k ≤
          C (j + 1) * (T.pl.varpiS l * δ0 l + Vb l k)) := by
    intro l k
    have hϖ := hϖpos l
    refine siteRows_of_nodeRows_ring_s_cyl_6_auxv_Bseq n (T.pl.varpiS l) (δ0 l) (Vb l k) (Wmax l)
        (aN l) bN (hN l)
      (αN * (2 * (2 ^ n * Kw))) bN MN' ((2 * (2 ^ n * Kw * (Cq * Kw)) * HcN)) 1 (fun δ ↦ A l 0 δ) hϖ
      (hδpos l).le (hVb l k) (hWmax0 l) ?_ ?_ ?_ (by positivity) hbN0
      (mul_nonneg hMN0' (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (by positivity) (hAenv l) ?_ ?_
    · change ∑ i ∈ Finset.range l, 2 * (2 ^ n * Kw * Gb i l) ≤
          αN * (2 * (2 ^ n * Kw)) * T.pl.varpiS l
      rw [← Finset.mul_sum, show ∑ i ∈ Finset.range l, 2 ^ n * Kw * Gb i l =
          2 ^ n * Kw * ∑ i ∈ Finset.range l, Gb i l by rw [Finset.mul_sum]]
      have := mul_le_mul_of_nonneg_left (hαN l) (show 0 ≤ 2 * (2 ^ n * Kw) by positivity)
      nlinarith [this]
    · exact le_mul_of_one_le_right hbN0 (hϖ1 l)
    · exact inv_le_one_of_one_le₀ (hϖ1 l)
    · change (δ0 l + Vb l k / T.pl.varpiS l) * Wmax l ≤ MN * ∑ a ∈ Finset.range (n + 1), |CU a|
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have h1 := hMN l k a (by have := Finset.mem_range.1 ha; omega)
      calc (δ0 l + Vb l k / T.pl.varpiS l) * (|CU a| * T.pl.varpiS l ^ a) =
            |CU a| * ((δ0 l + Vb l k / T.pl.varpiS l) * T.pl.varpiS l ^ a) := by ring
        _ ≤ |CU a| * MN := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = MN * |CU a| := mul_comm _ _
    · change 2 * (2 ^ n * Kw * (Cq * Kw)) * (∑ i ∈ Finset.range l, SAF i) *
          (δ0 l + Vb l k / T.pl.varpiS l) ≤ 2 * (2 ^ n * Kw * (Cq * Kw)) * HcN
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hHcNl l k) (by positivity)
  choose Cs hCs0 hCsucc hCs1 hCsB0 hCsStep hCsFin using hBs
  have hCeq : ∀ l k j, Cs l k j = Cs 0 0 j := by
    intro l k j
    induction j with
    | zero => rw [hCs0, hCs0]
    | succ j ih => rw [hCsucc l k j, hCsucc 0 0 j, ih]
  set Bseq : ℕ → ℕ → ℕ → ℝ := fun l k j ↦ Cs 0 0 j * (δ0 l + Vb l k / T.pl.varpiS l) with hBseq
  set Cfin : ℝ := max 2 (2 * Cs 0 0 (n + 1) * CfN)
  have hAj : ∀ l j δ, A l j δ = A l 0 δ := fun l j δ ↦ by simp only [hA]
  have hB0' : ∀ l k, 2 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1)) ≤
      Bseq l k 0 := by
    intro l k
    have := hCsB0 l k
    rw [hCs0] at this
    change δ0 l ≤ Cs 0 0 0 * _
    rw [hCs0]
    exact this
  have hBstep' : ∀ l k, ∀ j ≤ n, (A l j (Bseq l k j) * Bseq l k j + Vb l k) / T.pl.varpiS l ≤
      Bseq l k (j + 1) ∧
      2 * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1)) ≤
        Bseq l k (j + 1) := by
    intro l k j _
    obtain ⟨h1, h2⟩ := hCsStep l k j
    rw [hCeq l k j, hCeq l k (j + 1)] at h1; rw [hCeq l k (j + 1)] at h2
    refine ⟨?_, h2⟩
    rw [hAj l j]; exact h1
  have hfin' : ∀ l k, 2 * (A l n (Bseq l k n) * Bseq l k n + Vb l k) ≤ Cfin * E l k := by
    intro l k
    have h1 := hCsFin l k n
    rw [hCeq l k n, hCeq l k (n + 1)] at h1
    rw [hAj l n]
    have h2 := hCfN l k
    have hC0 : 0 ≤ Cs 0 0 (n + 1) := zero_le_one.trans (hCs1 0 0 (n + 1))
    calc 2 * (A l 0 (Bseq l k n) * Bseq l k n + Vb l k) ≤
          2 * (Cs 0 0 (n + 1) * (T.pl.varpiS l * δ0 l + Vb l k)) := by
          linarith
      _ ≤ 2 * (Cs 0 0 (n + 1) * (CfN * E l k)) := by gcongr
      _ = (2 * Cs 0 0 (n + 1) * CfN) * E l k := by ring
      _ ≤ Cfin * E l k := mul_le_mul_of_nonneg_right (le_max_right _ _) (hE0 l k)
  set Vf : ℕ → ℕ → ℝ → R2 := fun k l s ↦ ∑ i ∈ Finset.Ico l (k + 1),
      T.pl.uL i s 0 + T.cwt (k + 1) s • T.pl.uL (k + 1) s 0
  have hVfapply : ∀ k l s (c : Fin 2), Vf k l s c = ∑ i ∈ Finset.Ico l (k + 1),
      T.pl.uL i s 0 c + T.cwt (k + 1) s * T.pl.uL (k + 1) s 0 c := by
    intro k l s c
    change (∑ i ∈ Finset.Ico l (k + 1), T.pl.uL i s 0 + T.cwt (k + 1) s • T.pl.uL (k + 1) s 0) c = _
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        BoussinesqBlowup.Evolution.Tower.tower_layers_reg_aux_sumApply]
  have hsmSum : ∀ k, 1 ≤ k →
      ∀ l, ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ ∑ i ∈ Finset.Ico l (k + 1),
        T.pl.uL i s 0 c + T.cwt (k + 1) s * T.pl.uL (k + 1) s 0 c)
      (Icc (T.pl.t k) (T.pl.t (k + 1))) := fun k hk l c ↦
    (ContDiffOn.sum fun i hi ↦
      (EuclideanSpace.proj c : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (huC k hk i (Finset.mem_range.2 (by have := (Finset.mem_Ico.1 hi).2; omega)))).add
      ((hcwtSm k hk).mul ((EuclideanSpace.proj c : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (huC k hk (k + 1) (Finset.mem_range.2 (by omega)))))
  have hVfC : ∀ k, 1 ≤ k → ∀ l, l ≤ k + d →
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ Vf k l s c) (Icc (aL k l) (T.pl.t (k + 1))) := by
    intro k hk l hl c
    have h := (hsmSum k hk l c).mono (haLsub k l hk (hl.trans (by omega)))
    exact h.congr fun s _ ↦ hVfapply k l s c
  have hVsub : ∀ k, 1 ≤ k → ∀ l, l ≤ k + d →
      ∀ c : Fin 2, Kit.Weight.Bdd (Vb l k) (W l k) n (fun s ↦ Vf k l s c)
      (Icc (aL k l) (T.pl.t (k + 1))) := by
    intro k hk l hl c
    have hl1 : l ≤ k + 1 := hl.trans (by omega)
    have h1 := siteRows_of_nodeRows_ring_s_tr_5_aux_bddRestrict (haL k l hk hl1).1
        (haL k l hk hl1).2 (hsmSum k hk l c) (hV k hk l hl1 c)
    exact fan_step_slow_aux_bdd_congr h1 (fun s _ ↦ (hVfapply k l s c).symm)
  have hpack := siteRows_of_nodeRows_ring_s_unq_1_aux_nodeRelPack Cg T n d aL (fun k l hk hl ↦
      haL k l hk (hl.trans (by omega))) hTstar
    (fun k l hk hl ↦ by
      rcases Nat.lt_or_ge k l with hkl | hkl
      · have e : l = k + 1 := by omega
        subst e; simp only [haLdef, ite_eq_right (show ¬ (k + 1 ≤ k) by omega)]
        change T.pl.t (k + 1 - 1) ≤ _; rw [Nat.add_sub_cancel]; exact (hms k hk).1.le
      · simp only [haLdef, ite_eq_left hkl]; exact htIn k l hk (hl.trans (by omega)))
    W Kw (fun k l hk hl ↦ hWsub k l hk (hl.trans (by omega))) (fun k l hk hl ↦
            hW1 k l hk (hl.trans (by omega)) 0)
    (fun l ↦ T.pl.varpiS l) hϖpos (fun k l hk hl ↦ hshift k l hk (hl.trans (by omega))) hyC Vf hVfC
    (fun k hk l hl t' ht' ↦ hN1 k hk l (hl.trans (by omega)) t'
            (haLsub k l hk (hl.trans (by omega)) ht'))
    hvSt0 2 two_pos (fun k hk l hl s hs ↦
            hdistI k hk l (hl.trans (by omega)) s (haLsub k l hk (hl.trans (by omega)) hs)) hδpos Vb
    hVsub (fun l _ j δ ↦ A l j δ) (fun k hk l hl j hj δ hδ hB c ↦ hD k hk l hl j hj δ hδ hB c) Bseq
            hB0' hBstep' E Cfin (le_max_left _ _) hfin'
  refine ⟨Cfin, by positivity, fun k hk l hl u hu huT htl ↦ ⟨?_, fun a ha1 han hguard ↦ ?_⟩⟩
  · have hsc : 0 ≤ T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) * T.gaugeL Cg (max l 1) := by
      have := hδpos l; linarith
    exact (hdist k hk l (hl.trans (by omega)) u hu huT htl).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hsc)
  · have huA : aL k l ≤ u := by
      by_cases hlk : l ≤ k
      · simp only [haLdef, ite_eq_left hlk]; exact hu.1
      · simp only [haLdef, ite_eq_right hlk]; exact hguard (by omega)
    have h := (hpack k hk l hl u ⟨huA, hu.2⟩ huT htl).2 a ha1 han
    simp only [hWdef, hEdef] at h
    exact h

end SolutionConstruction
end Ring
end EulerBlowup
