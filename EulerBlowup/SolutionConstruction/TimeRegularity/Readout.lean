/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit.WeightedBounds
import EulerBlowup.SolutionConstruction.FanRing.Exceptional.FanKit
import EulerBlowup.SolutionConstruction.LayerRows.JunkRatio.SegmentRows

public import EulerBlowup.SolutionConstruction.TimeRegularity.Readout.Amplitudes
public import EulerBlowup.Steering.TimeRows

/-!
# Two-point readout and the steering rows

On stage `k` the swirl gradient has length at least `0.98 Agrad k` at the newest node or at the
node shifted by `xHalf` (`readout_two_points_ring`), since the growing layer has opposite gradients
at the two points and the older layers add a fixed gradient. The meridional readout bounds the
staircase amplitude `A k / (2r₀)` by the swirl gradients over `r` at the two points
(`readout_merid_final`). Also here are the rows of the steering kinematics, residual and matrix
(`steerRowsKin_ring`, `steerRowsRes_ring`, `msteer_rows_ring`). The thresholds `ThresholdsR` and
the amplitude facts are in
`EulerBlowup.SolutionConstruction.TimeRegularity.Readout.Amplitudes`.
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

/-- The growing layer `k + 1` has gradient close to `-b` at the node and close to `b` half a
wavelength away, where `|b| = Agrad (k + 1)`. -/
private theorem readout_two_points_ring_grow_aux (NStar Cr Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    {pde : Tower.PDEIface g κc Pr} (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hpde : ∀ m s, pde.stagePDE T Cr m s → T.StagePDEAtRing Cr m s)
    (hsz : ∀ m s, pde.sizes T Cr m s → T.StageSizesAtRing K hK χ₀ hχ Cr m s)
    (hsf : SolutionConstruction.StaircaseFacts T.pl)
    (k : ℕ) (τ : ℝ) (hτ : τ ∈ Ico (T.pl.t k) (T.pl.t (k + 1))) :
    let p := T.pl.P (k + 1)
    let ξ := T.pl.xi (k + 1) τ
    let G := T.pl.growth (k + 1) τ * p.thetaSeed * ‖ξ‖
    let b : R2 := (T.pl.ramp (k + 1) τ * p.thetaSeed * T.pl.growth (k + 1) τ) • ξ
    let Csh := Tower.CshRingOf g K hK Pr p.β (Cr p.β) χ₀ hχ
    ContDiff ℝ ∞ (fun y ↦ T.pl.θL (k + 1) τ (T.nodeRel (k + 1) τ + y)) ∧
    ‖Layer.siteGrad (fun y ↦ T.pl.θL (k + 1) τ (T.nodeRel (k + 1) τ + y)) + b‖ ≤
      Csh * Real.log p.N ^ Csh * p.N ^ (-(2 * p.β)) * G ∧
    ‖Layer.siteGrad (fun y ↦ T.pl.θL (k + 1) τ (T.nodeRel (k + 1) τ + (xHalf T k τ + y))) - b‖ ≤
      Csh * Real.log p.N ^ Csh * p.N ^ (-p.β) * G ∧
    ‖b‖ = T.pl.Agrad (k + 1) τ ∧ 0 ≤ G ∧ G ≤ T.pl.Agrad (k + 1) τ + 21 * p.gauge (Cr p.β) := by
  intro p ξ G b Csh
  have hk1 : 1 ≤ k + 1 := by omega
  have hm0 : k + 1 ≠ 0 := by omega
  obtain ⟨_, hN1, hN, _⟩ :=
    readout_two_points_ring_logN_aux NStar Cr Cg Kexp hNdom hCg T hT (k + 1) hk1
  have hNpos : 0 < p.N := p.N_pos
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have ht' : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨hL, -, hst, -, hszR⟩ := hT.older (k + 1) hk1 (T.pl.t (k + 1)) ht' (k + 1) hk1 le_rfl
  obtain ⟨R, hKin, _, K4, hRH, -⟩ := hpde _ _ hst
  obtain ⟨R', hKin', tv, hSO, -, -, hθ, -, -, hsm⟩ := hsz _ _ hszR
  have hera : τ ∈ Icc (T.pl.tIn (k + 1)) (T.pl.t (k + 1)) := by
    refine ⟨?_, hτ.2.le⟩
    change T.pl.t (k + 1 - 1) ≤ τ
    rw [Nat.add_sub_cancel]; exact hτ.1
  obtain ⟨_, hgr, _⟩ := readout_two_points_ring_ident_aux T (k + 1) hk1
      (T.pl.t (k + 1)) R hKin τ hera
  obtain ⟨hramp', hgr', hxi'⟩ :=
    readout_two_points_ring_ident_aux T (k + 1) hk1 (T.pl.t (k + 1)) R' hKin' τ hera
  have hθeq : (fun y ↦ T.pl.θL (k + 1) τ (T.nodeRel (k + 1) τ + y)) =
      Layer.gamLayer Pr (T.pl.P (k + 1)) R' (T.pl.N (k + 1 - 1)) τ := by cas
  have hθeq' : (fun y ↦ T.pl.θL (k + 1) τ (T.nodeRel (k + 1) τ + (xHalf T k τ + y))) =
      fun y ↦ Layer.gamLayer Pr (T.pl.P (k + 1)) R' (T.pl.N (k + 1 - 1)) τ
        (Layer.xHalfR (T.pl.P (k + 1)) R' τ + y) := by
    funext y
    rw [hθ τ hera, add_sub_cancel_left]
    unfold Layer.xHalfR xHalf
    rw [hxi']
  have hTh' : R'.Theta (Layer.ramp Pr (T.nbg (k + 1) (T.pl.t (k + 1))) (T.pl.N (k + 1 - 1)))
      (T.pl.P (k + 1)).thetaSeed τ =
      T.pl.ramp (k + 1) τ * (T.pl.P (k + 1)).thetaSeed * T.pl.growth (k + 1) τ := by
    unfold Layer.NodeRecipeKin.Theta; rw [hramp', hgr']
  have h1 := hSO.site_grad τ hera
  have h2 := hSO.site_grad_half τ hera
  rw [hTh', hxi', hgr'] at h1 h2
  rw [← hθeq] at h1
  rw [← hθeq'] at h2
  have hseed : 0 < (T.pl.P (k + 1)).thetaSeed := Real.rpow_pos_of_pos hNpos _
  have hgrpos : 0 < T.pl.growth (k + 1) τ := by rw [← hgr]; exact hRH.growth_pos τ hera
  have hw01 := Layer.wb_mem_Icc Pr (T.pl.N (k + 1 - 1) * (τ - T.pl.tIn (k + 1)))
  have hw0 : 0 ≤ T.pl.ramp (k + 1) τ := hw01.1
  have hG0 : 0 ≤ G := by positivity
  have hbn : ‖b‖ = T.pl.Agrad (k + 1) τ := by
    change ‖(T.pl.ramp (k + 1) τ * (T.pl.P (k + 1)).thetaSeed * T.pl.growth (k + 1) τ) •
        T.pl.xi (k + 1) τ‖ = _
    unfold Tower.TowerData.Agrad Tower.TowerData.Theta
    rw [ite_eq_right hm0, norm_smul, Real.norm_eq_abs, Tower.TowerData.sgnAmp, neg_one_mul, abs_neg,
      abs_of_nonneg (by positivity)]
  have hAgr : T.pl.Agrad (k + 1) τ = T.pl.ramp (k + 1) τ * (T.pl.P (k + 1)).thetaSeed *
      T.pl.growth (k + 1) τ * ‖ξ‖ := by
    unfold Tower.TowerData.Agrad Tower.TowerData.Theta
    rw [ite_eq_right hm0, Tower.TowerData.sgnAmp, neg_one_mul, abs_neg,
        abs_of_nonneg (by positivity)]
  have hGle : G ≤ T.pl.Agrad (k + 1) τ + 21 * (T.pl.P (k + 1)).gauge (Cr (T.pl.P (k + 1)).β) := by
    have hAg0 : 0 ≤ T.pl.Agrad (k + 1) τ := by unfold Tower.TowerData.Agrad; positivity
    have hγ : (T.pl.P (k + 1)).gammaStar ≤ (T.pl.P (k + 1)).gauge (Cr (T.pl.P (k + 1)).β) :=
      hRH.gauge.gammaStar
    have hP1 : 1 ≤ (T.pl.P (k + 1)).gauge (Cr (T.pl.P (k + 1)).β) :=
      hRH.gauge.Nprev.1.trans hRH.gauge.Nprev.2
    by_cases hburn : (T.pl.N (k + 1 - 1))⁻¹ ≤ τ - T.pl.tIn (k + 1)
    · have hNprev : 0 < T.pl.N (k + 1 - 1) := by
        rw [Nat.add_sub_cancel]
        unfold Tower.TowerData.N
        split
        · have h1 := hT.base.N0_ge
          have h2 : κc * T.pl.base.A0 = 1e5 := hT.base.normalisation
          rw [h2] at h1
          have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
          linarith
        · exact Real.exp_pos _
      have hramp1 : T.pl.ramp (k + 1) τ = 1 := by
        unfold Tower.TowerData.ramp
        apply Pr.hw.one
        calc (1 : ℝ) = T.pl.N (k + 1 - 1) * (T.pl.N (k + 1 - 1))⁻¹ := by field_simp
          _ ≤ T.pl.N (k + 1 - 1) * (τ - T.pl.tIn (k + 1)) :=
            mul_le_mul_of_nonneg_left hburn hNprev.le
      have : G = T.pl.Agrad (k + 1) τ := by rw [hAgr, hramp1]; ring
      linarith [mul_nonneg (show (0 : ℝ) ≤ 21 by norm_num) (le_trans zero_le_one hP1)]
    · push Not at hburn
      obtain ⟨tv', -, -, hburnin, -⟩ := (hT.state (k + 1) hk1).2.birth (k + 1) hk1 le_rfl
      have hRh := hburnin τ ⟨hera.1, by linarith⟩
      have hgr21 : T.pl.growth (k + 1) τ ≤ 21 := by
        have h1 : T.pl.growth (k + 1) τ ≤ ‖T.pl.Rhat (k + 1) τ (T.pl.tIn (k + 1)) (e 0)‖ := by
          unfold Tower.TowerData.growth
          exact (le_abs_self _).trans (by
            have := abs_apply_le_norm (T.pl.Rhat (k + 1) τ (T.pl.tIn (k + 1)) (e 0)) 0
            exact this)
        have h2 : ‖T.pl.Rhat (k + 1) τ (T.pl.tIn (k + 1)) (e 0)‖ ≤
            ‖T.pl.Rhat (k + 1) τ (T.pl.tIn (k + 1))‖ := by
          have := (T.pl.Rhat (k + 1) τ (T.pl.tIn (k + 1))).le_opNorm (e 0)
          have he : ‖(e 0 : R2)‖ = 1 := by simp [e]
          rw [he, mul_one] at this; exact this
        linarith [SolutionConstruction.growing_site_grad_two_points_aux_exp3]
      have hstretch := hL.L.stretch τ hera
      rw [hN] at hstretch
      have hts : (T.pl.P (k + 1)).thetaSeed ≤ (T.pl.P (k + 1)).N ^ (-(1 : ℝ)) := by
        unfold Layer.LayerParams.thetaSeed
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have hinv : (T.pl.P (k + 1)).N * (T.pl.P (k + 1)).N ^ (-(1 : ℝ)) = 1 := by
        rw [Real.rpow_neg_one, mul_inv_cancel₀ hNpos.ne']
      have hsx : (T.pl.P (k + 1)).thetaSeed * ‖ξ‖ ≤
          (T.pl.P (k + 1)).gauge (Cr (T.pl.P (k + 1)).β) := by
        calc (T.pl.P (k + 1)).thetaSeed * ‖ξ‖
            ≤ (T.pl.P (k + 1)).N ^ (-(1 : ℝ)) * ((T.pl.P (k + 1)).gammaStar * (T.pl.P (k + 1)).N) :=
              mul_le_mul hts hstretch (norm_nonneg _) (Real.rpow_nonneg hNpos.le _)
          _ = (T.pl.P (k + 1)).gammaStar := by rw [mul_comm, mul_assoc, hinv, mul_one]
          _ ≤ _ := hγ
      have : G ≤ 21 * (T.pl.P (k + 1)).gauge (Cr (T.pl.P (k + 1)).β) := by
        change T.pl.growth (k + 1) τ * (T.pl.P (k + 1)).thetaSeed * ‖ξ‖ ≤ _
        rw [mul_assoc]
        exact mul_le_mul hgr21 hsx (by positivity) (by norm_num)
      linarith
  refine ⟨?_, h1, h2, hbn, hG0, hGle⟩
  rw [hθeq]; exact (hsm τ hera).1

/-- The newest node is within `4.5 / N` of the centre, `GamBar` is flat at the centre, and the
centre lies in the disc of radius `R₀/2`. -/
private theorem readout_two_points_ring_node_aux (NStar Cr Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hsf : SolutionConstruction.StaircaseFacts T.pl)
    (k : ℕ) (τ : ℝ) (hτT : τ ∈ Ico 0 T.pl.Tstar) (hτ : τ ∈ Ico (T.pl.t k) (T.pl.t (k + 1))) :
    ‖T.nodeRel (k + 1) τ‖ ≤ 4.5 * (T.pl.P (k + 1)).N⁻¹ ∧ fderiv ℝ T.GamBar (T.xc τ) = 0 ∧
    (T.pl.P (k + 1)).N ^ (-1 + 2 * (T.pl.P (k + 1)).β) * (T.pl.P (k + 1)).gauge
      (Cg (T.pl.P (k + 1)).β) ≤ g.r₀ ∧
    ‖T.xc τ‖ ≤ g.R₀ / 2 := by
  have hk1 : 1 ≤ k + 1 := by omega
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have ht' : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨hL, -, -, -, -⟩ := hT.older (k + 1) hk1 (T.pl.t (k + 1)) ht' (k + 1) hk1 le_rfl
  have hera : τ ∈ Icc (T.pl.tIn (k + 1)) (T.pl.t (k + 1)) := by
    refine ⟨?_, hτ.2.le⟩
    change T.pl.t (k + 1 - 1) ≤ τ
    rw [Nat.add_sub_cancel]; exact hτ.1
  obtain ⟨_, hN1, hN, _⟩ :=
    readout_two_points_ring_logN_aux NStar Cr Cg Kexp hNdom hCg T hT (k + 1) hk1
  have hβ := (T.pl.P (k + 1)).β_pos
  have hβ' := (T.pl.P (k + 1)).β_le
  have hNpos : 0 < (T.pl.P (k + 1)).N := Real.exp_pos _
  have hthr := hT.thresholds (k + 1) hk1
  rw [hN] at hthr
  have habs :=
    (Tower.nstarRing_spec thr4 Cg Kc (T.pl.P (k + 1)).β (T.pl.P (k + 1)).N hβ hβ' (hCg _ hβ)
    ((hNring _ hβ hβ').trans hthr)).2
  have hdist := hL.Lnode.dist τ hera
  have hrows := habs.abs5R_rows.2.1
  have hd : ‖T.nodeRel (k + 1) τ‖ ≤ 4.5 * (T.pl.P (k + 1)).N⁻¹ := by
    have h1 : T.pl.N (k + 1) ^ (-2 + 2 * T.betaL (k + 1)) * T.gaugeL Cg (k + 1) =
        (T.pl.P (k + 1)).N ^ (-1 + (T.pl.P (k + 1)).β) *
          ((T.pl.P (k + 1)).N ^ (-1 + (T.pl.P (k + 1)).β) *
            Tower.gaugeP (Cg (T.pl.P (k + 1)).β) (T.pl.P (k + 1)).N) := by
      rw [hN, ← mul_assoc, ← Real.rpow_add hNpos]
      unfold Tower.TowerData.betaL; ring_nf; rfl
    rw [h1] at hdist
    have h0 : 0 ≤ (T.pl.P (k + 1)).N ^ (-1 + (T.pl.P (k + 1)).β) := Real.rpow_nonneg hNpos.le _
    have h2 := mul_le_mul_of_nonneg_left hrows h0
    have h3 : (T.pl.P (k + 1)).N ^ (-1 + (T.pl.P (k + 1)).β) * (T.pl.P (k + 1)).N ^
        (-(3 * (T.pl.P (k + 1)).β / 2)) ≤
        (T.pl.P (k + 1)).N⁻¹ := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hNinv : 0 ≤ (T.pl.P (k + 1)).N⁻¹ := inv_nonneg.2 hNpos.le
    linarith
  obtain ⟨-, hnode⟩ := node_near_ring NStar Cr Cg thr4 Kc hKc hNring hCg T hT
  have hxc : ‖T.xc τ‖ ≤ g.R₀ / 2 := (hnode τ hτT).2.1
  obtain ⟨hGsm, hGflat⟩ := thresholdsR_of_tower_aux_gamBar T Cg hT.base
  have hflat : fderiv ℝ T.GamBar (T.xc τ) = 0 := by
    have hcont : Continuous (fderiv ℝ T.GamBar) := hGsm.continuous_fderiv (by simp)
    have hclosed : IsClosed {y : R2 | fderiv ℝ T.GamBar y = 0} := isClosed_eq hcont continuous_const
    have hsub : Metric.ball (0 : R2) (g.R₀ / 2) ⊆ {y : R2 | fderiv ℝ T.GamBar y = 0} := fun y hy ↦
      hGflat y (by rwa [Metric.mem_ball, dist_zero_right] at hy)
    have hcl := (hclosed.closure_subset_iff).2 hsub
    rw [closure_ball (0 : R2) (by linarith [g.R₀_pos] : g.R₀ / 2 ≠ 0)] at hcl
    exact hcl (by rw [Metric.mem_closedBall, dist_zero_right]; exact hxc)
  have h9 := habs.abs9_dtot
  rw [hKc.1] at h9
  exact ⟨hd, hflat, h9, hxc⟩

/-- The designed swirl is `GamBar` plus the translated layers, and the background swirl of each node
is `GamBar` plus the older layers read from the node. -/
private theorem readout_two_points_ring_decomp_aux (T : Tower.TowerData g κc Pr)
    (hsf : SolutionConstruction.StaircaseFacts T.pl)
    (k : ℕ) (τ : ℝ) (hτ : τ ∈ Ico (T.pl.t k) (T.pl.t (k + 1))) :
    (∀ y, Designed.Gam T τ y = T.GamBar y + ∑ m ∈ Finset.range (k + 2), T.pl.θL m τ (y - T.xc τ)) ∧
    (∀ m ≤ k + 1, ∀ t' : ℝ, τ ≤ t' → ∀ x,
      (T.nbg m t').Th τ x = T.GamBar (T.xc τ + (T.nodeRel m τ + x)) + ∑ i ∈ Finset.range m,
        T.pl.θL i τ (T.nodeRel m τ + x)) := by
  classical
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have hins : ∀ m, m < k + 2 → T.pl.tIn m ≤ τ :=
    fun m hm ↦ le_trans (hmono (show m - 1 ≤ k by omega)) hτ.1
  have hnot : ∀ m, k + 2 ≤ m → ¬ T.pl.tIn m ≤ τ := fun m hm ↦
    not_le.2 (lt_of_lt_of_le hτ.2 (hmono (show k + 1 ≤ m - 1 by omega)))
  constructor
  · intro y
    unfold Designed.Gam
    congr 1
    rw [tsum_eq_sum (s := Finset.range (k + 2)) (fun m hm ↦ ?_)]
    · exact Finset.sum_congr rfl fun m hm ↦ by
        unfold Designed.GamL; rw [ite_eq_left (hins m (Finset.mem_range.1 hm))]
    · unfold Designed.GamL; rw [ite_eq_right (hnot m (by have := Finset.mem_range.not.1 hm; omega))]
  · intro m hm t' ht' x
    have hmτ : T.pl.tIn m ≤ τ := hins m (by omega)
    simp only [Tower.TowerData.nbg, min_eq_left ht', max_eq_left hmτ]
    rfl

/-- The gradient of the designed swirl near the newest node splits into the background part and the
newest layer. -/
private theorem readout_two_points_ring_grad_aux (T : Tower.TowerData g κc Pr)
    (hsf : SolutionConstruction.StaircaseFacts T.pl)
    (k : ℕ) (τ : ℝ) (hτ : τ ∈ Ico (T.pl.t k) (T.pl.t (k + 1)))
    (hTh : ContDiffOn ℝ ∞ ((T.nbg (k + 1) (T.pl.t (k + 1))).Th τ) (Metric.ball (0 : R2) 2))
    (hL : ContDiff ℝ ∞ (fun y ↦ T.pl.θL (k + 1) τ (T.nodeRel (k + 1) τ + y))) (x : R2)
    (hx : ‖x‖ < 2) (i : Fin 2) :
    pd i (Designed.Gam T τ) (T.node (k + 1) τ + x) =
      pd i ((T.nbg (k + 1) (T.pl.t (k + 1))).Th τ) x +
        pd i (fun y ↦ T.pl.θL (k + 1) τ (T.nodeRel (k + 1) τ + (x + y))) 0 := by
  obtain ⟨hGam_eq, hTh_eq⟩ := readout_two_points_ring_decomp_aux T hsf k τ hτ
  set F : R2 → ℝ := fun z ↦ (T.nbg (k + 1) (T.pl.t (k + 1))).Th τ z +
      T.pl.θL (k + 1) τ (T.nodeRel (k + 1) τ + z)
    with hF
  have hGF : Designed.Gam T τ = fun y ↦ F (y + (-T.node (k + 1) τ)) := by
    funext y
    rw [hGam_eq y, hF]
    simp only
    rw [hTh_eq (k + 1) le_rfl _ hτ.2.le, Finset.sum_range_succ]
    unfold Tower.TowerData.nodeRel
    have e1 : T.xc τ + (T.node (k + 1) τ - T.xc τ + (y + -T.node (k + 1) τ)) = y := by abel
    have e2 : T.node (k + 1) τ - T.xc τ + (y + -T.node (k + 1) τ) = y - T.xc τ := by abel
    rw [e1, e2]
    ring
  have hxb : x ∈ Metric.ball (0 : R2) 2 := mem_ball_zero_iff.2 hx
  have hdT : DifferentiableAt ℝ ((T.nbg (k + 1) (T.pl.t (k + 1))).Th τ) x :=
    ((hTh.differentiableOn (by simp)) x hxb).differentiableAt (Metric.isOpen_ball.mem_nhds hxb)
  have hdL : DifferentiableAt ℝ (fun y ↦ T.pl.θL (k + 1) τ (T.nodeRel (k + 1) τ + y)) x :=
    (hL.differentiable (by simp)).differentiableAt
  have key : fderiv ℝ (fun y ↦ T.pl.θL (k + 1) τ (T.nodeRel (k + 1) τ + (x + y))) 0 =
      fderiv ℝ (T.pl.θL (k + 1) τ) (T.nodeRel (k + 1) τ + x) := by
    rw [show (fun y ↦ T.pl.θL (k + 1) τ (T.nodeRel (k + 1) τ + (x + y))) =
        (fun y ↦ T.pl.θL (k + 1) τ ((T.nodeRel (k + 1) τ + x) + y)) from funext fun y ↦ by
          rw [add_assoc],
      fderiv_comp_add_left, add_zero]
  unfold pd
  rw [hGF, fderiv_comp_add_right, show T.node (k + 1) τ + x + -T.node (k + 1) τ = x by abel, hF,
    fderiv_fun_add hdT hdL, fderiv_comp_add_left, key]
  rfl

/-- At the centre the gradient of the background swirl of the newest node is the sum of the older
layer gradients. -/
private theorem readout_two_points_ring_parkedTh_aux (T : Tower.TowerData g κc Pr)
    (hsf : SolutionConstruction.StaircaseFacts T.pl)
    (k : ℕ) (τ : ℝ) (hτ : τ ∈ Ico (T.pl.t k) (T.pl.t (k + 1)))
    (hG : ContDiff ℝ ∞ T.GamBar) (hflat : fderiv ℝ T.GamBar (T.xc τ) = 0)
    (hdiff : ∀ i ≤ k, DifferentiableAt ℝ (T.pl.θL i τ) 0) (i : Fin 2) :
    pd i ((T.nbg (k + 1) (T.pl.t (k + 1))).Th τ) (-T.nodeRel (k + 1) τ) =
      ∑ m ∈ Finset.range (k + 1), pd i (T.pl.θL m τ) 0 := by
  obtain ⟨-, hTh_eq⟩ := readout_two_points_ring_decomp_aux T hsf k τ hτ
  set F : R2 → ℝ := fun w ↦ T.GamBar (T.xc τ + w) + ∑ m ∈ Finset.range (k + 1),
      T.pl.θL m τ w with hF
  have hThF : (T.nbg (k + 1) (T.pl.t (k + 1))).Th τ = fun z ↦ F (T.nodeRel (k + 1) τ + z) := by
    grind
  have hdG : DifferentiableAt ℝ (fun w ↦ T.GamBar (T.xc τ + w)) 0 :=
    ((hG.comp (contDiff_const.add contDiff_id)).differentiable (by simp)).differentiableAt
  have hdS : ∀ m ∈ Finset.range (k + 1), DifferentiableAt ℝ (T.pl.θL m τ) 0 := fun m hm ↦
    hdiff m (by have := Finset.mem_range.1 hm; omega)
  unfold pd
  rw [hThF, fderiv_comp_add_left, add_neg_cancel, hF,
    fderiv_fun_add hdG (DifferentiableAt.fun_sum fun m hm ↦ hdS m hm), fderiv_comp_add_left,
      add_zero, hflat,
    zero_add, fderiv_fun_sum hdS, FunLike.coe_sum, Finset.sum_apply]

/-- The error terms of the growing layer are at most `10⁻⁵ A1 + 3.1·10⁻⁴ Ak`. -/
private theorem readout_two_points_ring_E_aux (NStar Cr Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)
    (hNsh : ∀ β : ℝ, 0 < β → NthrShRing g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (k : ℕ)
    (G A1 Ak : ℝ) (hG0 : 0 ≤ G)
    (hGle : G ≤ A1 + 21 * (T.pl.P (k + 1)).gauge (Cr (T.pl.P (k + 1)).β))
    (hA1 : 0 ≤ A1) (hAk : 0 ≤ Ak)
    (hAkP : 0.69 ≤ Ak * (T.pl.P (k + 1)).gauge (Cr (T.pl.P (k + 1)).β)) :
    let p := T.pl.P (k + 1)
    let Csh := Tower.CshRingOf g K hK Pr p.β (Cr p.β) χ₀ hχ
    Csh * Real.log p.N ^ Csh * p.N ^ (-p.β) * G ≤ 1e-5 * A1 + 3.1e-4 * Ak ∧
    Csh * Real.log p.N ^ Csh * p.N ^ (-(2 * p.β)) * G ≤ 1e-5 * A1 + 3.1e-4 * Ak := by
  intro p Csh
  have hk1 : 1 ≤ k + 1 := by omega
  obtain ⟨hlog, hN1, hN, _⟩ :=
    readout_two_points_ring_logN_aux NStar Cr Cg Kexp hNdom hCg T hT (k + 1) hk1
  have hβ := p.β_pos
  have hNpos : 0 < p.N := p.N_pos
  have hthr := hT.thresholds (k + 1) hk1
  rw [hN] at hthr
  have hsh := nthrShRing_spec g K hK Pr Cr χ₀ hχ p.β hβ p.N ((hNsh _ hβ).trans hthr)
  set P := p.gauge (Cr p.β) with hPdef
  have hgp : Tower.gaugeP (Cr p.β) p.N = P := rfl
  rw [hgp] at hsh
  have hP1 : 1 ≤ P := by rw [← hgp]; exact Real.one_le_rpow (by linarith) (hCr0 _ hβ).le
  have hPpos : 0 < P := by linarith
  set X := Csh * Real.log p.N ^ Csh * p.N ^ (-p.β) with hX
  have hNβ : 0 < p.N ^ p.β := Real.rpow_pos_of_pos hNpos _
  have hXP : X * P ^ 2 ≤ 1e-5 := by
    have h1 : X * P ^ 2 = (Csh * Real.log p.N ^ Csh * P ^ 2) * p.N ^ (-p.β) := by rw [hX]; ring
    rw [h1, Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_iff₀ hNβ]
    exact hsh
  have hsplit : p.N ^ (-(2 * p.β)) = p.N ^ (-p.β) * p.N ^ (-p.β) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have hNβle : p.N ^ (-p.β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hNβ0 : 0 ≤ p.N ^ (-p.β) := Real.rpow_nonneg hNpos.le _
  have hX2 : Csh * Real.log p.N ^ Csh * p.N ^ (-(2 * p.β)) * G = X * (p.N ^ (-p.β) * G) := by grind
  have hmain : ∀ G' : ℝ, 0 ≤ G' → G' ≤ G → X * G' ≤ 1e-5 * A1 + 3.1e-4 * Ak := by
    intro G' hG'0 hG'le
    rcases le_or_gt X 0 with hXle | hXpos
    · have : X * G' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hXle hG'0
      have : 0 ≤ 1e-5 * A1 := by positivity
      have : 0 ≤ 3.1e-4 * Ak := by positivity
      linarith
    · have h1 : X * G' ≤ X * (A1 + 21 * P) := mul_le_mul_of_nonneg_left (hG'le.trans hGle) hXpos.le
      have hP2 : 1 ≤ P ^ 2 := by nlinarith [hP1]
      have h2 : X ≤ 1e-5 := by
        have := mul_le_mul_of_nonneg_left hP2 hXpos.le
        rw [mul_one] at this
        linarith
      have h3 : X * P ≤ 1e-5 / P := by
        rw [le_div_iff₀ hPpos, show X * P * P = X * P ^ 2 by ring]; exact hXP
      have h4 : 1e-5 / P ≤ 1e-5 / 0.69 * Ak := by
        rw [div_le_iff₀ hPpos, show 1e-5 / 0.69 * Ak * P = 1e-5 / 0.69 * (Ak * P) by ring]
        linarith
      have h5 : X * A1 ≤ 1e-5 * A1 := mul_le_mul_of_nonneg_right h2 hA1
      linarith
  refine ⟨hmain G hG0 le_rfl, ?_⟩
  rw [hX2]
  exact hmain _ (mul_nonneg hNβ0 hG0) (by nlinarith)

/-- The older layers are differentiable at the centre and their summed gradient has length at least
`0.9999 Agrad k`. -/
private theorem readout_two_points_ring_parked_aux (NStar Cr Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (hsf : SolutionConstruction.StaircaseFacts T.pl)
    (k : ℕ) (τ : ℝ) (hτT : τ ∈ Ico 0 T.pl.Tstar) (hτ : τ ∈ Ico (T.pl.t k) (T.pl.t (k + 1))) :
    (∀ i ≤ k, DifferentiableAt ℝ (T.pl.θL i τ) 0) ∧
    0.9999 * T.pl.Agrad k τ ≤
      ‖∑ i ∈ Finset.range (k + 1),
        ((pd 0 (T.pl.θL i τ) 0) • (e 0 : R2) + (pd 1 (T.pl.θL i τ) 0) • e 1)‖ := by
  obtain ⟨Cε, habs10, hjet⟩ := hT.jets
  have habs := habs10 (k + 1) (by omega)
  obtain ⟨-, hN1, -, -⟩ := readout_two_points_ring_logN_aux NStar Cr Cg Kexp hNdom hCg T hT 1 le_rfl
  have heps := readout_two_points_ring_eps_aux T Cε k habs hN1
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have hJ : ∀ i ≤ k, Tower.SiteJetBoundsRing T (T.epsJRing Cε) i τ := fun i hi ↦
    hjet i τ ((hmono hi).trans hτ.1) hτT.2
  refine ⟨fun i hi ↦ (hJ i hi).diffθ, ?_⟩
  have hA0 : ∀ i, 0 ≤ T.pl.Agrad i τ := fun i ↦ by unfold Tower.TowerData.Agrad; positivity
  have herr : ∀ i ∈ Finset.range (k + 1),
      ‖((pd 0 (T.pl.θL i τ) 0) • (e 0 : R2) + (pd 1 (T.pl.θL i τ) 0) • e 1) -
        T.pl.Theta i τ • T.pl.xi i τ‖ ≤
        1e-8 * T.pl.Agrad i τ := by
    intro i hi
    have hi' : i ≤ k := by have := Finset.mem_range.1 hi; omega
    exact (hJ i hi').theta.trans (mul_le_mul_of_nonneg_right (heps i (by omega)) (hA0 i))
  have hold := readout_two_points_ring_older_aux NStar Cr Cg T hT hsf k τ ⟨hτ.1, hτ.2.le⟩
  have hnormc : ∀ i, ‖T.pl.Theta i τ • T.pl.xi i τ‖ = T.pl.Agrad i τ := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs]; rfl
  set a : ℕ → R2 := fun i ↦ (pd 0 (T.pl.θL i τ) 0) • (e 0 : R2) + (pd 1 (T.pl.θL i τ) 0) • e 1
  set c : ℕ → R2 := fun i ↦ T.pl.Theta i τ • T.pl.xi i τ
  have h1 : ‖∑ i ∈ Finset.range (k + 1), (a i - c i)‖ ≤ 1e-8 * ∑ i ∈ Finset.range (k + 1),
      T.pl.Agrad i τ := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum herr)
  have h2 : T.pl.Agrad k τ - ∑ i ∈ Finset.range k, T.pl.Agrad i τ ≤ ‖∑ i ∈
      Finset.range (k + 1), c i‖ := by
    rw [Finset.sum_range_succ]
    have hk : ‖c k‖ = T.pl.Agrad k τ := hnormc k
    have hs : ‖∑ i ∈ Finset.range k, c i‖ ≤ ∑ i ∈ Finset.range k, T.pl.Agrad i τ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hnormc i).le)
    have h' := norm_sub_le (∑ i ∈ Finset.range k, c i + c k) (∑ i ∈ Finset.range k, c i)
    rw [add_sub_cancel_left] at h'
    linarith
  have hsumk : ∑ i ∈ Finset.range (k + 1), T.pl.Agrad i τ = (∑ i ∈ Finset.range k, T.pl.Agrad i τ) +
      T.pl.Agrad k τ :=
    Finset.sum_range_succ _ _
  have hdiff : ∑ i ∈ Finset.range (k + 1), a i =
      ∑ i ∈ Finset.range (k + 1), c i + ∑ i ∈ Finset.range (k + 1), (a i - c i) := by norm_num
  have h3 : ‖∑ i ∈ Finset.range (k + 1), c i‖ - ‖∑ i ∈ Finset.range (k + 1), (a i - c i)‖ ≤
      ‖∑ i ∈ Finset.range (k + 1), a i‖ := by
    rw [hdiff]
    have h' := norm_sub_le (∑ i ∈ Finset.range (k + 1),
        c i + ∑ i ∈ Finset.range (k + 1), (a i - c i))
      (∑ i ∈ Finset.range (k + 1), (a i - c i))
    rw [add_sub_cancel_right] at h'
    linarith
  have hS0 : 0 ≤ ∑ i ∈ Finset.range k, T.pl.Agrad i τ := Finset.sum_nonneg fun i _ ↦ hA0 i
  nlinarith [h1, h2, h3, hold, hA0 k, hsumk]

/-- Coordinates of the vector `(∂₀ f, ∂₁ f)`. -/
private theorem readout_two_points_ring_comp_aux (f : R2 → ℝ) (y : R2) :
    ((pd 0 f y) • (e 0 : R2) + (pd 1 f y) • e 1) 0 = pd 0 f y ∧
    ((pd 0 f y) • (e 0 : R2) + (pd 1 f y) • e 1) 1 = pd 1 f y := by
  constructor <;> simp [e]

/-- For two vectors either `a + b` or `a - b` is at least as long as both. -/
theorem readout_two_points_ring_par_aux (a b : R2) :
    (‖a‖ ≤ ‖a + b‖ ∧ ‖b‖ ≤ ‖a + b‖) ∨ (‖a‖ ≤ ‖a - b‖ ∧ ‖b‖ ≤ ‖a - b‖) := by
  have hpar := parallelogram_law_with_norm ℝ a b
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have hp := norm_nonneg (a + b)
  have hm := norm_nonneg (a - b)
  rcases le_or_gt ‖a - b‖ ‖a + b‖ with h | h
  · left
    have h2 : ‖a‖ * ‖a‖ + ‖b‖ * ‖b‖ ≤ ‖a + b‖ * ‖a + b‖ := by nlinarith
    constructor <;> nlinarith
  · right
    constructor <;> nlinarith

/-- Two-point readout: on stage `k` the swirl gradient has length at least `0.98 Agrad k` at the
newest node or at the node shifted by `xHalf`, both points in the torus. -/
theorem readout_two_points_ring (NStar Cr Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNsh : ∀ β : ℝ, 0 < β → NthrShRing g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (τ : ℝ) (hτT : τ ∈ Ico 0 T.pl.Tstar) (hτ : τ ∈ Ico (T.pl.t k) (T.pl.t (k + 1))) :
    Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k ≤ T.pl.Agrad k τ ∧
    T.node (k + 1) τ + xHalf T k τ ∈ g.torus ∧ T.node (k + 1) τ ∈ g.torus ∧
    (0.98 * T.pl.Agrad k τ ≤ Real.sqrt (pd 0 (Designed.Gam T τ) (T.node (k + 1) τ) ^ 2 +
      pd 1 (Designed.Gam T τ) (T.node (k + 1) τ) ^ 2) ∨
      (0.98 * T.pl.Agrad k τ ≤ Real.sqrt (pd 0 (Designed.Gam T τ) (T.node (k + 1) τ + xHalf T k τ) ^
        2 + pd 1 (Designed.Gam T τ) (T.node (k + 1) τ + xHalf T k τ) ^ 2) ∧
        0.98 * T.pl.Agrad k τ ≤
          g.rc T.xc τ / g.rad (T.node (k + 1) τ + xHalf T k τ) *
            Real.sqrt (pd 0 (Designed.Gam T τ) (T.node (k + 1) τ + xHalf T k τ) ^ 2 +
              pd 1 (Designed.Gam T τ) (T.node (k + 1) τ + xHalf T k τ) ^ 2))) := by
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  have hpde : ∀ m s, (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T Cr m s →
      T.StagePDEAtRing Cr m s :=
    fun m s h ↦ h
  have hsz : ∀ m s, (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T Cr m s →
      T.StageSizesAtRing K hK χ₀ hχ Cr m s := fun m s h ↦ h
  obtain ⟨_, _, hxt45, hnodeR, htor1, htor0, _⟩ :=
    readout_two_points_ring_torus_aux NStar Cr Cg Kexp hNdom thr4 Kc hKc hNring hCg K T hT
      hpde hsf k τ hτ
  refine ⟨readout_two_points_ring_hold_aux NStar Cr Cg T hT hsf k τ hτ, htor1, htor0, ?_⟩
  have hk1 : 1 ≤ k + 1 := by omega
  obtain ⟨hlog, _, _, h80⟩ :=
    readout_two_points_ring_logN_aux NStar Cr Cg Kexp hNdom hCg T hT (k + 1) hk1
  have hNpos : 0 < (T.pl.P (k + 1)).N := Real.exp_pos _
  obtain ⟨_, _, -, -, -, hAkP⟩ :=
    readout_two_points_ring_AkP_aux NStar Cr Cg K T hT hpde hsf k τ hτ
  have hAg0' : 0 ≤ T.pl.Agrad k τ := by unfold Tower.TowerData.Agrad; positivity
  have hPrg : (T.pl.P (k + 1)).gauge (Cr (T.pl.P (k + 1)).β) ≤
      (T.pl.P (k + 1)).gauge (Cg (T.pl.P (k + 1)).β) := by
    change Real.log (T.pl.P (k + 1)).N ^ Cr (T.pl.P (k + 1)).β ≤
        Real.log (T.pl.P (k + 1)).N ^ Cg (T.pl.P (k + 1)).β
    exact Real.rpow_le_rpow_of_exponent_le (by linarith)
        (hCrle _ (T.pl.P (k + 1)).β_pos (T.pl.P (k + 1)).β_le)
  have hAkPg : 0.69 ≤ T.pl.Agrad k τ * (T.pl.P (k + 1)).gauge (Cg (T.pl.P (k + 1)).β) :=
    hAkP.trans (mul_le_mul_of_nonneg_left hPrg hAg0')
  obtain ⟨hThs, hshift⟩ :=
    readout_two_points_ring_shift_aux NStar Cr Cg Kexp hNdom hCg hCrle K T hT hpde hsf k τ hτ
      (T.pl.Agrad k τ) hAkPg
  obtain ⟨hLs, hg0, hg1, hbn, hG0, hGle⟩ :=
    readout_two_points_ring_grow_aux NStar Cr Cg Kexp hNdom hCg K hK χ₀ hχ T hT hpde hsz hsf k τ hτ
  obtain ⟨hdR, hflat, h9, hxc⟩ :=
    readout_two_points_ring_node_aux NStar Cr Cg Kexp hNdom thr4 Kc hKc hNring hCg T
      hT hsf k τ hτT hτ
  obtain ⟨hdiff, hpark⟩ := readout_two_points_ring_parked_aux NStar Cr Cg Kexp hNdom hCg T
      hT hsf k τ hτT hτ
  have hAg0 : 0 ≤ T.pl.Agrad k τ := by unfold Tower.TowerData.Agrad; positivity
  have hA10 : 0 ≤ T.pl.Agrad (k + 1) τ := by unfold Tower.TowerData.Agrad; positivity
  obtain ⟨hE1, hE2⟩ := readout_two_points_ring_E_aux NStar Cr Cg Kexp hNdom K hK χ₀ hχ hNsh hCg
      hCr0 T hT k _ _ _
    hG0 hGle hA10 hAg0 hAkP
  have hGsm := (thresholdsR_of_tower_aux_gamBar T Cg hT.base).1
  set Ak := T.pl.Agrad k τ with hAk
  set A1 := T.pl.Agrad (k + 1) τ with hA1
  set Th : R2 → ℝ := (T.nbg (k + 1) (T.pl.t (k + 1))).Th τ with hTh
  set Tv : R2 → R2 := fun z ↦ (pd 0 Th z) • (e 0 : R2) + (pd 1 Th z) • e 1 with hTv
  set a : R2 := ∑ i ∈ Finset.range (k + 1),
      ((pd 0 (T.pl.θL i τ) 0) • (e 0 : R2) + (pd 1 (T.pl.θL i τ) 0) • e 1)
    with ha
  set bv : R2 := (T.pl.ramp (k + 1) τ * (T.pl.P (k + 1)).thetaSeed * T.pl.growth (k + 1) τ) •
      T.pl.xi (k + 1) τ
    with hbv
  set g0 : R2 := Layer.siteGrad (fun y ↦ T.pl.θL (k + 1) τ (T.nodeRel (k + 1) τ + y)) with hg0d
  set g1 : R2 := Layer.siteGrad (fun y ↦
      T.pl.θL (k + 1) τ (T.nodeRel (k + 1) τ + (xHalf T k τ + y))) with hg1d
  set y0 : R2 := T.node (k + 1) τ with hy0
  set y1 : R2 := T.node (k + 1) τ + xHalf T k τ with hy1
  set V0 : R2 := (pd 0 (Designed.Gam T τ) y0) • (e 0 : R2) +
      (pd 1 (Designed.Gam T τ) y0) • e 1 with hV0d
  set V1 : R2 := (pd 0 (Designed.Gam T τ) y1) • (e 0 : R2) +
      (pd 1 (Designed.Gam T τ) y1) • e 1 with hV1d
  have hsplit : ∀ x : R2, ‖x‖ < 2 → (pd 0 (Designed.Gam T τ) (T.node (k + 1) τ + x)) • (e 0 : R2) +
      (pd 1 (Designed.Gam T τ) (T.node (k + 1) τ + x)) • e 1 =
      Tv x + Layer.siteGrad (fun y ↦ T.pl.θL (k + 1) τ (T.nodeRel (k + 1) τ + (x + y))) := by
    intro x hx
    have h := fun i ↦ readout_two_points_ring_grad_aux T hsf k τ hτ hThs hLs x hx i
    rw [h 0, h 1]
    simp only [hTv, Layer.siteGrad, add_smul]
    abel
  have hN1000 : (1000 : ℝ) ≤ (T.pl.P (k + 1)).N := by
    have := Real.add_one_le_exp (Real.log (T.pl.P (k + 1)).N)
    rw [Real.exp_log hNpos] at this; linarith
  have hxt2 : ‖xHalf T k τ‖ < 2 := by
    have : (T.pl.P (k + 1)).N⁻¹ ≤ 1 / 1000 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hNpos (by norm_num)]; linarith
    linarith
  have hV0 : V0 = Tv 0 + g0 := by
    have h := hsplit 0 (by rw [norm_zero]; norm_num)
    rw [add_zero] at h
    rw [hV0d, hy0, h, hg0d]
    congr 2; funext y; rw [zero_add]
  have hV1 : V1 = Tv (xHalf T k τ) + g1 := by rw [hV1d, hy1, hsplit _ hxt2, hg1d]
  have hTa : Tv (-T.nodeRel (k + 1) τ) = a := by
    have h := fun i ↦ readout_two_points_ring_parkedTh_aux T hsf k τ hτ hGsm hflat hdiff i
    rw [hTv]
    simp only
    rw [h 0, h 1, ha, Finset.sum_add_distrib, Finset.sum_smul, Finset.sum_smul]
  have hTvdiff : ∀ z : R2, ‖z‖ ≤ 4.5 * (T.pl.P (k + 1)).N⁻¹ → ‖Tv z - Tv 0‖ ≤ 4e-4 * Ak := by
    intro z hz
    have h0 := hshift z hz 0
    have h1 := hshift z hz 1
    have heq : Tv z - Tv 0 = (pd 0 Th z - pd 0 Th 0) • (e 0 : R2) +
        (pd 1 Th z - pd 1 Th 0) • e 1 := by
      rw [hTv]; simp only; rw [sub_smul, sub_smul]; abel
    rw [heq]
    refine (norm_smul_e_add_smul_e_le _ _).trans ?_
    linarith
  have hs1 : ‖Tv (xHalf T k τ) - Tv 0‖ ≤ 4e-4 * Ak := hTvdiff _ hxt45
  have hs0 : ‖Tv 0 - a‖ ≤ 4e-4 * Ak := by
    rw [← hTa, ← norm_neg, neg_sub]
    exact hTvdiff _ (by rw [norm_neg]; exact hdR)
  have hbn' : ‖bv‖ = A1 := hbn
  have he0 : ‖g0 + bv‖ ≤ 1e-5 * A1 + 3.1e-4 * Ak := hg0.trans hE2
  have he1 : ‖g1 - bv‖ ≤ 1e-5 * A1 + 3.1e-4 * Ak := hg1.trans hE1
  have hV0low : ‖a - bv‖ - (1e-5 * A1 + 7.1e-4 * Ak) ≤ ‖V0‖ := by
    have heq : V0 = (a - bv) + ((Tv 0 - a) + (g0 + bv)) := by rw [hV0]; abel
    rw [heq]
    have h1 := norm_sub_le ((a - bv) + ((Tv 0 - a) + (g0 + bv))) ((Tv 0 - a) + (g0 + bv))
    rw [add_sub_cancel_right] at h1
    have h2 := norm_add_le (Tv 0 - a) (g0 + bv)
    linarith
  have hV1low : ‖a + bv‖ - (1e-5 * A1 + 1.11e-3 * Ak) ≤ ‖V1‖ := by
    have heq : V1 = (a + bv) + ((Tv (xHalf T k τ) - Tv 0) + (Tv 0 - a) + (g1 - bv)) := by
      rw [hV1]; abel
    rw [heq]
    have h1 := norm_sub_le ((a + bv) + ((Tv (xHalf T k τ) - Tv 0) + (Tv 0 - a) + (g1 - bv)))
      ((Tv (xHalf T k τ) - Tv 0) + (Tv 0 - a) + (g1 - bv))
    rw [add_sub_cancel_right] at h1
    have h2 := norm_add₃_le (a := Tv (xHalf T k τ) - Tv 0) (b := Tv 0 - a) (c := g1 - bv)
    linarith
  have hV0n : ‖V0‖ = Real.sqrt (pd 0 (Designed.Gam T τ) y0 ^ 2 +
      pd 1 (Designed.Gam T τ) y0 ^ 2) := by
    rw [ampGen_opNorm_norm2_aux, (readout_two_points_ring_comp_aux _ _).1,
        (readout_two_points_ring_comp_aux _ _).2]
  have hV1n : ‖V1‖ = Real.sqrt (pd 0 (Designed.Gam T τ) y1 ^ 2 +
      pd 1 (Designed.Gam T τ) y1 ^ 2) := by
    rw [ampGen_opNorm_norm2_aux, (readout_two_points_ring_comp_aux _ _).1,
        (readout_two_points_ring_comp_aux _ _).2]
  clear_value Ak A1 Th Tv a bv g0 g1 y0 y1 V0 V1
  have hr0 := g.r₀_pos
  have hR0le := g.R₀_le
  have hrN : 1000 ≤ g.r₀ * (T.pl.P (k + 1)).N := by
    have hP1 : 1 ≤ (T.pl.P (k + 1)).gauge (Cg (T.pl.P (k + 1)).β) :=
      Real.one_le_rpow (by linarith) (hCg _ (T.pl.P (k + 1)).β_pos).le
    have h2β : (12961 : ℝ) ≤ (T.pl.P (k + 1)).N ^ (2 * (T.pl.P (k + 1)).β) := by
      rw [Real.rpow_def_of_pos hNpos]
      have h160 : (160 : ℝ) ≤ Real.log (T.pl.P (k + 1)).N * (2 * (T.pl.P (k + 1)).β) := by linarith
      have hq := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤
          Real.log (T.pl.P (k + 1)).N * (2 * (T.pl.P (k + 1)).β) by linarith)
      have hx2 : (160 : ℝ) * 160 ≤
          (Real.log (T.pl.P (k + 1)).N * (2 * (T.pl.P (k + 1)).β)) ^ 2 := by
        rw [sq]; exact mul_le_mul h160 h160 (by norm_num) (by linarith)
      linarith
    have hsplit' : (T.pl.P (k + 1)).N ^ (-1 + 2 * (T.pl.P (k + 1)).β) =
        (T.pl.P (k + 1)).N⁻¹ * (T.pl.P (k + 1)).N ^ (2 * (T.pl.P (k + 1)).β) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hNpos]
    rw [hsplit'] at h9
    have h3 : (T.pl.P (k + 1)).N⁻¹ * 12961 ≤ g.r₀ := by
      have hNinv : 0 ≤ (T.pl.P (k + 1)).N⁻¹ := inv_nonneg.2 hNpos.le
      have h5 : 0 ≤ (T.pl.P (k + 1)).N⁻¹ * (T.pl.P (k + 1)).N ^ (2 * (T.pl.P (k + 1)).β) :=
        mul_nonneg hNinv (Real.rpow_nonneg hNpos.le _)
      have h4 : (T.pl.P (k + 1)).N⁻¹ * (T.pl.P (k + 1)).N ^ (2 * (T.pl.P (k + 1)).β) ≤ g.r₀ := by
        have := mul_le_mul_of_nonneg_left hP1 h5
        rw [mul_one] at this
        exact this.trans h9
      exact (mul_le_mul_of_nonneg_left h2β hNinv).trans h4
    have h6 := mul_le_mul_of_nonneg_left h3 hNpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul] at h6
    linarith
  have hrc_lo : 7 * g.r₀ / 8 ≤ g.rc T.xc τ := by
    have h1 : |T.xc τ 1| ≤ ‖T.xc τ‖ := abs_apply_le_norm (T.xc τ) 1
    have h2 := (abs_le.mp (h1.trans hxc)).1
    change 7 * g.r₀ / 8 ≤ g.r₀ + T.xc τ 1
    linarith
  have hrad_hi : g.rad y1 ≤ g.rc T.xc τ + 9 * (T.pl.P (k + 1)).N⁻¹ := by
    have hd : ‖y1 - T.xc τ‖ ≤ 9 * (T.pl.P (k + 1)).N⁻¹ := by
      have : y1 - T.xc τ = T.nodeRel (k + 1) τ + xHalf T k τ := by
        rw [hy1]; unfold Tower.TowerData.nodeRel; abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      linarith
    have h1 : |(y1 - T.xc τ) 1| ≤ ‖y1 - T.xc τ‖ := abs_apply_le_norm _ 1
    have h2 := (abs_le.mp (h1.trans hd)).2
    change g.r₀ + y1 1 ≤ g.r₀ + T.xc τ 1 + 9 * (T.pl.P (k + 1)).N⁻¹
    have : (y1 - T.xc τ) 1 = y1 1 - T.xc τ 1 := by simp
    linarith
  have hρ1 : 0 < g.rad y1 := by
    have h1 : |y1 1| ≤ ‖y1‖ := abs_apply_le_norm y1 1
    have hn : ‖y1‖ ≤ g.R₀ := by
      have := htor1
      rw [RingGeom.torus, Metric.mem_closedBall, dist_zero_right] at this
      exact this
    change 0 < g.r₀ + y1 1
    linarith [(abs_le.mp (h1.trans hn)).1]
  rcases readout_two_points_ring_par_aux a bv with ⟨hpa, hpb⟩ | ⟨hma, hmb⟩
  · right
    rw [hbn'] at hpb
    have hV1ge : 0.995 * Ak ≤ ‖V1‖ := by linarith [hV1low, hpa, hpb, hpark]
    have hV1ge' : 0.98 * Ak ≤ ‖V1‖ := by linarith
    refine ⟨by rw [← hV1n]; exact hV1ge', ?_⟩
    rw [← hV1n]
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ1]
    have hNinv : (T.pl.P (k + 1)).N⁻¹ * 1000 ≤ g.r₀ := by
      rw [inv_mul_le_iff₀ hNpos]; linarith [hrN]
    have hrcnn : 0 ≤ g.rc T.xc τ := by linarith
    have hrad' : g.rad y1 ≤ 1.0103 * g.rc T.xc τ := by linarith [hrad_hi, hrc_lo, hNinv]
    have h1 : 0.98 * Ak * g.rad y1 ≤ 0.98 * Ak * (1.0103 * g.rc T.xc τ) :=
      mul_le_mul_of_nonneg_left hrad' (by positivity)
    have h2 : g.rc T.xc τ * (0.995 * Ak) ≤ g.rc T.xc τ * ‖V1‖ :=
      mul_le_mul_of_nonneg_left hV1ge hrcnn
    have h3 : 0 ≤ Ak * g.rc T.xc τ := mul_nonneg hAg0 hrcnn
    calc 0.98 * Ak * g.rad y1 ≤ 0.98 * Ak * (1.0103 * g.rc T.xc τ) := h1
      _ = 0.990094 * (Ak * g.rc T.xc τ) := by ring
      _ ≤ 0.995 * (Ak * g.rc T.xc τ) := by linarith
      _ = g.rc T.xc τ * (0.995 * Ak) := by ring
      _ ≤ g.rc T.xc τ * ‖V1‖ := h2
  · left
    rw [hbn'] at hmb
    rw [← hV0n]
    linarith [hV0low, hma, hmb, hpark]

/-- On the torus the distance to the axis lies between `r₀/2` and `3r₀/2`. -/
private theorem readout_merid_final_rad_aux (g : RingGeom) (x : R2) (hx : x ∈ g.torus) :
    g.r₀ / 2 ≤ g.rad x ∧ g.rad x ≤ 3 * g.r₀ / 2 ∧ x ∈ g.halfPlane := by
  have h1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm x 1
  have hn : ‖x‖ ≤ g.R₀ := by
    have := hx
    rw [RingGeom.torus, Metric.mem_closedBall, dist_zero_right] at this
    exact this
  have hR := g.R₀_le
  have hr := g.r₀_pos
  obtain ⟨hlo, hhi⟩ := abs_le.mp (h1.trans hn)
  refine ⟨?_, ?_, ?_⟩
  · change g.r₀ / 2 ≤ g.r₀ + x 1
    linarith
  · change g.r₀ + x 1 ≤ 3 * g.r₀ / 2
    linarith
  · change -g.r₀ < x 1
    linarith

/-- `a / (2r₀) ≤ 0.98 G / ρ` when `G ≥ (1 - 10⁻⁶) a` and `ρ ≤ r₀ (1 + 10⁻⁷)`. -/
private theorem readout_merid_final_num_aux (a G ρ r₀ : ℝ) (hr : 0 < r₀) (ha : 0 ≤ a)
    (hG : (1 - 1e-6) * a ≤ G)
    (hρ : 0 < ρ) (hρ' : ρ ≤ r₀ * (1 + 1e-7)) : a / (2 * r₀) ≤ 0.98 * G / ρ := by
  rw [div_le_div_iff₀ (by positivity) hρ]
  have h1 : a * ρ ≤ a * (r₀ * (1 + 1e-7)) := mul_le_mul_of_nonneg_left hρ' ha
  nlinarith

/-- `√((∂₀ f)² + (∂₁ f)²) ≤ |Df|`. -/
private theorem readout_merid_final_grad_aux (f : R2 → ℝ) (y : R2) :
    Real.sqrt (pd 0 f y ^ 2 + pd 1 f y ^ 2) ≤ ‖fderiv ℝ f y‖ := by
  have h := SolutionConstruction.designed_theta_fin_aux_opnorm (fderiv ℝ f y)
  rw [ampGen_opNorm_norm2_aux] at h
  have h0 : ((fderiv ℝ f y (e 0)) • (e 0 : R2) + (fderiv ℝ f y (e 1)) • e 1) 0 = pd 0 f y := by
    unfold pd; simp [e]
  have h1 : ((fderiv ℝ f y (e 0)) • (e 0 : R2) + (fderiv ℝ f y (e 1)) • e 1) 1 = pd 1 f y := by
    unfold pd; simp [e]
  rw [h0, h1] at h
  exact h

/-- The meridional readout: on stage `k` the staircase amplitude `A k / (2r₀)` is at most the larger
of the swirl gradients over `r` at the two readout points, and `|DΓ| ≥ A k / 2` somewhere in the
half-plane. -/
theorem readout_merid_final (NStar Cr Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNsh : ∀ β : ℝ, 0 < β → NthrShRing g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (h : SolutionConstruction.StaircaseFacts T.pl) :
    ∀ τ ∈ Ico 0 T.pl.Tstar, ∀ k : ℕ, τ ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) →
      (SolutionConstruction.staircaseOf T.pl h).stage τ = k ∧
      (SolutionConstruction.staircaseOf T.pl h).A k / (2 * g.r₀) ≤
        max (Real.sqrt (pd 0 (Designed.Gam T τ) (T.node (k + 1) τ) ^ 2 +
          pd 1 (Designed.Gam T τ) (T.node (k + 1) τ) ^ 2) / g.rad (T.node (k + 1) τ))
          (Real.sqrt (pd 0 (Designed.Gam T τ) (T.node (k + 1) τ + xHalf T k τ) ^ 2 +
            pd 1 (Designed.Gam T τ) (T.node (k + 1) τ + xHalf T k τ) ^ 2) /
            g.rad (T.node (k + 1) τ + xHalf T k τ)) ∧
      (∃ x ∈ g.halfPlane, (SolutionConstruction.staircaseOf T.pl h).A k / 2 ≤
        ‖fderiv ℝ (Designed.Gam T τ) x‖) := by
  intro τ hτ k hτk
  have hr0 := g.r₀_pos
  obtain ⟨hhold, htor1, htor0, halt⟩ :=
    readout_two_points_ring NStar Cr Cg Kexp hNdom K hK χ₀ hχ η hNsh thr4 Kc hKc hNring hCg hCr0
        hCrle T hT k τ hτ hτk
  obtain ⟨-, hnode⟩ := node_near_ring NStar Cr Cg thr4 Kc hKc hNring hCg T hT
  obtain ⟨-, -, hrc, hrcpos⟩ := hnode τ hτ
  have hst : (SolutionConstruction.staircaseOf T.pl h).stage τ = k :=
    SolutionConstruction.stage_eq T.pl h k τ hτk
  have hA : (SolutionConstruction.staircaseOf T.pl h).A k = T.pl.Aflat k := rfl
  have hApos : 0 < T.pl.Aflat k := h.A_pos k
  have hexp : (1 - 1e-6 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by cega
  have hG : (1 - 1e-6) * T.pl.Aflat k ≤ T.pl.Agrad k τ :=
    (mul_le_mul_of_nonneg_right hexp hApos.le).trans hhold
  obtain ⟨hrad0, hrad0', hhp0⟩ := readout_merid_final_rad_aux g _ htor0
  obtain ⟨_, _, hhp1⟩ := readout_merid_final_rad_aux g _ htor1
  have hρ0 : 0 < g.rad (T.node (k + 1) τ) := by linarith
  set S₀ := Real.sqrt (pd 0 (Designed.Gam T τ) (T.node (k + 1) τ) ^ 2 +
      pd 1 (Designed.Gam T τ) (T.node (k + 1) τ) ^ 2)
  set S₁ := Real.sqrt (pd 0 (Designed.Gam T τ) (T.node (k + 1) τ + xHalf T k τ) ^ 2 +
      pd 1 (Designed.Gam T τ) (T.node (k + 1) τ + xHalf T k τ) ^ 2)
  have hS₀nn : 0 ≤ S₀ := Real.sqrt_nonneg _
  have hS₀le : S₀ ≤ ‖fderiv ℝ (Designed.Gam T τ) (T.node (k + 1) τ)‖ :=
    readout_merid_final_grad_aux _ _
  have hS₁le : S₁ ≤ ‖fderiv ℝ (Designed.Gam T τ) (T.node (k + 1) τ + xHalf T k τ)‖ :=
    readout_merid_final_grad_aux _ _
  refine ⟨hst, ?_, ?_⟩
  · rw [hA]
    rcases halt with h0 | ⟨-, h1⟩
    · apply le_max_of_le_left
      have key : T.pl.Aflat k ≤ 4 / 3 * S₀ := by nlinarith
      calc T.pl.Aflat k / (2 * g.r₀) ≤ (4 / 3 * S₀) / (2 * g.r₀) := div_le_div_of_nonneg_right key
            (by positivity)
        _ = S₀ / (3 * g.r₀ / 2) := by field_simp; ring
        _ ≤ S₀ / g.rad (T.node (k + 1) τ) := div_le_div_of_nonneg_left hS₀nn hρ0 hrad0'
    · apply le_max_of_le_right
      have h2 := readout_merid_final_num_aux _ _ _ _ hr0 hApos.le hG hrcpos hrc
      refine h2.trans ?_
      rw [div_le_iff₀ hrcpos]
      calc 0.98 * T.pl.Agrad k τ ≤ g.rc T.xc τ / g.rad (T.node (k + 1) τ + xHalf T k τ) * S₁ := h1
        _ = S₁ / g.rad (T.node (k + 1) τ + xHalf T k τ) * g.rc T.xc τ := by ring
  · rw [hA]
    rcases halt with h0 | ⟨h1, -⟩
    · exact ⟨_, hhp0, by linarith⟩
    · exact ⟨_, hhp1, by linarith⟩

/-- The control `ψ` is smooth on `[0, Tstar)`. -/
theorem steerRowsKin_ring_aux_psi (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
      ContDiffOn ℝ ∞ T.pl.ψ (Ico 0 T.pl.Tstar) := by
  intro t ht
  obtain ⟨n, -, htn⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
  have hS := ((hT.state (n + 1) (by omega)).1).S9_smooth t ⟨ht.1, htn.le⟩
  refine hS.mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨Iio (T.pl.t (n + 1)), isOpen_Iio, htn, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩

/-- The derivative of `ψ` equals its derivative within `[0, ∞)`. -/
private theorem steerRowsKin_ring_aux_psi_deriv (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    ∀ t ∈ Ico 0 T.pl.Tstar, deriv T.pl.ψ t = derivWithin T.pl.ψ (Ici 0) t := by
  intro t ht
  rcases ht.1.eq_or_lt with h0 | hpos
  · subst h0
    have hR := ((hT.state 1 le_rfl).1).S9_rest
    have ht1 : 0 < T.pl.t 1 := by
      have hSF := staircase_facts_ring NStar Cr Cg T hT
      have := hSF.t_strictMono (show 0 < 1 by omega); rwa [hSF.t_zero] at this
    have hset : (Ici (0 : ℝ) : Set ℝ) =ᶠ[𝓝 0] Icc 0 (T.pl.t 1) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds ht1) fun y hy ↦ by grind
    have hw : derivWithin T.pl.ψ (Ici 0) 0 = 0 := by
      rw [derivWithin_congr_set hset]; exact hR.2
    rw [hw]
    by_cases hd : DifferentiableAt ℝ T.pl.ψ 0
    · rw [← hd.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici), hw]
    · exact deriv_zero_of_not_differentiableAt hd
  · rw [derivWithin_of_mem_nhds (Ici_mem_nhds hpos)]

/-- The common setup of the steering rows: the cutoff, the steering time data, the vanishing of
`GamBar` near the axis, and a window past `t` on which the fields are the steering fields. -/
private theorem steerRows_ring_frame (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j J : ℕ) (hJ : J ≤ j + 1)
    (hctrl : ∀ i, 1 ≤ i → i ≤ J + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin i T.pl.ψ (Ici 0) t| ≤ PsiMax T (J + 1))
    (hxcRows : ∀ i, 1 ≤ i → i ≤ j + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin i T.xc (Ici 0) t‖ ≤ XMax T (j + 1))
    (t : ℝ) (ht : t ∈ Ico 0 T.pl.Tstar) :
    ReducedSystem.SteerCutoff η ∧
          ReducedSystem.SteerTimeDataKin g T.pl.ψ T.xc T.pl.Tstar J (PsiMax T (J + 1))
      (XMax T (j + 1)) ∧
      (∀ y : R2, g.rad y < g.r₀ / 4 → T.GamBar y = 0) ∧ ∃ τ₁, t < τ₁ ∧ ∀ τ ∈ Icc 0 τ₁,
        T.vSt τ = ReducedSystem.vSt g η T.xc T.pl.ψ τ ∧
          T.omSt τ = ReducedSystem.omSt g η T.xc T.pl.ψ τ := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hκ := hT.kpos
  obtain ⟨n, -, hnt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
  obtain ⟨_, hrun⟩ := hT.run (max n 1) (le_max_right _ _)
  obtain ⟨hcut, hst'⟩ : T.SteerAlongRun η (T.pl.t (max n 1 + 1)) := hrun.steering
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have hnear := node_near_ring NStar Cr Cg thr4 Kc hKc hNring hΘ.cg T hT
  have hψhalf : ∀ s ∈ Ico 0 T.pl.Tstar, |T.pl.ψ s| ≤ 1 / 2 := by
    intro s hs
    obtain ⟨m, -, hsm⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT s hs
    have hSt := hT.state (m + 1) (by omega)
    have h := (hSt.1).S9_sup s ⟨hs.1, hsm.le⟩
    have hsum :=
      fan_kit_ring_s_cyl_4_aux_psi0Sched_sum (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b)
        Cg T (m + 1) hSt (m + 1) (by omega)
    have h3 : ∑ j ∈ Finset.Icc 1 (m + 1),
        2 * (T.pl.steerSched j * T.pl.frakA (j - 1) ^ (-(1 / 3 : ℝ))) =
        2 * ∑ j ∈ Finset.Icc 1 (m + 1), T.pl.psi0Sched j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by simp [Tower.TowerData.psi0Sched]
    rw [h3] at h; linarith
  have hΨ1 : 1 ≤ PsiMax T (J + 1) := le_supUpTo (PsiBar T) (J + 1) 1
  refine ⟨hcut, ?_, ?_, T.pl.t (max n 1 + 1), hnt.trans_le (hSF.t_strictMono.monotone (by omega)),
    fun τ hτ ↦ ⟨(hst' τ hτ).1, (hst' τ hτ).2.1⟩⟩
  · exact { psi_smooth := steerRowsKin_ring_aux_psi NStar Cr Cg T hT
            xc_smooth := hΘ.xc
            psi_deriv := steerRowsKin_ring_aux_psi_deriv NStar Cr Cg T hT
            psi_small := hψhalf
            xc_near := fun s hs ↦ by have := (hnear.2 s hs).1; nlinarith [g.r₀_pos]
            Ψb_nonneg := by linarith
            Xb_nonneg := le_supUpTo (XBar T) (j + 1) 0
            psi_bound := fun s hs i hi1 hi ↦ hctrl i hi1 hi s hs
            xc_bound := fun s hs i hi1 hi ↦ hxcRows i hi1 (by omega) s hs }
  · intro y hy
    have hy1 : y 1 < -(3 * g.r₀ / 4) := by
      have : g.rad y = g.r₀ + y 1 := rfl
      linarith
    have hnorm : g.R₀ ≤ ‖y‖ := by
      have h1 := PiLp.norm_apply_le y 1
      rw [Real.norm_eq_abs] at h1
      have : 3 * g.r₀ / 4 ≤ |y 1| := by rw [abs_of_neg (by linarith [g.r₀_pos])]; linarith
      linarith [g.R₀_le, g.r₀_pos]
    rw [hT.base.GamBar_eq]
    change b.Gbar0 * b.η ‖y‖ = 0
    rw [b.η_zero _ hnorm, mul_zero]

/-- Time rows of the steering vorticity and velocity with the constants `EsteerKinR`. -/
theorem steerRowsKin_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ)
    (hctrl : ∀ i, 1 ≤ i → i ≤ j + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin i T.pl.ψ (Ici 0) t| ≤ PsiMax T (j + 1))
    (hxcRows : ∀ i, 1 ≤ i → i ≤ j + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin i T.xc (Ici 0) t‖ ≤ XMax T (j + 1)) :
    ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j T.omSt t) ≤
        ENNReal.ofReal (EsteerKinR g b η (PsiMax T) (XMax T) j k) ∧
      ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (EsteerKinR g b η (PsiMax T) (XMax T) j k) := by
  -- The background swirl is smooth and compactly supported, so its `C^k` norms are the constants
  -- `CgamR`.
  have hgam : ∀ k : ℕ, cnorm k T.GamBar ≤ ENNReal.ofReal (CgamR g b k) := fun k ↦ by
    have hsm := timeReg_layer_ampRows_ring_s_pot_12_aux_bg_gamBar_smooth b
    have hfin : cnorm k b.GamBar < ⊤ := by
      rw [cnorm_eq_cm24]
      exact Analysis.cnorm_lt_top (hsm.of_le (by exact_mod_cast le_top))
        (timeReg_bgTimeData_ring_s_tr_1_aux_gamBar_supp b)
    rw [hT.base.GamBar_eq]
    exact (cnorm_gamBar_eq g b k hfin).le
  intro k t ht
  obtain ⟨hcut, hdata, hGvan, τ₁, htn1, hident⟩ :=
    steerRows_ring_frame NStar Cr Cg K hK χ₀ hχ η T hT hΘ j j (Nat.le_succ j) hctrl hxcRows t ht
  obtain ⟨hGsm, -⟩ := thresholdsR_of_tower_aux_gamBar T Cg hT.base
  have hG0 : 0 ≤ CgamR g b (k + j + 2) := CgamR_nonneg g b _
  have hC := Classical.choose_spec (ReducedSystem.steer_timeRows_kin g η hcut j k)
  obtain ⟨_, hrows⟩ := hC
  have hrow := hrows T.pl.Tstar T.pl.ψ T.xc (PsiMax T (j + 1)) (XMax T (j + 1)) hdata T.GamBar
      (CgamR g b (k + j + 2))
    hGsm hG0 (hgam _) hGvan j le_rfl t ht
  have hCdef : CsteerKinR g η j k =
      Classical.choose (ReducedSystem.steer_timeRows_kin g η hcut j k) := by
    rw [CsteerKinR, dite_eq_left hcut]
  have hE : EsteerKinR g b η (PsiMax T) (XMax T) j k =
      Classical.choose (ReducedSystem.steer_timeRows_kin g η hcut j k) * PsiMax T (j + 1) *
        (1 + PsiMax T (j + 1)) *
        (1 + XMax T (j + 1)) ^ (j + 1) * (1 + CgamR g b (k + j + 2)) := by
    rw [EsteerKinR, hCdef]
  have hnhd : Icc 0 τ₁ ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.2 ⟨Iio τ₁, isOpen_Iio, htn1, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  have hmemt : t ∈ Icc 0 τ₁ := ⟨ht.1, htn1.le⟩
  have hv : ∀ i : Fin 2, SolutionConstruction.Designed.dtj j (fun τ y ↦ T.vSt τ y i) t =
      fun y ↦ iteratedDerivWithin j (fun τ ↦ (ReducedSystem.vSt g η T.xc T.pl.ψ τ y) i)
        (Ici 0) t := by
    intro i; funext y
    change iteratedDerivWithin j (fun τ ↦ T.vSt τ y i) (Ici 0) t = _
    apply Filter.EventuallyEq.iteratedDerivWithin_eq
    · exact Filter.eventually_of_mem hnhd fun τ hτ ↦ by simp only [(hident τ hτ).1]
    · rw [(hident t hmemt).1]
  have ho : SolutionConstruction.Designed.dtj j T.omSt t = fun y ↦
      iteratedDerivWithin j (fun τ ↦ ReducedSystem.omSt g η T.xc T.pl.ψ τ y) (Ici 0) t := by
    funext y
    change iteratedDerivWithin j (fun τ ↦ T.omSt τ y) (Ici 0) t = _
    apply Filter.EventuallyEq.iteratedDerivWithin_eq
    · exact Filter.eventually_of_mem hnhd fun τ hτ ↦ by simp only [(hident τ hτ).2]
    · rw [(hident t hmemt).2]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [ho, hE]; exact hrow.2
  · rw [hv i, hE]; exact hrow.1 i

/-- Time rows of the steering residuals `fSteerPhi` and `rSt` with the constants `EsteerR`. -/
theorem steerRowsRes_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ)
    (hctrl : ∀ i, 1 ≤ i → i ≤ j + 2 → ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin i T.pl.ψ (Ici 0) t| ≤ PsiMax T (j + 2))
    (hxcRows : ∀ i, 1 ≤ i → i ≤ j + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin i T.xc (Ici 0) t‖ ≤ XMax T (j + 1))
    (hgam : ∀ k : ℕ, cnorm k T.GamBar ≤ ENNReal.ofReal (CgamR g b k)) :
    ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j (Designed.fSteerPhi T) t) ≤
        ENNReal.ofReal (EsteerR g b η (PsiMax T) (XMax T) j k) ∧
      cnorm k (SolutionConstruction.Designed.dtj j (Designed.rSt T) t) ≤
        ENNReal.ofReal (EsteerR g b η (PsiMax T) (XMax T) j k) := by
  intro k t ht
  obtain ⟨hcut, hdata, hGvan, τ₁, htn1, hident⟩ :=
    steerRows_ring_frame NStar Cr Cg K hK χ₀ hχ η T hT hΘ j (j + 1) le_rfl hctrl hxcRows t ht
  obtain ⟨hGsm, -⟩ := thresholdsR_of_tower_aux_gamBar T Cg hT.base
  have hG0 : 0 ≤ CgamR g b (k + j + 2) := CgamR_nonneg g b _
  have hC := Classical.choose_spec (ReducedSystem.steer_timeRows_kinRes g η hcut j k)
  obtain ⟨hC0, hrows⟩ := hC
  have hrow := hrows T.pl.Tstar T.pl.ψ T.xc (PsiMax T (j + 2)) (XMax T (j + 1)) hdata T.GamBar
      (CgamR g b (k + j + 2))
    hGsm hG0 (hgam _) hGvan j le_rfl t ht
  have hCdef : CsteerR g η j k =
      Classical.choose (ReducedSystem.steer_timeRows_kinRes g η hcut j k) := by
    rw [CsteerR, dite_eq_left hcut]
  have hE : EsteerR g b η (PsiMax T) (XMax T) j k =
      Classical.choose (ReducedSystem.steer_timeRows_kinRes g η hcut j k) * PsiMax T (j + 2) *
        (1 + PsiMax T (j + 2)) *
          (1 + XMax T (j + 1)) ^ (j + 1) * (1 + CgamR g b (k + j + 2)) +
        Classical.choose (ReducedSystem.steer_timeRows_kinRes g η hcut j k) *
          (1 + CgamR g b (k + j + 2)) ^ 2 := by
    rw [EsteerR, hCdef]
  have hnhd : Icc 0 τ₁ ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.2 ⟨Iio τ₁, isOpen_Iio, htn1, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  have hmemt : t ∈ Icc 0 τ₁ := ⟨ht.1, htn1.le⟩
  have hfeq : ∀ τ ∈ Icc 0 τ₁, ∀ y, Designed.fSteerPhi T τ y =
      ReducedSystem.fPhiSt g η T.xc T.pl.ψ T.GamBar τ y := by
    intro τ hτ y
    change advect (T.vSt τ) T.GamBar y / g.rad y =
        advect (ReducedSystem.vSt g η T.xc T.pl.ψ τ) T.GamBar y / g.rad y
    rw [(hident τ hτ).1]
  have hf : SolutionConstruction.Designed.dtj j (Designed.fSteerPhi T) t =
      fun y ↦ iteratedDerivWithin j (fun τ ↦ ReducedSystem.fPhiSt g η T.xc T.pl.ψ T.GamBar τ y)
        (Ici 0) t := by
    funext y
    change iteratedDerivWithin j (fun τ ↦ Designed.fSteerPhi T τ y) (Ici 0) t = _
    apply Filter.EventuallyEq.iteratedDerivWithin_eq
    · exact Filter.eventually_of_mem hnhd fun τ hτ ↦ hfeq τ hτ y
    · exact hfeq t hmemt y
  have hIoo : ∀ τ ∈ Ico 0 τ₁, Icc 0 τ₁ ∈ 𝓝[Ici 0] τ := fun τ hτ ↦
    mem_nhdsWithin.2 ⟨Iio τ₁, isOpen_Iio, hτ.2, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  have hreq : ∀ τ ∈ Ico 0 τ₁, ∀ y,
      Designed.rSt T τ y = Tower.rSteer g T.GamBar (ReducedSystem.vSt g η T.xc T.pl.ψ)
        (ReducedSystem.omSt g η T.xc T.pl.ψ) τ y := by
    intro τ hτ y
    have hτ' : τ ∈ Icc 0 τ₁ := ⟨hτ.1, hτ.2.le⟩
    have hpdt : pdt T.omSt τ y = pdt (ReducedSystem.omSt g η T.xc T.pl.ψ) τ y := by
      change derivWithin (fun s ↦ T.omSt s y) (Ici 0) τ =
          derivWithin (fun s ↦ ReducedSystem.omSt g η T.xc T.pl.ψ s y) (Ici 0) τ
      apply Filter.EventuallyEq.derivWithin_eq
      · exact Filter.eventually_of_mem (hIoo τ hτ) fun s hs ↦ by simp only [(hident s hs).2]
      · simp only [(hident τ hτ').2]
    change Tower.rSteer g T.GamBar T.vSt T.omSt τ y = _
    unfold Tower.rSteer
    rw [hpdt, (hident τ hτ').1, (hident τ hτ').2]
  have hnhd' : Ico 0 τ₁ ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.2 ⟨Iio τ₁, isOpen_Iio, htn1, fun y hy ↦ ⟨hy.2, hy.1⟩⟩
  have hr : SolutionConstruction.Designed.dtj j (Designed.rSt T) t =
      fun y ↦ iteratedDerivWithin j (fun τ ↦
        Tower.rSteer g T.GamBar (ReducedSystem.vSt g η T.xc T.pl.ψ)
          (ReducedSystem.omSt g η T.xc T.pl.ψ) τ y)
        (Ici 0) t := by
    funext y
    change iteratedDerivWithin j (fun τ ↦ Designed.rSt T τ y) (Ici 0) t = _
    apply Filter.EventuallyEq.iteratedDerivWithin_eq
    · exact Filter.eventually_of_mem hnhd' fun τ hτ ↦ hreq τ hτ y
    · exact hreq t ⟨ht.1, htn1⟩ y
  have hQ0 : 0 ≤ Classical.choose (ReducedSystem.steer_timeRows_kinRes g η hcut j k) *
      (1 + CgamR g b (k + j + 2)) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [hf, hE]
    exact hrow.2.2.1.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · rw [hr, hE]; exact hrow.2.2.2

/-- `ψ'` is smooth on each stage with derivatives up to order `n` at most `Ψ (n + 1)`. -/
private theorem msteer_rows_ring_aux_psiRows (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (n : ℕ) (Ψ : ℕ → ℝ) (hΨmono : Monotone Ψ)
    (hctrl : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ Ψ j')
    (k : ℕ) (a' b' : ℝ) (ha : T.pl.t k < a') (hab : a' < b') (hb : b' < T.pl.t (k + 1)) :
    ContDiffOn ℝ ∞ (fun s ↦ derivWithin T.pl.ψ (Ici 0) s) (Icc a' b') ∧
    ∀ m ≤ n, ∀ x ∈ Icc a' b', |iteratedDerivWithin m (fun s ↦ derivWithin T.pl.ψ (Ici 0) s)
      (Icc a' b') x| ≤ Ψ (n + 1) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have htk0 : 0 ≤ T.pl.t k := by
    have := hSF.t_strictMono.monotone (Nat.zero_le k); rwa [hSF.t_zero] at this
  have ha0 : 0 < a' := lt_of_le_of_lt htk0 ha
  have htk1 : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have hψ : ContDiffOn ℝ ∞ T.pl.ψ (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
    (steerRowsKin_ring_aux_psi NStar Cr Cg T hT).mono fun u hu ↦
      ⟨htk0.trans hu.1, lt_of_le_of_lt hu.2 htk1⟩
  have hU := uniqueDiffOn_Icc (ha.trans (hab.trans hb))
  have hd : ContDiffOn ℝ ∞ (derivWithin T.pl.ψ (Icc (T.pl.t k) (T.pl.t (k + 1))))
      (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
    hψ.derivWithin hU (by exact_mod_cast le_top)
  have hdiff : ∀ x ∈ Icc a' b', DifferentiableAt ℝ T.pl.ψ x := by
    intro x hx
    have hxI : Icc (T.pl.t k) (T.pl.t (k + 1)) ∈ 𝓝 x :=
      Icc_mem_nhds (lt_of_lt_of_le ha hx.1) (lt_of_le_of_lt hx.2 hb)
    exact ((hψ.differentiableOn (by simp)) x (mem_of_mem_nhds hxI)).differentiableAt hxI
  have heq1 : ∀ x ∈ Icc a' b', derivWithin T.pl.ψ (Ici 0) x = deriv T.pl.ψ x := fun x hx ↦
    derivWithin_of_mem_nhds (Ici_mem_nhds (lt_of_lt_of_le ha0 hx.1))
  have heq2 : ∀ x ∈ Icc a' b', derivWithin T.pl.ψ (Icc (T.pl.t k) (T.pl.t (k + 1))) x =
      deriv T.pl.ψ x := fun x hx ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds (lt_of_lt_of_le ha hx.1) (lt_of_le_of_lt hx.2 hb))
  have heq3 : ∀ x ∈ Icc a' b', derivWithin T.pl.ψ (Icc a' b') x = deriv T.pl.ψ x := fun x hx ↦
    (hdiff x hx).derivWithin (uniqueDiffOn_Icc hab x hx)
  refine ⟨(hd.mono (Icc_subset_Icc ha.le hb.le)).congr fun x hx ↦ by
    rw [heq1 x hx, heq2 x hx], fun m hm x hx ↦ ?_⟩
  have hcongr : iteratedDerivWithin m (fun s ↦ derivWithin T.pl.ψ (Ici 0) s) (Icc a' b') x =
      iteratedDerivWithin m (derivWithin T.pl.ψ (Icc a' b')) (Icc a' b') x :=
    iteratedDerivWithin_congr (fun y hy ↦ by
      show derivWithin T.pl.ψ (Ici 0) y = _; rw [heq1 y hy, heq3 y hy]) hx
  rw [hcongr, ← iteratedDerivWithin_succ']
  have hrows := SolutionConstruction.fan_kit_aux_readE (f := T.pl.ψ) (B := fun _ ↦ Ψ (n + 1))
      (n := n + 1) hψ htk0 ha hab hb
    (fun i hi y hy ↦ by
      rw [Real.norm_eq_abs]
      exact (hctrl i hi y ⟨ha0.le.trans hy.1, lt_of_le_of_lt hy.2 (hb.trans htk1)⟩).trans
          (hΨmono hi))
  have h := hrows (m + 1) (by omega) x hx
  rwa [Real.norm_eq_abs] at h

/-- Times inside a stage are positive, before `Tstar`, after the birth of layer `l ≤ k + 1`, with
the centre in the disc of radius `r₀/2`. -/
private theorem msteer_rows_ring_aux_slab (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (k : ℕ) (a' b' : ℝ) (ha : T.pl.t k < a') (hb : b' < T.pl.t (k + 1)) (l : ℕ) (hlk : l ≤ k + 1) :
    ∀ s ∈ Icc a' b', 0 < s ∧ s < T.pl.Tstar ∧ T.pl.tIn l ≤ s ∧ ‖T.xc s‖ ≤ g.r₀ / 2 := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hr0 := g.r₀_pos
  have htk0 : 0 ≤ T.pl.t k := by
    have := hSF.t_strictMono.monotone (Nat.zero_le k); rwa [hSF.t_zero] at this
  have htk1 : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have htInk : T.pl.tIn l ≤ T.pl.t k := by
    change T.pl.t (l - 1) ≤ T.pl.t k; exact hSF.t_strictMono.monotone (by omega)
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have hnear := (node_near_ring NStar Cr Cg thr4 Kc hKc hNring hΘ.cg T hT).2
  intro s hs
  have hs0 : 0 < s := lt_of_le_of_lt htk0 (lt_of_lt_of_le ha hs.1)
  have hsT : s < T.pl.Tstar := lt_of_le_of_lt hs.2 (hb.trans htk1)
  have h := (hnear s ⟨hs0.le, hsT⟩).1
  exact ⟨hs0, hsT, htInk.trans (ha.le.trans hs.1), h.trans (by nlinarith)⟩

/-- The steering matrix `Msteer` is smooth on each stage with weighted bound `C ψ₀ varpiS` for the
fan weights `Ufan`. -/
theorem msteer_rows_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (n : ℕ)
    (Ψ : ℕ → ℝ) (hΨ1 : ∀ i, 1 ≤ Ψ i) (hΨmono : Monotone Ψ)
    (hctrl : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ Ψ j')
    (hG : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ steerG η T l s) (Icc a' b') ∧
        (∀ s ∈ Icc a' b', ∀ i₁ j₁ : Fin 2, |inner ℝ (e i₁) ((steerG η T l s) (e j₁))| ≤ 1e-12) ∧
        ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) n
          (fun s ↦ inner ℝ (e i₁) ((steerG η T l s) (e j₁))) (Icc a' b')) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ Msteer T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) n
          (fun s ↦ inner ℝ (e i₁) ((Msteer T l s) (e j₁))) (Icc a' b') := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨_, hϖmono, hpos, -, -, ⟨CU, hCU⟩, -, -, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨CG, hCG0, hGall⟩ := hG
  have hKpos : 0 < CU := (hCU 0 0 le_rfl).K_pos
  have hϖ0 : 0 < T.pl.varpiS 0 := (hpos 0).2.1
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = min 1 (T.pl.varpiS 0) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hwdef]; exact lt_min one_pos hϖ0
  have hw1 : w ≤ 1 := by rw [hwdef]; exact min_le_left _ _
  have hwϖ : w ≤ T.pl.varpiS 0 := by rw [hwdef]; exact min_le_right _ _
  have hWfl : ∀ lam k m, lam ≤ k → m ≤ n → w ^ n ≤ T.pl.Ufan lam k m := by
    intro lam k m hlk hm
    calc w ^ n ≤ w ^ m := pow_le_pow_of_le_one hw0.le hw1 hm
      _ ≤ T.pl.varpiS lam ^ m :=
        pow_le_pow_left₀ hw0.le (hwϖ.trans (hϖmono 0 lam (Nat.zero_le _))) m
      _ ≤ T.pl.Ufan lam k m := hFS.U_own lam k m hlk
  obtain ⟨Fψ, hFψ⟩ : ∃ F : ℝ, F = Ψ (n + 1) / w ^ n := ⟨_, rfl⟩
  have hFψ0 : 0 ≤ Fψ := by
    rw [hFψ]; exact div_nonneg (zero_le_one.trans (hΨ1 _)) (pow_nonneg hw0.le _)
  refine ⟨2 ^ n * CU * Fψ * CG, by positivity, ?_⟩
  intro k hk lam hlam a' b' ha hab hb l hl1 hlk hman
  obtain ⟨hGC, -, hGB⟩ := hGall k hk lam hlam a' b' ha hab hb l hl1 hlk hman
  obtain ⟨hψC, hψrows⟩ := msteer_rows_ring_aux_psiRows NStar Cr Cg T hT n Ψ hΨmono hctrl k
      a' b' ha hab hb
  have hfacts := msteer_rows_ring_aux_slab NStar Cr Cg K hK χ₀ hχ η T hT hΘ k a' b' ha hb l hlk
  have hW : Kit.Weight.SubMult CU (fun m ↦ T.pl.Ufan lam k m) := hCU lam k hlam
  have hofle : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a' b') →
      ContDiffOn ℝ ((n : ℕ) : ℕ∞) f (Icc a' b') :=
    fun h ↦ h.of_le (by exact_mod_cast le_top)
  have hψB : Kit.Weight.Bdd Fψ (fun m ↦ T.pl.Ufan lam k m) n (fun s ↦ derivWithin T.pl.ψ (Ici 0) s)
      (Icc a' b') := by
    intro m hm x hx
    refine (hψrows m hm x hx).trans ?_
    rw [hFψ, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hw0 _)]
    exact mul_le_mul_of_nonneg_left (hWfl lam k m hlam hm) (zero_le_one.trans (hΨ1 _))
  have hMs : ∀ s ∈ Icc a' b', Msteer T l s = (derivWithin T.pl.ψ (Ici 0) s) • steerG η T l s :=
    fun s hs ↦
    Msteer_eq_ring NStar Cr Cg K hK χ₀ hχ η T hT l s (hfacts s hs).1 (hfacts s hs).2.1
      (hfacts s hs).2.2.2
  have hMC : ContDiffOn ℝ ∞ (fun s ↦ Msteer T l s) (Icc a' b') :=
    (hψC.smul hGC).congr fun s hs ↦ hMs s hs
  refine ⟨hMC, fun i₁ j₁ ↦ ?_⟩
  have hEC : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i₁) ((steerG η T l s) (e j₁))) (Icc a' b') := by
    have h1 : ContDiffOn ℝ ∞ (fun s ↦ (steerG η T l s) (e j₁)) (Icc a' b') :=
      (ContinuousLinearMap.apply ℝ R2 (e j₁)).contDiff.comp_contDiffOn hGC
    exact (innerSL ℝ (e i₁)).contDiff.comp_contDiffOn h1
  have heq : EqOn (fun s ↦ inner ℝ (e i₁) ((Msteer T l s) (e j₁)))
      (fun s ↦ derivWithin T.pl.ψ (Ici 0) s * inner ℝ (e i₁) ((steerG η T l s) (e j₁)))
        (Icc a' b') := by
    intro s hs
    simp only
    rw [hMs s hs, FunLike.coe_smul, Pi.smul_apply, inner_smul_right]
  have hprod := Kit.Weight.Bdd.mul hab hW (hofle hψC) (hofle hEC) hψB (hGB i₁ j₁)
  intro m hm x hx
  rw [iteratedDerivWithin_congr heq hx]
  refine (hprod m hm x hx).trans (le_of_eq ?_)
  ring

end SolutionConstruction
end Ring
end EulerBlowup
