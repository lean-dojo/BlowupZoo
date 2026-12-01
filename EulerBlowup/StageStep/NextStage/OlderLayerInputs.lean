/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.TowerEstimates.Inputs.Construction
import Mathlib.Analysis.Complex.ExponentialBounds
import PDE.FDeriv.PartialDeriv.Energy

public import EulerBlowup.StageStep.NextStage.CentreRows
import CAS.CEGA

/-!
# The Theorem R inputs of a partial run

`rInputsRing_at_ofPDE` turns the records and carried facts of a partial run into the inputs
`RInputsRing` of Theorem R. It uses that the flat swirl of each layer is `C^{2,1}` near its node
(`gamFlat_C21_of_rows`) and that the layer velocities have bounded Hessians there
(`uL_hessian_near_node`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

/-- In a tower state the steering angles decrease along the layers: `psi0 (j + 1) ≤ psi0 j`. -/
theorem psi0Mono_of_state {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)
    (pde : PDEIface g κc Pr) (Cn : ℝ → ℝ) (k : ℕ)
    (hS : T.State pde Cn k) :
    ∀ j, 1 ≤ j → j + 1 ≤ k → T.pl.psi0 (j + 1) ≤ T.pl.psi0 j := by
  obtain ⟨h1, h2, h3, -⟩ := Tower.schedule_sizes_ring pde T Cn k hS
  intro j hj hjk
  have ha := (h1 (j + 1) (by omega) hjk).2.2.2
  have hb := h3 j hj (by omega)
  have hc := (h1 j hj (by omega)).2.2.1
  have hpos := (h2 j hj (by omega)).1
  have he1 : Real.exp (4e-7 : ℝ) ≤ 1.000001 := by cega
  have he2 : Real.exp (-0.042 : ℝ) ≥ 0.958 := by cega
  calc T.pl.psi0 (j + 1) ≤ Real.exp 4e-7 * T.pl.psi0Sched (j + 1) := ha
    _ ≤ Real.exp 4e-7 * (4.65e-4 * T.pl.psi0Sched j) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ ≤ 1.000001 * (4.65e-4 * T.pl.psi0Sched j) := mul_le_mul_of_nonneg_right he1 (by positivity)
    _ ≤ Real.exp (-0.042) * T.pl.psi0Sched j := by nlinarith
    _ ≤ T.pl.psi0 j := hc

section Chain

open PDE
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- If the older temperature layers are `C^∞` in time and space, the conjugation factor of layer `j`
is `C¹` and positive, and the effective buoyancy `kappaC` of its node background is `C¹` in time. -/
theorem manR_laws_aux_smoothK (T' : TowerData g κc Pr) (j : ℕ) (t₁ : ℝ)
    (hnodes : ContDiffOn ℝ ∞ (T'.node j) (Icc (T'.pl.tIn j) t₁))
    (hnodesOK : ∀ u ∈ Icc (T'.pl.tIn j) t₁, ‖T'.node j u‖ ≤ g.R₀ / 2)
    (hsite : ContDiffOn ℝ ∞ T'.xc (Icc (T'.pl.tIn j) t₁)) (hgam : ContDiff ℝ ∞ T'.GamBar)
    (hth : ∀ i < j, ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T'.pl.θL i p.1 p.2)
      (Icc (T'.pl.tIn j) t₁ ×ˢ univ)) :
    ContDiffOn ℝ 1 (T'.conjFactor j) (Icc (T'.pl.tIn j) t₁) ∧
    (∀ u ∈ Icc (T'.pl.tIn j) t₁, 0 < T'.conjFactor j u) ∧
    ContDiffOn ℝ 1 (fun u ↦ (T'.nbg j u).kappaC u) (Icc (T'.pl.tIn j) t₁) := by
  have hrad : ∀ u ∈ Icc (T'.pl.tIn j) t₁, 0 < g.rad (T'.node j u) := fun u hu ↦
    conjFactor_eq_exp_imu_s_cyl_7_aux_rad_pos g _ (hnodesOK u hu)
  have hradeq : ∀ x : R2, g.rad x = g.r₀ + x 1 := fun x ↦ rfl
  have hproj1 : ContDiff ℝ ∞ (fun v : R2 ↦ v 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hradC : ContDiffOn ℝ ∞ (fun u ↦ g.rad (T'.node j u)) (Icc (T'.pl.tIn j) t₁) := by
    simp only [hradeq]
    exact contDiffOn_const.add (hproj1.comp_contDiffOn hnodes)
  rcases (Icc (T'.pl.tIn j) t₁).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]; exact ⟨contDiffOn_empty, fun u hu ↦ absurd hu (Set.notMem_empty u), contDiffOn_empty⟩
  have htIn : T'.pl.tIn j ∈ Icc (T'.pl.tIn j) t₁ := ⟨le_rfl, (nonempty_Icc.mp hne)⟩
  refine ⟨?_, ?_, ?_⟩
  · have h : ContDiffOn ℝ ∞ (fun u ↦ g.rad (T'.node j u) / g.rad (T'.node j (T'.pl.tIn j)))
        (Icc (T'.pl.tIn j) t₁) :=
      hradC.div_const _
    exact (h.of_le (by simp)).congr fun u _ ↦ rfl
  · intro u hu
    exact div_pos (hrad u hu) (hrad _ htIn)
  · have hrel : ContDiffOn ℝ ∞ (T'.nodeRel j) (Icc (T'.pl.tIn j) t₁) := hnodes.sub hsite
    have hΓ : ContDiffOn ℝ ∞ (fun u ↦ T'.GamFlat j u (T'.nodeRel j u)) (Icc (T'.pl.tIn j) t₁) := by
      have h1 : ContDiffOn ℝ ∞ (fun u ↦ T'.GamBarS u (T'.nodeRel j u)) (Icc (T'.pl.tIn j) t₁) := by
        change ContDiffOn ℝ ∞ (fun u ↦ T'.GamBar (T'.xc u + T'.nodeRel j u)) (Icc (T'.pl.tIn j) t₁)
        exact hgam.comp_contDiffOn (hsite.add hrel)
      have h2 : ∀ i ∈ Finset.range j,
          ContDiffOn ℝ ∞ (fun u ↦ T'.pl.θL i u (T'.nodeRel j u)) (Icc (T'.pl.tIn j) t₁) := by
        intro i hi
        have hmap : MapsTo (fun u ↦ ((u, T'.nodeRel j u) : ℝ × R2)) (Icc (T'.pl.tIn j) t₁)
            (Icc (T'.pl.tIn j) t₁ ×ˢ univ) :=
          fun u hu ↦ ⟨hu, mem_univ _⟩
        exact (hth i (Finset.mem_range.mp hi)).comp (contDiffOn_id.prodMk hrel) hmap
      have h3 := ContDiffOn.sum h2
      refine (h1.add h3).congr fun u _ ↦ ?_
      simp only [Tower.TowerData.GamFlat]
    have hden : ContDiffOn ℝ ∞ (fun u ↦ (g.r₀ + (T'.node j u) 1) ^ 3) (Icc (T'.pl.tIn j) t₁) :=
      (contDiffOn_const.add (hproj1.comp_contDiffOn hnodes)).pow 3
    have hden0 : ∀ u ∈ Icc (T'.pl.tIn j) t₁, (g.r₀ + (T'.node j u) 1) ^ 3 ≠ 0 := fun u hu ↦
      pow_ne_zero 3 (by rw [← hradeq]; exact (hrad u hu).ne')
    have h : ContDiffOn ℝ ∞ (fun u ↦
        2 * T'.GamFlat j u (T'.nodeRel j u) / (g.r₀ + (T'.node j u) 1) ^ 3)
        (Icc (T'.pl.tIn j) t₁) := (contDiffOn_const.mul hΓ).div hden hden0
    refine (h.of_le (by simp)).congr fun u hu ↦ ?_
    exact (pdeR_row4_interval_form_s_asm_2_aux_kc_read T' j u hu.1).2.2

/-- The dressing hypothesis `DressHyp R ε` is monotone in `ε`. -/
private theorem rInputsRing_at_ofPDE_aux_dress_mono {κ : ℝ} {M : ℕ} {g' : RingGeom}
    {B : Layer.NodeBackground g'}
    (R : Layer.NodeRecipeKin κ M B) (ε ε' : ℝ) (hle : ε ≤ ε') (h : Layer.DressHyp R ε) :
      Layer.DressHyp R ε' :=
  ⟨h.εring_nonneg.trans hle,
    fun t ht ↦ by obtain ⟨εa, hεa, heq⟩ := h.dress_a t ht; exact ⟨εa, hεa.trans hle, heq⟩,
    fun t ht ↦ by obtain ⟨εb, hεb, heq⟩ := h.dress_b t ht; exact ⟨εb, hεb.trans hle, heq⟩,
    h.mu_int, h.mu_cont, h.mu_small⟩

/-- The stage PDE row of layer `m` provides a kinematic recipe that satisfies the dressing
hypothesis with `ε = 10⁻⁵` and has continuous coefficients `ad`, `bd`. -/
private theorem rInputsRing_at_ofPDE_aux_kin (T' : TowerData g κc Pr) (Cr : ℝ → ℝ) (m : ℕ) (u : ℝ)
    (h : T'.StagePDEAtRing Cr m u) :
    ∃ R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m u), T'.IsKinOnRing m u R ∧
    Layer.DressHyp R 1e-5 ∧
      ContinuousOn R.ad (Icc (T'.pl.tIn m) u) ∧ ContinuousOn R.bd (Icc (T'.pl.tIn m) u) := by
  obtain ⟨R, hK, -, Kc, hRH, -, ε, hε, hDr⟩ := h
  have hIcc : Icc (T'.nbg m u).tIn (T'.nbg m u).τ = Icc (T'.pl.tIn m) u := rfl
  obtain ⟨ha, hb, -⟩ := hRH.coefSmooth
  rw [hIcc] at ha hb
  exact ⟨R, hK, rInputsRing_at_ofPDE_aux_dress_mono R ε 1e-5 hε hDr,
      ha.continuousOn, hb.continuousOn⟩

/-- The stage PDE row of layer `m` makes its node background well formed with flat amplitude at
least 1. -/
private theorem rInputsRing_at_ofPDE_aux_wf (T' : TowerData g κc Pr) (Cr : ℝ → ℝ) (m : ℕ) (u : ℝ)
    (h : T'.StagePDEAtRing Cr m u) :
    (T'.nbg m u).WellFormed ∧ 1 ≤ (T'.nbg m u).Aflat := by
  obtain ⟨R, -, -, Kc, hRH, -, -⟩ := h
  exact ⟨hRH.wf, hRH.gauge.Aflat.1⟩

/-- The stage PDE row of a layer `m ≥ 1` gives `psi0 m > 0`, `10 / psi0 m ≤ log (N m) ^ Cn β` and
`N m ≥ e`. -/
theorem rInputsRing_at_ofPDE_aux_gauge (T' : TowerData g κc Pr) (Cr Cn : ℝ → ℝ)
    (hCr : ∀ β, Cr β ≤ Cn β) (m : ℕ) (hm : 1 ≤ m)
    (u : ℝ) (h : T'.StagePDEAtRing Cr m u) :
    0 < T'.pl.psi0 m ∧ 10 / T'.pl.psi0 m ≤ Real.log (T'.pl.N m) ^ Cn (T'.pl.P m).β ∧
    Real.exp 1 ≤ T'.pl.N m := by
  obtain ⟨R, -, -, Kc, hRH, -, -⟩ := h
  have hG := hRH.gauge
  have hNeq : T'.pl.N m = (T'.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hNe : Real.exp 1 ≤ (T'.pl.P m).N := hG.N_ge
  have hlog1 : 1 ≤ Real.log (T'.pl.P m).N := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hNe)]; exact hNe
  have hγ : 10 / (T'.pl.P m).psi0 ≤ Real.log (T'.pl.P m).N ^ Cr (T'.pl.P m).β := by
    have := hG.gammaStar; unfold Layer.LayerParams.gammaStar
        Layer.LayerParams.gauge at this; exact this
  refine ⟨hG.psi0_pos, ?_, hNeq ▸ hNe⟩
  rw [hNeq]
  exact hγ.trans (Real.rpow_le_rpow_of_exponent_le hlog1 (hCr _))

/-- When the steering follows the run and the centre is within `r₀ / 2`, the steering velocity has
derivative `ψ'(u) J` at the origin. -/
private theorem rInputsRing_at_ofPDE_aux_steer (T' : TowerData g κc Pr) (η : ℝ → ℝ) (s : ℝ)
    (hst : T'.SteerAlongRun η s)
    (u : ℝ) (hu : u ∈ Icc 0 s) (hxc : ‖T'.xc u‖ ≤ g.r₀ / 2) :
    HasFDerivAt (T'.vStS u) ((deriv T'.pl.ψ u) • Tower.Jop) 0 := by
  obtain ⟨hη, hall⟩ := hst
  obtain ⟨hv, -, -⟩ := hall u hu
  have h3 := (ReducedSystem.vSt_eq_rotation_near_node g η hη T'.xc T'.pl.ψ u hxc).2.2.1
  have hfun : T'.vStS u = (ReducedSystem.vSt g η T'.xc T'.pl.ψ u) ∘ (fun x : R2 ↦ T'.xc u + x) := by
    funext x; simp [Tower.TowerData.vStS, hv]
  have hsh : HasFDerivAt (fun x : R2 ↦ T'.xc u + x) (ContinuousLinearMap.id ℝ R2) 0 :=
    ((hasFDerivAt_const (T'.xc u) 0).add (hasFDerivAt_id 0)).congr_fderiv (by simp)
  have h3' : HasFDerivAt (ReducedSystem.vSt g η T'.xc T'.pl.ψ u)
      ((deriv T'.pl.ψ u) • ReducedSystem.Jclm)
      ((fun x : R2 ↦ T'.xc u + x) 0) := by
    simp only [add_zero]; exact h3
  have hc := h3'.comp 0 hsh
  rw [hfun, ← pdeR_row13_growing_s_unq_3_aux_Jclm_eq]
  simpa using hc

/-- The stage PDE row bounds the wave vector of layer `m` on its life:
`2^(-1/2) N m ≤ ‖xi m u‖ ≤ 6.5 N m / psi0 m`. -/
private theorem rInputsRing_at_ofPDE_aux_stretch (T' : TowerData g κc Pr) (C : ℝ → ℝ)
    (m : ℕ) (τ : ℝ)
    (h : T'.StagePDEAtRing C m τ) :
    ∀ u ∈ Icc (T'.pl.tIn m) τ,
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N m ≤ ‖T'.pl.xi m u‖ ∧
      ‖T'.pl.xi m u‖ ≤ 6.5 * T'.pl.N m / T'.pl.psi0 m := by
  obtain ⟨R, hK, -, Kc, hRH, -, -⟩ := h
  intro u hu
  have hIcc : Icc (T'.nbg m τ).tIn (T'.nbg m τ).τ = Icc (T'.pl.tIn m) τ := rfl
  obtain ⟨hlo, hhi⟩ := hRH.stretch u (hIcc ▸ hu)
  have hxi : T'.pl.xi m u = T'.pl.N m • R.xiN u := K0b_xi_eq T' m τ R hK u hu
  have hN : 0 < T'.pl.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl m
  rw [hxi, norm_smul, Real.norm_eq_abs, abs_of_pos hN]
  constructor
  · nlinarith
  · calc T'.pl.N m * ‖R.xiN u‖ ≤
          T'.pl.N m * (6.5 / T'.pl.psi0 m) := mul_le_mul_of_nonneg_left hhi hN.le
      _ = 6.5 * T'.pl.N m / T'.pl.psi0 m := by ring

/-- Under the base conditions the background swirl is flat on the ball of radius `R₀ / 2`. -/
private theorem rInputsRing_at_ofPDE_aux_coreAt (T' : TowerData g κc Pr) (Cn : ℝ → ℝ)
    (b : RingBaseParams g)
    (hB : T'.BaseOKRing Cn b)
    (y : R2) (hy : ‖y‖ < g.R₀ / 2) : HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) y := by
  have hconst : ∀ᶠ x in nhds y, T'.GamBar x = b.Gbar0 := by
    have hopen : IsOpen (Metric.ball (0 : R2) (g.R₀ / 2)) := Metric.isOpen_ball
    have hmem : y ∈ Metric.ball (0 : R2) (g.R₀ / 2) := by simpa using hy
    filter_upwards [hopen.mem_nhds hmem] with x hx
    have hx' : ‖x‖ ≤ g.R₀ / 2 := by rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le
    rw [hB.GamBar_eq]
    change b.Gbar0 * b.η ‖x‖ = b.Gbar0
    rw [b.η_one _ hx', mul_one]
  exact (hasFDerivAt_const b.Gbar0 y).congr_of_eventuallyEq hconst

/-- The explicit absorption condition makes the node offset scale `N ^ (-2 + 2β) gaugeP C N` at most
`R₀ / 20` and `r₀ / 2`. -/
private theorem rInputsRing_at_ofPDE_aux_offsmall {β C N : ℝ} {Kc : ThrConsts} (hβ : 0 < β)
    (hβ1 : β ≤ 1 / 80) (hN : 0 < N)
    (h : AbsExplicitRing β C N Kc) :
    N ^ (-2 + 2 * β) * Tower.gaugeP C N ≤ Kc.R₀ / 20 ∧ N ^ (-2 + 2 * β) * Tower.gaugeP C N ≤
      Kc.r₀ / 2 := by
  obtain ⟨hNe, _⟩ := rInputsRing_of_run_aux_Nge hβ hβ1 hN h
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hP0 : 0 ≤ Tower.gaugeP C N := Real.rpow_nonneg (Real.log_nonneg hN1) _
  have h0 : 10 * Tower.gaugeP C N * N ^ (-(2 * β)) ≤ Kc.R₀ / 2 := by
    have := h.abs0R
    unfold Tower.gammaStarGauge ell0Ring at this
    exact this.trans (min_le_left _ _)
  have hmono : N ^ (-2 + 2 * β) ≤ N ^ (-(2 * β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hA : N ^ (-2 + 2 * β) * Tower.gaugeP C N ≤ N ^ (-(2 * β)) * Tower.gaugeP C N :=
    mul_le_mul_of_nonneg_right hmono hP0
  refine ⟨by nlinarith, ?_⟩
  have h9 := h.abs9_dtot
  have hsplit : N ^ (-2 + 2 * β) * Tower.gaugeP C N =
      N ^ (-(1 : ℝ)) * (N ^ (-1 + 2 * β) * Tower.gaugeP C N) := by
    rw [← mul_assoc, ← Real.rpow_add hN]; ring_nf
  have hinv : N ^ (-(1 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, ← one_div]
    rw [div_le_div_iff₀ hN (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h90 : 0 ≤ N ^ (-1 + 2 * β) * Tower.gaugeP C N := by positivity
  rw [hsplit]
  calc N ^ (-(1 : ℝ)) * (N ^ (-1 + 2 * β) * Tower.gaugeP C N) ≤ (1 / 2) * Kc.r₀ :=
        mul_le_mul hinv h9 h90 (by norm_num)
    _ = Kc.r₀ / 2 := by ring

/-- Arithmetic step: `log N ≥ 6400` and `P² N ^ (-β/2) ≤ 2·10⁻³` give `P⁵ N ^ (-2 + 2β) ≤
2·10⁻¹³`. -/
private theorem rInputsRing_at_ofPDE_aux_num (β P N : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1 / 80)
    (hP1 : 1 ≤ P) (hN : 0 < N)
    (hL : 6400 ≤ Real.log N) (h13 : P ^ 2 * N ^ (-(β / 2)) ≤ 2e-3) :
      P ^ 5 * N ^ (-2 + 2 * β) ≤ 2e-13 := by
  have hN1 : 1 ≤ N := by
    have h1 : Real.exp 1 ≤ N := by rw [← Real.le_log_iff_exp_le hN]; linarith
    exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) h1
  have hb0 : 0 < N ^ (β / 2) := Real.rpow_pos_of_pos hN _
  have hinv : N ^ (-(β / 2)) * N ^ (β / 2) = 1 := by rw [← Real.rpow_add hN]; simp
  have hP2 : P ^ 2 ≤ 2e-3 * N ^ (β / 2) := by nlinarith
  have hP4 : P ^ 4 ≤ 4e-6 * N ^ β := by
    have hsq : N ^ (β / 2) * N ^ (β / 2) = N ^ β := by rw [← Real.rpow_add hN]; ring_nf
    have h0 : 0 ≤ P ^ 2 := by positivity
    calc P ^ 4 = P ^ 2 * P ^ 2 := by ring
      _ ≤ (2e-3 * N ^ (β / 2)) * (2e-3 * N ^ (β / 2)) := mul_le_mul hP2 hP2 h0 (by positivity)
      _ = 4e-6 * N ^ β := by rw [← hsq]; ring
  have hP5 : P ^ 5 ≤ 8e-9 * N ^ (3 * β / 2) := by
    have h32 : N ^ β * N ^ (β / 2) = N ^ (3 * β / 2) := by rw [← Real.rpow_add hN]; ring_nf
    have hPP : P ≤ P ^ 2 := by nlinarith
    calc P ^ 5 = P ^ 4 * P := by ring
      _ ≤ P ^ 4 * P ^ 2 := mul_le_mul_of_nonneg_left hPP (by positivity)
      _ ≤ (4e-6 * N ^ β) * (2e-3 * N ^ (β / 2)) :=
        mul_le_mul hP4 hP2 (by positivity) (by positivity)
      _ = 8e-9 * N ^ (3 * β / 2) := by rw [← h32]; ring
  have hexp : N ^ (3 * β / 2) * N ^ (-2 + 2 * β) ≤ N ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hN]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hinv1 : N ^ (-(1 : ℝ)) ≤ 1 / 64000 := by
    rw [Real.rpow_neg_one, ← one_div, div_le_div_iff₀ hN (by norm_num)]
    have h1 : Real.exp 6400 ≤ N := by rw [← Real.le_log_iff_exp_le hN]; exact hL
    have h2 : Real.exp 6400 = Real.exp 3200 * Real.exp 3200 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.add_one_le_exp (3200 : ℝ)
    nlinarith [Real.exp_pos (3200 : ℝ)]
  calc P ^ 5 * N ^ (-2 + 2 * β) ≤ (8e-9 * N ^ (3 * β / 2)) * N ^ (-2 + 2 * β) :=
        mul_le_mul_of_nonneg_right hP5 (Real.rpow_pos_of_pos hN _).le
    _ = 8e-9 * (N ^ (3 * β / 2) * N ^ (-2 + 2 * β)) := by ring
    _ ≤ 8e-9 * (1 / 64000) := by nlinarith [hexp, hinv1, (Real.rpow_pos_of_pos hN (3 * β / 2)).le]
    _ ≤ 2e-13 := by norm_num

/-- In a reduced state every flat amplitude up to `k` is at least 1. -/
theorem rInputsRing_at_ofPDE_aux_aflat1 (T' : TowerData g κc Pr) (Cn : ℝ → ℝ) (k : ℕ)
    (hS : T'.StateRed Cn k) :
    ∀ m, m ≤ k → 1 ≤ T'.pl.Aflat m := by
  have hpos := hS.Aflat_pos
  have hstep : ∀ i, 1 ≤ i → i ≤ k → T'.pl.Aflat (i - 1) ≤ T'.pl.Aflat i := by
    intro i hi hik
    have hρ := hS.S7_rho i hi hik
    unfold Tower.TowerData.rho at hρ
    have hp := hpos (i - 1) (by omega)
    rw [le_div_iff₀ hp] at hρ
    nlinarith
  intro m hm
  induction m with
  | zero =>
    rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0]; exact T'.pl.base.A0_ge
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := hstep (n + 1) (by omega) hm
    simp only [Nat.add_sub_cancel] at h2
    linarith

/-- The stage PDE row gives `s - tIn m ≤ gaugeL Cn m`, `κc ≤ gaugeL Cn m` and `gaugeL Cn m ≥ 1`. -/
private theorem rInputsRing_at_ofPDE_aux_era (T' : TowerData g κc Pr) (Cr Cn : ℝ → ℝ)
    (hCr : ∀ β, Cr β ≤ Cn β) (m : ℕ)
    (s : ℝ) (h : T'.StagePDEAtRing Cr m s) :
    s - T'.pl.tIn m ≤ T'.gaugeL Cn m ∧ κc ≤ T'.gaugeL Cn m ∧ 1 ≤ T'.gaugeL Cn m := by
  obtain ⟨R, -, -, Kc', hRH, -, -⟩ := h
  have hG := hRH.gauge
  have hNe : Real.exp 1 ≤ (T'.pl.P m).N := hG.N_ge
  have hlog1 : 1 ≤ Real.log (T'.pl.P m).N := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hNe)]; exact hNe
  have hmono : (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ≤ T'.gaugeL Cn m := by
    unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (hCr _)
  have hera : s - T'.pl.tIn m ≤ Kc'.Tera := hRH.eraLength
  exact ⟨hera.trans (hG.Tera.trans hmono), hG.kappa.2.1.trans hmono,
      Kc'.P_one.trans (hG.P.trans hmono)⟩

set_option maxHeartbeats 1000000 in
-- 505747 heartbeats: 10 `nlinarith`, 22 `linarith`; 366-line proof, 64-line statement
/-- The inputs of Theorem R along a partial run. From the stage hypotheses, the records and carried
facts up to `s` and the centre speed bound, there are ring constants `C m` and an error `εring` such
that `RInputsRing` holds at `s` and `0 < 2 C m ≤ gauge (Cn β)` for every layer. -/
theorem rInputsRing_at_ofPDE (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts)
    (b : RingBaseParams g)
    (T T' : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (s : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext s)
    (hB : T'.BaseOKRing Cn b) (hreg : T'.RunRegular k s)
    (haman : T'.pl.manStart (k + 1) ≤ s → aPrevNext = T'.pl.frakAman k)
    (hrec : ∀ s' ∈ Icc (T.pl.t k) s,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s' ∧
      StageCarried Cn T T' k s')
    (hcls : TowerEstimates.TowerData.ClassFacts T'.pl k s)
    (hcoreNew : ∀ u ∈ Icc (T.pl.t k) s, ‖T'.nodeRel (k + 1) u‖ ≤ g.R₀ / 10)
    (hlinH2R : (1 ≤ k →
      ((s - T'.pl.tIn 1) * (T'.epsJRing Cε 0 * T'.pl.sigmaFlat 0 +
          T'.gaugeL Cn 1 * (T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * T'.gaugeL Cn 1)) +
            DmuR Cn T' 1 s) *
        (2 + 3 * ((s - T'.pl.tIn 1) *
          (1 + 6.7 * T'.pl.sigmaFlat 0 + T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^
            (-2 + 2 * (T'.pl.P 1).β)) + 1e-7)) ≤ 2e-3) ∧
      ∀ m, 2 ≤ m → m ≤ k →
      ((s - T'.pl.tIn m) * (T'.epsJRing Cε (m - 1) * T'.pl.sigmaFlat (m - 1) +
          (max (T'.gaugeL Cn (m - 1)) 0 *
            (T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * max (T'.gaugeL Cn (m - 1)) 0) +
            T'.gaugeL Cn m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m))) +
              DmuR Cn T' m s) *
        (2 + 3 * ((s - T'.pl.tIn m) * (1 + 6.7 * T'.pl.sigmaFlat (m - 1) +
          T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β)) + 1e-7)) ≤ 2e-3)
    (hmuDiffR : (1 ≤ k → (∫ u in T'.pl.tIn 1..s, |(T'.nbg 1 s).mu u|) ≤ 2 * DmuR Cn T' 1 s) ∧
      ∀ m, 2 ≤ m → m ≤ k → (∫ u in T'.pl.tIn m..s, |(T'.nbg m s).mu u - (T'.nbg (m - 1) s).mu u|) ≤
        2 * DmuR Cn T' m s)
    (hoffH2 : ∀ m, 1 ≤ m → m ≤ k → T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) *
      (s - T'.pl.tIn m) ≤ 1e-5)
    (hoffAng : (1 ≤ k → T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) *
      (s - T'.pl.t 1) ≤ 5e-8 * T'.pl.psi0 1) ∧
      ∀ m, 1 ≤ m → m + 1 ≤ k →
      (T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) +
        T'.gaugeL Cn (m + 1) ^ 2 * T'.pl.N (m + 1) ^ (-2 + 2 * (T'.pl.P (m + 1)).β)) * (s -
          T'.pl.t (m + 1)) ≤
      5e-8 * T'.pl.psi0 (m + 1))
    (hhess : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) s,
      ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
      (DifferentiableAt ℝ (T'.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) x‖ ≤ T'.gaugeL Cn m) ∧
      (DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤ T'.gaugeL Cn m))
    (hhessPar : ∀ m, 2 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) s,
      (∀ x ∈ segment ℝ (T'.nodeRel (m - 1) u) (T'.nodeRel m u),
        DifferentiableAt ℝ (T'.Vlt (m - 1) u) x ∧
        DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x‖ ≤ T'.gaugeL Cn (m - 1)) ∧
      (∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
        DifferentiableAt ℝ (T'.pl.uL (m - 1) u) x ∧
        DifferentiableAt ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x‖ ≤ T'.gaugeL Cn m))
    (hspeed : ∀ u ∈ Icc 0 s, ‖T'.xcDot u‖ ≤
      16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2) :
    ∃ (C : ℕ → ℝ) (εring : ℝ),
      RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b Kc k c βnext Λnext aPrevNext s
        Cn Cε C εring ∧
      ∀ m, 1 ≤ m → m ≤ k → 0 < C m ∧ 2 * C m ≤ (T'.pl.P m).gauge (Cn (T'.pl.P m).β) := by
  have hloc := PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b
  have hApl : T.pl.AgreesUpTo T'.pl k := hrun.1.pl
  have htk : T'.pl.t k = T.pl.t k := (hApl.times k le_rfl).1
  have htks : T.pl.t k ≤ s := hrun.2.2.2.1
  have hk := hD.hk
  have hPDE : ∀ u ∈ Icc (T.pl.t k) s, ∀ m, 1 ≤ m → m ≤ k → T'.StagePDEAtRing Cr m u :=
    fun u hu m hm hmk ↦ ((hrec u hu).1.2.2.1 m hm hmk).1
  have hPDEk : ∀ m, 1 ≤ m → m ≤ k → T'.StagePDEAtRing Cr m (T.pl.t k) :=
    fun m hm hmk ↦ hPDE (T.pl.t k) ⟨le_rfl, htks⟩ m hm hmk
  have hCr : ∀ β, Cr β ≤ Cn β := hD.cn
  have hmonoPDE : ∀ m u, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cr m u →
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).stagePDE T' Cn m u := by
    intro m u h
    have h' : T'.StagePDEAtRing Cr m u := h
    have h'' := h'
    obtain ⟨R, -, -, Kc', hRH, -, -⟩ := h''
    have hN : Real.exp 1 ≤ T'.pl.N m := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        have hN0 : T'.pl.N 0 = T'.pl.base.N0 := by unfold Tower.TowerData.N; rw [ite_eq_left rfl]
        have h1 := hB.N0_ge
        have h2 := hB.normalisation
        have h3 : (316 : ℝ) ≤ Real.sqrt (κc * T'.pl.base.A0) := by
          rw [h2, show (316 : ℝ) = Real.sqrt (316 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        have h4 := Real.exp_one_lt_d9
        rw [hN0]; linarith
      · have hNeq : T'.pl.N m =
            (T'.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
        rw [hNeq]; exact hRH.gauge.N_ge
    exact stagePDEAtRing_mono T' Cr Cn hCr m u h'
  have hkin : ∀ u ∈ Icc (T.pl.t k) s, ∀ m, 1 ≤ m → m ≤ k →
      ∃ R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m u), T'.IsKinOnRing m u R ∧
      Layer.DressHyp R 1e-5 ∧
        ContinuousOn R.ad (Icc (T'.pl.tIn m) u) ∧ ContinuousOn R.bd (Icc (T'.pl.tIn m) u) :=
    fun u hu m hm hmk ↦ rInputsRing_at_ofPDE_aux_kin T' Cr m u (hPDE u hu m hm hmk)
  have hwf : ∀ m, 1 ≤ m → m ≤ k → (T'.nbg m s).WellFormed ∧ 1 ≤ (T'.nbg m s).Aflat :=
    fun m hm hmk ↦ rInputsRing_at_ofPDE_aux_wf T' Cr m s (hPDE s ⟨htks, le_rfl⟩ m hm hmk)
  have hgauge : ∀ n, 1 ≤ n → n ≤ k → 10 / T.pl.psi0 n ≤ Real.log (T.pl.N n) ^ Cn (T.pl.P n).β := by
    intro n hn hnk
    obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hApl
        hD.state.1.t_mono
    have h := (rInputsRing_at_ofPDE_aux_gauge T' Cr Cn hCr n hn (T.pl.t k) (hPDEk n hn hnk)).2.1
    have hψ : T'.pl.psi0 n = T.pl.psi0 n := (hsc n hnk).2.2.2.2.2.2.2.2
    rw [(hsc n hnk).2.2.1, (hsc n hnk).2.2.2.1, hψ] at h
    exact h
  have hnodeOff : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) s,
      ‖T'.nodeRel m u‖ ≤ T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m := by
    intro m hm hmk u hu
    have h := ((hrec s ⟨htks, le_rfl⟩).2.2.1 m hm hmk).dist u hu
    exact h
  have hsepOff : ∀ m, 2 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) s,
      ‖T'.sepVec (m - 1) u‖ ≤ T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) *
        T'.gaugeL Cn (m - 1) := by
    intro m hm hmk u hu
    have hmono' := (stateR_transport _ hloc Cn T T' k hrun.1 hD.state).1.t_mono
    have htin : T'.pl.tIn (m - 1) ≤ T'.pl.tIn m := by
      unfold Tower.TowerData.tIn
      exact hmono'.monotoneOn (by simp only [Set.mem_ofPred_eq]; omega)
          (by simp only [Set.mem_ofPred_eq]; omega) (by omega)
    exact ((hrec s ⟨htks, le_rfl⟩).2.2.1 (m - 1) (by omega) (by omega)).sep u
        ⟨htin.trans hu.1, hu.2⟩ hu.1
  have hstretch : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) (T'.pl.t k),
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N m ≤ ‖T'.pl.xi m u‖ ∧
      ‖T'.pl.xi m u‖ ≤ 6.5 * T'.pl.N m / T'.pl.psi0 m := by
    intro m hm hmk u hu
    exact rInputsRing_at_ofPDE_aux_stretch T' Cr m s (hPDE s ⟨htks, le_rfl⟩ m hm hmk) u ⟨hu.1,
        hu.2.trans (htk.le.trans htks)⟩
  have hnodeC1 : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ s →
      ContDiffOn ℝ 1 (T'.node m) (Icc (T'.pl.tIn m) s) :=
    fun m hm _ ↦ (hreg.nodes m hm).of_le (by simp)
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hApl
      hD.state.1.t_mono
  have hNK := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD1 : T'.dTot 0 s ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 :=
    (hrec s ⟨htks, le_rfl⟩).2.2.2.2.2.2.2.1
  have hsmall1 : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ g.R₀ / 20 ∧
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ g.r₀ / 2 := by
    have hP : T'.pl.P 1 = T.pl.P 1 := (hsc 1 hk).2.2.1
    have hN : T'.pl.N 1 = T.pl.N 1 := (hsc 1 hk).2.2.2.1
    have hNeq : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hNpos : 0 < (T.pl.P 1).N := by unfold Layer.LayerParams.N; positivity
    have h := rInputsRing_at_ofPDE_aux_offsmall (T.pl.P 1).β_pos (T.pl.P 1).β_le hNpos
        (hNeq ▸ (hD.absRing 1 le_rfl hk).2.1)
    rw [hD.kgeom.1, hD.kgeom.2] at h
    unfold Tower.TowerData.betaL Tower.TowerData.gaugeL Layer.LayerParams.gauge
    rw [hN, hP, hNeq]
    exact ⟨h.1, h.2⟩
  have hxcont : ContinuousOn T'.xcDot (Icc 0 s) := hNK.centre_cont
  have hdmono : ∀ u ∈ Icc 0 s, T'.dTot 0 u ≤ T'.dTot 0 s := by
    intro u hu
    unfold Tower.TowerData.dTot
    refine intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2 ?_ ?_
    · exact Filter.Eventually.of_forall fun x ↦ norm_nonneg _
    · have h0s : (0 : ℝ) ≤ s := hu.1.trans hu.2
      exact (hxcont.norm.mono (Set.uIcc_of_le h0s).subset).intervalIntegrable
  have hsiteD : ∀ u ∈ Icc 0 s, ‖T'.xc u‖ ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 := by
    intro u hu
    have hC1 : ContDiffOn ℝ 1 T'.xc (Icc 0 u) :=
      (hreg.site.of_le (by simp)).mono (Icc_subset_Icc_right hu.2)
    have h := (site_within_dTot T' u hu.1 hB.xc_zero hC1).1
    exact h.trans ((hdmono u hu).trans hD1)
  have hsite : ∀ u ∈ Icc 0 s, ‖T'.xc u‖ ≤ g.r₀ / 2 := fun u hu ↦ (hsiteD u hu).trans hsmall1.2
  have hsteer : ∀ u ∈ Icc 0 s, HasFDerivAt (T'.vStS u) ((deriv T'.pl.ψ u) • Tower.Jop) 0 := by
    intro u hu
    have hst : T'.SteerAlongRun η s := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact rInputsRing_at_ofPDE_aux_steer T' η s hst u hu (hsite u hu)
  have hR0 := g.R₀_pos
  have hcore : ∀ u ∈ Icc 0 s, HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.xc u) ∧
      ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ u → HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.node m u) := by
    intro u hu
    have hxc : ‖T'.xc u‖ ≤ g.R₀ / 20 := (hsiteD u hu).trans hsmall1.1
    refine ⟨rInputsRing_at_ofPDE_aux_coreAt T' Cn b hB _ (by linarith), fun m hm htin ↦ ?_⟩
    have hnode : T'.node m u = T'.xc u + T'.nodeRel m u := by unfold Tower.TowerData.nodeRel; abel
    have hoff : ‖T'.nodeRel m u‖ ≤ g.R₀ / 10 := by
      rcases Nat.eq_zero_or_pos m with h0 | hm1
      · subst h0
        have hd := ((hrec s ⟨htks, le_rfl⟩).2.2.2.2.2.1).dist u ⟨hu.1, hu.2⟩
        linarith [hsmall1.1]
      · rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
        · have hd := ((hrec s ⟨htks, le_rfl⟩).2.2.1 m hm1 (by omega)).dist u ⟨htin, hu.2⟩
          have hP : T'.pl.P m = T.pl.P m := (hsc m (by omega)).2.2.1
          have hN : T'.pl.N m = T.pl.N m := (hsc m (by omega)).2.2.2.1
          have hNeq : T.pl.N m = (T.pl.P m).N := by
            unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
          have hNpos : 0 < (T.pl.P m).N := by unfold Layer.LayerParams.N; positivity
          have h := (rInputsRing_at_ofPDE_aux_offsmall (T.pl.P m).β_pos (T.pl.P m).β_le hNpos
            (hNeq ▸ (hD.absRing m hm1 (by omega)).2.1)).1
          rw [hD.kgeom.2] at h
          have : T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m ≤ g.R₀ / 20 := by
            unfold Tower.TowerData.betaL Tower.TowerData.gaugeL Layer.LayerParams.gauge;
                rw [hN, hP, hNeq]; exact h
          exact (hd.trans this).trans (by linarith)
        · have hmk1 : m = k + 1 := le_antisymm hm hmk
          subst hmk1
          have htk' : T.pl.t k ≤ u := by
            have : T'.pl.tIn (k + 1) = T'.pl.t k := by unfold Tower.TowerData.tIn; simp
            rw [← htk, ← this]; exact htin
          exact hcoreNew u ⟨htk', hu.2⟩
    have hlt : ‖T'.node m u‖ < g.R₀ / 2 := by
      rw [hnode]
      have := norm_add_le (T'.xc u) (T'.nodeRel m u)
      linarith
    exact rInputsRing_at_ofPDE_aux_coreAt T' Cn b hB _ hlt
  have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
    stateR_transport _ hloc Cn T T' k hrun.1 hD.state
  have hlay : ∀ m, 1 ≤ m → m ≤ k →
      T'.gaugeL Cn m ^ 5 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) ≤ 2e-13 ∧
      s - T'.pl.tIn m ≤ T'.gaugeL Cn m ∧ κc ≤ T'.gaugeL Cn m ∧ 1 ≤ T'.gaugeL Cn m ∧
      0 < T'.pl.N m ∧ 1 ≤ T'.pl.Aflat m ∧ T'.pl.tIn m ≤ T'.pl.t m := by
    intro m hm hmk
    have hP : T'.pl.P m = T.pl.P m := (hsc m hmk).2.2.1
    have hN : T'.pl.N m = T.pl.N m := (hsc m hmk).2.2.2.1
    have hNeq : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hNpos : 0 < (T.pl.P m).N := by unfold Layer.LayerParams.N; positivity
    have habs := (hD.absRing m hm hmk).2.1
    rw [hNeq] at habs
    obtain ⟨-, hL⟩ := rInputsRing_of_run_aux_Nge (T.pl.P m).β_pos (T.pl.P m).β_le hNpos habs
    obtain ⟨hera, hκ, hP1⟩ :=
      rInputsRing_at_ofPDE_aux_era T' Cr Cn hCr m s (hPDE s ⟨htks, le_rfl⟩ m hm hmk)
    have hgP : T'.gaugeL Cn m = Tower.gaugeP (Cn (T.pl.P m).β) (T.pl.P m).N := by
      unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge Tower.gaugeP; rw [hP]
    have h13 := habs.abs13
    have hnum := rInputsRing_at_ofPDE_aux_num (T.pl.P m).β (T'.gaugeL Cn m) (T.pl.P m).N
        (T.pl.P m).β_pos (T.pl.P m).β_le
      hP1 hNpos hL (by rw [hgP]; exact h13)
    have htin : T'.pl.tIn m ≤ T'.pl.t m := by
      unfold Tower.TowerData.tIn
      exact hS'.1.t_mono.monotoneOn (by simp only [Set.mem_ofPred_eq]; omega)
          (by simpa using hmk) (by omega)
    refine ⟨?_, hera, hκ, hP1, by rw [hN, hNeq]; exact hNpos,
        rInputsRing_at_ofPDE_aux_aflat1 T' Cn k hS'.1 m hmk, htin⟩
    rw [hN, hP, hNeq]; exact hnum
  have hpark : ∀ n, 1 ≤ n → n ≤ k → 0 ≤ T.pl.growth n (T.pl.t n) ∧
      T.pl.growth n (T.pl.t n) * (T.pl.P n).thetaSeed ≤ 64 * (T.pl.P n).thetaPark := by
    intro n hn hnk
    obtain ⟨-, -, -, -, -, -, -, hwin⟩ := hD.state.2.birth n hn hnk
    have hNp : 0 < (T.pl.P n).N := by unfold Layer.LayerParams.N; positivity
    have hpk : 0 ≤ (T.pl.P n).thetaPark := by
      unfold Layer.LayerParams.thetaPark; exact Real.rpow_nonneg hNp.le _
    have hg0 : 0 ≤ T.pl.growth n (T.pl.t n) := by
      exact (Real.exp_pos _).le.trans hwin.1
    have hhi : T.pl.growth n (T.pl.t n) * (T.pl.P n).thetaSeed ≤ 64 * (T.pl.P n).thetaPark := by
      linarith
    exact ⟨hg0, hhi⟩
  have hmu : ∀ u ∈ Icc (T.pl.t k) s, T'.muBar u ≤ 7e-9 := by
    intro u hu
    have hu0 : u ∈ Icc (0 : ℝ) s :=
      ⟨by linarith [hD.state.1.t_zero ▸
           (hD.state.1.t_mono.monotoneOn (by simp) (by simp) (Nat.zero_le k) : T.pl.t 0 ≤ T.pl.t k),
           hu.1], hu.2⟩
    set D₁ := T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 with hD₁
    have hC1 : ContDiffOn ℝ 1 T'.xc (Icc 0 u) :=
      (hreg.site.of_le (by simp)).mono (Icc_subset_Icc_right hu.2)
    have hrc : |T'.rc u - g.r₀| ≤ D₁ :=
      (site_within_dTot T' u hu0.1 hB.xc_zero hC1).2.trans ((hdmono u hu0).trans hD1)
    have hr0 := g.r₀_pos
    have hD₁lt : D₁ < g.r₀ := by linarith [hsmall1.2]
    have hrcpos : 0 < T'.rc u := by have := (abs_le.1 hrc).1; linarith [hsmall1.2]
    have hμ := (mu_le_muBar T' u D₁ hrcpos hrc hD₁lt).2
    obtain ⟨hnum, -, hκ, hP1, hNpos, _, -⟩ := hlay 1 le_rfl hk
    have hP : T'.pl.P 1 = T.pl.P 1 := (hsc 1 hk).2.2.1
    have hN : T'.pl.N 1 = T.pl.N 1 := (hsc 1 hk).2.2.2.1
    have hσeq : T'.pl.sigmaFlat 1 = T.pl.sigmaFlat 1 := (hsc 1 hk).2.2.2.2.2.2.2.1
    set P := T'.gaugeL Cn 1 with hPdef
    set N := T'.pl.N 1 with hNdef
    set β := (T'.pl.P 1).β with hβdef
    have hβpos : 0 < β := (T'.pl.P 1).β_pos
    have hβle : β ≤ 1 / 80 := (T'.pl.P 1).β_le
    have hNeq : N = (T'.pl.P 1).N := by
      rw [hNdef]; unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hlog1 : 1 ≤ Real.log N := by
      obtain ⟨R, -, -, Kc', hRH, -, -⟩ := hPDE s ⟨htks, le_rfl⟩ 1 le_rfl hk
      have := hRH.gauge.N_ge; rw [← hNeq] at this
      rw [Real.le_log_iff_exp_le hNpos]; exact this
    have hPr : T'.gaugeL Cn 1 ≤ P := le_of_eq hPdef.symm
    have hPr0 : 0 ≤ T'.gaugeL Cn 1 := by rw [← hPdef]; linarith
    have hr0inv : g.r₀⁻¹ ≤ P := by
      obtain ⟨-, -, -, -, hr1, -⟩ := hD.basesmall
      rw [← hN] at hr1
      have hC1' : 1 ≤ Cn β := by
        have h1 := hD.cg β hβpos hβle; have h2 := hD.cn β
        have : (0 : ℝ) < 8 / β := by positivity
        linarith
      have : Real.log N ≤ P := by
        rw [hPdef]; unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge; rw [← hNeq, ← hβdef]
        calc Real.log N = Real.log N ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ Real.log N ^ Cn β := Real.rpow_le_rpow_of_exponent_le hlog1 hC1'
      exact hr1.trans this
    have hσ : T'.pl.sigmaFlat 1 ≤ 1910 * N ^ (β / 2) * P := by
      obtain ⟨hg0, hup⟩ := hpark 1 le_rfl hk
      have hNT : T.pl.N 1 = N := hN.symm
      have hNeT : Real.exp 1 ≤ T.pl.N 1 := by rw [hNT]; exact (Real.le_log_iff_exp_le hNpos).1 hlog1
      obtain ⟨hρ, hψpos⟩ := rInputsRing_of_run_aux_rho _ T Cn k hD.state 1 le_rfl
          hk hNeT hg0 hup
      have hγ := hgauge 1 le_rfl hk
      have hβT : (T.pl.P 1).β = β := by rw [hβdef, hP]
      have hPT : Real.log (T.pl.N 1) ^ Cn (T.pl.P 1).β = P := by
        rw [hPdef]; unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge; rw [hNT, hNeq, hP, hβT]
      rw [hPT] at hγ
      rw [hβT, hNT] at hρ
      have hA0 : T.pl.Aflat 0 = T.pl.base.A0 :=
        TowerEstimates.TowerData.schedule_prefix_aux_aflat0 T.pl
      have hbase : T'.pl.base = T.pl.base := hApl.base
      have hnorm : κc * T.pl.base.A0 = 1e5 := by rw [← hbase]; exact hB.normalisation
      have hA0pos : 0 < T.pl.Aflat 0 := hD.state.1.Aflat_pos 0 (by omega)
      have hNβ : 0 ≤ N ^ β := (Real.rpow_pos_of_pos hNpos _).le
      have hρ' : T.pl.Aflat 1 ≤ (364.8 * N ^ β / T.pl.psi0 1) * T.pl.Aflat 0 := by
        unfold Tower.TowerData.rho at hρ; rwa [Nat.sub_self, div_le_iff₀ hA0pos] at hρ
      have hq : 364.8 * N ^ β / T.pl.psi0 1 ≤ 36.48 * N ^ β * P := by
        have : 364.8 * N ^ β / T.pl.psi0 1 = 36.48 * N ^ β * (10 / T.pl.psi0 1) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hγ (by positivity)
      have hκ0 : 0 ≤ κc := hD.kpos.le
      have hκA : κc * T.pl.Aflat 1 ≤ 3.648e6 * (N ^ β * P) := by
        have h1 : T.pl.Aflat 1 ≤ (36.48 * N ^ β * P) * T.pl.Aflat 0 :=
          hρ'.trans (mul_le_mul_of_nonneg_right hq hA0pos.le)
        have h2 := mul_le_mul_of_nonneg_left h1 hκ0
        calc κc * T.pl.Aflat 1 ≤ κc * ((36.48 * N ^ β * P) * T.pl.Aflat 0) := h2
          _ = 36.48 * (N ^ β * P) * (κc * T.pl.Aflat 0) := by ring
          _ = 3.648e6 * (N ^ β * P) := by rw [hA0, hnorm]; ring
      have hσT : T'.pl.sigmaFlat 1 = Real.sqrt (κc * T.pl.Aflat 1) := by rw [hσeq]; rfl
      rw [hσT]
      have hbig : κc * T.pl.Aflat 1 ≤ (1910 * N ^ (β / 2) * P) ^ 2 := by
        have hsq : (N ^ (β / 2)) ^ 2 = N ^ β := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
        have hPP : P ≤ P ^ 2 := by nlinarith
        calc κc * T.pl.Aflat 1 ≤ 3.648e6 * (N ^ β * P) := hκA
          _ ≤ 3648100 * (N ^ β * P ^ 2) := by nlinarith [mul_le_mul_of_nonneg_left hPP hNβ]
          _ = (1910 * N ^ (β / 2) * P) ^ 2 := by rw [← hsq]; ring
      calc Real.sqrt (κc * T.pl.Aflat 1) ≤
            Real.sqrt ((1910 * N ^ (β / 2) * P) ^ 2) := Real.sqrt_le_sqrt hbig
        _ = 1910 * N ^ (β / 2) * P := Real.sqrt_sq (by positivity)
    have hsp := hspeed u hu0
    have hden : g.r₀ / 2 ≤ g.r₀ - D₁ := by linarith [hsmall1.2]
    have hXX : 0 ≤ N ^ (-2 + 2 * β) := (Real.rpow_pos_of_pos hNpos _).le
    have hS0 : 0 ≤ 16 * N ^ (-2 + 2 * β) * T'.gaugeL Cn 1 ^ 2 := by positivity
    have hμ2 : T'.muBar u ≤ (16 * N ^ (-2 + 2 * β) * T'.gaugeL Cn 1 ^ 2) / (g.r₀ / 2) :=
      hμ.trans (div_le_div₀ hS0 hsp (by positivity) hden)
    have hkey : 16 * N ^ (-2 + 2 * β) * T'.gaugeL Cn 1 ^ 2 ≤ 3820 * (P ^ 2 * N ^ (-2 + 2 * β)) := by
      linarith
    have hfin : (16 * N ^ (-2 + 2 * β) * T'.gaugeL Cn 1 ^ 2) / (g.r₀ / 2) ≤ 7e-9 := by
      have heq : (16 * N ^ (-2 + 2 * β) * T'.gaugeL Cn 1 ^ 2) / (g.r₀ / 2) =
          (16 * N ^ (-2 + 2 * β) * T'.gaugeL Cn 1 ^ 2) * 2 * g.r₀⁻¹ := by ring
      rw [heq]
      have h1 : (16 * N ^ (-2 + 2 * β) * T'.gaugeL Cn 1 ^ 2) * 2 * g.r₀⁻¹ ≤
          (3820 * (P ^ 2 * N ^ (-2 + 2 * β))) * 2 * P :=
        mul_le_mul (mul_le_mul_of_nonneg_right hkey (by norm_num)) hr0inv (by positivity)
          (by positivity)
      have h2 : P ^ 2 * N ^ (-2 + 2 * β) * P ≤ P ^ 5 * N ^ (-2 + 2 * β) := by
        have : P ^ 3 ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num)
        nlinarith
      nlinarith [hnum]
    exact hμ2.trans hfin
  have hoffSmall : ∀ m, 1 ≤ m → m ≤ k →
      T'.gaugeL Cn m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m) *
        (s - T'.pl.t m) ≤ 5e-8 ∧
      T'.gaugeL Cn m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m) *
          (3.3 * T'.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T'.pl.Aflat m)) *
            (s - T'.pl.t m) ≤ 1e-9 ∧
      T'.gaugeL Cn m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m) ≤ 1e-8 := by
    intro m hm hmk
    obtain ⟨hnum, hera, hκ, hP1, hNpos, hA1, htin⟩ := hlay m hm hmk
    set P := T'.gaugeL Cn m
    set X := T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β)
    have hX : 0 ≤ X := (Real.rpow_pos_of_pos hNpos _).le
    have hdur : s - T'.pl.t m ≤ P := by linarith
    have hdur0 : 0 ≤ s - T'.pl.t m ∨ s - T'.pl.t m < 0 := le_or_gt 0 _
    have hP3 : P * (X * P) ≤ P ^ 5 * X := by
      have : P ^ 2 ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num)
      nlinarith
    have hPX0 : 0 ≤ P * (X * P) := by positivity
    have hF : 3.3 * T'.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T'.pl.Aflat m) ≤ 3.4 * P := by
      have hA0 : 0 < T'.pl.Aflat m := by linarith
      have he : (0.999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by
        have := Real.add_one_le_exp (-(1e-6 : ℝ)); linarith
      have hden : 0 < Real.exp (-(1e-6 : ℝ)) * T'.pl.Aflat m := by positivity
      rw [div_le_iff₀ hden]
      have hσ : T'.pl.sigmaFlat m ≤ P * T'.pl.Aflat m := by
        unfold Tower.TowerData.sigmaFlat
        have hκA : κc * T'.pl.Aflat m ≤ P * T'.pl.Aflat m := mul_le_mul_of_nonneg_right hκ hA0.le
        have hPA : 1 ≤ P * T'.pl.Aflat m := by nlinarith
        have h1 : κc * T'.pl.Aflat m ≤ (P * T'.pl.Aflat m) ^ 2 := by nlinarith
        calc Real.sqrt (κc * T'.pl.Aflat m) ≤
              Real.sqrt ((P * T'.pl.Aflat m) ^ 2) := Real.sqrt_le_sqrt h1
          _ = P * T'.pl.Aflat m := Real.sqrt_sq (by positivity)
      have hσ0' : 0 ≤ T'.pl.sigmaFlat m := Real.sqrt_nonneg _
      calc 3.3 * T'.pl.sigmaFlat m ≤ 3.3 * (P * T'.pl.Aflat m) := by linarith
        _ ≤ 3.4 * P * (0.999 * T'.pl.Aflat m) := by nlinarith
        _ ≤ 3.4 * P * (Real.exp (-(1e-6 : ℝ)) * T'.pl.Aflat m) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right he hA0.le
    refine ⟨?_, ?_, by linarith⟩
    · rcases hdur0 with _ | h0
      · calc P * (X * P) * (s - T'.pl.t m) ≤ P * (X * P) * P := mul_le_mul_of_nonneg_left hdur hPX0
          _ ≤ P ^ 5 * X := by have : P ^ 3 ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num); nlinarith
          _ ≤ 5e-8 := by linarith
      · have : P * (X * P) * (s - T'.pl.t m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hPX0 h0.le
        linarith
    · rcases hdur0 with h0 | h0
      · have hF0 : 0 ≤ 3.3 * T'.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T'.pl.Aflat m) := by
          have : 0 ≤ T'.pl.sigmaFlat m := Real.sqrt_nonneg _
          positivity
        calc P * (X * P) * (3.3 * T'.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T'.pl.Aflat m)) *
              (s - T'.pl.t m)
            ≤ P * (X * P) * (3.4 * P) * P := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hF hPX0) hdur h0 (by positivity)
          _ = 3.4 * (P ^ 4 * X) := by ring
          _ ≤ 3.4 * (P ^ 5 * X) := by
              have : P ^ 4 ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num)
              nlinarith
          _ ≤ 1e-9 := by linarith
      · have hF0 : 0 ≤ P * (X * P) *
            (3.3 * T'.pl.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T'.pl.Aflat m)) := by
          have : 0 ≤ T'.pl.sigmaFlat m := Real.sqrt_nonneg _
          positivity
        have := mul_nonpos_of_nonneg_of_nonpos hF0 h0.le
        linarith
  obtain ⟨C, hR, hCb⟩ := rInputsRing_of_run (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) hloc K NStar Cr
      Cd Cn Cε En Nrow
    (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext Λnext aPrevNext c s hD hrun hB haman
      hrec hcls hmonoPDE
    1e-5 (by norm_num) hkin hwf hmu hgauge hcore hnodeOff hhess hsteer hnodeC1 hstretch hhessPar
      hsepOff hlinH2R hmuDiffR hoffH2 hoffAng
    hoffSmall
  exact ⟨C, 1e-5, hR, hCb⟩

/-- The layer velocity `uL (m - 1)` is the difference `Vlt m - Vlt (m - 1)`. -/
private theorem uL_hessian_near_node_aux_diff (T' : TowerData g κc Pr) (m : ℕ)
    (hm : 1 ≤ m) (u : ℝ) :
    T'.pl.uL (m - 1) u = fun x ↦ T'.Vlt m u x - T'.Vlt (m - 1) u x := by
  funext x
  unfold TowerData.Vlt
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show k + 1 - 1 = k by omega, Finset.sum_range_succ]
  abel

/-- Hessian of a layer velocity near the node: if `Vlt m` and `Vlt (m - 1)` have `C²` bounds `Kc.P`,
`Kc'.P` near their nodes, then `uL (m - 1)` is twice differentiable on the ball of radius `r` with
Hessian at most `8 Kc.P³ + 8 Kc'.P³`. -/
theorem uL_hessian_near_node (T' : TowerData g κc Pr) (m : ℕ) (hm : 2 ≤ m) (s a r : ℝ)
    {R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m s)} {Kc : Layer.S4Const} {Np Cg : ℝ}
    (hRH : Layer.RecipeHyp (T'.pl.P m) R Kc Np Cg)
    {R' : Layer.NodeRecipeKin κc (T'.pl.P (m - 1)).M (T'.nbg (m - 1) s)}
    {Kc' : Layer.S4Const} {Np' Cg' : ℝ}
    (hRH' : Layer.RecipeHyp (T'.pl.P (m - 1)) R' Kc' Np' Cg')
    (ha : T'.pl.tIn m ≤ a) (ha' : T'.pl.tIn (m - 1) ≤ a)
    (hr : ∀ u ∈ Icc a s, ∀ x ∈ Metric.ball (0 : R2) r,
      (‖x - T'.nodeRel m u‖ < 2 ∧ x - T'.nodeRel m u ∈ Ring3D.halfPlane (3 * g.r₀ / 4)) ∧
      (‖x - T'.nodeRel (m - 1) u‖ < 2 ∧ x - T'.nodeRel (m - 1) u ∈
        Ring3D.halfPlane (3 * g.r₀ / 4))) :
    ∀ u ∈ Icc a s, ∀ x ∈ Metric.ball (0 : R2) r,
      DifferentiableAt ℝ (T'.pl.uL (m - 1) u) x ∧
      DifferentiableAt ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.pl.uL (m - 1) u)) x‖ ≤ 8 * Kc.P ^ 3 + 8 * Kc'.P ^ 3 := by
  intro u hu x hx
  have hP0 : 0 ≤ Kc.P := le_trans zero_le_one Kc.P_one
  have hP0' : 0 ≤ Kc'.P := le_trans zero_le_one Kc'.P_one
  have hA : ∀ y ∈ Metric.ball (0 : R2) r, DifferentiableAt ℝ (T'.Vlt m u) y ∧
      DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) y ∧
      ‖fderiv ℝ (T'.Vlt m u) y‖ ≤ 4 * Kc.P ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) y‖ ≤
        8 * Kc.P ^ 3 := by
    intro y hy
    exact uL_hessian_near_node_aux_C2win T' m s a ha hRH le_rfl hP0 (r := ‖y‖)
      (fun u' hu' z hz ↦ (hr u' hu' z (by
        rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_closedBall, dist_zero_right] at hz
        exact lt_of_le_of_lt hz (by rwa [Metric.mem_ball, dist_zero_right] at hy))).1) u hu y
      (by rw [Metric.mem_closedBall, dist_zero_right])
  have hB : ∀ y ∈ Metric.ball (0 : R2) r, DifferentiableAt ℝ (T'.Vlt (m - 1) u) y ∧
      DifferentiableAt ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) y ∧
      ‖fderiv ℝ (T'.Vlt (m - 1) u) y‖ ≤ 4 * Kc'.P ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) y‖ ≤
        8 * Kc'.P ^ 3 := by
    intro y hy
    exact uL_hessian_near_node_aux_C2win T' (m - 1) s a ha' hRH' le_rfl hP0' (r := ‖y‖)
      (fun u' hu' z hz ↦ (hr u' hu' z (by
        rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_closedBall, dist_zero_right] at hz
        exact lt_of_le_of_lt hz (by rwa [Metric.mem_ball, dist_zero_right] at hy))).2) u hu y
      (by rw [Metric.mem_closedBall, dist_zero_right])
  have hdiff := uL_hessian_near_node_aux_diff T' m (by omega) u
  have hopen : IsOpen (Metric.ball (0 : R2) r) := Metric.isOpen_ball
  have h1 : ∀ y ∈ Metric.ball (0 : R2) r,
      HasFDerivAt (T'.pl.uL (m - 1) u) (fderiv ℝ (T'.Vlt m u) y -
        fderiv ℝ (T'.Vlt (m - 1) u) y) y := by
    intro y hy
    rw [hdiff]
    exact (hA y hy).1.hasFDerivAt.sub (hB y hy).1.hasFDerivAt
  have hfdeq : fderiv ℝ (T'.pl.uL (m - 1) u) =ᶠ[nhds x] fun y ↦
      fderiv ℝ (T'.Vlt m u) y - fderiv ℝ (T'.Vlt (m - 1) u) y := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact (h1 y hy).fderiv
  have h2 : HasFDerivAt (fderiv ℝ (T'.pl.uL (m - 1) u))
      (fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x - fderiv ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x) x := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hfdeq
    exact (hA x hx).2.1.hasFDerivAt.sub (hB x hx).2.1.hasFDerivAt
  refine ⟨(h1 x hx).differentiableAt, h2.differentiableAt, ?_⟩
  rw [h2.fderiv]
  have hn1 : ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤ 8 * Kc.P ^ 3 := (hA x hx).2.2.2
  have hn2 : ‖fderiv ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x‖ ≤ 8 * Kc'.P ^ 3 := (hB x hx).2.2.2
  exact norm_sub_le_of_le (E := R2 →L[ℝ] R2 →L[ℝ] R2) (a₁ := fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x)
      (a₂ := fderiv ℝ (fderiv ℝ (T'.Vlt (m - 1) u)) x) hn1 hn2

/-- The map `innerSL` has norm at most 1. -/
theorem gamFlat_lipschitz_of_taylorTh_aux_innerSL_norm : ‖(innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [innerSL_apply_norm, one_mul]

/-- Every linear functional on `R2` is the inner product with the vector of its values on the
basis. -/
theorem gamFlat_lipschitz_of_taylorTh_aux_repr (L : R2 →L[ℝ] ℝ) :
    L = (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) ((L (e 0)) • e 0 + (L (e 1)) • e 1) := by
  ext v
  rw [innerSL_apply_apply, linearForm_apply_eq_coord L v]
  simp [e, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- From the Taylor bounds of the swirl near the node, `GamFlat m u` is `C²` on the ball of radius
`ρ` and its Hessian is Lipschitz with constant `8 Kc.P⁴`. -/
theorem gamFlat_lipschitz_of_taylorTh (T' : TowerData g κc Pr) (m : ℕ) (s a ρ : ℝ)
    {R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m s)} {Kc : Layer.S4Const} {Nprev Cg : ℝ}
    (hRH : Layer.RecipeHyp (T'.pl.P m) R Kc Nprev Cg) (ha : T'.pl.tIn m ≤ a)
    (hr : ∀ u ∈ Icc a s, ∀ x ∈ Metric.ball (0 : R2) ρ,
      ‖x - T'.nodeRel m u‖ < 2 ∧ x - T'.nodeRel m u ∈ Ring3D.halfPlane (3 * g.r₀ / 4)) :
    ∀ u ∈ Icc a s, ContDiffOn ℝ 2 (T'.GamFlat m u) (Metric.ball (0 : R2) ρ) ∧
      ∀ x ∈ Metric.ball (0 : R2) ρ, ∀ y ∈ Metric.ball (0 : R2) ρ,
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) x - fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) y‖ ≤
          (8 * Kc.P ^ 4) * ‖x - y‖ := by
  intro u hu
  have huE : u ∈ Icc (T'.pl.tIn m) s := ⟨ha.trans hu.1, hu.2⟩
  set B := T'.nbg m s
  set nR := T'.nodeRel m u
  set gT : R2 → ℝ := B.Th u
  set Uo : Set R2 := Ring3D.halfPlane (3 * g.r₀ / 4) with hUo
  have hUopen : IsOpen Uo := Ring3D.s_cyl_4_aux_ce_open _
  have hmin : min u s = u := min_eq_left huE.2
  have hmax : max (min u s) (T'.pl.tIn m) = u := by rw [hmin]; exact max_eq_left huE.1
  have hTz : ∀ z, gT z = T'.GamFlat m u (nR + z) := by
    intro z
    change T'.GamFlat m (min u s) (T'.nodeRel m (max (min u s) (T'.pl.tIn m)) + z) = _
    rw [hmax, hmin]
  have hG : T'.GamFlat m u = fun z ↦ gT (z - nR) := by cas
  have hsm := hRH.wf.smoothTh_slab
  have hgs : ContDiffOn ℝ 4 gT Uo := by
    have h1 : ContDiffOn ℝ 4 (fun z : R2 ↦ ((u, z) : ℝ × R2)) Uo :=
      contDiffOn_const.prodMk contDiffOn_id
    exact (hsm.of_le (by norm_cast)).comp h1 (fun z hz ↦ ⟨huE, hz⟩)
  set S : Set R2 := Uo ∩ Metric.ball (0 : R2) 2
  have hSopen : IsOpen S := hUopen.inter Metric.isOpen_ball
  have hSconv : Convex ℝ S := by
    refine Convex.inter ?_ (convex_ball _ _)
    have : Uo = (fun x : R2 ↦ x 1) ⁻¹' Set.Ioi (-(3 * g.r₀ / 4)) := by rfl
    rw [this]
    exact (convex_Ioi _).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  have hgsS : ContDiffOn ℝ 4 gT S := hgs.mono Set.inter_subset_left
  have hmemS : ∀ x ∈ Metric.ball (0 : R2) ρ, x - nR ∈ S := fun x hx ↦
    ⟨(hr u hu x hx).2, by rw [Metric.mem_ball, dist_zero_right]; exact (hr u hu x hx).1⟩
  have hpre : IsOpen {z : R2 | z - nR ∈ S} := hSopen.preimage (continuous_id.sub continuous_const)
  have hGs : ContDiffOn ℝ 4 (T'.GamFlat m u) {z : R2 | z - nR ∈ S} := by
    rw [hG]; exact hgsS.comp (contDiffOn_id.sub contDiffOn_const) (fun z hz ↦ hz)
  refine ⟨(hGs.of_le (by norm_num)).mono (fun x hx ↦ hmemS x hx), ?_⟩
  set V : R2 → R2 := fun z ↦ (fderiv ℝ gT z (e 0)) • e 0 + (fderiv ℝ gT z (e 1)) • e 1 with hV
  have hVi : ∀ i : Fin 2, (fun z ↦ V z i) = fun z ↦ fderiv ℝ gT z (e i) := by
    intro i; funext z; fin_cases i <;> simp [hV, e]
  have hpdC : ∀ i : Fin 2, ContDiffOn ℝ 3 (fun z ↦ fderiv ℝ gT z (e i)) S := fun i ↦
    (hgsS.fderiv_of_isOpen (m := 3) hSopen (by norm_num)).clm_apply contDiffOn_const
  have hVC : ContDiffOn ℝ 3 V S :=
    ((hpdC 0).smul contDiffOn_const).add ((hpdC 1).smul contDiffOn_const)
  have hkmax : 3 ≤ (T'.pl.P m).m0 + 2 + ((T'.pl.P m).M + 1) * (2 * (T'.pl.P m).M + 2) := by
    nlinarith
  have hP0 : 0 ≤ Kc.P := le_trans zero_le_one Kc.P_one
  have hb2 : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ 8 * Kc.P ^ 4 := by
    intro z hz
    refine olderBackground_C2_near_site_aux_opnorm2 hSopen hz hVC (by positivity) fun i j l ↦ ?_
    rw [hVi i]
    have h1 := hRH.taylorTh u huE 3 hkmax
    exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (by positivity) h1 [l, j, i]
        (by simp) z hz.2
  have hVd : ∀ z ∈ S, DifferentiableAt ℝ V z := fun z hz ↦
    (hVC.differentiableOn (by norm_num)).differentiableAt (hSopen.mem_nhds hz)
  have hVd2 : ∀ z ∈ S, DifferentiableAt ℝ (fderiv ℝ V) z := fun z hz ↦
    ((hVC.fderiv_of_isOpen (m := 2) hSopen (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hSopen.mem_nhds hz)
  have hMV : ∀ x' ∈ S, ∀ y' ∈ S, ‖fderiv ℝ V x' - fderiv ℝ V y'‖ ≤ 8 * Kc.P ^ 4 * ‖x' - y'‖ :=
    fun x' hx' y' hy' ↦
    hSconv.norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ hVd2 z hz) hb2 hy' hx'
  have hgd : ∀ z ∈ S, DifferentiableAt ℝ gT z := fun z hz ↦
    (hgsS.differentiableOn (by norm_num)).differentiableAt (hSopen.mem_nhds hz)
  have hfeq : ∀ z ∈ S, fderiv ℝ gT z = (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) (V z) := fun z _ ↦ by
    rw [gamFlat_lipschitz_of_taylorTh_aux_repr (fderiv ℝ gT z)]
  have hH : ∀ z ∈ S, fderiv ℝ (fderiv ℝ gT) z =
      (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ).comp (fderiv ℝ V z) := by
    intro z hz
    have hev : fderiv ℝ gT =ᶠ[nhds z] fun z' ↦ (innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ) (V z') := by
      filter_upwards [hSopen.mem_nhds hz] with z' hz'
      exact hfeq z' hz'
    rw [hev.fderiv_eq]
    exact ((innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ).hasFDerivAt.comp z (hVd z hz).hasFDerivAt).fderiv
  have hLipT : ∀ x' ∈ S, ∀ y' ∈ S, ‖fderiv ℝ (fderiv ℝ gT) x' - fderiv ℝ (fderiv ℝ gT) y'‖ ≤
      8 * Kc.P ^ 4 * ‖x' - y'‖ := by
    intro x' hx' y' hy'
    rw [hH x' hx', hH y' hy', ← ContinuousLinearMap.comp_sub]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖(innerSL ℝ : R2 →L[ℝ] R2 →L[ℝ] ℝ)‖ * ‖fderiv ℝ V x' - fderiv ℝ V y'‖ ≤
          1 * (8 * Kc.P ^ 4 * ‖x' - y'‖) :=
          mul_le_mul gamFlat_lipschitz_of_taylorTh_aux_innerSL_norm (hMV x' hx' y' hy')
            (norm_nonneg _) zero_le_one
      _ = 8 * Kc.P ^ 4 * ‖x' - y'‖ := one_mul _
  have hgd2 : ∀ z ∈ S, DifferentiableAt ℝ (fderiv ℝ gT) z := fun z hz ↦
    ((hgsS.fderiv_of_isOpen (m := 3) hSopen (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hSopen.mem_nhds hz)
  have hfd : ∀ z, z - nR ∈ S → HasFDerivAt (T'.GamFlat m u) (fderiv ℝ gT (z - nR)) z := by
    intro z hz
    rw [hG]
    have h1 := (hgd (z - nR) hz).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const nR)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1
  have hD2 : ∀ x ∈ Metric.ball (0 : R2) ρ, fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) x =
      fderiv ℝ (fderiv ℝ gT) (x - nR) := by
    intro x hx
    have hxS := hmemS x hx
    have hfdeq : fderiv ℝ (T'.GamFlat m u) =ᶠ[nhds x] fun z ↦ fderiv ℝ gT (z - nR) := by
      filter_upwards [hpre.mem_nhds (show x ∈ {z : R2 | z - nR ∈ S} from hxS)] with z hz
      exact (hfd z hz).fderiv
    have hfd2 : HasFDerivAt (fderiv ℝ (T'.GamFlat m u)) (fderiv ℝ (fderiv ℝ gT) (x - nR)) x := by
      refine HasFDerivAt.congr_of_eventuallyEq ?_ hfdeq
      have h1 := (hgd2 (x - nR) hxS).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const nR)
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1
    exact hfd2.fderiv
  intro x hx y hy
  rw [hD2 x hx, hD2 y hy]
  have h := hLipT (x - nR) (hmemS x hx) (y - nR) (hmemS y hy)
  rwa [show x - nR - (y - nR) = x - y by abel] at h

/-- Hessian of the swirl along the node segment: with a Lipschitz Hessian of constant `LΓ` and the
budget `gaugeL En m + LΓ ‖nodeRel m u‖ ≤ gaugeL Cn m`, the Hessian of `GamFlat m u` on the segment
from `0` to the node offset is at most `gaugeL Cn m`. -/
theorem gamFlat_hessian_at_growing_node (T' : TowerData g κc Pr) (Cn En : ℝ → ℝ)
    (m : ℕ) (a s ρ LΓ : ℝ)
    (hΓ0 : ∀ u ∈ Icc a s, ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) 0‖ ≤ T'.gaugeL En m)
    (hΓ : ∀ u ∈ Icc a s, ContDiffOn ℝ 2 (T'.GamFlat m u) (Metric.ball (0 : R2) ρ) ∧
      ∀ x ∈ Metric.ball (0 : R2) ρ, ∀ y ∈ Metric.ball (0 : R2) ρ,
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) x - fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) y‖ ≤
          LΓ * ‖x - y‖)
    (hoff : ∀ u ∈ Icc a s, ‖T'.nodeRel m u‖ < ρ)
    (hbudget : ∀ u ∈ Icc a s, T'.gaugeL En m + LΓ * ‖T'.nodeRel m u‖ ≤ T'.gaugeL Cn m) :
    ∀ u ∈ Icc a s, ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
      DifferentiableAt ℝ (T'.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) x‖ ≤ T'.gaugeL Cn m := by
  intro u hu x hx
  obtain ⟨hC2, hLip⟩ := hΓ u hu
  set F := T'.GamFlat m u
  set v := T'.nodeRel m u
  set ρ' := ρ
  have hvρ : ‖v‖ < ρ := hoff u hu
  have hρ0 : 0 < ρ := (norm_nonneg v).trans_lt hvρ
  have hB : IsOpen (Metric.ball (0 : R2) ρ) := Metric.isOpen_ball
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) ρ := Metric.mem_ball_self hρ0
  have hvB : v ∈ Metric.ball (0 : R2) ρ := by rwa [Metric.mem_ball, dist_zero_right]
  have hseg : segment ℝ 0 v ⊆ Metric.ball (0 : R2) ρ := (convex_ball 0 ρ).segment_subset h0 hvB
  have hxB : x ∈ Metric.ball (0 : R2) ρ := hseg hx
  have hdF : DifferentiableAt ℝ F x :=
    ((hC2.differentiableOn (by norm_num)) x hxB).differentiableAt (hB.mem_nhds hxB)
  have hg1 : ContDiffOn ℝ 1 (fderiv ℝ F) (Metric.ball 0 ρ) := hC2.fderiv_of_isOpen hB (by norm_num)
  have hdF' : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hg1.differentiableOn (by norm_num)) x hxB).differentiableAt (hB.mem_nhds hxB)
  refine ⟨hdF, hdF', ?_⟩
  have hxn : ‖x - 0‖ ≤ ‖v‖ := by
    rw [sub_zero]
    obtain ⟨a', b', ha', hb', hab', rfl⟩ := hx
    rw [smul_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb']
    calc b' * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  have hstep : ‖fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ F) 0‖ ≤ LΓ * ‖x - 0‖ := hLip x hxB 0 h0
  have hfin : LΓ * ‖x - 0‖ ≤ LΓ * ‖v‖ := by
    by_cases hL : 0 ≤ LΓ
    · exact mul_le_mul_of_nonneg_left hxn hL
    · push Not at hL
      by_cases hv0 : v = 0
      · have hx0 : x = 0 := by
          obtain ⟨a', b', -, -, -, rfl⟩ := hx; rw [hv0]; simp
        rw [hx0, hv0]; simp
      · have hvn : 0 < ‖v - 0‖ := by rw [sub_zero]; exact norm_pos_iff.mpr hv0
        have hc : 0 ≤ LΓ * ‖v - 0‖ :=
          le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ F) v - fderiv ℝ (fderiv ℝ F) 0))
              (hLip v hvB 0 h0)
        nlinarith
  calc ‖fderiv ℝ (fderiv ℝ F) x‖
      ≤ ‖fderiv ℝ (fderiv ℝ F) 0‖ + ‖fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ F) 0‖ := by
        have := norm_add_le (fderiv ℝ (fderiv ℝ F) 0) (fderiv ℝ (fderiv ℝ F) x -
            fderiv ℝ (fderiv ℝ F) 0)
        rwa [add_sub_cancel] at this
    _ ≤ T'.gaugeL En m + LΓ * ‖v‖ := add_le_add (hΓ0 u hu) (hstep.trans hfin)
    _ ≤ T'.gaugeL Cn m := hbudget u hu

/-- The operator norm of a linear map on `R2` is at most the sum of the norms of its values on the
basis. -/
private theorem gamFlat_C21_of_rows_s_cyl_7_aux_opNorm_basis {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (T : R2 →L[ℝ] F) : ‖T‖ ≤ ‖T (EuclideanSpace.single 0 (1 : ℝ))‖ +
      ‖T (EuclideanSpace.single 1 (1 : ℝ))‖ :=
  T.norm_le_sum_norm_apply_single.trans_eq (Fin.sum_univ_two _)

/-- On an open set, the first and second derivatives of a `C^∞` function are `C^∞`. -/
private theorem gamFlat_C21_of_rows_s_cyl_7_aux_smooth12 {V : Set R2} (hV : IsOpen V) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) :
    ContDiffOn ℝ ∞ (fderiv ℝ f) V ∧ ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) V := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) V := hf.fderiv_of_isOpen hV (by simp)
  exact ⟨h1, h1.fderiv_of_isOpen hV (by simp)⟩

/-- On an open set, second iterated partial derivatives are entries of the Hessian. -/
private theorem gamFlat_C21_of_rows_s_cyl_7_aux_pd2 {V : Set R2} (hV : IsOpen V) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f V)
    {x : R2} (hx : x ∈ V) (i j : Fin 2) :
    iteratedPartialDeriv [i, j] f x = (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ)))
      (EuclideanSpace.single j (1 : ℝ)) := by
  obtain ⟨h1, -⟩ := gamFlat_C21_of_rows_s_cyl_7_aux_smooth12 hV hf
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h1.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp
      x hd.hasFDerivAt
  change fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ))) x
      (EuclideanSpace.single i (1 : ℝ)) = _
  rw [h2.fderiv]
  rfl

/-- On an open set, third iterated partial derivatives are entries of the third derivative. -/
private theorem gamFlat_C21_of_rows_s_cyl_7_aux_pd3 {V : Set R2} (hV : IsOpen V) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f V)
    {x : R2} (hx : x ∈ V) (i j l : Fin 2) :
    iteratedPartialDeriv [i, j, l] f x =
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single j (1 : ℝ))) (EuclideanSpace.single l (1 : ℝ)) := by
  let i1 : NormedAddCommGroup (R2 →L[ℝ] ℝ) := inferInstance
  let i2 : NormedSpace ℝ (R2 →L[ℝ] ℝ) := inferInstance
  let i3 : NormedAddCommGroup (R2 →L[ℝ] (R2 →L[ℝ] ℝ)) := inferInstance
  let i4 : NormedSpace ℝ (R2 →L[ℝ] (R2 →L[ℝ] ℝ)) := inferInstance
  obtain ⟨-, h2⟩ := gamFlat_C21_of_rows_s_cyl_7_aux_smooth12 hV hf
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    (h2.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have heq : iteratedPartialDeriv [j, l] f =ᶠ[𝓝 x] fun y ↦
      (fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single j (1 : ℝ)))
      (EuclideanSpace.single l (1 : ℝ)) :=
    Filter.eventuallyEq_of_mem (hV.mem_nhds hx) fun y hy ↦
      gamFlat_C21_of_rows_s_cyl_7_aux_pd2 hV hf hy j l
  have hA : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single j (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ (R2 →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x)) x :=
    (ContinuousLinearMap.apply ℝ (R2 →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp
      x hd.hasFDerivAt
  have h3 : HasFDerivAt (fun y ↦
      (fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single j (1 : ℝ))) (EuclideanSpace.single l (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).comp
        ((ContinuousLinearMap.apply ℝ (R2 →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x))) x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).hasFDerivAt.comp x hA
  change fderiv ℝ (iteratedPartialDeriv [j, l] f) x (EuclideanSpace.single i (1 : ℝ)) = _
  rw [heq.fderiv_eq, h3.fderiv]
  rfl

/-- On an open convex set, `cnormOn V 3 f ≤ M` gives `‖D² f‖ ≤ 4 M` and a Lipschitz Hessian with
constant `8 M`. -/
private theorem gamFlat_C21_of_rows_s_cyl_7_aux_hessian_of_cnormOn (V : Set R2) (hV : IsOpen V)
    (hVc : Convex ℝ V)
    (f : R2 → ℝ) (hf : ContDiffOn ℝ ∞ f V) (M : ℝ) (hM : 0 ≤ M)
    (h3 : Analysis.cnormOn V 3 f ≤ ENNReal.ofReal M) :
    (∀ x ∈ V, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 4 * M) ∧
    (∀ x ∈ V, ∀ y ∈ V, ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ 8 * M * ‖x - y‖) := by
  let i1 : NormedAddCommGroup (R2 →L[ℝ] ℝ) := inferInstance
  let i2 : NormedSpace ℝ (R2 →L[ℝ] ℝ) := inferInstance
  let i3 : NormedAddCommGroup (R2 →L[ℝ] (R2 →L[ℝ] ℝ)) := inferInstance
  let i4 : NormedSpace ℝ (R2 →L[ℝ] (R2 →L[ℝ] ℝ)) := inferInstance
  have hw : ∀ w : List (Fin 2), w.length ≤ 3 → ∀ x ∈ V, |iteratedPartialDeriv w f x| ≤ M :=
    fun w hw x hx ↦ Evolution.abs_iterPartial_le_of_cnormOn hM h3 w hw x hx
  obtain ⟨-, hs2⟩ := gamFlat_C21_of_rows_s_cyl_7_aux_smooth12 hV hf
  have hH : ∀ x ∈ V, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 4 * M := by
    intro x hx
    have hij : ∀ i j : Fin 2, |(fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single j (1 : ℝ))| ≤ M := by
      intro i j
      rw [← gamFlat_C21_of_rows_s_cyl_7_aux_pd2 hV hf hx i j]
      exact hw [i, j] (by simp) x hx
    have hi : ∀ i : Fin 2, ‖fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ))‖ ≤ 2 * M := by
      intro i
      calc ‖fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ))‖
          ≤ ‖(fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ)))
            (EuclideanSpace.single 0 (1 : ℝ))‖ +
            ‖(fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ)))
            (EuclideanSpace.single 1 (1 : ℝ))‖ :=
            gamFlat_C21_of_rows_s_cyl_7_aux_opNorm_basis _
        _ ≤ M + M := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact add_le_add (hij i 0) (hij i 1)
        _ = 2 * M := by ring
    calc ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single 0 (1 : ℝ))‖ +
          ‖fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single 1 (1 : ℝ))‖ :=
          gamFlat_C21_of_rows_s_cyl_7_aux_opNorm_basis _
      _ ≤ 2 * M + 2 * M := add_le_add (hi 0) (hi 1)
      _ = 4 * M := by ring
  have hD : ∀ z ∈ V, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) z :=
    fun z hz ↦ (hs2.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
  have hT : ∀ z ∈ V, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ 8 * M := by
    intro z hz
    set D := fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z with hDdef
    have hijl : ∀ i j l : Fin 2,
        |((D (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single j (1 : ℝ)))
        (EuclideanSpace.single l (1 : ℝ))| ≤ M := by
      intro i j l
      rw [hDdef, ← gamFlat_C21_of_rows_s_cyl_7_aux_pd3 hV hf hz i j l]
      exact hw [i, j, l] (by simp) z hz
    have hij : ∀ i j : Fin 2,
        ‖(D (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single j (1 : ℝ))‖ ≤ 2 * M := by
      intro i j
      calc ‖(D (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single j (1 : ℝ))‖
          ≤ ‖((D (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single j (1 : ℝ)))
            (EuclideanSpace.single 0 (1 : ℝ))‖ +
            ‖((D (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single j (1 : ℝ)))
            (EuclideanSpace.single 1 (1 : ℝ))‖ :=
            gamFlat_C21_of_rows_s_cyl_7_aux_opNorm_basis _
        _ ≤ M + M := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact add_le_add (hijl i j 0) (hijl i j 1)
        _ = 2 * M := by ring
    have hi : ∀ i : Fin 2, ‖D (EuclideanSpace.single i (1 : ℝ))‖ ≤ 4 * M := by
      intro i
      calc ‖D (EuclideanSpace.single i (1 : ℝ))‖ ≤
            ‖(D (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single 0 (1 : ℝ))‖ +
            ‖(D (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single 1 (1 : ℝ))‖ :=
            gamFlat_C21_of_rows_s_cyl_7_aux_opNorm_basis _
        _ ≤ 2 * M + 2 * M := add_le_add (hij i 0) (hij i 1)
        _ = 4 * M := by ring
    calc ‖D‖ ≤ ‖D (EuclideanSpace.single 0 (1 : ℝ))‖ +
          ‖D (EuclideanSpace.single 1 (1 : ℝ))‖ := gamFlat_C21_of_rows_s_cyl_7_aux_opNorm_basis _
      _ ≤ 4 * M + 4 * M := add_le_add (hi 0) (hi 1)
      _ = 8 * M := by ring
  refine ⟨hH, fun x hx y hy ↦ ?_⟩
  exact hVc.norm_image_sub_le_of_norm_fderiv_le hD hT hy hx

/-- Seen from the node, the swirl of the node background is `GamFlat m u` shifted by the node
offset, `GamFlat m u` is `C^∞` on the ball of radius `R₀ / 8`, and the Hessians match under the
shift. -/
private theorem gamFlat_C21_of_rows_s_asm_4_aux_node_frame (T' : TowerData g κc Pr) {Cg : ℝ → ℝ}
    (hB : T'.BaseOKRing Cg b) (m : ℕ) (s u : ℝ)
    (hu : u ∈ Icc (T'.pl.tIn m) s)
    (hθ : ∀ i, i < m → ContDiff ℝ ∞ (T'.pl.θL i u))
    (hxc : ‖T'.xc u‖ ≤ g.R₀ / 4) :
    (∀ y, (T'.nbg m s).Th u y = T'.GamFlat m u (T'.nodeRel m u + y)) ∧
    ContDiffOn ℝ ∞ (T'.GamFlat m u) (Metric.ball (0 : R2) (g.R₀ / 8)) ∧
    (∀ x, fderiv ℝ (fderiv ℝ ((T'.nbg m s).Th u)) x =
      fderiv ℝ (fderiv ℝ (T'.GamFlat m u)) (T'.nodeRel m u + x)) := by
  have ha : ∀ y, (T'.nbg m s).Th u y = T'.GamFlat m u (T'.nodeRel m u + y) := by
    intro y
    change T'.GamFlat m (min u s) (T'.nodeRel m (max (min u s) (T'.pl.tIn m)) + y) = _
    rw [min_eq_left hu.2, max_eq_left hu.1]
  have hfun : (T'.nbg m s).Th u = fun y ↦ T'.GamFlat m u (T'.nodeRel m u + y) := funext ha
  refine ⟨ha, ?_, ?_⟩
  · have hG : T'.GamFlat m u = fun x ↦ T'.GamBarS u x + ∑ i ∈ Finset.range m, T'.pl.θL i u x := by
      rfl
    rw [hG]
    have hconst : ∀ x ∈ Metric.ball (0 : R2) (g.R₀ / 8), T'.GamBarS u x = b.Gbar0 := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hn : ‖T'.xc u + x‖ ≤ g.R₀ / 2 := by
        have := norm_add_le (T'.xc u) x; have := g.one_le_R₀; linarith
      change T'.GamBar (T'.xc u + x) = b.Gbar0
      rw [hB.GamBar_eq]
      change b.Gbar0 * b.η ‖T'.xc u + x‖ = b.Gbar0
      rw [b.η_one _ hn, mul_one]
    have h1 : ContDiffOn ℝ ∞ (T'.GamBarS u) (Metric.ball (0 : R2) (g.R₀ / 8)) :=
      contDiffOn_const.congr hconst
    have h2 : ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ Finset.range m, T'.pl.θL i u x) :=
      ContDiff.sum fun i hi ↦ hθ i (Finset.mem_range.1 hi)
    exact h1.add h2.contDiffOn
  · intro x
    rw [hfun]
    have h1 : fderiv ℝ (fun y ↦ T'.GamFlat m u (T'.nodeRel m u + y)) = fun y ↦
        fderiv ℝ (T'.GamFlat m u) (T'.nodeRel m u + y) := by
      funext y; exact fderiv_comp_add_left _
    rw [h1]
    exact fderiv_comp_add_left _

/-- Under the base conditions the base temperature layer is `C^∞` in space. -/
private theorem gamFlat_C21_of_rows_s_asm_4_aux_theta0_smooth (T' : TowerData g κc Pr) {Cg : ℝ → ℝ}
    (hB : T'.BaseOKRing Cg b) (u : ℝ)
    (hu : 0 ≤ u) : ContDiff ℝ ∞ (T'.pl.θL 0 u) := by
  have hL0 := (hB.layer0 u hu).1
  have hfun : T'.pl.θL 0 u = fun x ↦ T'.pl.base.Theta0 *
      Real.sin (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 u) x + T'.basePhaseOff u)) *
        Pr.f (b.ell0⁻¹ • (T'.xc u + x)) := by
    funext x
    have h := hL0 (T'.xc u + x)
    simp only [add_sub_cancel_left] at h
    exact h
  rw [hfun]
  have hF : ContDiff ℝ ∞ (fun x : R2 ↦ Pr.f (b.ell0⁻¹ • (T'.xc u + x))) :=
    Pr.hf.smooth.smooth.comp ((contDiff_const.add contDiff_id).const_smul b.ell0⁻¹)
  have hX : ContDiff ℝ ∞ (fun x : R2 ↦
      T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 u) x + T'.basePhaseOff u)) :=
    contDiff_const.mul ((contDiff_const.inner ℝ contDiff_id).add contDiff_const)
  exact (contDiff_const.mul (Real.contDiff_sin.comp hX)).mul hF

/-- The flat swirl of the child is `C^{2,1}` near its node: on the ball of radius twice the node
offset scale, its Hessian is Lipschitz with constant `8 (log (N (k + 1)) ^ Cr β)⁴`, given the
background rows. -/
theorem gamFlat_C21_of_rows (steer : TowerData g κc Pr → ℝ → Prop) (Cr Cn Nrow : ℝ → ℝ)
    (hrows : BackgroundGaugeRowsRing g κc Pr K hK χ₀ hχ steer b Cr Nrow)
    (T' : TowerData g κc Pr) (k : ℕ) (s : ℝ)
    (hante : T'.RowAnteRing K hK χ₀ hχ steer Cr Cn Nrow b k (k + 1) s)
    (hρ : 2 * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1)) ≤
      min 1 (g.R₀ / 8)) :
    (∀ u ∈ Icc (T'.pl.tIn (k + 1)) s,
      ‖fderiv ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) 0‖ ≤
        4 * (Real.log (T'.pl.N (k + 1)) ^ Cr (T'.pl.P (k + 1)).β) ^ 4) ∧
    (∀ u ∈ Icc (T'.pl.tIn (k + 1)) s,
      ContDiffOn ℝ 2 (T'.GamFlat (k + 1) u)
        (Metric.ball (0 : R2) (2 *
          (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1)))) ∧
      ∀ x ∈ Metric.ball (0 : R2) (2 *
        (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1))),
      ∀ y ∈ Metric.ball (0 : R2) (2 *
        (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1))),
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) x -
          fderiv ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) y‖ ≤
          (8 * (Real.log (T'.pl.N (k + 1)) ^ Cr (T'.pl.P (k + 1)).β) ^ 4) * ‖x - y‖) := by
  classical
  obtain ⟨hC1, -, -⟩ := hrows T' Cn k (k + 1) s hante
  obtain ⟨h1m, hBOK, _, hβ0, hβ1, htIn0, _, ⟨hL2, _, _, _, _, _, _, _⟩, _, _, hA4, _, _,
    _, _, _, _, hnodeRel, _, _, hxcR, _, _, _⟩ := hante
  set X : ℝ := T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1)
  set P : ℝ := Real.log (T'.pl.N (k + 1)) ^ Cr (T'.pl.P (k + 1)).β
  have hρ1 : 2 * X ≤ 1 := hρ.trans (min_le_left _ _)
  have hρR : 2 * X ≤ g.R₀ / 8 := hρ.trans (min_le_right _ _)
  have hNeq : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by rfl
  have hNpos : 0 < T'.pl.N (k + 1) := by rw [hNeq]; exact Real.exp_pos _
  have hlogpos : 0 < Real.log (T'.pl.N (k + 1)) := by linarith
  have hG0 : 0 < T'.gaugeL Cn (k + 1) := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge; rw [← hNeq];
        exact Real.rpow_pos_of_pos hlogpos _
  have hX0 : 0 < X := mul_pos (Real.rpow_pos_of_pos hNpos _) hG0
  have hP0 : 0 ≤ P := Real.rpow_nonneg hlogpos.le _
  have hP4 : 0 ≤ P ^ 4 := pow_nonneg hP0 4
  have hkmax : 3 ≤ (T'.pl.P (k + 1)).m0 + 2 + ((T'.pl.P (k + 1)).M + 1) *
      (2 * (T'.pl.P (k + 1)).M + 2) := by
    have h2 : 2 ≤ ((T'.pl.P (k + 1)).M + 1) * (2 * (T'.pl.P (k + 1)).M + 2) := by
      nlinarith [Nat.zero_le (T'.pl.P (k + 1)).M]
    omega
  have key : ∀ u ∈ Icc (T'.pl.tIn (k + 1)) s,
      ‖fderiv ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) 0‖ ≤ 4 * P ^ 4 ∧
      ContDiffOn ℝ 2 (T'.GamFlat (k + 1) u) (Metric.ball (0 : R2) (2 * X)) ∧
      ∀ x ∈ Metric.ball (0 : R2) (2 * X), ∀ y ∈ Metric.ball (0 : R2) (2 * X),
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) x - fderiv ℝ (fderiv ℝ (T'.GamFlat (k + 1) u))
          y‖ ≤ (8 * P ^ 4) * ‖x - y‖ := by
    intro u hu
    have hu0 : 0 ≤ u := htIn0.trans hu.1
    have hθ : ∀ i, i < k + 1 → ContDiff ℝ ∞ (T'.pl.θL i u) := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; exact gamFlat_C21_of_rows_s_asm_4_aux_theta0_smooth b T' hBOK u hu0
      · exact (hA4 i hpos hi u hu).2.2.2.2.1
    obtain ⟨hTh, hsm, hshift⟩ :=
      gamFlat_C21_of_rows_s_asm_4_aux_node_frame b T' hBOK (k + 1) s u hu hθ (hxcR u ⟨hu0, hu.2⟩)
    set d : R2 := T'.nodeRel (k + 1) u with hddef
    have hd : ‖d‖ ≤ X := hnodeRel u hu
    set V : Set R2 := Metric.ball (-d) (2 * X) with hVdef
    have hVB2 : V ⊆ Metric.ball (0 : R2) 2 := by
      intro y hy
      rw [hVdef, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hy
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖y‖ = ‖(y + d) - d‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖y + d‖ + ‖d‖ := norm_sub_le _ _
        _ < 2 * X + X := add_lt_add_of_lt_of_le hy hd
        _ ≤ 2 := by linarith
    have hVcore : ∀ y ∈ V, d + y ∈ Metric.ball (0 : R2) (g.R₀ / 8) := by
      intro y hy
      rw [hVdef, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hy
      rw [Metric.mem_ball, dist_zero_right, add_comm]; linarith
    have hC3 : Analysis.cnormOn (Metric.ball (0 : R2) 2) 3 ((T'.nbg (k + 1) s).Th u) ≤
        ENNReal.ofReal (P ^ 4) := by
      have h := (hC1 u hu 3 hkmax).2.1
      exact h
    have hC3V : Analysis.cnormOn V 3 ((T'.nbg (k + 1) s).Th u) ≤ ENNReal.ofReal (P ^ 4) :=
      (Analysis.cnormOn_mono_set hVB2 3 _).trans hC3
    have hThfun : (T'.nbg (k + 1) s).Th u = fun y ↦ T'.GamFlat (k + 1) u (d + y) := funext hTh
    have hsmV : ContDiffOn ℝ ∞ ((T'.nbg (k + 1) s).Th u) V := by
      rw [hThfun]
      exact hsm.comp ((contDiff_const.add contDiff_id).contDiffOn) fun y hy ↦ hVcore y hy
    obtain ⟨hHess, hLip⟩ := gamFlat_C21_of_rows_s_cyl_7_aux_hessian_of_cnormOn V Metric.isOpen_ball
        (convex_ball _ _)
      ((T'.nbg (k + 1) s).Th u) hsmV (P ^ 4) hP4 hC3V
    have hmemV : ∀ x ∈ Metric.ball (0 : R2) (2 * X), x - d ∈ V := by
      intro x hx
      rw [hVdef, Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
      rwa [Metric.mem_ball, dist_zero_right] at hx
    have hHsite : ∀ x, fderiv ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) x =
        fderiv ℝ (fderiv ℝ ((T'.nbg (k + 1) s).Th u)) (x - d) := by
      intro x; rw [hshift (x - d), hddef, add_sub_cancel]
    refine ⟨?_, ?_, ?_⟩
    · rw [hHsite 0]
      exact hHess (0 - d) (hmemV 0 (Metric.mem_ball_self (by linarith)))
    · exact (hsm.of_le (by norm_cast)).mono (Metric.ball_subset_ball (by linarith))
    · intro x hx y hy
      rw [hHsite x, hHsite y]
      have h := hLip (x - d) (hmemV x hx) (y - d) (hmemV y hy)
      rwa [sub_sub_sub_cancel_right] at h
  exact ⟨fun u hu ↦ (key u hu).1, fun u hu ↦ (key u hu).2⟩

end Chain
end Tower
end EulerBlowup.Ring
