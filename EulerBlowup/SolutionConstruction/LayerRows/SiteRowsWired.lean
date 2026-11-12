/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.TimeRegLayer.LayerRows
import EulerBlowup.SolutionConstruction.LayerRows.BaseFields.BaseRows
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsAbsorb.OlderSums
import Mathlib.Analysis.Calculus.ContDiff.WithLp

import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsWired.Estimates
public import EulerBlowup.SolutionConstruction.LayerRows.SiteGradDisp.DisplacedSite

/-!
# Rows of the site displacement and gradient

Helpers for `siteRows_of_nodeRows_ring`: time rows of the displacement `siteD`, of the cross term
and of the gradient `siteG` at a site, first with abstract constants
(`siteRows_of_nodeRows_ring_s_pot_1_aux_rows`) and then wired to the constants of the tower
(`siteRows_of_nodeRows_ring_s_pot_1_aux_wired`), with the bounds on the older gradients
(`siteRows_of_nodeRows_ring_s_pot_1_aux_Golder_lt`,
`siteRows_of_nodeRows_ring_s_pot_1_aux_Golder_self`). The velocity difference bound, the bootstrap
and the fan weight estimates are in
`EulerBlowup.SolutionConstruction.LayerRows.SiteRowsWired.Estimates`.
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

/-- The fan weights increase with the stage index. -/
private theorem siteRows_of_nodeRows_ring_s_pot_1_aux_UfanMonoK (T : Tower.TowerData g κc Pr)
    (hψ : ∀ m, 0 < T.pl.psi0 (m + 1)) (hϖ : ∀ m, 0 < T.pl.varpiS m) {l k k' : ℕ}
    (hk : k' ≤ k) (a : ℕ) :
    T.pl.Ufan l k' a ≤ T.pl.Ufan l k a := by
  unfold Tower.TowerData.Ufan
  refine div_le_div_of_nonneg_right ?_ (hψ l).le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hk)
    fun m _ _ ↦ mul_nonneg (hψ m).le (pow_nonneg (hϖ m).le a)

/-- The scale `N^(-2+2β) P` is nonnegative and at most `min(1/8, R₀/16)`. -/
theorem siteRows_of_nodeRows_ring_s_pot_1_aux_delta0 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) :
    (∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k → ∀ s ∈ Icc (T.pl.tIn l) (T.pl.t (k + 1)),
      ‖T.nodeRel l s‖ ≤ T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l) ∧
    (∀ l, 1 ≤ l → T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l ≤ g.R₀ / 8 ∧
      T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l ≤ min (1 / 8) (g.R₀ / 16) ∧
      0 ≤ T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  refine ⟨fun k hk l hl hlk s hs ↦ ?_, fun l hl ↦ ?_⟩
  · have hI : T.pl.t (k + 1) ∈ T.pl.I k := ⟨(hSF.t_strictMono (Nat.lt_succ_self k)).le, le_rfl⟩
    exact (hT.older k hk _ hI l hl hlk).1.Lnode.dist s hs
  · have hmono := timeReg_layer_ampRows_ring_s_cyl_6_aux_scaleMono NStar Cr Cg K hK χ₀ hχ η T hT
        hΘ.nreg hΘ.crle hΘ.cg l hl
    have hcore := hΘ.core0
    have hℓ := b.ell0_le
    have hR16 : T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l ≤ g.R₀ / 16 := by linarith
    obtain ⟨hNe, -, -, hgauge, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle 1 le_rfl
    have hN1pos : 0 < T.pl.N 1 := lt_of_lt_of_le (Real.exp_pos 1) hNe
    have hN1ge1 : 1 ≤ T.pl.N 1 := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hβ1 : 0 < (T.pl.P 1).β := (T.pl.P 1).β_pos
    have hβ1' : (T.pl.P 1).β ≤ 1 / 80 := (T.pl.P 1).β_le
    have hS1 := (hT.state 1 le_rfl).1
    have hbase := hS1.S7_base
    have hN0 := hT.base.N0_ge
    have hsmall := hT.basesmall.1
    have h316 : (316 : ℝ) ≤ Real.sqrt (κc * T.pl.base.A0) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hN8 : (8 : ℝ) ≤ T.pl.N 1 := by
      have h1 : Real.log 8 ≤ Real.log (T.pl.N 1) := by
        have : Real.log 8 ≤ 8 := by cega
        linarith
      exact (Real.log_le_log_iff (by norm_num) hN1pos).1 h1
    have h1 : T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ≤ 1 / 8 := by
      unfold Tower.TowerData.gaugeL Tower.TowerData.betaL
      calc T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * (T.pl.P 1).gauge (Cg (T.pl.P 1).β)
          ≤ T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * T.pl.N 1 ^ ((T.pl.P 1).β / 4) :=
            mul_le_mul_of_nonneg_left hgauge (Real.rpow_nonneg hN1pos.le _)
        _ = T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β + (T.pl.P 1).β / 4) := by rw [← Real.rpow_add hN1pos]
        _ ≤ T.pl.N 1 ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1ge1 (by linarith)
        _ = (T.pl.N 1)⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 8 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hN8
    have h0 : 0 ≤ T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l := by
      obtain ⟨hNel, -, -, -, -, -⟩ :=
        Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle l hl
      have hNl : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNel
      unfold Tower.TowerData.gaugeL Tower.TowerData.betaL Layer.LayerParams.gauge
      have hNm : T.pl.N l = (T.pl.P l).N := by simp [Tower.TowerData.N, show l ≠ 0 by omega]
      exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hNl) _)
          (Real.rpow_nonneg (Real.log_nonneg (by rw [← hNm]; exact hNl)) _)
    refine ⟨by linarith [g.R₀_pos], le_min (hmono.trans h1) hR16, h0⟩

/-- The steering velocity vanishes at the centre on every stage. -/
theorem siteRows_of_nodeRows_ring_s_pot_1_aux_vSt0 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hxc : ∀ t ∈ Ico 0 T.pl.Tstar, ‖T.xc t‖ ≤ g.r₀ / 2) :
    ∀ k, 1 ≤ k → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), s < T.pl.Tstar → T.vSt s (T.xc s) = 0 := by
  intro k _ s hs hsT
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  refine nodeRelN_deriv_bound_s_cyl_7_aux_vSt0 NStar Cr Cg K hK χ₀ hχ η T hT hxc s ⟨?_, hsT⟩
  have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; exact this.trans hs.1

/-- The matrix entry `A ↦ (A e_c') c` is a continuous linear functional of norm at most `1`. -/
theorem siteRows_of_nodeRows_ring_s_pot_1_aux_entry (c c' : Fin 2) :
    ∃ ℓ : (R2 →L[ℝ] R2) →L[ℝ] ℝ, (∀ A : R2 →L[ℝ] R2, ℓ A = (A (e c')) c) ∧
    ∀ A : R2 →L[ℝ] R2, |ℓ A| ≤ ‖A‖ := by
  refine ⟨(EuclideanSpace.proj c).comp (ContinuousLinearMap.apply ℝ R2 (e c')),
      fun A ↦ rfl, fun A ↦ ?_⟩
  change |(A (e c')) c| ≤ ‖A‖
  have h1 : |(A (e c')) c| ≤ ‖A (e c')‖ := by
    have := PiLp.norm_apply_le (A (e c')) c; rwa [Real.norm_eq_abs] at this
  have h2 : ‖A (e c')‖ ≤ ‖A‖ * ‖(e c' : R2)‖ := A.le_opNorm _
  have h3 : ‖(e c' : R2)‖ = 1 := by simp [e]
  rw [h3, mul_one] at h2
  exact h1.trans h2

/-- The node background has flat amplitude `Aflat4 m`, rate `sqrt (κc Aflat4)` and frequency
`N sqrt (κc / Aflat4)`. -/
theorem siteRows_of_nodeRows_ring_s_pot_12_aux_hAf (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (m : ℕ) (hm : 1 ≤ m) (k₁ : ℕ) (hk₁ : m ≤ k₁) (t' : ℝ) (ht' : t' ∈ T.pl.I k₁) :
    (T.nbg m t').Aflat = T.pl.Aflat4 m ∧ (T.nbg m t').sigma κc = Real.sqrt (κc * T.pl.Aflat4 m) ∧
    (∀ N, (T.nbg m t').nu κc N = N * Real.sqrt (κc / T.pl.Aflat4 m)) := by
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  have hmono : Monotone T.pl.t := hsf.t_strictMono.monotone
  have hk1 : 1 ≤ k₁ := hm.trans hk₁
  have hred : T.StateRed Cg k₁ := (hT.state k₁ hk1).1
  have htIn0 : 0 ≤ T.pl.tIn m := by
    change 0 ≤ T.pl.t (m - 1); rw [← hsf.t_zero]; exact hmono (Nat.zero_le _)
  have htIn_le : T.pl.tIn m ≤ t' :=
    le_trans (show T.pl.t (m - 1) ≤ T.pl.t k₁ from hmono (by omega)) ht'.1
  have htInT : T.pl.tIn m < T.pl.Tstar :=
    lt_of_le_of_lt (show T.pl.t (m - 1) ≤ T.pl.t k₁ from hmono (by omega)) (hsf.t_lt k₁)
  have hc0 := hcore (T.pl.tIn m) htIn0 htInT
  have hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0 := by
    intro i hi
    obtain ⟨Cε, -, hjets⟩ := hT.jets
    exact (hjets i (T.pl.tIn m) (show T.pl.t i ≤ T.pl.t (m - 1) from hmono (by omega)) htInT).diffθ
  have hins : T.node m (T.pl.tIn m) = T.xc (T.pl.tIn m) := hred.node_ins m hm (by omega)
  exact Tower.K0e_nbg_Aflat T m t' htIn_le hc0.fderiv hc0.differentiableAt hdiff hins

/-- The displacement minus its shear part, its cross term and `siteG - Θ ξ` are smooth from the
birth of the layer. -/
theorem siteRows_of_nodeRows_ring_s_pot_12_aux_hDsm (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hconj : ∀ m, 1 ≤ m → ∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, ∀ s ∈ Icc (T.pl.tIn m) t',
      T.conjFactor m s = Real.exp ((T.nbg m t').imu s))
    (l : ℕ) (hl : 1 ≤ l) (k₁ : ℕ) (hlk : l ≤ k₁) (t' : ℝ) (ht' : t' ∈ T.pl.I k₁) :
    ContDiffOn ℝ ∞ (fun s ↦ SolutionConstruction.Reg.siteD T.pl l s -
      (T.conjFactor l s * T.pl.Omega l s) •
      Layer.shearCLM (T.pl.xi l s))
        (Icc (T.pl.tIn l) t') ∧
    ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)
        ((SolutionConstruction.Reg.siteD T.pl l s) (perp (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)))) (Icc
          (T.pl.tIn l) t') ∧
    ContDiffOn ℝ ∞ (fun s ↦ SolutionConstruction.Reg.siteG T.pl l s - T.pl.Theta l s • T.pl.xi l s)
      (Icc (T.pl.tIn l) t') := by
  have hl0 : l ≠ 0 := by omega
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  obtain ⟨hera, hfloor, hξs, hRhat, -, -⟩ :=
    fanBridge_kin_facts NStar Cr Cg K hK χ₀ hχ η T hT hΘ.core l k₁ hl hlk t' ht'
  have ht'le : t' ≤ T.pl.t (k₁ + 1) := ht'.2
  obtain ⟨hθcut, -, hucut⟩ :=
    fanBridge_layer_cut NStar Cr Cg thr4 Kc hKc hNring hΘ.cg K hK χ₀ hχ η hΘ.cutR
    T hT hΘ l hl (k₁ + 1) (by omega) (by omega)
  have hsubT : Icc (T.pl.tIn l) t' ⊆ Iic (T.pl.t (k₁ + 1)) := fun s hs ↦ hs.2.trans ht'le
  have hHP : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := Ring3D.s_cyl_4_aux_ce_open _
  have h0hp : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    change -(3 * g.r₀ / 4) < (0 : R2) 1
    have : 0 < g.r₀ := g.r₀_pos
    simp; linarith
  have huJ : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.uL l z.1 z.2 c)
      (Icc (T.pl.tIn l) t' ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    intro c
    refine ((hucut c).mono (Set.prod_mono hsubT le_rfl)).congr (fun z hz ↦ ?_)
    have h1 : T.pl.tIn l ≤ z.1 := (Set.mem_prod.1 hz).1.1
    simp [h1]
  have hθJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.θL l z.1 z.2)
      (Icc (T.pl.tIn l) t' ×ˢ (univ : Set R2)) := by
    refine (hθcut.mono (Set.prod_mono hsubT le_rfl)).congr (fun z hz ↦ ?_)
    have h1 : T.pl.tIn l ≤ z.1 := (Set.mem_prod.1 hz).1.1
    simp [h1]
  have hsiteD : ContDiffOn ℝ ∞ (fun s ↦ SolutionConstruction.Reg.siteD T.pl l s)
      (Icc (T.pl.tIn l) t') := by
    have h := timeReg_layer_ring_s_pot_12_aux_fderivSlice hera hHP h0hp
        (fun s x ↦ T.pl.uL l s x) huJ
    exact h.congr (fun s _ ↦ rfl)
  have hsiteG : ContDiffOn ℝ ∞ (fun s ↦ SolutionConstruction.Reg.siteG T.pl l s)
      (Icc (T.pl.tIn l) t') := by
    have h0 := timeReg_layer_ampRows_ring_s_pot_12_aux_pdSlice hera isOpen_univ (mem_univ (0 : R2))
        (fun s x ↦ T.pl.θL l s x) hθJ 0
    have h1 := timeReg_layer_ampRows_ring_s_pot_12_aux_pdSlice hera isOpen_univ (mem_univ (0 : R2))
        (fun s x ↦ T.pl.θL l s x) hθJ 1
    have h := (h0.smul (contDiffOn_const (c := (e 0 : R2)))).add
        (h1.smul (contDiffOn_const (c := (e 1 : R2))))
    exact h.congr (fun s _ ↦ rfl)
  have hRcol : ContDiffOn ℝ ∞ (fun s ↦ T.pl.Rhat l s (T.pl.tIn l) (e 0)) (Icc (T.pl.tIn l) t') :=
    (hRhat.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦
      ⟨hs, left_mem_Icc.2 hera.le⟩)).clm_apply contDiffOn_const
  have hgrowth : ContDiffOn ℝ ∞ (T.pl.growth l) (Icc (T.pl.tIn l) t') :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hRcol).congr
      (fun s _ ↦ rfl)
  have hwhat : ContDiffOn ℝ ∞ (T.pl.whatD l) (Icc (T.pl.tIn l) t') :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hRcol).congr
      (fun s _ ↦ rfl)
  have hramp : ContDiffOn ℝ ∞ (T.pl.ramp l) (Icc (T.pl.tIn l) t') := by
    have h : ContDiff ℝ ∞ (fun s ↦ Pr.wb (T.pl.N (l - 1) * (s - T.pl.tIn l))) :=
      Pr.hw.smooth.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)))
    exact h.contDiffOn.congr (fun s _ ↦ rfl)
  have hTheta : ContDiffOn ℝ ∞ (T.pl.Theta l) (Icc (T.pl.tIn l) t') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦
        Tower.TowerData.sgnAmp * (T.pl.ramp l s * (T.pl.P l).thetaSeed * T.pl.growth l s))
        (Icc (T.pl.tIn l) t') := contDiffOn_const.mul ((hramp.mul contDiffOn_const).mul hgrowth)
    exact h.congr (fun s _ ↦ by unfold Tower.TowerData.Theta; rw [ite_eq_right hl0])
  have hOmega : ContDiffOn ℝ ∞ (T.pl.Omega l) (Icc (T.pl.tIn l) t') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦
        Tower.TowerData.sgnAmp * (T.pl.nu l *
          (T.pl.ramp l s * (T.pl.P l).thetaSeed * T.pl.whatD l s)))
        (Icc (T.pl.tIn l) t') :=
          contDiffOn_const.mul (contDiffOn_const.mul ((hramp.mul contDiffOn_const).mul hwhat))
    exact h.congr (fun s _ ↦ by unfold Tower.TowerData.Omega; rw [ite_eq_right hl0])
  have hxi : ContDiffOn ℝ ∞ (T.pl.xi l) (Icc (T.pl.tIn l) t') :=
    hξs.const_smul (T.pl.N l)
  have hNm : T.pl.N l = (T.pl.P l).N := by unfold Tower.TowerData.N; rw [ite_eq_right hl0]
  have hxine : ∀ s ∈ Icc (T.pl.tIn l) t', T.pl.xi l s ≠ 0 := by
    intro s hs
    have hc0 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hne : T.pl.xiN l s ≠ 0 := norm_pos_iff.1 (hc0.trans_le (hfloor s hs))
    have hNpos : 0 < T.pl.N l := by rw [hNm]; exact Real.exp_pos _
    change T.pl.N l • T.pl.xiN l s ≠ 0
    exact smul_ne_zero hNpos.ne' hne
  obtain ⟨hshear, hunit, hperp⟩ := timeReg_layer_aux_smooth_shear (T.pl.xi l) hxi hxine
  have hk1 : 1 ≤ k₁ := hl.trans hlk
  obtain ⟨-, -, ⟨R, -, -, K₄, hH, -⟩, -, -⟩ := hT.older k₁ hk1 t' ht' l hl hlk
  have hmu : ContDiffOn ℝ ∞ (T.nbg l t').mu (Icc (T.pl.tIn l) t') := hH.coefSmooth.2.2
  have himu : ContDiffOn ℝ ∞ (T.nbg l t').imu (Icc (T.pl.tIn l) t') := by
    have h := nbg_kappaC_close_ring_aux_primitive (T.nbg l t').mu _ _ hera hmu
    exact h.congr (fun s _ ↦ rfl)
  have hcf : ContDiffOn ℝ ∞ (T.conjFactor l) (Icc (T.pl.tIn l) t') :=
    (himu.exp).congr (fun s hs ↦ hconj l hl k₁ hlk t' ht' s hs)
  refine ⟨hsiteD.sub ((hcf.mul hOmega).smul hshear), hunit.inner ℝ (hsiteD.clm_apply (hperp hunit)),
      hsiteG.sub (hTheta.smul hxi)⟩

/-- The two-term tail behind the strain and cross rows, each term converted by its own constant. -/
private theorem siteRows_of_nodeRows_ring_s_pot_1_aux_tail {X Na Nb ν₁ ν gr θP Θ U c₁ c₂ Y : ℝ}
    (hc₁ : X * Na ≤ c₁ * Nb * U) (hc₂ : Y ≤ c₂ * Real.exp (-2) * Nb) (hνe : ν₁ = ν) (hgr : gr ≤ |Θ|)
    (hθ : Real.exp (-2) * θP ≤ |Θ|) (hν : 0 ≤ ν) (hgr0 : 0 ≤ gr) (hθP : 0 ≤ θP) (hc₁0 : 0 ≤ c₁)
    (hc₂0 : 0 ≤ c₂) (hNb : 0 ≤ Nb) (hU : 0 ≤ U) :
    X * Na * (ν₁ * gr) + Y * (ν₁ * θP) * U ≤ (c₁ + c₂) * (Nb * (ν * |Θ|)) * U := by
  rw [hνe]
  have h₁ : X * Na * (ν * gr) ≤ (c₁ * Nb * U) * (ν * |Θ|) :=
    mul_le_mul hc₁ (mul_le_mul_of_nonneg_left hgr hν) (mul_nonneg hν hgr0) (by positivity)
  have h₂ : Y * (ν * θP) ≤ c₂ * Nb * (ν * |Θ|) :=
    calc Y * (ν * θP) ≤ c₂ * Real.exp (-2) * Nb * (ν * θP) := mul_le_mul_of_nonneg_right hc₂
          (mul_nonneg hν hθP)
      _ = c₂ * Nb * (ν * (Real.exp (-2) * θP)) := by ring
      _ ≤ c₂ * Nb * (ν * |Θ|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ hν) (mul_nonneg hc₂0 hNb)
  calc _ ≤ (c₁ * Nb * U) * (ν * |Θ|) + c₂ * Nb * (ν * |Θ|) *
        U := add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ hU)
    _ = _ := by ring

/-- The strain, cross and gradient-error rows at a site from the node rows, with abstract constants.
-/
private theorem siteRows_of_nodeRows_ring_s_pot_1_aux_rows (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (n : ℕ)
    (hNdispR : ∀ β : ℝ, 0 < β → NthrDispRing g K hK Pr Cr Cg χ₀ hχ β ≤ NStar β)
    (hAf : ∀ m, 1 ≤ m → ∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, (T.nbg m t').Aflat = T.pl.Aflat4 m)
    (hconj : ∀ m, 1 ≤ m → ∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, ∀ s ∈ Icc (T.pl.tIn m) t',
      T.conjFactor m s = Real.exp ((T.nbg m t').imu s))
    (Lf bbar : ℕ → ℝ)
    (hbg : ∀ m, 1 ≤ m → ∀ k₁, m ≤ k₁ →
      ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m (T.pl.t (k₁ + 1)))) (K₄ : Layer.S4Const),
        T.IsKinOnRing m (T.pl.t (k₁ + 1)) R →
        Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m (T.pl.t (k₁ + 1))) (T.pl.P m) K₄ →
        ∃ K₅ : Layer.S4Const, Layer.RecipeHyp (T.pl.P m) R K₅ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) ∧
        Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m (T.pl.t (k₁ + 1))) K₅ n (Lf m) ∧
        T.pl.N (m - 1) ≤ Lf m ∧
        (T.nbg m (T.pl.t (k₁ + 1))).tIn + (T.pl.N (m - 1))⁻¹ ≤ T.pl.manStart (m + 1) ∧ 0 ≤ bbar m ∧
        (∀ a ≤ n, ∀ s ∈ Icc (max (T.pl.manStart (m + 1)) (T.pl.t k₁)) (T.pl.t (k₁ + 1)),
          ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
            (Icc (max (T.pl.manStart (m + 1)) (T.pl.t k₁)) (T.pl.t (k₁ + 1))) s‖ ≤
            bbar m * Lf m ^ a) ∧
        (∀ s ∈ Icc (T.pl.manStart (m + 1)) (T.pl.t (k₁ + 1)),
          R.growth s * (T.pl.P m).thetaSeed ≤ |T.pl.Theta m s|))
    (CA : ℝ) (hCA : 0 ≤ CA)
    (hAgr : ∀ m, 1 ≤ m → ∀ k₁, m ≤ k₁ →
      ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m (T.pl.t (k₁ + 1)))) (K₄ : Layer.S4Const),
        T.IsKinOnRing m (T.pl.t (k₁ + 1)) R →
        Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m (T.pl.t (k₁ + 1))) (T.pl.P m) K₄ →
        ∀ s ∈ Icc (T.pl.manStart (m + 1)) (T.pl.t (k₁ + 1)),
          R.growth s * (T.pl.P m).thetaSeed * ‖R.xi (T.pl.P m).N s‖ ≤ CA * T.pl.Agrad m s ∧
          (T.pl.P m).thetaPark * (T.pl.P m).N ≤ CA * T.pl.Agrad m s)
    (KU : ℝ) (hKU : 1 ≤ KU)
    (hW : ∀ l, 1 ≤ l → ∀ k, l ≤ k → Kit.Weight.SubMult KU (T.pl.Ufan l k) ∧
      (∀ a, 0 ≤ T.pl.Ufan l k a) ∧ 1 ≤ T.pl.Ufan l k 0)
    (Cθ : ℕ → ℝ) (hCθ1 : ∀ l, 1 ≤ Cθ l)
    (hrateW : ∀ l, 1 ≤ l → ∀ k, l ≤ k → ∀ a ≤ n + 1,
      (Lf l + bbar l * (T.nbg l (T.pl.t (k + 1))).sigma κc) ^ a ≤ Cθ l * T.pl.Ufan l k a)
    (hdS : ∀ l, 1 ≤ l → ContDiffOn ℝ ∞ (T.nodeRel l) (Ici (T.pl.tIn l) ∩ Iio T.pl.Tstar))
    (δ δ₁ Cδ : ℕ → ℝ) (hδ0 : ∀ l, 1 ≤ l → 0 ≤ δ l) (hδ01 : ∀ l, 1 ≤ l → δ l ≤ δ₁ l)
    (hCδ0 : ∀ l, 0 ≤ Cδ l) (Mw : ℝ) (hMw : 1 ≤ Mw)
    (hδsmall : ∀ l, 1 ≤ l → δ l ≤ g.R₀ / 8 ∧ δ l ≤ min (1 / 8) (g.R₀ / 16) ∧
      δ₁ l ≤ Cδ l * (T.pl.P l).N ^ (-(2 : ℝ) + 4 * (T.pl.P l).β) *
        (T.pl.P l).gauge (Cg (T.pl.P l).β))
    (hd : ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k → n ≤ (T.pl.P l).m0 →
      (∀ s ∈ Icc (max (T.pl.manStart (l + 1)) (T.pl.t k)) (T.pl.t (k + 1)), ‖T.nodeRel l s‖ ≤ δ l) ∧
      (∀ a ≤ n + 1, ∀ s ∈ Icc (max (T.pl.manStart (l + 1)) (T.pl.t k)) (T.pl.t (k + 1)),
        ‖iteratedDerivWithin a (fun s ↦ -T.nodeRel l s)
          (Icc (max (T.pl.manStart (l + 1)) (T.pl.t k)) (T.pl.t (k + 1))) s‖ ≤
          δ₁ l * T.pl.Ufan l k a) ∧
      (∀ a ≤ n + 1, δ₁ l * T.pl.Ufan l k a ≤ Mw))
    (hDsm : ∀ l, 1 ≤ l → ∀ k₁, l ≤ k₁ → ∀ t' ∈ T.pl.I k₁, t' < T.pl.Tstar →
      ContDiffOn ℝ ∞ (fun s ↦ SolutionConstruction.Reg.siteD T.pl l s -
        (T.conjFactor l s * T.pl.Omega l s) •
        Layer.shearCLM (T.pl.xi l s)) (Icc (T.pl.tIn l) t') ∧
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)
        ((SolutionConstruction.Reg.siteD T.pl l s) (perp (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)))) (Icc
          (T.pl.tIn l) t') ∧
      ContDiffOn ℝ ∞ (fun s ↦ SolutionConstruction.Reg.siteG T.pl l s -
        T.pl.Theta l s • T.pl.xi l s)
        (Icc (T.pl.tIn l) t'))
    (hTst : ∀ k, T.pl.t (k + 1) < T.pl.Tstar) (htmono : ∀ k, T.pl.t k < T.pl.t (k + 1))
    (Cc1 Cc2 Cx1 Cx2 : ℝ) (hCc1 : 0 ≤ Cc1) (hCc2 : 0 ≤ Cc2) (hCx1 : 0 ≤ Cx1) (hCx2 : 0 ≤ Cx2)
    (hconv1 : ∀ l, 1 ≤ l → ∀ k, l ≤ k → n ≤ (T.pl.P l).m0 → ∀ j ≤ n + 1,
      (Lf l + bbar l * (T.nbg l (T.pl.t (k + 1))).sigma κc) ^ j * (T.pl.P l).N ^
        (-(13 / 8 * (T.pl.P l).β)) ≤
        Cc1 * T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) * T.pl.Ufan l k j)
    (hconv2 : ∀ l, 1 ≤ l → n ≤ (T.pl.P l).m0 → ∀ j ≤ n + 1,
      (1 + Cδ l) ^ (4 * n + 17) * (1 + Mw) ^ (n + 1) * Cθ l * KU ^ (4 * n + 18) *
        (δ₁ l * (T.pl.P l).N ^ ((1 : ℝ) + 9 / 8 * (T.pl.P l).β)) ≤
        Cc2 * Real.exp (-2) * T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)))
    (hconv1x : ∀ l, 1 ≤ l → ∀ k, l ≤ k → n ≤ (T.pl.P l).m0 → ∀ j ≤ n + 1,
      (Lf l + bbar l * (T.nbg l (T.pl.t (k + 1))).sigma κc) ^ j * (T.pl.P l).N ^
        (-(29 / 8 * (T.pl.P l).β)) ≤
        Cx1 * T.pl.N l ^ (-((3 / 2 + 2) * (T.pl.P l).β)) * T.pl.Ufan l k j)
    (hconv2x : ∀ l, 1 ≤ l → n ≤ (T.pl.P l).m0 → ∀ j ≤ n + 1,
      (1 + Cδ l) ^ (4 * n + 17) * (1 + Mw) ^ (n + 1) * Cθ l ^ 2 * KU ^ (4 * n + 19) *
        (δ₁ l * (T.pl.P l).N ^ ((1 : ℝ) + 9 / 8 * (T.pl.P l).β)) ≤
        Cx2 * Real.exp (-2) * T.pl.N l ^ (-((3 / 2 + 2) * (T.pl.P l).β)))
    (hθlow : ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
      ∀ u ∈ T.pl.I k, Real.exp (-2) * (T.pl.P l).thetaPark ≤ |T.pl.Theta l u|) :
    ∃ CD CX CG : ℝ, 0 ≤ CD ∧ 0 ≤ CX ∧ 0 ≤ CG ∧ ∀ k, 1 ≤ k →
      ∀ i ≤ n + 1, ∀ l, 1 ≤ l → l ≤ k → n ≤ (T.pl.P l).m0 →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar → T.pl.manStart (l + 1) ≤ t' →
            ‖iteratedDerivWithin i (fun s ↦
              SolutionConstruction.Reg.siteD T.pl l s - (T.conjFactor l s * T.pl.Omega l s) •
              Layer.shearCLM (T.pl.xi l s)) (Ici 0) t'‖ ≤
              CD * (T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) * (T.pl.nu l * |T.pl.Theta l t'|)) *
                T.pl.Ufan l k i ∧
            |iteratedDerivWithin i
                (fun s ↦ inner ℝ (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)
                  ((SolutionConstruction.Reg.siteD T.pl l s)
                    (perp (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)))) (Ici 0) t'| ≤
              CX * (T.pl.N l ^ (-((3 / 2 + 2) * (T.pl.P l).β)) * (T.pl.nu l * |T.pl.Theta l t'|)) *
                T.pl.Ufan l k i ∧
            ‖iteratedDerivWithin i (fun s ↦
                SolutionConstruction.Reg.siteG T.pl l s -
                  T.pl.Theta l s • T.pl.xi l s) (Ici 0) t'‖ ≤
              CG * (T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) * T.pl.Agrad l t') * T.pl.Ufan l k i := by
  refine ⟨Cc1 + Cc2, Cx1 + Cx2, (Cc1 + Cc2) * CA, add_nonneg hCc1 hCc2, add_nonneg hCx1 hCx2,
    mul_nonneg (add_nonneg hCc1 hCc2) hCA, ?_⟩
  intro k hk i hi l hl hlk hnm0 t' ht' _ hman
  set t'' : ℝ := T.pl.t (k + 1) with ht''
  have ht''I : t'' ∈ T.pl.I k := ⟨(htmono k).le, le_rfl⟩
  set p : Layer.LayerParams := T.pl.P l
  set B : Layer.NodeBackground g := T.nbg l t''
  set t₁ : ℝ := max (T.pl.manStart (l + 1)) (T.pl.t k)
  have ht₁t' : t₁ ≤ t' := max_le hman ht'.1
  have hβ : 0 < p.β := p.β_pos
  obtain ⟨R, hkin, hA, ⟨K₄, hRH, hGH⟩, -, htIn, hτ, hNeq, hν, -, hId⟩ :=
    timeReg_layer_ring_s_pot_12_aux_siteIdent NStar Cr Cg K hK χ₀ hχ η T hT l hl k hlk t'' ht''I
      (hAf l hl k hlk t'' ht''I)
  obtain ⟨K₅, hRH5, hBg, hNL, hwin, _, hgen, hgrowth⟩ := hbg l hl k hlk R K₄ hkin hRH hA hGH
  obtain ⟨hSub, hU0, hU1⟩ := hW l hl k hlk
  obtain ⟨hdn, hdr, hdW⟩ := hd k hk l hl hlk hnm0
  obtain ⟨hδ8, hδmin, hδC⟩ := hδsmall l hl
  have ht₁τ' : t₁ < t'' := lt_of_le_of_lt ht₁t' ht'.2
  have ht₁τ : t₁ < B.τ := by rw [hτ]; exact ht₁τ'
  have hwin' : B.tIn + (T.pl.N (l - 1))⁻¹ ≤ t₁ := hwin.trans (le_max_left _ _)
  have ht₁tIn : T.pl.tIn l ≤ t₁ := by
    rw [← htIn]
    have : 0 ≤ (T.pl.N (l - 1))⁻¹ := by
      have :=
        (le_trans (le_trans (by norm_num) hRH.gauge.Nprev.1) (le_refl _) : (1 : ℝ) ≤ T.pl.N (l - 1))
      positivity
    linarith [le_max_left (T.pl.manStart (l + 1)) (T.pl.t k)]
  have hwinI : Icc t₁ B.τ ⊆ Icc (T.pl.tIn l) t'' := by rw [hτ]; exact Icc_subset_Icc ht₁tIn le_rfl
  have hdC : ContDiffOn ℝ ∞ (fun s ↦ -T.nodeRel l s) (Icc t₁ B.τ) :=
    ((hdS l hl).mono fun s hs ↦ ⟨(hwinI hs).1, lt_of_le_of_lt (hwinI hs).2 (hTst k)⟩).neg
  have hd0 : ∀ s ∈ Icc t₁ B.τ, ‖-T.nodeRel l s‖ ≤ δ l := fun s hs ↦ by
    rw [norm_neg]; exact hdn s (by rw [hτ] at hs; exact hs)
  have hdr' : ∀ a ≤ n + 1, ∀ s ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin a (fun s ↦ -T.nodeRel l s) (Icc t₁ B.τ) s‖ ≤ δ₁ l * T.pl.Ufan l k a := by
    rw [hτ]; exact hdr
  have hgen' : ∀ a ≤ n, ∀ s ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
      bbar l * Lf l ^ a := by
    rw [hτ]; exact hgen
  have hrateW' : ∀ a ≤ n + 1, (Lf l + bbar l * B.sigma κc) ^ a ≤ Cθ l * T.pl.Ufan l k a :=
    hrateW l hl k hlk
  have hNthr : NthrDispRing g K hK Pr Cr Cg χ₀ hχ p.β ≤ p.N := by
    have h := (hNdispR _ hβ).trans (hT.thresholds l hl); rw [hNeq] at h; exact h
  have hspec := nthrDispRing_spec g K hK Pr Cr Cg χ₀ hχ p.β (hΘ.cr0 _ hβ).le (hΘ.cg _ hβ).le
  have hst := hspec p rfl hNthr R K₅ (T.pl.N (l - 1)) hRH5 hA n (Lf l) hBg hnm0 hNL t₁ (bbar l)
      hwin' ht₁τ hgen'
    (fun s ↦ -T.nodeRel l s) (δ l) KU (T.pl.Ufan l k) hdC (hδ0 l hl) hδ8 hδmin hd0 (δ₁ l)
      ((hδ0 l hl).trans (hδ01 l hl)) (hδ01 l hl) hdr'
    hSub hKU hU0 hU1 (Cδ l) (hCδ0 l) hδC Mw hMw hdW
    (Cθ l) (hCθ1 l) hrateW' i hi t' ⟨ht₁t', by rw [hτ]; exact ht'.2.le⟩
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmono1 : T.pl.t (k + 1) < T.pl.t (k + 1 + 1) := htmono (k + 1)
  set T' : ℝ := (t'' + T.pl.t (k + 1 + 1)) / 2 with hT'def
  have hT'1 : t'' < T' := by rw [hT'def, ht'']; linarith
  have hT'le : T' ≤ T.pl.t (k + 1 + 1) := by rw [hT'def, ht'']; linarith
  have hT'2 : T' < T.pl.Tstar := lt_of_le_of_lt hT'le (hTst (k + 1))
  have hT'I : T' ∈ T.pl.I (k + 1) := ⟨by rw [ht''] at hT'1; exact hT'1.le, hT'le⟩
  have htIneq : T.pl.tIn l = T.pl.t (l - 1) := rfl
  have ha₀0 : 0 ≤ T.pl.tIn l := by
    rw [htIneq]
    have := hSF.t_strictMono.monotone (Nat.zero_le (l - 1))
    rw [hSF.t_zero] at this
    exact this
  have ha₀lt : T.pl.tIn l < t' := by
    rw [htIneq]
    exact lt_of_lt_of_le (lt_of_lt_of_le (hSF.t_strictMono (by omega : l - 1 < l))
        (hSF.t_strictMono.monotone hlk)) ht'.1
  have ht'w : t' ∈ Icc t₁ B.τ := ⟨ht₁t', by rw [hτ]; exact ht'.2.le⟩
  have hglue : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : ℝ → V),
      ContDiffOn ℝ ∞ F (Icc (T.pl.tIn l) T') →
      iteratedDerivWithin i F (Ici 0) t' = iteratedDerivWithin i F (Icc t₁ B.τ) t' := by
    intro V _ _ F hF
    rw [hτ, timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra _ ht₁tIn ht₁τ' hT'1
      (hF.mono fun s (hs : s ∈ Ici (T.pl.tIn l) ∩ Iio T') ↦
        (⟨hs.1, hs.2.le⟩ : s ∈ Icc (T.pl.tIn l) T')) i t'
      ⟨ht₁t', ht'.2.le⟩, siteRows_of_nodeRows_ring_s_pot_1_aux_IciCongr _ ha₀0 ha₀lt i]
  obtain ⟨hFD, hFX, hFG⟩ := hDsm l hl (k + 1) (by omega) T' hT'I hT'2
  have ht'I : t' ∈ T.pl.I k := ⟨ht'.1, ht'.2.le⟩
  have hΘ1 : R.growth t' * p.thetaSeed ≤ |T.pl.Theta l t'| := hgrowth t' ⟨hman, ht'.2.le⟩
  have hΘ2 : Real.exp (-2) * p.thetaPark ≤ |T.pl.Theta l t'| := hθlow k hk l hl hlk t' ht'I
  have hνeq : B.nu κc p.N = T.pl.nu l := hν.symm
  have hν0 : 0 ≤ T.pl.nu l := by
    rw [← hνeq]; unfold Layer.Background.nu
    exact mul_nonneg (by unfold Layer.LayerParams.N; exact (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  have hU0i : 0 ≤ T.pl.Ufan l k i := hU0 i
  have hNl0 : ∀ c : ℝ, 0 ≤ T.pl.N l ^ c := fun c ↦ by
    rw [hNeq]; exact Real.rpow_nonneg (by unfold Layer.LayerParams.N; exact (Real.exp_pos _).le) _
  have hgr0 : 0 ≤ R.growth t' * p.thetaSeed :=
    mul_nonneg (hA t' (by rw [htIn, hτ]; exact ⟨ht₁tIn.trans ht₁t', ht'.2.le⟩)).1
      (by unfold Layer.LayerParams.thetaSeed; exact Real.rpow_nonneg
           (by unfold Layer.LayerParams.N; exact (Real.exp_pos _).le) _)
  have hθP0 : 0 ≤ p.thetaPark := by
    unfold Layer.LayerParams.thetaPark
    exact Real.rpow_nonneg (by unfold Layer.LayerParams.N; exact (Real.exp_pos _).le) _
  refine ⟨?_, ?_, ?_⟩
  · have hEq : EqOn (fun s ↦ SolutionConstruction.Reg.siteD T.pl l s -
        (T.conjFactor l s * T.pl.Omega l s) •
        Layer.shearCLM (T.pl.xi l s))
        (fun s ↦ fderiv ℝ (Layer.vLayer K Pr p R (T.pl.N (l - 1)) χ₀ s) (-T.nodeRel l s) +
          R.Omega p.N (Layer.ramp Pr B (T.pl.N (l - 1))) p.thetaSeed s •
            Layer.shearCLM (R.xi p.N s))
            (Icc t₁ B.τ) := by
      intro s hs
      have hs' : s ∈ Icc (T.pl.tIn l) t'' := hwinI hs
      exact ((hId s hs').2.2.2.2.2.2.2.2.2 (hconj l hl k hlk t'' ht''I s hs')).2
    rw [hglue _ hFD, iteratedDerivWithin_congr hEq ht'w]
    exact hst.1.trans (siteRows_of_nodeRows_ring_s_pot_1_aux_tail (hconv1 l hl k hlk hnm0 i hi)
        (hconv2 l hl hnm0 i hi) hνeq hΘ1 hΘ2
      hν0 hgr0 hθP0 hCc1 hCc2 (hNl0 _) hU0i)
  · have hEq : EqOn (fun s ↦
        inner ℝ (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)
        ((SolutionConstruction.Reg.siteD T.pl l s) (perp (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s))))
        (fun s ↦ inner ℝ (‖R.xi p.N s‖⁻¹ • R.xi p.N s)
          ((fderiv ℝ (Layer.vLayer K Pr p R (T.pl.N (l - 1)) χ₀ s) (-T.nodeRel l s))
            (Layer.perp (‖R.xi p.N s‖⁻¹ • R.xi p.N s)))) (Icc t₁ B.τ) := by
      intro s hs
      obtain ⟨-, -, hsD, -, -, -, -, hxi, -, -⟩ := hId s (hwinI hs)
      have hxi' : T.pl.xi l s = R.xi p.N s := hxi.symm
      simp only [hsD, hxi']
      rfl
    rw [hglue _ hFX, iteratedDerivWithin_congr hEq ht'w]
    exact hst.2.1.trans (siteRows_of_nodeRows_ring_s_pot_1_aux_tail (hconv1x l hl k hlk hnm0 i hi)
        (hconv2x l hl hnm0 i hi) hνeq hΘ1 hΘ2
      hν0 hgr0 hθP0 hCx1 hCx2 (hNl0 _) hU0i)
  · have hEq : EqOn (fun s ↦ SolutionConstruction.Reg.siteG T.pl l s - T.pl.Theta l s • T.pl.xi l s)
        (fun s ↦ (pd 0 (Layer.gamLayer Pr p R (T.pl.N (l - 1)) s) (-T.nodeRel l s)) • e 0 +
          (pd 1 (Layer.gamLayer Pr p R (T.pl.N (l - 1)) s) (-T.nodeRel l s)) • e 1 +
          R.Theta (Layer.ramp Pr B (T.pl.N (l - 1))) p.thetaSeed s • R.xi p.N s) (Icc t₁ B.τ) := by
      intro s hs
      obtain ⟨-, -, -, hsG, -, -, -, -, hΘξ, -⟩ := hId s (hwinI hs)
      simp only [hsG, hΘξ, sub_neg_eq_add]
      rfl
    rw [hglue _ hFG, iteratedDerivWithin_congr hEq ht'w]
    refine hst.2.2.trans ?_
    obtain ⟨hA1, hA2⟩ := hAgr l hl k hlk R K₄ hkin hRH hA hGH t' ⟨hman, ht'.2.le⟩
    have hc1 := hconv1 l hl k hlk hnm0 i hi
    have hc2 := hconv2 l hl hnm0 i hi
    have hX1 : 0 ≤ R.growth t' * p.thetaSeed * ‖R.xi p.N t'‖ := mul_nonneg hgr0 (norm_nonneg _)
    have hX2 : 0 ≤ p.thetaPark * p.N :=
      mul_nonneg hθP0 (by unfold Layer.LayerParams.N; exact (Real.exp_pos _).le)
    have hc2' : (1 + Cδ l) ^ (4 * n + 17) * (1 + Mw) ^ (n + 1) * Cθ l * KU ^ (4 * n + 18) *
        (δ₁ l * p.N ^ ((1 : ℝ) + 9 / 8 * p.β)) ≤
        Cc2 * T.pl.N l ^ (-(3 / 2 * p.β)) := by
      refine hc2.trans ?_
      calc Cc2 * Real.exp (-2) * T.pl.N l ^ (-(3 / 2 * p.β)) ≤
            Cc2 * 1 * T.pl.N l ^ (-(3 / 2 * p.β)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by norm_num)) hCc2) (hNl0 _)
        _ = _ := by ring
    have hT1 : (Lf l + bbar l * B.sigma κc) ^ i * p.N ^ (-(13 / 8 * p.β)) *
          (R.growth t' * p.thetaSeed * ‖R.xi p.N t'‖) ≤
        Cc1 * CA * (T.pl.N l ^ (-(3 / 2 * p.β)) * T.pl.Agrad l t') * T.pl.Ufan l k i := by
      calc (Lf l + bbar l * B.sigma κc) ^ i * p.N ^ (-(13 / 8 * p.β)) *
            (R.growth t' * p.thetaSeed * ‖R.xi p.N t'‖)
          ≤ (Cc1 * T.pl.N l ^ (-(3 / 2 * p.β)) * T.pl.Ufan l k i) * (CA * T.pl.Agrad l t') :=
            mul_le_mul hc1 hA1 hX1 (mul_nonneg (mul_nonneg hCc1 (hNl0 _)) hU0i)
        _ = _ := by ring
    have hT2 : (1 + Cδ l) ^ (4 * n + 17) * (1 + Mw) ^ (n + 1) * Cθ l * KU ^ (4 * n + 18) *
        (δ₁ l * p.N ^ ((1 : ℝ) + 9 / 8 * p.β)) *
          (p.thetaPark * p.N) * T.pl.Ufan l k i ≤
        Cc2 * CA * (T.pl.N l ^ (-(3 / 2 * p.β)) * T.pl.Agrad l t') * T.pl.Ufan l k i := by
      have h1 := mul_le_mul hc2' hA2 hX2 (mul_nonneg hCc2 (hNl0 _))
      calc _ ≤ (Cc2 * T.pl.N l ^ (-(3 / 2 * p.β))) * (CA * T.pl.Agrad l t') * T.pl.Ufan l k i :=
            mul_le_mul_of_nonneg_right h1 hU0i
        _ = _ := by ring
    calc _ ≤ Cc1 * CA * (T.pl.N l ^ (-(3 / 2 * p.β)) * T.pl.Agrad l t') * T.pl.Ufan l k i +
          Cc2 * CA * (T.pl.N l ^ (-(3 / 2 * p.β)) * T.pl.Agrad l t') * T.pl.Ufan l k i :=
            add_le_add hT1 hT2
      _ = (Cc1 + Cc2) * CA * (T.pl.N l ^ (-(3 / 2 * p.β)) * T.pl.Agrad l t') *
          T.pl.Ufan l k i := by ring

/-- Room inequality: the absorbed node term is at most a constant times `e^(-2) N^(-3β/2)`. -/
private theorem siteRows_of_nodeRows_ring_s_pot_1_aux_room2 (N β P Cθ X A0 : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 80)
    (hP0 : 0 ≤ P) (hP : P ≤ N ^ (β / 4)) (hA0 : 0 ≤ A0) (hX : 0 ≤ X) (hC : 0 ≤ Cθ) :
    A0 * max 1 (Cθ * N ^ (β / 8)) * (X * (N ^ (-2 + 4 * β) * P) * N ^ ((1 : ℝ) + 9 / 8 * β)) ≤
      (A0 * (1 + Cθ) * X * Real.exp 2) * Real.exp (-2) * N ^ (-(3 / 2 * β)) := by
  have hN0 : 0 < N := by linarith
  have hrp : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have hN8 : 1 ≤ N ^ (β / 8) := Real.one_le_rpow hN (by positivity)
  have hmax : max 1 (Cθ * N ^ (β / 8)) ≤ (1 + Cθ) * N ^ (β / 8) := by
    refine max_le (by nlinarith [hN8]) (by nlinarith [hN8])
  have h1 : X * (N ^ (-2 + 4 * β) * P) * N ^ ((1 : ℝ) + 9 / 8 * β) ≤ X * N ^ (-1 + 43 / 8 * β) := by
    have hP' : N ^ (-2 + 4 * β) * P ≤ N ^ (-2 + 4 * β) * N ^ (β / 4) :=
      mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg hN0.le _)
    calc X * (N ^ (-2 + 4 * β) * P) * N ^ ((1 : ℝ) + 9 / 8 * β)
        ≤ X * (N ^ (-2 + 4 * β) * N ^ (β / 4)) * N ^ ((1 : ℝ) + 9 / 8 * β) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP' hX) (Real.rpow_nonneg hN0.le _)
      _ = X * N ^ (-1 + 43 / 8 * β) := by rw [hrp, mul_assoc, hrp]; ring_nf
  have h2 : N ^ (β / 8) * N ^ (-1 + 43 / 8 * β) ≤ N ^ (-(3 / 2 * β)) := by
    rw [hrp]; exact Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)
  have he : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
  calc A0 * max 1 (Cθ * N ^ (β / 8)) * (X * (N ^ (-2 + 4 * β) * P) * N ^ ((1 : ℝ) + 9 / 8 * β))
      ≤ A0 * ((1 + Cθ) * N ^ (β / 8)) * (X * N ^ (-1 + 43 / 8 * β)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmax hA0) h1 (by positivity) (by positivity)
    _ = (A0 * (1 + Cθ) * X) * (N ^ (β / 8) * N ^ (-1 + 43 / 8 * β)) := by ring
    _ ≤ (A0 * (1 + Cθ) * X) * N ^ (-(3 / 2 * β)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (A0 * (1 + Cθ) * X * Real.exp 2) * Real.exp (-2) * N ^ (-(3 / 2 * β)) := by grind

/-- Room inequality with the squared clock factor, giving `N^(-(3/2 + 2)β)`. -/
private theorem siteRows_of_nodeRows_ring_s_pot_1_aux_room2x (N β P Cθ X A0 : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 80)
    (hP0 : 0 ≤ P) (hP : P ≤ N ^ (β / 4)) (hA0 : 0 ≤ A0) (hX : 0 ≤ X) (hC : 0 ≤ Cθ) :
    A0 * (max 1 (Cθ * N ^ (β / 8))) ^ 2 * (X * (N ^ (-2 + 4 * β) * P) * N ^ ((1 : ℝ) + 9 / 8 * β)) ≤
      (A0 * (1 + Cθ) ^ 2 * X * Real.exp 2) * Real.exp (-2) * N ^ (-((3 / 2 + 2) * β)) := by
  have hN0 : 0 < N := by linarith
  have hrp : ∀ a b : ℝ, N ^ a * N ^ b = N ^ (a + b) := fun a b ↦ (Real.rpow_add hN0 a b).symm
  have hN8 : 1 ≤ N ^ (β / 8) := Real.one_le_rpow hN (by positivity)
  have hmax : max 1 (Cθ * N ^ (β / 8)) ≤ (1 + Cθ) * N ^ (β / 8) := by
    refine max_le (by nlinarith [hN8]) (by nlinarith [hN8])
  have hmax0 : 0 ≤ max 1 (Cθ * N ^ (β / 8)) := le_trans zero_le_one (le_max_left _ _)
  have hsq : (max 1 (Cθ * N ^ (β / 8))) ^ 2 ≤ ((1 + Cθ) * N ^ (β / 8)) ^ 2 :=
    pow_le_pow_left₀ hmax0 hmax 2
  have hsq' : ((1 + Cθ) * N ^ (β / 8)) ^ 2 = (1 + Cθ) ^ 2 * N ^ (β / 4) := by grind
  have h1 : X * (N ^ (-2 + 4 * β) * P) * N ^ ((1 : ℝ) + 9 / 8 * β) ≤ X * N ^ (-1 + 43 / 8 * β) := by
    have hP' : N ^ (-2 + 4 * β) * P ≤ N ^ (-2 + 4 * β) * N ^ (β / 4) :=
      mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg hN0.le _)
    calc X * (N ^ (-2 + 4 * β) * P) * N ^ ((1 : ℝ) + 9 / 8 * β)
        ≤ X * (N ^ (-2 + 4 * β) * N ^ (β / 4)) * N ^ ((1 : ℝ) + 9 / 8 * β) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP' hX) (Real.rpow_nonneg hN0.le _)
      _ = X * N ^ (-1 + 43 / 8 * β) := by rw [hrp, mul_assoc, hrp]; ring_nf
  have h2 : N ^ (β / 4) * N ^ (-1 + 43 / 8 * β) ≤ N ^ (-((3 / 2 + 2) * β)) := by
    rw [hrp]; exact Real.rpow_le_rpow_of_exponent_le hN (by nlinarith)
  have he : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
  calc A0 * (max 1 (Cθ * N ^ (β / 8))) ^ 2 * (X * (N ^ (-2 + 4 * β) * P) * N ^
      ((1 : ℝ) + 9 / 8 * β))
      ≤ A0 * ((1 + Cθ) ^ 2 * N ^ (β / 4)) * (X * N ^ (-1 + 43 / 8 * β)) := by
        rw [← hsq']
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsq hA0) h1 (by positivity) (by positivity)
    _ = (A0 * (1 + Cθ) ^ 2 * X) * (N ^ (β / 4) * N ^ (-1 + 43 / 8 * β)) := by ring
    _ ≤ (A0 * (1 + Cθ) ^ 2 * X) * N ^ (-((3 / 2 + 2) * β)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (A0 * (1 + Cθ) ^ 2 * X * Real.exp 2) * Real.exp (-2) * N ^ (-((3 / 2 + 2) * β)) := by grind

/-- Weighted rows of `-nodeRel l` after the manoeuvre start of layer `l + 1`, at most
`Cu CR N^(-2+4β) P Ufan a` and uniformly bounded. -/
private theorem siteRows_of_nodeRows_ring_s_pot_1_aux_dRowsK (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ)
    (hψ : ∀ m, 0 < T.pl.psi0 (m + 1)) (hϖ : ∀ m, 0 < T.pl.varpiS m)
    (hman : ∀ l, 1 ≤ l → T.pl.t l < T.pl.manStart (l + 1))
    (CR : ℝ) (hCR : 0 ≤ CR)
    (hR : ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k → ∀ u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar →
      T.pl.tIn l ≤ u →
      ‖T.nodeRel l u‖ ≤ CR * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) *
        (T.pl.P l).gauge (Cg (T.pl.P l).β)) ∧
      ∀ a, 1 ≤ a → a ≤ n + 1 → ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
        CR * (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * (T.pl.P l).β) *
          (T.pl.P l).gauge (Cg (T.pl.P l).β)) * T.pl.Ufan l k (a - 1)) :
    ∃ Cu : ℝ, 1 ≤ Cu ∧ ∃ Mw : ℝ, 1 ≤ Mw ∧ ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
    n ≤ Tower.m0β (T.pl.P l).β →
      (∀ s ∈ Icc (max (T.pl.manStart (l + 1)) (T.pl.t k)) (T.pl.t (k + 1)),
        ‖T.nodeRel l s‖ ≤ Cu * CR *
          (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β))) ∧
      (∀ a ≤ n + 1, ∀ s ∈ Icc (max (T.pl.manStart (l + 1)) (T.pl.t k)) (T.pl.t (k + 1)),
        ‖iteratedDerivWithin a (fun s ↦ -T.nodeRel l s)
          (Icc (max (T.pl.manStart (l + 1)) (T.pl.t k)) (T.pl.t (k + 1))) s‖ ≤
          (Cu * CR * (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β))) *
            T.pl.Ufan l k a) ∧
      (∀ a ≤ n + 1,
        (Cu * CR * (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β))) *
        T.pl.Ufan l k a ≤ Mw) := by
  obtain ⟨Cu, hCu1, hunify⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_rowUnify NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle
  obtain ⟨M, _, hdW⟩ := siteRows_of_nodeRows_ring_s_cyl_6_auxv_deltaW_le NStar Cr Cg K hK χ₀ hχ η T
      hT hNreg hCrle n
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨hTst, htmono⟩ := siteRows_of_nodeRows_ring_s_pot_1_aux_stage NStar Cr Cg K hK χ₀ hχ η T hT
  refine ⟨Cu, hCu1, max 1 (Cu * CR * M), le_max_left _ _, ?_⟩
  intro k hk l hl hlk hguard
  set δ : ℝ :=
    Cu * CR * (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) with hδ
  set a₁ : ℝ := max (T.pl.manStart (l + 1)) (T.pl.t k)
  set b₁ : ℝ := T.pl.t (k + 1)
  have ht0 : ∀ j, 0 ≤ T.pl.t j := fun j ↦ by
    have := hSF.t_strictMono.monotone (Nat.zero_le j); rw [hSF.t_zero] at this; exact this
  have htIn0 : 0 ≤ T.pl.tIn l := ht0 _
  have htInl : T.pl.tIn l ≤ T.pl.t l := hSF.t_strictMono.monotone (Nat.sub_le l 1)
  have ha₁l : T.pl.t l < a₁ := lt_of_lt_of_le (hman l hl) (le_max_left _ _)
  have htIna : T.pl.tIn l ≤ a₁ := htInl.trans ha₁l.le
  have hlk1 : T.pl.t (l + 1) ≤ b₁ := hSF.t_strictMono.monotone (by omega)
  have ha₁b : a₁ < b₁ := by
    have h1 : T.pl.manStart (l + 1) < T.pl.t (l + 1) := by
      have hred := staircase_facts_ring_red_aux NStar Cr Cg T hT (l + 1) (by omega)
      have := (hred.man_mem (l + 1) (by omega) le_rfl).2
      simpa using this
    exact max_lt (lt_of_lt_of_le h1 hlk1) (htmono k)
  have hbT : b₁ < T.pl.Tstar := hTst k
  have hNm : T.pl.N l = (T.pl.P l).N := by simp [Tower.TowerData.N, show l ≠ 0 by omega]
  have hN1 : 1 ≤ T.pl.N l := by
    have hIl : T.pl.t l ∈ T.pl.I l := ⟨le_rfl, (htmono l).le⟩
    obtain ⟨-, -, hst, -, -⟩ := hT.older l hl (T.pl.t l) hIl l hl le_rfl
    obtain ⟨R, -, -, Kc, hH, -, -⟩ := hst
    rw [hNm]; exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hH.gauge.N_ge
  have hgauge0 : 0 ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) := by
    unfold Layer.LayerParams.gauge
    exact Real.rpow_nonneg (Real.log_nonneg (by rw [← hNm]; exact hN1)) _
  have hX0 : 0 ≤ T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β) :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hN1) _) hgauge0
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hstage : ∀ s, a₁ ≤ s → s < b₁ → ∃ k', l ≤ k' ∧ k' ≤ k ∧
      s ∈ Ico (T.pl.t k') (T.pl.t (k' + 1)) := by
    intro s hs1 hs2
    classical
    have hex : ∃ j, s < T.pl.t (j + 1) := ⟨k, hs2⟩
    let k' := Nat.find hex
    have hk' : s < T.pl.t (k' + 1) := Nat.find_spec hex
    have hge : T.pl.t k' ≤ s := by
      by_contra hlt
      push Not at hlt
      rcases Nat.eq_zero_or_pos k' with h0 | hp
      · rw [h0] at hlt; linarith [ht0 0, hs1, ha₁l.le, ht0 l,
            hSF.t_strictMono.monotone (Nat.zero_le l)]
      · have := Nat.find_min hex (m := k' - 1) (by omega)
        apply this; rw [Nat.sub_add_cancel hp]; exact hlt
    refine ⟨k', ?_, ?_, hge, hk'⟩
    · by_contra hlt'; push Not at hlt'
      have : T.pl.t (k' + 1) ≤ T.pl.t l := hSF.t_strictMono.monotone (by omega)
      linarith
    · by_contra hlt'; push Not at hlt'
      have : b₁ ≤ T.pl.t k' := hSF.t_strictMono.monotone (by omega)
      linarith
  have hrow : ∀ s, a₁ ≤ s → s < b₁ → ‖T.nodeRel l s‖ ≤ δ ∧
      ∀ a ≤ n + 1, ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) s‖ ≤
        δ * T.pl.Ufan l k a := by
    intro s hs1 hs2
    obtain ⟨k', hlk', hk'k, hsI⟩ := hstage s hs1 hs2
    have hk'1 : 1 ≤ k' := hl.trans hlk'
    have hsT : s < T.pl.Tstar := hs2.trans hbT
    obtain ⟨h0, hpos⟩ := hR k' hk'1 l hl hlk' s hsI hsT (htIna.trans hs1)
    have hU := hunify k' hk'1 l hl hlk' CR hCR n (fun a ↦
        ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) s‖)
      (by simpa only [iteratedDerivWithin_zero] using h0) (fun a ha1 ha ↦ hpos a ha1 ha)
    refine ⟨?_, fun a ha ↦ (hU a ha).trans ?_⟩
    · refine h0.trans ?_
      rw [hδ]
      have h1 : T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) ≤ T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(T.pl.P l).β_pos])
      calc CR * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β))
          ≤ CR * (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hgauge0) hCR
        _ ≤ Cu * CR * (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) *
            (T.pl.P l).gauge (Cg (T.pl.P l).β)) := by
            rw [mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg hCR hX0) hCu1
    · rw [hδ]
      exact mul_le_mul_of_nonneg_left
          (siteRows_of_nodeRows_ring_s_pot_1_aux_UfanMonoK T hψ hϖ hk'k a) hδ0
  have hsm := siteRows_of_nodeRows_ring_s_pot_1_aux_nodeRelSmooth NStar Cr Cg K hK χ₀
      hχ T hΘ l htIn0
  have hsmW : ContDiffOn ℝ ∞ (T.nodeRel l) (Icc a₁ b₁) := hsm.mono fun s hs ↦
      ⟨htIna.trans hs.1, lt_of_le_of_lt hs.2 hbT⟩
  have hera := timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (T.nodeRel l) htIna ha₁b hbT hsm
  have hcl : ∀ a ≤ n + 1, ∀ s ∈ Icc a₁ b₁, ‖iteratedDerivWithin a (T.nodeRel l) (Icc a₁ b₁) s‖ ≤
      δ * T.pl.Ufan l k a := by
    intro a ha s hs
    have hU := uniqueDiffOn_Icc ha₁b
    have hcont : ContinuousOn (fun s ↦
        iteratedDerivWithin a (T.nodeRel l) (Icc a₁ b₁) s) (Icc a₁ b₁) :=
      hsmW.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) hU
    have hbd : ∀ s ∈ Ico a₁ b₁, ‖iteratedDerivWithin a (T.nodeRel l) (Icc a₁ b₁) s‖ ≤
        δ * T.pl.Ufan l k a := by
      intro u hu
      rw [hera a u ⟨hu.1, hu.2.le⟩]; exact (hrow u hu.1 hu.2).2 a ha
    rcases eq_or_lt_of_le hs.2 with heq | hlt
    · have hclos : b₁ ∈ closure (Ico a₁ b₁) := by
        rw [closure_Ico ha₁b.ne]; exact right_mem_Icc.2 ha₁b.le
      have hcw : ContinuousWithinAt (fun s ↦ ‖iteratedDerivWithin a (T.nodeRel l) (Icc a₁ b₁) s‖)
          (Ico a₁ b₁) b₁ :=
        ((hcont b₁ (right_mem_Icc.2 ha₁b.le)).mono Ico_subset_Icc_self).norm
      rw [heq]
      exact ContinuousWithinAt.closure_le hclos hcw continuousWithinAt_const fun u hu ↦ hbd u hu
    · exact hbd s ⟨hs.1, hlt⟩
  refine ⟨fun s hs ↦ ?_, fun a ha s hs ↦ ?_, fun a ha ↦ ?_⟩
  · rcases eq_or_lt_of_le hs.2 with heq | hlt
    · have hI : s ∈ Ico (T.pl.t (k + 1)) (T.pl.t (k + 1 + 1)) := by
        rw [heq]; exact ⟨le_rfl, htmono (k + 1)⟩
      have h0 :=
        (hR (k + 1) (by omega) l hl (by omega) s hI (by rw [heq]; exact hbT) (htIna.trans hs.1)).1
      refine h0.trans ?_
      rw [hδ]
      have h1 : T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) ≤ T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(T.pl.P l).β_pos])
      calc CR * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β))
          ≤ CR * (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hgauge0) hCR
        _ ≤ Cu * CR * (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) *
            (T.pl.P l).gauge (Cg (T.pl.P l).β)) := by
            nlinarith
    · exact (hrow s hs.1 hlt).1
  · rw [iteratedDerivWithin_fun_neg, norm_neg]; exact hcl a ha s hs
  · have h := hdW k hk l hl hlk hguard a ha
    calc δ * T.pl.Ufan l k a =
          Cu * CR *
          ((T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) *
            T.pl.Ufan l k a) := by
          linarith
      _ ≤ Cu * CR * M := mul_le_mul_of_nonneg_left h (mul_nonneg (zero_le_one.trans hCu1) hCR)
      _ ≤ max 1 (Cu * CR * M) := le_max_right _ _

/-- The strain, cross and gradient-error rows at a site, wired to the constants of the tower. -/
theorem siteRows_of_nodeRows_ring_s_pot_1_aux_wired (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n : ℕ)
    (hNdispR : ∀ β : ℝ, 0 < β → NthrDispRing g K hK Pr Cr Cg χ₀ hχ β ≤ NStar β)
    (hR : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k →
      ∀ l, l ≤ k → ∀ u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar → T.pl.tIn l ≤ u →
          ‖T.nodeRel l u‖ ≤ C * (T.pl.N (max l 1) ^ (-2 + 2 * T.betaL (max l 1)) *
            T.gaugeL Cg (max l 1)) ∧
          ∀ a, 1 ≤ a → a ≤ n + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ u) →
            ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
              C * (T.pl.sigmaFlat (max l 1) * T.pl.N (max l 1) ^ (-2 + 17 / 8 * T.betaL (max l 1)) *
                T.gaugeL Cg (max l 1)) *
                T.pl.Ufan l (max l k) (a - 1))
    (Kb : ℝ) (hKb : 1 ≤ Kb) (Lf : ℕ → ℝ)
    (hLf : ∀ m, 1 ≤ m → SolutionConstruction.Reg.rate T.pl Cg m ≤ Lf m ∧ Lf m ≤ Kb * envU Cg T n m ∧
      ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
        T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
        Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n (Lf m))
    (Lg bbar : ℕ → ℝ) (Kg : ℝ) (hKg : 1 ≤ Kg) (hLg0 : ∀ l, 0 ≤ Lg l) (hb0 : ∀ l, 0 ≤ bbar l)
    (hgenW : ∀ l, 1 ≤ l → ∀ k, l ≤ k →
      ∀ (R : Layer.NodeRecipeKin κc (T.pl.P l).M (T.nbg l (T.pl.t (k + 1)))) (K₄ : Layer.S4Const),
      T.IsKinOnRing l (T.pl.t (k + 1)) R →
      Layer.RecipeHyp (T.pl.P l) R K₄ (T.pl.N (l - 1)) (Cr (T.pl.P l).β) →
      Layer.AmpBound (T.pl.P l) R →
      Layer.S4GlobalHypRing (T.nbg l (T.pl.t (k + 1))) (T.pl.P l) K₄ → T.pl.N (l - 1) ≤ K₄.P →
      ∀ a ≤ n, ∀ s ∈ Icc (max (T.pl.manStart (l + 1)) (T.pl.t k)) (T.pl.t (k + 1)),
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s))
          (Icc (max (T.pl.manStart (l + 1)) (T.pl.t k)) (T.pl.t (k + 1))) s‖ ≤
          bbar l * Lg l ^ a)
    (hLs : ∀ l, 1 ≤ l → ∀ k, l ≤ k → Lg l + bbar l * (T.nbg l (T.pl.t (k + 1))).sigma κc ≤
      Kg * (envU Cg T n l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k →
      ∀ i ≤ n + 1, ∀ l, 1 ≤ l → l ≤ k → n ≤ (T.pl.P l).m0 →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar → T.pl.manStart (l + 1) ≤ t' →
            ‖iteratedDerivWithin i (fun s ↦
              SolutionConstruction.Reg.siteD T.pl l s - (T.conjFactor l s * T.pl.Omega l s) •
              Layer.shearCLM (T.pl.xi l s)) (Ici 0) t'‖ ≤
              C * (T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) * (T.pl.nu l * |T.pl.Theta l t'|)) *
                T.pl.Ufan l k i) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k →
      ∀ i ≤ n + 1, ∀ l, 1 ≤ l → l ≤ k → n ≤ (T.pl.P l).m0 →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar → T.pl.manStart (l + 1) ≤ t' →
            |iteratedDerivWithin i
                (fun s ↦ inner ℝ (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)
                  ((SolutionConstruction.Reg.siteD T.pl l s)
                    (perp (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)))) (Ici 0) t'| ≤
              C * (T.pl.N l ^ (-((3 / 2 + 2) * (T.pl.P l).β)) * (T.pl.nu l * |T.pl.Theta l t'|)) *
                T.pl.Ufan l k i) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k →
      ∀ i ≤ n + 1, ∀ l, 1 ≤ l → l ≤ k → n ≤ (T.pl.P l).m0 →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar → T.pl.manStart (l + 1) ≤ t' →
            ‖iteratedDerivWithin i (fun s ↦
                SolutionConstruction.Reg.siteG T.pl l s -
                  T.pl.Theta l s • T.pl.xi l s) (Ici 0) t'‖ ≤
              C * (T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) * T.pl.Agrad l t') * T.pl.Ufan l k i) := by
  have hκ : 0 < κc := hT.kpos
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨hTst, htmono⟩ := siteRows_of_nodeRows_ring_s_pot_1_aux_stage NStar Cr Cg K hK χ₀ hχ η T hT
  have hconj : ∀ m, 1 ≤ m → ∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, ∀ s ∈ Icc (T.pl.tIn m) t',
      T.conjFactor m s = Real.exp ((T.nbg m t').imu s) :=
    fun m _ k₁ _ t' ht' s hs ↦
      conjFactor_eq_exp_imu_fan NStar Cr Cg K hK χ₀ hχ η T hT m s t' hs.1 hs.2
      (lt_of_le_of_lt ht'.2 (hTst k₁))
  have hAf : ∀ m, 1 ≤ m → ∀ k₁, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁, (T.nbg m t').Aflat = T.pl.Aflat4 m :=
    fun m hm k₁ hk₁ t' ht' ↦
      (siteRows_of_nodeRows_ring_s_pot_12_aux_hAf NStar Cr Cg K hK χ₀ hχ η T hT
        hΘ.core m hm k₁ hk₁ t' ht').1
  have ht0 : ∀ j, 0 ≤ T.pl.t j := fun j ↦ by
    have := hSF.t_strictMono.monotone (Nat.zero_le j); rw [hSF.t_zero] at this; exact this
  obtain ⟨Kw, hKw1, hfw⟩ := siteRows_of_nodeRows_ring_s_unq_2_aux_fanWeight NStar Cr Cg T hT
  have hψ : ∀ m, 0 < T.pl.psi0 (m + 1) := fun m ↦ (hfw m m le_rfl).2.2.2.2.2
  have hϖ : ∀ m, 0 < T.pl.varpiS m := fun m ↦ (hfw m m le_rfl).2.2.2.2.1
  have hNm : ∀ l, 1 ≤ l → T.pl.N l = (T.pl.P l).N := fun l hl ↦ by
    simp [Tower.TowerData.N, show l ≠ 0 by omega]
  have hroom := fun l (hl : 1 ≤ l) ↦
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle l hl
  set Lr : ℕ → ℝ := fun m ↦ max (Lf m) (Lg m)
  have hLr1 : ∀ m, 1 ≤ m → Lr m = max (Lf m) (Lg m) := fun m _ ↦ rfl
  have hKc : 1 ≤ Kb + Kg := by linarith
  obtain ⟨CθU, hCθU0, hLsU⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_auxv_LsU NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle
        n (Kb + Kg) hKc
  obtain ⟨Cconv, hCconv0, hconvT⟩ :=
    siteRows_of_nodeRows_ring_s_cyl_6_aux_convT NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle
        n (Kb + Kg) hKc
  obtain ⟨hd0, hδ0f⟩ := siteRows_of_nodeRows_ring_s_pot_1_aux_delta0 NStar Cr Cg K hK
      χ₀ hχ η T hT hΘ
  obtain ⟨CR, _, hRf⟩ := hR
  set CR' : ℝ := max CR 1
  have hCR'1 : 1 ≤ CR' := le_max_right _ _
  have hCRle : CR ≤ CR' := le_max_left _ _
  have hman : ∀ l, 1 ≤ l → T.pl.t l < T.pl.manStart (l + 1) := by
    intro l hl
    have hred := staircase_facts_ring_red_aux NStar Cr Cg T hT (l + 1) (by omega)
    have := (hred.man_mem (l + 1) (by omega) le_rfl).1
    simpa using this
  have hR' : ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k → ∀ u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), u <
      T.pl.Tstar → T.pl.tIn l ≤ u →
      ‖T.nodeRel l u‖ ≤ CR' * (T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) *
        (T.pl.P l).gauge (Cg (T.pl.P l).β)) ∧
      ∀ a, 1 ≤ a → a ≤ n + 1 → ‖iteratedDerivWithin a (T.nodeRel l) (Ici (T.pl.tIn l)) u‖ ≤
        CR' * (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * (T.pl.P l).β) *
          (T.pl.P l).gauge (Cg (T.pl.P l).β)) * T.pl.Ufan l k (a - 1) := by
    intro k hk l hl hlk u hu huT htIn
    have h := hRf k hk l hlk u hu huT htIn
    have hmax1 : max l 1 = l := max_eq_left hl
    have hmaxk : max l k = k := max_eq_right hlk
    simp only [hmax1, hmaxk, Tower.TowerData.betaL, Tower.TowerData.gaugeL] at h
    have hX0 : 0 ≤ T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β) := by
      have := (hδ0f l hl).2.2; simpa [Tower.TowerData.betaL, Tower.TowerData.gaugeL] using this
    obtain ⟨hNe, -, -, -, -, -⟩ := hroom l hl
    have hN1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hg0 : 0 ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) := by
      unfold Layer.LayerParams.gauge
      exact Real.rpow_nonneg (Real.log_nonneg (by rw [← hNm l hl]; exact hN1)) _
    have hσ0 : 0 ≤ T.pl.sigmaFlat l := by unfold Tower.TowerData.sigmaFlat; positivity
    have hY0 : 0 ≤ T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 17 / 8 * (T.pl.P l).β) *
        (T.pl.P l).gauge (Cg (T.pl.P l).β) :=
      mul_nonneg (mul_nonneg hσ0 (Real.rpow_nonneg (zero_le_one.trans hN1) _)) hg0
    refine ⟨h.1.trans (mul_le_mul_of_nonneg_right hCRle hX0), fun a ha1 ha ↦
        (h.2 a ha1 ha (fun h ↦ absurd h (by omega))).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCRle hY0) ((hfw l k hlk).2.1 _).le
  obtain ⟨Cu, hCu1, Mw, hMw1, hdrows⟩ :=
    siteRows_of_nodeRows_ring_s_pot_1_aux_dRowsK NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.nreg hΘ.crle n
    hψ hϖ hman CR' (zero_le_one.trans hCR'1) hR'
  have hlay : ∀ l, 1 ≤ l → Real.exp 1 ≤ T.pl.N l ∧ 1 ≤ T.pl.N l ∧ 0 < T.pl.N l ∧
      (T.pl.P l).gauge (Cg (T.pl.P l).β) ≤ T.pl.N l ^ ((T.pl.P l).β / 4) ∧
      0 ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) ∧
      0 ≤ T.pl.sigmaFlat l ∧ 0 ≤ envU Cg T n l := by
    intro l hl
    obtain ⟨hNe, -, -, hg, -, -⟩ := hroom l hl
    have hN1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hg0 : 0 ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) := by
      unfold Layer.LayerParams.gauge
      exact Real.rpow_nonneg (Real.log_nonneg (by rw [← hNm l hl]; exact hN1)) _
    have hσ0 : 0 ≤ T.pl.sigmaFlat l := by unfold Tower.TowerData.sigmaFlat; positivity
    have henv : 0 ≤ envU Cg T n l := by
      unfold envU
      have h1 : 0 ≤ Real.log (T.pl.N l) := Real.log_nonneg hN1
      have h2 : 0 ≤ T.pl.N (l - 1) := by
        obtain ⟨-, h, -, -, -, -⟩ := hroom l hl; linarith
      have h3 : 0 ≤ Layer.Kreg n (T.pl.P l).β := by unfold Layer.Kreg; positivity
      positivity
    exact ⟨hNe, hN1, by linarith, hg, hg0, hσ0, henv⟩
  set Cθf : ℕ → ℝ := fun l ↦ max 1 (CθU * T.pl.N l ^ ((T.pl.P l).β / 8)) with hCθf
  set δf : ℕ → ℝ := fun l ↦ T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l
  set δ₁f : ℕ → ℝ := fun l ↦
      Cu * CR' * (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) with hδ₁f
  set Cδf : ℕ → ℝ := fun _ ↦ Cu * CR' with hCδf
  set Cc2 : ℝ := (1 + Cu * CR') ^ (4 * n + 17) * (1 + Mw) ^ (n + 1) * (1 + CθU) * Kw ^
      (4 * n + 18) * (Cu * CR') * Real.exp 2 with hCc2
  set Cx2 : ℝ := (1 + Cu * CR') ^ (4 * n + 17) * (1 + Mw) ^ (n + 1) * (1 + CθU) ^ 2 * Kw ^
      (4 * n + 19) * (Cu * CR') * Real.exp 2 with hCx2
  have hLsBound : ∀ l, 1 ≤ l → ∀ k, l ≤ k →
      0 ≤ Lr l + bbar l * (T.nbg l (T.pl.t (k + 1))).sigma κc ∧
      Lr l + bbar l * (T.nbg l (T.pl.t (k + 1))).sigma κc ≤
        (Kb + Kg) * (envU Cg T n l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) := by
    intro l hl k hlk
    obtain ⟨-, -, -, -, -, hσ0, henv⟩ := hlay l hl
    have hσB : 0 ≤ (T.nbg l (T.pl.t (k + 1))).sigma κc := by
      unfold Layer.Background.sigma; exact Real.sqrt_nonneg _
    have hLfle : Lf l ≤ Kb * envU Cg T n l := (hLf l hl).2.1
    have hLs := hLs l hl k hlk
    have hψσ : 0 ≤ T.pl.psi0 (l + 1) * T.pl.sigmaFlat l := mul_nonneg (hψ l).le hσ0
    have hLr' : Lr l ≤ Kb * envU Cg T n l + Lg l := by
      rw [hLr1 l hl]; exact max_le (by linarith [hLg0 l]) (by nlinarith [henv, hKb])
    have hLr0 : 0 ≤ Lr l := by rw [hLr1 l hl]; exact le_trans (hLg0 l) (le_max_right _ _)
    refine ⟨add_nonneg hLr0 (mul_nonneg (hb0 l) hσB), ?_⟩
    calc Lr l + bbar l * (T.nbg l (T.pl.t (k + 1))).sigma κc
        ≤ Kb * envU Cg T n l + (Lg l + bbar l * (T.nbg l (T.pl.t (k + 1))).sigma κc) := by linarith
      _ ≤ Kb * envU Cg T n l + Kg * (envU Cg T n l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) := by
        linarith
      _ ≤ (Kb + Kg) * (envU Cg T n l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l) := by
        nlinarith [henv, hψσ, hKb]
  have hconv1 : ∀ l, 1 ≤ l → ∀ k, l ≤ k → n ≤ (T.pl.P l).m0 → ∀ j ≤ n + 1,
      (Lr l + bbar l * (T.nbg l (T.pl.t (k + 1))).sigma κc) ^ j * (T.pl.P l).N ^
        (-(13 / 8 * (T.pl.P l).β)) ≤
        Cconv * T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) * T.pl.Ufan l k j := by
    intro l hl k hlk hnm0 j hj
    obtain ⟨hLs0, hLsK⟩ := hLsBound l hl k hlk
    have hguard : n ≤ Tower.m0β (T.pl.P l).β := by unfold Layer.LayerParams.m0 at hnm0; exact hnm0
    have h := hconvT k (hl.trans hlk) l hl hlk hguard j hj _ hLs0 hLsK
    rw [← hNm l hl]; exact h
  have hkey := siteRows_of_nodeRows_ring_s_pot_1_aux_rows NStar Cr Cg K hK χ₀ hχ η T hT hΘ n
      hNdispR hAf hconj
    Lr bbar ?hbgH (2 * Real.exp 2) (by positivity) ?hAgrH Kw hKw1 ?hWH Cθf (fun l ↦ le_max_left _ _)
      ?hrateH ?hdSH δf δ₁f Cδf
    ?hδ0H ?hδ01H (fun l ↦ by simp only [hCδf]; positivity) Mw hMw1 ?hδsmallH ?hdH
    (fun l hl k₁ hk₁ t' ht' _ ↦
      siteRows_of_nodeRows_ring_s_pot_12_aux_hDsm NStar Cr Cg K hK χ₀ hχ η T hT hΘ hconj l
        hl k₁ hk₁ t' ht')
    hTst htmono Cconv Cc2 Cconv Cx2 hCconv0 (by simp only [hCc2]; positivity) hCconv0
      (by simp only [hCx2]; positivity)
    hconv1 ?hconv2H ?hconv1xH ?hconv2xH ?hθlowH
  case hbgH =>
    intro m hm k₁ hk₁ R K₄ hkin hRH hA hGl
    have ht'I : T.pl.t (k₁ + 1) ∈ T.pl.I k₁ := ⟨(htmono k₁).le, le_rfl⟩
    have hbgm := (hLf m hm).2.2 k₁ hk₁ (T.pl.t (k₁ + 1)) ht'I
    obtain ⟨K₅, hRH5, hGl5, hNP5, hBg, hNL, hwin, -, -, hΘeq, -⟩ :=
      timeReg_layer_ring_s_pot_12_aux_siteIdent2 NStar Cr Cg K hK χ₀ hχ η T hT n m hm
        (T.pl.t (k₁ + 1))
        (Lf m) hbgm R hkin K₄ hRH hA hGl
    have hLe : Lf m ≤ Lr m := by rw [hLr1 m hm]; exact le_max_left _ _
    have hLg : Lg m ≤ Lr m := by rw [hLr1 m hm]; exact le_max_right _ _
    refine ⟨K₅, hRH5, bgLicence_mono_ring hBg hLe, hNL.trans hLe, hwin, hb0 m, ?_, ?_⟩
    · intro a ha s hs
      refine (hgenW m hm k₁ hk₁ R K₅ hkin hRH5 hA hGl5 hNP5 a ha s hs).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hLg0 m) hLg a) (hb0 m)
    · intro s hs; exact le_of_eq (hΘeq s hs).symm
  case hWH =>
    intro l _ k hlk
    exact ⟨(hfw l k hlk).1, fun a ↦ ((hfw l k hlk).2.1 a).le, (hfw l k hlk).2.2.1⟩
  case hrateH =>
    intro l hl k hlk a ha
    obtain ⟨hLs0, hLsK⟩ := hLsBound l hl k hlk
    have hk : 1 ≤ k := hl.trans hlk
    have h := hLsU k hk l hl hlk a ha _ hLs0 hLsK
    refine h.trans (mul_le_mul_of_nonneg_right ?_ ((hfw l k hlk).2.1 a).le)
    change CθU * T.pl.N l ^ ((T.pl.P l).β / 8) ≤ Cθf l
    exact le_max_right _ _
  case hdSH =>
    intro l _
    exact siteRows_of_nodeRows_ring_s_pot_1_aux_nodeRelSmooth NStar Cr Cg K hK χ₀ hχ T hΘ l (ht0 _)
  case hδ0H =>
    intro l hl; exact (hδ0f l hl).2.2
  case hδ01H =>
    intro l hl
    obtain ⟨-, hN1, hNpos, -, hg0, -, -⟩ := hlay l hl
    change T.pl.N l ^ (-2 + 2 * T.betaL l) * T.gaugeL Cg l ≤
      Cu * CR' * (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β))
    unfold Tower.TowerData.betaL Tower.TowerData.gaugeL
    have h1 : T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) ≤ T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [(T.pl.P l).β_pos])
    have h2 : T.pl.N l ^ (-2 + 2 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β) ≤
        T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β) :=
          mul_le_mul_of_nonneg_right h1 hg0
    refine h2.trans (le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg hNpos.le _) hg0) ?_)
    exact one_le_mul_of_one_le_of_one_le hCu1 hCR'1
  case hδsmallH =>
    intro l hl
    refine ⟨(hδ0f l hl).1, (hδ0f l hl).2.1, le_of_eq ?_⟩
    change Cu * CR' * (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) =
      Cu * CR' * (T.pl.P l).N ^ (-(2 : ℝ) + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)
    rw [hNm l hl]; ring
  case hdH =>
    intro k hk l hl hlk hnm0
    have hguard : n ≤ Tower.m0β (T.pl.P l).β := by unfold Layer.LayerParams.m0 at hnm0; exact hnm0
    obtain ⟨-, hrows, hW⟩ := hdrows k hk l hl hlk hguard
    refine ⟨fun s hs ↦ ?_, hrows, hW⟩
    have htInl : T.pl.tIn l ≤ max (T.pl.manStart (l + 1)) (T.pl.t k) :=
      ((hSF.t_strictMono.monotone (Nat.sub_le l 1)).trans (hman l hl).le).trans (le_max_left _ _)
    exact hd0 k hk l hl hlk s ⟨htInl.trans hs.1, hs.2⟩
  case hconv2H =>
    intro l hl _ j _
    obtain ⟨-, hN1, _, hgle, hg0, -, -⟩ := hlay l hl
    have hβ := (T.pl.P l).β_pos
    have hβ' := (T.pl.P l).β_le
    have h := siteRows_of_nodeRows_ring_s_pot_1_aux_room2 (T.pl.N l) (T.pl.P l).β
        ((T.pl.P l).gauge (Cg (T.pl.P l).β)) CθU (Cu * CR')
      ((1 + Cu * CR') ^ (4 * n + 17) * (1 + Mw) ^ (n + 1) * Kw ^ (4 * n + 18)) hN1 hβ hβ' hg0 hgle
        (by positivity) (by positivity) hCθU0
    rw [← hNm l hl]
    calc (1 + Cδf l) ^ (4 * n + 17) * (1 + Mw) ^ (n + 1) * Cθf l * Kw ^ (4 * n + 18) *
          (δ₁f l * T.pl.N l ^ ((1 : ℝ) + 9 / 8 * (T.pl.P l).β))
        = (1 + Cu * CR') ^ (4 * n + 17) * (1 + Mw) ^ (n + 1) * Kw ^ (4 * n + 18) *
          max 1 (CθU * T.pl.N l ^ ((T.pl.P l).β / 8)) *
          (Cu * CR' * (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) *
            T.pl.N l ^ ((1 : ℝ) + 9 / 8 * (T.pl.P l).β)) := by simp only [hCδf, hCθf, hδ₁f]; ring
      _ ≤ _ := h
      _ = Cc2 * Real.exp (-2) * T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) := by rw [hCc2]; ring
  case hconv1xH =>
    intro l hl k hlk hnm0 j hj
    have h := hconv1 l hl k hlk hnm0 j hj
    rw [← hNm l hl] at h
    obtain ⟨-, _, hNpos, -, -, -, -⟩ := hlay l hl
    rw [← hNm l hl]
    have e1 : T.pl.N l ^ (-(29 / 8 * (T.pl.P l).β)) = T.pl.N l ^ (-(13 / 8 * (T.pl.P l).β)) *
        T.pl.N l ^ (-(2 * (T.pl.P l).β)) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have e2 : T.pl.N l ^ (-((3 / 2 + 2) * (T.pl.P l).β)) =
        T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) * T.pl.N l ^ (-(2 * (T.pl.P l).β)) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have hN2 : 0 ≤ T.pl.N l ^ (-(2 * (T.pl.P l).β)) := Real.rpow_nonneg hNpos.le _
    rw [e1, e2]
    calc (Lr l + bbar l * (T.nbg l (T.pl.t (k + 1))).sigma κc) ^ j * (T.pl.N l ^
        (-(13 / 8 * (T.pl.P l).β)) * T.pl.N l ^ (-(2 * (T.pl.P l).β)))
        = ((Lr l + bbar l * (T.nbg l (T.pl.t (k + 1))).sigma κc) ^ j * T.pl.N l ^
          (-(13 / 8 * (T.pl.P l).β))) * T.pl.N l ^ (-(2 * (T.pl.P l).β)) := by ring
      _ ≤ (Cconv * T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) * T.pl.Ufan l k j) * T.pl.N l ^
          (-(2 * (T.pl.P l).β)) := mul_le_mul_of_nonneg_right h hN2
      _ = Cconv * (T.pl.N l ^ (-(3 / 2 * (T.pl.P l).β)) * T.pl.N l ^ (-(2 * (T.pl.P l).β))) *
          T.pl.Ufan l k j := by ring
  case hconv2xH =>
    intro l hl _ j _
    obtain ⟨-, hN1, _, hgle, hg0, -, -⟩ := hlay l hl
    have hβ := (T.pl.P l).β_pos
    have hβ' := (T.pl.P l).β_le
    have h := siteRows_of_nodeRows_ring_s_pot_1_aux_room2x (T.pl.N l) (T.pl.P l).β
        ((T.pl.P l).gauge (Cg (T.pl.P l).β)) CθU (Cu * CR')
      ((1 + Cu * CR') ^ (4 * n + 17) * (1 + Mw) ^ (n + 1) * Kw ^ (4 * n + 19)) hN1 hβ hβ' hg0 hgle
        (by positivity) (by positivity) hCθU0
    rw [← hNm l hl]
    calc (1 + Cδf l) ^ (4 * n + 17) * (1 + Mw) ^ (n + 1) * Cθf l ^ 2 * Kw ^ (4 * n + 19) *
          (δ₁f l * T.pl.N l ^ ((1 : ℝ) + 9 / 8 * (T.pl.P l).β))
        = (1 + Cu * CR') ^ (4 * n + 17) * (1 + Mw) ^ (n + 1) * Kw ^ (4 * n + 19) *
          (max 1 (CθU * T.pl.N l ^ ((T.pl.P l).β / 8))) ^ 2 *
          (Cu * CR' * (T.pl.N l ^ (-2 + 4 * (T.pl.P l).β) * (T.pl.P l).gauge (Cg (T.pl.P l).β)) *
            T.pl.N l ^ ((1 : ℝ) + 9 / 8 * (T.pl.P l).β)) := by simp only [hCδf, hCθf, hδ₁f]; ring
      _ ≤ _ := h
      _ = Cx2 * Real.exp (-2) * T.pl.N l ^ (-((3 / 2 + 2) * (T.pl.P l).β)) := by rw [hCx2]; ring
  case hθlowH =>
    intro k hk l hl hlk u hu
    exact (siteRows_of_nodeRows_ring_s_cyl_6_aux_thetaLower NStar Cr Cg K hK χ₀ hχ η T hT
        hΘ.nreg k l hl hlk u hu).1
  case hAgrH =>
    intro m hm k₁ hk₁ R K₄ hkin hRH hA hGl s hs
    have ht'I : T.pl.t (k₁ + 1) ∈ T.pl.I k₁ := ⟨(htmono k₁).le, le_rfl⟩
    have hk₁1 : 1 ≤ k₁ := hm.trans hk₁
    have hbgm := (hLf m hm).2.2 k₁ hk₁ (T.pl.t (k₁ + 1)) ht'I
    obtain ⟨K₅, -, -, -, -, -, -, htm, -, hΘeq, hAeq⟩ :=
      timeReg_layer_ring_s_pot_12_aux_siteIdent2 NStar Cr Cg K hK χ₀ hχ η T hT n m hm
        (T.pl.t (k₁ + 1))
        (Lf m) hbgm R hkin K₄ hRH hA hGl
    obtain ⟨R', _, _, ⟨K', _, -⟩, -, htIn', hτ', _, -, -, -⟩ :=
      timeReg_layer_ring_s_pot_12_aux_siteIdent NStar Cr Cg K hK χ₀ hχ η T hT m hm k₁ hk₁
        (T.pl.t (k₁ + 1)) ht'I
        (hAf m hm k₁ hk₁ (T.pl.t (k₁ + 1)) ht'I)
    have hAg := hAeq s hs
    have hΘs := hΘeq s hs
    have hsera : T.pl.tIn m ≤ s := by
      have h1 : T.pl.tIn m ≤ T.pl.t m := hSF.t_strictMono.monotone (Nat.sub_le m 1)
      exact h1.trans (htm.le.trans hs.1)
    have hsT : s ≤ T.pl.t (k₁ + 1) := hs.2
    have hθP : Real.exp (-2) * (T.pl.P m).thetaPark ≤ |T.pl.Theta m s| := by
      rcases eq_or_lt_of_le hsT with heq | hlt
      · exact (siteRows_of_nodeRows_ring_s_cyl_6_aux_thetaLower NStar Cr Cg K hK χ₀ hχ η T hT
            hΘ.nreg (k₁ + 1) m hm (by omega)
          s (by rw [heq]; exact ⟨le_rfl, (htmono (k₁ + 1)).le⟩)).1
      · classical
        have hex : ∃ j, s < T.pl.t (j + 1) := ⟨k₁, hlt⟩
        let k' := Nat.find hex
        have hk' : s < T.pl.t (k' + 1) := Nat.find_spec hex
        have hge : T.pl.t k' ≤ s := by
          by_contra hlt'
          push Not at hlt'
          rcases Nat.eq_zero_or_pos k' with h0 | hp
          · rw [h0] at hlt'; linarith [ht0 m, htm.le, hs.1,
                hSF.t_strictMono.monotone (Nat.zero_le m)]
          · exact Nat.find_min hex (m := k' - 1) (by omega)
                (by rw [Nat.sub_add_cancel hp]; exact hlt')
        have hmk' : m ≤ k' := by
          by_contra h; push Not at h
          have : T.pl.t (k' + 1) ≤ T.pl.t m := hSF.t_strictMono.monotone (by omega)
          linarith [htm.le, hs.1]
        exact (siteRows_of_nodeRows_ring_s_cyl_6_aux_thetaLower NStar Cr Cg K hK χ₀ hχ η T hT
            hΘ.nreg k' m hm hmk'
          s ⟨hge, hk'.le⟩).1
    have hNpos : 0 < (T.pl.P m).N := (T.pl.P m).N_pos
    have hsB : s ∈ Icc (T.nbg m (T.pl.t (k₁ + 1))).tIn (T.nbg m (T.pl.t (k₁ + 1))).τ := by
      rw [htIn', hτ']; exact ⟨hsera, hsT⟩
    have hst := (hRH.stretch s hsB).1
    have hxi : ‖R.xi (T.pl.P m).N s‖ = (T.pl.P m).N * ‖R.xiN s‖ := by
      change ‖(T.pl.P m).N • R.xiN s‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
    have h212 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
    have hgr0 : 0 ≤ R.growth s * (T.pl.P m).thetaSeed := by rw [← hΘs]; exact abs_nonneg _
    refine ⟨?_, ?_⟩
    · rw [hAg]; exact le_mul_of_one_le_left (by positivity)
          (by have := Real.add_one_le_exp (2 : ℝ); linarith)
    · have h1 : (T.pl.P m).thetaPark ≤ Real.exp 2 * (R.growth s * (T.pl.P m).thetaSeed) := by
        have := hθP; rw [hΘs] at this
        have he : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
        calc (T.pl.P m).thetaPark =
              Real.exp 2 * (Real.exp (-2) *
                (T.pl.P m).thetaPark) := by rw [← mul_assoc, he, one_mul]
          _ ≤ Real.exp 2 * (R.growth s * (T.pl.P m).thetaSeed) :=
            mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      have h2 : (T.pl.P m).N ≤ 2 * ‖R.xi (T.pl.P m).N s‖ := by
        rw [hxi]; nlinarith [hst, h212, hNpos]
      calc (T.pl.P m).thetaPark * (T.pl.P m).N ≤
            (Real.exp 2 * (R.growth s * (T.pl.P m).thetaSeed)) * (2 * ‖R.xi (T.pl.P m).N s‖) :=
            mul_le_mul h1 h2 hNpos.le (by positivity)
        _ = 2 * Real.exp 2 * T.pl.Agrad m s := by rw [hAg]; ring
  obtain ⟨CD, CX, CG, hCD, hCX, hCG, hrows⟩ := hkey
  exact ⟨⟨CD, hCD, fun k hk i hi l hl hlk hm t' ht' hT' hman ↦
      (hrows k hk i hi l hl hlk hm t' ht' hT' hman).1⟩,
    ⟨CX, hCX, fun k hk i hi l hl hlk hm t' ht' hT' hman ↦
      (hrows k hk i hi l hl hlk hm t' ht' hT' hman).2.1⟩,
    ⟨CG, hCG, fun k hk i hi l hl hlk hm t' ht' hT' hman ↦
      (hrows k hk i hi l hl hlk hm t' ht' hT' hman).2.2⟩⟩

/-- Weighted bounds `CG σ_flat i` on the entries of the older displacements `siteD i`, `i < l`. -/
theorem siteRows_of_nodeRows_ring_s_pot_1_aux_Golder_lt (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n : ℕ) (hfan : FanBoundsR T n)
    (Kw Ξ₀ : ℝ) (hKw : 1 ≤ Kw) (hΞ : 0 ≤ Ξ₀)
    (hW : ∀ l k, l ≤ k → Kit.Weight.SubMult Kw (T.pl.Ufan l k) ∧ 1 ≤ T.pl.Ufan l k 0)
    (hUmono : ∀ i l k, i ≤ l → l ≤ k → ∀ a ≤ n, T.pl.Ufan i k a ≤ (1 + Ξ₀) * T.pl.Ufan l k a)
    (hσ0 : ∀ i, 0 ≤ T.pl.sigmaFlat i) (hψpos : ∀ i, 0 < T.pl.psi0 (i + 1))
    (hϖpos : ∀ i, 0 < T.pl.varpiS i)
    (Bϖ : ℝ) (hBϖ : 0 ≤ Bϖ) (hϖσ : ∀ i, 1 ≤ i → T.pl.psi0 (i + 1) * T.pl.varpiS i ≤
      Bϖ * T.pl.sigmaFlat i)
    (Mc : ℝ) (hMc : 0 ≤ Mc)
    (hconjOm : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ l', l' ≤ lam → ∀ {a b' : ℝ}, T.pl.t k < a → a < b' →
      b' < T.pl.t (k + 1) → b' < T.pl.Tstar →
      ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a b') ∧
      Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (T.pl.Ufan lam k) n (fun s ↦
        T.conjFactor l' s * T.pl.Omega l' s) (Icc a b'))
    (CS : ℝ) (hCS : 0 ≤ CS)
    (hShear : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ i, 1 ≤ i → i ≤ lam → ∀ {a b' : ℝ}, T.pl.t k < a →
      a < b' → b' < T.pl.t (k + 1) → b' < T.pl.Tstar →
      ∀ c c' : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ (Layer.shearCLM (T.pl.xi i s)) (e c') c) (Icc a b') ∧
        Kit.Weight.Bdd CS (T.pl.Ufan lam k) n (fun s ↦
          (Layer.shearCLM (T.pl.xi i s)) (e c') c) (Icc a b'))
    (hsm : ∀ k, 1 ≤ k → ∀ i, 1 ≤ i → i ≤ k →
      ContDiffOn ℝ ∞ (fun s ↦ SolutionConstruction.Reg.siteD T.pl i s -
        (T.conjFactor i s * T.pl.Omega i s) •
        Layer.shearCLM (T.pl.xi i s))
        (Icc (T.pl.tIn i) (T.pl.t (k + 1)))) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k → ∀ i, 1 ≤ i → i < l →
      ∀ {a b' : ℝ}, T.pl.t k < a → a < b' → b' < T.pl.t (k + 1) → b' < T.pl.Tstar → ∀ c c' : Fin 2,
        Kit.Weight.Bdd (CG * T.pl.sigmaFlat i) (T.pl.Ufan l k) n (fun s ↦
          (SolutionConstruction.Reg.siteD T.pl i s) (e c') c) (Icc a b') := by
  obtain ⟨Ce, hCe⟩ := hfan.err
  set CG : ℝ := (1 + Ξ₀) * (|Ce| * Bϖ + 2 ^ n * Kw * Mc * CS) with hCG
  refine ⟨CG, by positivity, ?_⟩
  intro k hk l _ hlk i hi hil a b' ha hab hb hbT c c'
  have hik : i ≤ k := hil.le.trans hlk
  have hikl : i < k := lt_of_lt_of_le hil hlk
  obtain ⟨ℓ, hℓ, hℓle⟩ := siteRows_of_nodeRows_ring_s_pot_1_aux_entry c c'
  obtain ⟨hWs, _⟩ := hW l k hlk
  obtain ⟨hWi, _⟩ := hW i k hik
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hsmi0 := hsm k hk i hi hik
  have htIni : T.pl.tIn i = T.pl.t (i - 1) := rfl
  have ha₀0 : 0 ≤ T.pl.tIn i := by
    rw [htIni]
    have := hSF.t_strictMono.monotone (Nat.zero_le (i - 1))
    rw [hSF.t_zero] at this
    exact this
  have ha₀k : T.pl.tIn i ≤ T.pl.t k := by rw [htIni]; exact hSF.t_strictMono.monotone (by omega)
  have ha₀a : T.pl.tIn i ≤ a := ha₀k.trans ha.le
  have hsmi : ContDiffOn ℝ ∞ (fun s ↦ SolutionConstruction.Reg.siteD T.pl i s -
      (T.conjFactor i s * T.pl.Omega i s) •
      Layer.shearCLM (T.pl.xi i s))
      (Ici (T.pl.tIn i) ∩ Iio (T.pl.t (k + 1))) := hsmi0.mono fun s hs ↦ ⟨hs.1, hs.2.le⟩
  set Ef : ℝ → (R2 →L[ℝ] R2) := fun s ↦
    SolutionConstruction.Reg.siteD T.pl i s - (T.conjFactor i s * T.pl.Omega i s) •
      Layer.shearCLM (T.pl.xi i s) with hEf
  set E : ℝ → ℝ := fun s ↦ (Ef s) (e c') c with hE
  set q : ℝ → ℝ := fun s ↦ T.conjFactor i s * T.pl.Omega i s with hq
  set Sh : ℝ → ℝ := fun s ↦ (Layer.shearCLM (T.pl.xi i s)) (e c') c with hSh
  have hsplit : ∀ s, (SolutionConstruction.Reg.siteD T.pl i s) (e c') c = E s + q s * Sh s := by
    intro s
    simp only [hE, hEf, hq, hSh, sub_apply, smul_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hEfS : ContDiffOn ℝ ∞ Ef (Icc a b') := hsmi0.mono fun s hs ↦
      ⟨ha₀a.trans hs.1, hs.2.trans hb.le⟩
  have hES : ContDiffOn ℝ ∞ E (Icc a b') := by fun_prop
  obtain ⟨hqS, hqB⟩ := hconjOm k hk l hlk i hil.le ha hab hb hbT
  obtain ⟨hShS, hShB⟩ := hShear k hk l hlk i hi hil.le ha hab hb hbT c c'
  have hEB : Kit.Weight.Bdd ((1 + Ξ₀) * (|Ce| * Bϖ) * T.pl.sigmaFlat i) (T.pl.Ufan l k) n E
      (Icc a b') := by
    intro m hm x hx
    have hxI : x ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) := ⟨ha.le.trans hx.1, lt_of_le_of_lt hx.2 hb⟩
    have hxT : x < T.pl.Tstar := lt_of_le_of_lt hx.2 hbT
    have hx0 : T.pl.tIn i < x := lt_of_le_of_lt ha₀k (lt_of_lt_of_le ha hx.1)
    have e1 : iteratedDerivWithin m E (Icc a b') x = ℓ (iteratedDerivWithin m Ef (Icc a b') x) := by
      have : E = fun s ↦ ℓ (Ef s) := by funext s; rw [hℓ]
      rw [this]; exact Kit.iteratedDerivWithin_comp_left_Icc ℓ hab hEfS m hx
    have hU : T.pl.Ufan i k m ≤ (1 + Ξ₀) * T.pl.Ufan l k m := hUmono i l k hil.le hlk m hm
    have hlt := hikl
    rw [e1]
    refine (hℓle _).trans ?_
    have e2 : iteratedDerivWithin m Ef (Icc a b') x = iteratedDerivWithin m Ef (Ici 0) x := by
      rw [timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra Ef ha₀a hab hb hsmi m x hx,
        siteRows_of_nodeRows_ring_s_pot_1_aux_IciCongr Ef ha₀0 hx0 m]
    rw [e2]
    have h := ((hCe m hm k hk i hi hlt x hxI hxT).1)
    refine h.trans ?_
    have h1 : Ce * T.pl.psi0 (i + 1) * T.pl.varpiS i * T.pl.Ufan i k m ≤
        |Ce| * (Bϖ * T.pl.sigmaFlat i) * ((1 + Ξ₀) * T.pl.Ufan l k m) := by
      have hpv : 0 ≤ T.pl.psi0 (i + 1) * T.pl.varpiS i := mul_nonneg (hψpos i).le (hϖpos i).le
      have hσi := hσ0 i
      calc Ce * T.pl.psi0 (i + 1) * T.pl.varpiS i * T.pl.Ufan i k m
          = Ce * ((T.pl.psi0 (i + 1) * T.pl.varpiS i) * T.pl.Ufan i k m) := by ring
        _ ≤ |Ce| * ((T.pl.psi0 (i + 1) * T.pl.varpiS i) * T.pl.Ufan i k m) :=
            mul_le_mul_of_nonneg_right (le_abs_self Ce) (mul_nonneg hpv (hWi.pos m).le)
        _ = |Ce| * (T.pl.psi0 (i + 1) * T.pl.varpiS i) * T.pl.Ufan i k m := by ring
        _ ≤ |Ce| * (Bϖ * T.pl.sigmaFlat i) * ((1 + Ξ₀) * T.pl.Ufan l k m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hϖσ i hi) (abs_nonneg _)) hU (hWi.pos m).le
              (mul_nonneg (abs_nonneg _) (mul_nonneg hBϖ hσi))
    exact h1.trans (le_of_eq (by ring))
  have hPB : Kit.Weight.Bdd (2 ^ n * Kw * (Mc * T.pl.sigmaFlat i) * CS) (T.pl.Ufan l k) n
      (fun s ↦ q s * Sh s) (Icc a b') :=
    Kit.Weight.Bdd.mul hab hWs (hqS.of_le (by exact_mod_cast le_top))
      (hShS.of_le (by exact_mod_cast le_top)) hqB hShB
  have hsum := Kit.Weight.Bdd.add hab (hES.of_le (by exact_mod_cast le_top))
    ((hqS.mul hShS).of_le (by exact_mod_cast le_top)) hEB hPB
  intro m hm x hx
  have h := hsum m hm x hx
  rw [show (fun s ↦ (SolutionConstruction.Reg.siteD T.pl i s) (e c') c) = fun s ↦
      E s + q s * Sh s from funext hsplit]
  refine h.trans ?_
  have hσi := hσ0 i
  have hUm : 0 ≤ T.pl.Ufan l k m := (hWs.pos m).le
  have hx : 0 ≤ Ξ₀ * (2 ^ n * Kw * Mc * CS) * T.pl.sigmaFlat i * T.pl.Ufan l k m := by positivity
  have e : CG * T.pl.sigmaFlat i * T.pl.Ufan l k m =
      ((1 + Ξ₀) * (|Ce| * Bϖ) * T.pl.sigmaFlat i + 2 ^ n * Kw * (Mc * T.pl.sigmaFlat i) * CS) *
        T.pl.Ufan l k m +
        Ξ₀ * (2 ^ n * Kw * Mc * CS) * T.pl.sigmaFlat i * T.pl.Ufan l k m := by rw [hCG]; ring
  rw [e]; linarith

/-- Weighted bounds `CG σ_flat k` on the entries of the displacement `siteD k` after the manoeuvre
start. -/
theorem siteRows_of_nodeRows_ring_s_pot_1_aux_Golder_self (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (n : ℕ) (Kw : ℝ) (hKw : 1 ≤ Kw)
    (hW : ∀ l k, l ≤ k → Kit.Weight.SubMult Kw (T.pl.Ufan l k) ∧ 1 ≤ T.pl.Ufan l k 0)
    (Mc : ℝ) (hMc : 0 ≤ Mc)
    (hconjOm : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ l', l' ≤ lam → ∀ {a b' : ℝ}, T.pl.t k < a → a < b' →
      b' < T.pl.t (k + 1) → b' < T.pl.Tstar →
      ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a b') ∧
      Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (T.pl.Ufan lam k) n (fun s ↦
        T.conjFactor l' s * T.pl.Omega l' s) (Icc a b'))
    (CS : ℝ) (hCS : 0 ≤ CS)
    (hShear : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ i, 1 ≤ i → i ≤ lam → ∀ {a b' : ℝ}, T.pl.t k < a →
      a < b' → b' < T.pl.t (k + 1) → b' < T.pl.Tstar →
      ∀ c c' : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ (Layer.shearCLM (T.pl.xi i s)) (e c') c) (Icc a b') ∧
        Kit.Weight.Bdd CS (T.pl.Ufan lam k) n (fun s ↦
          (Layer.shearCLM (T.pl.xi i s)) (e c') c) (Icc a b'))
    (Cself : ℝ) (hCself : 0 ≤ Cself)
    (hself : ∀ k, 1 ≤ k → ∀ {a b' : ℝ}, T.pl.manStart (k + 1) < a → a < b' → b' < T.pl.t (k + 1) →
      b' < T.pl.Tstar → ∀ c c' : Fin 2,
      Kit.Weight.Bdd (Cself * T.pl.sigmaFlat k) (T.pl.Ufan k k) n
        (fun s ↦ (SolutionConstruction.Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
          Layer.shearCLM (T.pl.xi k s)) (e c') c) (Icc a b'))
    (hsm : ∀ k, 1 ≤ k → ∀ i, 1 ≤ i → i ≤ k →
      ContDiffOn ℝ ∞ (fun s ↦ SolutionConstruction.Reg.siteD T.pl i s -
        (T.conjFactor i s * T.pl.Omega i s) •
        Layer.shearCLM (T.pl.xi i s))
        (Icc (T.pl.tIn i) (T.pl.t (k + 1)))) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ k, 1 ≤ k →
      ∀ {a b' : ℝ}, T.pl.manStart (k + 1) < a → a < b' → b' < T.pl.t (k + 1) → b' < T.pl.Tstar →
      ∀ c c' : Fin 2,
        Kit.Weight.Bdd (CG * T.pl.sigmaFlat k) (T.pl.Ufan k k) n (fun s ↦
          (SolutionConstruction.Reg.siteD T.pl k s) (e c') c) (Icc a b') := by
  set CG : ℝ := Cself + 2 ^ n * Kw * Mc * CS with hCG
  refine ⟨CG, by positivity, ?_⟩
  intro k hk a b' haM hab hb hbT c c'
  obtain ⟨ℓ, hℓ, _⟩ := siteRows_of_nodeRows_ring_s_pot_1_aux_entry c c'
  obtain ⟨hWs, _⟩ := hW k k le_rfl
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have ha : T.pl.t k < a := by
    have hred := staircase_facts_ring_red_aux NStar Cr Cg T hT (k + 1) (by omega)
    have h1 := (hred.man_mem (k + 1) (by omega) le_rfl).1
    simp only [Nat.add_sub_cancel] at h1
    exact h1.trans haM
  have ha₀a : T.pl.tIn k ≤ a := by
    change T.pl.t (k - 1) ≤ a; exact (hSF.t_strictMono.monotone (Nat.sub_le k 1)).trans ha.le
  set Ef : ℝ → (R2 →L[ℝ] R2) := fun s ↦
    SolutionConstruction.Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
      Layer.shearCLM (T.pl.xi k s) with hEf
  set E : ℝ → ℝ := fun s ↦ (Ef s) (e c') c with hE
  set q : ℝ → ℝ := fun s ↦ T.conjFactor k s * T.pl.Omega k s with hq
  set Sh : ℝ → ℝ := fun s ↦ (Layer.shearCLM (T.pl.xi k s)) (e c') c with hSh
  have hsplit : ∀ s, (SolutionConstruction.Reg.siteD T.pl k s) (e c') c = E s + q s * Sh s := by
    intro s
    simp only [hE, hEf, hq, hSh, sub_apply, smul_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hEfS : ContDiffOn ℝ ∞ Ef (Icc a b') := (hsm k hk k hk le_rfl).mono fun s hs ↦
      ⟨ha₀a.trans hs.1, hs.2.trans hb.le⟩
  have hES : ContDiffOn ℝ ∞ E (Icc a b') := by fun_prop
  obtain ⟨hqS, hqB⟩ := hconjOm k hk k le_rfl k le_rfl ha hab hb hbT
  obtain ⟨hShS, hShB⟩ := hShear k hk k le_rfl k hk le_rfl ha hab hb hbT c c'
  have hEB : Kit.Weight.Bdd (Cself * T.pl.sigmaFlat k) (T.pl.Ufan k k) n E (Icc a b') :=
    hself k hk haM hab hb hbT c c'
  have hPB : Kit.Weight.Bdd (2 ^ n * Kw * (Mc * T.pl.sigmaFlat k) * CS) (T.pl.Ufan k k) n
      (fun s ↦ q s * Sh s) (Icc a b') :=
    Kit.Weight.Bdd.mul hab hWs (hqS.of_le (by exact_mod_cast le_top))
      (hShS.of_le (by exact_mod_cast le_top)) hqB hShB
  have hsum := Kit.Weight.Bdd.add hab (hES.of_le (by exact_mod_cast le_top))
    ((hqS.mul hShS).of_le (by exact_mod_cast le_top)) hEB hPB
  intro m hm x hx
  have h := hsum m hm x hx
  rw [show (fun s ↦ (SolutionConstruction.Reg.siteD T.pl k s) (e c') c) = fun s ↦
      E s + q s * Sh s from funext hsplit]
  refine h.trans (le_of_eq ?_)
  rw [hCG]; ring

end SolutionConstruction
end Ring
end EulerBlowup
