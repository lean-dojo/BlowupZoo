/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanOrderZero.Bounds
import BoussinesqBlowup.TowerEstimates.TheoremR.Rates.CovectorRates
import EulerBlowup.SolutionConstruction.FanRing.Exceptional.FanKit
import EulerBlowup.SolutionConstruction.TimeRegularity.NodeRelB.TowerStep
import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import EulerBlowup.SolutionConstruction.TimeRegularity.NodeRelB
import CAS.CEGA
import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore.Repack

/-!
# Node, control and reduced rows at the next order

Given the time regularity at order `j`, the derivative of order `j + 2` of the centre is bounded on
`[0, Tstar)` (`node_deriv_bound`), and the relative node position has graded rows of order up to
`j + 2`, pinned after `t_m` and growing before it (`nodeRel_deriv_bound`). The control `ψ` has
bounded time derivatives up to order `j + 2` from the rows of `sk` (`controlRows_ring_succ`), and
the fan bounds and the reduced structure hold at order `j + 2` (`reducedRows_ring_succ`).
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

/-- The derivative of order `j + 2` of the centre `xc` is bounded on `[0, Tstar)`, given the time
regularity at order `j`. -/
theorem node_deriv_bound (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (j : ℕ) (hj : TimeRegR Cr Cg K hK χ₀ hχ η b T j) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin (j + 2) T.xc (Ici 0) t‖ ≤ C := by
  have hred := fun k (hk : 1 ≤ k) ↦ (hT.state k hk).1
  have hsm : StrictMono T.pl.t := fun a c hac ↦
    (hred (c + 1) (by omega)).t_mono (show a ≤ c + 1 by omega) (show c ≤ c + 1 by omega) hac
  have hmono : Monotone T.pl.t := hsm.monotone
  have ht0 : T.pl.t 0 = 0 := (hred 1 le_rfl).t_zero
  obtain ⟨hbdd, htT, -⟩ := Tstar_finite NStar Cr Cg T hT
  obtain ⟨h100, _, hone, hlmono, hsq, _⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hNK : ∀ k, 1 ≤ k → T.NodeKinematics k (T.pl.t (k + 1)) := fun k hk ↦ by
    obtain ⟨_, hrun⟩ := hT.run k hk
    exact hrun.nodeKin
  have hUL := node_deriv_bound_s_pot_6_aux_hUL_layer NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  have hUL0' := node_deriv_bound_s_pot_6_aux_hUL_base NStar Cr Cg K hK χ₀ hχ η T hT
  have hUL0 : ∀ τ, 0 < τ → τ < T.pl.Tstar → ContDiffOn ℝ ∞ (fun s ↦ T.pl.uL 0 s 0) (Ioo 0 τ) :=
    fun τ h0 hτ ↦
    (hUL0' τ h0 hτ).mono Ioo_subset_Icc_self
  have hNm : ∀ m, 1 ≤ m → T.pl.N m = (T.pl.P m).N := fun m hm ↦ by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hβ : ∀ m, 1 ≤ m → 0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80 := fun m hm ↦ by
    obtain ⟨h1, h2, -⟩ := (hred m hm).beta_dyadic m m hm le_rfl le_rfl; exact ⟨h1, h2⟩
  obtain ⟨Cσ, hCσ, hσ⟩ := sigmaFlat_le_pow NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  have hψ : ∀ m, 1 ≤ m → 0 ≤ T.pl.psi0 (m + 1) ∧ T.pl.psi0 (m + 1) ≤ max 1 (T.pl.psi0 1) :=
    psi0_succ_le_max_ring NStar Cr Cg T hT
  obtain ⟨mstar, hm0⟩ := m0_eventually_ge NStar Cr Cg T hT j
  have hthr : ∀ m, 1 ≤ m → SolutionConstruction.NthrReg Pr Cg (T.pl.P m).β ≤ T.pl.N m := fun m hm ↦
    (hΘ.nreg _ (hβ m hm).1).trans (hT.thresholds m hm)
  have hNprev : ∀ m, 1 ≤ m → T.pl.N (m - 1) ≤ Real.log (T.pl.N m) ^ Cg (T.pl.P m).β := by
    intro m hm
    have hI : T.pl.t m ∈ T.pl.I m := ⟨le_rfl, hmono (Nat.le_succ m)⟩
    obtain ⟨-, -, ⟨R, -, -, Kc, hH, -, -⟩, -⟩ := hT.older m hm (T.pl.t m) hI m hm le_rfl
    have hg := hH.gauge.Nprev.2
    have hlog1 : 1 ≤ Real.log (T.pl.N m) := by have := hlmono 1 m le_rfl hm; linarith
    have hcr : Cr (T.pl.P m).β ≤ Cg (T.pl.P m).β := hΘ.crle _ (hβ m hm).1 (hβ m hm).2
    unfold LayerParams.gauge at hg
    rw [← hNm m hm] at hg
    exact hg.trans (Real.rpow_le_rpow_of_exponent_le hlog1 hcr)
  have hN2 : 2 ≤ T.pl.N 1 := by
    have h := Real.add_one_le_exp (Real.log (T.pl.N 1))
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (hone 1))] at h; linarith
  obtain ⟨Cχ, _, hcw⟩ := cwt_rows_ring NStar Cr Cg T hT (j + 1)
  have hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m) := fun m hm ↦ by
    have := hlmono 1 m le_rfl hm; linarith [h100]
  obtain ⟨Kc, Lr, Ls, Ls', Lv, Lv', B, _, hrows, hB⟩ :=
    node_deriv_bound_s_asm_6_aux_inputs_core3 Cr Cg K hK χ₀ hχ T j hj.sites hN2
    (fun m _ ↦ hsq m) hone hNm hβ Cσ hCσ hσ (max 1 (T.pl.psi0 1)) (le_max_left _ _) hψ mstar hm0
      hthr hNprev hlog1 hΘ.cg
  have hcr : ∀ m : ℕ, ∃ C : ℝ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
      ‖iteratedDerivWithin (j + 1) (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤ C := by
    intro m
    by_cases hm : 1 ≤ m
    · obtain ⟨C, hC⟩ := (hrows m hm).2.2.2.2.2.nodeVelCrude (j + 1) le_rfl
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hm⟩
  choose Ccr hCcr using hcr
  set Row : ℕ → ℝ := fun m ↦
      if j ≤ (T.pl.P m).m0 then
      Ls m ^ (j + 1) * Lv m + Ls' m ^ (j + 2) * Lv' m else max (Ccr m) 0 with hRow
  have hpinP0 : ∀ m, 1 ≤ m → 0 ≤ Ls m ^ (j + 1) * Lv m :=
    fun m hm ↦ mul_nonneg (pow_nonneg (hrows m hm).2.1 _) (hrows m hm).2.2.2.1
  have hpinG0 : ∀ m, 1 ≤ m → 0 ≤ Ls' m ^ (j + 2) * Lv' m :=
    fun m hm ↦ mul_nonneg (pow_nonneg (hrows m hm).2.2.1 _) (hrows m hm).2.2.2.2.1
  have hpin0 : ∀ m, 1 ≤ m → 0 ≤ Ls m ^ (j + 1) * Lv m + Ls' m ^ (j + 2) * Lv' m :=
    fun m hm ↦ add_nonneg (hpinP0 m hm) (hpinG0 m hm)
  have htIn0' : ∀ m, 0 ≤ T.pl.tIn m := fun m ↦ by
    change 0 ≤ T.pl.t (m - 1); rw [← ht0]; exact hmono (Nat.zero_le _)
  have hsubT : ∀ m k, Ioo (T.pl.tIn m) (T.pl.t (k + 1)) ⊆ Ico 0 T.pl.Tstar := fun m k s hs ↦
    ⟨(htIn0' m).trans hs.1.le, hs.2.trans (htT _)⟩
  have hULw : ∀ m, 1 ≤ m → ∀ k, 1 ≤ k → m ≤ k + 1 →
      ContDiffOn ℝ ∞ (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ioo (T.pl.tIn m) (T.pl.t (k + 1))) :=
        fun m hm k hk hmk ↦
    ((hcw m hm).1.mono (hsubT m k)).smul (hUL m hm k hk hmk)
  have hroww : ∀ m, 1 ≤ m → ∀ k, 1 ≤ k → m ≤ k + 1 → ∀ t ∈ Ioo (T.pl.tIn m) (T.pl.t (k + 1)),
      ‖iteratedDerivWithin (j + 1) (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤ Row m := by
    intro m hm k _ _ t ht
    simp only [hRow]
    split_ifs with hg
    · obtain ⟨hP, hG⟩ := (hrows m hm).2.2.2.2.2.nodeVel hg (j + 1) le_rfl t (hsubT m k ht) ht.1
      by_cases htm : T.pl.t m ≤ t
      · exact (hP htm).trans (by linarith [hpinG0 m hm])
      · exact (hG (lt_of_not_ge htm)).trans (by linarith [hpinP0 m hm])
    · exact (hCcr m hm t (hsubT m k ht) ht.1).trans (le_max_left _ _)
  set Hc : ℝ := ∑ m ∈ Finset.Ico 1 mstar, max (Ccr m) 0
  have hRowle : ∀ m, 1 ≤ m → Row m ≤ (Ls m ^ (j + 1) * Lv m + Ls' m ^ (j + 2) * Lv' m) +
      (if m < mstar then max (Ccr m) 0 else 0) := by
    intro m hm
    have hif0 : 0 ≤ (if m < mstar then max (Ccr m) 0 else 0) := by
      split_ifs <;> [exact le_max_right _ _; exact le_rfl]
    by_cases hg : j ≤ (T.pl.P m).m0
    · have hR : Row m = Ls m ^ (j + 1) * Lv m + Ls' m ^ (j + 2) * Lv' m := by
        simp only [hRow, ite_eq_left hg]
      rw [hR]; linarith
    · have hR : Row m = max (Ccr m) 0 := by simp only [hRow, ite_eq_right hg]
      have hms : m < mstar := by
        by_contra h
        exact hg
            (by have h2 := hm0 m
                 (not_lt.mp h); unfold LayerParams.m0; unfold Tower.m0β at h2; exact h2)
      rw [hR, ite_eq_left hms]; linarith [hpin0 m hm]
  have hBRow : ∀ k, ∑ m ∈ Finset.Icc 1 (k + 1), Row m ≤ B + Hc := by
    intro k
    have h1 : ∑ m ∈ Finset.Icc 1 (k + 1), Row m ≤
        ∑ m ∈ Finset.Icc 1 (k + 1),
          ((Ls m ^ (j + 1) * Lv m + Ls' m ^ (j + 2) * Lv' m) +
            (if m < mstar then max (Ccr m) 0 else 0)) :=
      Finset.sum_le_sum fun m hm ↦ hRowle m (Finset.mem_Icc.mp hm).1
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ m ∈ Finset.Icc 1 (k + 1), (if m < mstar then max (Ccr m) 0 else 0) ≤ Hc := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ ↦ le_max_right _ _)
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      exact Finset.mem_Ico.mpr ⟨hm.1.1, hm.2⟩
    linarith [hB k]
  obtain ⟨thr4, Kc', hKc', hNring⟩ := hΘ.nring
  have hnear := (node_near_ring NStar Cr Cg thr4 Kc' hKc' hNring hΘ.cg T hT).2
  have h0 : ∀ t ∈ Ico 0 T.pl.Tstar, (0 : R2) ∈ Layer.halfPlaneN g (T.xc t) := fun t ht ↦ by
    change 0 < g.radN (T.xc t) 0
    unfold RingGeom.radN; rw [add_zero]; exact (hnear t ht).2.2.2
  have htIn0 : T.pl.tIn 0 = 0 := by change T.pl.t (0 - 1) = 0; simpa using ht0
  have hbaseEx : ∀ j' ≤ j + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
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
    refine ⟨max (CbaseRT Pr g b κc T (PsiMax T) (XMax T) j' k) 0, le_max_right _ _, fun t ht ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hj.base j' hj' k t ht
    have hm : ENNReal.ofReal (CbaseRT Pr g b κc T (PsiMax T) (XMax T) j' k) ≤
        ENNReal.ofReal (max (CbaseRT Pr g b κc T (PsiMax T) (XMax T) j' k) 0) :=
          ENNReal.ofReal_le_ofReal (le_max_left _ _)
    exact ⟨h1.trans hm, h2.trans hm, fun i ↦ (h3 i).trans hm⟩
  obtain ⟨C0, hbase1⟩ := node_deriv_bound_s_pot_6_aux_R1 T j hbaseEx htIn0 h0 hUL0'
  refine ⟨C0 + (B + Hc), node_deriv_bound_s_pot_6_aux_main2 T hsm ht0 hbdd htT hNK hj.node_smooth
      hULw hUL0 j Row hroww
    (B + Hc) hBRow C0 hbase1⟩

/-- Graded rows of order up to `j + 2` of the relative node position, pinned after `t_m` and growing
before it, with crude bounds, given the time regularity at order `j`. -/
theorem nodeRel_deriv_bound (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ) (hj : TimeRegR Cr Cg K hK χ₀ hχ η b T j)
    (hsteer : ∀ j' ≤ j + 1, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (EsteerKinR g b η (PsiMax T) (XMax T) j' k))
    (hρ : ∃ Kρ : ℝ, 0 ≤ Kρ ∧ ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖T.nodeRel m t‖ ≤ Kρ * T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m) :
    (∃ Kn : ℝ, 1 ≤ Kn ∧ ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ j + 2 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T (j + 1) m) * (Kn * Rnd Cg T (j + 1) m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T (j + 1) m) * (Kn * RndGrow Cg T (j + 1) m) ^ (j' - 1))) ∧
    (∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ j + 2 → ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ C) := by
  exact ⟨nodeRel_deriv_bound_s_pot_6_aux_pinned NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hj hsteer hρ,
    nodeRel_deriv_bound_s_pot_6_aux_crude NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hj hsteer hρ⟩

/-- The control `ψ` has bounded time derivatives up to order `j + 2`, from the rows of `sk`. -/
theorem controlRows_ring_succ (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (j : ℕ) (Ψ : ℕ → ℝ) (hΨ1 : ∀ i, 1 ≤ Ψ i)
    (hctrl : ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.pl.Tstar, |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ Ψ j')
    (hred : SolutionConstruction.ReducedStruct T.pl (j + 1)) (hfan : FanBoundsR T (j + 1))
    (hElayers : ∃ CE : ℝ, 0 ≤ CE ∧ ∀ k, 1 ≤ k →
      (∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
        ContDiffOn ℝ ∞ (fun u ↦ MgradLayers T k u) (Icc a' b')) ∧
      ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) → ∀ i i' : Fin 2,
        Kit.Weight.Bdd (CE * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun m ↦ T.pl.varpiS k ^ m) (j + 1)
          (fun s ↦ inner ℝ (e i) ((MgradLayers T k s) (e i'))) (Icc a' b'))
    (hSk : ∃ CS : ℝ, 0 ≤ CS ∧ ∀ k, 1 ≤ k →
      ContDiffOn ℝ ∞ (sk η T k) (Icc (T.pl.t k) (T.pl.t (k + 1))) ∧
      (∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), |sk η T k u| ≤ 1 / 2) ∧
      ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
        Kit.Weight.Bdd (CS * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun m ↦ T.pl.varpiS k ^ m) (j + 1)
          (sk η T k) (Icc a' b')) :
            ∀ j' ≤ j + 2, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
              |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ ψbar := by
  intro j' hj'
  by_cases hle : j' ≤ j + 1
  · exact ⟨Ψ j', hctrl j' hle⟩
  obtain rfl : j' = j + 2 := by omega
  have hred' : ∀ k, 1 ≤ k → T.StateRed Cg k := fun k hk ↦ (hT.state k hk).1
  have hmono : Monotone T.pl.t := by
    intro a b' hab
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact ((hred' (b' + 1) (by omega)).t_mono (show a ≤ b' + 1 by omega)
          (show b' ≤ b' + 1 by omega) h).le
  obtain ⟨hbdd, htlt, -⟩ := Tstar_finite NStar Cr Cg T hT
  have ht00 : T.pl.t 0 = 0 := (hred' 1 le_rfl).t_zero
  obtain ⟨CS, hCS⟩ := hred.strue
  obtain ⟨CC0, hCC0⟩ := hred.childC
  have hfs := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨ΞN, hΞN⟩ := SolutionConstruction.Xi_bound NStar T.pl hT.toCore (j + 2)
  obtain ⟨Ξ2, hΞ2⟩ := SolutionConstruction.Xi_bound NStar T.pl hT.toCore 2
  have hCC1 : (1 : ℝ) ≤ max CC0 1 := le_max_right _ _
  obtain ⟨CP, hCP0, hP⟩ := ReducedSystem.flatRealizedControl_derivs_bounded (j + 2)
    (-(2 * max CC0 1 + 28 * (Real.exp (-4) / flatZ))) (2 * max CC0 1 + 28 * (Real.exp (-4) / flatZ))
    (1 / 5) (8 / 5) (99 / 100) 7 (by norm_num) (by norm_num)
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨ΨU, hΨU0, hΨU⟩ : ∃ ΨU : ℝ, 0 ≤ ΨU ∧ ∀ i ≤ j + 1, ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin i T.pl.ψ (Ici 0) t| ≤ ΨU := by
    refine ⟨∑ i ∈ Finset.range (j + 2), Ψ i, Finset.sum_nonneg fun i _ ↦
        zero_le_one.trans (hΨ1 i), fun i hi t ht ↦ ?_⟩
    have h2 : Ψ i ≤ ∑ i' ∈ Finset.range (j + 2), Ψ i' :=
      Finset.single_le_sum (f := Ψ) (fun i' _ ↦ zero_le_one.trans (hΨ1 i'))
        (Finset.mem_range.2 (by omega))
    exact (hctrl i hi t ht).trans h2
  have hcur := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hnodeS : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))) :=
    fun k i _ ↦
    (hΘ.node i).mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 (htlt (k + 1))⟩
  obtain ⟨M, hM1, hkit⟩ := fan_kit_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnodeS (j + 1) hfan hcur
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  obtain ⟨CE, hCE0, hEL⟩ := hElayers
  obtain ⟨CSk, hCSk0, hSK⟩ := hSk
  set CM : ℝ := 16 * 4 ^ (j + 1) * (1 : ℝ) ^ 2 *
      ((2 * M + 1) ^ 4 * ((2 ^ (j + 1) * (1 : ℝ) * (4 * M ^ 2 + 1) + 1) ^ (j + 1)) ^ 2)
    with hCM
  have hCM0 : 0 ≤ CM := by rw [hCM]; positivity
  set A0 : ℝ := |CS| + CM * CE * ΞN + 2 ^ (j + 1) * ((j : ℝ) + 2) * ΨU * CSk * (Ξ2 + ΞN) +
    CP * (1 + max CC0 1) ^ (j + 2) * ΞN with hA0
  refine ⟨2 * A0 + |CS| + CP * (1 + max CC0 1) ^ (j + 2) * ΞN, fun t ht ↦ ?_⟩
  obtain ⟨k, htk⟩ : ∃ k, t ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) := by
    classical
    have hex : ∃ k, t < T.pl.t k := by
      have h := ht.2
      unfold Tower.TowerData.Tstar at h
      exact (lt_ciSup_iff hbdd).1 h
    have hm : t < T.pl.t (Nat.find hex) := Nat.find_spec hex
    have hm0 : Nat.find hex ≠ 0 := by cas
    obtain ⟨m, hmdef⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
    refine ⟨m, ?_, by rw [← hmdef]; exact hm⟩
    have := Nat.find_min hex (show m < Nat.find hex by omega)
    exact not_lt.1 this
  have htk0 : 0 ≤ T.pl.t k := by rw [← ht00]; exact hmono (Nat.zero_le k)
  have htk1T : T.pl.t (k + 1) < T.pl.Tstar := htlt (k + 1)
  have hψ : 0 < T.pl.psi0 (k + 1) ∧ T.pl.psi0 (k + 1) ≤ 1 / 100 := by
    have hI : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, hmono (Nat.le_succ _)⟩
    obtain ⟨-, -, hst, -, -⟩ :=
      hT.older (k + 1) (by omega) (T.pl.t (k + 1)) hI (k + 1) (by omega) le_rfl
    have hst' : T.StagePDEAtRing Cr (k + 1) (T.pl.t (k + 1)) := hst
    obtain ⟨R, -, -, Kc, hH, -⟩ := hst'
    have hG := hH.gauge
    refine ⟨hG.psi0_pos, ?_⟩
    have h := hG.psi0_le
    change (T.pl.P (k + 1)).psi0 ≤ 1 / 100
    norm_num at h ⊢; exact h
  have hϖ : 0 < T.pl.varpiS k := (hfs.pos k).2
  have hΞNk := hΞN k
  have hΞ2k := hΞ2 k
  have hξk0 : 0 ≤ T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2) :=
    mul_nonneg hψ.1.le (pow_nonneg hϖ.le _)
  have hCrow : ∀ i, 1 ≤ i → i ≤ j + 2 → ∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))),
      |iteratedDerivWithin i (fun s' ↦ T.pl.childC k (T.pl.ofSlow k s'))
          (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ max CC0 1 :=
    fun i _ hin s hs ↦ (hCC0 i (by omega) k s hs).trans (le_max_left _ _)
  have hCsm := hred.childC_smooth k
  have hPk : ∀ (σv D sv smax : ℝ) (Cfun : ℝ → ℝ),
      σv ∈ Icc (-(2 * max CC0 1 + 28 * (Real.exp (-4) / flatZ)))
        (2 * max CC0 1 + 28 * (Real.exp (-4) / flatZ)) →
      D ∈ Icc (1 / 5 : ℝ) (8 / 5) → 0 < sv → sv + D ≤ smax →
      ContDiffOn ℝ ∞ Cfun (Icc 0 smax) →
      (∀ s ∈ Icc sv smax, Cfun s ∈ Icc (99 / 100 : ℝ) 7) →
      (∀ i, 1 ≤ i → i ≤ j + 2 →
        ∀ s ∈ Icc 0 smax, |iteratedDerivWithin i Cfun (Icc 0 smax) s| ≤ max CC0 1 ^ i) →
      ContDiffOn ℝ ∞ (ReducedSystem.flatRealizedControl (T.pl.psi0 (k + 1)) σv D sv Cfun)
        (Icc 0 smax) →
      ∀ i ≤ j + 2, ∀ s ∈ Icc 0 smax,
        |iteratedDerivWithin i (ReducedSystem.flatRealizedControl (T.pl.psi0 (k + 1)) σv D sv Cfun)
            (Icc 0 smax) s| ≤
          CP * (1 + max CC0 1) ^ i :=
    fun σv D sv smax Cfun hσ hD hsv hsm hCf hrg hCd hp ↦
      hP (T.pl.psi0 (k + 1)) σv D sv smax (max CC0 1) Cfun hψ.1 hψ.2 hσ hD hsv hsm
            (by positivity) hCf hrg hCd hp
  have hfin : ∀ X : ℝ, X ≤ 2 * (|CS| + CM * CE * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2)) +
        2 ^ (j + 1) * ((j : ℝ) + 2) * ΨU * CSk * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ 2 +
          T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2)) +
        CP * (1 + max CC0 1) ^ (j + 2) * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2))) →
      X ≤ 2 * A0 := by
    intro X hX
    refine hX.trans ?_
    rw [hA0]
    have h1 : CM * CE * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2)) ≤ CM * CE * ΞN :=
      mul_le_mul_of_nonneg_left hΞNk (mul_nonneg hCM0 hCE0)
    have h2 : 2 ^ (j + 1) * ((j : ℝ) + 2) * ΨU * CSk * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ 2 +
        T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2))
        ≤ 2 ^ (j + 1) * ((j : ℝ) + 2) * ΨU * CSk * (Ξ2 + ΞN) :=
      mul_le_mul_of_nonneg_left (add_le_add hΞ2k hΞNk) (by positivity)
    have h3 : CP * (1 + max CC0 1) ^ (j + 2) * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2)) ≤
        CP * (1 + max CC0 1) ^ (j + 2) * ΞN :=
      mul_le_mul_of_nonneg_left hΞNk (by positivity)
    linarith
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    obtain ⟨c, hrun⟩ := hT.run0
    have hSfun : T.StrueR 0 = fun _ ↦ 0 := funext fun u ↦ by
      unfold Tower.TowerData.StrueR
      rw [ite_eq_left rfl]
      exact BoussinesqBlowup.Tower.base_drive_Strue_zero T.pl u
    have key := timeReg_succ_control_aux_stage_ring K hK χ₀ hχ η T 0 c _ _ _ hrun htk0 (j + 2)
        (by omega) hψ.1 hψ.2 hϖ
      |CS| (fun t' _ ↦ by rw [hSfun, iteratedDeriv_const]; split_ifs <;> simp)
          (by rw [hSfun]; exact contDiffOn_const)
      (max CC0 1) hCC1 hCrow hCsm (fun t' ht' ↦ hT.drive 0 t' ⟨ht'.1, ht'.2.le⟩) CP hCP0 hPk t htk
    refine key.trans ?_
    have hA00 : 0 ≤ A0 := by
      rw [hA0]
      have : 0 ≤ ΞN := hξk0.trans hΞNk
      have : 0 ≤ Ξ2 := (mul_nonneg hψ.1.le (pow_nonneg hϖ.le 2)).trans hΞ2k
      positivity
    have h3 : CP * (1 + max CC0 1) ^ (j + 2) * T.pl.psi0 (0 + 1) * T.pl.varpiS 0 ^ (j + 2) ≤
        CP * (1 + max CC0 1) ^ (j + 2) * ΞN := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hΞNk (by positivity)
    linarith [abs_nonneg CS]
  · obtain ⟨hdum, hrun⟩ := hT.run k hkpos
    obtain ⟨cK1, hrunK1⟩ := hT.run (k + 1) (by omega)
    have htIn : T.pl.tIn k ≤ T.pl.t k := by unfold Tower.TowerData.tIn; exact hmono (Nat.sub_le k 1)
    have htt : T.pl.t k < T.pl.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
    have ht12 : T.pl.t (k + 1) < T.pl.t (k + 1 + 1) := hSF.t_strictMono (Nat.lt_succ_self _)
    have htkpos : 0 < T.pl.t k := by
      have := hSF.t_strictMono hkpos; rwa [ht00] at this
    have hIk1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, hmono (Nat.le_succ _)⟩
    obtain ⟨-, hlow, hxi, -, -⟩ :=
      fanBridge_kin_facts NStar Cr Cg K hK χ₀ hχ η T hT hΘ.core k (k + 1) hkpos (by omega) _ hIk1
    have hsubE : Icc (T.pl.t k) (T.pl.t (k + 1)) ⊆ Icc (T.pl.tIn k) (T.pl.t (k + 1)) :=
      Icc_subset_Icc htIn le_rfl
    have hxiS : ContDiffOn ℝ ∞ (T.pl.xiN k) (Icc (T.pl.t k) (T.pl.t (k + 1))) := hxi.mono hsubE
    have hneS : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), T.pl.xiN k u ≠ 0 := fun u hu h0 ↦ by
      have h := hlow u (hsubE hu); rw [h0, norm_zero] at h
      exact absurd h (not_le.2 (Real.rpow_pos_of_pos (by norm_num) _))
    obtain ⟨hMLs, hMLrows⟩ := hEL k hkpos
    obtain ⟨hsks, hskb, hskrows⟩ := hSK k hkpos
    set eL : ℝ → ℝ := fun u ↦
        -inner ℝ (unitVec (T.pl.xiN k u))
        ((MgradLayers T k u) (perp (unitVec (T.pl.xiN k u)))) with heL
    set dψ : ℝ → ℝ := fun u ↦ derivWithin T.pl.ψ (Ici 0) u with hdψ
    obtain ⟨thr4, Kc₁, hKc₁, hNring⟩ := hΘ.nring
    obtain ⟨-, hnear⟩ := node_near_ring NStar Cr Cg thr4 Kc₁ hKc₁ hNring hΘ.cg T hT
    have hidentO : ∀ u ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)), T.StrueR k u = T.pl.Strue k u + eL u +
        dψ u * sk η T k u := by
      intro u hu
      have hu0 : 0 < u := htkpos.trans hu.1
      have huT : u < T.pl.Tstar := hu.2.trans htk1T
      have huc : u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)) := ⟨hu.1.le, hu.2.le⟩
      obtain ⟨-, -, -, -, -, hSR⟩ :=
        fan_ident_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.core k hkpos u hu huT
      have hne := hneS u huc
      have hSt := Tower.lever_tilt_eq_excursion_aux_Strue T.pl k u hne
      have hJ : inner ℝ (unitVec (T.pl.xiN k u))
          ((Jop : R2 →L[ℝ] R2) (perp (unitVec (T.pl.xiN k u)))) = -1 := by
        rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux,
            Layer.perp_perp,
            inner_neg_right,
          real_inner_self_eq_norm_sq, Tower.frame2D_facts_aux_unit_norm _ hne]
        norm_num
      have hdd : dψ u = derivWithin T.pl.ψ (Ici 0) u := rfl
      have hxcu : ‖T.xc u‖ ≤ g.r₀ / 2 := by have h := (hnear u ⟨hu0.le, huT⟩).1; linarith [g.r₀_pos]
      rw [hSR, Mgrad_split_ring,
          Msteer_eq_ring NStar Cr Cg K hK χ₀ hχ η T hT k u hu0 huT hxcu, sk_eq_ring]
      simp only [heL, sub_apply, add_apply, smul_apply,
        inner_sub_right, inner_add_right, inner_smul_right, hJ]
      have hSt' : inner ℝ (unitVec (T.pl.xiN k u))
          ((T.pl.Dlt k u) (perp (unitVec (T.pl.xiN k u)))) =
          -(deriv T.pl.ψ u + T.pl.Strue k u) := by linarith
      rw [hSt', hdd]
      ring
    have hU : ContDiffOn ℝ ∞ (fun u ↦ unitVec (T.pl.xiN k u))
        (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
      have hn : ContDiffOn ℝ ∞ (fun u ↦ ‖T.pl.xiN k u‖) (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
        hxiS.norm ℝ hneS
      have hinv : ContDiffOn ℝ ∞ (fun u ↦ 1 / ‖T.pl.xiN k u‖) (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
        contDiffOn_const.div hn fun u hu ↦ (norm_pos_iff.2 (hneS u hu)).ne'
      exact (hinv.smul hxiS).congr fun u _ ↦ rfl
    have hUp : ContDiffOn ℝ ∞ (fun u ↦ perp (unitVec (T.pl.xiN k u)))
        (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
      SolutionConstruction.fan_order0_aux_perp_smooth.comp_contDiffOn hU
    have hU2 : UniqueDiffOn ℝ (Icc 0 (T.pl.t (k + 1 + 1))) :=
      uniqueDiffOn_Icc (htkpos.trans (htt.trans ht12))
    have hdψ2 : ContDiffOn ℝ ∞ (derivWithin T.pl.ψ (Icc 0 (T.pl.t (k + 1 + 1))))
        (Icc 0 (T.pl.t (k + 1 + 1))) :=
      ((contDiffOn_infty_iff_derivWithin hU2).1 hrunK1.smooth).2
    have hdψeq : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), dψ u =
        derivWithin T.pl.ψ (Icc 0 (T.pl.t (k + 1 + 1))) u := by
      intro u hu
      change derivWithin T.pl.ψ (Ici 0) u = _
      apply derivWithin_congr_set
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hu.2 ht12)] with v hv
      apply propext
      exact ⟨fun h ↦ ⟨h, (mem_Iio.1 hv).le⟩, fun h ↦ h.1⟩
    have hdψs : ContDiffOn ℝ ∞ dψ (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
      (hdψ2.mono (Icc_subset_Icc htkpos.le ht12.le)).congr hdψeq
    have hIk1' : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := hIk1
    obtain ⟨-, -, hst, -, -⟩ :=
      hT.older (k + 1) (by omega) (T.pl.t (k + 1)) hIk1' k hkpos (by omega)
    have hst' : T.StagePDEAtRing Cr k (T.pl.t (k + 1)) := hst
    obtain ⟨Rk, _, -, Kck, hHk, -⟩ := hst'
    have hDl : ContDiffOn ℝ ∞ (fun u ↦ fderiv ℝ (T.Vlt k u) (T.nodeRel k u))
        (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
      ((fan_step_ring_s_pot_8_aux_Dsmooth hHk.wf).mono hsubE).congr fun u hu ↦
        (fan_step_ring_s_pot_8_aux_DnodeAt T k _ u (htIn.trans hu.1) hu.2).symm
    have hψd : ContDiffOn ℝ ∞ (deriv T.pl.ψ) (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
      (hdψ2.mono (Icc_subset_Icc htkpos.le ht12.le)).congr fun u hu ↦
        (derivWithin_of_mem_nhds (Icc_mem_nhds (htkpos.trans_le hu.1)
          (lt_of_le_of_lt hu.2 ht12))).symm
    have hSsmR : ContDiffOn ℝ ∞ (T.StrueR k) (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
      fan_step_ring_s_pot_8_aux_strueR_smooth T k hkpos _ _ hxiS hDl hneS hψd
    have hψIcc : ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)),
        iteratedDerivWithin (j + 2) T.pl.ψ (Ici 0) u =
        iteratedDerivWithin (j + 2) T.pl.ψ (Icc 0 (T.pl.t (k + 1 + 1))) u := by
      intro u hu
      apply iteratedDerivWithin_congr_set
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hu.2 ht12)] with v hv
      apply propext
      exact ⟨fun h ↦ ⟨h, (mem_Iio.1 hv).le⟩, fun h ↦ h.1⟩
    have hcontD : ContinuousOn (fun u ↦ |iteratedDerivWithin (j + 2) T.pl.ψ (Ici 0) u|)
        (Icc (T.pl.t k) (T.pl.t (k + 1))) := by
      have hc0 : ContinuousOn (iteratedDerivWithin (j + 2) T.pl.ψ (Icc 0 (T.pl.t (k + 1 + 1))))
          (Icc 0 (T.pl.t (k + 1 + 1))) :=
        hrunK1.smooth.continuousOn_iteratedDerivWithin
          (WithTop.coe_le_coe.mpr (le_top (a := ((j + 2 : ℕ) : ℕ∞)))) hU2
      have hc := hc0.mono (Icc_subset_Icc htkpos.le ht12.le)
      exact (hc.congr fun u hu ↦ hψIcc u hu).abs
    obtain ⟨B0, hB0⟩ :=
      (isCompact_Icc : IsCompact
          (Icc (T.pl.t k) (T.pl.t (k + 1)))).exists_bound_of_continuousOn hcontD
    set Sψ : Set ℝ := (fun u ↦ |iteratedDerivWithin (j + 2) T.pl.ψ (Ici 0) u|) '' Ico (T.pl.t k)
        (T.pl.t (k + 1))
    have hSbdd : BddAbove Sψ := by
      refine ⟨B0, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have h := hB0 u ⟨hu.1, hu.2.le⟩
      rw [Real.norm_eq_abs, abs_abs] at h; exact h
    have hSne : Sψ.Nonempty := ⟨_, Set.mem_image_of_mem _ htk⟩
    set Bsup : ℝ := sSup Sψ
    have hBge : ∀ u ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
        |iteratedDerivWithin (j + 2) T.pl.ψ (Ici 0) u| ≤ Bsup :=
      fun u hu ↦ le_csSup hSbdd (Set.mem_image_of_mem _ hu)
    have hB0' : 0 ≤ Bsup := (abs_nonneg _).trans (hBge t htk)
    set Sbar : ℝ := |CS| + CM * CE * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2)) + 1 / 2 * Bsup +
      2 ^ (j + 1) * ((j : ℝ) + 2) * ΨU * CSk * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ 2 +
        T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2))
      with hSbar
    have hSrow : ∀ t' ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
        |iteratedDeriv (j + 1) (T.StrueR k) t'| ≤ Sbar := by
      intro t' ht'
      have ht'0 : 0 < t' := htkpos.trans ht'.1
      have ht'c : t' ∈ Icc (T.pl.t k) (T.pl.t (k + 1)) := ⟨ht'.1.le, ht'.2.le⟩
      have ht'k : t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) := ⟨ht'.1.le, ht'.2⟩
      have hstageN : Icc (T.pl.t k) (T.pl.t (k + 1)) ∈ 𝓝 t' := Icc_mem_nhds ht'.1 ht'.2
      set a' : ℝ := (T.pl.t k + t') / 2 with ha'
      set b' : ℝ := (t' + T.pl.t (k + 1)) / 2 with hb'
      have ha : T.pl.t k < a' := by rw [ha']; linarith [ht'.1]
      have hb : b' < T.pl.t (k + 1) := by rw [hb']; linarith [ht'.2]
      have ht'o : t' ∈ Ioo a' b' := by rw [ha', hb']; constructor <;> linarith [ht'.1, ht'.2]
      have hab' : a' < b' := ht'o.1.trans ht'o.2
      have ht'I : t' ∈ Icc a' b' := ⟨ht'o.1.le, ht'o.2.le⟩
      have hwsub : Icc a' b' ⊆ Icc (T.pl.t k) (T.pl.t (k + 1)) := Icc_subset_Icc ha.le hb.le
      have hUw : UniqueDiffOn ℝ (Icc a' b') := uniqueDiffOn_Icc hab'
      have hwN : Icc a' b' ∈ 𝓝 t' := Icc_mem_nhds ht'o.1 ht'o.2
      have hMLw : ContDiffOn ℝ ∞ (fun u ↦ MgradLayers T k u) (Icc a' b') := hMLs a' b' ha hab' hb
      have heLs : ContDiffOn ℝ ∞ eL (Icc a' b') :=
        ((hU.mono hwsub).inner ℝ (hMLw.clm_apply (hUp.mono hwsub))).neg
      have hwin : ∀ (f : ℝ → ℝ), ContDiffOn ℝ ∞ f (Icc a' b') → ∀ m : ℕ,
          iteratedDerivWithin m f (Icc a' b') t' = iteratedDeriv m f t' := fun f hf m ↦
        iteratedDerivWithin_eq_iteratedDeriv hUw
          ((hf.contDiffAt hwN).of_le (by exact_mod_cast le_top)) ht'I
      obtain ⟨hneW, hτW, -, -, hτk, -, -, -, -⟩ := hkit k hkpos k le_rfl a' b' ha hab' hb
      have hUf : (fun m ↦ T.pl.Ufan k k m) = fun m ↦ T.pl.varpiS k ^ m := by
        funext m
        have h := hcur.2.2.2.2.2.2.1 k k m le_rfl
        rw [Finset.Icc_self, Finset.sum_singleton] at h
        exact mul_left_cancel₀ hψ.1.ne' h
      have hW1 : Kit.Weight.SubMult 1 (fun m ↦ T.pl.varpiS k ^ m) := hcur.2.2.2.2.1 k
      have hτBdd : Kit.Weight.Bdd M (fun m ↦ T.pl.varpiS k ^ m) (j + 1) (T.pl.tauTilt k)
          (Icc a' b') := by
        have h := hτk k le_rfl
        rw [hUf] at h
        exact h.mono le_rfl (mul_le_of_le_one_right hM0 (by linarith [hψ.2])) hW1
      have hXC : ∀ i i' : Fin 2,
          ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i) ((MgradLayers T k s) (e i'))) (Icc a' b') :=
        fun i i' ↦ contDiffOn_const.inner ℝ (hMLw.clm_apply contDiffOn_const)
      have he00 : 0 ≤ CE * T.pl.psi0 (k + 1) * T.pl.varpiS k :=
        mul_nonneg (mul_nonneg hCE0 hψ.1.le) hϖ.le
      obtain ⟨-, -, -, heLB⟩ :=
        fan_step_ring_s_rc_2_aux_Mterm T k (fun s ↦ MgradLayers T k s) hab' (j + 1)
        hW1 (by simp) hM0 he00 (fun y hy ↦ hneW k (by omega) y hy) (hτW k le_rfl).1 hτBdd hXC
          (hMLrows a' b' ha hab' hb)
      have heLrow : |iteratedDeriv (j + 1) eL t'| ≤
          CM * CE * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2)) := by
        have h := heLB (j + 1) le_rfl t' ht'I
        have hgs : ContDiffOn ℝ ∞ (fun s ↦
            inner ℝ (unitVec (T.pl.xiN k s)) ((MgradLayers T k s) (perp (unitVec (T.pl.xiN k s)))))
            (Icc a' b') := (hU.mono hwsub).inner ℝ (hMLw.clm_apply (hUp.mono hwsub))
        rw [hwin _ hgs] at h
        have hneg : eL = -(fun s ↦
            inner ℝ (unitVec (T.pl.xiN k s))
            ((MgradLayers T k s) (perp (unitVec (T.pl.xiN k s))))) := rfl
        rw [hneg, iteratedDeriv_neg, abs_neg]
        refine h.trans (le_of_eq ?_)
        rw [hCM]; ring
      have hSt : |iteratedDeriv (j + 1) (T.pl.Strue k) t'| ≤ |CS| := by
        have h := hCS (j + 1) le_rfl k hkpos t' ht'k (ht'.2.trans htk1T)
        rw [timeReg_plain_of_struct_aux_interior (T.pl.Strue k) t' ht'0] at h
        exact h.trans (le_abs_self _)
      have hdψrow : ∀ i ≤ j + 1, ‖iteratedDerivWithin i dψ (Icc a' b') t'‖ =
          |iteratedDerivWithin (i + 1) T.pl.ψ (Ici 0) t'| := by
        intro i _
        rw [Real.norm_eq_abs, hwin dψ (hdψs.mono hwsub) i]
        have hev : dψ =ᶠ[𝓝 t'] deriv T.pl.ψ := by
          filter_upwards [Ioi_mem_nhds ht'0] with u hu
          simp only [hdψ]
          exact derivWithin_of_mem_nhds (Ici_mem_nhds hu)
        rw [hev.iteratedDeriv_eq, ← iteratedDeriv_succ',
            ← timeReg_plain_of_struct_aux_interior T.pl.ψ t' ht'0]
      have hskrow : ∀ m ≤ j + 1, ‖iteratedDerivWithin m (sk η T k) (Icc a' b') t'‖ ≤
          CSk * T.pl.psi0 (k + 1) * T.pl.varpiS k * T.pl.varpiS k ^ m := fun m hm ↦ by
        rw [Real.norm_eq_abs]; exact hskrows a' b' ha hab' hb m hm t' ht'I
      have hsk0 : ‖iteratedDerivWithin 0 (sk η T k) (Icc a' b') t'‖ ≤ 1 / 2 := by
        rw [iteratedDerivWithin_zero, Real.norm_eq_abs]; exact hskb t' ht'c
      have hpowc : ∀ p : ℕ, 2 ≤ p → p ≤ j + 2 → T.pl.varpiS k ^ p ≤ T.pl.varpiS k ^ 2 +
          T.pl.varpiS k ^ (j + 2) := by
        intro p hp2 hpj
        rcases le_or_gt 1 (T.pl.varpiS k) with h1 | h1
        · have := pow_le_pow_right₀ h1 hpj; have := pow_nonneg hϖ.le 2; linarith
        · have := pow_le_pow_of_le_one hϖ.le h1.le hp2; have := pow_nonneg hϖ.le (j + 2); linarith
      have hprod : |iteratedDeriv (j + 1) (fun u ↦ dψ u * sk η T k u) t'| ≤ 1 / 2 * Bsup +
          2 ^ (j + 1) * ((j : ℝ) + 2) * ΨU * CSk * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ 2 +
            T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2)) := by
        have hfs' : ContDiffOn ℝ ∞ dψ (Icc a' b') := hdψs.mono hwsub
        have hgs' : ContDiffOn ℝ ∞ (sk η T k) (Icc a' b') := hsks.mono hwsub
        rw [← hwin _ (hfs'.mul hgs'), ← Real.norm_eq_abs,
            ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
        refine (norm_iteratedFDerivWithin_mul_le hfs' hgs' hUw ht'I (n := j + 1)
            (by exact_mod_cast le_top)).trans ?_
        simp only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
        rw [Finset.sum_range_succ]
        have htop : ((j + 1).choose (j + 1) : ℝ) * ‖iteratedDerivWithin (j + 1) dψ (Icc a' b') t'‖ *
            ‖iteratedDerivWithin (j + 1 - (j + 1)) (sk η T k) (Icc a' b') t'‖ ≤ 1 / 2 * Bsup := by
          rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, hdψrow (j + 1) le_rfl]
          have h1 := hBge t' ht'k
          calc |iteratedDerivWithin (j + 1 + 1) T.pl.ψ (Ici 0) t'| * ‖iteratedDerivWithin 0
                (sk η T k) (Icc a' b') t'‖
              ≤ Bsup * (1 / 2) := mul_le_mul h1 hsk0 (norm_nonneg _) hB0'
            _ = 1 / 2 * Bsup := by ring
        have hlow' : ∀ i ∈ Finset.range (j + 1),
            ((j + 1).choose i : ℝ) * ‖iteratedDerivWithin i dψ (Icc a' b') t'‖ *
            ‖iteratedDerivWithin (j + 1 - i) (sk η T k) (Icc a' b') t'‖ ≤
            2 ^ (j + 1) * ΨU * (CSk * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ 2 + T.pl.psi0 (k + 1) *
              T.pl.varpiS k ^ (j + 2))) := by
          intro i hi
          have hij : i < j + 1 := Finset.mem_range.1 hi
          have hc : ((j + 1).choose i : ℝ) ≤ 2 ^ (j + 1) := by
            exact_mod_cast Nat.choose_le_two_pow _ _
          have hψi : ‖iteratedDerivWithin i dψ (Icc a' b') t'‖ ≤ ΨU := by
            rw [hdψrow i hij.le]; exact hΨU (i + 1) (by omega) t' ⟨ht'0.le, ht'.2.trans htk1T⟩
          have hsi : ‖iteratedDerivWithin (j + 1 - i) (sk η T k) (Icc a' b') t'‖ ≤
              CSk * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ 2 + T.pl.psi0 (k + 1) *
                T.pl.varpiS k ^ (j + 2)) := by
            refine (hskrow (j + 1 - i) (by omega)).trans ?_
            have hp := hpowc (j + 1 - i + 1) (by omega) (by omega)
            have : CSk * T.pl.psi0 (k + 1) * T.pl.varpiS k * T.pl.varpiS k ^ (j + 1 - i) =
                CSk * T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 1 - i + 1) := by ring
            rw [this]
            have h0 : 0 ≤ CSk * T.pl.psi0 (k + 1) := mul_nonneg hCSk0 hψ.1.le
            calc CSk * T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 1 - i + 1)
                ≤ CSk * T.pl.psi0 (k + 1) * (T.pl.varpiS k ^ 2 + T.pl.varpiS k ^ (j + 2)) :=
                  mul_le_mul_of_nonneg_left hp h0
              _ = _ := by ring
          have h0a : 0 ≤ ‖iteratedDerivWithin i dψ (Icc a' b') t'‖ := norm_nonneg _
          have h0b : 0 ≤ ‖iteratedDerivWithin (j + 1 - i) (sk η T k) (Icc a' b') t'‖ :=
            norm_nonneg _
          exact mul_le_mul (mul_le_mul hc hψi h0a (by positivity)) hsi h0b (by positivity)
        have hsumlow := Finset.sum_le_sum hlow'
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsumlow
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (j : ℝ) + 2 := by push_cast; linarith
        have hc0 : 0 ≤ 2 ^ (j + 1) * ΨU *
            (CSk * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ 2 + T.pl.psi0 (k + 1) *
              T.pl.varpiS k ^ (j + 2))) := by
          have := hψ.1; positivity
        have := mul_le_mul_of_nonneg_right hj1 hc0
        linarith
      have hev : T.StrueR k =ᶠ[𝓝 t'] (T.pl.Strue k + eL + fun u ↦ dψ u * sk η T k u) :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht'.1 ht'.2) fun u hu ↦ by rw [hidentO u hu]; rfl
      have hSA : ContDiffAt ℝ ∞ (T.pl.Strue k) t' := (hred.strue_smooth k hkpos).contDiffAt hstageN
      have heA : ContDiffAt ℝ ∞ eL t' := heLs.contDiffAt hwN
      have hpA : ContDiffAt ℝ ∞ (fun u ↦ dψ u * sk η T k u) t' := (hdψs.mul hsks).contDiffAt hstageN
      rw [hev.iteratedDeriv_eq]
      rw [iteratedDeriv_add (f := T.pl.Strue k + eL) (g := fun u ↦ dψ u * sk η T k u)
          ((hSA.add heA).of_le (by exact_mod_cast le_top)) (hpA.of_le (by exact_mod_cast le_top)),
        iteratedDeriv_add (f := T.pl.Strue k)
          (g := eL) (hSA.of_le (by exact_mod_cast le_top)) (heA.of_le (by exact_mod_cast le_top))]
      calc _ ≤ |iteratedDeriv (j + 1) (T.pl.Strue k) t'| + |iteratedDeriv (j + 1) eL t'| +
            |iteratedDeriv (j + 1) (fun u ↦ dψ u * sk η T k u) t'| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ |CS| + CM * CE * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2)) + (1 / 2 * Bsup +
            2 ^ (j + 1) * ((j : ℝ) + 2) * ΨU * CSk * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ 2 +
              T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2))) :=
          add_le_add (add_le_add hSt heLrow) hprod
        _ = Sbar := by rw [hSbar]; ring
    have key := timeReg_succ_control_aux_stage_ring K hK χ₀ hχ η T k _ _ _ _ hrun htk0 (j + 2)
        (by omega) hψ.1 hψ.2 hϖ
      Sbar hSrow hSsmR (max CC0 1) hCC1 hCrow hCsm (fun t' ht' ↦
        hT.drive k t' ⟨ht'.1, ht'.2.le⟩) CP hCP0 hPk
    have hBle : Bsup ≤ Sbar + CP * (1 + max CC0 1) ^ (j + 2) * T.pl.psi0 (k + 1) *
        T.pl.varpiS k ^ (j + 2) :=
      csSup_le hSne (by rintro _ ⟨u, hu, rfl⟩; simpa using key u hu)
    have hB2 : Bsup ≤ 2 * (|CS| + CM * CE * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2)) +
        2 ^ (j + 1) * ((j : ℝ) + 2) * ΨU * CSk * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ 2 +
          T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2)) +
        CP * (1 + max CC0 1) ^ (j + 2) * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (j + 2))) := by
      linarith
    have hfinal := hfin Bsup hB2
    have h3 : 0 ≤ CP * (1 + max CC0 1) ^ (j + 2) * ΞN := by
      have : 0 ≤ ΞN := hξk0.trans hΞNk
      positivity
    linarith [hBge t htk, abs_nonneg CS]

/-- The fan bounds and the reduced structure at order `j + 2`. -/
theorem reducedRows_ring_succ (NStar Cr Cg : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (j : ℕ)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T (j + 1))
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k (j + 1))
    (hET : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ Mgrad T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (j + 1)
          (fun s ↦ inner ℝ (e i₁) ((Mgrad T l s) (e j₁))) (Icc a' b'))
    (hETL : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ MgradLayers T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (j + 2)
          (fun s ↦ inner ℝ (e i₁) ((MgradLayers T l s) (e j₁))) (Icc a' b'))
    (hETG : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ steerG η T l s) (Icc a' b') ∧
        (∀ s ∈ Icc a' b', ∀ i₁ j₁ : Fin 2, |inner ℝ (e i₁) ((steerG η T l s) (e j₁))| ≤ 1e-12) ∧
        ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (j + 2)
          (fun s ↦ inner ℝ (e i₁) ((steerG η T l s) (e j₁))) (Icc a' b'))
    (hEOm : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (EOm T l) (Icc a' b') ∧
        Kit.Weight.Bdd (C * T.pl.sigmaFlat l * T.pl.varpiS l) (fun m ↦ T.pl.Ufan lam k m) (j + 1)
          (EOm T l) (Icc a' b'))
    (hKap : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ kappaEff T l u - κc) (Icc a' b') ∧
        Kit.Weight.Bdd C (fun m ↦ T.pl.Ufan lam k m) (j + 2)
          (fun u ↦ kappaEff T l u - κc) (Icc a' b'))
    (hEA : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k →
        ContDiffOn ℝ ∞ (fun s ↦ MgradG T l s) (Icc a' b') ∧ ∀ i₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l a')
          (fun m ↦ T.pl.Ufan lam k m) (j + 2)
          (fun s ↦ inner ℝ (e i₁) (MgradG T l s)) (Icc a' b')) :
    FanBoundsR T (j + 2) ∧ SolutionConstruction.ReducedStruct T.pl (j + 2) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))) :=
    fun k i _ ↦
    (hΘ.node i).mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 (hSF.t_lt (k + 1))⟩
  have hF := fan_induction_ring NStar Cr Cg hNreg K hK χ₀ hχ η T hT hΘ hCrle hΘ.core
      hnode (j + 1) hsites
    hsiteRows hET hETL hETG hEOm hKap hEA
  exact ⟨hF, reduced_of_fan_ring T (j + 2) hF⟩

end SolutionConstruction
end Ring
end EulerBlowup
