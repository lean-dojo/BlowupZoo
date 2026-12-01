/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanOrderZero.BaseStep
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness
import EulerBlowup.SolutionConstruction.FanRing.Exceptional.FanKit
import EulerBlowup.SolutionConstruction.FanRing.Order0

public import EulerBlowup.SolutionConstruction.FanRing.LogA

/-!
# The slow fan step at the base

At the base stage every slow-time derivative of the dressing errors `ε₁`, `ε₂`, `ε₃` and `η` is
bounded, and so are those of the first state coordinates (`fan_step_slow_base_ring`), from the
smoothness of the atoms and the dressing slots of the base stage. We also give row bounds for the
swirl gradient errors and the logarithmic derivative of `A_grad` of the older layers on a
subinterval of a stage (`fan_step_slow_ring_s_cyl_0_aux_Grows`).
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

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {K : (R2 → ℝ) → R2 → R2}
    {b : Tower.RingBaseParams g}

/-- The atoms of the base stage: smooth flows, wave vectors nonzero and transverse, positive flat
value and stage time. -/
private theorem fan_step_slow_base_ring_s_for_3_aux_atoms (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u)) :
    ContDiffOn ℝ ∞ (T.pl.xiN 0) (Icc 0 (T.pl.t 1)) ∧
    ContDiffOn ℝ ∞ (T.pl.xiN 1) (Icc 0 (T.pl.t 1)) ∧
    ContDiffOn ℝ ∞ (T.pl.Dlt 0) (Icc 0 (T.pl.t 1)) ∧
    ContDiffOn ℝ ∞ (T.pl.Dlt 1) (Icc 0 (T.pl.t 1)) ∧
    ContDiffOn ℝ ∞ (T.pl.Glt 1) (Icc 0 (T.pl.t 1)) ∧
    ContDiffOn ℝ ∞ (T.pl.Omega 0) (Icc 0 (T.pl.t 1)) ∧
    (∀ u ∈ Icc 0 (T.pl.t 1), T.pl.xiN 0 u ≠ 0 ∧ T.pl.xiN 1 u ≠ 0 ∧
      0 < inner ℝ (perp (T.pl.xiN 1 u)) (T.pl.xiN 0 u)) ∧
    0 < T.pl.Aflat4 1 ∧ 0 < T.pl.t 1 := by
  have hSR := (hT.state 1 le_rfl).1
  have ht0 : T.pl.t 0 = 0 := hSR.t_zero
  have ht01 : T.pl.t 0 < T.pl.t 1 := hSR.t_mono (by simp) (by simp) (by norm_num)
  have ht1 : 0 < T.pl.t 1 := by rw [ht0] at ht01; exact ht01
  have hI : T.pl.t 1 ∈ T.pl.I 1 := ⟨le_rfl, by
    have h := (hT.state 2 (by norm_num)).1.t_mono
    exact (h.le_iff_le (by simp) (by simp)).2 (by norm_num)⟩
  have htIn1 : T.pl.tIn 1 = 0 := by rw [show T.pl.tIn 1 = T.pl.t 0 from rfl, ht0]
  have htIn0 : T.pl.tIn 0 = 0 := by rw [show T.pl.tIn 0 = T.pl.t 0 from rfl, ht0]
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  obtain ⟨hD1, hG1⟩ := fanBridge_bg_coeff_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ thr4 Kc hKc hNring
      hΘ.cg hΘ.cutR 1 1 le_rfl _ hI
  obtain ⟨hD0, -⟩ := fanBridge_bg_coeff_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ thr4 Kc hKc hNring
      hΘ.cg hΘ.cutR 0 1 (by norm_num) _ hI
  obtain ⟨-, hst1, hx1, -, hAf1, hAfeq⟩ :=
    fanBridge_kin_facts NStar Cr Cg K hK χ₀ hχ η T hT hcore 1 1 le_rfl le_rfl _ hI
  have hne1 : ∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), T.pl.xiN 1 u ≠ 0 := fun u hu h ↦ by
    have h1 := hst1 u hu
    rw [h, norm_zero] at h1
    exact absurd h1 (not_le.2 (Real.rpow_pos_of_pos (by norm_num) _))
  have hDlt1 : ContDiffOn ℝ ∞ (T.pl.Dlt 1) (Icc (T.pl.tIn 1) (T.pl.t 1)) := hD1.congr fun u hu ↦ by
    simp only [Tower.TowerData.Dlt, Background.D, Tower.TowerData.bg, min_self, min_eq_left hu.2]
  rw [htIn1] at hx1 hDlt1 hne1 hG1
  rw [htIn0] at hD0
  have hDlt0 : ContDiffOn ℝ ∞ (T.pl.Dlt 0) (Icc 0 (T.pl.t 1)) := hD0.congr fun u hu ↦ by
    simp only [Tower.TowerData.Dlt, Background.D, Tower.TowerData.bg, min_self, min_eq_left hu.2]
  have hGlt1 : ContDiffOn ℝ ∞ (T.pl.Glt 1) (Icc 0 (T.pl.t 1)) := hG1.congr fun u hu ↦ by
    simp only [Tower.TowerData.Glt, Background.G, Tower.TowerData.bg, min_self, min_eq_left hu.2]
  obtain ⟨_, hrun1⟩ := hT.run 1 le_rfl
  have hψ : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t 1)) :=
    hrun1.smooth.mono (Icc_subset_Icc_right hI.2)
  have hx0 : ContDiffOn ℝ ∞ (T.pl.xiN 0) (Icc 0 (T.pl.t 1)) := by
    have heq : T.pl.xiN 0 = fun u ↦ frameE2 (T.pl.ψ u) := by funext u; simp [Tower.TowerData.xiN]
    have hfr : ContDiff ℝ ∞ (fun θ : ℝ ↦ frameE2 θ) := by
      unfold frameE2
      exact (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)
    rw [heq]; exact hfr.comp_contDiffOn hψ
  have hΩ : ContDiffOn ℝ ∞ (T.pl.Omega 0) (Icc 0 (T.pl.t 1)) := by
    have hfun : T.pl.Omega 0 = T.pl.Om0 := by funext s; simp [Tower.TowerData.Omega]
    rw [hfun]; exact base_time_rows_aux_Om0_smooth T.pl _ ht1 hψ
  have hne0 : ∀ u, T.pl.xiN 0 u ≠ 0 := by
    intro u h; have h1 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl u).1
    rw [h, norm_zero] at h1; exact zero_ne_one h1
  have hlev : ∀ u ∈ Icc 0 (T.pl.t 1), 0 < inner ℝ (perp (T.pl.xiN 1 u)) (T.pl.xiN 0 u) := fun u hu ↦
    (hT.drive 0 u ⟨by rw [ht0]; exact hu.1, hu.2⟩).2.2.2.1
  have hAf4 : 0 < T.pl.Aflat4 1 := by rw [← hAfeq]; linarith [hAf1]
  exact ⟨hx0, hx1, hDlt0, hDlt1, hGlt1, hΩ, fun u hu ↦ ⟨hne0 u, hne1 u hu, hlev u hu⟩, hAf4, ht1⟩

/-- The dressing slot `realEta` and the first two state coordinates of the base stage are smooth in
slow time. -/
private theorem fan_step_slow_base_ring_s_for_3_aux_slots (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u)) :
    0 < T.pl.slow 0 (T.pl.t 1) ∧
    ContDiffOn ℝ ∞ (T.pl.realEps1 0) (Icc 0 (T.pl.slow 0 (T.pl.t 1))) ∧
    ContDiffOn ℝ ∞ (T.pl.realEps2 0) (Icc 0 (T.pl.slow 0 (T.pl.t 1))) ∧
    ContDiffOn ℝ ∞ (T.pl.realEps3 0) (Icc 0 (T.pl.slow 0 (T.pl.t 1))) ∧
    ContDiffOn ℝ ∞ (T.pl.realLam 0) (Icc 0 (T.pl.slow 0 (T.pl.t 1))) ∧
    ContDiffOn ℝ ∞ (T.pl.realEta 0) (Icc 0 (T.pl.slow 0 (T.pl.t 1))) ∧
    ContDiffOn ℝ ∞ (fun s ↦ T.pl.zOf 0 s 0) (Icc 0 (T.pl.slow 0 (T.pl.t 1))) ∧
    ContDiffOn ℝ ∞ (fun s ↦ T.pl.zOf 0 s 1) (Icc 0 (T.pl.slow 0 (T.pl.t 1))) :=
  SolutionConstruction.fan_step_slow_base_aux_slots_of T.pl
    (fanOrder0Facts_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore)
    (fan_step_slow_base_ring_s_for_3_aux_atoms NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore)

/-- At the base stage, every slow-time derivative of the dressing errors `ε₁`, `ε₂`, `ε₃` and `η` is
bounded, and so are the derivatives of the first two state coordinates. -/
theorem fan_step_slow_base_ring (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (a : ℕ) :
    (∃ C : ℝ, ∀ s ∈ Icc 0 (T.pl.slow 0 (T.pl.t 1)),
      |iteratedDerivWithin (a + 1) (T.pl.realEps1 0) (Icc 0 (T.pl.slow 0 (T.pl.t 1))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.pl.realEps2 0) (Icc 0 (T.pl.slow 0 (T.pl.t 1))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.pl.realEps3 0) (Icc 0 (T.pl.slow 0 (T.pl.t 1))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.pl.realLam 0) (Icc 0 (T.pl.slow 0 (T.pl.t 1))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.pl.realEta 0) (Icc 0 (T.pl.slow 0 (T.pl.t 1))) s| ≤ C) ∧
    (∃ C : ℝ, ∀ s ∈ Icc 0 (T.pl.slow 0 (T.pl.t 1)), ∀ j : Fin 4, (j = 0 ∨ j = 1) →
      |iteratedDerivWithin (a + 2) (fun s' ↦ T.pl.zOf 0 s' j) (Icc 0 (T.pl.slow 0 (T.pl.t 1))) s| ≤
          C) := by
  obtain ⟨hSpos, hE1, hE2, hE3, hL, hEta, hZ0, hZ1⟩ :=
    fan_step_slow_base_ring_s_for_3_aux_slots NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore
  obtain ⟨C1, hC1⟩ := Analysis.exists_bound_iteratedDerivWithin hSpos hE1 (a + 1)
  obtain ⟨C2, hC2⟩ := Analysis.exists_bound_iteratedDerivWithin hSpos hE2 (a + 1)
  obtain ⟨C3, hC3⟩ := Analysis.exists_bound_iteratedDerivWithin hSpos hE3 (a + 1)
  obtain ⟨C4, hC4⟩ := Analysis.exists_bound_iteratedDerivWithin hSpos hL (a + 1)
  obtain ⟨C5, hC5⟩ := Analysis.exists_bound_iteratedDerivWithin hSpos hEta (a + 1)
  obtain ⟨D0, hD0⟩ := Analysis.exists_bound_iteratedDerivWithin hSpos hZ0 (a + 2)
  obtain ⟨D1, hD1⟩ := Analysis.exists_bound_iteratedDerivWithin hSpos hZ1 (a + 2)
  set C : ℝ := max (max (max (max C1 C2) C3) C4) C5
  have h1 : C1 ≤ C :=
    (le_max_left C1 C2).trans
        ((le_max_left _ C3).trans ((le_max_left _ C4).trans (le_max_left _ C5)))
  have h2 : C2 ≤ C :=
    (le_max_right C1 C2).trans
        ((le_max_left _ C3).trans ((le_max_left _ C4).trans (le_max_left _ C5)))
  have h3 : C3 ≤ C := (le_max_right _ C3).trans ((le_max_left _ C4).trans (le_max_left _ C5))
  have h4 : C4 ≤ C := (le_max_right _ C4).trans (le_max_left _ C5)
  have h5 : C5 ≤ C := le_max_right _ C5
  refine ⟨⟨C, fun s hs ↦ ⟨(hC1 s hs).trans h1, (hC2 s hs).trans h2, (hC3 s hs).trans h3,
      (hC4 s hs).trans h4,
    (hC5 s hs).trans h5⟩⟩, ⟨max D0 D1, fun s hs j hj ↦ ?_⟩⟩
  rcases hj with rfl | rfl
  · exact (hD0 s hs).trans (le_max_left _ _)
  · exact (hD1 s hs).trans (le_max_right _ _)

/-- Row bounds for the swirl gradient errors and the logarithmic derivative of `A_grad` of the older
layers on a subinterval of stage `k`. -/
theorem fan_step_slow_ring_s_cyl_0_aux_Grows (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (a : ℕ)
    (M : ℝ) (hM : 1 ≤ M)
    (hEG0s : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s)
      (Icc 0 (T.pl.t (k + 1))))
    (hEG0 : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      ‖iteratedDerivWithin i (fun s ↦
        Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Ici 0) t'‖ ≤
        C * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 t' * T.pl.Ufan 0 k i)
    (hread : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      (∀ l', l' ≤ k + 1 → ∀ y ∈ Icc a' b', T.pl.xiN l' y ≠ 0) ∧
      (∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.pl.tauTilt l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (T.pl.Omega l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (T.pl.Agrad l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (Reg.siteD T.pl l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
          Layer.shearCLM (T.pl.xi l' s)) (Icc a' b')) ∧
      Kit.Weight.SubMult M (fun i ↦ T.pl.Ufan lam k i) ∧ 1 ≤ T.pl.Ufan lam k 0 ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M * T.pl.psi0 (l' + 1)) (fun i ↦ T.pl.Ufan lam k i) (a + 1)
        (T.pl.tauTilt l') (Icc a' b')) ∧
      (∀ l', lam ≤ l' → l' ≤ k →
        Kit.Weight.Bdd (M * T.pl.psi0 (lam + 1)) (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (T.pl.tauTilt l') (Icc a' b')) ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) (a + 1)
        (T.pl.Omega l') (Icc a' b')) ∧
      (∀ l', 1 ≤ l' → l' ≤ lam → l' ≤ k → (l' = k → T.pl.manStart (k + 1) ≤ a') → ∀ i j : Fin 2,
        Kit.Weight.Bdd (M * T.pl.psi0 (l' + 1) * T.pl.varpiS l') (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦
            inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
              Layer.shearCLM (T.pl.xi l' s)) (e j))) (Icc a' b')) ∧
      (∀ l', 1 ≤ l' → l' ≤ lam → l' ≤ k → (l' = k → T.pl.manStart (k + 1) ≤ a') →
        Kit.Weight.Bdd (M * T.pl.psi0 (l' + 1) ^ 3 * T.pl.varpiS l')
          (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦ inner ℝ (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)
            ((Reg.siteD T.pl l' s) (perp (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)))) (Icc a' b')) ∧
      (∀ l', 1 ≤ l' → l' ≤ lam → l' ≤ k → (l' = k → T.pl.manStart (k + 1) ≤ a') → ∀ j : Fin 2,
        Kit.Weight.Bdd (8 * M * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Aflat l')
          (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦ inner ℝ (e j) (Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s))
            (Icc a' b')) ∧
      (∀ l', l' ≤ lam → ∀ m, m + 1 ≤ a + 1 → ∀ y ∈ Icc a' b',
        |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.pl.Agrad l' x)) (Icc a' b'))
            (Icc a' b') y| ≤
          M * T.pl.Ufan lam k (m + 1))) :
    ∃ G₁ G₂ : ℝ, ∀ k, 1 ≤ k → ∀ a' b' : ℝ, T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
            T.pl.manStart (k + 1) ≤ a' →
      ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (unitVec (T.pl.xiN k t)) (T.pl.Glt (k + 1) t) /
            T.pl.Agrad k (T.pl.manStart (k + 1))) (Icc a' b') ∧
      ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (perp (unitVec (T.pl.xiN k t))) (T.pl.Glt (k + 1) t) /
        (T.pl.psi0 (k + 1) * T.pl.Agrad k (T.pl.manStart (k + 1)))) (Icc a' b') ∧
      Kit.Weight.Bdd G₁ (fun i ↦ T.pl.Ufan k k i) (a + 1)
        (fun t ↦ inner ℝ (unitVec (T.pl.xiN k t)) (T.pl.Glt (k + 1) t) /
            T.pl.Agrad k (T.pl.manStart (k + 1))) (Icc a' b') ∧
      Kit.Weight.Bdd G₂ (fun i ↦ T.pl.Ufan k k i) (a + 1)
        (fun t ↦ inner ℝ (perp (unitVec (T.pl.xiN k t))) (T.pl.Glt (k + 1) t) /
          (T.pl.psi0 (k + 1) * T.pl.Agrad k (T.pl.manStart (k + 1)))) (Icc a' b') := by
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmonoT := hSF.t_strictMono.monotone
  obtain ⟨Cm, hCm⟩ := hFS.U_mono
  set Cm' : ℝ := max Cm 0
  have hCm'0 : 0 ≤ Cm' := le_max_right _ _
  obtain ⟨CE, hCE⟩ := hEG0
  set M₀ : ℝ := max M (max CE 0 * (Cm' + 1))
  have hMM₀ : M ≤ M₀ := le_max_left _ _
  have hM₀0 : 0 ≤ M₀ := le_trans (zero_le_one.trans hM) hMM₀
  have hCEM₀ : max CE 0 * (Cm' + 1) ≤ M₀ := le_max_right _ _
  obtain ⟨⟨c, hc0, hcρ⟩, hAρ, hρ10, -⟩ := fan_rho_psi_ring NStar Cr Cg T hT
  have hψ1 := (hFS.pos 0).1
  have hψmono : ∀ l, T.pl.psi0 (l + 1) ≤ T.pl.psi0 1 := by
    intro l
    induction l with
    | zero => exact le_rfl
    | succ l ih => exact (hFS.psi_mono l).trans ih
  have hψanti : ∀ l l', l ≤ l' → T.pl.psi0 (l' + 1) ≤ T.pl.psi0 (l + 1) := by
    intro l l' h
    induction l', h using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (hFS.psi_mono m).trans ih
  have hM0 : 0 ≤ M := by linarith
  have h2M : 0 ≤ 2 ^ (a + 1) * M := by positivity
  set Pm : ℝ := M * T.pl.psi0 1
  set cA : ℝ := (2 ^ (a + 1) * M * M + 1) ^ (a + 1) with hcA
  have hcA1 : 1 ≤ cA := one_le_pow₀ (by linarith only [mul_nonneg h2M hM0])
  set Bc : ℝ := 2 * 2 ^ (a + 1) * M *
      ((Pm + 1) ^ 2 * (2 ^ (a + 1) * M * (4 * Pm ^ 2 + 1) + 1) ^ (a + 1)) with hBc
  have hBc0 : 0 ≤ Bc := by positivity
  set Γ : ℝ := Bc * (8 * cA + 8 * M₀ * T.pl.psi0 1 ^ 2) with hΓ
  have hΓ0 : 0 ≤ Γ := by positivity
  set ΓP : ℝ := Bc * (8 * cA * M + 8 * M₀ * T.pl.psi0 1) with hΓP
  have hΓP0 : 0 ≤ ΓP := by positivity
  refine ⟨2 * (Cm' + 1) * Γ * 3, 2 * (Cm' + 1) * (ΓP * (2 * T.pl.psi0 1 * (T.pl.psi0 1 / c) + 1)),
      fun k hk a' b' ha' hab hb' hms ↦ ?_⟩
  have hSR := (hT.state (k + 1) (by omega)).1
  have hmsI : T.pl.manStart (k + 1) ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) := by
    have := hSR.man_mem (k + 1) (by omega) le_rfl; simpa using this
  have hJI : ∀ y ∈ Icc a' b', y ∈ T.pl.I k :=
    fun y hy ↦ ⟨(ha'.trans_le hy.1).le, (hy.2.trans_lt hb').le⟩
  have hJt : ∀ y ∈ Icc a' b', ∀ l', l' ≤ k → y ∈ Icc (T.pl.t l') (T.pl.t (k + 1)) :=
    fun y hy l' hl' ↦
    ⟨(hmonoT hl').trans (ha'.trans_le hy.1).le, (hy.2.trans_lt hb').le⟩
  obtain ⟨hne0, hsm0, hW0sub, hW00, hτ0, hτ0', -, -, -, hG0, hlog0⟩ :=
    hread k hk (k - 1) (Nat.sub_le k 1) a' b' ha' hab hb'
  obtain ⟨hne1, hsm1, hW1sub, hW10, hτ1, -, -, -, -, hG1, hlog1⟩ :=
    hread k hk k le_rfl a' b' ha' hab hb'
  set W0 : ℕ → ℝ := fun i ↦ T.pl.Ufan (k - 1) k i with hW0
  set W1 : ℕ → ℝ := fun i ↦ T.pl.Ufan k k i with hW1
  have hW0pos : ∀ i, 0 < W0 i := fun i ↦ hFS.U_pos (k - 1) k i (Nat.sub_le k 1)
  have hW1pos : ∀ i, 0 < W1 i := fun i ↦ hFS.U_pos k k i le_rfl
  have hW01 : ∀ i, W0 i ≤ (Cm' + 1) * W1 i := fun i ↦
    (hCm (k - 1) k k i (Nat.sub_le k 1) le_rfl).trans
      (mul_le_mul_of_nonneg_right (by linarith only [le_max_left Cm 0]) (hW1pos i).le)
  have hW0zero : ∀ i, T.pl.Ufan 0 k i ≤ (Cm' + 1) * W0 i := fun i ↦
    (hCm 0 (k - 1) k i (Nat.zero_le _) (Nat.sub_le k 1)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [le_max_left Cm 0]) (hW0pos i).le)
  have hW1zero : ∀ i, T.pl.Ufan 0 k i ≤ (Cm' + 1) * W1 i := fun i ↦
    (hCm 0 k k i (Nat.zero_le _) le_rfl).trans
      (mul_le_mul_of_nonneg_right (by linarith only [le_max_left Cm 0]) (hW1pos i).le)
  have hAflat_pos : ∀ l', 0 < T.pl.Aflat l' := fun l' ↦ hSF.A_pos l'
  have hAwin : ∀ l', l' ≤ k → ∀ y ∈ Icc a' b', T.pl.Aflat l' / 2 ≤ T.pl.Agrad l' y ∧
      T.pl.Agrad l' y ≤ 8 * T.pl.Aflat l' := by
    intro l' hl' y hy
    rcases Nat.eq_zero_or_pos l' with rfl | hl'1
    · have hA : T.pl.Aflat 0 = T.pl.base.A0 := by
        change T.pl.Agrad 0 (T.pl.t 0) =
            _; exact (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl _).2.2.1
      rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl y).2.2.1, hA]
      constructor <;> linarith [T.pl.base.A0_ge]
    · have hIL := (hT.older k hk y (hJI y hy) l' hl'1 hl').1.L
      exact hIL.A_window y ⟨(hmonoT (show l' - 1 ≤ k by omega)).trans (hJI y hy).1, le_rfl⟩
          (hJt y hy l' hl').1
  have hAms : T.pl.Aflat k / 2 ≤ T.pl.Agrad k (T.pl.manStart (k + 1)) := by
    have hIL := (hT.older k hk a' (hJI a' ⟨le_rfl, hab.le⟩) k hk le_rfl).1.L
    exact (hIL.A_window (T.pl.manStart (k + 1))
        ⟨(hmonoT (Nat.sub_le k 1)).trans hmsI.1.le, hms⟩ hmsI.1.le).1
  have hAms_pos : 0 < T.pl.Agrad k (T.pl.manStart (k + 1)) :=
    lt_of_lt_of_le (half_pos (hAflat_pos k)) hAms
  have hk12 : T.pl.t (k + 1) < T.pl.t (k + 2) := by
    have h := (hT.state (k + 2) (by omega)).1.t_mono
    exact h (by simp) (by simp) (by omega)
  have hIk1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, hk12.le⟩
  have hbgG : ∀ m, 1 ≤ m → m ≤ k + 1 →
      ContDiffOn ℝ ∞ (fun s ↦ (T.pl.bg m (T.pl.t (k + 1))).G s) (Icc a' b') ∧
      ContDiffOn ℝ ∞ (T.pl.Theta m) (Icc a' b') ∧ ContDiffOn ℝ ∞ (T.pl.xiN m) (Icc a' b') := by
    intro m hm1 hmk
    have hsub : Icc a' b' ⊆ Icc (T.pl.tIn m) (T.pl.t (k + 1)) :=
      Icc_subset_Icc ((hmonoT (show m - 1 ≤ k by omega)).trans ha'.le) hb'.le
    have hsub2 : Icc a' b' ⊆ Icc (T.pl.tIn m) (T.pl.t (k + 1 + 1)) :=
      Icc_subset_Icc ((hmonoT (show m - 1 ≤ k by omega)).trans ha'.le) (hb'.le.trans hk12.le)
    have hG :=
      (fanBridge_bg_coeff_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ thr4 Kc hKc hNring hΘ.cg hΘ.cutR m
          (k + 1) (by omega) (T.pl.t (k + 1)) hIk1).2
    obtain ⟨-, -, hΘ, hxi, -, -, -, -, -, -, hNm⟩ :=
      fanBridge_G_pack NStar Cr Cg K hK χ₀ hχ η T hT hΘ thr4 Kc hKc hNring hΘ.cg hΘ.cutR (k + 1)
        (by omega) m hm1 hmk
    have hx : ContDiffOn ℝ ∞ (T.pl.xiN m) (Icc (T.pl.tIn m) (T.pl.t (k + 1 + 1))) := by
      refine (hxi.const_smul (T.pl.N m)⁻¹).congr fun u _ ↦ ?_
      change T.pl.xiN m u = (T.pl.N m)⁻¹ • (T.pl.N m • T.pl.xiN m u)
      rw [smul_smul, inv_mul_cancel₀ hNm.ne', one_smul]
    exact ⟨hG.mono hsub, hΘ.mono hsub2, hx.mono hsub2⟩
  have hTh0 : ∀ u, T.pl.Thlt 0 u = fun _ ↦ (0 : ℝ) := fun u ↦ by funext _; simp [TowerData.Thlt]
  have hbgG0 : ∀ s, (T.pl.bg 0 (T.pl.t (k + 1))).G s = 0 := fun s ↦ by
    simp [Background.G, TowerData.bg, hTh0, pd]
  have hsiteGs : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T.pl l' s) (Icc a' b') := by
    intro l' hl'
    have h1 := (hbgG (l' + 1) (by omega) (by omega)).1
    rcases Nat.eq_zero_or_pos l' with rfl | hl'1
    · refine (h1.sub (contDiffOn_const (c := (0 : R2)))).congr fun s hs ↦ ?_
      rw [fan_read1_ring_s_for_2_aux_siteG_eq NStar Cr Cg T hT k 0 s (hJt s hs 0 hl'), hbgG0]
    · exact (h1.sub (hbgG l' hl'1 (by omega)).1).congr fun s hs ↦
        fan_read1_ring_s_for_2_aux_siteG_eq NStar Cr Cg T hT k l' s (hJt s hs l' hl')
  have hEG0sm : ContDiffOn ℝ ∞ (fun s ↦
      Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Icc a' b') :=
    (hEG0s k hk).mono (Icc_subset_Icc
      (by rw [← hSF.t_zero]; exact (hmonoT (Nat.zero_le k)).trans ha'.le) hb'.le)
  have hEGs : ∀ l', l' ≤ k →
      ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s)
      (Icc a' b') := by
    intro l' hl'
    rcases Nat.eq_zero_or_pos l' with rfl | hl'1
    · exact hEG0sm
    · obtain ⟨-, hΘ, hx⟩ := hbgG l' hl'1 (by omega)
      exact (hsiteGs l' hl').sub
          (hΘ.smul (show ContDiffOn ℝ ∞ (T.pl.xi l') _ from hx.const_smul (T.pl.N l')))
  have hsgn : ∀ l', l' ≤ k → ∀ y ∈ Icc a' b', T.pl.Theta l' y < 0 := by
    intro l' hl' y hy
    rcases Nat.eq_zero_or_pos l' with rfl | hl'1
    · rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl y).2.1]
      exact neg_neg_of_pos (div_pos (by linarith [T.pl.base.A0_ge]) T.pl.base.N0_pos)
    · have hle := (fan_step_logA_ring_s_cyl_8_aux_theta_xi NStar Cr Cg K hK χ₀ hχ η T hT k l'
          hl'1 hl' y (hJt y hy l' hl') (hne0 l' (by omega) y hy)).1
      have hA := (hAwin l' hl' y hy).1
      have hne : T.pl.Theta l' y ≠ 0 := by
        intro h0
        have : T.pl.Agrad l' y = 0 := by unfold TowerData.Agrad; rw [h0, abs_zero, zero_mul]
        linarith only [hA, this, hAflat_pos l']
      exact lt_of_le_of_ne hle hne
  have hArow : ∀ (lam : ℕ) (Wl : ℕ → ℝ), Kit.Weight.SubMult M Wl → 1 ≤ Wl 0 →
      (∀ l', l' ≤ lam → ∀ m, m + 1 ≤ a + 1 → ∀ y ∈ Icc a' b',
        |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.pl.Agrad l' x)) (Icc a' b'))
            (Icc a' b') y| ≤ M * Wl (m + 1)) →
      ∀ l', l' ≤ lam → l' ≤ k →
            Kit.Weight.Bdd (8 * T.pl.Aflat l' * cA) Wl (a + 1) (T.pl.Agrad l') (Icc a' b') := by
    intro lam Wl hWl hWl0 hlg l' hl'lam hl'k
    have hAC := (hsm0 l' hl'k).2.2.1
    have hApos : ∀ y ∈ Icc a' b', 0 < T.pl.Agrad l' y :=
      fun y hy ↦ lt_of_lt_of_le (half_pos (hAflat_pos l')) (hAwin l' hl'k y hy).1
    have hU := uniqueDiffOn_Icc hab
    have hlC : ContDiffOn ℝ ∞ (fun x ↦ Real.log (T.pl.Agrad l' x)) (Icc a' b') :=
      hAC.log fun y hy ↦ (hApos y hy).ne'
    have hhC :
        ContDiffOn ℝ ∞ (derivWithin (fun x ↦ Real.log (T.pl.Agrad l' x)) (Icc a' b')) (Icc a' b') :=
      hlC.derivWithin hU (by exact_mod_cast le_top)
    have hqd : ∀ y ∈ Icc a' b', HasDerivWithinAt (T.pl.Agrad l')
        (derivWithin (fun x ↦ Real.log (T.pl.Agrad l' x)) (Icc a' b') y * T.pl.Agrad l' y)
          (Icc a' b') y := by
      intro y hy
      have hd : HasDerivWithinAt (T.pl.Agrad l') (derivWithin (T.pl.Agrad l') (Icc a' b') y)
          (Icc a' b') y :=
        ((hAC.differentiableOn (by simp)) y hy).hasDerivWithinAt
      have hl : HasDerivWithinAt (fun x ↦ Real.log (T.pl.Agrad l' x))
          ((T.pl.Agrad l' y)⁻¹ * derivWithin (T.pl.Agrad l') (Icc a' b') y)
          (Icc a' b') y := (Real.hasDerivAt_log (hApos y hy).ne').comp_hasDerivWithinAt y hd
      rw [hl.derivWithin (hU y hy)]
      convert hd using 1
      field_simp [(hApos y hy).ne']
    have h0 : ∀ y ∈ Icc a' b', |T.pl.Agrad l' y| ≤ 8 * T.pl.Aflat l' * Wl 0 := fun y hy ↦ by
      rw [abs_of_pos (hApos y hy)]
      exact (hAwin l' hl'k y hy).2.trans
          (le_mul_of_one_le_right (by linarith only [hAflat_pos l']) hWl0)
    have h := fan_kit_aux_ode hab hWl hAC hhC hqd hM0 h0 (a + 1) (fun m hm y hy ↦
        hlg l' hl'lam m hm y hy)
    rw [hcA]; exact h
  have hBmono : ∀ P, 0 ≤ P → P ≤ Pm →
      2 * 2 ^ (a + 1) * M * ((P + 1) ^ 2 * (2 ^ (a + 1) * M * (4 * P ^ 2 + 1) + 1) ^ (a + 1)) ≤
        Bc := by
    intro P hP0 hPle
    rw [hBc]
    have h1 : (P + 1) ^ 2 ≤ (Pm + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hP0]) (by linarith only [hPle]) 2
    have h2 : (2 ^ (a + 1) * M * (4 * P ^ 2 + 1) + 1) ^ (a + 1) ≤
        (2 ^ (a + 1) * M * (4 * Pm ^ 2 + 1) + 1) ^ (a + 1) := by
      apply pow_le_pow_left₀ (by positivity)
      have : P ^ 2 ≤ Pm ^ 2 := pow_le_pow_left₀ hP0 hPle 2
      have h4 := mul_le_mul_of_nonneg_left (show 4 * P ^ 2 + 1 ≤
          4 * Pm ^ 2 + 1 by linarith only [this]) h2M
      linarith only [h4]
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hne_k : ∀ y ∈ Icc a' b', T.pl.xiN k y ≠ 0 := hne0 k (by omega)
  have hτkC := (hsm0 k le_rfl).1
  have hlayer : ∀ l', l' ≤ k →
      Kit.Weight.Bdd ((Cm' + 1) * (T.pl.Aflat l' * Γ)) W1 (a + 1) (fun s ↦
        inner ℝ (unitVec (T.pl.xiN k s)) (Reg.siteG T.pl l' s)) (Icc a' b') ∧
      Kit.Weight.Bdd ((Cm' + 1) * (T.pl.Aflat l' * T.pl.psi0 (l' + 1) * ΓP)) W1 (a + 1)
        (fun s ↦ inner ℝ (perp (unitVec (T.pl.xiN k s))) (Reg.siteG T.pl l' s)) (Icc a' b') := by
    intro l' hl'
    have hA0 : 0 ≤ T.pl.Aflat l' := (hAflat_pos l').le
    have hψ'0 : 0 ≤ T.pl.psi0 (l' + 1) := (hFS.pos l').1.le
    have hP0 : 0 ≤ M * T.pl.psi0 (l' + 1) := mul_nonneg hM0 hψ'0
    have hPle : M * T.pl.psi0 (l' + 1) ≤ Pm := mul_le_mul_of_nonneg_left (hψmono l') hM0
    have hSA0 : 0 ≤ 8 * T.pl.Aflat l' * cA :=
      mul_nonneg (mul_nonneg (by norm_num) hA0) (by linarith only [hcA1])
    have heG0 : 0 ≤ 8 * M₀ * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Aflat l' := by positivity
    have heGle : 8 * M * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Aflat l' ≤
        8 * M₀ * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Aflat l' :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hMM₀ (by norm_num)) (sq_nonneg _)) hA0
    have hFU : 2 * 2 ^ (a + 1) * M *
        (((M * T.pl.psi0 (l' + 1)) + 1) ^ 2 *
          (2 ^ (a + 1) * M * (4 * (M * T.pl.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ (a + 1)) *
        (8 * T.pl.Aflat l' * cA + 8 * M₀ * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Aflat l') ≤
          T.pl.Aflat l' * Γ := by
      have hB := hBmono _ hP0 hPle
      have hS : 8 * T.pl.Aflat l' * cA + 8 * M₀ * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Aflat l' ≤
          T.pl.Aflat l' * (8 * cA + 8 * M₀ * T.pl.psi0 1 ^ 2) := by
        have : T.pl.psi0 (l' + 1) ^ 2 ≤ T.pl.psi0 1 ^ 2 := pow_le_pow_left₀ hψ'0 (hψmono l') 2
        have h :=
          mul_le_mul_of_nonneg_left this
              (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hM₀0) hA0)
        linarith only [h]
      rw [hΓ]
      calc _ ≤ Bc * (T.pl.Aflat l' * (8 * cA + 8 * M₀ * T.pl.psi0 1 ^ 2)) := mul_le_mul hB hS
            (by positivity) hBc0
        _ = _ := by ring
    have hFP : 2 * 2 ^ (a + 1) * M *
        (((M * T.pl.psi0 (l' + 1)) + 1) ^ 2 *
          (2 ^ (a + 1) * M * (4 * (M * T.pl.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ (a + 1)) *
        (8 * T.pl.Aflat l' * cA * (M * T.pl.psi0 (l' + 1)) +
          8 * M₀ * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Aflat l') ≤
        T.pl.Aflat l' * T.pl.psi0 (l' + 1) * ΓP := by
      have hB := hBmono _ hP0 hPle
      have hS : 8 * T.pl.Aflat l' * cA * (M * T.pl.psi0 (l' + 1)) + 8 * M₀ * T.pl.psi0 (l' + 1) ^
          2 * T.pl.Aflat l' ≤
          T.pl.Aflat l' * T.pl.psi0 (l' + 1) * (8 * cA * M + 8 * M₀ * T.pl.psi0 1) := by
        have h :=
          mul_le_mul_of_nonneg_left (hψmono l')
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hM₀0) hA0) hψ'0)
        linarith only [h]
      rw [hΓP]
      calc _ ≤ Bc * (T.pl.Aflat l' * T.pl.psi0 (l' + 1) *
            (8 * cA * M + 8 * M₀ * T.pl.psi0 1)) := mul_le_mul hB hS (by positivity) hBc0
        _ = _ := by ring
    have hEGof : ∀ (Wl : ℕ → ℝ), (∀ i, 0 < Wl i) → (∀ i, T.pl.Ufan 0 k i ≤ (Cm' + 1) * Wl i) →
        (1 ≤ l' → ∀ j : Fin 2, Kit.Weight.Bdd
          (8 * M₀ * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Aflat l') Wl (a + 1)
          (fun s ↦ inner ℝ (e j) (Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s))
            (Icc a' b')) →
        ∀ j : Fin 2, Kit.Weight.Bdd (8 * M₀ * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Aflat l') Wl (a + 1)
          (fun s ↦ inner ℝ (e j) (Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s))
            (Icc a' b') := by
      intro Wl hWl hWl0 h j
      rcases Nat.eq_zero_or_pos l' with hl0 | hl'1
      · subst hl0
        intro i hi x hx
        have htk0 : 0 ≤ T.pl.t k := by rw [← hSF.t_zero]; exact hmonoT (Nat.zero_le k)
        have hEsm : ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s)
            (Icc (T.pl.t k) (T.pl.t (k + 1))) :=
          (hEG0s k hk).mono (Icc_subset_Icc htk0 le_rfl)
        have hfsm : ContDiffOn ℝ ∞ (fun s ↦
            inner ℝ (e j) (Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s))
            (Icc (T.pl.t k) (T.pl.t (k + 1))) := contDiffOn_const.inner ℝ hEsm
        refine fan_kit_aux_read hfsm htk0 ha' hab hb' (fun i' hi' y hy ↦ ?_) i hi x hx
        have hylo : T.pl.t k < y := ha'.trans_le hy.1
        have hyhi : y < T.pl.t (k + 1) := hy.2.trans_lt hb'
        have hcd : ContDiffWithinAt ℝ i' (fun s ↦
            Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Ici 0) y :=
          (fan_err_exceptional_aux_cdwa hEsm hylo hyhi).of_le (by exact_mod_cast le_top)
        have h1 := fan_read1_aux_ventry (uniqueDiffOn_Ici 0) (show y ∈
            Ici (0 : ℝ) from htk0.trans hylo.le) hcd j
        have h2 := hCE i' hi' k hk y ⟨hylo.le, hyhi⟩ (hyhi.trans (hSF.t_lt _))
        have hA8 : T.pl.Agrad 0 y ≤ 8 * T.pl.Aflat 0 := (hAwin 0 (Nat.zero_le k) y hy).2
        have hA0' : 0 ≤ T.pl.Agrad 0 y := by
          linarith [(hAwin 0 (Nat.zero_le k) y hy).1, hAflat_pos 0]
        have hU0 : 0 ≤ T.pl.Ufan 0 k i' := (hFS.U_pos 0 k i' (Nat.zero_le k)).le
        have hCE' : CE ≤ max CE 0 := le_max_left _ _
        have hψsq : 0 ≤ T.pl.psi0 1 ^ 2 := sq_nonneg _
        calc |iteratedDerivWithin i' (fun s ↦
              inner ℝ (e j) (Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s)) (Ici 0) y|
            ≤ ‖iteratedDerivWithin i' (fun s ↦ Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s)
              (Ici 0) y‖ := h1
          _ ≤ CE * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 y * T.pl.Ufan 0 k i' := h2
          _ ≤ max CE 0 * T.pl.psi0 1 ^ 2 * (8 * T.pl.Aflat 0) * ((Cm' + 1) * Wl i') := by
              have s1 : CE * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 y * T.pl.Ufan 0 k i' ≤
                  max CE 0 * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 y * T.pl.Ufan 0 k i' :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCE' hψsq) hA0') hU0
              have s2 : max CE 0 * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 y * T.pl.Ufan 0 k i' ≤
                  max CE 0 * T.pl.psi0 1 ^ 2 * (8 * T.pl.Aflat 0) * T.pl.Ufan 0 k i' :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hA8 (mul_nonneg (le_max_right _ _) hψsq)) hU0
              have s3 : max CE 0 * T.pl.psi0 1 ^ 2 * (8 * T.pl.Aflat 0) * T.pl.Ufan 0 k i' ≤
                  max CE 0 * T.pl.psi0 1 ^ 2 * (8 * T.pl.Aflat 0) * ((Cm' + 1) * Wl i') :=
                mul_le_mul_of_nonneg_left (hWl0 i')
                  (mul_nonneg (mul_nonneg (le_max_right _ _) hψsq) (by linarith [hAflat_pos 0]))
              linarith
          _ = 8 * (max CE 0 * (Cm' + 1)) * T.pl.psi0 (0 + 1) ^ 2 * T.pl.Aflat 0 * Wl i' := by ring
          _ ≤ 8 * M₀ * T.pl.psi0 (0 + 1) ^ 2 * T.pl.Aflat 0 * Wl i' :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hCEM₀ (by norm_num)) hψsq) (hAflat_pos 0).le) (hWl i').le
      · exact h hl'1 j
    rcases Nat.lt_or_ge l' k with hlt | hge
    · have hψk : T.pl.psi0 (k - 1 + 1) ≤ T.pl.psi0 (l' + 1) := hψanti l' (k - 1) (by omega)
      have hτk : Kit.Weight.Bdd (M * T.pl.psi0 (l' + 1)) W0 (a + 1) (T.pl.tauTilt k) (Icc a' b') :=
        (hτ0' k (Nat.sub_le k 1) le_rfl).mono le_rfl (mul_le_mul_of_nonneg_left hψk hM0) hW0sub
      have hτl : Kit.Weight.Bdd (M * T.pl.psi0 (l' + 1)) W0 (a + 1) (T.pl.tauTilt l') (Icc a' b') :=
        hτ0 l' (by omega)
      have hA := hArow (k - 1) W0 hW0sub hW00 hlog0 l' (by omega) hl'
      have hEG := hEGof W0 hW0pos hW0zero fun hl'1 j ↦
          (hG0 l' hl'1 (by omega) hl' (fun h ↦ absurd h (by omega)) j).mono le_rfl heGle hW0sub
      obtain ⟨hU, hP⟩ := fan_Gentry_rows T.pl k l' hab (a + 1) hW0sub hW00 hP0 hSA0 hne_k
          (hne0 l' (by omega)) hτkC
        (hsm0 l' hl').1 (hsm0 l' hl').2.2.1 (hEGs l' hl') (hsgn l' hl') hτk hτl hA hEG
      constructor
      · have h := (hU.mono le_rfl hFU hW0sub).weight_le_mul (mul_nonneg hA0 hΓ0) (fun m _ ↦ hW01 m)
        exact h
      · have h := (hP.mono le_rfl hFP hW0sub).weight_le_mul (mul_nonneg (mul_nonneg hA0 hψ'0) hΓP0)
          (fun m _ ↦ hW01 m)
        exact h
    · have hlk : l' = k := le_antisymm hl' hge
      subst hlk
      have hτk : Kit.Weight.Bdd (M * T.pl.psi0 (l' + 1)) W1 (a + 1) (T.pl.tauTilt l') (Icc a' b') :=
        hτ1 l' le_rfl
      have hA := hArow l' W1 hW1sub hW10 hlog1 l' le_rfl le_rfl
      have hEG := hEGof W1 hW1pos hW1zero fun hl'1 j ↦
          (hG1 l' hl'1 le_rfl le_rfl (fun _ ↦ hms) j).mono le_rfl heGle hW1sub
      obtain ⟨hU, hP⟩ := fan_Gentry_rows T.pl l' l' hab (a + 1) hW1sub hW10 hP0 hSA0 hne_k
          hne_k hτkC hτkC
        (hsm0 l' le_rfl).2.2.1 (hEGs l' le_rfl) (hsgn l' le_rfl) hτk hτk hA hEG
      have hW11 : ∀ m ≤ a + 1, W1 m ≤ (Cm' + 1) * W1 m :=
        fun m _ ↦ le_mul_of_one_le_left (hW1pos m).le (by linarith only [hCm'0])
      exact ⟨(hU.mono le_rfl hFU hW1sub).weight_le_mul (mul_nonneg hA0 hΓ0) hW11,
        (hP.mono le_rfl hFP hW1sub).weight_le_mul (mul_nonneg (mul_nonneg hA0 hψ'0) hΓP0) hW11⟩
  have hGsum : ∀ s ∈ Icc a' b', T.pl.Glt (k + 1) s = ∑ l' ∈ Finset.range (k + 1),
      Reg.siteG T.pl l' s := by
    intro s hs
    have h : ∀ l' ∈ Finset.range (k + 1), Reg.siteG T.pl l' s =
        (T.pl.bg (l' + 1) (T.pl.t (k + 1))).G s - (T.pl.bg l' (T.pl.t (k + 1))).G s := fun l' hl' ↦
      fan_read1_ring_s_for_2_aux_siteG_eq NStar Cr Cg T hT k l' s
        (hJt s hs l' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl')))
    rw [Finset.sum_congr rfl h,
        Finset.sum_range_sub (fun i ↦ (T.pl.bg i (T.pl.t (k + 1))).G s), hbgG0, sub_zero]
    simp only [TowerData.Glt, Background.G, TowerData.bg, min_self, min_eq_left (hs.2.trans hb'.le)]
  have huC : ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.pl.xiN k s)) (Icc a' b') := by
    obtain ⟨-, -, hx⟩ := hbgG k hk (by omega)
    have h := ((hx.norm ℝ hne_k).inv fun t ht ↦ norm_ne_zero_iff.2 (hne_k t ht)).smul hx
    refine h.congr fun t _ ↦ ?_
    change (1 / ‖T.pl.xiN k t‖) • T.pl.xiN k t = ‖T.pl.xiN k t‖⁻¹ • T.pl.xiN k t
    rw [one_div]
  have hupC : ContDiffOn ℝ ∞ (fun s ↦ perp (unitVec (T.pl.xiN k s))) (Icc a' b') :=
    fan_order0_aux_perp_smooth.comp_contDiffOn huC
  have hfUC : ∀ l' ∈ Finset.range (k + 1),
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (unitVec (T.pl.xiN k s)) (Reg.siteG T.pl l' s)) (Icc a' b') :=
    fun l' hl' ↦ huC.inner ℝ (hsiteGs l' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl')))
  have hfPC : ∀ l' ∈ Finset.range (k + 1),
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (perp (unitVec (T.pl.xiN k s))) (Reg.siteG T.pl l' s))
        (Icc a' b') :=
    fun l' hl' ↦ hupC.inner ℝ (hsiteGs l' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl')))
  have hsumU := fan_kit_aux_sum hab (Finset.range (k + 1)) (fun l' s ↦
      inner ℝ (unitVec (T.pl.xiN k s)) (Reg.siteG T.pl l' s))
    (fun l' ↦ (Cm' + 1) * (T.pl.Aflat l' * Γ)) hfUC (fun l' hl' ↦
      (hlayer l' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl'))).1)
  have hsumP := fan_kit_aux_sum hab (Finset.range (k + 1)) (fun l' s ↦
      inner ℝ (perp (unitVec (T.pl.xiN k s))) (Reg.siteG T.pl l' s))
    (fun l' ↦ (Cm' + 1) * (T.pl.Aflat l' * T.pl.psi0 (l' + 1) * ΓP)) hfPC
    (fun l' hl' ↦ (hlayer l' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl'))).2)
  have heqU : ∀ s ∈ Icc a' b', ∑ l' ∈ Finset.range (k + 1),
      inner ℝ (unitVec (T.pl.xiN k s)) (Reg.siteG T.pl l' s) =
      inner ℝ (unitVec (T.pl.xiN k s)) (T.pl.Glt (k + 1) s) := fun s hs ↦ by
    rw [hGsum s hs, inner_sum]
  have heqP : ∀ s ∈ Icc a' b', ∑ l' ∈ Finset.range (k + 1),
      inner ℝ (perp (unitVec (T.pl.xiN k s))) (Reg.siteG T.pl l' s) =
      inner ℝ (perp (unitVec (T.pl.xiN k s))) (T.pl.Glt (k + 1) s) := fun s hs ↦ by
    rw [hGsum s hs, inner_sum]
  have hGUC : ContDiffOn ℝ ∞ (fun s ↦
      inner ℝ (unitVec (T.pl.xiN k s)) (T.pl.Glt (k + 1) s)) (Icc a' b') :=
    (ContDiffOn.sum hfUC).congr fun s hs ↦ (heqU s hs).symm
  have hGPC : ContDiffOn ℝ ∞ (fun s ↦
      inner ℝ (perp (unitVec (T.pl.xiN k s))) (T.pl.Glt (k + 1) s)) (Icc a' b') :=
    (ContDiffOn.sum hfPC).congr fun s hs ↦ (heqP s hs).symm
  have hsumA : ∑ l' ∈ Finset.range k, T.pl.Aflat l' ≤ 2 * T.pl.Aflat (k - 1) := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have : k = 1 := by omega
      subst this
      rw [Finset.sum_range_one]; simp only [Nat.sub_self]; linarith only [hAflat_pos 0]
    · have h := Tower.propN_aux_sum T.pl (k - 1) (fun i _ ↦ hAflat_pos i) (fun i hi1 _ ↦ hρ10 i hi1)
          (k - 1) (by omega) le_rfl
      rw [show Finset.range k = Finset.range (k - 1 + 1) by rw [Nat.sub_add_cancel hk],
          Finset.sum_range_succ]
      linarith only [h, hAflat_pos (k - 1)]
  have hAk1 : T.pl.Aflat (k - 1) ≤ T.pl.Aflat k * T.pl.psi0 (k + 1) ^ 2 / c := by
    have hρ := hAρ k hk
    have hcle := hcρ k hk
    rw [le_div_iff₀ hc0, hρ]
    calc T.pl.Aflat (k - 1) * c ≤ T.pl.Aflat (k - 1) * (T.pl.rho k * T.pl.psi0 (k + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hcle (hAflat_pos (k - 1)).le
      _ = T.pl.rho k * T.pl.Aflat (k - 1) * T.pl.psi0 (k + 1) ^ 2 := by ring
  have hAk1' : T.pl.Aflat (k - 1) ≤ T.pl.Aflat k := by
    rw [hAρ k hk]
    have h1 : (1 : ℝ) ≤ T.pl.rho k := le_trans (by norm_num) (hρ10 k hk)
    exact le_mul_of_one_le_left (hAflat_pos (k - 1)).le h1
  have hψk0 := (hFS.pos k).1
  have hSU : ∑ l' ∈ Finset.range (k + 1), (Cm' + 1) * (T.pl.Aflat l' * Γ) ≤
      (Cm' + 1) * Γ * (3 * T.pl.Aflat k) := by
    rw [Finset.sum_range_succ]
    have e1 : ∑ l' ∈ Finset.range k, (Cm' + 1) * (T.pl.Aflat l' * Γ) =
        (Cm' + 1) * Γ * ∑ l' ∈ Finset.range k, T.pl.Aflat l' := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [e1]
    have h0 : 0 ≤ (Cm' + 1) * Γ := mul_nonneg (by linarith only [hCm'0]) hΓ0
    have h1 : ∑ l' ∈ Finset.range k, T.pl.Aflat l' ≤ 2 * T.pl.Aflat k :=
      hsumA.trans (by linarith only [hAk1'])
    have h2 := mul_le_mul_of_nonneg_left h1 h0
    have e2 : (Cm' + 1) * (T.pl.Aflat k * Γ) = (Cm' + 1) * Γ * T.pl.Aflat k := by ring
    rw [e2]
    linarith only [h2]
  have hSP : ∑ l' ∈ Finset.range (k + 1), (Cm' + 1) * (T.pl.Aflat l' * T.pl.psi0 (l' + 1) * ΓP) ≤
      (Cm' + 1) * ΓP * (2 * T.pl.psi0 1 * (T.pl.Aflat k * T.pl.psi0 (k + 1) ^ 2 / c) +
        T.pl.Aflat k * T.pl.psi0 (k + 1)) := by
    rw [Finset.sum_range_succ]
    have e1 : ∑ l' ∈ Finset.range k, (Cm' + 1) * (T.pl.Aflat l' * T.pl.psi0 (l' + 1) * ΓP) =
        (Cm' + 1) * ΓP * ∑ l' ∈ Finset.range k, T.pl.Aflat l' * T.pl.psi0 (l' + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have e2 : ∑ l' ∈ Finset.range k, T.pl.Aflat l' * T.pl.psi0 (l' + 1) ≤
        T.pl.psi0 1 * ∑ l' ∈ Finset.range k, T.pl.Aflat l' := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l' _ ↦ by
        have := mul_le_mul_of_nonneg_left (hψmono l') (hAflat_pos l').le
        linarith only [this]
    rw [e1]
    have h0 : 0 ≤ (Cm' + 1) * ΓP := mul_nonneg (by linarith only [hCm'0]) hΓP0
    have e3 : ∑ l' ∈ Finset.range k, T.pl.Aflat l' * T.pl.psi0 (l' + 1) ≤
        2 * T.pl.psi0 1 * (T.pl.Aflat k * T.pl.psi0 (k + 1) ^ 2 / c) := by
      have h5 : ∑ l' ∈ Finset.range k, T.pl.Aflat l' ≤
          2 * (T.pl.Aflat k * T.pl.psi0 (k + 1) ^ 2 / c) :=
        hsumA.trans (by linarith only [hAk1])
      have := mul_le_mul_of_nonneg_left h5 hψ1.le
      linarith only [e2, this]
    have h6 := mul_le_mul_of_nonneg_left e3 h0
    have e4 : (Cm' + 1) * (T.pl.Aflat k * T.pl.psi0 (k + 1) * ΓP) =
        (Cm' + 1) * ΓP * (T.pl.Aflat k * T.pl.psi0 (k + 1)) := by ring
    rw [e4]
    linarith only [h6]
  have hbdU := (hsumU.mono le_rfl hSU hW1sub)
  have hbdP := (hsumP.mono le_rfl hSP hW1sub)
  have hn : (((a + 1 : ℕ)) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hcU := Kit.Weight.Bdd.const_mul hab (1 / T.pl.Agrad k (T.pl.manStart (k + 1)))
      ((ContDiffOn.sum hfUC).of_le hn) hbdU
  have hcP :=
    Kit.Weight.Bdd.const_mul hab (1 / (T.pl.psi0 (k + 1) * T.pl.Agrad k (T.pl.manStart (k + 1))))
    ((ContDiffOn.sum hfPC).of_le hn) hbdP
  have hApos' : 0 < T.pl.psi0 (k + 1) * T.pl.Agrad k (T.pl.manStart (k + 1)) :=
    mul_pos hψk0 hAms_pos
  refine ⟨hGUC.div_const _, hGPC.div_const _, ?_, ?_⟩
  · intro i hi x hx
    have heq : EqOn (fun s ↦ 1 / T.pl.Agrad k (T.pl.manStart (k + 1)) *
        ∑ l' ∈ Finset.range (k + 1), inner ℝ (unitVec (T.pl.xiN k s)) (Reg.siteG T.pl l' s))
        (fun t ↦ inner ℝ (unitVec (T.pl.xiN k t)) (T.pl.Glt (k + 1) t) /
          T.pl.Agrad k (T.pl.manStart (k + 1))) (Icc a' b') :=
      fun s hs ↦ by
        change 1 / T.pl.Agrad k (T.pl.manStart (k + 1)) * ∑ l' ∈ Finset.range (k + 1),
            inner ℝ (unitVec (T.pl.xiN k s)) (Reg.siteG T.pl l' s) =
          inner ℝ (unitVec (T.pl.xiN k s)) (T.pl.Glt (k + 1) s) /
            T.pl.Agrad k (T.pl.manStart (k + 1))
        rw [heqU s hs]; ring
    rw [← iteratedDerivWithin_congr heq hx]
    refine (hcU i hi x hx).trans (mul_le_mul_of_nonneg_right ?_ (hW1pos i).le)
    rw [abs_of_pos (one_div_pos.2 hAms_pos), div_mul_eq_mul_div, one_mul, div_le_iff₀ hAms_pos]
    have h0 : 0 ≤ 2 * (Cm' + 1) * Γ * 3 := by positivity
    have h7 := mul_le_mul_of_nonneg_left hAms h0
    linarith only [h7]
  · intro i hi x hx
    have heq : EqOn (fun s ↦ 1 / (T.pl.psi0 (k + 1) * T.pl.Agrad k (T.pl.manStart (k + 1))) *
        ∑ l' ∈ Finset.range (k + 1), inner ℝ (perp (unitVec (T.pl.xiN k s))) (Reg.siteG T.pl l' s))
        (fun t ↦ inner ℝ (perp (unitVec (T.pl.xiN k t))) (T.pl.Glt (k + 1) t) /
          (T.pl.psi0 (k + 1) * T.pl.Agrad k (T.pl.manStart (k + 1)))) (Icc a' b') :=
      fun s hs ↦ by
        change 1 / (T.pl.psi0 (k + 1) * T.pl.Agrad k (T.pl.manStart (k + 1))) *
          ∑ l' ∈ Finset.range (k + 1),
            inner ℝ (perp (unitVec (T.pl.xiN k s))) (Reg.siteG T.pl l' s) =
          inner ℝ (perp (unitVec (T.pl.xiN k s))) (T.pl.Glt (k + 1) s) /
            (T.pl.psi0 (k + 1) * T.pl.Agrad k (T.pl.manStart (k + 1)))
        rw [heqP s hs]; ring
    rw [← iteratedDerivWithin_congr heq hx]
    refine (hcP i hi x hx).trans (mul_le_mul_of_nonneg_right ?_ (hW1pos i).le)
    rw [abs_of_pos (one_div_pos.2 hApos'), div_mul_eq_mul_div, one_mul, div_le_iff₀ hApos']
    have h0 : 0 ≤ (Cm' + 1) * ΓP := mul_nonneg (by linarith only [hCm'0]) hΓP0
    have hψle : T.pl.psi0 (k + 1) ≤ T.pl.psi0 1 := hψmono k
    have hA0 := (hAflat_pos k).le
    have e1 : T.pl.Aflat k * T.pl.psi0 (k + 1) ^ 2 / c ≤
        T.pl.psi0 1 / c * (T.pl.Aflat k * T.pl.psi0 (k + 1)) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc0, pow_two]
      have := mul_le_mul_of_nonneg_left hψle (mul_nonneg hA0 hψk0.le)
      linarith only [this]
    have e2 : (Cm' + 1) * ΓP * (2 * T.pl.psi0 1 * (T.pl.Aflat k * T.pl.psi0 (k + 1) ^ 2 / c) +
        T.pl.Aflat k * T.pl.psi0 (k + 1)) ≤
        (Cm' + 1) * ΓP * (2 * T.pl.psi0 1 * (T.pl.psi0 1 / c) + 1) *
          (T.pl.Aflat k * T.pl.psi0 (k + 1)) := by
      have h8 := mul_le_mul_of_nonneg_left e1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hψ1.le)
      have h9 := mul_le_mul_of_nonneg_left h8 h0
      have e5 : (Cm' + 1) * ΓP * (2 * T.pl.psi0 1 * (T.pl.psi0 1 / c) + 1) *
          (T.pl.Aflat k * T.pl.psi0 (k + 1)) =
          (Cm' + 1) * ΓP * (2 * T.pl.psi0 1 *
            (T.pl.psi0 1 / c * (T.pl.Aflat k * T.pl.psi0 (k + 1)))) +
            (Cm' + 1) * ΓP * (T.pl.Aflat k * T.pl.psi0 (k + 1)) := by ring
      rw [e5]
      linarith only [h9]
    have e3 : T.pl.Aflat k * T.pl.psi0 (k + 1) ≤
        2 * (T.pl.psi0 (k + 1) * T.pl.Agrad k (T.pl.manStart (k + 1))) := by
      have := mul_le_mul_of_nonneg_left hAms hψk0.le
      linarith only [this]
    have h1 : 0 ≤ (Cm' + 1) * ΓP * (2 * T.pl.psi0 1 * (T.pl.psi0 1 / c) + 1) :=
      mul_nonneg h0 (by have := div_nonneg hψ1.le hc0.le; positivity)
    calc _ ≤ (Cm' + 1) * ΓP * (2 * T.pl.psi0 1 * (T.pl.psi0 1 / c) + 1) *
          (T.pl.Aflat k * T.pl.psi0 (k + 1)) := e2
      _ ≤ (Cm' + 1) * ΓP * (2 * T.pl.psi0 1 * (T.pl.psi0 1 / c) + 1) *
          (2 * (T.pl.psi0 (k + 1) * T.pl.Agrad k (T.pl.manStart (k + 1)))) :=
          mul_le_mul_of_nonneg_left e3 h1
      _ = 2 * (Cm' + 1) * (ΓP * (2 * T.pl.psi0 1 * (T.pl.psi0 1 / c) + 1)) *
          (T.pl.psi0 (k + 1) * T.pl.Agrad k (T.pl.manStart (k + 1))) := by
          ring

end SolutionConstruction
end Ring
end EulerBlowup
