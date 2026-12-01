/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.BackgroundRows.Decomposition
import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanOrderZero.BaseStep
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.ScheduleSizes

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanStepSlow.SlowBounds

/-!
# The slow half of the fan step

Raises the order of the time derivatives of the tilt and the shear of every layer by one, solving
their Riccati type equations in the slow time of the stage (`fan_step_slow`): from the fan bounds
of order `a`, the dressing errors have bounded slow time derivatives of order `a + 1`.
`fan_step_slow_aux_lam_slow` reads `realLam` at slow time `s` off the site gradients at `ofSlow s`.
The Riccati equation of the child tilt is in
`BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStepSlow.Riccati`, and the slow time
bounds on the reduced coordinates are in
`BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStepSlow.SlowBounds`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg

/-- `realLam` in terms of the older site gradients and the parent's own error. -/
private theorem fan_step_slow_aux_lam_lab (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (k : ℕ) (hk : 1 ≤ k)
    (t : ℝ) (ht : t ∈ Ioo (T.t k) (T.t (k + 1))) (htT : t < T.Tstar) (hne : T.xiN k t ≠ 0) :
    -(inner ℝ (unitVec (T.xiN k t)) (T.Dlt (k + 1) t (unitVec (T.xiN k t))) -
        inner ℝ (perp (unitVec (T.xiN k t))) (T.Dlt (k + 1) t (perp (unitVec (T.xiN k t))))) /
          T.varpiS k =
      (T.varpiS k)⁻¹ * -((∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.xiN k t)) ((Reg.siteD T l' t) (unitVec (T.xiN k t)))) +
        inner ℝ (unitVec (T.xiN k t))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t)) (unitVec (T.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T l' t) (perp (unitVec (T.xiN k t))))) +
        inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
            (perp (unitVec (T.xiN k t)))))) := by
  obtain ⟨-, -, -, -, hD, -⟩ := fan_ident NStar Cg T hT k hk t ht htT
  set u := unitVec (T.xiN k t) with hu
  have hun : ‖u‖ = 1 := by rw [hu]; exact Tower.frame2D_facts_aux_unit_norm _ hne
  obtain ⟨f1, _, _, f4⟩ := fan_step_slow_aux_frame u hun
  have hJ1 : inner ℝ u (Jop u) = 0 := by
    rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]; exact f1
  have hJ4 : inner ℝ (perp u) (Jop (perp u)) = 0 := by
    rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, perp_perp,
        inner_neg_right, f4, neg_zero]
  have hNk : 0 < T.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T k
  have hxi : Layer.shearCLM (T.xi k t) = Layer.shearCLM (‖T.xiN k t‖ • u) := by
    have h1 : T.xi k t = T.N k • T.xiN k t := rfl
    have h2 : T.xiN k t = ‖T.xiN k t‖ • u := by
      rw [hu, unitVec, smul_smul, one_div, mul_inv_cancel₀ (norm_ne_zero_iff.2 hne), one_smul]
    rw [h1, fan_frame_aux_shear_smul (T.N k) hNk.ne']
    exact congrArg _ h2
  obtain ⟨s1, s2⟩ := fan_step_slow_aux_shear_frame u hun _ (norm_ne_zero_iff.2 hne)
  have d1 : Layer.shearCLM (T.xi k t) u = perp u := by rw [hxi]; exact s1
  have d2 : Layer.shearCLM (T.xi k t) (perp u) = 0 := by rw [hxi]; exact s2
  have e1 := hD (k + 1) le_rfl u u
  have e2 := hD (k + 1) le_rfl (perp u) (perp u)
  rw [Finset.sum_range_succ] at e1 e2
  have hsplit : ∀ w, Reg.siteD T k t w =
      (Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t)) w +
      T.Omega k t • Layer.shearCLM (T.xi k t) w := by
    norm_num
  rw [div_eq_inv_mul, e1, e2, hJ1, hJ4, hsplit u, hsplit (perp u), d1, d2, inner_add_right,
      inner_add_right, inner_smul_right,
    inner_smul_right, f1, inner_zero_right]
  ring

/-- The order of the times of a stage and the range of `ofSlow` on the manoeuvre. -/
private theorem fan_step_slow_aux_stagefacts (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (k : ℕ) (hk : 1 ≤ k) :
    T.manStart (k + 1) < T.t (k + 1) ∧ T.t k < T.manStart (k + 1) ∧ 0 < T.varpiS k ∧
      (∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))), T.ofSlow k s ∈
        Icc (T.manStart (k + 1)) (T.t (k + 1))) ∧
      (∀ s ∈ Ico 0 (T.slow k (T.t (k + 1))), T.ofSlow k s ∈ Ioo (T.t k) (T.t (k + 1)) ∧
        T.ofSlow k s < T.Tstar) ∧
      0 < T.slow k (T.t (k + 1)) := by
  have hSF := staircase_facts NStar Cg T hT
  have hϖ : 0 < T.varpiS k := ((fan_currency NStar T hT.toCore).2.2.1 k).2.1
  obtain ⟨hc, hrun⟩ := hT.run k hk
  have h1 := hrun.tD_gt.1
  have h2 := hrun.tD_gt.2
  have hS : T.slow k (T.t (k + 1)) = T.varpiS k * (T.t (k + 1) - T.manStart (k + 1)) := by rfl
  have hof : ∀ s, T.ofSlow k s = T.manStart (k + 1) + s / T.varpiS k := fun s ↦ rfl
  refine ⟨h2, h1, hϖ, fun s hs ↦ ?_, fun s hs ↦ ?_, by rw [hS]; exact mul_pos hϖ (by linarith)⟩
  · rw [hof]
    have hs2 : s / T.varpiS k ≤ T.t (k + 1) - T.manStart (k + 1) := by
      rw [div_le_iff₀ hϖ]; rw [hS] at hs; linarith [hs.2]
    exact ⟨by linarith [div_nonneg hs.1 hϖ.le], by linarith⟩
  · rw [hof]
    have hs2 : s / T.varpiS k < T.t (k + 1) - T.manStart (k + 1) := by
      rw [div_lt_iff₀ hϖ]; rw [hS] at hs; linarith [hs.2]
    refine ⟨⟨by linarith [div_nonneg hs.1 hϖ.le], by linarith⟩, ?_⟩
    exact lt_trans (by linarith) (hSF.t_lt (k + 1))

/-- `realLam` at slow time `s` in terms of the site gradients at `ofSlow s`. -/
private theorem fan_step_slow_aux_lam_slow (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (hk : 1 ≤ k) :
    ContDiffOn ℝ ∞ (fun t ↦ (T.varpiS k)⁻¹ *
      -((∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.xiN k t)) ((Reg.siteD T l' t) (unitVec (T.xiN k t)))) +
        inner ℝ (unitVec (T.xiN k t))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t)) (unitVec (T.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T l' t) (perp (unitVec (T.xiN k t))))) +
        inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
            (perp (unitVec (T.xiN k t)))))))
          (Icc (T.manStart (k + 1)) (T.t (k + 1))) ∧
    ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))), T.realLam k s =
      (fun t ↦ (T.varpiS k)⁻¹ *
        -((∑ l' ∈ Finset.range k,
          inner ℝ (unitVec (T.xiN k t)) ((Reg.siteD T l' t) (unitVec (T.xiN k t)))) +
        inner ℝ (unitVec (T.xiN k t))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t)) (unitVec (T.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T l' t) (perp (unitVec (T.xiN k t))))) +
        inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
            (perp (unitVec (T.xiN k t)))))))
          (T.ofSlow k s) := by
  obtain ⟨_, hkm, hϖ, hofI, hofO, hS⟩ := fan_step_slow_aux_stagefacts NStar Cg T hT k hk
  obtain ⟨⟨hξk, -, huC, hpC⟩, -, ⟨hτC, hΩC, -, -⟩, ⟨hsD, hDk, hDk1, -⟩, -, hnz⟩ :=
    fan_step_slow_aux_smooth_closed NStar Cg hNuni T hT k hk
  set Jc := Icc (T.manStart (k + 1)) (T.t (k + 1))
  have hEC : ContDiffOn ℝ ∞ (fun s ↦
      Reg.siteD T k s - T.Omega k s • Layer.shearCLM (T.xi k s)) Jc :=
    fan_kit_aux_err_smooth NStar Cg hNuni T hT k hk k le_rfl _ hkm.le hτC hΩC
  have hsum : ∀ (v w : ℝ → R2), ContDiffOn ℝ ∞ v Jc → ContDiffOn ℝ ∞ w Jc →
      ContDiffOn ℝ ∞ (fun s ↦ ∑ l' ∈ Finset.range k,
        inner ℝ (v s) ((Reg.siteD T l' s) (w s))) Jc := by
    intro v w hv hw
    refine ContDiffOn.sum fun l' hl' ↦ ?_
    have hl'k : l' ≤ k := by have := Finset.mem_range.1 hl'; omega
    exact hv.inner ℝ ((hsD l' hl'k).clm_apply hw)
  have hΛC : ContDiffOn ℝ ∞ (fun t ↦
      (T.varpiS k)⁻¹ * -((∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.xiN k t)) ((Reg.siteD T l' t) (unitVec (T.xiN k t)))) +
        inner ℝ (unitVec (T.xiN k t))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t)) (unitVec (T.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T l' t) (perp (unitVec (T.xiN k t))))) +
        inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
            (perp (unitVec (T.xiN k t))))))) Jc :=
    contDiffOn_const.mul (((hsum _ _ huC huC).add (huC.inner ℝ (hEC.clm_apply huC))).sub
      ((hsum _ _ hpC hpC).add (hpC.inner ℝ (hEC.clm_apply hpC)))).neg
  refine ⟨hΛC, ?_⟩
  have hofC : ContDiffOn ℝ ∞ (T.ofSlow k) (Icc 0 (T.slow k (T.t (k + 1)))) :=
    (contDiff_const.add (contDiff_id.div_const _)).contDiffOn
  have hF : ContDiffOn ℝ ∞ (fun t ↦
      -((inner ℝ (T.xiN k t) ((T.Dlt (k + 1) t - T.Dlt k t) (T.xiN k t)) -
        inner ℝ (perp (T.xiN k t)) ((T.Dlt (k + 1) t - T.Dlt k t) (perp (T.xiN k t)))) +
      (inner ℝ (T.xiN k t) (T.Dlt k t (T.xiN k t)) -
        inner ℝ (perp (T.xiN k t)) (T.Dlt k t (perp (T.xiN k t))))) /
      (‖T.xiN k t‖ ^ 2 * T.varpiS k)) Jc := by
    have hpk : ContDiffOn ℝ ∞ (fun t ↦ perp (T.xiN k t)) Jc := by
      have h : ContDiffOn ℝ ∞ (fun s ↦ Jop (T.xiN k s)) Jc := Jop.contDiff.comp_contDiffOn hξk
      exact h.congr fun s _ ↦ (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _).symm
    have hAB : ContDiffOn ℝ ∞ (fun t ↦ T.Dlt (k + 1) t - T.Dlt k t) Jc := hDk1.sub hDk
    refine ContDiffOn.div ?_ ?_ ?_
    · exact (((hξk.inner ℝ (hAB.clm_apply hξk)).sub (hpk.inner ℝ (hAB.clm_apply hpk))).add
        ((hξk.inner ℝ (hDk.clm_apply hξk)).sub (hpk.inner ℝ (hDk.clm_apply hpk)))).neg
    · exact (hξk.norm ℝ fun t ht ↦ (hnz t ht).1).pow 2 |>.mul contDiffOn_const
    · intro t ht
      exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (hnz t ht).1)) hϖ.ne'
  have hRL : ContinuousOn (T.realLam k) (Icc 0 (T.slow k (T.t (k + 1)))) := by
    have h := (hF.comp hofC hofI).continuousOn
    exact h.congr fun s _ ↦ by unfold TowerData.realLam; rfl
  have hRR : ContinuousOn (fun s ↦
      (fun t ↦ (T.varpiS k)⁻¹ *
        -((∑ l' ∈ Finset.range k,
          inner ℝ (unitVec (T.xiN k t)) ((Reg.siteD T l' t) (unitVec (T.xiN k t)))) +
        inner ℝ (unitVec (T.xiN k t))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t)) (unitVec (T.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T l' t) (perp (unitVec (T.xiN k t))))) +
        inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
            (perp (unitVec (T.xiN k t)))))))
          (T.ofSlow k s)) (Icc 0 (T.slow k (T.t (k + 1)))) :=
    (hΛC.comp hofC hofI).continuousOn
  refine fan_step_slow_aux_eq_endpt hS hRL hRR fun s hs ↦ ?_
  obtain ⟨hO, hT'⟩ := hofO s hs
  rw [fan_step_slow_aux_alg_lam T k s]
  exact fan_step_slow_aux_lam_lab NStar Cg T hT k hk _ hO hT' (hnz _ (hofI s ⟨hs.1, hs.2.le⟩)).1

/-- The slow half of the fan step: from the fan bounds of order `a`, the dressing errors have
bounded slow time derivatives of order `a + 1`, and the lever coordinates `C` and `Φ` of order
`a + 2`. -/
theorem fan_step_slow (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (a : ℕ) (hfan : FanBounds T a)
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i)
    (hshear' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.Omega l) (Ici 0) t'| ≤ C * T.sigmaFlat l * T.Ufan l k i)
    (hlogA' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
          ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (fun x ↦ Real.log (T.Agrad l x)) (Ici 0) t'| ≤ C * T.Ufan l k i)
    (herr' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), T.manStart (l' + 1) ≤ t' →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (Ici 0) t'‖ ≤
            C * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k i ∧
        ‖iteratedDerivWithin i (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) t'‖ ≤
            C * T.psi0 (l' + 1) ^ 2 * T.Agrad l' t' * T.Ufan l' k i ∧
        |iteratedDerivWithin i
            (fun s ↦ inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
              ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s)))) (Ici 0) t'| ≤
            C * T.psi0 (l' + 1) ^ 3 * T.varpiS l' * T.Ufan l' k i) :
    (∃ C : ℝ, ∀ k, ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
      |iteratedDerivWithin (a + 1) (T.realEps1 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.realEps2 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.realEps3 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.realLam k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.realEta k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C) ∧
    (∃ C : ℝ, ∀ k, ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))), ∀ j : Fin 4, (j = 0 ∨ j = 1) →
      |iteratedDerivWithin (a + 2) (fun s' ↦ T.zOf k s' j) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤
          C) := by
  obtain ⟨⟨C₁, hb1⟩, ⟨C₂, hb2⟩⟩ := fan_step_slow_base NStar Cg hNuni T hT a
  obtain ⟨K₀, hcore⟩ := fan_step_slow_aux_core NStar Cg hNuni T hT a hfan htilt'
      hshear' hlogA' herr'
  have hSF := staircase_facts NStar Cg T hT
  have hκ := hT.klog.1
  have hψ : ∀ m, 0 < T.psi0 (m + 1) := fun m ↦ ((fan_currency NStar T hT.toCore).2.2.1 m).1
  have hpack : ∀ k, 1 ≤ k →
      (∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
        |iteratedDerivWithin (a + 1) (T.realEps1 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ K₀ ∧
        |iteratedDerivWithin (a + 1) (T.realEps2 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ K₀ ∧
        |iteratedDerivWithin (a + 1) (T.realEps3 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ K₀ ∧
        |iteratedDerivWithin (a + 1) (T.realLam k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ K₀ ∧
        |iteratedDerivWithin (a + 1) (T.realEta k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ K₀) ∧
      (∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))), ∀ j : Fin 4, (j = 0 ∨ j = 1) →
        |iteratedDerivWithin (a + 2) (fun s' ↦ T.zOf k s' j) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤
            K₀) := by
    intro k hk
    obtain ⟨hmt, hkm, hϖ, hofI, _, _⟩ := fan_step_slow_aux_stagefacts NStar Cg T hT k hk
    obtain ⟨⟨hξk, hξk1, huC, hpC⟩, ⟨hCC, hkhC, hρC⟩, ⟨hτC, hΩC, hAC, -⟩,
        ⟨hsD, hDk, hDk1, hGC⟩, hrawC, hnz⟩ :=
      fan_step_slow_aux_smooth_closed NStar Cg hNuni T hT k hk
    obtain ⟨hΛC, hLam⟩ := fan_step_slow_aux_lam_slow NStar Cg hNuni T hT k hk
    obtain ⟨hz0, hz1, he1, -⟩ := fan_step_slow_aux_compose T k
    set ms := T.manStart (k + 1)
    set Jc := Icc ms (T.t (k + 1))
    have hk1 : 1 ≤ k + 1 := by omega
    have hmsI : ms ∈ T.I k := ⟨hkm.le, hmt.le⟩
    have hAms : 0 < T.Agrad k ms := by
      have h := fan_err_rows_aux_dict NStar Cg T hT k k hk le_rfl ms hmsI;
          linarith [h.1, h.2.2.1]
    have hAf4 : 0 < T.Aflat4 (k + 1) := by
      have hI1 : T.t (k + 1) ∈ T.I (k + 1) :=
        ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self (k + 1))).le⟩
      have h :=
        (fan_err_rows_aux_dict NStar Cg T hT (k + 1) (k + 1) hk1
            le_rfl (T.t (k + 1)) hI1).2.2.2.1
      linarith
    have hkms : T.khat k ms ≠ 0 := (hnz ms ⟨le_rfl, hmt.le⟩).2.2.2
    have hρne : ∀ t ∈ Jc, T.khat k t / T.khat k ms ≠ 0 :=
      fun t ht ↦ div_ne_zero (hnz t ht).2.2.2 hkms
    have hrow := fun b' (hmb : ms < b') (hbt : b' < T.t (k + 1)) ↦ hcore k hk b' hmb hbt
    have hslow := fun (F f : ℝ → ℝ) (hfF : ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
        f s = F (T.ofSlow k s)) (hF : ContDiffOn ℝ ∞ F Jc)
      (i : ℕ) (hB : ∀ b', ms < b' → b' < T.t (k + 1) →
        ∀ t ∈ Icc ms b', |iteratedDerivWithin i F (Icc ms b') t| ≤ K₀ * T.varpiS k ^ i) ↦
      fan_step_slow_aux_slowify T k hϖ hmt F f hfF hF i K₀ hB
    have r1 := hslow (fun t ↦ T.Agrad k t / T.Agrad k ms - 1) (T.realEps1 k) (fun s _ ↦ he1 s)
      ((hAC.div_const _).sub contDiffOn_const) (a + 1) (fun b' hmb hbt t ht ↦ by
        have h := (hrow b' hmb hbt).2.2.1; exact h (a + 1) le_rfl t ht)
    have r3 := hslow (fun t ↦ T.khat k t / T.khat k ms - 1) (T.realEps3 k) (fun s _ ↦
        fan_step_slow_aux_alg2_eps3 T k s (hψ k).ne' (Real.sqrt_pos.2 (mul_pos hκ hAms)).ne'
          (Real.sqrt_pos.2 (mul_pos hκ hAf4)).ne')
      (hρC.sub contDiffOn_const) (a + 1) (fun b' hmb hbt t ht ↦ by
        have h := (hrow b' hmb hbt).2.2.2.2.1; exact h (a + 1) (by omega) t ht)
    have r4 := hslow _ (T.realLam k) hLam hΛC (a + 1) (fun b' hmb hbt t ht ↦ by
        have h := (hrow b' hmb hbt).2.2.2.1; exact h (a + 1) le_rfl t ht)
    have hgUC : ContDiffOn ℝ ∞ (fun t ↦
        inner ℝ (unitVec (T.xiN k t)) (T.Glt (k + 1) t) / T.Agrad k ms) Jc :=
      (huC.inner ℝ hGC).div_const _
    have hgPC : ContDiffOn ℝ ∞ (fun t ↦
        inner ℝ (perp (unitVec (T.xiN k t))) (T.Glt (k + 1) t) /
        (T.psi0 (k + 1) * T.Agrad k ms)) Jc :=
      (hpC.inner ℝ hGC).div_const _
    have hE2C : ContDiffOn ℝ ∞ (fun t ↦
        -((inner ℝ (unitVec (T.xiN k t)) (T.Glt (k + 1) t) / T.Agrad k ms) +
        T.childC k t * (inner ℝ (perp (unitVec (T.xiN k t))) (T.Glt (k + 1) t) /
          (T.psi0 (k + 1) * T.Agrad k ms))) *
        (T.khat k t / T.khat k ms)⁻¹ - 1) Jc :=
      ((hgUC.add (hCC.mul hgPC)).neg.mul (hρC.inv hρne)).sub contDiffOn_const
    have r2 := hslow _ (T.realEps2 k) (fun s hs ↦ by
        have ht := hofI s hs
        obtain ⟨hw, -, -, hkt⟩ := hnz _ ht
        rw [fan_step_slow_aux_alg2_eps2 T k s hκ hw hkt hkms (hψ k).ne' hAf4 hAms]
        have hgen : ∀ (gu gp C ρ A ψ : ℝ), A ≠ 0 → ψ ≠ 0 → ρ ≠ 0 →
            -(gu + C * gp / ψ) / (A * ρ) - 1 = -(gu / A + C * (gp / (ψ * A))) * ρ⁻¹ - 1 := by
          intro gu gp C ρ A ψ hA hψ' hρ; field_simp
        exact hgen _ _ _ _ _ _ hAms.ne' (hψ k).ne' (hρne _ ht)) hE2C (a +
              1) (fun b' hmb hbt t ht ↦ by
        have h := (hrow b' hmb hbt).2.2.2.2.2.2.1; exact h (a + 1) le_rfl t ht)
    have hΦC : ContDiffOn ℝ ∞ (fun t ↦
        (T.Omega k t - T.Omega k ms) / Real.sqrt (κ * T.Agrad k ms)) Jc :=
      (hΩC.sub contDiffOn_const).div_const _
    have hηC : ContDiffOn ℝ ∞ (fun t ↦
        T.psi0 (k + 1) * (fun t ↦ ((-(inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (T.xiN k t))) -
            inner ℝ (T.Dlt k t (T.xiN (k + 1) t)) (T.xiN k t)) *
              inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) -
          inner ℝ (T.xiN (k + 1) t) (T.xiN k t) *
            (inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (perp (T.xiN k t))) -
            inner ℝ (T.Dlt k t (perp (T.xiN (k + 1) t))) (T.xiN k t))) /
          inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) ^ 2) t / T.varpiS k -
        (T.Omega k t - T.Omega k ms) / Real.sqrt (κ * T.Agrad k ms) -
          (fun t ↦ (T.varpiS k)⁻¹ *
            -((∑ l' ∈ Finset.range k,
              inner ℝ (unitVec (T.xiN k t)) ((Reg.siteD T l' t) (unitVec (T.xiN k t)))) +
        inner ℝ (unitVec (T.xiN k t))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t)) (unitVec (T.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T l' t) (perp (unitVec (T.xiN k t))))) +
        inner ℝ (perp (unitVec (T.xiN k t)))
          ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
            (perp (unitVec (T.xiN k t)))))))
          t * T.childC k t) Jc :=
      ((((contDiffOn_const (c := T.psi0 (k + 1))).mul hrawC).div_const _).sub hΦC).sub (hΛC.mul hCC)
    have r5 := hslow _ (T.realEta k) (fun s hs ↦ by
        unfold TowerData.realEta
        rw [hLam s hs, fan_step_slow_aux_rawLab_eq]) hηC (a + 1) (fun b' hmb hbt t ht ↦ by
        have h := (hrow b' hmb hbt).2.2.2.2.2.2.2; exact h (a + 1) le_rfl t ht)
    have rC := hslow (T.childC k) (fun s ↦ T.zOf k s 0) (fun s _ ↦ hz0 s) hCC (a + 2)
        (fun b' hmb hbt t ht ↦ by
        have h := (hrow b' hmb hbt).1; exact h (a + 2) le_rfl t ht)
    have rΦ := hslow _ (fun s ↦ T.zOf k s 1) (fun s _ ↦ hz1 s) hΦC (a + 2) (fun b' hmb hbt t ht ↦ by
        have h := (hrow b' hmb hbt).2.1; exact h (a + 2) le_rfl t ht)
    refine ⟨fun s hs ↦ ⟨r1 s hs, r2 s hs, r3 s hs, r4 s hs, r5 s hs⟩, fun s hs j hj ↦ ?_⟩
    rcases hj with hj | hj
    · subst hj; exact rC s hs
    · subst hj; exact rΦ s hs
  refine ⟨⟨max C₁ K₀, fun k s hs ↦ ?_⟩, ⟨max C₂ K₀, fun k s hs j hj ↦ ?_⟩⟩
  · rcases Nat.eq_zero_or_pos k with h0 | hk
    · subst h0
      obtain ⟨h1, h2, h3, h4, h5⟩ := hb1 s hs
      exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), h3.trans (le_max_left _ _),
          h4.trans (le_max_left _ _),
        h5.trans (le_max_left _ _)⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := (hpack k hk).1 s hs
      exact ⟨h1.trans (le_max_right _ _), h2.trans (le_max_right _ _), h3.trans (le_max_right _ _),
          h4.trans (le_max_right _ _),
        h5.trans (le_max_right _ _)⟩
  · rcases Nat.eq_zero_or_pos k with h0 | hk
    · subst h0; exact (hb2 s hs j hj).trans (le_max_left _ _)
    · exact ((hpack k hk).2 s hs j hj).trans (le_max_right _ _)

end SolutionConstruction
end BoussinesqBlowup
