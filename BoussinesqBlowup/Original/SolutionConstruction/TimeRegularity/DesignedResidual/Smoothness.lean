/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Evolution.Tower.Layers
import BoussinesqBlowup.Original.Kit.ParamLinearOp
import BoussinesqBlowup.Original.StageStep.TheoremH.ChildLayer.Hypotheses
import PDE.DistributionTheory.TestFunction.IntegrationByParts

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.DesignedResidual.UniformRows
import BoussinesqBlowup.Original.Lit.PotentialTheory
public import BoussinesqBlowup.Original.Layer.TimeRates.Force.Total

/-!
# The designed residual is smooth uniformly in time

`designed_residual_rows` bounds every space and time derivative of the designed residual by one
number independent of time: for every `j` and `k` one number `Φ` bounds the `C^k` norms of the
`j`-th time derivatives. The proof writes the residual through the ledger pieces of the layers,
bounds the finitely many escaped layers (`designed_residual_rows_aux_LBj`) and the stirrer residual
(`designed_residual_rows_aux_steerj`), and sums the tail of the layers with the threshold
`NthrTail` (`designed_residual_rows_aux_smallj`). `designed_residuals_smooth_supported` shows that
at every time `fTheta` and `fOmega` are smooth and vanish outside a fixed ball, and that `fOmega`
has mean zero.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg PDE

/-- Finitely many stirrer derivative bounds give one common bound. -/
private theorem designed_residual_rows_aux_ctrl (T : TowerData κ Pr) (n : ℕ)
    (hc : ∀ j' ≤ n, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.Tstar,
      |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ ψbar) :
    ∃ Ψ : ℝ, ∀ j' ≤ n, ∀ t ∈ Ico 0 T.Tstar, |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ Ψ := by
  have h : ∀ j', ∃ ψbar : ℝ, j' ≤ n → ∀ t ∈ Ico 0 T.Tstar,
      |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ ψbar := by
    intro j'
    by_cases hj : j' ≤ n
    · obtain ⟨ψ, hψ⟩ := hc j' hj; exact ⟨ψ, fun _ ↦ hψ⟩
    · exact ⟨0, fun h' ↦ absurd h' hj⟩
  choose ψb hψb using h
  refine ⟨∑ j' ∈ Finset.range (n + 1), |ψb j'|, fun j' hj t ht ↦
      ((hψb j' hj t ht).trans (le_abs_self _)).trans ?_⟩
  exact Finset.single_le_sum (f := fun j' ↦ |ψb j'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (by omega))

/-- Uniform time rows for every ledger piece and for the stirrer residual. -/
private theorem designed_residual_rows_aux_ur_forces (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (j : ℕ) (hR : TimeReg Cg T (j + 1)) (m : ℕ) :
    (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁)
        (Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0)
        (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) m) ∧ ∀ i ≤ j, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.θL i τ y else 0) m s x) (Icc 0 τ₁) τ) ≤ ENNReal.ofReal (A i k)) ∧
    (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
        if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0)
        (fun i τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) m) ∧ ∀ i ≤ j, ∀ (k : ℕ),
        ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
            if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.omL i τ y else 0) m s x) (Icc 0 τ₁) τ) ≤ ENNReal.ofReal (A i k)) ∧
    (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (Tower.fSteer T.uSt T.omSt) ∧ ∀ i ≤ j, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          Tower.fSteer T.uSt T.omSt s x) (Icc 0 τ₁) τ) ≤ ENNReal.ofReal (A i k)) := by
  obtain ⟨Ψ, hΨ⟩ := designed_residual_rows_aux_ctrl T (j + 1 + 1) hR.control
  have hcut := fun i ↦ designed_residual_rows_aux_ur_cut NStar Cg hNuni T hT (j + 1) hR i
  obtain ⟨hust, homst⟩ := designed_residual_rows_aux_ur_steer NStar Cg T hT (j + 1) Ψ hΨ
  have hust' := fun c ↦ designed_residual_rows_aux_ur_le T.Tstar j (j + 1) (by omega) _ (hust c)
  have homst' := designed_residual_rows_aux_ur_le T.Tstar j (j + 1) (by omega) _ homst
  have hθ' := fun i ↦ designed_residual_rows_aux_ur_le T.Tstar j (j + 1) (by omega) _ (hcut i).1
  have hω' := fun i ↦ designed_residual_rows_aux_ur_le T.Tstar j (j + 1) (by omega) _ (hcut i).2.1
  have hu' := fun i c ↦ designed_residual_rows_aux_ur_le T.Tstar j (j + 1) (by omega) _
      ((hcut i).2.2 c)
  have hV : ∀ c : Fin 2, ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦
        Tower.velLt T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (m + 1) τ x c) ∧
        ∀ i ≤ j, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          Tower.velLt T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (m + 1) s x c)
          (Icc 0 τ₁) τ) ≤ ENNReal.ofReal (A i k) := by
    intro c
    have h := designed_residual_rows_aux_ur_add T.Tstar j _ _ (hust' c)
      (designed_residual_rows_aux_ur_sum T.Tstar j (Finset.range (m + 1)) (fun i τ x ↦
        if T.tIn i ≤ τ then T.uL i τ x c else 0)
        (fun i _ ↦ hu' i c))
    refine designed_residual_rows_aux_ur_congr T.Tstar j _ _ ?_ h
    funext τ x
    change _ = (T.uSt τ x + ∑ i ∈ Finset.range (m + 1), (if T.tIn i ≤ τ then T.uL i τ x else 0)) c
    rw [PiLp.add_apply, BoussinesqBlowup.Evolution.Tower.tower_layers_reg_aux_sumApply]
    congr 1
    exact Finset.sum_congr rfl (fun i _ ↦ by split_ifs <;> simp)
  have hum : ∀ c : Fin 2, ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦
        (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) m τ x c) ∧ ∀ i ≤ j, ∀ (k : ℕ),
        ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) m s x c) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
    intro c
    refine designed_residual_rows_aux_ur_congr T.Tstar j _ _ ?_ (hu' m c)
    funext τ x
    change _ = (if T.tIn m ≤ τ then T.uL m τ x else 0) c
    split_ifs <;> simp
  have hΘ : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦
        Tower.thetaLt (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) m τ x) ∧
        ∀ i ≤ j, ∀ (k : ℕ),
        ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          Tower.thetaLt (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) m s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) :=
    designed_residual_rows_aux_ur_congr T.Tstar j _ _ (funext fun τ ↦ funext fun x ↦ rfl)
      (designed_residual_rows_aux_ur_sum T.Tstar j (Finset.range m) _ (fun i _ ↦ hθ' i))
  have hW : ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ x ↦
        Tower.omegaLt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) m τ x) ∧
        ∀ i ≤ j, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          Tower.omegaLt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) m
            s x) (Icc 0 τ₁)
          τ) ≤ ENNReal.ofReal (A i k) :=
    designed_residual_rows_aux_ur_congr T.Tstar j _ _ (funext fun τ ↦ funext fun x ↦ rfl)
      (designed_residual_rows_aux_ur_add T.Tstar j _ _ homst'
        (designed_residual_rows_aux_ur_sum T.Tstar j (Finset.range m) _ (fun i _ ↦ hω' i)))
  refine ⟨?_, ?_, ?_⟩
  · exact designed_residual_rows_aux_ur_congr T.Tstar j _ _ (funext fun τ ↦ funext fun x ↦ rfl)
      (designed_residual_rows_aux_ur_add T.Tstar j _ _
        (designed_residual_rows_aux_ur_add T.Tstar j _ _
          (designed_residual_rows_aux_ur_pdt T.Tstar j _ (hcut m).1)
          (designed_residual_rows_aux_ur_advect T.Tstar j _ _ hV (hθ' m)))
        (designed_residual_rows_aux_ur_advect T.Tstar j _ _ hum hΘ))
  · refine designed_residual_rows_aux_ur_congr T.Tstar j _ _ ?_
      (designed_residual_rows_aux_ur_add T.Tstar j _ _
        (designed_residual_rows_aux_ur_add T.Tstar j _ _
          (designed_residual_rows_aux_ur_add T.Tstar j _ _
            (designed_residual_rows_aux_ur_pdt T.Tstar j _ (hcut m).2.1)
            (designed_residual_rows_aux_ur_advect T.Tstar j _ _ hV (hω' m)))
          (designed_residual_rows_aux_ur_advect T.Tstar j _ _ hum hW))
        (designed_residual_rows_aux_ur_const_mul T.Tstar j (-κ) _
          (designed_residual_rows_aux_ur_pd T.Tstar j 0 _ (hθ' m))))
    funext τ x
    change _ = pdt _ τ x + _ + _ - κ * _
    ring
  · exact designed_residual_rows_aux_ur_congr T.Tstar j _ _ (funext fun τ ↦ funext fun x ↦ rfl)
      (designed_residual_rows_aux_ur_add T.Tstar j _ _
        (designed_residual_rows_aux_ur_pdt T.Tstar j _ homst)
        (designed_residual_rows_aux_ur_advect T.Tstar j _ _ hust' homst'))

/-- The ledger pieces vanish outside a fixed ball before `Tstar`. -/
private theorem designed_residual_rows_aux_vanishF (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∃ Rad : ℝ, 0 < Rad ∧ ∀ (m : ℕ), ∀ τ ∈ Ico 0 T.Tstar, ∀ x : R2, Rad < ‖x‖ →
      Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
        if T.tIn i ≤ τ then T.θL i τ y else 0) m τ x = 0 ∧
        Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.omL i τ y else 0) m τ x = 0 ∧
          Tower.fSteer T.uSt T.omSt τ x = 0 := by
  obtain ⟨ρ, hρ, hvan⟩ := designed_residual_rows_zero_aux_cut_vanish NStar Cg Kexp hNdom hNuni T hT
  obtain ⟨r, _, hst⟩ := designed_residual_rows_zero_aux_steer T
  refine ⟨max ρ r, lt_max_of_lt_left hρ, fun m τ hτ x hx ↦ ?_⟩
  have hU : IsOpen {y : R2 | max ρ r < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hθz : ∀ (i : ℕ), ∀ σ ∈ Ico 0 T.Tstar, ∀ y ∈ {y : R2 | max ρ r < ‖y‖},
      (if T.tIn i ≤ σ then T.θL i σ y else 0) = 0 :=
    fun i σ hσ y hy ↦ (hvan i σ hσ.2 y (lt_of_le_of_lt (le_max_left _ _) hy)).1
  have hωz : ∀ (i : ℕ), ∀ σ ∈ Ico 0 T.Tstar, ∀ y ∈ {y : R2 | max ρ r < ‖y‖},
      (if T.tIn i ≤ σ then T.omL i σ y else 0) = 0 :=
    fun i σ hσ y hy ↦ (hvan i σ hσ.2 y (lt_of_le_of_lt (le_max_left _ _) hy)).2
  have hstz : ∀ (σ : ℝ), ∀ y ∈ {y : R2 | max ρ r < ‖y‖}, T.omSt σ y = 0 :=
    fun σ y hy ↦ ((hst σ).1 y (lt_of_le_of_lt (le_max_right _ _) hy)).1
  have hpd : ∀ (g : R2 → ℝ), (∀ y ∈ {y : R2 | max ρ r < ‖y‖}, g y = 0) → ∀ c, pd c g x = 0 :=
    fun g hg c ↦ Layer.pd_eq_zero_of_eqOn_zero hU hg c x hx
  have hpdt : ∀ (G : ℝ → R2 → ℝ), (∀ σ ∈ Ico 0 T.Tstar, G σ x = 0) → pdt G τ x = 0 := by
    intro G hG
    unfold pdt
    rw [← iteratedDerivWithin_one]
    exact designed_residual_rows_aux_evz (fun σ ↦ G σ x) T.Tstar τ hτ hG 1
  have hadv : ∀ (u : R2 → R2) (g : R2 → ℝ), (∀ y ∈ {y : R2 | max ρ r < ‖y‖}, g y = 0) →
      advect u g x = 0 := by
    intro u g hg; simp only [advect, hpd g hg, mul_zero, add_zero]
  have hΘz : ∀ y ∈ {y : R2 | max ρ r < ‖y‖},
      Tower.thetaLt (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) m τ y = 0 :=
    fun y hy ↦ Finset.sum_eq_zero (fun i _ ↦ hθz i τ hτ y hy)
  have hWz : ∀ y ∈ {y : R2 | max ρ r < ‖y‖},
      Tower.omegaLt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) m τ y =
      0 := fun y hy ↦ by
    change T.omSt τ y + ∑ i ∈ Finset.range m, (if T.tIn i ≤ τ then T.omL i τ y else 0) = 0
    rw [hstz τ y hy, Finset.sum_eq_zero (fun i _ ↦ hωz i τ hτ y hy), add_zero]
  refine ⟨?_, ?_, ?_⟩
  · change pdt (fun τ y ↦ if T.tIn m ≤ τ then T.θL m τ y else 0) τ x +
        advect _ (fun y ↦ if T.tIn m ≤ τ then T.θL m τ y else 0) x +
      advect _ (Tower.thetaLt (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) m τ) x = 0
    rw [hpdt _ (fun σ hσ ↦ hθz m σ hσ x hx),
        hadv _ _ (fun y hy ↦ hθz m τ hτ y hy), hadv _ _ hΘz]; ring
  · change pdt (fun τ y ↦ if T.tIn m ≤ τ then T.omL m τ y else 0) τ x +
        advect _ (fun y ↦ if T.tIn m ≤ τ then T.omL m τ y else 0) x +
      advect _ (Tower.omegaLt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) m τ) x -
        κ * pd 0 (fun y ↦ if T.tIn m ≤ τ then T.θL m τ y else 0) x = 0
    rw [hpdt _ (fun σ hσ ↦ hωz m σ hσ x hx), hadv _ _ (fun y hy ↦ hωz m τ hτ y hy), hadv _ _ hWz,
      hpd _ (fun y hy ↦ hθz m τ hτ y hy)]; ring
  · change pdt T.omSt τ x + advect (T.uSt τ) (T.omSt τ) x = 0
    rw [hpdt _ (fun σ _ ↦ hstz σ x hx), hadv _ _ (hstz τ)]; ring

/-- The time derivatives of a field vanishing outside a ball vanish there and are compactly
supported. -/
private theorem designed_residual_rows_aux_dtj_vanish (F : ℝ → R2 → ℝ) (Tst Rad : ℝ)
    (hF : ∀ τ ∈ Ico 0 Tst, ∀ x : R2, Rad < ‖x‖ → F τ x = 0) (j : ℕ) (t : ℝ) (ht : t ∈ Ico 0 Tst) :
    (∀ x : R2, Rad < ‖x‖ → Designed.dtj j F t x = 0) ∧ HasCompactSupport (Designed.dtj j F t) := by
  have h : ∀ x : R2, Rad < ‖x‖ → Designed.dtj j F t x = 0 := fun x hx ↦
    designed_residual_rows_aux_evz (fun σ ↦ F σ x) Tst t ht (fun σ hσ ↦ hF σ hσ x hx) j
  refine ⟨h, HasCompactSupport.intro (isCompact_closedBall (0 : R2) Rad) (fun x hx ↦ h x ?_)⟩
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hx

/-- The time derivatives of the ledger pieces of a layer vanish before its entry. -/
private theorem designed_residual_rows_aux_dtj_unborn (T : TowerData κ Pr) (m : ℕ)
    (t : ℝ) (ht : 0 ≤ t)
    (hin : ¬ T.tIn m ≤ t) (j : ℕ) :
    Designed.dtj j (Tower.fTheta T.uSt (fun i τ y ↦
      if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
      if T.tIn i ≤ τ then T.θL i τ y else 0) m) t = (fun _ ↦ 0) ∧
    Designed.dtj j (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0)
      (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
        if T.tIn i ≤ τ then T.omL i τ y else 0) m) t = (fun _ ↦ 0) := by
  have hz := fun σ (hσ : σ ∈ Ico 0 (T.tIn m)) (x : R2) ↦
      designed_residual_rows_zero_aux_zero T m σ (not_le.mpr hσ.2) x
  have ht' : t ∈ Ico 0 (T.tIn m) := ⟨ht, not_le.mp hin⟩
  exact ⟨funext fun x ↦ designed_residual_rows_aux_evz _ (T.tIn m) t ht'
      (fun σ hσ ↦ (hz σ hσ x).1) j,
    funext fun x ↦ designed_residual_rows_aux_evz _ (T.tIn m) t ht' (fun σ hσ ↦ (hz σ hσ x).2) j⟩

/-- The `j`-th time derivatives of the designed residuals are the finite sums of those of the ledger
pieces. -/
theorem designed_residual_rows_aux_totalj (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (j : ℕ) (hR : TimeReg Cg T (j + 1))
    (t : ℝ) (ht : t ∈ Ico 0 T.Tstar) (K : ℕ) (hK2 : 2 ≤ K) (hK : t < T.t K) :
    (∀ x : R2, Designed.dtj j (Designed.fTheta T) t x = ∑ m ∈ Finset.range (K + 1),
      Designed.dtj j (Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0)
        (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) m) t x) ∧
    (∀ x : R2, Designed.dtj j (Designed.fOmega T) t x =
      (∑ m ∈ Finset.range (K + 1),
        Designed.dtj j (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
          if T.tIn i ≤ τ then T.uL i τ y else 0)
          (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.omL i τ y else 0) m) t x) +
        Designed.dtj j (Tower.fSteer T.uSt T.omSt) t x) := by
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  have hKT : T.t K ≤ T.Tstar := le_ciSup hbdd K
  have hnhd : Ici (0 : ℝ) ∩ Iio (T.t K) ∈ 𝓝[Ici (0 : ℝ)] t :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hK))
  have htot := fun σ (hσ : σ ∈ Ici (0 : ℝ) ∩ Iio (T.t K)) ↦
    designed_residual_rows_zero_aux_total NStar Cg hNuni T hT σ ⟨hσ.1,
      lt_of_lt_of_le hσ.2 hKT⟩ K hK2 hσ.2
  have hF := fun m ↦ designed_residual_rows_aux_ur_forces NStar Cg hNuni T hT j hR m
  have hcθ : ∀ (m : ℕ) (x : R2),
      ContDiffWithinAt ℝ ∞ (fun s ↦
        Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.θL i τ y else 0) m s x) (Ici 0) t := fun m x ↦ by
    obtain ⟨A, -, hA⟩ := (hF m).1
    exact designed_residual_rows_aux_ur_cdwa T.Tstar _ (fun τ₁ h0 h1 ↦ (hA τ₁ h0 h1).1) t ht x
  have hcω : ∀ (m : ℕ) (x : R2),
      ContDiffWithinAt ℝ ∞ (fun s ↦
        Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.omL i τ y else 0) m s x) (Ici 0) t := fun m x ↦ by
    obtain ⟨A, -, hA⟩ := (hF m).2.1
    exact designed_residual_rows_aux_ur_cdwa T.Tstar _ (fun τ₁ h0 h1 ↦ (hA τ₁ h0 h1).1) t ht x
  have hcst : ∀ x : R2, ContDiffWithinAt ℝ ∞ (fun s ↦ Tower.fSteer T.uSt T.omSt s x) (Ici 0) t :=
    fun x ↦ by
    obtain ⟨A, -, hA⟩ := (hF 0).2.2
    exact designed_residual_rows_aux_ur_cdwa T.Tstar _ (fun τ₁ h0 h1 ↦ (hA τ₁ h0 h1).1) t ht x
  have htmem : t ∈ Ici (0 : ℝ) ∩ Iio (T.t K) := ⟨ht.1, hK⟩
  have hU : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  constructor
  · intro x
    unfold Designed.dtj
    have hev : (fun τ ↦ Designed.fTheta T τ x) =ᶠ[𝓝[Ici (0 : ℝ)] t]
        (fun τ ↦ ∑ m ∈ Finset.range (K + 1),
          Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.θL i τ y else 0) m τ x) := by
      filter_upwards [hnhd] with σ hσ
      exact (htot σ hσ).1 x
    rw [hev.iteratedDerivWithin_eq ((htot t htmem).1 x),
      iteratedDerivWithin_fun_sum (s := Ici (0 : ℝ))
        (x := t) ht.1 hU (fun m _ ↦ (hcθ m x).of_le (by exact_mod_cast le_top))]
  · intro x
    unfold Designed.dtj
    have hev : (fun τ ↦ Designed.fOmega T τ x) =ᶠ[𝓝[Ici (0 : ℝ)] t]
        (fun τ ↦ (∑ m ∈ Finset.range (K + 1),
          Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
            if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.omL i τ y else 0) m τ x) + Tower.fSteer T.uSt T.omSt τ x) := by
      filter_upwards [hnhd] with σ hσ
      exact (htot σ hσ).2 x
    rw [hev.iteratedDerivWithin_eq ((htot t htmem).2 x),
      iteratedDerivWithin_fun_add (s := Ici (0 : ℝ)) (x := t) ht.1 hU
        ((ContDiffWithinAt.sum fun m _ ↦ hcω m x).of_le (by exact_mod_cast le_top))
          ((hcst x).of_le (by exact_mod_cast le_top)),
      iteratedDerivWithin_fun_sum (s := Ici (0 : ℝ))
        (x := t) ht.1 hU (fun m _ ↦ (hcω m x).of_le (by exact_mod_cast le_top))]

/-- After its entry a layer's ledger pieces are its recipe forces `FlayerTh` and `FlayerOm`. -/
theorem designed_residual_rows_aux_identJ (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (m : ℕ) (hm : 1 ≤ m) (k' : ℕ) (hk1 : 1 ≤ k')
    (hmk : m ≤ k' + 1)
    (R : RecipeKin κ (T.P m).M (T.bg m (T.t (k' + 1)))) (hKin : T.IsKinOn m (T.t (k' + 1)) R) :
    ∀ t : ℝ, T.tIn m ≤ t → t < T.t (k' + 1) → ∀ x : R2,
      Layer.FlayerTh Pr (T.P m) R (T.N (m - 1)) t x =
        Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.θL i τ y else 0) m t x ∧
      Layer.FlayerOm Pr (T.P m) R (T.N (m - 1)) t x =
        Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.omL i τ y else 0) m t x := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  obtain ⟨_, -, hlt, -⟩ := Tstar_le NStar Cg T hT
  obtain ⟨hD, hrun⟩ := hT.run k' hk1
  have hI : T.t (k' + 1) ∈ T.I (k' + 1) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨tv, hSO⟩ := hT.sizes (k' + 1) (by omega) (T.t (k' + 1)) hI m hm hmk R hKin
  have hsT : T.t (k' + 1) < T.Tstar := hlt (k' + 1)
  have hera_lt : T.tIn m < T.t (k' + 1) :=
    (hT.state (k' + 1) (by omega)).1.t_mono (show m - 1 ∈ {i | i ≤ k' + 1} by simp; omega)
      (show k' + 1 ∈ {i | i ≤ k' + 1} by simp) (by omega)
  have hreal : ∀ σ ∈ Icc (T.tIn m) (T.t (k' + 1)), ∀ y, _ := hrun.realised m hm hmk R hKin
  have htIn_nonneg : 0 ≤ T.tIn m := by
    have h0 : T.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
    change 0 ≤ T.t (m - 1); rw [← h0]; exact hmono (Nat.zero_le _)
  have htInle : ∀ i, i ≤ m → T.tIn i ≤ T.tIn m := fun i hi ↦ hmono (by omega)
  have hcut : ∀ i, 1 ≤ i → i ≤ m → _ := fun i hi him ↦
    bg_coeff_smooth_aux_layer_cut NStar Cg hNuni T hT i hi (k' + 1) (by omega) (by omega)
  obtain ⟨hbθ, hbω, _⟩ := bg_coeff_smooth_aux_base_jointSmooth NStar Cg T hT (T.t (k' + 1))
    (lt_of_le_of_lt htIn_nonneg hera_lt) hsT
  have hsT₂ : T.t (k' + 1) < (T.t (k' + 1) + T.Tstar) / 2 := by linarith
  obtain ⟨hdψ, hdeq⟩ := bg_coeff_smooth_aux_steer NStar Cg T hT ((T.t (k' + 1) + T.Tstar) / 2)
    (by linarith [lt_of_le_of_lt htIn_nonneg hera_lt]) (by linarith)
  have hdiff_θ : ∀ i, i ≤ m → ∀ y : R2, ∀ σ ∈ Icc (T.tIn m) (T.t (k' + 1)),
      DifferentiableWithinAt ℝ (fun s ↦ T.θL i s y) (Icc (T.tIn m) (T.t (k' + 1))) σ ∧
      DifferentiableWithinAt ℝ (fun s ↦ T.omL i s y) (Icc (T.tIn m) (T.t (k' + 1))) σ := by
    intro i him y σ hσ
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have hsub : Icc (T.tIn m) (T.t (k' + 1)) ⊆ Icc 0 (T.t (k' + 1)) :=
        Icc_subset_Icc htIn_nonneg le_rfl
      have h1 :=
        (hbθ.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦
            ⟨hsub hs, mem_univ y⟩)).differentiableOn
        (by simp) σ hσ
      have h2 :=
        (hbω.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦
            ⟨hsub hs, mem_univ y⟩)).differentiableOn
        (by simp) σ hσ
      exact ⟨h1, h2⟩
    · obtain ⟨hcθ, hcω, -⟩ := hcut i hpos him
      have hsub : Icc (T.tIn m) (T.t (k' + 1)) ⊆ Iic (T.t (k' + 1)) := fun s hs ↦ hs.2
      have hon : ∀ s ∈ Icc (T.tIn m) (T.t (k' + 1)), T.tIn i ≤ s :=
        fun s hs ↦ (htInle i him).trans hs.1
      have h1 : DifferentiableWithinAt ℝ (fun s ↦ T.θL i s y) (Icc (T.tIn m) (T.t (k' + 1))) σ :=
        ((hcθ.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦
          ⟨hsub hs, mem_univ y⟩)).differentiableOn
          (by simp) σ hσ).congr (fun s hs ↦ by
            simp [Function.comp_apply, hon s hs]) (by simp [Function.comp_apply, hon σ hσ])
      have h2 : DifferentiableWithinAt ℝ (fun s ↦ T.omL i s y) (Icc (T.tIn m) (T.t (k' + 1))) σ :=
        ((hcω.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦
          ⟨hsub hs, mem_univ y⟩)).differentiableOn
          (by simp) σ hσ).congr (fun s hs ↦ by
            simp [Function.comp_apply, hon s hs]) (by simp [Function.comp_apply, hon σ hσ])
      exact ⟨h1, h2⟩
  have hdiff_st : ∀ y : R2, ∀ σ ∈ Icc (T.tIn m) (T.t (k' + 1)),
      DifferentiableWithinAt ℝ (fun s ↦ T.omSt s y) (Icc (T.tIn m) (T.t (k' + 1))) σ := by
    intro y σ hσ
    have hsub : Icc (T.tIn m) (T.t (k' + 1)) ⊆ Icc 0 ((T.t (k' + 1) + T.Tstar) / 2) :=
      Icc_subset_Icc htIn_nonneg hsT₂.le
    have h1 : DifferentiableWithinAt ℝ (fun s ↦
        derivWithin T.ψ (Icc 0 ((T.t (k' + 1) + T.Tstar) / 2)) s * lap Pr.H y)
        (Icc (T.tIn m) (T.t (k' + 1))) σ :=
      (((hdψ.differentiableOn (by simp)) σ (hsub hσ)).mono hsub).mul_const _
    refine h1.congr (fun s hs ↦ ?_) ?_
    · change deriv T.ψ s * lap Pr.H y = _
      rw [hdeq s ⟨(hsub hs).1, lt_of_le_of_lt hs.2 hsT₂⟩]
    · change deriv T.ψ σ * lap Pr.H y = _
      rw [hdeq σ ⟨(hsub hσ).1, lt_of_le_of_lt hσ.2 hsT₂⟩]
  have hBTh : ∀ σ ∈ Icc (T.tIn m) (T.t (k' + 1)), ∀ y, (T.bg m (T.t (k' + 1))).Th σ y =
      ∑ i ∈ Finset.range m, T.θL i σ y := by
    intro σ hσ y; change T.Thlt m (min σ (T.t (k' + 1))) y = _; rw [min_eq_left hσ.2]; rfl
  have hBOm : ∀ σ ∈ Icc (T.tIn m) (T.t (k' + 1)), ∀ y, (T.bg m (T.t (k' + 1))).Om σ y =
      T.omSt σ y + ∑ i ∈ Finset.range m, T.omL i σ y := by
    intro σ hσ y; change T.Omlt m (min σ (T.t (k' + 1))) y = _; rw [min_eq_left hσ.2]; rfl
  have hBU : ∀ σ ∈ Icc (T.tIn m) (T.t (k' + 1)), ∀ y, (T.bg m (T.t (k' + 1))).U σ y =
      T.uSt σ y + ∑ i ∈ Finset.range m, T.uL i σ y := by
    intro σ hσ y; change T.Ult m (min σ (T.t (k' + 1))) y = _; rw [min_eq_left hσ.2]; rfl
  have hdBTh : ∀ y : R2, ∀ σ ∈ Icc (T.tIn m) (T.t (k' + 1)),
      DifferentiableWithinAt ℝ (fun s ↦ (T.bg m (T.t (k' + 1))).Th s y)
        (Icc (T.tIn m) (T.t (k' + 1))) σ := by
    intro y σ hσ
    have h := DifferentiableWithinAt.fun_sum (u := Finset.range m) (A := fun i s ↦ T.θL i s y)
      (fun i hi ↦ (hdiff_θ i (Finset.mem_range.mp hi).le y σ hσ).1)
    exact h.congr (fun s hs ↦ hBTh s hs y) (hBTh σ hσ y)
  have hdBOm : ∀ y : R2, ∀ σ ∈ Icc (T.tIn m) (T.t (k' + 1)),
      DifferentiableWithinAt ℝ (fun s ↦ (T.bg m (T.t (k' + 1))).Om s y)
        (Icc (T.tIn m) (T.t (k' + 1))) σ := by
    intro y σ hσ
    have h := (hdiff_st y σ hσ).add (DifferentiableWithinAt.fun_sum (u := Finset.range m)
        (A := fun i s ↦ T.omL i s y)
      (fun i hi ↦ (hdiff_θ i (Finset.mem_range.mp hi).le y σ hσ).2))
    exact h.congr (fun s hs ↦ hBOm s hs y) (hBOm σ hσ y)
  have hsolves := hSO.solves
    (fun σ y ↦ derivWithin (fun s ↦ (T.bg m (T.t (k' + 1))).Th s y)
      (Icc (T.tIn m) (T.t (k' + 1))) σ +
      advect ((T.bg m (T.t (k' + 1))).U σ) ((T.bg m (T.t (k' + 1))).Th σ) y)
    (fun σ y ↦ derivWithin (fun s ↦ (T.bg m (T.t (k' + 1))).Om s y)
      (Icc (T.tIn m) (T.t (k' + 1))) σ -
      κ * pd 0 ((T.bg m (T.t (k' + 1))).Th σ) y +
        advect ((T.bg m (T.t (k' + 1))).U σ) ((T.bg m (T.t (k' + 1))).Om σ) y)
    (by
      intro σ hσ y
      refine ⟨(hdBTh y σ hσ).hasDerivWithinAt.congr_deriv (by ring),
          (hdBOm y σ hσ).hasDerivWithinAt.congr_deriv (by ring)⟩)
  have hU_era : UniqueDiffOn ℝ (Icc (T.tIn m) (T.t (k' + 1))) := uniqueDiffOn_Icc hera_lt
  intro t hin hts
  have htE : t ∈ Icc (T.tIn m) (T.t (k' + 1)) := ⟨hin, hts.le⟩
  have ht0 : 0 ≤ t := htIn_nonneg.trans hin
  obtain ⟨hcθm, hcωm, _⟩ := hcut m hm le_rfl
  have hdL : ∀ y : R2, ∀ σ ∈ Icc (T.tIn m) (T.t (k' + 1)),
      DifferentiableWithinAt ℝ (fun s ↦ thetaLayer Pr (T.P m) R (T.N (m - 1)) s y)
        (Icc (T.tIn m) (T.t (k' + 1))) σ ∧
      DifferentiableWithinAt ℝ (fun s ↦ omegaLayer Pr (T.P m) R (T.N (m - 1)) s y)
        (Icc (T.tIn m) (T.t (k' + 1))) σ := by
    intro y σ hσ
    obtain ⟨h1, h2⟩ := hdiff_θ m le_rfl y σ hσ
    exact ⟨h1.congr (fun s hs ↦ ((hreal s hs y).1).symm) ((hreal σ hσ y).1).symm,
      h2.congr (fun s hs ↦ ((hreal s hs y).2.1).symm) ((hreal σ hσ y).2.1).symm⟩
  have hsl : ∀ (G : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn m ≤ z.1 then G z.1 z.2 else 0)
      (Iic (T.t (k' + 1)) ×ˢ univ) → ContDiff ℝ ∞ (G t) := by
    intro G hGc
    have h := hGc.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦
        ⟨(hts.le : t ∈ Iic (T.t (k' + 1))), mem_univ y⟩)
    convert h using 1
    funext y; simp [hin]
  have hθms : ContDiff ℝ ∞ (T.θL m t) := hsl (T.θL m) hcθm
  have hωms : ContDiff ℝ ∞ (T.omL m t) := hsl (T.omL m) hcωm
  have hθL_t : thetaLayer Pr (T.P m) R (T.N (m - 1)) t = T.θL m t :=
    funext fun y ↦ ((hreal t htE y).1).symm
  have hωL_t : omegaLayer Pr (T.P m) R (T.N (m - 1)) t = T.omL m t :=
    funext fun y ↦ ((hreal t htE y).2.1).symm
  have huL_t : uLayer Pr (T.P m) R (T.N (m - 1)) t = T.uL m t :=
    funext fun y ↦ ((hreal t htE y).2.2).symm
  have hθis : ∀ i, i < m → ContDiff ℝ ∞ (T.θL i t) ∧ ContDiff ℝ ∞ (T.omL i t) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have hmem : t ∈ Icc 0 (T.t (k' + 1)) := ⟨ht0, hts.le⟩
      exact ⟨hbθ.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦ ⟨hmem, mem_univ y⟩),
        hbω.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦ ⟨hmem, mem_univ y⟩)⟩
    · obtain ⟨hcθ, hcω, -⟩ := hcut i hpos hi.le
      have hin_i : T.tIn i ≤ t := (htInle i hi.le).trans hin
      have hsl' : ∀ (G : ℝ → R2 → ℝ),
          ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn i ≤ z.1 then G z.1 z.2 else 0)
          (Iic (T.t (k' + 1)) ×ˢ univ) → ContDiff ℝ ∞ (G t) := by
        intro G hGc
        have h := hGc.comp_contDiff (contDiff_const.prodMk contDiff_id)
          (fun y ↦ ⟨(hts.le : t ∈ Iic (T.t (k' + 1))), mem_univ y⟩)
        convert h using 1
        funext y; simp [hin_i]
      exact ⟨hsl' (T.θL i) hcθ, hsl' (T.omL i) hcω⟩
  have hThf : (T.bg m (T.t (k' + 1))).Th t = fun y ↦ ∑ i ∈ Finset.range m, T.θL i t y :=
    funext (hBTh t htE)
  have hOmf : (T.bg m (T.t (k' + 1))).Om t = fun y ↦ T.omSt t y + ∑ i ∈ Finset.range m,
      T.omL i t y := funext (hBOm t htE)
  have hThs : ContDiff ℝ ∞ ((T.bg m (T.t (k' + 1))).Th t) := by
    rw [hThf]; exact ContDiff.sum (fun i hi ↦ (hθis i (Finset.mem_range.mp hi)).1)
  obtain ⟨rst, -, hsteer⟩ := designed_residual_rows_zero_aux_steer T
  obtain ⟨-, -, -, hωst_s, -, -⟩ := hsteer t
  have hOms : ContDiff ℝ ∞ ((T.bg m (T.t (k' + 1))).Om t) := by
    rw [hOmf]; exact hωst_s.add (ContDiff.sum (fun i hi ↦ (hθis i (Finset.mem_range.mp hi)).2))
  have hΘc_t : (fun y ↦ if T.tIn m ≤ t then T.θL m t y else 0) = T.θL m t := by funext y; simp [hin]
  have hWc_t : (fun y ↦ if T.tIn m ≤ t then T.omL m t y else 0) = T.omL m t := by
    funext y; simp [hin]
  have hThlt : Tower.thetaLt (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) m t =
      (T.bg m (T.t (k' + 1))).Th t := by
    funext y; rw [hThf]
    change ∑ i ∈ Finset.range m, (if T.tIn i ≤ t then T.θL i t y else 0) =
        ∑ i ∈ Finset.range m, T.θL i t y
    exact Finset.sum_congr rfl (fun i hi ↦ by
      rw [ite_eq_left ((htInle i (Finset.mem_range.mp hi).le).trans hin)])
  have hOmlt : Tower.omegaLt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) m t =
      (T.bg m (T.t (k' + 1))).Om t := by
    funext y; rw [hOmf]
    change T.omSt t y + ∑ i ∈ Finset.range m, (if T.tIn i ≤ t then T.omL i t y else 0) =
      T.omSt t y + ∑ i ∈ Finset.range m, T.omL i t y
    congr 1
    exact Finset.sum_congr rfl (fun i hi ↦ by
      rw [ite_eq_left ((htInle i (Finset.mem_range.mp hi).le).trans hin)])
  have hvel : ∀ x : R2, Tower.velLt T.uSt (fun i τ y ↦
      if T.tIn i ≤ τ then T.uL i τ y else 0) (m + 1) t x =
      (T.bg m (T.t (k' + 1))).U t x + uLayer Pr (T.P m) R (T.N (m - 1)) t x := by
    intro x
    change T.uSt t x + ∑ i ∈ Finset.range (m + 1), (if T.tIn i ≤ t then T.uL i t x else 0) = _
    rw [hBU t htE x, huL_t, Finset.sum_range_succ, ite_eq_left hin, ← add_assoc]
    congr 2
    exact Finset.sum_congr rfl (fun i hi ↦ by
      rw [ite_eq_left ((htInle i (Finset.mem_range.mp hi).le).trans hin)])
  have hderθ : ∀ x : R2, derivWithin (fun s ↦ thetaLayer Pr (T.P m) R (T.N (m - 1)) s x)
      (Icc (T.tIn m) (T.t (k' + 1))) t =
      pdt (fun τ y ↦ if T.tIn m ≤ τ then T.θL m τ y else 0) t x := by
    intro x
    have hg : ContDiffOn ℝ ∞ (fun s ↦ if T.tIn m ≤ s then T.θL m s x else 0) (Iic (T.t (k' + 1))) :=
      hcθm.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ x⟩)
    unfold pdt
    rw [derivWithin_congr (f := fun s ↦ if T.tIn m ≤ s then T.θL m s x else 0)
      (fun s hs ↦ by simp only [ite_eq_left hs.1]; exact ((hreal s hs x).1).symm)
      (by simp only [ite_eq_left hin]; exact ((hreal t htE x).1).symm),
      designed_residual_rows_zero_aux_dw_eq _ _ hg t hts _ (hU_era t htE),
        designed_residual_rows_zero_aux_dw_eq _ _ hg t hts _ (uniqueDiffOn_Ici 0 t ht0)]
  have hderω : ∀ x : R2, derivWithin (fun s ↦ omegaLayer Pr (T.P m) R (T.N (m - 1)) s x)
      (Icc (T.tIn m) (T.t (k' + 1))) t =
      pdt (fun τ y ↦ if T.tIn m ≤ τ then T.omL m τ y else 0) t x := by
    intro x
    have hg : ContDiffOn ℝ ∞ (fun s ↦ if T.tIn m ≤ s then T.omL m s x else 0)
        (Iic (T.t (k' + 1))) :=
      hcωm.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ x⟩)
    unfold pdt
    rw [derivWithin_congr (f := fun s ↦ if T.tIn m ≤ s then T.omL m s x else 0)
      (fun s hs ↦ by simp only [ite_eq_left hs.1]; exact ((hreal s hs x).2.1).symm)
      (by simp only [ite_eq_left hin]; exact ((hreal t htE x).2.1).symm),
      designed_residual_rows_zero_aux_dw_eq _ _ hg t hts _ (hU_era t htE),
        designed_residual_rows_zero_aux_dw_eq _ _ hg t hts _ (uniqueDiffOn_Ici 0 t ht0)]
  intro x
  refine ⟨?_, ?_⟩
  · obtain ⟨hsum, -⟩ := hsolves t htE x
    have h2 : HasDerivWithinAt (fun s ↦
        (T.bg m (T.t (k' + 1))).Th s x + thetaLayer Pr (T.P m) R (T.N (m - 1)) s x)
        (derivWithin (fun s ↦ (T.bg m (T.t (k' + 1))).Th s x) (Icc (T.tIn m) (T.t (k' + 1))) t +
          derivWithin (fun s ↦ thetaLayer Pr (T.P m) R (T.N (m - 1)) s x)
            (Icc (T.tIn m) (T.t (k' + 1))) t)
        (Icc (T.tIn m) (T.t (k' + 1))) t :=
      (hdBTh x t htE).hasDerivWithinAt.add (hdL x t htE).1.hasDerivWithinAt
    have heq := (hU_era t htE).eq_deriv _ hsum h2
    have hexp := designed_residual_rows_zero_aux_advect_add ((T.bg m (T.t (k' + 1))).U t)
        (uLayer Pr (T.P m) R (T.N (m - 1)) t)
      ((T.bg m (T.t (k' + 1))).Th t) (thetaLayer Pr (T.P m) R (T.N (m - 1)) t) x
      (hThs.differentiable (by simp) x) (by rw [hθL_t]; exact (hθms.differentiable (by simp) x))
    rw [hexp, hderθ x] at heq
    change Layer.FlayerTh Pr (T.P m) R (T.N (m - 1)) t x =
      pdt (fun τ y ↦ if T.tIn m ≤ τ then T.θL m τ y else 0) t x +
      advect (Tower.velLt T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (m + 1) t)
        (fun y ↦ if T.tIn m ≤ t then T.θL m t y else 0) x +
      advect (fun y ↦ if T.tIn m ≤ t then T.uL m t y else 0)
        (Tower.thetaLt (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) m t) x
    rw [hΘc_t, hThlt]
    simp only [advect, hvel x, PiLp.add_apply, ite_eq_left hin, huL_t, hθL_t] at heq ⊢
    linarith
  · obtain ⟨-, hsum⟩ := hsolves t htE x
    have h2 : HasDerivWithinAt (fun s ↦
        (T.bg m (T.t (k' + 1))).Om s x + omegaLayer Pr (T.P m) R (T.N (m - 1)) s x)
        (derivWithin (fun s ↦ (T.bg m (T.t (k' + 1))).Om s x) (Icc (T.tIn m) (T.t (k' + 1))) t +
          derivWithin (fun s ↦ omegaLayer Pr (T.P m) R (T.N (m - 1)) s x)
            (Icc (T.tIn m) (T.t (k' + 1))) t)
        (Icc (T.tIn m) (T.t (k' + 1))) t :=
      (hdBOm x t htE).hasDerivWithinAt.add (hdL x t htE).2.hasDerivWithinAt
    have heq := (hU_era t htE).eq_deriv _ hsum h2
    have hexp := designed_residual_rows_zero_aux_advect_add ((T.bg m (T.t (k' + 1))).U t)
        (uLayer Pr (T.P m) R (T.N (m - 1)) t)
      ((T.bg m (T.t (k' + 1))).Om t) (omegaLayer Pr (T.P m) R (T.N (m - 1)) t) x
      (hOms.differentiable (by simp) x) (by rw [hωL_t]; exact (hωms.differentiable (by simp) x))
    have hpd_add : pd 0 (fun y ↦
        (T.bg m (T.t (k' + 1))).Th t y + thetaLayer Pr (T.P m) R (T.N (m - 1)) t y) x =
        pd 0 ((T.bg m (T.t (k' + 1))).Th t) x +
          pd 0 (thetaLayer Pr (T.P m) R (T.N (m - 1)) t) x := by
      change fderiv ℝ (fun y ↦ (T.bg m (T.t (k' + 1))).Th t y +
          thetaLayer Pr (T.P m) R (T.N (m - 1)) t y) x (e 0) =
        fderiv ℝ ((T.bg m (T.t (k' + 1))).Th t) x (e 0) +
          fderiv ℝ (thetaLayer Pr (T.P m) R (T.N (m - 1)) t) x (e 0)
      rw [fderiv_fun_add (hThs.differentiable (by simp) x)
          (by rw [hθL_t]; exact (hθms.differentiable (by simp) x))]
      rfl
    rw [hexp, hpd_add, hderω x] at heq
    change Layer.FlayerOm Pr (T.P m) R (T.N (m - 1)) t x =
      pdt (fun τ y ↦ if T.tIn m ≤ τ then T.omL m τ y else 0) t x +
      advect (Tower.velLt T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (m + 1) t)
        (fun y ↦ if T.tIn m ≤ t then T.omL m t y else 0) x +
      advect (fun y ↦ if T.tIn m ≤ t then T.uL m t y else 0)
        (Tower.omegaLt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.omL i τ y else 0) m t) x -
      κ * pd 0 (fun y ↦ if T.tIn m ≤ t then T.θL m t y else 0) x
    rw [hWc_t, hOmlt, hΘc_t]
    simp only [advect, hvel x, PiLp.add_apply, ite_eq_left hin, huL_t, hωL_t, hθL_t] at heq ⊢
    linarith

/-- The burn in facts of a built layer: its ramp propagator is at most `e^3` and
`N (m - 1)⁻¹ ≤ 2 / σ`. -/
private theorem designed_residual_rows_aux_burnin (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (m : ℕ) (hm : 1 ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (hmk : m ≤ k)
    (t' : ℝ) (ht' : T.tIn m ≤ t') (R : RecipeKin κ (T.P m).M (T.bg m t'))
    (hKin : T.IsKinOn m t' R) :
    (∀ t ∈ Icc (T.bg m t').tIn (T.bg m t').τ, t ≤ (T.bg m t').tIn + (T.N (m - 1))⁻¹ →
      ‖R.Rhat t (T.bg m t').tIn‖ ≤ Real.exp 3) ∧
    (T.N (m - 1))⁻¹ ≤ 2 / (T.bg m t').sigma κ := by
  obtain ⟨tv, -, -, hburn, -⟩ := (hT.state k hk).2.birth m hm hmk
  constructor
  · intro t ht hle
    have h0 : T.tIn m ∈ Icc (T.tIn m) t' := ⟨le_rfl, ht'⟩
    have hR := hKin.Rhat_eq (T.tIn m) h0 t ht
    change ‖R.Rhat t (T.tIn m)‖ ≤ _
    rw [hR]
    exact hburn t ⟨ht.1, hle⟩
  · obtain ⟨Cε, habs, hjets⟩ := hT.jets
    obtain ⟨-, -, hlt, -⟩ := Tstar_le NStar Cg T hT
    obtain ⟨-, -, h⟩ := chain_pde_layer_burnin Cg Cε Kexp T k (hT.state k hk) hT.base
      (fun i hi _ ↦ (hNdom _ (T.P i).β_pos).trans (hT.thresholds i hi))
      (fun i hi _ ↦ (node_vorticity_lower_aux_gauge NStar Cg T hT i hi).2.1)
      (fun i _ s hs ↦ hjets i s hs.1 (lt_of_le_of_lt hs.2 (hlt k))) (habs k hk) m hm hmk t' ht'
    exact h

/-- The tail estimate: there are `K` and a layer `m₂` such that for every later layer and every
order with `j + k + 1 ≤ m0`, the `C^k` norms of the `j`-th time derivatives of its ledger pieces are
at most `K^(j + 1) N_m^(-1/8)`. -/
theorem designed_residual_rows_aux_smallj (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → NthrReg Pr Cg β ≤ NStar β)
    (hNforce : ∀ β : ℝ, 0 < β → Layer.NthrForce Pr β (Cg β) ≤ NStar β)
    (hNtail : ∀ β : ℝ, 0 < β → NthrTail Pr Cg β ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (j : ℕ) (hRj : TimeReg Cg T j)
    (hR : TimeReg Cg T (j + 1)) :
    ∃ KK : ℝ, 0 ≤ KK ∧ ∃ m₂ : ℕ, ∀ (m : ℕ), 1 ≤ m → m₂ ≤ m → ∀ (k : ℕ), j + k + 1 ≤ (T.P m).m0 →
    ∀ t ∈ Ico 0 T.Tstar, T.tIn m ≤ t →
      Analysis.cnorm k (Designed.dtj j
        (Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.θL i τ y else 0) m) t) ≤
        ENNReal.ofReal (KK ^ (j + 1) * T.N m ^ (-(1 / 8 : ℝ))) ∧
      Analysis.cnorm k (Designed.dtj j
        (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
          if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.omL i τ y else 0) m) t) ≤
        ENNReal.ofReal (KK ^ (j + 1) * T.N m ^ (-(1 / 8 : ℝ))) := by
  have hP := Lit.potential_theory_R2
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  obtain ⟨hbdd, -, _, -⟩ := Tstar_le NStar Cg T hT
  obtain ⟨Ψ, hΨ⟩ := designed_residual_rows_aux_ctrl T (j + 1) hRj.control
  have hΨ1 : ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.Tstar, |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ max Ψ 1 :=
    fun j' hj' t ht ↦ (hΨ j' hj' t ht).trans (le_max_left _ _)
  obtain ⟨Kls, hKls1, hls⟩ := hRj.layers_struct
  obtain ⟨K', hK'⟩ := timeReg_bgTimeData NStar Cg hNuni hNreg T hT j (max Ψ 1)
      (le_max_right _ _) hΨ1
  obtain ⟨Rad, _, hvanF⟩ := designed_residual_rows_aux_vanishF NStar Cg Kexp hNdom hNuni T hT
  have hKK1 : 1 ≤ max Kls K' := hKls1.trans (le_max_left _ _)
  obtain ⟨m₂, hm₂⟩ := junkRatio_eventually NStar Cg hNreg T hT j
  refine ⟨max Kls K', by linarith, m₂, fun m hm hmm₂ k hk t ht hin ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.t k₀ := by
    have h := ht.2; unfold TowerData.Tstar at h; exact (lt_ciSup_iff hbdd).1 h
  obtain ⟨k', hk'⟩ : ∃ k', k' = max k₀ m + 1 := ⟨_, rfl⟩
  have hk1 : 1 ≤ k' := by omega
  have hmk : m ≤ k' + 1 := by omega
  have hts : t < T.t (k' + 1) := lt_of_lt_of_le hk₀ (hmono (by omega))
  have hI : T.t (k' + 1) ∈ T.I (k' + 1) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R, hKin, hAmp, K₄, hS4, hG, hGlob⟩, -⟩ :=
    hT.older (k' + 1) (by omega) (T.t (k' + 1)) hI m hm hmk
  obtain ⟨K₄, -, -, -, -, hS4, hG, hGlob, hNK⟩ :=
    kinConst_raise (T.P m) R K₄ (T.N (m - 1)) (Cg (T.P m).β) hS4 hG hGlob
  have hident := designed_residual_rows_aux_identJ NStar Cg hNuni T hT m hm k' hk1 hmk R hKin
  obtain ⟨L, hrate, hLle, hBg⟩ := hK' m hm Kls hKls1 (fun l hl _ ↦ by grind)
  have hBTD := hBg (k' + 1) hmk (T.t (k' + 1)) hI R K₄ hKin hS4 hG hGlob hNK
  obtain ⟨hb1, hb2⟩ := designed_residual_rows_aux_burnin NStar Cg Kexp hNdom T hT m hm (k' + 1)
      (by omega) hmk (T.t (k' + 1))
    (hin.trans hts.le) R hKin
  have hm0 : m ≠ 0 := by omega
  have hN : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right hm0]
  have hthrF : Layer.NthrForce Pr (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := by
    rw [← hN]; exact (hNforce _ (T.P m).β_pos).trans (hT.thresholds m hm)
  have hjm0 : j ≤ (T.P m).m0 := by omega
  have hNL : T.N (m - 1) ≤ L := by
    refine hG.Nprev.2.trans (le_trans ?_ hrate)
    unfold rate TowerData.gaugeJ LayerParams.gauge
    rw [hN]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hforce := Layer.nthrForce_spec Pr (T.P m).β (Cg (T.P m).β) (T.P m) rfl hthrF R
      K₄ (T.N (m - 1))
      hG hS4 hGlob hAmp hP
    hb1 hb2 j L hBTD hNL j le_rfl hjm0 t ⟨hin, hts.le⟩
  have hNpos : 0 < (T.P m).N := Real.exp_pos _
  have hlog1 : 1 ≤ Real.log (T.P m).N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hNm0 : 0 ≤ T.N (m - 1) := le_trans zero_le_one hG.Nprev.1
  have hX0 : 0 ≤ Layer.Kreg j (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg j (T.P m).β *
      T.N (m - 1) ^ 3 := by
    rw [hN]; unfold Layer.Kreg; exact mul_nonneg
        (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)) (pow_nonneg hNm0 3)
  have hL0 : 0 ≤ L := by linarith
  have hLle' : L ≤ max Kls K' *
      (Layer.Kreg j (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg j (T.P m).β * T.N (m - 1) ^ 3) := by
    have hJ1 : JunkRatio Cg T j m ≤ 1 := hm₂ m hmm₂
    have h2 : (1 + JunkRatio Cg T j m) *
        (Layer.Kreg j (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg j (T.P m).β * T.N (m - 1) ^ 3) ≤
        2 * (Layer.Kreg j (T.P m).β * Real.log (T.N m) ^
          EregS7 Pr Cg j (T.P m).β * T.N (m - 1) ^ 3) :=
      mul_le_mul_of_nonneg_right (by linarith) hX0
    have h3 : 1 / 2 * max Kls K' *
        ((1 + JunkRatio Cg T j m) *
          (Layer.Kreg j (T.P m).β * Real.log (T.N m) ^
            EregS7 Pr Cg j (T.P m).β * T.N (m - 1) ^ 3)) ≤
        1 / 2 * max Kls K' * (2 *
          (Layer.Kreg j (T.P m).β * Real.log (T.N m) ^
            EregS7 Pr Cg j (T.P m).β * T.N (m - 1) ^ 3)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hthrT : NthrTail Pr Cg (T.P m).β ≤ (T.P m).N := by
    rw [← hN]; exact (hNtail _ (T.P m).β_pos).trans (hT.thresholds m hm)
  have hNpg : T.N (m - 1) ≤ Real.log (T.P m).N ^ Cg (T.P m).β := hG.Nprev.2
  have htail := nthrTail_spec Pr Cg (T.P m).β (T.P m).N (T.P m).β_pos hthrT (T.N (m - 1))
      hG.Nprev.1 hNpg j hjm0
  have hM : ((T.P m).M : ℝ) = ((Tower.Jβ (T.P m).β : ℕ) : ℝ) := rfl
  have hY0 : 0 ≤ (((T.P m).M : ℝ) + 2) * (T.P m).N ^ (-(1 / 4 : ℝ)) := by positivity
  have hcur : L ^ (j + 1) * ((((T.P m).M : ℝ) + 2) * (T.P m).N ^ (-(1 / 4 : ℝ))) ≤
      (max Kls K') ^ (j + 1) * T.N m ^ (-(1 / 8 : ℝ)) := by
    have h1 : L ^ (j + 1) ≤ (max Kls K') ^ (j + 1) *
        (Layer.Kreg j (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg j (T.P m).β * T.N (m - 1) ^ 3) ^
        (j + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hL0 hLle' (j + 1)
    calc L ^ (j + 1) * ((((T.P m).M : ℝ) + 2) * (T.P m).N ^ (-(1 / 4 : ℝ)))
        ≤ ((max Kls K') ^ (j + 1) *
          (Layer.Kreg j (T.P m).β * Real.log (T.N m) ^
            EregS7 Pr Cg j (T.P m).β * T.N (m - 1) ^ 3) ^ (j + 1)) *
            ((((T.P m).M : ℝ) + 2) * (T.P m).N ^ (-(1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_right h1 hY0
      _ = (max Kls K') ^ (j + 1) *
          ((Layer.Kreg j (T.P m).β * Real.log (T.P m).N ^
            EregS7 Pr Cg j (T.P m).β * T.N (m - 1) ^ 3) ^
            (j + 1) *
            ((((Tower.Jβ (T.P m).β : ℕ) : ℝ) + 2) *
              (T.P m).N ^ (-(1 / 4 : ℝ)))) := by rw [hM, hN]; ring
      _ ≤ (max Kls K') ^ (j + 1) * (T.P m).N ^ (-(1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left htail (pow_nonneg (by linarith) (j + 1))
      _ = (max Kls K') ^ (j + 1) * T.N m ^ (-(1 / 8 : ℝ)) := by rw [hN]
  have hbound :
      ENNReal.ofReal (L ^ (j + 1) * ((((T.P m).M : ℝ) + 2) * (T.P m).N ^ (-(1 / 4 : ℝ)))) ≤
      ENNReal.ofReal ((max Kls K') ^ (j + 1) * T.N m ^ (-(1 / 8 : ℝ))) :=
        ENNReal.ofReal_le_ofReal hcur
  have hc0 : 0 ≤ (max Kls K') ^ (j + 1) * T.N m ^ (-(1 / 8 : ℝ)) := by
    rw [hN]; exact mul_nonneg (pow_nonneg (by linarith) (j + 1)) (Real.rpow_nonneg hNpos.le _)
  obtain ⟨⟨Aθ, -, hAθ⟩, ⟨Aω, -, hAω⟩, -⟩ :=
    designed_residual_rows_aux_ur_forces NStar Cg hNuni T hT j hR m
  by_cases hflat : T.tIn m = t ∧ 0 < t
  · obtain ⟨heq, hpos⟩ := hflat
    have hz : ∀ (F : ℝ → R2 → ℝ), (∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.Tstar → Layer.EnvSmooth (Icc 0 τ₁) F) →
        (∀ s ∈ Ico 0 t, ∀ x : R2, F s x = 0) → Designed.dtj j F t = fun _ ↦ 0 := by
      intro F hs hz0
      have h2 : t < (t + T.Tstar) / 2 := by linarith [ht.2]
      have hF := hs ((t + T.Tstar) / 2) (by linarith [ht.1, ht.2]) (by linarith [ht.2])
      funext x
      change iteratedDerivWithin j (fun τ ↦ F τ x) (Ici 0) t = 0
      rw [← Analysis.iteratedDerivWithin_Icc_eq_Ici (fun τ ↦ F τ x) _ t h2 j]
      exact designed_residual_rows_aux_flat (fun τ ↦ F τ x) t _ hpos h2
          (timeRows_mul_fun_aux_tslice (by linarith [ht.1, ht.2]) F hF x)
        (fun s hs ↦ hz0 s hs x) j
    have hz0 := fun s (hs : s ∈ Ico 0 t) (x : R2) ↦
        designed_residual_rows_zero_aux_zero T m s (by rw [heq]; exact not_le.mpr hs.2) x
    rw [hz _ (fun τ₁ h0 h1 ↦ (hAθ τ₁ h0 h1).1) (fun s hs x ↦ (hz0 s hs x).1),
      hz _ (fun τ₁ h0 h1 ↦ (hAω τ₁ h0 h1).1) (fun s hs x ↦ (hz0 s hs x).2)]
    exact ⟨(designed_residual_rows_zero_aux_cnorm_zero k).trans (ENNReal.ofReal_le_ofReal hc0),
      (designed_residual_rows_zero_aux_cnorm_zero k).trans (ENNReal.ofReal_le_ofReal hc0)⟩
  have hset : ∀ᶠ s in 𝓝 t, s ∈ Icc (T.tIn m) (T.t (k' + 1)) ↔ s ∈ Ici (0 : ℝ) := by
    have htIn0 : 0 ≤ T.tIn m := by
      have h0 : T.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
      change 0 ≤ T.t (m - 1); rw [← h0]; exact hmono (Nat.zero_le _)
    rcases eq_or_lt_of_le hin with heq | hlt'
    · have ht0 : t = 0 := by grind
      filter_upwards [Iio_mem_nhds hts] with s hs
      rw [heq, ht0]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hs.le⟩⟩
    · filter_upwards [Ioo_mem_nhds hlt' hts] with s hs
      exact ⟨fun _ ↦ (htIn0.trans hs.1.le : (0 : ℝ) ≤ s), fun _ ↦ ⟨hs.1.le, hs.2.le⟩⟩
  have hera_nhd : Icc (T.tIn m) (T.t (k' + 1)) ∩ Iio (T.t (k' + 1)) ∈
      𝓝[Icc (T.tIn m) (T.t (k' + 1))] t :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hts))
  have hconv : ∀ (F : ℝ → R2 → ℝ) (G : ℝ → R2 → ℝ),
      (∀ s, T.tIn m ≤ s → s < T.t (k' + 1) → ∀ x, G s x = F s x) →
      Designed.dtj j F t = fun x ↦
        iteratedDerivWithin j (fun s ↦ G s x) (Icc (T.tIn m) (T.t (k' + 1))) t := by
    intro F G hGF
    funext x
    change iteratedDerivWithin j (fun τ ↦ F τ x) (Ici 0) t = _
    have e1 : iteratedDerivWithin j (fun τ ↦ F τ x) (Ici 0) t =
        iteratedDerivWithin j (fun τ ↦ F τ x) (Icc (T.tIn m) (T.t (k' + 1))) t := by
      unfold iteratedDerivWithin
      rw [iteratedFDerivWithin_congr_set]
      filter_upwards [hset] with s hs
      exact propext hs.symm
    rw [e1]
    apply Filter.EventuallyEq.iteratedDerivWithin_eq
    · filter_upwards [hera_nhd] with s hs
      exact (hGF s hs.1.1 hs.2 x).symm
    · exact (hGF t hin hts x).symm
  have eθ := hconv _ _ (fun s h1 h2 x ↦ (hident s h1 h2 x).1)
  have eω := hconv _ _ (fun s h1 h2 x ↦ (hident s h1 h2 x).2)
  constructor
  · rw [eθ]
    calc Analysis.cnorm k (fun x ↦
        iteratedDerivWithin j (fun s ↦ Layer.FlayerTh Pr (T.P m) R (T.N (m - 1)) s x)
        (Icc (T.tIn m) (T.t (k' + 1))) t)
        ≤ Analysis.cnorm ((T.P m).m0 - j) (fun x ↦
          iteratedDerivWithin j (fun s ↦ Layer.FlayerTh Pr (T.P m) R (T.N (m - 1)) s x)
            (Icc (T.tIn m) (T.t (k' + 1)))
              t) := Kit.integral_iteratedDerivWithin_comm_aux_mono (by omega) _
      _ ≤ _ := le_self_add
      _ ≤ _ := hforce
      _ ≤ _ := hbound
  · have hGs :
        ContDiff ℝ ∞ (Designed.dtj j
          (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
            if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.omL i τ y else 0) m) t) :=
      (designed_residual_rows_aux_ur_dtj T.Tstar j _ Aω hAω t ht j le_rfl).1
    have hGc :
        HasCompactSupport (Designed.dtj j
          (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
            if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.omL i τ y else 0) m) t) :=
      (designed_residual_rows_aux_dtj_vanish _ T.Tstar Rad (fun τ hτ x hx ↦
        (hvanF m τ hτ x hx).2.1) j t ht).2
    have hcurl :
        Designed.dtj j (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
          if T.tIn i ≤ τ then T.uL i τ y else 0)
          (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.omL i τ y else 0) m) t =
        curl2
        (biotSavart (Designed.dtj j
          (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
            if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.omL i τ y else 0) m) t)) :=
      funext fun x ↦ (biotSavart_curl hP _ hGs hGc x).symm
    have hvs : ∀ i, ContDiff ℝ ∞ (fun y ↦
        biotSavart (Designed.dtj j
          (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
            if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.omL i τ y else 0) m) t) y i) := fun i ↦
      contDiff_euclidean.1 (biotSavart_contDiff hP _ hGs hGc) i
    calc Analysis.cnorm k (Designed.dtj j
        (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
          if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.omL i τ y else 0) m) t)
        = Analysis.cnorm k
          (curl2
            (biotSavart (Designed.dtj j
              (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0)
                (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
                  if T.tIn i ≤ τ then T.omL i τ y else 0) m) t))) := by rw [← hcurl]
      _ ≤ Layer.velCnorm (k + 1) (biotSavart
          (Designed.dtj j (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
            if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.omL i τ y else 0) m) t)) :=
        designed_residual_rows_zero_aux_cnorm_curl k _ hvs
      _ ≤ Layer.velCnorm ((T.P m).m0 - j)
          (biotSavart (Designed.dtj j
            (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0)
              (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
                if T.tIn i ≤ τ then T.omL i τ y else 0) m) t)) :=
          designed_residual_rows_zero_aux_velCnorm_mono (by omega) _
      _ = Layer.velCnorm ((T.P m).m0 - j) (biotSavart (fun x ↦ iteratedDerivWithin j
            (fun s ↦ Layer.FlayerOm Pr (T.P m) R (T.N (m - 1)) s x) (Icc (T.tIn m) (T.t (k' + 1)))
              t)) := by rw [eω]
      _ ≤ _ := le_add_self
      _ ≤ _ := hforce
      _ ≤ _ := hbound

/-- Each of the finitely many escaped layers has bounded ledger pieces. -/
theorem designed_residual_rows_aux_LBj (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (j : ℕ) (hR : TimeReg Cg T (j + 1)) (m k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico 0 T.Tstar,
      ContDiff ℝ ∞ (Designed.dtj j
        (Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.θL i τ y else 0) m) t) ∧
        ContDiff ℝ ∞ (Designed.dtj j
          (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
            if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.omL i τ y else 0) m) t) ∧
      Analysis.cnorm k (Designed.dtj j
        (Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.θL i τ y else 0) m) t) ≤ ENNReal.ofReal B ∧
      Analysis.cnorm k (Designed.dtj j
        (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
          if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.omL i τ y else 0) m) t) ≤ ENNReal.ofReal B := by
  obtain ⟨⟨Aθ, hAθ0, hAθ⟩, ⟨Aω, hAω0, hAω⟩, -⟩ :=
    designed_residual_rows_aux_ur_forces NStar Cg hNuni T hT j hR m
  refine ⟨Aθ j k + Aω j k, add_nonneg (hAθ0 j k) (hAω0 j k), fun t ht ↦ ?_⟩
  obtain ⟨h1, h2⟩ := designed_residual_rows_aux_ur_dtj T.Tstar j _ Aθ hAθ t ht j le_rfl
  obtain ⟨h3, h4⟩ := designed_residual_rows_aux_ur_dtj T.Tstar j _ Aω hAω t ht j le_rfl
  exact ⟨h1, h3, (h2 k).trans (ENNReal.ofReal_le_ofReal (by linarith [hAω0 j k])),
    (h4 k).trans (ENNReal.ofReal_le_ofReal (by linarith [hAθ0 j k]))⟩

/-- The stirrer residual has bounded time derivatives in `C^k`. -/
theorem designed_residual_rows_aux_steerj (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (j : ℕ) (hR : TimeReg Cg T (j + 1)) (k : ℕ) :
    ∃ Bst : ℝ, 0 ≤ Bst ∧ ∀ t ∈ Ico 0 T.Tstar,
      ContDiff ℝ ∞ (Designed.dtj j (Tower.fSteer T.uSt T.omSt) t) ∧
      Analysis.cnorm k (Designed.dtj j (Tower.fSteer T.uSt T.omSt) t) ≤ ENNReal.ofReal Bst := by
  obtain ⟨-, -, ⟨A, hA0, hA⟩⟩ := designed_residual_rows_aux_ur_forces NStar Cg hNuni T hT j hR 0
  refine ⟨A j k, hA0 j k, fun t ht ↦ ?_⟩
  obtain ⟨h1, h2⟩ := designed_residual_rows_aux_ur_dtj T.Tstar j _ A hA t ht j le_rfl
  exact ⟨h1, h2 k⟩

/-- The designed residual is smooth uniformly in time: for every `j` and `k` one number `Φ` bounds
the `C^k` norms of the `j`-th time derivatives of `fTheta` and `fOmega` on `[0, Tstar)`. -/
theorem designed_residual_rows (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNrate : ∀ β : ℝ, 0 < β → Layer.NthrRates Pr β (Cg β) ≤ NStar β)
    (hNforce : ∀ β : ℝ, 0 < β → Layer.NthrForce Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hNtail : ∀ β : ℝ, 0 < β → NthrTail Pr Cg β ≤ NStar β)
    (hSS : Layer.StructuredShearTimeRows Pr)
    (hNss : ∀ β : ℝ, 0 < β → Layer.NthrSS Pr hSS β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∀ j k : ℕ, ∃ Φ : ℝ, 0 ≤ Φ ∧ ∀ t ∈ Ico 0 T.Tstar,
      Analysis.cnorm k (Designed.dtj j (Designed.fTheta T) t) ≤ ENNReal.ofReal Φ ∧
      Analysis.cnorm k (Designed.dtj j (Designed.fOmega T) t) ≤ ENNReal.ofReal Φ := by
  intro j k
  have hR := timeReg_all NStar Cg hNuni hNrate hNreg hSS hNss T hT (j + 1)
  have hRj := timeReg_all NStar Cg hNuni hNrate hNreg hSS hNss T hT j
  obtain ⟨n₀', hn₀'⟩ := designed_residual_rows_zero_aux_escal NStar Cg T hT (j + k)
  choose B hB0 hB using fun m ↦ designed_residual_rows_aux_LBj NStar Cg hNuni T hT j hR m k
  obtain ⟨Bst, hBst0, hBst⟩ := designed_residual_rows_aux_steerj NStar Cg hNuni T hT j hR k
  obtain ⟨KK, hKK0, m₂, hKK⟩ :=
    designed_residual_rows_aux_smallj NStar Cg Kexp hNdom hNuni hNreg hNforce hNtail
        T hT j hRj hR
  obtain ⟨n₀, hn₀def⟩ : ∃ n₀ : ℕ, n₀ = max n₀' m₂ := ⟨_, rfl⟩
  have hn₀ : ∀ m, n₀ ≤ m → j + k + 1 ≤ (T.P m).m0 :=
    fun m hm ↦ hn₀' m (le_trans (by rw [hn₀def]; exact le_max_left _ _) hm)
  have hn₀m₂ : ∀ m, n₀ ≤ m → m₂ ≤ m :=
    fun m hm ↦ le_trans (by rw [hn₀def]; exact le_max_right _ _) hm
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  have hsumB : 0 ≤ ∑ m ∈ Finset.range (n₀ + 1), B m := Finset.sum_nonneg fun m _ ↦ hB0 m
  have hKKj : 0 ≤ KK ^ (j + 1) := pow_nonneg hKK0 (j + 1)
  refine ⟨(∑ m ∈ Finset.range (n₀ + 1), B m + KK ^ (j + 1) * 2) + Bst, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.t k₀ := by
    have h := ht.2; unfold TowerData.Tstar at h; exact (lt_ciSup_iff hbdd).1 h
  have hK : t < T.t (k₀ + 2) := lt_of_lt_of_le hk₀ (hmono (by omega))
  obtain ⟨hθtot, hωtot⟩ := designed_residual_rows_aux_totalj NStar Cg hNuni T hT j hR t ht
      (k₀ + 2) (by omega) hK
  obtain ⟨hst_s, hst_b⟩ := hBst t ht
  have hr0 : 0 ≤ Real.exp (-(79 / 2)) := (Real.exp_pos _).le
  have hc0 : ∀ m, 0 ≤ (if m ≤ n₀ then B m else 0) + KK ^ (j + 1) * Real.exp (-(79 / 2)) ^ m :=
    fun m ↦ by
    split_ifs <;> [exact add_nonneg (hB0 m) (by positivity); positivity]
  have hterm : ∀ m : ℕ,
      (ContDiff ℝ ∞ (Designed.dtj j
        (Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.θL i τ y else 0) m) t) ∧
        ContDiff ℝ ∞ (Designed.dtj j
          (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
            if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.omL i τ y else 0) m) t)) ∧
      Analysis.cnorm k (Designed.dtj j
        (Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.θL i τ y else 0) m) t) ≤
        ENNReal.ofReal ((if m ≤ n₀ then B m else 0) + KK ^ (j + 1) * Real.exp (-(79 / 2)) ^ m) ∧
      Analysis.cnorm k (Designed.dtj j
        (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
          if T.tIn i ≤ τ then T.uL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.omL i τ y else 0) m) t) ≤
        ENNReal.ofReal ((if m ≤ n₀ then B m else 0) + KK ^ (j + 1) * Real.exp (-(79 / 2)) ^ m) := by
    intro m
    obtain ⟨hs1, hs2, hb1, hb2⟩ := hB m t ht
    refine ⟨⟨hs1, hs2⟩, ?_⟩
    by_cases hin : T.tIn m ≤ t
    · by_cases hmn : m ≤ n₀
      · rw [ite_eq_left hmn]
        have hle : ENNReal.ofReal (B m) ≤
            ENNReal.ofReal (B m + KK ^ (j + 1) * Real.exp (-(79 / 2)) ^ m) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [pow_nonneg hr0 m, hKKj])
        exact ⟨hb1.trans hle, hb2.trans hle⟩
      · rw [ite_eq_right hmn, zero_add]
        have hm1 : 1 ≤ m := by omega
        obtain ⟨h1, h2⟩ := hKK m hm1 (hn₀m₂ m (by omega)) k (hn₀ m (by omega)) t ht hin
        have hle : ENNReal.ofReal (KK ^ (j + 1) * T.N m ^ (-(1 / 8 : ℝ))) ≤
            ENNReal.ofReal (KK ^ (j + 1) * Real.exp (-(79 / 2)) ^ m) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (designed_residual_rows_aux_tail2 NStar Cg T hT m) hKKj)
        exact ⟨h1.trans hle, h2.trans hle⟩
    · obtain ⟨e1, e2⟩ := designed_residual_rows_aux_dtj_unborn T m t ht.1 hin j
      rw [e1, e2]
      exact ⟨(designed_residual_rows_zero_aux_cnorm_zero k).trans
          (ENNReal.ofReal_le_ofReal (hc0 m)),
        (designed_residual_rows_zero_aux_cnorm_zero k).trans (ENNReal.ofReal_le_ofReal (hc0 m))⟩
  have hcsum : ∑ m ∈ Finset.range (k₀ + 2 + 1),
      ((if m ≤ n₀ then B m else 0) + KK ^ (j + 1) * Real.exp (-(79 / 2)) ^ m) ≤
      ∑ m ∈ Finset.range (n₀ + 1), B m + KK ^ (j + 1) * 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (designed_residual_rows_aux_geom2 _) hKKj)
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rw [Finset.mem_filter] at hm
      exact Finset.mem_range.mpr (by omega)
    · exact fun m _ _ ↦ hB0 m
  have hSumθ : Analysis.cnorm k (fun x ↦ ∑ m ∈ Finset.range (k₀ + 2 + 1),
      Designed.dtj j (Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0)
        (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) m) t x) ≤
      ENNReal.ofReal (∑ m ∈ Finset.range (n₀ + 1), B m + KK ^ (j + 1) * 2) := by
    refine (Analysis.cnorm_sum_le k _ (fun m ↦
        Designed.dtj j (Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0)
          (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) m) t)
        (fun m _ ↦ (hterm m).1.1.of_le (by exact_mod_cast le_top))).trans ?_
    refine (Finset.sum_le_sum (fun m _ ↦ (hterm m).2.1)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ hc0 m)]
    exact ENNReal.ofReal_le_ofReal hcsum
  have hSumω : Analysis.cnorm k (fun x ↦ ∑ m ∈ Finset.range (k₀ + 2 + 1),
      Designed.dtj j (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
        if T.tIn i ≤ τ then T.uL i τ y else 0)
        (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
          if T.tIn i ≤ τ then T.omL i τ y else 0) m) t x) ≤
      ENNReal.ofReal (∑ m ∈ Finset.range (n₀ + 1), B m + KK ^ (j + 1) * 2) := by
    refine (Analysis.cnorm_sum_le k _ (fun m ↦
        Designed.dtj j (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
          if T.tIn i ≤ τ then T.uL i τ y else 0)
          (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.omL i τ y else 0) m) t)
        (fun m _ ↦ (hterm m).1.2.of_le (by exact_mod_cast le_top))).trans ?_
    refine (Finset.sum_le_sum (fun m _ ↦ (hterm m).2.2)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ hc0 m)]
    exact ENNReal.ofReal_le_ofReal hcsum
  have hθf : Designed.dtj j (Designed.fTheta T) t = fun x ↦ ∑ m ∈ Finset.range (k₀ + 2 + 1),
      Designed.dtj j (Tower.fTheta T.uSt (fun i τ y ↦ if T.tIn i ≤ τ then T.uL i τ y else 0)
        (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) m) t x :=
    funext hθtot
  have hωf : Designed.dtj j (Designed.fOmega T) t = fun x ↦
      (∑ m ∈ Finset.range (k₀ + 2 + 1),
        Designed.dtj j (Tower.fOmega κ T.uSt T.omSt (fun i τ y ↦
          if T.tIn i ≤ τ then T.uL i τ y else 0)
          (fun i τ y ↦ if T.tIn i ≤ τ then T.θL i τ y else 0) (fun i τ y ↦
            if T.tIn i ≤ τ then T.omL i τ y else 0) m) t x) +
      Designed.dtj j (Tower.fSteer T.uSt T.omSt) t x := funext hωtot
  constructor
  · rw [hθf]
    exact hSumθ.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · rw [hωf]
    refine (designed_residual_rows_zero_aux_cnorm_add k _ _
        (ContDiff.sum fun m _ ↦ (hterm m).1.2) hst_s).trans ?_
    rw [ENNReal.ofReal_add (by positivity) hBst0]
    exact add_le_add hSumω hst_b

/-- The divergence is additive. -/
private theorem lemma751_aux_div_add (u v : R2 → R2) (hu : ∀ i, Differentiable ℝ (fun y ↦ u y i))
    (hv : ∀ i, Differentiable ℝ (fun y ↦ v y i)) (x : R2) :
    div2 (fun y ↦ u y + v y) x = div2 u x + div2 v x := by
  have h : ∀ i, pd i (fun y ↦ (u y + v y) i) x = pd i (fun y ↦ u y i) x +
      pd i (fun y ↦ v y i) x := by
    intro i
    change fderiv ℝ (fun y ↦ (u y + v y) i) x (e i) = fderiv ℝ (fun y ↦ u y i) x (e i) +
        fderiv ℝ (fun y ↦ v y i) x (e i)
    have e1 : (fun y ↦ (u y + v y) i) = fun y ↦ u y i + v y i := by funext y; simp
    rw [e1, fderiv_fun_add ((hu i) x) ((hv i) x)]
    rfl
  unfold div2
  rw [h 0, h 1]
  ring

/-- The divergence of a finite sum. -/
private theorem lemma751_aux_div_sum (s : Finset ℕ) (u : ℕ → R2 → R2)
    (hu : ∀ m ∈ s, ∀ i, Differentiable ℝ (fun y ↦ u m y i))
    (x : R2) : div2 (fun y ↦ ∑ m ∈ s, u m y) x = ∑ m ∈ s, div2 (u m) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [div2, pd]
  | insert a s ha ih =>
    have hua := hu a (Finset.mem_insert_self a s)
    have hus : ∀ m ∈ s, ∀ i, Differentiable ℝ (fun y ↦ u m y i) :=
      fun m hm ↦ hu m (Finset.mem_insert_of_mem hm)
    have hsum : ∀ i, Differentiable ℝ (fun y ↦ (∑ m ∈ s, u m y) i) := by
      intro i
      have e1 : (fun y ↦ (∑ m ∈ s, u m y) i) = fun y ↦ ∑ m ∈ s, u m y i := by norm_num
      rw [e1]
      exact Differentiable.fun_sum (fun m hm ↦ hus m hm i)
    simp only [Finset.sum_insert ha]
    rw [lemma751_aux_div_add _ _ hua hsum x, ih hus]

/-- The designed fields vanish outside a fixed ball before `Tstar`, are compactly supported, the
velocity is divergence free and the vorticity has mean zero. -/
private theorem lemma751_aux_vanish (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ t ∈ Ico 0 T.Tstar,
      (∀ x : R2, R₀ < ‖x‖ → Designed.theta T t x = 0 ∧ Designed.omega T t x = 0) ∧
      ContDiff ℝ ∞ (Designed.theta T t) ∧ ContDiff ℝ ∞ (Designed.omega T t) ∧
      (∀ i, ContDiff ℝ ∞ (fun y ↦ Designed.vel T t y i)) ∧
      HasCompactSupport (Designed.theta T t) ∧ HasCompactSupport (Designed.omega T t) ∧
      (∀ x, div2 (Designed.vel T t) x = 0) ∧ ∫ x, Designed.omega T t x = 0 := by
  have hP := Lit.potential_theory_R2
  obtain ⟨rb, _, hbase⟩ := designed_residual_rows_zero_aux_base NStar Cg T hT
  obtain ⟨rs, _, hsteer⟩ := designed_residual_rows_zero_aux_steer T
  obtain ⟨rc, _, hrc⟩ := designed_residual_rows_zero_aux_radius Pr.χc Pr.hχc.compact
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  refine ⟨max (max 1 rc) (max rb rs),
      lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_left _ _)), fun t ht ↦ ?_⟩
  obtain ⟨hst0, hstI, hstdiv, hstω, hstu, hstc⟩ := hsteer t
  obtain ⟨hb0, hbI, hbdiv, _, hbω, hbu, _, hbωc⟩ := hbase t ht.1 ht.2
  have hlay : ∀ m, 1 ≤ m → T.tIn m ≤ t → _ := fun m hm hin ↦
    designed_residual_rows_zero_aux_layer NStar Cg Kexp hNdom hNuni T hT m hm t hin ht.2
  have hvan : ∀ x : R2, max (max 1 rc) (max rb rs) < ‖x‖ → Designed.theta T t x = 0 ∧
      Designed.omega T t x = 0 := by
    intro x hx
    have hx1 : 1 < ‖x‖ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hx
    have hxc : x ∉ tsupport Pr.χc :=
      hrc x (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hx)
    have hxb : rb < ‖x‖ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hx
    have hxs : rs < ‖x‖ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hx
    have hθm : ∀ m, (if T.tIn m ≤ t then T.θL m t x else 0) = 0 := by
      intro m
      by_cases hin : T.tIn m ≤ t
      · rw [ite_eq_left hin]
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · subst h0; exact (hb0 x hxb).1
        · exact ((hlay m hpos hin).1 x hx1 hxc).1
      · exact ite_eq_right hin
    have hωm : ∀ m, (if T.tIn m ≤ t then T.omL m t x else 0) = 0 := by
      intro m
      by_cases hin : T.tIn m ≤ t
      · rw [ite_eq_left hin]
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · subst h0; exact (hb0 x hxb).2.1
        · exact ((hlay m hpos hin).1 x hx1 hxc).2
      · exact ite_eq_right hin
    constructor
    · unfold Designed.theta; simp only [hθm, tsum_zero]
    · unfold Designed.omega; simp only [hωm, tsum_zero, add_zero]; exact (hst0 x hxs).1
  have hτ' : t < (t + T.Tstar) / 2 := by linarith [ht.2]
  obtain ⟨hjθ, hjω, hju⟩ :=
    contDiffOn_designed_fields NStar Cg hNuni T hT ((t + T.Tstar) / 2) (by linarith [ht.1])
    (by linarith [ht.2])
  have hmem : t ∈ Icc 0 ((t + T.Tstar) / 2) := ⟨ht.1, hτ'.le⟩
  have hθs : ContDiff ℝ ∞ (Designed.theta T t) :=
    hjθ.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦ ⟨hmem, mem_univ y⟩)
  have hωs : ContDiff ℝ ∞ (Designed.omega T t) :=
    hjω.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦ ⟨hmem, mem_univ y⟩)
  have hus' : ContDiff ℝ ∞ (Designed.vel T t) :=
    hju.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦ ⟨hmem, mem_univ y⟩)
  have hus : ∀ i, ContDiff ℝ ∞ (fun y ↦ Designed.vel T t y i) := fun i ↦ contDiff_euclidean.1 hus' i
  have hcs : ∀ (g : R2 → ℝ), (∀ x : R2, max (max 1 rc) (max rb rs) < ‖x‖ → g x = 0) →
      HasCompactSupport g := by
    intro g hg
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) (max (max 1 rc) (max rb rs)))
        (fun x hx ↦ hg x ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx
  have hθc := hcs _ (fun x hx ↦ (hvan x hx).1)
  have hωc := hcs _ (fun x hx ↦ (hvan x hx).2)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.t k₀ := by
    have h := ht.2; unfold TowerData.Tstar at h; exact (lt_ciSup_iff hbdd).1 h
  have hvelf : Designed.vel T t = fun y ↦ T.uSt t y + ∑ m ∈ Finset.range (k₀ + 1),
      (if T.tIn m ≤ t then T.uL m t y else 0) := by
    funext y
    change T.uSt t y + _ = _
    rw [tsum_switched_eq_sum_range NStar Cg T hT k₀ t hk₀ (fun m ↦ T.uL m t y)]
  have hωf : Designed.omega T t = fun y ↦ T.omSt t y + ∑ m ∈ Finset.range (k₀ + 1),
      (if T.tIn m ≤ t then T.omL m t y else 0) := by
    funext y
    change T.omSt t y + _ = _
    rw [tsum_switched_eq_sum_range NStar Cg T hT k₀ t hk₀ (fun m ↦ T.omL m t y)]
  have hterm_u : ∀ m, (∀ i, Differentiable ℝ (fun y ↦ (if T.tIn m ≤ t then T.uL m t y else 0) i)) ∧
      ∀ x, div2 (fun y ↦ if T.tIn m ≤ t then T.uL m t y else 0) x = 0 := by
    intro m
    by_cases hin : T.tIn m ≤ t
    · simp only [ite_eq_left hin]
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        exact ⟨fun i ↦ (hbu i).differentiable (by simp), hbdiv⟩
      · obtain ⟨-, -, huf, -, hωs', -, hωc'⟩ := hlay m hpos hin
        have hsm : ContDiff ℝ ∞ (T.uL m t) := by rw [huf]; exact biotSavart_contDiff hP _ hωs' hωc'
        refine ⟨fun i ↦ (contDiff_euclidean.1 hsm i).differentiable (by simp), fun x ↦ ?_⟩
        have e1 : (fun y ↦ T.uL m t y) = biotSavart (T.omL m t) := by rw [← huf]
        rw [e1]
        exact biotSavart_div hP _ hωs' hωc' x
    · simp only [ite_eq_right hin]
      refine ⟨fun i ↦ by simp, fun x ↦ by simp [div2, pd]⟩
  have hterm_ω : ∀ m, ∫ x, (if T.tIn m ≤ t then T.omL m t x else 0) = 0 ∧
      Integrable (fun x ↦ if T.tIn m ≤ t then T.omL m t x else 0) := by
    intro m
    by_cases hin : T.tIn m ≤ t
    · simp only [ite_eq_left hin]
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        exact ⟨hbI, hbω.continuous.integrable_of_hasCompactSupport hbωc⟩
      · obtain ⟨-, hmz, -, -, hωs', -, hωc'⟩ := hlay m hpos hin
        exact ⟨hmz, hωs'.continuous.integrable_of_hasCompactSupport hωc'⟩
    · simp only [ite_eq_right hin]
      exact ⟨by simp, integrable_zero _ _ _⟩
  refine ⟨hvan, hθs, hωs, hus, hθc, hωc, fun x ↦ ?_, ?_⟩
  · rw [hvelf, lemma751_aux_div_add _ _ (fun i ↦ (hstu i).differentiable (by simp)) ?_ x,
        hstdiv x, zero_add,
      lemma751_aux_div_sum _ _ (fun m _ ↦ (hterm_u m).1) x]
    · exact Finset.sum_eq_zero (fun m _ ↦ (hterm_u m).2 x)
    · intro i
      have e1 : (fun y ↦ (∑ m ∈ Finset.range (k₀ + 1), (if T.tIn m ≤ t then T.uL m t y else 0)) i) =
          fun y ↦ ∑ m ∈ Finset.range (k₀ + 1), (if T.tIn m ≤ t then T.uL m t y else 0) i := by
        norm_num
      rw [e1]
      exact Differentiable.fun_sum (fun m _ ↦ (hterm_u m).1 i)
  · rw [hωf, integral_add (hstω.continuous.integrable_of_hasCompactSupport hstc)
      (integrable_finsetSum _ (fun m _ ↦ (hterm_ω m).2)), hstI, zero_add,
        integral_finsetSum _ (fun m _ ↦ (hterm_ω m).2)]
    exact Finset.sum_eq_zero (fun m _ ↦ (hterm_ω m).1)

/-- At every time `fTheta` and `fOmega` are smooth and vanish outside a fixed ball, and `fOmega` has
mean zero. -/
theorem designed_residuals_smooth_supported (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ t ∈ Ico 0 T.Tstar,
      (∀ x : R2, R₀ < ‖x‖ → Designed.theta T t x = 0 ∧ Designed.omega T t x = 0 ∧
        Designed.fTheta T t x = 0 ∧ Designed.fOmega T t x = 0) ∧
      ContDiff ℝ ∞ (Designed.fTheta T t) ∧ ContDiff ℝ ∞ (Designed.fOmega T t) ∧
      ∫ x, Designed.fOmega T t x = 0 := by
  obtain ⟨R₀, hR₀, hdes⟩ := lemma751_aux_vanish NStar Cg Kexp hNdom hNuni T hT
  refine ⟨R₀, hR₀, fun t ht ↦ ?_⟩
  obtain ⟨hvan, hθs, hωs, hus, hθc, hωc, hdiv, _⟩ := hdes t ht
  have hU : IsOpen {x : R2 | R₀ < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hθU : ∀ y ∈ {x : R2 | R₀ < ‖x‖}, Designed.theta T t y = 0 :=
    fun y hy ↦ ((hdes t ht).1 y hy).1
  have hωU : ∀ y ∈ {x : R2 | R₀ < ‖x‖}, Designed.omega T t y = 0 :=
    fun y hy ↦ ((hdes t ht).1 y hy).2
  have hfθ0 : ∀ x : R2, R₀ < ‖x‖ → Designed.fTheta T t x = 0 := by
    intro x hx
    unfold Designed.fTheta advect
    rw [pdt_eq_zero_of_forall_mem_Ico _ T.Tstar t ht x (fun s hs ↦
        ((hdes s hs).1 x hx).1),
      Layer.pd_eq_zero_of_eqOn_zero hU hθU 0 x hx,
        Layer.pd_eq_zero_of_eqOn_zero hU hθU 1 x hx]
    ring
  have hfω0 : ∀ x : R2, R₀ < ‖x‖ → Designed.fOmega T t x = 0 := by
    intro x hx
    unfold Designed.fOmega advect
    rw [pdt_eq_zero_of_forall_mem_Ico _ T.Tstar t ht x (fun s hs ↦
        ((hdes s hs).1 x hx).2),
      Layer.pd_eq_zero_of_eqOn_zero hU hωU 0 x hx,
        Layer.pd_eq_zero_of_eqOn_zero hU hωU 1 x hx,
        Layer.pd_eq_zero_of_eqOn_zero hU hθU 0 x hx]
    ring
  have hτ' : t < (t + T.Tstar) / 2 := by linarith [ht.2]
  have hτ'T : (t + T.Tstar) / 2 < T.Tstar := by linarith [ht.2]
  obtain ⟨hjfθ, hjfω⟩ := contDiffOn_designed_residuals NStar Cg hNuni T hT ((t + T.Tstar) / 2)
      (by linarith [ht.1]) hτ'T
  have hmem : t ∈ Icc 0 ((t + T.Tstar) / 2) := ⟨ht.1, hτ'.le⟩
  have hfθs : ContDiff ℝ ∞ (Designed.fTheta T t) :=
    hjfθ.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦ ⟨hmem, mem_univ y⟩)
  have hfωs : ContDiff ℝ ∞ (Designed.fOmega T t) :=
    hjfω.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦ ⟨hmem, mem_univ y⟩)
  refine ⟨fun x hx ↦ ⟨(hvan x hx).1, (hvan x hx).2, hfθ0 x hx, hfω0 x hx⟩, hfθs, hfωs, ?_⟩
  obtain ⟨-, hjω, -⟩ := contDiffOn_designed_fields NStar Cg hNuni T hT ((t + T.Tstar) / 2)
      (by linarith [ht.1]) hτ'T
  have hτ₁ : t < (t + (t + T.Tstar) / 2) / 2 := by linarith
  have hτ₁' : (t + (t + T.Tstar) / 2) / 2 < (t + T.Tstar) / 2 := by linarith
  have hpdt_j := contDiffOn_pdt (Designed.omega T) ((t + T.Tstar) / 2)
      ((t + (t + T.Tstar) / 2) / 2) hτ₁' hjω
  have hpdt_s : ContDiff ℝ ∞ (fun x ↦ pdt (Designed.omega T) t x) :=
    hpdt_j.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y ↦ ⟨⟨ht.1, hτ₁.le⟩, mem_univ y⟩)
  have hpdt_c : HasCompactSupport (fun x ↦ pdt (Designed.omega T) t x) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) R₀) (fun x hx ↦ ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact pdt_eq_zero_of_forall_mem_Ico _ T.Tstar t ht x (fun s hs ↦
        ((hdes s hs).1 x hx).2)
  have hI1 : ∫ x, pdt (Designed.omega T) t x = 0 := by
    have hcomm :=
      (Kit.integral_iteratedDerivWithin_comm 0 ((t + T.Tstar) / 2) (R₀ + 1) (by linarith [ht.1])
      (Designed.omega T) hjω (fun s hs x hx ↦
        ((hdes s ⟨hs.1, lt_of_le_of_lt hs.2 hτ'T⟩).1 x (by linarith)).2)).2 1 t hmem
    have hL : iteratedDerivWithin 1 (fun s ↦ ∫ x, Designed.omega T s x)
        (Icc 0 ((t + T.Tstar) / 2)) t = 0 := by
      rw [iteratedDerivWithin_one,
        derivWithin_congr (f := fun _ : ℝ ↦ (0 : ℝ)) (fun s hs ↦
          (hdes s ⟨hs.1, lt_of_le_of_lt hs.2 hτ'T⟩).2.2.2.2.2.2.2)
          (hdes t ht).2.2.2.2.2.2.2, derivWithin_fun_const]
      rfl
    have hR :
        (fun x ↦ iteratedDerivWithin 1 (fun s ↦ Designed.omega T s x)
          (Icc 0 ((t + T.Tstar) / 2)) t) =
        fun x ↦ pdt (Designed.omega T) t x := by
      funext x
      rw [Analysis.iteratedDerivWithin_Icc_eq_Ici _ _ t hτ' 1, iteratedDerivWithin_one]
      rfl
    rw [hL, hR] at hcomm
    exact hcomm.symm
  have hI2 : ∫ x, advect (Designed.vel T t) (Designed.omega T t) x = 0 :=
    designed_residual_rows_zero_aux_int_advect _ _ hus hdiv hωs hωc
  have hI3 : ∫ x, κ * pd 0 (Designed.theta T t) x = 0 := by
    have h0 : ∫ x, pd 0 (Designed.theta T t) x = 0 :=
      PDE.DistributionTheory.integral_partialDeriv_eq_zero_of_hasCompactSupport 0
        (hθs.of_le (by norm_cast)) hθc
    rw [integral_const_mul, h0, mul_zero]
  have hadv_i : Integrable (fun x ↦ advect (Designed.vel T t) (Designed.omega T t) x) := by
    have hc : ContDiff ℝ ∞ (fun x ↦ advect (Designed.vel T t) (Designed.omega T t) x) := by
      unfold advect
      exact ((hus 0).mul (contDiff_top_partialDeriv (i := 0) hωs)).add
          ((hus 1).mul (contDiff_top_partialDeriv (i := 1) hωs))
    exact hc.continuous.integrable_of_hasCompactSupport
      (IsCompact.of_isClosed_subset hωc (isClosed_tsupport _)
        (Layer.corrector_residual_small_tsadv_aux _ _))
  have hpdθ_i : Integrable (fun x ↦ κ * pd 0 (Designed.theta T t) x) :=
    ((contDiff_top_partialDeriv (i := 0) hθs).continuous.integrable_of_hasCompactSupport
      (hθc.fderiv_apply (𝕜 := ℝ) (e 0))).const_mul κ
  have hpdt_i : Integrable (fun x ↦ pdt (Designed.omega T) t x) :=
    hpdt_s.continuous.integrable_of_hasCompactSupport hpdt_c
  change ∫ x, (pdt (Designed.omega T) t x + advect (Designed.vel T t) (Designed.omega T t) x -
    κ * pd 0 (Designed.theta T t) x) = 0
  have hsum_i : Integrable (fun x ↦
      pdt (Designed.omega T) t x + advect (Designed.vel T t) (Designed.omega T t) x) :=
    hpdt_i.add hadv_i
  rw [integral_sub hsum_i hpdθ_i, integral_add hpdt_i hadv_i, hI1, hI2, hI3]
  norm_num

end SolutionConstruction
end BoussinesqBlowup
