/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStepSlow.SlowBounds
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.CovectorRates
import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import EulerBlowup.SolutionConstruction.FanRing.Identity
import EulerBlowup.SolutionConstruction.FanRing.Order0
import CAS.CEGA
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanErrors

/-!
# The Riccati form of the child equation and weighted bounds

We define the steering strain coefficient `sk` of a stage (`sk_eq_ring`) and record that along the
ring tower the ratios `ρ_m` are at least `10^10` with the weighted fan sums controlled by the next
fan weight (`fan_rho_psi_ring`). The true strain and the Riccati equation of the child coefficient
split into the site gradients of the older layers, the node correction and the steering term, and
on the manoeuvre `ψ'` is eliminated. Weighted bounds on derivatives are closed under products and
inverses, bootstrap along an ODE one order at a time, and restrict and glue across adjacent
intervals.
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

/-- The steering strain coefficient of stage `k`: minus the strain of the unit wave vector of layer
`k` by the deviation `steerG` of the steering gradient from rigid rotation. -/
@[expose] def sk (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (k : ℕ) (u : ℝ) : ℝ :=
  -inner ℝ (unitVec (T.pl.xiN k u)) ((steerG η T k u) (perp (unitVec (T.pl.xiN k u))))

/-- `sk` unfolded. -/
theorem sk_eq_ring (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (k : ℕ) (u : ℝ) :
    sk η T k u = -inner ℝ (unitVec (T.pl.xiN k u))
      ((steerG η T k u) (perp (unitVec (T.pl.xiN k u)))) := by rfl

/-- Along the ring tower the ratios `ρ_m` are at least `10^10`, and the weighted fan sums
`∑ varpiS ψ₀ Ufan` are controlled by the next fan weight. -/
theorem fan_rho_psi_ring (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    (∃ c : ℝ, 0 < c ∧ ∀ m, 1 ≤ m → c ≤ T.pl.rho m * T.pl.psi0 (m + 1) ^ 2) ∧
    (∀ m, 1 ≤ m → T.pl.Aflat m = T.pl.rho m * T.pl.Aflat (m - 1)) ∧
    (∀ m, 1 ≤ m → (1e10 : ℝ) ≤ T.pl.rho m) ∧
    (∃ C : ℝ, ∀ l k i, l ≤ k → ∑ l' ∈ Finset.Ico l k,
      T.pl.varpiS l' * (T.pl.psi0 (l' + 1) * T.pl.Ufan l' k i) ≤
      C * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (i + 1))) :=
  fan_rho_psi_of T.pl (SolutionConstruction.Tstar_le_gap_aux NStar T.pl hT.toCore)
    (SolutionConstruction.fan_sched NStar T.pl hT.toCore)
    (SolutionConstruction.fan_sched_aux_bridge NStar T.pl hT.toCore)
      (SolutionConstruction.staircase_facts_Apos_aux NStar T.pl hT.toCore)

/-- The flat values of the ring tower are positive. -/
theorem fan_step_slow_ring_s_unq_4_aux_Apos (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (l' : ℕ) : 0 < T.pl.Aflat l' :=
  (fanBridge_stage NStar Cr Cg K hK χ₀ hχ η T hT hΘ l').2.1

/-- The fan row bounds are monotone in their constant. -/
theorem fan_step_slow_ring_s_unq_4_aux_readMono (T : Tower.TowerData g κc Pr) (a : ℕ)
    {M M₂ : ℝ} (hMM : M ≤ M₂)
    (hψ : ∀ m, 0 < T.pl.psi0 (m + 1)) (hϖ : ∀ m, 0 < T.pl.varpiS m)
    (hσp : ∀ m, 0 < T.pl.sigmaFlat m)
    (hA : ∀ m, 0 < T.pl.Aflat m)
    (h : ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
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
    ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
      (∀ l', l' ≤ k + 1 → ∀ y ∈ Icc a' b', T.pl.xiN l' y ≠ 0) ∧
      (∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.pl.tauTilt l') (Icc a' b') ∧
            ContDiffOn ℝ ∞ (T.pl.Omega l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (T.pl.Agrad l') (Icc a' b') ∧
            ContDiffOn ℝ ∞ (Reg.siteD T.pl l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s)) (Icc a' b')) ∧
      Kit.Weight.SubMult M₂ (fun i ↦ T.pl.Ufan lam k i) ∧ 1 ≤ T.pl.Ufan lam k 0 ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M₂ * T.pl.psi0 (l' + 1)) (fun i ↦ T.pl.Ufan lam k i) (a + 1)
            (T.pl.tauTilt l') (Icc a' b')) ∧
      (∀ l', lam ≤ l' → l' ≤ k →
        Kit.Weight.Bdd (M₂ * T.pl.psi0 (lam + 1)) (fun i ↦ T.pl.Ufan lam k i) (a + 1)
            (T.pl.tauTilt l') (Icc a' b')) ∧
      (∀ l', l' ≤ lam → Kit.Weight.Bdd (M₂ * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) (a + 1)
            (T.pl.Omega l') (Icc a' b')) ∧
      (∀ l', 1 ≤ l' → l' ≤ lam → l' ≤ k → (l' = k → T.pl.manStart (k + 1) ≤ a') → ∀ i j : Fin 2,
        Kit.Weight.Bdd (M₂ * T.pl.psi0 (l' + 1) * T.pl.varpiS l')
            (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦
            inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
              Layer.shearCLM (T.pl.xi l' s)) (e j))) (Icc a' b')) ∧
      (∀ l', 1 ≤ l' → l' ≤ lam → l' ≤ k → (l' = k → T.pl.manStart (k + 1) ≤ a') →
        Kit.Weight.Bdd (M₂ * T.pl.psi0 (l' + 1) ^ 3 * T.pl.varpiS l')
            (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦ inner ℝ (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)
            ((Reg.siteD T.pl l' s) (perp (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)))) (Icc a' b')) ∧
      (∀ l', 1 ≤ l' → l' ≤ lam → l' ≤ k → (l' = k → T.pl.manStart (k + 1) ≤ a') → ∀ j : Fin 2,
        Kit.Weight.Bdd (8 * M₂ * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Aflat l')
            (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦ inner ℝ (e j) (Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s))
            (Icc a' b')) ∧
      (∀ l', l' ≤ lam → ∀ m, m + 1 ≤ a + 1 → ∀ y ∈ Icc a' b',
        |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.pl.Agrad l' x)) (Icc a' b'))
            (Icc a' b') y| ≤
          M₂ * T.pl.Ufan lam k (m + 1)) := by
  intro k hk lam hlam a' b' h1 h2 h3
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := h k hk lam hlam a' b' h1 h2 h3
  have hS : Kit.Weight.SubMult M₂ (fun i ↦ T.pl.Ufan lam k i) :=
    ⟨c3.pos, fun m n ↦ (c3.mul_le m n).trans (mul_le_mul_of_nonneg_right hMM (c3.pos _).le)⟩
  refine ⟨c1, c2, hS, c4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l' hl'
    exact (c5 l' hl').mono le_rfl (mul_le_mul_of_nonneg_right hMM (hψ l').le) c3
  · intro l' h1' h2'
    exact (c6 l' h1' h2').mono le_rfl (mul_le_mul_of_nonneg_right hMM (hψ lam).le) c3
  · intro l' hl'
    exact (c7 l' hl').mono le_rfl (mul_le_mul_of_nonneg_right hMM (hσp l').le) c3
  · intro l' h1' h2' h3' h4' i j
    exact (c8 l' h1' h2' h3' h4' i j).mono le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMM (hψ l').le) (hϖ l').le) c3
  · intro l' h1' h2' h3' h4'
    exact (c9 l' h1' h2' h3' h4').mono le_rfl
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMM (pow_nonneg (hψ l').le 3)) (hϖ l').le) c3
  · intro l' h1' h2' h3' h4' j
    exact (c10 l' h1' h2' h3' h4' j).mono le_rfl
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMM (by norm_num))
        (pow_nonneg (hψ l').le 2)) (hA l').le) c3
  · intro l' hl' m hm y hy
    exact (c11 l' hl' m hm y hy).trans (mul_le_mul_of_nonneg_right hMM (c3.pos _).le)

/-- Inside each stage the centre stays within `r₀ / 2` of the middle of the core. -/
theorem fan_step_slow_ring_s_unq_4_aux_xc_half (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (k : ℕ) :
    ∀ u ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)), u < T.pl.Tstar → ‖T.xc u‖ ≤ g.r₀ / 2 := by
  intro u hu huT
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmonoT := hSF.t_strictMono.monotone
  have hI : u ∈ T.pl.I k := ⟨hu.1.le, hu.2.le⟩
  have hu0 : 0 ≤ u := le_trans (by rw [← hSF.t_zero]; exact hmonoT (Nat.zero_le _)) hu.1.le
  have hsm : ContDiffOn ℝ 1 T.xc (Icc 0 u) :=
    (hΘ.xc.mono (fun s hs ↦ ⟨And.left hs, lt_of_le_of_lt (And.right hs) huT⟩)).of_le (by norm_num)
  have h1 := (Tower.site_within_dTot T u hu0 hT.base.xc_zero hsm).1
  have h2 := hT.dtot k u hI
  have h3 := hΘ.core0
  have h4 := b.ell0_le; have h5 := g.R₀_le; have h6 := g.r₀_pos
  linarith

/-- The true strain of stage `k` split into the site gradients of the older layers, the layer node
correction and the steering term `ψ' sk`. -/
private theorem fan_step_slow_ring_s_unq_4_aux_strueR_split (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ t ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)), t < T.pl.Tstar →
      T.StrueR k t =
        -((∑ l' ∈ Finset.range k,
          inner ℝ (unitVec (T.pl.xiN k t))
          ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
          inner ℝ (unitVec (T.pl.xiN k t)) ((MgradLayers T k t) (perp (unitVec (T.pl.xiN k t))))) +
            deriv T.pl.ψ t * sk η T k t := by
  intro t ht htT
  obtain ⟨-, -, -, -, hD, hS⟩ := fan_ident_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk t ht htT
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have ht0 : 0 < t :=
    lt_of_le_of_lt
        (by have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; exact this)
        ht.1
  have hxc := fan_step_slow_ring_s_unq_4_aux_xc_half NStar Cr Cg K hK χ₀ hχ η T hT hΘ k t ht htT
  have hM := Msteer_eq_ring NStar Cr Cg K hK χ₀ hχ η T hT k t ht0 htT hxc
  have hdW : derivWithin T.pl.ψ (Ici 0) t = deriv T.pl.ψ t :=
    derivWithin_of_mem_nhds (Ici_mem_nhds ht0)
  rw [hS, Mgrad_split_ring, hM, hdW]
  simp only [add_apply, sub_apply, smul_apply, inner_add_right,
    inner_sub_right, inner_smul_right, hD k (by omega)]
  unfold sk
  ring

/-- The Riccati equation of the child coefficient split in the same way. -/
theorem fan_step_slow_ring_s_unq_4_aux_riccati_split (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (k : ℕ) (hk : 1 ≤ k) (a' b' : ℝ) (ha' : T.pl.t k < a') (hb' : b' < T.pl.t (k + 1))
    (hms : T.pl.manStart (k + 1) ≤ a') :
    ∀ t ∈ Icc a' b',
      inner ℝ (T.pl.xiN (k + 1) t) (perp (unitVec (T.pl.xiN k t))) < 0 ∧ |T.pl.childC k t| ≤ 7 ∧
      HasDerivWithinAt (T.pl.childC k)
        ((T.pl.psi0 (k + 1) *
            (((∑ l' ∈ Finset.range k,
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              (Reg.siteD T.pl l' t (unitVec (T.pl.xiN k t))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((MgradLayers T k t) (unitVec (T.pl.xiN k t))))) +
              T.conjFactor k t * T.pl.Omega k t +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
                ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                  Layer.shearCLM (T.pl.xi k t) + (MgradLayers T (k + 1) t - MgradLayers T k t))
                  (unitVec (T.pl.xiN k t))) +
              ((∑ l' ∈ Finset.range k, inner ℝ (unitVec (T.pl.xiN k t))
                (Reg.siteD T.pl l' t (perp (unitVec (T.pl.xiN k t)))) +
                inner ℝ (unitVec (T.pl.xiN k t))
                ((MgradLayers T k t) (perp (unitVec (T.pl.xiN k t))))))) -
          ((((∑ l' ∈ Finset.range k,
            inner ℝ (unitVec (T.pl.xiN k t)) (Reg.siteD T.pl l' t (unitVec (T.pl.xiN k t))) +
            inner ℝ (unitVec (T.pl.xiN k t)) ((MgradLayers T k t) (unitVec (T.pl.xiN k t))))) +
              inner ℝ (unitVec (T.pl.xiN k t))
                ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                  Layer.shearCLM (T.pl.xi k t) + (MgradLayers T (k + 1) t - MgradLayers T k t))
                  (unitVec (T.pl.xiN k t)))) -
            (((∑ l' ∈ Finset.range k,
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              (Reg.siteD T.pl l' t (perp (unitVec (T.pl.xiN k t)))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((MgradLayers T k t) (perp (unitVec (T.pl.xiN k t)))))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
                ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                  Layer.shearCLM (T.pl.xi k t) + (MgradLayers T (k + 1) t - MgradLayers T k t))
                  (perp (unitVec (T.pl.xiN k t)))))) *
            T.pl.childC k t -
          (inner ℝ (unitVec (T.pl.xiN k t))
              ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                Layer.shearCLM (T.pl.xi k t) + (MgradLayers T (k + 1) t - MgradLayers T k t))
                (perp (unitVec (T.pl.xiN k t)))) / T.pl.psi0 (k + 1)) *
            T.pl.childC k t ^ 2) +
        deriv T.pl.ψ t *
        (T.pl.psi0 (k + 1) *
            (inner ℝ (perp (unitVec (T.pl.xiN k t))) ((steerG η T k t) (unitVec (T.pl.xiN k t))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T (k + 1) t - steerG η T k t) (unitVec (T.pl.xiN k t))) +
              inner ℝ (unitVec (T.pl.xiN k t)) ((steerG η T k t) (perp (unitVec (T.pl.xiN k t))))) -
          ((inner ℝ (unitVec (T.pl.xiN k t)) ((steerG η T k t) (unitVec (T.pl.xiN k t))) +
            inner ℝ (unitVec (T.pl.xiN k t))
            ((steerG η T (k + 1) t - steerG η T k t) (unitVec (T.pl.xiN k t)))) -
            (inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T k t) (perp (unitVec (T.pl.xiN k t)))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T (k + 1) t - steerG η T k t) (perp (unitVec (T.pl.xiN k t)))))) *
            T.pl.childC k t -
          (inner ℝ (unitVec (T.pl.xiN k t))
            ((steerG η T (k + 1) t - steerG η T k t) (perp (unitVec (T.pl.xiN k t)))) /
            T.pl.psi0 (k + 1)) * T.pl.childC k t ^ 2))
        (Icc a' b') t ∧
      HasDerivWithinAt (fun t ↦ T.pl.khat k t / T.pl.khat k (T.pl.manStart (k + 1)))
        ((((inner ℝ (unitVec (T.pl.xiN k t))
              ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                Layer.shearCLM (T.pl.xi k t) + (MgradLayers T (k + 1) t - MgradLayers T k t))
                (perp (unitVec (T.pl.xiN k t)))) / T.pl.psi0 (k + 1)) *
              T.pl.childC k t -
            (((∑ l' ∈ Finset.range k,
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              (Reg.siteD T.pl l' t (perp (unitVec (T.pl.xiN k t)))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((MgradLayers T k t) (perp (unitVec (T.pl.xiN k t)))))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
                ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                  Layer.shearCLM (T.pl.xi k t) + (MgradLayers T (k + 1) t - MgradLayers T k t))
                  (perp (unitVec (T.pl.xiN k t)))))) *
          (T.pl.khat k t / T.pl.khat k (T.pl.manStart (k + 1)))) +
        deriv T.pl.ψ t *
        ((inner ℝ (unitVec (T.pl.xiN k t))
          ((steerG η T (k + 1) t - steerG η T k t) (perp (unitVec (T.pl.xiN k t)))) /
          T.pl.psi0 (k + 1)) * T.pl.childC k t -
            (inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T k t) (perp (unitVec (T.pl.xiN k t)))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T (k + 1) t - steerG η T k t) (perp (unitVec (T.pl.xiN k t)))))) *
          (T.pl.khat k t / T.pl.khat k (T.pl.manStart (k + 1))))
        (Icc a' b') t := by
  intro t ht
  obtain ⟨h1, h2, hC, hKh⟩ :=
    fan_step_slow_ring_s_unq_4_aux_riccati NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk a' b'
        ha' hb' hms t ht
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have htI : t ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) := ⟨ha'.trans_le ht.1, ht.2.trans_lt hb'⟩
  have htT : t < T.pl.Tstar := htI.2.trans (hSF.t_lt _)
  have ht0 : 0 < t :=
    lt_of_le_of_lt
        (by have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; exact this)
        htI.1
  have hxc := fan_step_slow_ring_s_unq_4_aux_xc_half NStar Cr Cg K hK χ₀ hχ η T hT hΘ k t htI htT
  have hdW : derivWithin T.pl.ψ (Ici 0) t = deriv T.pl.ψ t :=
    derivWithin_of_mem_nhds (Ici_mem_nhds ht0)
  have hMk : Msteer T k t = deriv T.pl.ψ t • steerG η T k t := by
    rw [Msteer_eq_ring NStar Cr Cg K hK χ₀ hχ η T hT k t ht0 htT hxc, hdW]
  have hMk1 : Msteer T (k + 1) t = deriv T.pl.ψ t • steerG η T (k + 1) t := by
    rw [Msteer_eq_ring NStar Cr Cg K hK χ₀ hχ η T hT (k + 1) t ht0 htT hxc, hdW]
  refine ⟨h1, h2, hC.congr_deriv ?_, hKh.congr_deriv ?_⟩ <;>
  · rw [Mgrad_split_ring, Mgrad_split_ring, hMk, hMk1]
    simp only [add_apply, sub_apply, smul_apply, inner_add_right,
      inner_sub_right, inner_smul_right]
    ring

/-- On the manoeuvre, `ψ' (1 + sk)` is the layer strain plus the manoeuvre term. -/
theorem fan_step_slow_ring_s_unq_4_aux_psiDot_man (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ ψref : ℝ → ℝ, ψref (T.pl.manStart (k + 1)) = T.pl.ψ (T.pl.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)),
        HasDerivWithinAt ψref (-(T.StrueR k t'))
          (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) t') ∧
      Tower.flatScheme.IsExcursion (T.pl.psi0 (k + 1)) (T.pl.Dsel k)
        (fun s ↦ T.pl.ψ (T.pl.ofSlow k s) - ψref (T.pl.ofSlow k s))
        (fun s ↦ T.pl.childC k (T.pl.ofSlow k s)) (T.pl.slow k (T.pl.t (k + 1))) ∧
      ∀ t ∈ Ioo (T.pl.manStart (k + 1)) (T.pl.t (k + 1)), ∀ dpe : ℝ,
        HasDerivAt (fun t' ↦ T.pl.ψ t' - ψref t') dpe t →
        deriv T.pl.ψ t * (1 + sk η T k t) =
          ((∑ l' ∈ Finset.range k, inner ℝ (unitVec (T.pl.xiN k t))
            ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
          inner ℝ (unitVec (T.pl.xiN k t)) ((MgradLayers T k t) (perp (unitVec (T.pl.xiN k t))))) +
            dpe := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨hc, hrun⟩ := hT.run k hk
  obtain ⟨ψref, h0, href, hex⟩ := hrun.manoeuvre
  refine ⟨ψref, h0, href, hex, fun t ht dpe hdpe ↦ ?_⟩
  have hms := hrun.tD_gt.1
  have htI : t ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) := ⟨hms.trans ht.1, ht.2⟩
  have htT : t < T.pl.Tstar := htI.2.trans (hSF.t_lt _)
  have ht0 : 0 < t :=
    lt_of_le_of_lt
        (by have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; exact this)
        htI.1
  have hr := (href t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hψ : HasDerivAt T.pl.ψ (deriv T.pl.ψ t) t :=
    (((hrun.smooth.differentiableOn (by simp)) t ⟨ht0.le, ht.2.le⟩).differentiableAt
      (Icc_mem_nhds ht0 ht.2)).hasDerivAt
  have huniq : dpe = deriv T.pl.ψ t - -(T.StrueR k t) := hdpe.unique (hψ.sub hr)
  have hA := fan_step_slow_ring_s_unq_4_aux_strueR_split NStar Cr Cg K hK χ₀ hχ η T hT hΘ
      hcore k hk t htI htT
  rw [huniq, hA]
  ring

/-- The Riccati equation of the child coefficient on an interval `[a', b']` inside the manoeuvre,
solved for the derivative. `ψ'` is eliminated through `ψref' = -StrueR` and the hypothesis that
`ψ - ψref` has derivative `Ps` plus `PC` times the derivative of the child coefficient, and the
denominator of the solved form is assumed nonzero. -/
theorem fan_step_slow_ring_s_unq_4_aux_riccati_solved (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (k : ℕ) (hk : 1 ≤ k) (a' b' : ℝ) (ha' : T.pl.t k < a') (hb' : b' < T.pl.t (k + 1))
    (hab : a' < b') (hms : T.pl.manStart (k + 1) ≤ a') (ψref Ps PC : ℝ → ℝ)
    (href : ∀ t' ∈ Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)),
      HasDerivWithinAt ψref (-(T.StrueR k t')) (Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1))) t')
    (hpeC : ∀ t ∈ Icc a' b', ∀ dC : ℝ, HasDerivWithinAt (T.pl.childC k) dC (Icc a' b') t →
      HasDerivWithinAt (fun t' ↦ T.pl.ψ t' - ψref t') (Ps t + PC t * dC) (Icc a' b') t)
    (hden : ∀ t ∈ Icc a' b', (1 + sk η T k t) -
      ((T.pl.psi0 (k + 1) *
            (inner ℝ (perp (unitVec (T.pl.xiN k t))) ((steerG η T k t) (unitVec (T.pl.xiN k t))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T (k + 1) t - steerG η T k t) (unitVec (T.pl.xiN k t))) +
              inner ℝ (unitVec (T.pl.xiN k t)) ((steerG η T k t) (perp (unitVec (T.pl.xiN k t))))) -
          ((inner ℝ (unitVec (T.pl.xiN k t)) ((steerG η T k t) (unitVec (T.pl.xiN k t))) +
            inner ℝ (unitVec (T.pl.xiN k t))
            ((steerG η T (k + 1) t - steerG η T k t) (unitVec (T.pl.xiN k t)))) -
            (inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T k t) (perp (unitVec (T.pl.xiN k t)))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T (k + 1) t - steerG η T k t) (perp (unitVec (T.pl.xiN k t)))))) *
            T.pl.childC k t -
          (inner ℝ (unitVec (T.pl.xiN k t))
            ((steerG η T (k + 1) t - steerG η T k t) (perp (unitVec (T.pl.xiN k t)))) /
            T.pl.psi0 (k + 1)) * T.pl.childC k t ^ 2)) * PC t ≠ 0) :
    ∀ t ∈ Icc a' b', HasDerivWithinAt (T.pl.childC k)
      ((((T.pl.psi0 (k + 1) *
            (((∑ l' ∈ Finset.range k,
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              (Reg.siteD T.pl l' t (unitVec (T.pl.xiN k t))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((MgradLayers T k t) (unitVec (T.pl.xiN k t))))) +
              T.conjFactor k t * T.pl.Omega k t +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
                ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                  Layer.shearCLM (T.pl.xi k t) + (MgradLayers T (k + 1) t - MgradLayers T k t))
                  (unitVec (T.pl.xiN k t))) +
              ((∑ l' ∈ Finset.range k, inner ℝ (unitVec (T.pl.xiN k t))
                (Reg.siteD T.pl l' t (perp (unitVec (T.pl.xiN k t)))) +
                inner ℝ (unitVec (T.pl.xiN k t))
                ((MgradLayers T k t) (perp (unitVec (T.pl.xiN k t))))))) -
          ((((∑ l' ∈ Finset.range k,
            inner ℝ (unitVec (T.pl.xiN k t)) (Reg.siteD T.pl l' t (unitVec (T.pl.xiN k t))) +
            inner ℝ (unitVec (T.pl.xiN k t)) ((MgradLayers T k t) (unitVec (T.pl.xiN k t))))) +
              inner ℝ (unitVec (T.pl.xiN k t))
                ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                  Layer.shearCLM (T.pl.xi k t) + (MgradLayers T (k + 1) t - MgradLayers T k t))
                  (unitVec (T.pl.xiN k t)))) -
            (((∑ l' ∈ Finset.range k,
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              (Reg.siteD T.pl l' t (perp (unitVec (T.pl.xiN k t)))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((MgradLayers T k t) (perp (unitVec (T.pl.xiN k t)))))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
                ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                  Layer.shearCLM (T.pl.xi k t) + (MgradLayers T (k + 1) t - MgradLayers T k t))
                  (perp (unitVec (T.pl.xiN k t)))))) *
            T.pl.childC k t -
          (inner ℝ (unitVec (T.pl.xiN k t))
              ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) •
                Layer.shearCLM (T.pl.xi k t) + (MgradLayers T (k + 1) t - MgradLayers T k t))
                (perp (unitVec (T.pl.xiN k t)))) / T.pl.psi0 (k + 1)) *
            T.pl.childC k t ^ 2)) * (1 + sk η T k t) +
          ((T.pl.psi0 (k + 1) *
            (inner ℝ (perp (unitVec (T.pl.xiN k t))) ((steerG η T k t) (unitVec (T.pl.xiN k t))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T (k + 1) t - steerG η T k t) (unitVec (T.pl.xiN k t))) +
              inner ℝ (unitVec (T.pl.xiN k t)) ((steerG η T k t) (perp (unitVec (T.pl.xiN k t))))) -
          ((inner ℝ (unitVec (T.pl.xiN k t)) ((steerG η T k t) (unitVec (T.pl.xiN k t))) +
            inner ℝ (unitVec (T.pl.xiN k t))
            ((steerG η T (k + 1) t - steerG η T k t) (unitVec (T.pl.xiN k t)))) -
            (inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T k t) (perp (unitVec (T.pl.xiN k t)))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T (k + 1) t - steerG η T k t) (perp (unitVec (T.pl.xiN k t)))))) *
            T.pl.childC k t -
          (inner ℝ (unitVec (T.pl.xiN k t))
            ((steerG η T (k + 1) t - steerG η T k t) (perp (unitVec (T.pl.xiN k t)))) /
            T.pl.psi0 (k + 1)) * T.pl.childC k t ^ 2)) * (Ps t -
            (-((∑ l' ∈ Finset.range k,
              inner ℝ (unitVec (T.pl.xiN k t))
              ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
          inner ℝ (unitVec (T.pl.xiN k t))
            ((MgradLayers T k t) (perp (unitVec (T.pl.xiN k t)))))))) /
          ((1 + sk η T k t) - ((T.pl.psi0 (k + 1) *
            (inner ℝ (perp (unitVec (T.pl.xiN k t))) ((steerG η T k t) (unitVec (T.pl.xiN k t))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T (k + 1) t - steerG η T k t) (unitVec (T.pl.xiN k t))) +
              inner ℝ (unitVec (T.pl.xiN k t)) ((steerG η T k t) (perp (unitVec (T.pl.xiN k t))))) -
          ((inner ℝ (unitVec (T.pl.xiN k t)) ((steerG η T k t) (unitVec (T.pl.xiN k t))) +
            inner ℝ (unitVec (T.pl.xiN k t))
            ((steerG η T (k + 1) t - steerG η T k t) (unitVec (T.pl.xiN k t)))) -
            (inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T k t) (perp (unitVec (T.pl.xiN k t)))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T (k + 1) t - steerG η T k t) (perp (unitVec (T.pl.xiN k t)))))) *
            T.pl.childC k t -
          (inner ℝ (unitVec (T.pl.xiN k t))
            ((steerG η T (k + 1) t - steerG η T k t) (perp (unitVec (T.pl.xiN k t)))) /
            T.pl.psi0 (k + 1)) * T.pl.childC k t ^ 2)) * PC t))
      (Icc a' b') t := by
  intro t ht
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨hc, hrun⟩ := hT.run k hk
  obtain ⟨-, -, hC, -⟩ := fan_step_slow_ring_s_unq_4_aux_riccati_split NStar Cr Cg K hK χ₀ hχ η T hT
      hΘ hcore k hk a' b' ha' hb' hms t ht
  have htI : t ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) := ⟨ha'.trans_le ht.1, ht.2.trans_lt hb'⟩
  have htT : t < T.pl.Tstar := htI.2.trans (hSF.t_lt _)
  have ht0 : 0 < t :=
    lt_of_le_of_lt
        (by have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; exact this)
        htI.1
  have hU := uniqueDiffOn_Icc hab
  have hψ : HasDerivWithinAt T.pl.ψ (deriv T.pl.ψ t) (Icc a' b') t :=
    (((hrun.smooth.differentiableOn (by simp)) t ⟨ht0.le, ht.2.trans hb'.le⟩).differentiableAt
      (Icc_mem_nhds ht0 (ht.2.trans_lt hb'))).hasDerivAt.hasDerivWithinAt
  have hr : HasDerivWithinAt ψref (-(T.StrueR k t)) (Icc a' b') t :=
    (href t ⟨hms.trans ht.1, ht.2.trans hb'.le⟩).mono (Icc_subset_Icc hms hb'.le)
  have h1 := hpeC t ht _ hC
  have h2 := hψ.sub hr
  have heq := (h1.derivWithin (hU t ht)).symm.trans (h2.derivWithin (hU t ht))
  have hA := fan_step_slow_ring_s_unq_4_aux_strueR_split NStar Cr Cg K hK χ₀ hχ η T hT hΘ
      hcore k hk t htI htT
  rw [hA] at heq
  refine hC.congr_deriv ?_
  rw [eq_div_iff (hden t ht)]
  linear_combination (-((T.pl.psi0 (k + 1) *
            (inner ℝ (perp (unitVec (T.pl.xiN k t))) ((steerG η T k t) (unitVec (T.pl.xiN k t))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T (k + 1) t - steerG η T k t) (unitVec (T.pl.xiN k t))) +
              inner ℝ (unitVec (T.pl.xiN k t)) ((steerG η T k t) (perp (unitVec (T.pl.xiN k t))))) -
          ((inner ℝ (unitVec (T.pl.xiN k t)) ((steerG η T k t) (unitVec (T.pl.xiN k t))) +
            inner ℝ (unitVec (T.pl.xiN k t))
            ((steerG η T (k + 1) t - steerG η T k t) (unitVec (T.pl.xiN k t)))) -
            (inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T k t) (perp (unitVec (T.pl.xiN k t)))) +
              inner ℝ (perp (unitVec (T.pl.xiN k t)))
              ((steerG η T (k + 1) t - steerG η T k t) (perp (unitVec (T.pl.xiN k t)))))) *
            T.pl.childC k t -
          (inner ℝ (unitVec (T.pl.xiN k t))
            ((steerG η T (k + 1) t - steerG η T k t) (perp (unitVec (T.pl.xiN k t)))) /
            T.pl.psi0 (k + 1)) * T.pl.childC k t ^ 2))) * heq

/-- `|⟨v, E w⟩| ≤ 4 ε` for coordinate vectors `v`, `w` with coefficients at most 1 when every entry
of `E` is at most `ε`. -/
private theorem fan_step_slow_ring_s_unq_4_aux_Gpair0 (E : R2 →L[ℝ] R2) (a b c d ε : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) (hE : ∀ i j : Fin 2, |inner ℝ (e i) (E (e j))| ≤ ε) :
    |inner ℝ (a • e 0 + b • e 1) (E (c • e 0 + d • e 1))| ≤ 4 * ε := by
  have hexp : inner ℝ (a • e 0 + b • e 1) (E (c • e 0 + d • e 1)) =
      a * (c * inner ℝ (e 0) (E (e 0))) + a * (d * inner ℝ (e 0) (E (e 1))) +
        b * (c * inner ℝ (e 1) (E (e 0))) + b * (d * inner ℝ (e 1) (E (e 1))) := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]; ring
  have h1 : ∀ (x y z : ℝ), |x| ≤ 1 → |y| ≤ 1 → |z| ≤ ε → |x * (y * z)| ≤ ε :=
    fun x y z hx hy hz ↦ by
    rw [abs_mul, abs_mul]
    calc |x| * (|y| * |z|) ≤ 1 * (1 * ε) :=
          mul_le_mul hx (mul_le_mul hy hz (abs_nonneg _) zero_le_one)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = ε := by ring
  rw [hexp]
  calc |a * (c * inner ℝ (e 0) (E (e 0))) + a * (d * inner ℝ (e 0) (E (e 1))) +
          b * (c * inner ℝ (e 1) (E (e 0))) + b * (d * inner ℝ (e 1) (E (e 1)))|
      ≤ |a * (c * inner ℝ (e 0) (E (e 0))) + a * (d * inner ℝ (e 0) (E (e 1))) +
          b * (c * inner ℝ (e 1) (E (e 0)))| + |b * (d * inner ℝ (e 1) (E (e 1)))| := abs_add_le _ _
    _ ≤ |a * (c * inner ℝ (e 0) (E (e 0))) + a * (d * inner ℝ (e 0) (E (e 1)))| +
          |b * (c * inner ℝ (e 1) (E (e 0)))| + |b * (d * inner ℝ (e 1) (E (e 1)))| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |a * (c * inner ℝ (e 0) (E (e 0)))| + |a * (d * inner ℝ (e 0) (E (e 1)))| +
          |b * (c * inner ℝ (e 1) (E (e 0)))| + |b * (d * inner ℝ (e 1) (E (e 1)))| :=
        add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ ε + ε + ε + ε :=
      add_le_add (add_le_add (add_le_add (h1 _ _ _ ha hc (hE 0 0)) (h1 _ _ _ ha hd (hE 0 1)))
        (h1 _ _ _ hb hc (hE 1 0))) (h1 _ _ _ hb hd (hE 1 1))
    _ = 4 * ε := by ring

/-- Weighted bound on the steering deviation `steerG` read in the frame of the wave vector of layer
`k`. -/
private theorem fan_step_slow_ring_s_unq_4_aux_Gframe (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (k l n : ℕ)
    {ms b' M CG : ℝ}
    (hmb : ms < b') (hWϖ : Kit.Weight.SubMult M (fun i ↦ T.pl.varpiS k ^ i))
    (hϖ0 : 1 ≤ T.pl.varpiS k ^ 0) (hM0 : 0 ≤ M)
    (hne : ∀ s ∈ Icc ms b', T.pl.xiN k s ≠ 0)
    (hτC : ContDiffOn ℝ ∞ (T.pl.tauTilt k) (Icc ms b'))
    (hτM : Kit.Weight.Bdd M (fun i ↦ T.pl.varpiS k ^ i) n (T.pl.tauTilt k) (Icc ms b'))
    (hGC : ContDiffOn ℝ ∞ (fun s ↦ steerG η T l s) (Icc ms b'))
    (hG0 : ∀ s ∈ Icc ms b', ∀ i j : Fin 2, |inner ℝ (e i) ((steerG η T l s) (e j))| ≤ 1e-12)
    (hGe : ∀ i j : Fin 2, Kit.Weight.Bdd (CG * T.pl.psi0 (k + 1) * T.pl.varpiS k)
      (fun i ↦ T.pl.varpiS k ^ i) n
      (fun s ↦ inner ℝ (e i) ((steerG η T l s) (e j))) (Icc ms b')) :
    (ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (unitVec (T.pl.xiN k s))
      ((steerG η T l s) (unitVec (T.pl.xiN k s)))) (Icc ms b') ∧
      (∀ s ∈ Icc ms b', |inner ℝ (unitVec (T.pl.xiN k s))
        ((steerG η T l s) (unitVec (T.pl.xiN k s)))| ≤ 4e-12) ∧
      Kit.Weight.Bdd (4 * 4 ^ n * M ^ 2 * ((M + 1) ^ 2 * (2 ^ n * M * (M ^ 2 + 1) + 1) ^ n) ^ 2 *
        (CG * T.pl.psi0 (k + 1) * T.pl.varpiS k))
        (fun i ↦ T.pl.varpiS k ^ i) n
        (fun s ↦ inner ℝ (unitVec (T.pl.xiN k s)) ((steerG η T l s) (unitVec (T.pl.xiN k s))))
          (Icc ms b')) ∧
    (ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (unitVec (T.pl.xiN k s))
      ((steerG η T l s) (perp (unitVec (T.pl.xiN k s))))) (Icc ms b') ∧
      (∀ s ∈ Icc ms b', |inner ℝ (unitVec (T.pl.xiN k s))
        ((steerG η T l s) (perp (unitVec (T.pl.xiN k s))))| ≤ 4e-12) ∧
      Kit.Weight.Bdd (4 * 4 ^ n * M ^ 2 * ((M + 1) ^ 2 * (2 ^ n * M * (M ^ 2 + 1) + 1) ^ n) ^ 2 *
        (CG * T.pl.psi0 (k + 1) * T.pl.varpiS k))
        (fun i ↦ T.pl.varpiS k ^ i) n
        (fun s ↦ inner ℝ (unitVec (T.pl.xiN k s))
          ((steerG η T l s) (perp (unitVec (T.pl.xiN k s))))) (Icc ms b')) ∧
    (ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (perp (unitVec (T.pl.xiN k s)))
      ((steerG η T l s) (unitVec (T.pl.xiN k s)))) (Icc ms b') ∧
      (∀ s ∈ Icc ms b', |inner ℝ (perp (unitVec (T.pl.xiN k s)))
        ((steerG η T l s) (unitVec (T.pl.xiN k s)))| ≤ 4e-12) ∧
      Kit.Weight.Bdd (4 * 4 ^ n * M ^ 2 * ((M + 1) ^ 2 * (2 ^ n * M * (M ^ 2 + 1) + 1) ^ n) ^ 2 *
        (CG * T.pl.psi0 (k + 1) * T.pl.varpiS k))
        (fun i ↦ T.pl.varpiS k ^ i) n
        (fun s ↦ inner ℝ (perp (unitVec (T.pl.xiN k s)))
          ((steerG η T l s) (unitVec (T.pl.xiN k s)))) (Icc ms b')) ∧
    (ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (perp (unitVec (T.pl.xiN k s)))
      ((steerG η T l s) (perp (unitVec (T.pl.xiN k s))))) (Icc ms b') ∧
      (∀ s ∈ Icc ms b', |inner ℝ (perp (unitVec (T.pl.xiN k s)))
        ((steerG η T l s) (perp (unitVec (T.pl.xiN k s))))| ≤ 4e-12) ∧
      Kit.Weight.Bdd (4 * 4 ^ n * M ^ 2 * ((M + 1) ^ 2 * (2 ^ n * M * (M ^ 2 + 1) + 1) ^ n) ^ 2 *
        (CG * T.pl.psi0 (k + 1) * T.pl.varpiS k))
        (fun i ↦ T.pl.varpiS k ^ i) n
        (fun s ↦ inner ℝ (perp (unitVec (T.pl.xiN k s)))
          ((steerG η T l s) (perp (unitVec (T.pl.xiN k s))))) (Icc ms b')) := by
  have hframe : ∀ s ∈ Icc ms b', unitVec (T.pl.xiN k s) = (-Real.sin (T.pl.tauTilt k s)) • e 0 +
      Real.cos (T.pl.tauTilt k s) • e 1 :=
    fun s hs ↦ (fan_frame T.pl k k s (hne s hs) (hne s hs) 0).1
  have hframeP : ∀ s ∈ Icc ms b', perp (unitVec (T.pl.xiN k s)) =
      (-Real.cos (T.pl.tauTilt k s)) • e 0 + (-Real.sin (T.pl.tauTilt k s)) • e 1 := by
    intro s hs; rw [hframe s hs]; exact (fan_step_slow_aux_pq_frame 0 (T.pl.tauTilt k s)).2.2
  have huC : ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.pl.xiN k s)) (Icc ms b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦
        ((-Real.sin (T.pl.tauTilt k s)) • e 0 + Real.cos (T.pl.tauTilt k s) • e 1 : R2))
        (Icc ms b') :=
      (((Real.contDiff_sin.comp_contDiffOn hτC).neg.smul contDiffOn_const).add
        ((Real.contDiff_cos.comp_contDiffOn hτC).smul contDiffOn_const))
    exact h.congr hframe
  have hpC : ContDiffOn ℝ ∞ (fun s ↦ perp (unitVec (T.pl.xiN k s))) (Icc ms b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦ Jop (unitVec (T.pl.xiN k s))) (Icc ms b') :=
      Jop.contDiff.comp_contDiffOn huC
    exact h.congr fun s _ ↦ (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _).symm
  have hentC : ∀ i j : Fin 2,
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i) ((steerG η T l s) (e j))) (Icc ms b') :=
    fun i j ↦ contDiffOn_const.inner ℝ (hGC.clm_apply contDiffOn_const)
  have hpairC : ∀ (v w : ℝ → R2), ContDiffOn ℝ ∞ v (Icc ms b') → ContDiffOn ℝ ∞ w (Icc ms b') →
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (v s) ((steerG η T l s) (w s))) (Icc ms b') :=
    fun v w hv hw ↦ hv.inner ℝ (hGC.clm_apply hw)
  obtain ⟨a_uu, a_up, a_pu, a_pp⟩ :=
    fan_step_slow_aux_frameE (E := fun s ↦ steerG η T l s) hmb hWϖ hϖ0 hM0 hτC hentC hτM hGe
  have cong :=
    fun {F : ℝ} {f₁ f₂ : ℝ → ℝ} (hF : Kit.Weight.Bdd F (fun i ↦ T.pl.varpiS k ^ i) n f₁ (Icc ms b'))
      (hfg : ∀ x ∈ Icc ms b', f₁ x = f₂ x) ↦ fan_step_slow_aux_bdd_congr hF hfg
  have h0 : ∀ s ∈ Icc ms b', ∀ (a₁ b₁ c₁ d₁ : ℝ), |a₁| ≤ 1 → |b₁| ≤ 1 → |c₁| ≤ 1 → |d₁| ≤ 1 →
      |inner ℝ (a₁ • e 0 + b₁ • e 1) ((steerG η T l s) (c₁ • e 0 + d₁ • e 1))| ≤ 4e-12 :=
    fun s hs a₁ b₁ c₁ d₁ ha hb hc hd ↦
      (fan_step_slow_ring_s_unq_4_aux_Gpair0 (steerG η T l s) a₁ b₁ c₁ d₁ _
          ha hb hc hd (hG0 s hs)).trans (by norm_num)
  have hs1 : ∀ x : ℝ, |-Real.sin x| ≤ 1 := fun x ↦ by rw [abs_neg]; exact Real.abs_sin_le_one x
  have hc1 : ∀ x : ℝ, |Real.cos x| ≤ 1 := fun x ↦ Real.abs_cos_le_one x
  have hc1' : ∀ x : ℝ, |-Real.cos x| ≤ 1 := fun x ↦ by rw [abs_neg]; exact Real.abs_cos_le_one x
  refine ⟨⟨hpairC _ _ huC huC, fun s hs ↦ ?_, cong a_uu fun x hx ↦ by rw [hframe x hx]⟩,
    ⟨hpairC _ _ huC hpC, fun s hs ↦ ?_, cong a_up fun x hx ↦ by rw [hframeP x hx, hframe x hx]⟩,
    ⟨hpairC _ _ hpC huC, fun s hs ↦ ?_, cong a_pu fun x hx ↦ by rw [hframeP x hx, hframe x hx]⟩,
    ⟨hpairC _ _ hpC hpC, fun s hs ↦ ?_, cong a_pp fun x hx ↦ by rw [hframeP x hx]⟩⟩
  · rw [hframe s hs]; exact h0 s hs _ _ _ _ (hs1 _) (hc1 _) (hs1 _) (hc1 _)
  · rw [hframeP s hs, hframe s hs]; exact h0 s hs _ _ _ _ (hs1 _) (hc1 _) (hc1' _) (hs1 _)
  · rw [hframeP s hs, hframe s hs]; exact h0 s hs _ _ _ _ (hc1' _) (hs1 _) (hs1 _) (hc1 _)
  · rw [hframeP s hs]; exact h0 s hs _ _ _ _ (hc1' _) (hs1 _) (hc1' _) (hs1 _)

/-- Weighted bound on the steering strain coefficient `sk`. -/
theorem fan_step_slow_ring_s_unq_4_aux_Gk (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (k n : ℕ)
    {ms b' M CG : ℝ}
    (hmb : ms < b') (hWϖ : Kit.Weight.SubMult M (fun i ↦ T.pl.varpiS k ^ i))
    (hM0 : 0 ≤ M)
    (hne : ∀ s ∈ Icc ms b', T.pl.xiN k s ≠ 0)
    (hτC : ContDiffOn ℝ ∞ (T.pl.tauTilt k) (Icc ms b'))
    (hτM : Kit.Weight.Bdd M (fun i ↦ T.pl.varpiS k ^ i) n (T.pl.tauTilt k) (Icc ms b'))
    (hGC : ContDiffOn ℝ ∞ (fun s ↦ steerG η T k s) (Icc ms b'))
    (hG0 : ∀ s ∈ Icc ms b', ∀ i j : Fin 2, |inner ℝ (e i) ((steerG η T k s) (e j))| ≤ 1e-12)
    (hGe : ∀ i j : Fin 2, Kit.Weight.Bdd (CG * T.pl.psi0 (k + 1) * T.pl.varpiS k)
      (fun i ↦ T.pl.varpiS k ^ i) n
      (fun s ↦ inner ℝ (e i) ((steerG η T k s) (e j))) (Icc ms b')) :
    ContDiffOn ℝ ∞ (fun s ↦ -inner ℝ (unitVec (T.pl.xiN k s))
      ((steerG η T k s) (perp (unitVec (T.pl.xiN k s))))) (Icc ms b') ∧
    (∀ s ∈ Icc ms b', |-inner ℝ (unitVec (T.pl.xiN k s))
      ((steerG η T k s) (perp (unitVec (T.pl.xiN k s))))| ≤ 4e-12) ∧
    Kit.Weight.Bdd (4 * 4 ^ n * M ^ 2 * ((M + 1) ^ 2 * (2 ^ n * M * (M ^ 2 + 1) + 1) ^ n) ^ 2 *
      (CG * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun i ↦ T.pl.varpiS k ^ i) n
      (fun s ↦ -inner ℝ (unitVec (T.pl.xiN k s)) ((steerG η T k s) (perp (unitVec (T.pl.xiN k s)))))
        (Icc ms b') := by
  have hϖ0 : 1 ≤ T.pl.varpiS k ^ 0 := by rfl
  obtain ⟨-, ⟨hC, h0, hB⟩, -, -⟩ :=
    fan_step_slow_ring_s_unq_4_aux_Gframe η T k k n hmb hWϖ hϖ0 hM0 hne hτC hτM hGC hG0 hGe
  refine ⟨hC.neg, fun s hs ↦ by rw [abs_neg]; exact h0 s hs, fun m hm x hx ↦ ?_⟩
  rw [iteratedDerivWithin_fun_neg, abs_neg]; exact hB m hm x hx

/-- `1 / (1 + f)` is smooth, bounded by 2 and has weighted bounds when `f` is small. -/
theorem fan_step_slow_ring_s_unq_4_aux_Ginv {K F Q R : ℝ} {W : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ}
    {a b : ℝ} (hab : a < b)
    (hW : Kit.Weight.SubMult K W) (hW0 : 1 ≤ W 0) (hfC : ContDiffOn ℝ ∞ f (Icc a b))
    (hf0 : ∀ x ∈ Icc a b, |f x| ≤ 1 / 2) (hF : Kit.Weight.Bdd F W n f (Icc a b)) (hFQ : F + 1 ≤ Q)
    (hR : ∀ (W : ℕ → ℝ), Kit.Weight.SubMult K W → 1 ≤ W 0 → ∀ (a b : ℝ), a < b →
      ∀ (q : ℝ → ℝ), ContDiffOn ℝ ∞ q (Icc a b) →
      (∀ x ∈ Icc a b, (1 / 2 : ℝ) ≤ |q x|) → Kit.Weight.Bdd Q W n q (Icc a b) →
      Kit.Weight.Bdd R W n (fun x ↦ (q x)⁻¹) (Icc a b)) :
    ContDiffOn ℝ ∞ (fun x ↦ (1 + f x)⁻¹) (Icc a b) ∧ (∀ x ∈ Icc a b, 1 + f x ≠ 0) ∧
    (∀ x ∈ Icc a b, |(1 + f x)⁻¹| ≤ 2) ∧ Kit.Weight.Bdd R W n (fun x ↦ (1 + f x)⁻¹) (Icc a b) := by
  have hlo : ∀ x ∈ Icc a b, (1 / 2 : ℝ) ≤ |1 + f x| := fun x hx ↦ by grind
  have hne : ∀ x ∈ Icc a b, 1 + f x ≠ 0 := fun x hx h ↦ by grind
  have h1C : ContDiffOn ℝ ∞ (fun x ↦ 1 + f x) (Icc a b) := contDiffOn_const.add hfC
  have hpos : ∀ i, 0 < W i := fun i ↦ hW.pos i
  have h1B : Kit.Weight.Bdd Q W n (fun x ↦ 1 + f x) (Icc a b) := by
    have h := fan_step_slow_aux_bdd_add_const (c := (1 : ℝ)) hF hpos hW0
    rw [abs_one] at h
    exact h.mono le_rfl hFQ hW
  refine ⟨h1C.inv hne, hne, fun x hx ↦ ?_, hR W hW hW0 a b hab _ h1C hlo h1B⟩
  rw [abs_inv]
  calc |1 + f x|⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (hlo x hx)
    _ = 2 := by norm_num

/-- Weighted bounds on `ψ'` from the identity `ψ' (1 + g) = -SDL + Πs + ΠC dC`. -/
theorem fan_step_slow_ring_s_unq_4_aux_GpsiDot_rows {M R F_S F_s F_C F_d : ℝ}
    {W : ℕ → ℝ} {n : ℕ}
    (dψ g₁ SDL Pis PiC dC : ℝ → ℝ) {a b : ℝ} (hab : a < b) (hW : Kit.Weight.SubMult M W)
    (hinvC : ContDiffOn ℝ ∞ (fun u ↦ (1 + g₁ u)⁻¹) (Icc a b)) (hne : ∀ u ∈ Icc a b, 1 + g₁ u ≠ 0)
    (hRinv : Kit.Weight.Bdd R W n (fun u ↦ (1 + g₁ u)⁻¹) (Icc a b))
    (hSC : ContDiffOn ℝ ∞ SDL (Icc a b)) (hsC : ContDiffOn ℝ ∞ Pis (Icc a b))
    (hCC : ContDiffOn ℝ ∞ PiC (Icc a b)) (hdC : ContDiffOn ℝ ∞ dC (Icc a b))
    (hS : Kit.Weight.Bdd F_S W n SDL (Icc a b)) (hs : Kit.Weight.Bdd F_s W n Pis (Icc a b))
    (hC : Kit.Weight.Bdd F_C W n PiC (Icc a b)) (hd : Kit.Weight.Bdd F_d W n dC (Icc a b))
    (hid : ∀ u ∈ Icc a b, dψ u * (1 + g₁ u) = -SDL u + Pis u + PiC u * dC u) :
    Kit.Weight.Bdd (2 ^ n * M * (F_S + F_s + 2 ^ n * M * F_C * F_d) * R) W n dψ (Icc a b) := by
  have le_top' : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hnegS : Kit.Weight.Bdd F_S W n (fun u ↦ -SDL u) (Icc a b) := fun m hm x hx ↦ by
    rw [iteratedDerivWithin_fun_neg, abs_neg]; exact hS m hm x hx
  have hprod := Kit.Weight.Bdd.mul hab hW (hCC.of_le le_top') (hdC.of_le le_top') hC hd
  have hsum1 := Kit.Weight.Bdd.add hab (hSC.neg.of_le le_top') (hsC.of_le le_top') hnegS hs
  have hnum := Kit.Weight.Bdd.add hab ((hSC.neg.add hsC).of_le le_top')
      ((hCC.mul hdC).of_le le_top') hsum1 hprod
  have hq := Kit.Weight.Bdd.mul hab hW (((hSC.neg.add hsC).add (hCC.mul hdC)).of_le le_top')
      (hinvC.of_le le_top') hnum hRinv
  refine fan_err_exceptional_aux_G_congr (fun u hu ↦ ?_) hq
  change dψ u = (-SDL u + Pis u + PiC u * dC u) * (1 + g₁ u)⁻¹
  rw [← hid u hu, mul_assoc, mul_inv_cancel₀ (hne u hu), mul_one]

/-- Weighted bounds for a product with a factor whose derivatives are bounded. -/
private theorem fan_step_slow_ring_s_unq_4_aux_GBdd_mul_abs {F G L : ℝ} {W : ℕ → ℝ}
    {n : ℕ} {f g₁ : ℝ → ℝ}
    {a b : ℝ} (hab : a < b)
    (hWpos : ∀ i, 0 < W i) (hWfl : ∀ m ≤ n, ∀ i ≤ m, W (m - i) ≤ L * W m) (hF0 : 0 ≤ F)
    (hf : ContDiffOn ℝ n f (Icc a b)) (hg : ContDiffOn ℝ n g₁ (Icc a b))
    (hFabs : ∀ i ≤ n, ∀ x ∈ Icc a b, |iteratedDerivWithin i f (Icc a b) x| ≤ F)
    (hG : Kit.Weight.Bdd G W n g₁ (Icc a b)) :
    Kit.Weight.Bdd (2 ^ n * L * F * G) W n (fun x ↦ f x * g₁ x) (Icc a b) := by
  intro m hm x hx
  have hU := uniqueDiffOn_Icc hab
  have hG0 : 0 ≤ G :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hG 0 (Nat.zero_le _) x hx)) (hWpos 0)
  have hL1 : 1 ≤ L := by
    have h := hWfl 0 (Nat.zero_le _) 0 le_rfl
    rw [Nat.sub_zero] at h
    exact one_le_of_le_mul_right₀ (hWpos 0) (by linarith)
  have h := norm_iteratedFDerivWithin_mul_le (hf.of_le (by exact_mod_cast hm))
      (hg.of_le (by exact_mod_cast hm)) hU hx
    (n := m) le_rfl
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs] at h
  refine h.trans ?_
  calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f (Icc a b) x‖ *
        ‖iteratedFDerivWithin ℝ (m - i) g₁ (Icc a b) x‖
      ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * F * (G * (L * W m)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
            norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have e1 := hFabs i (hi'.trans hm) x hx
        have e2 := hG (m - i) ((Nat.sub_le m i).trans hm) x hx
        have e3 : G * W (m - i) ≤ G * (L * W m) := mul_le_mul_of_nonneg_left (hWfl m hm i hi') hG0
        have : 0 ≤ (m.choose i : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left e1 this) (e2.trans e3) (abs_nonneg _)
            (mul_nonneg this hF0)
    _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * (F * (G * (L * W m))) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 2 ^ m * L * F * G * W m := by
        rw [show (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) =
            2 ^ m by exact_mod_cast Nat.sum_range_choose m]
        ring
    _ ≤ 2 ^ n * L * F * G * W m := by
        have : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hm
        have := hWpos m
        have : 0 ≤ L := by linarith
        gcongr

/-- Weighted bounds on the entries of the node correction `Mgrad` from those of its layer part and
of ψ'. -/
theorem fan_step_slow_ring_s_unq_4_aux_GMsplit_rows_floor (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (l n : ℕ) (dψ : ℝ → ℝ)
    {W : ℕ → ℝ} {ms b' L FL FG Pψ : ℝ} (hmb : ms < b') (hWpos : ∀ i, 0 < W i)
    (hWfl : ∀ m ≤ n, ∀ i ≤ m, W (m - i) ≤ L * W m)
    (hsplit : ∀ u ∈ Icc ms b', Mgrad T l u = MgradLayers T l u + dψ u • steerG η T l u)
    (hLC : ContDiffOn ℝ ∞ (fun s ↦ MgradLayers T l s) (Icc ms b'))
    (hLe : ∀ i j : Fin 2, Kit.Weight.Bdd FL W n (fun s ↦
      inner ℝ (e i) ((MgradLayers T l s) (e j))) (Icc ms b'))
    (hGC : ContDiffOn ℝ ∞ (fun s ↦ steerG η T l s) (Icc ms b'))
    (hGe : ∀ i j : Fin 2, Kit.Weight.Bdd FG W n (fun s ↦
      inner ℝ (e i) ((steerG η T l s) (e j))) (Icc ms b'))
    (hdψC : ContDiffOn ℝ ∞ dψ (Icc ms b')) (hPψ : 0 ≤ Pψ)
    (hdψ : ∀ j ≤ n, ∀ x ∈ Icc ms b', |iteratedDerivWithin j dψ (Icc ms b') x| ≤ Pψ) :
    ContDiffOn ℝ ∞ (fun s ↦ Mgrad T l s) (Icc ms b') ∧
    ∀ i j : Fin 2, Kit.Weight.Bdd (FL + 2 ^ n * L * Pψ * FG) W n (fun s ↦
      inner ℝ (e i) ((Mgrad T l s) (e j))) (Icc ms b') := by
  have le_top' : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hsumC : ContDiffOn ℝ ∞ (fun s ↦ MgradLayers T l s + dψ s • steerG η T l s) (Icc ms b') :=
    hLC.add (hdψC.smul hGC)
  have hMC : ContDiffOn ℝ ∞ (fun s ↦ Mgrad T l s) (Icc ms b') := hsumC.congr fun s hs ↦ hsplit s hs
  have hentC : ∀ (X : ℝ → (R2 →L[ℝ] R2)), ContDiffOn ℝ ∞ X (Icc ms b') →
      ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i) (X s (e j))) (Icc ms b') :=
    fun X hX i j ↦ contDiffOn_const.inner ℝ (hX.clm_apply contDiffOn_const)
  refine ⟨hMC, fun i j ↦ ?_⟩
  have hpt : ∀ s ∈ Icc ms b', inner ℝ (e i) ((Mgrad T l s) (e j)) =
      inner ℝ (e i) ((MgradLayers T l s) (e j)) +
        dψ s * inner ℝ (e i) ((steerG η T l s) (e j)) := by
    intro s hs
    rw [hsplit s hs, add_apply, smul_apply, inner_add_right, real_inner_smul_right]
  have hprod := fan_step_slow_ring_s_unq_4_aux_GBdd_mul_abs hmb hWpos hWfl hPψ (hdψC.of_le le_top')
    ((hentC _ hGC i j).of_le le_top') hdψ (hGe i j)
  have hsum := Kit.Weight.Bdd.add hmb ((hentC _ hLC i j).of_le le_top')
      ((hdψC.mul (hentC _ hGC i j)).of_le le_top') (hLe i j) hprod
  refine fan_err_exceptional_aux_G_congr hpt ?_
  refine fun m hm x hx ↦ (hsum m hm x hx).trans (le_of_eq ?_)
  ring

/-- Bootstrapping weighted bounds along an ODE `x' = Φ` one order at a time. -/
private theorem fan_step_slow_ring_s_unq_4_aux_odeW (X : ℝ) (hX : 0 ≤ X) (G : ℕ → ℝ → ℝ) (n : ℕ) :
    ∃ R : ℝ, X ≤ R ∧ ∀ (K : ℝ) (W : ℕ → ℝ), Kit.Weight.SubMult K W → 1 ≤ W 0 → ∀ (a b : ℝ), a < b →
    ∀ (x Φ : ℝ → ℝ),
      (∀ t ∈ Icc a b, HasDerivWithinAt x (Φ t) (Icc a b) t) → (∀ t ∈ Icc a b, |x t| ≤ X) →
      (∀ m ≤ n, ∀ F, X ≤ F → Kit.Weight.Bdd F W m x (Icc a b) →
        Kit.Weight.Bdd (G m F) (fun i ↦ W (i + 1)) m Φ (Icc a b)) →
      Kit.Weight.Bdd R W (n + 1) x (Icc a b) := by
  induction n with
  | zero =>
    refine ⟨max X (G 0 X), le_max_left _ _, ?_⟩
    intro K W hW hW0 a b hab x Φ hx hx0 hstep
    have hx0' : Kit.Weight.Bdd X W 0 x (Icc a b) := by
      intro m hm t ht; have : m = 0 := by omega
      subst this; simpa using (hx0 t ht).trans (le_mul_of_one_le_right hX hW0)
    have r := hstep 0 le_rfl X le_rfl hx0'
    exact Kit.Weight.Bdd.of_deriv hab hx
      (fun i hi t ht ↦ (r i hi t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hW.pos _).le))
      (fun t ht ↦ ((hx0 t ht).trans (le_mul_of_one_le_right hX hW0)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hW.pos 0).le))
  | succ n ih =>
    obtain ⟨Rn, hXR, hRn⟩ := ih
    refine ⟨max Rn (G (n + 1) Rn), hXR.trans (le_max_left _ _), ?_⟩
    intro K W hW hW0 a b hab x Φ hx hx0 hstep
    have hxn := hRn K W hW hW0 a b hab x Φ hx hx0 (fun m hm F hF hB ↦ hstep m (by omega) F hF hB)
    have r := hstep (n + 1) le_rfl Rn hXR hxn
    exact Kit.Weight.Bdd.of_deriv hab hx
      (fun i hi t ht ↦ (r i hi t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hW.pos _).le))
      (fun t ht ↦ ((hx0 t ht).trans ((le_mul_of_one_le_right hX hW0).trans
        (mul_le_mul_of_nonneg_right hXR (hW.pos 0).le))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hW.pos 0).le))

/-- Weighted bounds on the right-hand side of the child coefficient equation. -/
theorem fan_step_slow_ring_s_unq_4_aux_Gfront_C_rows (M X H Fs : ℝ) (hX : 0 ≤ X)
    (KP KD : ℕ → ℝ → ℝ) (n : ℕ) :
    ∃ R R' : ℝ, X ≤ R ∧ ∀ (W : ℕ → ℝ), Kit.Weight.SubMult M W → 1 ≤ W 0 →
      ∀ (a b : ℝ), a < b → ∀ (C f0 g0 h0 fq gq hq sg s Ps Dinv : ℝ → ℝ),
      ContDiffOn ℝ ∞ C (Icc a b) → ContDiffOn ℝ ∞ f0 (Icc a b) → ContDiffOn ℝ ∞ g0 (Icc a b) →
      ContDiffOn ℝ ∞ h0 (Icc a b) →
      ContDiffOn ℝ ∞ fq (Icc a b) → ContDiffOn ℝ ∞ gq (Icc a b) → ContDiffOn ℝ ∞ hq (Icc a b) →
      ContDiffOn ℝ ∞ sg (Icc a b) →
      ContDiffOn ℝ ∞ s (Icc a b) → ContDiffOn ℝ ∞ Ps (Icc a b) → ContDiffOn ℝ ∞ Dinv (Icc a b) →
      (∀ t ∈ Icc a b, |C t| ≤ X) →
      (∀ t ∈ Icc a b, HasDerivWithinAt C
        (((f0 t + g0 t * C t + h0 t * C t ^ 2) * (1 + s t) +
          (fq t + gq t * C t + hq t * C t ^ 2) * (Ps t + sg t)) * Dinv t)
        (Icc a b) t) →
      Kit.Weight.Bdd H (fun i ↦ W (i + 1)) n f0 (Icc a b) →
      Kit.Weight.Bdd H (fun i ↦ W (i + 1)) n g0 (Icc a b) →
      Kit.Weight.Bdd H (fun i ↦ W (i + 1)) n h0 (Icc a b) →
      Kit.Weight.Bdd H (fun i ↦ W (i + 1)) n fq (Icc a b) →
      Kit.Weight.Bdd H (fun i ↦ W (i + 1)) n gq (Icc a b) →
      Kit.Weight.Bdd H (fun i ↦ W (i + 1)) n hq (Icc a b) →
      Kit.Weight.Bdd H W n sg (Icc a b) → Kit.Weight.Bdd Fs W n s (Icc a b) →
      (∀ m ≤ n, ∀ F, X ≤ F → Kit.Weight.Bdd F W m C (Icc a b) →
        Kit.Weight.Bdd (KP m F) W m Ps (Icc a b)) →
      (∀ m ≤ n, ∀ F, X ≤ F → Kit.Weight.Bdd F W m C (Icc a b) →
        Kit.Weight.Bdd (KD m F) W m Dinv (Icc a b)) →
      Kit.Weight.Bdd R W (n + 1) C (Icc a b) ∧
      Kit.Weight.Bdd R' (fun i ↦ W (i + 1)) n
        (fun t ↦ ((f0 t + g0 t * C t + h0 t * C t ^ 2) * (1 + s t) +
          (fq t + gq t * C t + hq t * C t ^ 2) * (Ps t + sg t)) * Dinv t)
        (Icc a b) := by
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ → ℝ, ∀ m F, G m F = 2 ^ m * M * KD m F *
      (2 ^ m * M * (Fs + 1) * (H + (2 ^ m * M * F * H + 2 ^ m * M * (2 ^ m * M * F * F) * H)) +
        2 ^ m * M * (KP m F + H) *
          (H + (2 ^ m * M * F * H + 2 ^ m * M * (2 ^ m * M * F * F) * H))) := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨R, hXR, hR⟩ := fan_step_slow_ring_s_unq_4_aux_odeW X hX G n
  refine ⟨R, G n R, hXR, ?_⟩
  intro W hW hW0 a b hab C f0 g0 h0 fq gq hq sg s Ps Dinv hCC hf0C hg0C hh0C hfqC hgqC hhqC
      hsgC hsC hPsC hDC
    hCX hode hf0 hg0 hh0 hfq hgq hhq hsg hs hPs hDinv
  have hpos : ∀ i, 0 < W i := hW.pos
  have le_top' : ∀ m : ℕ, ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun m ↦ by
    exact_mod_cast le_top
  have hq0C : ContDiffOn ℝ ∞ (fun t ↦ f0 t + g0 t * C t + h0 t * C t ^ 2) (Icc a b) :=
    (hf0C.add (hg0C.mul hCC)).add (hh0C.mul (hCC.pow 2))
  have hq1C : ContDiffOn ℝ ∞ (fun t ↦ fq t + gq t * C t + hq t * C t ^ 2) (Icc a b) :=
    (hfqC.add (hgqC.mul hCC)).add (hhqC.mul (hCC.pow 2))
  have h1sC : ContDiffOn ℝ ∞ (fun t ↦ 1 + s t) (Icc a b) := contDiffOn_const.add hsC
  have hpsC : ContDiffOn ℝ ∞ (fun t ↦ Ps t + sg t) (Icc a b) := hPsC.add hsgC
  have hstep : ∀ m ≤ n, ∀ F, X ≤ F → Kit.Weight.Bdd F W m C (Icc a b) →
      Kit.Weight.Bdd (G m F) (fun i ↦ W (i + 1)) m
        (fun t ↦ ((f0 t + g0 t * C t + h0 t * C t ^ 2) * (1 + s t) +
          (fq t + gq t * C t + hq t * C t ^ 2) * (Ps t + sg t)) * Dinv t)
        (Icc a b) := by
    intro m hm F hXF hCm
    have res : ∀ {F' : ℝ} {W' : ℕ → ℝ} {f : ℝ → ℝ}, Kit.Weight.Bdd F' W' n f (Icc a b) →
        Kit.Weight.Bdd F' W' m f (Icc a b) :=
      fun h i hi t ht ↦ h i (hi.trans hm) t ht
    have q0 := fan_step_slow_aux_ricW_step hab hW hCC hf0C hg0C hh0C m (res hf0)
        (res hg0) (res hh0) hCm
    have q1 := fan_step_slow_aux_ricW_step hab hW hCC hfqC hgqC hhqC m (res hfq)
        (res hgq) (res hhq) hCm
    have h1s : Kit.Weight.Bdd (Fs + 1) W m (fun t ↦ 1 + s t) (Icc a b) := by
      have h := fan_step_slow_aux_bdd_add_const (c := (1 : ℝ)) (res hs) hpos hW0
      rwa [abs_one] at h
    have hps : Kit.Weight.Bdd (KP m F + H) W m (fun t ↦ Ps t + sg t) (Icc a b) :=
      Kit.Weight.Bdd.add hab (hPsC.of_le (le_top' m)) (hsgC.of_le (le_top' m))
        (hPs m hm F hXF hCm) (res hsg)
    have hA := Kit.Weight.Bdd.mul_shift hab hW (h1sC.of_le (le_top' m))
        (hq0C.of_le (le_top' m)) h1s q0
    have hB := Kit.Weight.Bdd.mul_shift hab hW (hpsC.of_le (le_top' m))
        (hq1C.of_le (le_top' m)) hps q1
    have hAB := Kit.Weight.Bdd.add hab ((h1sC.mul hq0C).of_le (le_top' m))
        ((hpsC.mul hq1C).of_le (le_top' m)) hA hB
    have hAll := Kit.Weight.Bdd.mul_shift hab hW (hDC.of_le (le_top' m))
        (((h1sC.mul hq0C).add (hpsC.mul hq1C)).of_le (le_top' m))
      (hDinv m hm F hXF hCm) hAB
    intro i hi t ht
    have h :=
      (fan_err_exceptional_aux_G_congr (f := fun t ↦
          ((f0 t + g0 t * C t + h0 t * C t ^ 2) * (1 + s t) +
        (fq t + gq t * C t + hq t * C t ^ 2) * (Ps t + sg t)) * Dinv t) (fun x _ ↦ by
          ring) hAll) i hi t ht
    refine h.trans (le_of_eq ?_)
    rw [hG]
  have hCrow := hR M W hW hW0 a b hab C _ hode hCX hstep
  exact ⟨hCrow, hstep n le_rfl R hXR fun i hi t ht ↦ hCrow i (Nat.le_succ_of_le hi) t ht⟩

/-- The constant 1 has weighted bound 1. -/
theorem fan_step_slow_ring_s_unq_4_aux_one_rows {M : ℝ} {W : ℕ → ℝ}
    (hW : Kit.Weight.SubMult M W)
    (hW0 : 1 ≤ W 0) (n : ℕ) (J : Set ℝ) :
    Kit.Weight.Bdd 1 W n (fun _ : ℝ ↦ (1 : ℝ)) J := by
  simpa using SolutionConstruction.fan_step_slow_aux_rho_const hW hW0 (1 : ℝ) n J

/-- The denominator `1 + s - r` is nonzero with weighted bounds on it and on its inverse. -/
theorem fan_step_slow_ring_s_unq_4_aux_denom_rows (M Fs Fr : ℝ) (n : ℕ) :
    ∃ RD : ℝ, 0 ≤ RD ∧ ∀ (W : ℕ → ℝ), Kit.Weight.SubMult M W → 1 ≤ W 0 →
    ∀ (a b : ℝ), a < b → ∀ (s r : ℝ → ℝ),
      ContDiffOn ℝ ∞ s (Icc a b) → ContDiffOn ℝ ∞ r (Icc a b) →
      (∀ x ∈ Icc a b, |s x| ≤ 1 / 8) → (∀ x ∈ Icc a b, |r x| ≤ 1 / 8) →
      Kit.Weight.Bdd Fs W n s (Icc a b) → Kit.Weight.Bdd Fr W n r (Icc a b) →
      ContDiffOn ℝ ∞ (fun x ↦ (1 + s x) - r x) (Icc a b) ∧
      (∀ x ∈ Icc a b, 1 / 2 ≤ |(1 + s x) - r x|) ∧
      (∀ x ∈ Icc a b, (1 + s x) - r x ≠ 0) ∧
      Kit.Weight.Bdd (1 + Fs + Fr) W n (fun x ↦ (1 + s x) - r x) (Icc a b) ∧
      Kit.Weight.Bdd RD W n (fun x ↦ ((1 + s x) - r x)⁻¹) (Icc a b) := by
  obtain ⟨RD, hRD0, hRD⟩ :=
    SolutionConstruction.fan_weight_inv M (1 + Fs + Fr) (1 / 2) (by norm_num) n
  refine ⟨RD, hRD0, ?_⟩
  intro W hW hW0 a b hab s r hs hr hs8 hr8 hBs hBr
  have hsn : ContDiffOn ℝ n s (Icc a b) := hs.of_le (by exact_mod_cast le_top)
  have hrn : ContDiffOn ℝ n r (Icc a b) := hr.of_le (by exact_mod_cast le_top)
  have hDs : ContDiffOn ℝ ∞ (fun x ↦ (1 + s x) - r x) (Icc a b) := (contDiffOn_const.add hs).sub hr
  have hlow' : ∀ x ∈ Icc a b, 1 / 2 ≤ (1 + s x) - r x := fun x hx ↦ by grind
  have hlow : ∀ x ∈ Icc a b, 1 / 2 ≤ |(1 + s x) - r x| :=
    fun x hx ↦ (hlow' x hx).trans (le_abs_self _)
  have hne : ∀ x ∈ Icc a b, (1 + s x) - r x ≠ 0 := fun x hx ↦ by linarith [hlow' x hx]
  have h1 : Kit.Weight.Bdd 1 W n (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b) :=
    fan_step_slow_ring_s_unq_4_aux_one_rows hW hW0 n _
  have h1s : Kit.Weight.Bdd (1 + Fs) W n (fun x ↦ 1 + s x) (Icc a b) :=
    Kit.Weight.Bdd.add hab contDiffOn_const hsn h1 hBs
  have hnr : Kit.Weight.Bdd Fr W n (fun x ↦ -1 * r x) (Icc a b) := by
    have h := Kit.Weight.Bdd.const_mul hab (-1) hrn hBr
    rwa [abs_neg, abs_one, one_mul] at h
  have hD : Kit.Weight.Bdd (1 + Fs + Fr) W n (fun x ↦ (1 + s x) - r x) (Icc a b) := by
    have e1 : (fun x ↦ (1 + s x) - r x) = fun x ↦ (1 + s x) + (-1 * r x) := by funext x; ring
    rw [e1]
    exact Kit.Weight.Bdd.add hab (contDiffOn_const.add hsn) (contDiffOn_const.mul hrn) h1s hnr
  exact ⟨hDs, hlow, hne, hD, hRD W hW hW0 a b hab _ hDs hlow hD⟩

/-- `|⟨v, G w⟩| ≤ 4 ε` for unit-bounded `v`, `w` when every entry of `G` is at most `ε`. -/
private theorem fan_step_slow_ring_s_unq_4_aux_quad_bound (G : R2 →L[ℝ] R2) (ε : ℝ)
    (hG : ∀ i j : Fin 2, |inner ℝ (e i) (G (e j))| ≤ ε) (v w : R2) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |inner ℝ v (G w)| ≤ 4 * ε := by
  have hcoord : ∀ (x : R2) (i : Fin 2), |x i| ≤ ‖x‖ := fun x i ↦ by
    have h := PiLp.norm_apply_le x i; rwa [Real.norm_eq_abs] at h
  have hdec : ∀ x : R2, x = x 0 • (e 0 : R2) + x 1 • (e 1 : R2) := fun x ↦ by
    ext i; fin_cases i <;> simp [e]
  have hei : ∀ (i : Fin 2) (y : R2), inner ℝ (e i) y = y i := fun i y ↦ by
    simp [e, EuclideanSpace.inner_single_left]
  have hcol : ∀ j : Fin 2, ‖G (e j)‖ ≤ 2 * ε := fun j ↦ by
    have h0 := hG 0 j; have h1 := hG 1 j
    rw [hei] at h0 h1
    calc ‖G (e j)‖ = ‖(G (e j)) 0 • (e 0 : R2) + (G (e j)) 1 • (e 1 : R2)‖ := by rw [← hdec]
      _ ≤ ‖(G (e j)) 0 • (e 0 : R2)‖ + ‖(G (e j)) 1 • (e 1 : R2)‖ := norm_add_le _ _
      _ = |(G (e j)) 0| + |(G (e j)) 1| := by simp [norm_smul, e]
      _ ≤ 2 * ε := by linarith
  have hGw : G w = w 0 • G (e 0) + w 1 • G (e 1) := by
    conv_lhs => rw [hdec w]
    rw [map_add, map_smul, map_smul]
  rw [hGw, inner_add_right, inner_smul_right, inner_smul_right]
  have hb : ∀ j : Fin 2, |inner ℝ v (G (e j))| ≤ 2 * ε := fun j ↦
    (abs_real_inner_le_norm _ _).trans (by nlinarith [hcol j, norm_nonneg v, norm_nonneg (G (e j))])
  have hw0 := (hcoord w 0).trans hw
  have hw1 := (hcoord w 1).trans hw
  calc |w 0 * inner ℝ v (G (e 0)) + w 1 * inner ℝ v (G (e 1))|
      ≤ |w 0 * inner ℝ v (G (e 0))| + |w 1 * inner ℝ v (G (e 1))| := abs_add_le _ _
    _ = |w 0| * |inner ℝ v (G (e 0))| + |w 1| * |inner ℝ v (G (e 1))| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * (2 * ε) + 1 * (2 * ε) := by gcongr <;> exact hb _
    _ = 4 * ε := by ring

/-- The steering contribution to the denominator of the child equation is small, from entries of
`steerG` at most `10^-12`. -/
theorem fan_step_slow_ring_s_unq_4_aux_hden0 (Gk Gk1 : R2 →L[ℝ] R2) (u : R2)
    (hu : ‖u‖ ≤ 1) (C ψ₀ PC : ℝ)
    (hG : ∀ i j : Fin 2, |inner ℝ (e i) (Gk (e j))| ≤ 1e-12)
    (hG1 : ∀ i j : Fin 2, |inner ℝ (e i) (Gk1 (e j))| ≤ 1e-12)
    (hC : |C| ≤ 7) (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1 / 100) (hPC : |PC| ≤ 100 * ψ₀) :
    |ψ₀ * (inner ℝ (perp u) (Gk u) + inner ℝ (perp u) ((Gk1 - Gk) u) + inner ℝ u (Gk (perp u))) -
        ((inner ℝ u (Gk u) + inner ℝ u ((Gk1 - Gk) u)) -
          (inner ℝ (perp u) (Gk (perp u)) + inner ℝ (perp u) ((Gk1 - Gk) (perp u)))) * C -
        (inner ℝ u ((Gk1 - Gk) (perp u)) / ψ₀) * C ^ 2| * |PC| ≤ 1 / 8 := by
  have hup : ‖perp u‖ ≤ 1 := by rw [frame2D_facts_aux_norm_perp]; exact hu
  have hGd : ∀ i j : Fin 2, |inner ℝ (e i) ((Gk1 - Gk) (e j))| ≤ 2e-12 := fun i j ↦ by
    rw [sub_apply, inner_sub_right]
    calc _ ≤ |inner ℝ (e i) (Gk1 (e j))| + |inner ℝ (e i) (Gk (e j))| := abs_sub _ _
      _ ≤ 1e-12 + 1e-12 := add_le_add (hG1 i j) (hG i j)
      _ = 2e-12 := by norm_num
  have q := fun v w hv hw ↦ fan_step_slow_ring_s_unq_4_aux_quad_bound Gk 1e-12 hG v w hv hw
  have qd := fun v w hv hw ↦
      fan_step_slow_ring_s_unq_4_aux_quad_bound (Gk1 - Gk) 2e-12 hGd v w hv hw
  set A := inner ℝ (perp u) (Gk u) + inner ℝ (perp u) ((Gk1 - Gk) u) + inner ℝ u (Gk (perp u))
  set B := (inner ℝ u (Gk u) + inner ℝ u ((Gk1 - Gk) u)) -
    (inner ℝ (perp u) (Gk (perp u)) + inner ℝ (perp u) ((Gk1 - Gk) (perp u)))
  set D := inner ℝ u ((Gk1 - Gk) (perp u))
  have hAb : |A| ≤ 16e-12 := by
    have h1 := q (perp u) u hup hu; have h2 := qd (perp u) u hup hu; have h3 := q u (perp u) hu hup
    calc |A| ≤ |inner ℝ (perp u) (Gk u) + inner ℝ (perp u) ((Gk1 - Gk) u)| +
          |inner ℝ u (Gk (perp u))| := abs_add_le _ _
      _ ≤ (|inner ℝ (perp u) (Gk u)| + |inner ℝ (perp u) ((Gk1 - Gk) u)|) +
          |inner ℝ u (Gk (perp u))| := by
          gcongr; exact abs_add_le _ _
      _ ≤ (4 * 1e-12 + 4 * 2e-12) + 4 * 1e-12 := by gcongr
      _ = 16e-12 := by norm_num
  have hBb : |B| ≤ 24e-12 := by
    have h1 := q u u hu hu
    have h2 := qd u u hu hu
    have h3 := q (perp u) (perp u) hup hup
    have h4 := qd (perp u) (perp u) hup hup
    calc |B| ≤ |inner ℝ u (Gk u) + inner ℝ u ((Gk1 - Gk) u)| + |inner ℝ (perp u) (Gk (perp u)) +
          inner ℝ (perp u) ((Gk1 - Gk) (perp u))| :=
          abs_sub _ _
      _ ≤ (|inner ℝ u (Gk u)| + |inner ℝ u ((Gk1 - Gk) u)|) +
          (|inner ℝ (perp u) (Gk (perp u))| + |inner ℝ (perp u) ((Gk1 - Gk) (perp u))|) :=
            add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ (4 * 1e-12 + 4 * 2e-12) + (4 * 1e-12 + 4 * 2e-12) := by gcongr
      _ = 24e-12 := by norm_num
  have hDb : |D| ≤ 8e-12 := (qd u (perp u) hu hup).trans (by norm_num)
  have hC2 : C ^ 2 ≤ 49 := by nlinarith [abs_le.mp hC, sq_abs C]
  have hQ : |ψ₀ * A - B * C - D / ψ₀ * C ^ 2| ≤ ψ₀ * 16e-12 + 24e-12 * 7 + 8e-12 / ψ₀ * 49 := by
    calc |ψ₀ * A - B * C - D / ψ₀ * C ^ 2| ≤ |ψ₀ * A - B * C| + |D / ψ₀ * C ^ 2| := abs_sub _ _
      _ ≤ (|ψ₀ * A| + |B * C|) + |D / ψ₀ * C ^ 2| := by gcongr; exact abs_sub _ _
      _ = ψ₀ * |A| + |B| * |C| + |D| / ψ₀ * C ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hψ, abs_of_nonneg (sq_nonneg C)]
      _ ≤ ψ₀ * 16e-12 + 24e-12 * 7 + 8e-12 / ψ₀ * 49 := by
          gcongr
  have hnum : (ψ₀ * 16e-12 + 24e-12 * 7 + 8e-12 / ψ₀ * 49) * (100 * ψ₀) ≤ 1 / 8 := by
    have e1 : (ψ₀ * 16e-12 + 24e-12 * 7 + 8e-12 / ψ₀ * 49) * (100 * ψ₀) = 1600e-12 * ψ₀ ^ 2 +
        16800e-12 * ψ₀ + 39200e-12 := by
      cas
    rw [e1]; nlinarith
  calc |ψ₀ * A - B * C - D / ψ₀ * C ^ 2| * |PC| ≤
        (ψ₀ * 16e-12 + 24e-12 * 7 + 8e-12 / ψ₀ * 49) * (100 * ψ₀) :=
        mul_le_mul hQ hPC (abs_nonneg _) (by positivity)
    _ ≤ 1 / 8 := hnum

/-- Iterated derivatives within a subinterval agree with those within the interval. -/
theorem fan_step_slow_ring_s_unq_4_aux_Gwithin_restrict (f : ℝ → ℝ) {a b a' b' : ℝ}
    (hab' : a' < b')
    (ha : a ≤ a') (hb : b' ≤ b)
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) :
    ∀ i, ∀ x ∈ Icc a' b', iteratedDerivWithin i f (Icc a' b') x =
      iteratedDerivWithin i f (Icc a b) x :=
  (Layer.funTimeRows_restrict hab' ha hb f hf).2.1

/-- Weighted bounds restrict to subintervals. -/
theorem fan_step_slow_ring_s_unq_4_aux_GBdd_restrict {F : ℝ} {W : ℕ → ℝ} {m : ℕ} {f : ℝ → ℝ}
    {a b a' b' : ℝ}
    (hab' : a' < b') (ha : a ≤ a') (hb : b' ≤ b) (hf : ContDiffOn ℝ ∞ f (Icc a b))
    (h : Kit.Weight.Bdd F W m f (Icc a b)) : Kit.Weight.Bdd F W m f (Icc a' b') :=
      fun i hi x hx ↦ by
  rw [fan_step_slow_ring_s_unq_4_aux_Gwithin_restrict f hab' ha hb hf i x hx]
  exact h i hi x ⟨ha.trans hx.1, hx.2.trans hb⟩

/-- Weighted bounds on `[a, c]` and `[c, b]` glue to `[a, b]`. -/
theorem fan_step_slow_ring_s_unq_4_aux_GBdd_glue {F : ℝ} {W : ℕ → ℝ} {m : ℕ}
    {f : ℝ → ℝ} {a c b : ℝ}
    (hac : a < c) (hcb : c < b)
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) (h1 : Kit.Weight.Bdd F W m f (Icc a c))
    (h2 : Kit.Weight.Bdd F W m f (Icc c b)) :
    Kit.Weight.Bdd F W m f (Icc a b) := by
  intro i hi x hx
  rcases le_total x c with hxc | hcx
  · rw [← (Layer.funTimeRows_restrict hac le_rfl hcb.le f hf).2.1 i x ⟨hx.1, hxc⟩]; exact h1 i
        hi x ⟨hx.1, hxc⟩
  · rw [← (Layer.funTimeRows_restrict hcb hac.le le_rfl f hf).2.1 i x ⟨hcx, hx.2⟩]; exact h2 i
        hi x ⟨hcx, hx.2⟩

/-- Weighted bounds on three adjacent intervals glue. -/
theorem fan_step_slow_ring_s_unq_4_aux_GBdd_glue3 {F : ℝ} {W : ℕ → ℝ} {m : ℕ} {f : ℝ → ℝ}
    {a c d b : ℝ} (hac : a < c) (hcd : c < d)
    (hdb : d < b) (hf : ContDiffOn ℝ ∞ f (Icc a b)) (h1 : Kit.Weight.Bdd F W m f (Icc a c))
    (h2 : Kit.Weight.Bdd F W m f (Icc c d)) (h3 : Kit.Weight.Bdd F W m f (Icc d b)) :
      Kit.Weight.Bdd F W m f (Icc a b) :=
  fan_step_slow_ring_s_unq_4_aux_GBdd_glue (hac.trans hcd) hdb hf
    (fan_step_slow_ring_s_unq_4_aux_GBdd_glue hac hcd
      (hf.mono (Icc_subset_Icc_right hdb.le)) h1 h2) h3

end SolutionConstruction
end Ring
end EulerBlowup
