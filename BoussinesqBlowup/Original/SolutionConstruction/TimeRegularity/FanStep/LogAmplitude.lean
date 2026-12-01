/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.ReducedSystem.Dressed.PreCrossingDressed
import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanOrderZero.Bounds
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanErrors
import CAS.CEGA
import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanStepSlow.Riccati

/-!
# The fan step for the strain and the log gradient sizes

Raises the fan bounds from order `a` to order `a + 1` for the true strain (`fan_step_strue`) and
for the log gradient sizes (`fan_step_logA`). The log gradient rate is split into a feed term from
the older site temperature gradients and a strain term `⟨ξ̂, D ξ̂⟩`, each with weighted bounds
(`fan_step_logA_aux_feedTerm`, `fan_step_logA_aux_strainTerm`). Also proves the step for the tilt
of the parent (`fan_step_aux_levertilt`).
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

/-- The fan step for `Strue`: the fan bounds of order `a` bound its derivative of order `a + 1`. -/
theorem fan_step_strue (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (a : ℕ) (hfan : FanBounds T a)
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i)
    (hshear' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.Omega l) (Ici 0) t'| ≤ C * T.sigmaFlat l * T.Ufan l k i)
    (herr' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' < k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (Ici 0) t'‖ ≤
            C * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k i) :
    ∃ C : ℝ, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin (a + 1) (T.Strue k) (Ici 0) t'| ≤ C := by
  classical
  obtain ⟨_, _, hpos, ⟨Cσ, hσ⟩, _, ⟨CU, hU⟩, hcur_eq, hterm, _, -, -, hlast⟩ :=
    fan_currency NStar T hT.toCore
  obtain ⟨Csum, hsumC0⟩ := hlast (a + 1)
  obtain ⟨C1, h1⟩ := htilt'
  obtain ⟨C2, h2⟩ := hshear'
  obtain ⟨C3, h3⟩ := herr'
  have hSF := staircase_facts NStar Cg T hT
  have hκ := hT.klog.1
  have hCU : 0 < CU := (hU 0 0 le_rfl).K_pos
  set P : ℝ := |C1| with hP
  set cbar : ℝ := 16 * 4 ^ (a + 1) * CU ^ 2 *
      ((2 * P + 1) ^ 4 * ((2 ^ (a + 1) * CU * (4 * P ^ 2 + 1) + 1) ^ (a + 1)) ^ 2)
    with hcbar
  have hP0 : 0 ≤ P := abs_nonneg _
  have hcbar0 : 0 ≤ cbar := by rw [hcbar]; positivity
  have hCσ0 : 0 ≤ Cσ := by
    have h := (hσ 0).1
    have : 0 < T.sigmaFlat 0 * T.psi0 (0 + 1) := mul_pos (hpos 0).2.2 (hpos 0).1
    nlinarith [(hpos 0).2.1]
  refine ⟨cbar * (|C2| * P ^ 2 * Cσ + |C3|) * Csum, ?_⟩
  intro k hk t' ht'
  have hk1 : 1 ≤ k + 1 := by omega
  have htk0 : 0 < T.t k := by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have htk1 : T.t (k + 1) < T.Tstar := hSF.t_lt (k + 1)
  have htkk : T.t k < T.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  obtain ⟨a₀, ha₀, hsm, hSsm⟩ := hfan.smooth k hk
  set a₁ : ℝ := max a₀ (T.t k / 2)
  have ha₁0 : 0 ≤ a₁ := le_trans (by linarith) (le_max_right _ _)
  have ha₁k : a₁ < T.t k := max_lt ha₀ (by linarith)
  have hsub₁ : Icc a₁ (T.t (k + 1)) ⊆ Icc a₀ (T.t (k + 1)) :=
    Icc_subset_Icc (le_max_left _ _) le_rfl
  refine fan_kit_aux_glue (f := T.Strue k) (i := a + 1) ha₁0 ha₁k htkk (hSsm.mono hsub₁) ?_ t' ht'
  intro a' b' hka hab hbk x hx
  have hJ : ∀ y ∈ Icc a' b', y ∈ Ioo (T.t k) (T.t (k + 1)) ∧ y < T.Tstar ∧
      y ∈ Ico (T.t k) (T.t (k + 1)) ∧ 0 ≤ y :=
    fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith [hy.2],
      ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      by linarith [hy.1]⟩
  set a₂ : ℝ := (T.t k + a') / 2 with ha₂
  have ha₂k : T.t k < a₂ := by rw [ha₂]; linarith
  have ha₂a : a₂ < a' := by rw [ha₂]; linarith
  have ha₂0 : 0 ≤ a₂ := by linarith
  have hsub₂ : Icc a₂ (T.t (k + 1)) ⊆ Icc a₀ (T.t (k + 1)) := Icc_subset_Icc (by linarith) le_rfl
  have hsubJ : Icc a' b' ⊆ Icc a₂ (T.t (k + 1)) := Icc_subset_Icc ha₂a.le hbk.le
  have hne : ∀ l', l' ≤ k + 1 → ∀ y ∈ Icc a' b', T.xiN l' y ≠ 0 := by
    intro l' hl' y hy
    rcases Nat.eq_zero_or_pos l' with h0 | hl1
    · subst h0; intro h
      have hn := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T y).1
      rw [h, norm_zero] at hn; exact zero_ne_one hn
    · exact fan_kit_aux_xi_ne NStar Cg T hT k hk l' hl1 hl' y
        ⟨(hSF.t_strictMono.monotone (show l' - 1 ≤ k by omega)).trans
          (hJ y hy).1.1.le, (hJ y hy).1.2.le⟩
  set G : ℕ → ℝ → ℝ := fun l' u ↦
      inner ℝ (unitVec (T.xiN k u)) ((Reg.siteD T l' u) (perp (unitVec (T.xiN k u)))) with hG
  have hEq : EqOn (T.Strue k) (fun u ↦ -∑ l' ∈ Finset.range k, G l' u) (Icc a' b') := by
    intro u hu
    obtain ⟨-, -, -, -, hD, hS⟩ := fan_ident NStar Cg T hT k hk u (hJ u hu).1 (hJ u hu).2.1
    simp only [hG]
    rw [hS, sub_apply, smul_apply, inner_sub_right, inner_smul_right,
      hD k (by omega), fan_kit_aux_Jframe _ (hne k (by omega) u hu)]
    ring
  rw [iteratedDerivWithin_congr hEq hx]
  have hψle : ∀ l', l' ≤ k → T.psi0 (l' + 1) ≤ 1 := by
    intro l' hl'
    have :=
      ((TowerEstimates.TowerData.schedule_sizes T (k + 1) Cg (hT.state (k + 1) hk1)).1 (l' + 1)
          (by omega) (by omega)).2.1
    linarith
  have hterm_bd : ∀ l' ∈ Finset.range k,
      ContDiffOn ℝ ∞ (G l') (Icc a' b') ∧
      Kit.Weight.Bdd (cbar * (|C2| * P ^ 2 * Cσ + |C3|) * (T.varpiS l' * T.psi0 (l' + 1)))
        (fun i ↦ T.Ufan l' k i) (a + 1) (G l') (Icc a' b') := by
    intro l' hl'r
    have hl'k : l' < k := Finset.mem_range.1 hl'r
    have hl' : l' ≤ k := hl'k.le
    have hψ : 0 < T.psi0 (l' + 1) := (hpos l').1
    have hϖ : 0 < T.varpiS l' := (hpos l').2.1
    have hσp : 0 < T.sigmaFlat l' := (hpos l').2.2
    have hψ1 : T.psi0 (l' + 1) ≤ 1 := hψle l' hl'
    have hUK : Kit.Weight.SubMult CU (fun i ↦ T.Ufan l' k i) := hU l' k hl'
    have hU0 : 1 ≤ T.Ufan l' k 0 := by
      have h := hterm l' k 0 hl' l' (Finset.mem_Icc.2 ⟨le_rfl, hl'⟩)
      rw [pow_zero, mul_one] at h
      exact le_of_mul_le_mul_left (by linarith) hψ
    obtain ⟨hτC', hΩC', -, -⟩ := hsm l' hl'
    obtain ⟨hτCk, -, -, -⟩ := hsm k le_rfl
    have hEC := fan_kit_aux_err_smooth NStar Cg hNuni T hT k hk l' hl' a₂
      ((hSF.t_strictMono.monotone hl').trans ha₂k.le) (hτC'.mono hsub₂) (hΩC'.mono hsub₂)
    have hτ'B : Kit.Weight.Bdd (P * T.psi0 (l' + 1)) (fun i ↦ T.Ufan l' k i) (a + 1) (T.tauTilt l')
        (Icc a' b') := by
      refine fan_kit_aux_read (hτC'.mono hsub₂) ha₂0 ha₂a hab hbk fun i hi y hy ↦ ?_
      refine (h1 i hi k hk l' hl' y (hJ y hy).2.2.1).trans ?_
      rw [← hcur_eq l' k i hl', hP]
      have : C1 * (T.psi0 (l' + 1) * T.Ufan l' k i) ≤ |C1| * (T.psi0 (l' + 1) * T.Ufan l' k i) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hψ.le (hUK.pos i).le)
      linarith
    have hτkB : Kit.Weight.Bdd (P * T.psi0 (l' + 1)) (fun i ↦ T.Ufan l' k i) (a + 1) (T.tauTilt k)
        (Icc a' b') := by
      refine fan_kit_aux_read (hτCk.mono hsub₂) ha₂0 ha₂a hab hbk fun i hi y hy ↦ ?_
      refine (h1 i hi k hk k le_rfl y (hJ y hy).2.2.1).trans ?_
      rw [Finset.Icc_self, Finset.sum_singleton, hP]
      have hm := hterm l' k i hl' k (Finset.mem_Icc.2 ⟨hl', le_rfl⟩)
      have : C1 * (T.psi0 (k + 1) * T.varpiS k ^ i) ≤ |C1| * (T.psi0 (k + 1) * T.varpiS k ^ i) :=
        mul_le_mul_of_nonneg_right (le_abs_self _)
          (mul_nonneg (hpos k).1.le (pow_nonneg (hpos k).2.1.le i))
      nlinarith [abs_nonneg C1]
    have hΩB : Kit.Weight.Bdd (|C2| * T.sigmaFlat l') (fun i ↦ T.Ufan l' k i) (a + 1) (T.Omega l')
        (Icc a' b') := by
      refine fan_kit_aux_read (hΩC'.mono hsub₂) ha₂0 ha₂a hab hbk fun i hi y hy ↦ ?_
      refine (h2 i hi k hk l' hl' y (hJ y hy).2.2.1).trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hσp.le (hUK.pos i).le)
    have hEB : ∀ i j : Fin 2,
        Kit.Weight.Bdd (|C3| * T.psi0 (l' + 1) * T.varpiS l') (fun i ↦ T.Ufan l' k i) (a + 1)
        (fun s ↦
          inner ℝ (e i) ((Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (e j)))
          (Icc a' b') := by
      intro i j m hm y hy
      rcases Nat.eq_zero_or_pos l' with h0 | hl1
      · subst h0
        have hz :
            EqOn (fun s ↦
              inner ℝ (e i) ((Reg.siteD T 0 s - T.Omega 0 s • Layer.shearCLM (T.xi 0 s)) (e j)))
            (fun _ ↦ (0 : ℝ)) (Icc a' b') := by
          intro s hs
          simp only [fan_kit_aux_err_base NStar Cg T hT s (hJ s hs).2.2.2, zero_apply,
            inner_zero_right]
        rw [iteratedDerivWithin_congr hz hy, iteratedDerivWithin_const]
        simp only [ite_self, abs_zero]
        exact mul_nonneg (by positivity) (hUK.pos m).le
      · have hrowE := fan_kit_aux_readE (hEC) ha₂0 ha₂a hab hbk (n := a + 1)
          (B := fun i ↦ C3 * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k i)
          (fun i' hi' z hz ↦ (h3 i' hi' k hk l' hl1 hl'k z (hJ z hz).2.2.1))
        have hEJ : ContDiffWithinAt ℝ m (fun s ↦
            Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (Icc a' b') y :=
          ((hEC.mono hsubJ) y hy).of_le (by exact_mod_cast le_top)
        refine (fan_kit_aux_entry (uniqueDiffOn_Icc hab) hy hEJ i j).trans
            ((hrowE m hm y hy).trans ?_)
        change C3 * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k m ≤
            |C3| * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k m
        have h0 : 0 ≤ T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k m := by
          have := (hUK.pos m).le; positivity
        nlinarith [le_abs_self C3]
    have hrows :=
      (fan_entry_rows T (T.Omega l') (Reg.siteD T l') k l' hab (a + 1) hUK hU0
          (by positivity : 0 ≤ P * T.psi0 (l' + 1))
      (by positivity : 0 ≤ |C2| * T.sigmaFlat l')
        (by positivity : 0 ≤ |C3| * T.psi0 (l' + 1) * T.varpiS l')
      (hne k (by omega)) (hne l' (by omega)) (hτCk.mono (hsubJ.trans hsub₂))
        (hτC'.mono (hsubJ.trans hsub₂))
      (hΩC'.mono (hsubJ.trans hsub₂)) (hEC.mono hsubJ) hτkB hτ'B hΩB hEB).1
    refine ⟨?_, ?_⟩
    · have hsite := (fan_kit_aux_siteD_smooth NStar Cg hNuni T hT k l' hl' a₂
        ((hSF.t_strictMono.monotone hl').trans ha₂k.le)).mono hsubJ
      have hv : ContDiff ℝ ∞ (fun τ : ℝ ↦ ((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2)) :=
        (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)
      have hw : ContDiff ℝ ∞ (fun τ : ℝ ↦ ((-Real.cos τ) • e 0 + (-Real.sin τ) • e 1 : R2)) :=
        (Real.contDiff_cos.neg.smul contDiff_const).add (Real.contDiff_sin.neg.smul contDiff_const)
      have hτJ := hτCk.mono (hsubJ.trans hsub₂)
      have hsm' : ContDiffOn ℝ ∞ (fun u ↦
          inner ℝ ((-Real.sin (T.tauTilt k u)) • e 0 + Real.cos (T.tauTilt k u) • e 1 : R2)
          ((Reg.siteD T l' u) ((-Real.cos (T.tauTilt k u)) • e 0 +
            (-Real.sin (T.tauTilt k u)) • e 1))) (Icc a' b') :=
        (hv.comp_contDiffOn hτJ).inner ℝ (hsite.clm_apply (hw.comp_contDiffOn hτJ))
      refine hsm'.congr fun u hu ↦ ?_
      simp only [hG]
      have hu1 := (fan_frame T k l' u (hne k (by omega) u hu) (hne l' (by omega) u hu) 0).1
      have hp : perp (unitVec (T.xiN k u)) = (-Real.cos (T.tauTilt k u)) • e 0 +
          (-Real.sin (T.tauTilt k u)) • e 1 := by
        rw [hu1]; ext i; fin_cases i <;> simp [perp, e]
      rw [hp, hu1]
    · have hPl : P * T.psi0 (l' + 1) ≤ P := mul_le_of_le_one_right hP0 hψ1
      have hPl0 : 0 ≤ P * T.psi0 (l' + 1) := by positivity
      have hc : 16 * 4 ^ (a + 1) * CU ^ 2 * ((2 * (P * T.psi0 (l' + 1)) + 1) ^ 4 *
          ((2 ^ (a + 1) * CU * (4 * (P * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ (a + 1)) ^ 2) ≤ cbar := by
        rw [hcbar]
        have h4 : 4 * (P * T.psi0 (l' + 1)) ^ 2 + 1 ≤ 4 * P ^ 2 + 1 := by
          nlinarith [pow_le_pow_left₀ hPl0 hPl 2]
        gcongr
      have hsz : |C2| * T.sigmaFlat l' * (P * T.psi0 (l' + 1)) ^ 2 +
          |C3| * T.psi0 (l' + 1) * T.varpiS l' ≤
          (|C2| * P ^ 2 * Cσ + |C3|) * (T.varpiS l' * T.psi0 (l' + 1)) := by
        have hs1 := (hσ l').1
        have e1 : |C2| * T.sigmaFlat l' * (P * T.psi0 (l' + 1)) ^ 2 =
            |C2| * P ^ 2 * (T.sigmaFlat l' * T.psi0 (l' + 1)) * T.psi0 (l' + 1) := by ring
        rw [e1]
        have h2 : |C2| * P ^ 2 * (T.sigmaFlat l' * T.psi0 (l' + 1)) * T.psi0 (l' + 1) ≤
            |C2| * P ^ 2 * (Cσ * T.varpiS l') * T.psi0 (l' + 1) := by gcongr
        nlinarith [h2]
      refine (hrows.mono le_rfl ?_ hUK)
      calc 16 * 4 ^ (a + 1) * CU ^ 2 * ((2 * (P * T.psi0 (l' + 1)) + 1) ^ 4 *
            ((2 ^ (a + 1) * CU * (4 * (P * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ (a + 1)) ^ 2) *
            (|C2| * T.sigmaFlat l' * (P * T.psi0 (l' + 1)) ^ 2 +
              |C3| * T.psi0 (l' + 1) * T.varpiS l')
          ≤ cbar * ((|C2| * P ^ 2 * Cσ + |C3|) * (T.varpiS l' * T.psi0 (l' + 1))) :=
            mul_le_mul hc hsz (by positivity) hcbar0
        _ = cbar * (|C2| * P ^ 2 * Cσ + |C3|) * (T.varpiS l' * T.psi0 (l' + 1)) := by ring
  have hsum := fan_kit_aux_sum_gen (n := a + 1) hab (Finset.range k) G
    (fun l' ↦ cbar * (|C2| * P ^ 2 * Cσ + |C3|) * (T.varpiS l' * T.psi0 (l' + 1)))
      (fun l' i ↦ T.Ufan l' k i)
    (fun l' hl' ↦ (hterm_bd l' hl').1) (fun l' hl' ↦ (hterm_bd l' hl').2) (a + 1) le_rfl x hx
  rw [iteratedDerivWithin_fun_neg, abs_neg]
  refine hsum.trans ?_
  have e1 : ∑ l' ∈ Finset.range k,
      cbar * (|C2| * P ^ 2 * Cσ + |C3|) * (T.varpiS l' * T.psi0 (l' + 1)) * T.Ufan l' k (a + 1) =
      cbar * (|C2| * P ^ 2 * Cσ + |C3|) * ∑ l' ∈ Finset.range k,
        T.varpiS l' * (T.psi0 (l' + 1) * T.Ufan l' k (a + 1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l' _ ↦ by ring
  rw [e1]
  exact mul_le_mul_of_nonneg_left (hsumC0 k) (by positivity)

/-- Weighted bounds pass to differences. -/
theorem fan_step_logA_aux_bddSub {F G : ℝ} {W : ℕ → ℝ} {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) (hg : ContDiffOn ℝ ∞ g (Icc a b))
    (hF : Kit.Weight.Bdd F W n f (Icc a b)) (hG : Kit.Weight.Bdd G W n g (Icc a b)) :
    Kit.Weight.Bdd (F + G) W n (fun x ↦ f x - g x) (Icc a b) := by
  intro m hm x hx
  rw [fan_kit_aux_dsub hx (uniqueDiffOn_Icc hab) ((hf.of_le (by exact_mod_cast le_top)) x hx)
    ((hg.of_le (by exact_mod_cast le_top)) x hx), add_mul]
  exact (abs_sub _ _).trans (add_le_add (hF m hm x hx) (hG m hm x hx))

/-- The older flat values sum to at most twice the last one. -/
theorem fan_step_logA_aux_aflat_sum (T : TowerData κ Pr) (hA0 : 0 ≤ T.Aflat 0)
    (hrec : ∀ m, 1 ≤ m → T.Aflat m = T.rho m * T.Aflat (m - 1))
    (hrho : ∀ m, 1 ≤ m → (1e10 : ℝ) ≤ T.rho m) :
    ∀ l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.Aflat l' ≤ 2 * T.Aflat (l - 1) := by
  have hApos : ∀ m, 0 ≤ T.Aflat m := by
    intro m
    induction m with
    | zero => exact hA0
    | succ m ih =>
        rw [hrec (m + 1) (by omega),
          show m + 1 - 1 = m by omega]; exact mul_nonneg (by linarith [hrho (m + 1) (by omega)]) ih
  intro l hl
  induction l with
  | zero => omega
  | succ l ih =>
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; simp; linarith [hApos 0]
    · rw [Finset.sum_range_succ, show l + 1 - 1 = l by omega]
      have h1 := ih hpos
      have h2 : T.Aflat (l - 1) ≤ T.Aflat l / 1e10 := by
        rw [hrec l hpos, le_div_iff₀ (by norm_num)]
        nlinarith [hrho l hpos, hApos (l - 1)]
      have := hApos l
      linarith

/-- The background temperature gradient of layer `l` is the sum of the older site temperature
gradients. -/
private theorem fan_step_logA_aux_Glt_sum (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (k : ℕ)
    (l : ℕ) (u : ℝ) (hu : u ∈ Icc (T.t (l - 1)) (T.t (k + 1))) :
    T.Glt l u = ∑ l' ∈ Finset.range l, Reg.siteG T l' u := by
  have hSF := staircase_facts NStar Cg T hT
  have hG : ∀ m, T.Glt m u = (T.bg m (T.t (k + 1))).G u := by
    intro m; simp [TowerData.Glt, Background.G, TowerData.bg, min_self, min_eq_left hu.2]
  have h0 : (T.bg 0 (T.t (k + 1))).G u = 0 := by
    have hTh : (T.bg 0 (T.t (k + 1))).Th u = fun _ ↦ 0 := by rfl
    simp [Background.G, hTh, pd]
  have htel : ∀ l' ∈ Finset.range l, Reg.siteG T l' u =
      (T.bg (l' + 1) (T.t (k + 1))).G u - (T.bg l' (T.t (k + 1))).G u := by
    intro l' hl'
    have hl'l : l' < l := Finset.mem_range.1 hl'
    exact fan_read1_aux_siteG_eq NStar Cg T hT k l' u
      ⟨(hSF.t_strictMono.monotone (show l' ≤ l - 1 by omega)).trans hu.1, hu.2⟩
  rw [Finset.sum_congr rfl htel,
      Finset.sum_range_sub (fun m ↦ (T.bg m (T.t (k + 1))).G u), h0, sub_zero, hG]

/-- Pairings with the unit perpendicular of layer `l` in terms of the tilts. -/
theorem fan_step_logA_aux_perp_inner (T : TowerData κ Pr) (l l' : ℕ) (u : ℝ) (h0 : T.xiN l u ≠ 0)
    (h0' : T.xiN l' u ≠ 0) :
    (∀ v : R2, inner ℝ (perp (unitVec (T.xiN l u))) v =
      -(Real.cos (T.tauTilt l u)) * inner ℝ (e 0) v + -(Real.sin (T.tauTilt l u)) *
        inner ℝ (e 1) v) ∧
    inner ℝ (perp (unitVec (T.xiN l u))) (unitVec (T.xiN l' u)) =
      Real.sin (T.tauTilt l' u - T.tauTilt l u) := by
  have hu := (fan_frame T l l u h0 h0 0).1
  have hu' := (fan_frame T l' l' u h0' h0' 0).1
  have hp : perp (unitVec (T.xiN l u)) = (-(Real.cos (T.tauTilt l u))) • e 0 +
      (-(Real.sin (T.tauTilt l u))) • e 1 := by
    rw [hu]; ext j; fin_cases j <;> simp [perp, e]
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [hp, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  · rw [hp, hu', inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_right,
        inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    simp [e, EuclideanSpace.inner_single_left, Real.sin_sub]
    ring

/-- The feed term of the log gradient rate written with the background gradient across the wave. -/
theorem fan_step_logA_aux_feed_eq (T : TowerData κ Pr) (l : ℕ) (u : ℝ) (hA4 : T.Aflat4 l ≠ 0)
    (hne : T.xiN l u ≠ 0) (hΘ : T.Theta l u < 0) :
    T.aGen l u * T.Aflat4 l * T.Omega l u / (T.N l * T.Theta l u) =
      T.Omega l u / T.Agrad l u * inner ℝ (perp (unitVec (T.xiN l u))) (T.Glt l u) := by
  have hN : 0 < T.N l := TowerEstimates.TowerData.amp_ode_aux_N_pos T l
  have hA : T.Agrad l u = -(T.Theta l u) * (T.N l * ‖T.xiN l u‖) := by
    unfold TowerData.Agrad TowerData.xi
    rw [abs_of_neg hΘ, norm_smul, Real.norm_eq_abs, abs_of_pos hN]
  have hp : perp (unitVec (T.xiN l u)) = (1 / ‖T.xiN l u‖) • perp (T.xiN l u) := by
    ext j; fin_cases j <;> simp [perp, unitVec, e]
  rw [hp, real_inner_smul_left, hA]
  have hΘ' : T.Theta l u ≠ 0 := hΘ.ne
  unfold TowerData.aGen
  field_simp

/-- Weighted bounds on a function and its reciprocal from bounds on its log derivatives and a
window. -/
theorem fan_step_logA_aux_Arow {K H lo hi : ℝ} {W : ℕ → ℝ} {A : ℝ → ℝ} {a' b' : ℝ} (hab : a' < b')
    (hW : Kit.Weight.SubMult K W) (hW0 : 1 ≤ W 0)
    (hAC : ContDiffOn ℝ ∞ A (Icc a' b')) (hlo : 0 < lo)
    (hwin : ∀ x ∈ Icc a' b', lo ≤ A x ∧ A x ≤ hi) (hH : 0 ≤ H) (n : ℕ)
    (hrows : ∀ m, m + 1 ≤ n → ∀ y ∈ Icc a' b',
      |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (A x)) (Icc a' b')) (Icc a' b') y| ≤
          H * W (m + 1)) :
    Kit.Weight.Bdd (hi * (2 ^ n * K * H + 1) ^ n) W n A (Icc a' b') ∧
    Kit.Weight.Bdd (lo⁻¹ * (2 ^ n * K * H + 1) ^ n) W n (fun x ↦ (A x)⁻¹) (Icc a' b') := by
  have hU := uniqueDiffOn_Icc hab
  have hpos : ∀ x ∈ Icc a' b', 0 < A x := fun x hx ↦ hlo.trans_le (hwin x hx).1
  have hlogC : ContDiffOn ℝ ∞ (fun x ↦ Real.log (A x)) (Icc a' b') :=
    hAC.log fun x hx ↦ (hpos x hx).ne'
  have hhC : ContDiffOn ℝ ∞ (derivWithin (fun x ↦ Real.log (A x)) (Icc a' b')) (Icc a' b') :=
    hlogC.derivWithin hU (by simp)
  have hder : ∀ x ∈ Icc a' b', HasDerivWithinAt (fun x ↦ Real.log (A x))
      (derivWithin (fun x ↦ Real.log (A x)) (Icc a' b') x) (Icc a' b') x :=
    fun x hx ↦ ((hlogC x hx).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hA : ∀ x ∈ Icc a' b', HasDerivWithinAt A
      (derivWithin (fun x ↦ Real.log (A x)) (Icc a' b') x * A x) (Icc a' b') x := by
    intro x hx
    have h := (hder x hx).exp
    have heq : ∀ y ∈ Icc a' b', Real.exp (Real.log (A y)) = A y :=
      fun y hy ↦ Real.exp_log (hpos y hy)
    have h' := h.congr (fun y hy ↦ (heq y hy).symm) (heq x hx).symm
    rw [heq x hx] at h'
    simpa [mul_comm] using h'
  have hAinv : ∀ x ∈ Icc a' b', HasDerivWithinAt (fun x ↦ (A x)⁻¹)
      ((-derivWithin (fun x ↦ Real.log (A x)) (Icc a' b') x) * (A x)⁻¹) (Icc a' b') x := by
    intro x hx
    have h := (hA x hx).inv (hpos x hx).ne'
    have hAx : A x ≠ 0 := (hpos x hx).ne'
    have heq : -(derivWithin (fun x ↦ Real.log (A x)) (Icc a' b') x * A x) / A x ^ 2 =
        (-derivWithin (fun x ↦ Real.log (A x)) (Icc a' b') x) * (A x)⁻¹ := by grind
    rw [heq] at h; exact h
  have hinvC : ContDiffOn ℝ ∞ (fun x ↦ (A x)⁻¹) (Icc a' b') := hAC.inv fun x hx ↦ (hpos x hx).ne'
  have h0A : ∀ x ∈ Icc a' b', |A x| ≤ hi * W 0 := by
    intro x hx
    rw [abs_of_pos (hpos x hx)]
    have hhi : 0 ≤ hi := (hpos x hx).le.trans (hwin x hx).2
    nlinarith [(hwin x hx).2]
  have h0inv : ∀ x ∈ Icc a' b', |(A x)⁻¹| ≤ lo⁻¹ * W 0 := by
    intro x hx
    rw [abs_of_pos (inv_pos.2 (hpos x hx))]
    have h1 : (A x)⁻¹ ≤ lo⁻¹ := by rw [inv_le_inv₀ (hpos x hx) hlo]; exact (hwin x hx).1
    have h2 : 0 ≤ lo⁻¹ := (inv_pos.2 hlo).le
    nlinarith
  have hrows' : ∀ m, m + 1 ≤ n → ∀ y ∈ Icc a' b',
      |iteratedDerivWithin m (fun x ↦ -derivWithin (fun x ↦ Real.log (A x)) (Icc a' b') x)
          (Icc a' b') y| ≤ H * W (m + 1) := by
    intro m hm y hy
    rw [iteratedDerivWithin_fun_neg, abs_neg]; exact hrows m hm y hy
  exact ⟨fan_kit_aux_ode hab hW hAC hhC hA hH h0A n hrows,
    fan_kit_aux_ode hab hW hinvC hhC.neg hAinv hH h0inv n hrows'⟩

/-- `Theta 0 · xi 0 = -Agrad 0 ξ̂_0`. -/
theorem fan_step_logA_aux_theta_xi0 (T : TowerData κ Pr) (y : ℝ) :
    T.Theta 0 y • T.xi 0 y = -(T.Agrad 0 y) • unitVec (T.xiN 0 y) := by
  obtain ⟨hn, hΘ, hA, -⟩ := TowerEstimates.TowerData.RInputs.prelim_aux_base_data T y
  have hN : 0 < T.N 0 := TowerEstimates.TowerData.amp_ode_aux_N_pos T 0
  have hN0 : T.N 0 = T.base.N0 := by simp [TowerData.N]
  rw [hΘ, hA, show T.xi 0 y = T.N 0 • T.xiN 0 y from rfl, unitVec, hn, hN0, smul_smul, smul_smul]
  congr 1
  rw [hN0] at hN
  field_simp

/-- The base site temperature gradient is exactly `Theta 0 · xi 0`. -/
private theorem fan_step_logA_aux_errG_base (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (y : ℝ) (hy : 0 ≤ y)
    (hyT : y < T.Tstar) : Reg.siteG T 0 y - T.Theta 0 y • T.xi 0 y = 0 := by
  obtain ⟨Cε, -, hjets⟩ := hT.jets
  have hSF := staircase_facts NStar Cg T hT
  have h := (hjets 0 y (by rw [hSF.t_zero]; exact hy) hyT).theta
  have hε : T.epsJ Cε 0 = 0 := by simp [TowerData.epsJ]
  rw [hε, zero_mul] at h
  have h0 := norm_le_zero_iff.1 h
  exact h0

/-- Weighted bounds on the feed term from an older layer's site temperature gradient. -/
theorem fan_step_logA_aux_feedTerm (T : TowerData κ Pr) (l l' k a : ℕ) {a' b' M S1 S2 Al G : ℝ}
    (hab : a' < b')
    (hW : Kit.Weight.SubMult M (fun i ↦ T.Ufan l k i)) (hW0 : 1 ≤ T.Ufan l k 0) (hM0 : 0 ≤ M)
    (hne : ∀ s ∈ Icc a' b', T.xiN l s ≠ 0) (hne' : ∀ s ∈ Icc a' b', T.xiN l' s ≠ 0)
    (hτC : ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a' b'))
    (hτ'C : ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a' b'))
    (hAC : ContDiffOn ℝ ∞ (T.Agrad l') (Icc a' b'))
    (hEC : ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Icc a' b'))
    (hθξ : ∀ s ∈ Icc a' b', T.Theta l' s • T.xi l' s = -(T.Agrad l' s) • unitVec (T.xiN l' s))
    (hψ1 : T.psi0 (l' + 1) ≤ 1) (hψ0 : 0 ≤ T.psi0 (l' + 1))
    (hS2 : S2 = (2 * M + 1) * (2 ^ a * M * ((2 * M) ^ 2 + 1) + 1) ^ a)
    (hτl : Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan l k i) a (T.tauTilt l) (Icc a' b'))
    (hτl' : Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan l k i) a
      (T.tauTilt l') (Icc a' b'))
    (hAl' : Kit.Weight.Bdd Al (fun i ↦ T.Ufan l k i) a (T.Agrad l') (Icc a' b'))
    (hcosl : Kit.Weight.Bdd (M * S1) (fun i ↦ T.Ufan l k i) a (fun x ↦
      Real.cos (T.tauTilt l x)) (Icc a' b'))
    (hsinl : Kit.Weight.Bdd (M * S1) (fun i ↦ T.Ufan l k i) a (fun x ↦
      Real.sin (T.tauTilt l x)) (Icc a' b'))
    (hGi : ∀ i : Fin 2, Kit.Weight.Bdd G (fun i ↦ T.Ufan l k i) a
      (fun s ↦ inner ℝ (e i) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b')) :
    ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (perp (unitVec (T.xiN l s))) (Reg.siteG T l' s)) (Icc a' b') ∧
    Kit.Weight.Bdd (2 ^ a * M * Al * (2 * M * S2) + 2 * (2 ^ a * M * (M * S1) * G))
      (fun i ↦ T.Ufan l k i) a
      (fun s ↦ inner ℝ (perp (unitVec (T.xiN l s))) (Reg.siteG T l' s)) (Icc a' b') := by
  have hGiC : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun s ↦
      inner ℝ (e i) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b') :=
    fun i ↦ contDiffOn_const.inner ℝ hEC
  have hcoslC : ContDiffOn ℝ ∞ (fun x ↦ Real.cos (T.tauTilt l x)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hτC
  have hsinlC : ContDiffOn ℝ ∞ (fun x ↦ Real.sin (T.tauTilt l x)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hτC
  have hτd : Kit.Weight.Bdd (2 * (M * T.psi0 (l' + 1))) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ T.tauTilt l' s - T.tauTilt l s) (Icc a' b') :=
    (fan_step_logA_aux_bddSub hab hτ'C hτC hτl' hτl).mono le_rfl (le_of_eq (by ring)) hW
  have hτdC : ContDiffOn ℝ ∞ (fun s ↦ T.tauTilt l' s - T.tauTilt l s) (Icc a' b') := hτ'C.sub hτC
  have hF0 : 0 ≤ 2 * (M * T.psi0 (l' + 1)) := by have := mul_nonneg hM0 hψ0; linarith
  have hsind := (fan_kit_aux_sincos hab hW hW0 hτdC hF0 a hτd).1
  have hF2 : 2 * (M * T.psi0 (l' + 1)) ≤ 2 * M := by nlinarith
  have hSd : (2 * (M * T.psi0 (l' + 1)) + 1) *
      (2 ^ a * M * ((2 * (M * T.psi0 (l' + 1))) ^ 2 + 1) + 1) ^ a ≤ S2 := by
    rw [hS2]; exact fan_kit_aux_cmono a hM0 hF0 hF2
  have hSd0 : 0 ≤ (2 * (M * T.psi0 (l' + 1)) + 1) *
      (2 ^ a * M * ((2 * (M * T.psi0 (l' + 1))) ^ 2 + 1) + 1) ^ a := by
    positivity
  have hsin : Kit.Weight.Bdd (2 * M * S2) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ Real.sin (T.tauTilt l' s - T.tauTilt l s)) (Icc a' b') :=
    hsind.mono le_rfl (mul_le_mul hF2 hSd hSd0 (by linarith)) hW
  have hsinC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (T.tauTilt l' s - T.tauTilt l s)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hτdC
  have hAsin : Kit.Weight.Bdd (2 ^ a * M * Al * (2 * M * S2)) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ T.Agrad l' s * Real.sin (T.tauTilt l' s - T.tauTilt l s)) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hAC.of_le (by exact_mod_cast le_top))
      (hsinC.of_le (by exact_mod_cast le_top)) hAl' hsin
  have hcG : Kit.Weight.Bdd (2 ^ a * M * (M * S1) * G) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ Real.cos (T.tauTilt l s) *
        inner ℝ (e 0) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hcoslC.of_le (by exact_mod_cast le_top))
      ((hGiC 0).of_le (by exact_mod_cast le_top)) hcosl (hGi 0)
  have hsG : Kit.Weight.Bdd (2 ^ a * M * (M * S1) * G) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ Real.sin (T.tauTilt l s) *
        inner ℝ (e 1) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hsinlC.of_le (by exact_mod_cast le_top))
      ((hGiC 1).of_le (by exact_mod_cast le_top)) hsinl (hGi 1)
  have hcGC : ContDiffOn ℝ ∞ (fun s ↦
      Real.cos (T.tauTilt l s) * inner ℝ (e 0) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s))
      (Icc a' b') := hcoslC.mul (hGiC 0)
  have hsGC : ContDiffOn ℝ ∞ (fun s ↦
      Real.sin (T.tauTilt l s) * inner ℝ (e 1) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s))
      (Icc a' b') := hsinlC.mul (hGiC 1)
  have hAsinC : ContDiffOn ℝ ∞ (fun s ↦ T.Agrad l' s * Real.sin (T.tauTilt l' s - T.tauTilt l s))
      (Icc a' b') := hAC.mul hsinC
  have hsum3 := Kit.Weight.Bdd.add hab ((hAsinC.add hcGC).of_le (by exact_mod_cast le_top))
      (hsGC.of_le (by exact_mod_cast le_top))
    (Kit.Weight.Bdd.add hab (hAsinC.of_le (by exact_mod_cast le_top))
      (hcGC.of_le (by exact_mod_cast le_top)) hAsin hcG) hsG
  have hid : ∀ s ∈ Icc a' b', inner ℝ (perp (unitVec (T.xiN l s))) (Reg.siteG T l' s) =
      -((T.Agrad l' s * Real.sin (T.tauTilt l' s - T.tauTilt l s) +
        Real.cos (T.tauTilt l s) * inner ℝ (e 0) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) +
        Real.sin (T.tauTilt l s) *
          inner ℝ (e 1) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) := by
    intro s hs
    obtain ⟨hpi, hsn⟩ := fan_step_logA_aux_perp_inner T l l' s (hne s hs) (hne' s hs)
    have h2 : inner ℝ (perp (unitVec (T.xiN l s))) (T.Theta l' s • T.xi l' s) =
        -(T.Agrad l' s * Real.sin (T.tauTilt l' s - T.tauTilt l s)) := by
      rw [hθξ s hs, inner_smul_right, hsn]; ring
    have hE : Reg.siteG T l' s = (Reg.siteG T l' s - T.Theta l' s • T.xi l' s) +
        T.Theta l' s • T.xi l' s := by abel
    conv_lhs => rw [hE]
    rw [inner_add_right, hpi (Reg.siteG T l' s - T.Theta l' s • T.xi l' s), h2]
    ring
  refine ⟨((hAsinC.add hcGC).add hsGC).neg.congr fun s hs ↦ by rw [hid s hs], ?_⟩
  exact fan_err_exceptional_aux_G_congr hid
      ((fan_step_slow_aux_bdd_neg hsum3).mono le_rfl (le_of_eq (by ring)) hW)

/-- Weighted bounds on the coordinates of the site temperature gradient errors. -/
theorem fan_step_logA_aux_Gi (T : TowerData κ Pr) (l l' k a : ℕ) {a' b' a₂ b₀ C5 CM Af : ℝ}
    (h₀ : 0 ≤ a₂) (ha : a₂ < a') (hab : a' < b') (hb : b' < b₀) (hAf : 0 ≤ Af)
    (hWpos : ∀ i, 0 < T.Ufan l k i) (hW'pos : ∀ i, 0 < T.Ufan l' k i)
    (hEC₂ : ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Icc a₂ b₀))
    (hrow : ∀ i' ≤ a, ∀ z ∈ Icc a' b',
      ‖iteratedDerivWithin i' (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) z‖ ≤
        C5 * T.psi0 (l' + 1) ^ 2 * T.Agrad l' z * T.Ufan l' k i')
    (hA : ∀ z ∈ Icc a' b', 0 ≤ T.Agrad l' z ∧ T.Agrad l' z ≤ 8 * Af)
    (hUm : ∀ i, T.Ufan l' k i ≤ CM * T.Ufan l k i) (hψ2 : T.psi0 (l' + 1) ^ 2 ≤ 1) :
    ∀ i : Fin 2, Kit.Weight.Bdd (8 * |C5| * |CM| * Af) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ inner ℝ (e i) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b') := by
  intro i m hm y hy
  have hEC : ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Icc a' b') :=
    hEC₂.mono (Icc_subset_Icc ha.le hb.le)
  have hrow' : ∀ i' ≤ a, ∀ z ∈ Icc a' b',
      ‖iteratedDerivWithin i' (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) z‖ ≤
        8 * |C5| * |CM| * Af * T.Ufan l k i' := by
    intro i' hi' z hz
    refine (hrow i' hi' z hz).trans ?_
    obtain ⟨hA0, hA8⟩ := hA z hz
    have hUm' : T.Ufan l' k i' ≤ |CM| * T.Ufan l k i' :=
      (hUm i').trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hWpos i').le)
    have h1 : C5 * T.psi0 (l' + 1) ^ 2 * T.Agrad l' z ≤ |C5| * 1 * (8 * Af) :=
      calc C5 * T.psi0 (l' + 1) ^ 2 * T.Agrad l' z ≤ |C5| * T.psi0 (l' + 1) ^ 2 * T.Agrad l' z :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self C5) (sq_nonneg _)) hA0
        _ ≤ |C5| * 1 * (8 * Af) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hψ2 (abs_nonneg _)) hA8 hA0
              (mul_nonneg (abs_nonneg _) zero_le_one)
    calc C5 * T.psi0 (l' + 1) ^ 2 * T.Agrad l' z * T.Ufan l' k i'
        ≤ |C5| * 1 * (8 * Af) * (|CM| * T.Ufan l k i') :=
          mul_le_mul h1 hUm' (hW'pos i').le
            (mul_nonneg (mul_nonneg (abs_nonneg _) zero_le_one) (by linarith))
      _ = 8 * |C5| * |CM| * Af * T.Ufan l k i' := by ring
  have hE := fan_kit_aux_readE hEC₂ h₀ ha hab hb hrow' m hm y hy
  exact (fan_read1_aux_ventry (uniqueDiffOn_Icc hab) hy
      ((hEC y hy).of_le (by exact_mod_cast le_top)) i).trans hE

/-- Weighted bounds on the strain term `⟨ξ̂, D ξ̂⟩` of the log gradient rate. -/
theorem fan_step_logA_aux_strainTerm (T : TowerData κ Pr) (Om : ℝ → ℝ) (Dop : ℝ → (R2 →L[ℝ] R2))
    (l l' k a : ℕ) {a' b' M cE Cσ : ℝ} (hab : a' < b')
    (hW : Kit.Weight.SubMult M (fun i ↦ T.Ufan l k i)) (hW0 : 1 ≤ T.Ufan l k 0) (hM0 : 0 ≤ M)
    (hψ0 : 0 < T.psi0 (l' + 1)) (hψ1 : T.psi0 (l' + 1) ≤ 1) (hσp : 0 < T.sigmaFlat l')
    (hϖ : 0 < T.varpiS l')
    (hCσ : T.sigmaFlat l' * T.psi0 (l' + 1) ≤ |Cσ| * T.varpiS l')
    (hcE : cE = 16 * 4 ^ a * M ^ 2 *
      ((2 * M + 1) ^ 4 * ((2 ^ a * M * (4 * M ^ 2 + 1) + 1) ^ a) ^ 2))
    (hne : ∀ y ∈ Icc a' b', T.xiN l y ≠ 0) (hne' : ∀ y ∈ Icc a' b', T.xiN l' y ≠ 0)
    (hτC : ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a' b'))
    (hτ'C : ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a' b'))
    (hΩC : ContDiffOn ℝ ∞ Om (Icc a' b')) (hDC : ContDiffOn ℝ ∞ Dop (Icc a' b'))
    (hEC : ContDiffOn ℝ ∞ (fun s ↦ Dop s - Om s • Layer.shearCLM (T.xi l' s)) (Icc a' b'))
    (hτ : Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan l k i) a (T.tauTilt l) (Icc a' b'))
    (hτ' : Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan l k i) a (T.tauTilt l') (Icc a' b'))
    (hΩ : Kit.Weight.Bdd (M * T.sigmaFlat l') (fun i ↦ T.Ufan l k i) a Om (Icc a' b'))
    (hE : ∀ i j : Fin 2, Kit.Weight.Bdd (M * T.psi0 (l' + 1) * T.varpiS l') (fun i ↦ T.Ufan l k i) a
      (fun s ↦ inner ℝ (e i) ((Dop s - Om s • Layer.shearCLM (T.xi l' s)) (e j))) (Icc a' b')) :
    ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (unitVec (T.xiN l s)) ((Dop s) (unitVec (T.xiN l s))))
      (Icc a' b') ∧
    Kit.Weight.Bdd (cE * (M * M * |Cσ| + M) * T.varpiS l') (fun i ↦ T.Ufan l k i) a
      (fun s ↦ inner ℝ (unitVec (T.xiN l s)) ((Dop s) (unitVec (T.xiN l s)))) (Icc a' b') := by
  have hP0 : 0 ≤ M * T.psi0 (l' + 1) := mul_nonneg hM0 hψ0.le
  have h :=
    (fan_entry_rows T Om Dop l l' hab a hW hW0 hP0 (mul_nonneg hM0 hσp.le)
        (mul_nonneg hP0 hϖ.le) hne hne'
    hτC hτ'C hΩC hEC hτ hτ' hΩ hE).2.1
  have huC : ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.xiN l s)) (Icc a' b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦
        ((-Real.sin (T.tauTilt l s)) • e 0 + Real.cos (T.tauTilt l s) • e 1 : R2)) (Icc a' b') :=
      (((Real.contDiff_sin.comp_contDiffOn hτC).neg.smul contDiffOn_const).add
        ((Real.contDiff_cos.comp_contDiffOn hτC).smul contDiffOn_const))
    exact h.congr fun s hs ↦ (fan_frame T l l s (hne s hs) (hne s hs) 0).1
  refine ⟨huC.inner ℝ (hDC.clm_apply huC), h.mono le_rfl ?_ hW⟩
  have hcE0 : 0 ≤ cE := by rw [hcE]; positivity
  have hPM : M * T.psi0 (l' + 1) ≤ M := by nlinarith
  have hc_le : 16 * 4 ^ a * M ^ 2 * ((2 * (M * T.psi0 (l' + 1)) + 1) ^ 4 *
      ((2 ^ a * M * (4 * (M * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a) ^ 2) ≤ cE := by
    rw [hcE]
    gcongr
  have hsize : M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) + M * T.psi0 (l' + 1) * T.varpiS l' ≤
      (M * M * |Cσ| + M) * T.varpiS l' := by nlinarith
  calc 16 * 4 ^ a * M ^ 2 * ((2 * (M * T.psi0 (l' + 1)) + 1) ^ 4 *
        ((2 ^ a * M * (4 * (M * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a) ^ 2) *
        (M * T.sigmaFlat l' * (M * T.psi0 (l' + 1)) + M * T.psi0 (l' + 1) * T.varpiS l')
      ≤ cE * ((M * M * |Cσ| + M) * T.varpiS l') :=
        mul_le_mul hc_le hsize (add_nonneg (mul_nonneg (mul_nonneg hM0 hσp.le) hP0)
          (mul_nonneg hP0 hϖ.le)) hcE0
    _ = cE * (M * M * |Cσ| + M) * T.varpiS l' := by ring

/-- The size arithmetic of the feed term. -/
theorem fan_step_logA_aux_feedSize {M R Cfeed cρ Cσ σ ψ ϖ Am Al ρ : ℝ} (a : ℕ)
    (hM0 : 0 ≤ M) (hR0 : 0 ≤ R)
    (hCf0 : 0 ≤ Cfeed) (hcρ : 0 < cρ) (hAl : 0 < Al) (hAm : 0 < Am) (hrec : Al = ρ * Am)
    (hρψ : cρ ≤ ρ * ψ ^ 2)
    (hσ : 0 < σ) (hψ0 : 0 < ψ) (hψ1 : ψ ≤ 1) (hϖ : 0 < ϖ) (hCσ : σ * ψ ≤ |Cσ| * ϖ) :
    2 ^ a * M * (2 ^ a * M * (M * σ) * ((Al / 2)⁻¹ * R)) * (Cfeed * (2 * Am)) ≤
      4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed) * cρ⁻¹ * |Cσ| * ϖ := by
  have hratio : Am / Al ≤ cρ⁻¹ * ψ ^ 2 := by
    have h1 : 1 ≤ cρ⁻¹ * (ρ * ψ ^ 2) := by
      calc (1 : ℝ) = cρ⁻¹ * cρ := (inv_mul_cancel₀ hcρ.ne').symm
        _ ≤ cρ⁻¹ * (ρ * ψ ^ 2) := mul_le_mul_of_nonneg_left hρψ (inv_pos.2 hcρ).le
    rw [div_le_iff₀ hAl, hrec]
    calc Am = 1 * Am := (one_mul _).symm
      _ ≤ cρ⁻¹ * (ρ * ψ ^ 2) * Am := mul_le_mul_of_nonneg_right h1 hAm.le
      _ = cρ⁻¹ * ψ ^ 2 * (ρ * Am) := by ring
  have hrew : 2 ^ a * M * (2 ^ a * M * (M * σ) * ((Al / 2)⁻¹ * R)) * (Cfeed * (2 * Am)) =
      (4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed)) * (σ * (Am / Al)) := by
    have hAl' : Al ≠ 0 := hAl.ne'
    rw [show (4 : ℝ) ^ a = 2 ^ a * 2 ^ a by rw [← mul_pow]; norm_num]
    field_simp
  rw [hrew]
  have hσψ : σ * ψ ^ 2 ≤ |Cσ| * ϖ := by
    calc σ * ψ ^ 2 = (σ * ψ) * ψ := by ring
      _ ≤ (|Cσ| * ϖ) * 1 := mul_le_mul hCσ hψ1 hψ0.le (mul_nonneg (abs_nonneg _) hϖ.le)
      _ = |Cσ| * ϖ := mul_one _
  have hbase : 0 ≤ 4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed) := by positivity
  calc (4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed)) * (σ * (Am / Al))
      ≤ (4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed)) * (σ * (cρ⁻¹ * ψ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio hσ.le) hbase
    _ = (4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed)) * cρ⁻¹ * (σ * ψ ^ 2) := by ring
    _ ≤ (4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed)) * cρ⁻¹ * (|Cσ| * ϖ) :=
        mul_le_mul_of_nonneg_left hσψ (mul_nonneg hbase (inv_pos.2 hcρ).le)
    _ = 4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed) * cρ⁻¹ * |Cσ| * ϖ := by ring

set_option maxHeartbeats 400000 in
-- 329381 heartbeats: 31 `omega`, 27 `linarith`, 11 `positivity`; 328-line proof, 6-line statement
/-- The fan step for the log gradient sizes: the derivative of order `a + 1` is at most a constant
times the fan sum. -/
theorem fan_step_logA (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (a : ℕ) (hfan : FanBounds T a) :
    ∃ C : ℝ, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin (a + 1) (fun x ↦ Real.log (T.Agrad l x)) (Ici 0) t'| ≤
          C * T.Ufan l k (a + 1) := by
  have hcur := fan_currency NStar T hT.toCore
  obtain ⟨⟨cρ, hcρ, hρψ⟩, hArec, hρ10, -⟩ := fan_rho_psi NStar Cg T hT
  obtain ⟨M, hM1, hread⟩ := fan_kit NStar Cg hNuni T hT a hfan hcur
  obtain ⟨hψmono, hϖmono, hpos, ⟨Cσ, hσ⟩, _, ⟨CU, hU⟩, _, _, hshift, ⟨C10, h10⟩, -, -⟩ := hcur
  obtain ⟨C5, h5⟩ := hfan.err
  obtain ⟨CM, hCM⟩ := (fan_sched NStar T hT.toCore).U_mono
  have hSF := staircase_facts NStar Cg T hT
  have hκ := hT.klog.1
  have hM0 : 0 ≤ M := by linarith
  have hψ : ∀ m, 0 < T.psi0 (m + 1) := fun m ↦ (hpos m).1
  have hϖ : ∀ m, 0 < T.varpiS m := fun m ↦ (hpos m).2.1
  have hσp : ∀ m, 0 < T.sigmaFlat m := fun m ↦ (hpos m).2.2
  have hCσ0 : ∀ m, T.sigmaFlat m * T.psi0 (m + 1) ≤ |Cσ| * T.varpiS m := fun m ↦
    (hσ m).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hϖ m).le)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 ^ a * M * M + 1) ^ a := ⟨_, rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ S1 : ℝ, S1 = (M + 1) * (2 ^ a * M * (M ^ 2 + 1) + 1) ^ a := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2 : ℝ, S2 = (2 * M + 1) * (2 ^ a * M * ((2 * M) ^ 2 + 1) + 1) ^ a :=
    ⟨_, rfl⟩
  obtain ⟨cE, hcE⟩ : ∃ cE : ℝ, cE =
      16 * 4 ^ a * M ^ 2 * ((2 * M + 1) ^ 4 * ((2 ^ a * M * (4 * M ^ 2 + 1) + 1) ^ a) ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨Cfeed, hCfeed⟩ : ∃ Cfeed : ℝ,
      Cfeed = 2 ^ a * M * (8 * R) * (2 * M * S2) + 2 * (2 ^ a * M * (M * S1) * (8 * |C5| * |CM|)) :=
        ⟨_, rfl⟩
  obtain ⟨Cfd, hCfd⟩ : ∃ Cfd : ℝ, Cfd = 4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed) * cρ⁻¹ * |Cσ| :=
    ⟨_, rfl⟩
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = cE * (M * M * |Cσ| + M) * |C10| := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hS10 : 0 ≤ S1 := by rw [hS1]; positivity
  have hS20 : 0 ≤ S2 := by rw [hS2]; positivity
  have hcE0 : 0 ≤ cE := by rw [hcE]; positivity
  have hCfeed0 : 0 ≤ Cfeed := by rw [hCfeed]; positivity
  have hCfd0 : 0 ≤ Cfd := by rw [hCfd]; positivity
  have hCst0 : 0 ≤ Cst := by rw [hCst]; positivity
  refine ⟨Cfd + Cst, ?_⟩
  intro k hk l hl t' ht'
  have hk1 : 1 ≤ k + 1 := by omega
  have hAf : ∀ m, m ≤ k + 1 → 0 < T.Aflat m := fun m hm ↦ (hT.state (k + 1) hk1).1.Aflat_pos m hm
  have htkk : T.t k < T.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  have htk1 : T.t (k + 1) < T.Tstar := hSF.t_lt (k + 1)
  have hUpos : 0 < T.Ufan l k (a + 1) := (hU l k hl).pos (a + 1)
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have hconst : (fun x ↦ Real.log (T.Agrad 0 x)) = fun _ ↦ Real.log T.base.A0 := by
      funext x; rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T x).2.2.1]
    rw [hconst, iteratedDerivWithin_const, ite_eq_right (Nat.succ_ne_zero a), abs_zero]
    exact mul_nonneg (add_nonneg hCfd0 hCst0) hUpos.le
  have hψle : ∀ m, m ≤ k → T.psi0 (m + 1) ≤ 1 := fun m hm ↦ by
    have :=
      ((TowerEstimates.TowerData.schedule_sizes T (k + 1) Cg (hT.state (k + 1) hk1)).1 (m + 1)
          (by omega) (by omega)).2.1
    linarith
  obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
  have hAwinI : ∀ l', 1 ≤ l' → l' ≤ k → ∀ y ∈ T.I k, T.Aflat l' / 2 ≤ T.Agrad l' y ∧
      T.Agrad l' y ≤ 8 * T.Aflat l' := by
    intro l' h1 h2 y hy
    exact (hT.older k hk y hy l' h1 h2).1.A_window y
      ⟨(hSF.t_strictMono.monotone (show l' - 1 ≤ k by omega)).trans hy.1, le_rfl⟩
      ((hSF.t_strictMono.monotone h2).trans hy.1)
  have hAC₀ : ContinuousOn (T.Agrad l) (Icc a₀ (T.t (k + 1))) := (hsm l hl).2.2.1.continuousOn
  have htkm : T.t k ∈ Icc a₀ (T.t (k + 1)) := ⟨ha₀.le, htkk.le⟩
  have hAtk : 0 < T.Agrad l (T.t k) := by
    have := (hAwinI l hl1 hl (T.t k) ⟨le_rfl, htkk.le⟩).1; linarith [hAf l (by omega)]
  obtain ⟨δ, hδ, hδ'⟩ := (Metric.continuousWithinAt_iff.1 (hAC₀ _ htkm)) _ hAtk
  have ht0le : 0 ≤ T.t (k - 1) := by
    have := hSF.t_strictMono.monotone (Nat.zero_le (k - 1)); rwa [hSF.t_zero] at this
  have htkmk : T.t (k - 1) < T.t k := hSF.t_strictMono (by omega)
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = max (max a₀ ((T.t (k - 1) + T.t k) / 2)) (T.t k - δ / 2) :=
    ⟨_, rfl⟩
  have ha₁k : a₁ < T.t k := by rw [ha₁]; exact max_lt (max_lt ha₀ (by linarith)) (by linarith)
  have ha₁0 : 0 ≤ a₁ := by
    rw [ha₁]; exact le_trans (le_trans (by linarith) (le_max_right _ _)) (le_max_left _ _)
  have hsub₁ : Icc a₁ (T.t (k + 1)) ⊆ Icc a₀ (T.t (k + 1)) :=
    Icc_subset_Icc (by rw [ha₁]; exact (le_max_left _ _).trans (le_max_left _ _)) le_rfl
  have hApos₁ : ∀ y ∈ Icc a₁ (T.t (k + 1)), 0 < T.Agrad l y := by
    intro y hy
    by_cases hyk : T.t k ≤ y
    · have := (hAwinI l hl1 hl y ⟨hyk, hy.2⟩).1; linarith [hAf l (by omega)]
    · push Not at hyk
      have hdist : dist y (T.t k) < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
        have : T.t k - δ / 2 ≤ y := by rw [ha₁] at hy; exact (le_max_right _ _).trans hy.1
        linarith
      have h := hδ' (hsub₁ hy) hdist
      rw [Real.dist_eq] at h
      by_contra hle; push Not at hle
      have := abs_lt.1 h; linarith
  have hlogC₁ : ContDiffOn ℝ ∞ (fun x ↦ Real.log (T.Agrad l x)) (Icc a₁ (T.t (k + 1))) :=
    ((hsm l hl).2.2.1.mono hsub₁).log fun y hy ↦ (hApos₁ y hy).ne'
  have hgoal := fan_kit_aux_glue (f := fun x ↦ Real.log (T.Agrad l x)) (i := a + 1)
    (B := (Cfd + Cst) * T.Ufan l k (a + 1)) ha₁0 ha₁k htkk hlogC₁ ?_
  · exact hgoal t' ht'
  intro a' b' hka hab hbk x hx
  obtain ⟨hneJ, hsmJ, hW, hW0, hτold, -, hΩold, hEold, hlog⟩ := hread k hk l hl a' b' hka hab hbk
  have hJ : ∀ y ∈ Icc a' b', y ∈ Ioo (T.t k) (T.t (k + 1)) ∧ y < T.Tstar ∧ y ∈ T.I k :=
    fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, lt_trans (by linarith [hy.2]) htk1,
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hUJ := uniqueDiffOn_Icc hab
  have hAwin : ∀ l', l' ≤ k → ∀ y ∈ Icc a' b', T.Aflat l' / 2 ≤ T.Agrad l' y ∧
      T.Agrad l' y ≤ 8 * T.Aflat l' := by
    intro l' hl' y hy
    rcases Nat.eq_zero_or_pos l' with rfl | h1
    · have h1 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T y).2.2.1
      have h2 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T (T.t 0)).2.2.1
      have heq : T.Agrad 0 y = T.Aflat 0 := by unfold TowerData.Aflat; rw [h1, h2]
      rw [heq]; constructor <;> linarith [hAf 0 (by omega)]
    · exact hAwinI l' h1 hl' y (hJ y hy).2.2
  have hArow : ∀ l', l' ≤ l →
      Kit.Weight.Bdd (8 * T.Aflat l' * R) (fun i ↦ T.Ufan l k i) a (T.Agrad l') (Icc a' b') ∧
      Kit.Weight.Bdd ((T.Aflat l' / 2)⁻¹ * R) (fun i ↦ T.Ufan l k i) a (fun x ↦ (T.Agrad l' x)⁻¹)
        (Icc a' b') := by
    intro l' hl'
    have h := fan_step_logA_aux_Arow hab hW hW0 (hsmJ l' (by omega)).2.2.1
        (by linarith [hAf l' (by omega)] : 0 < T.Aflat l' / 2)
      (hAwin l' (by omega)) hM0 a (hlog l' hl')
    rw [hR]; exact h
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = (T.t k + a') / 2 := ⟨_, rfl⟩
  have ha₂k : T.t k < a₂ := by rw [ha₂]; linarith
  have ha₂a : a₂ < a' := by rw [ha₂]; linarith
  have ha₂0 : 0 ≤ a₂ := by linarith [hSF.t_strictMono.monotone (Nat.zero_le k), hSF.t_zero]
  have hsub₂ : Icc a₂ (T.t (k + 1)) ⊆ Icc a₀ (T.t (k + 1)) := Icc_subset_Icc (by linarith) le_rfl
  have hsubJ₂ : Icc a' b' ⊆ Icc a₂ (T.t (k + 1)) := Icc_subset_Icc ha₂a.le hbk.le
  have hτl : Kit.Weight.Bdd (M * T.psi0 (l + 1)) (fun i ↦ T.Ufan l k i) a (T.tauTilt l)
      (Icc a' b') := hτold l le_rfl
  have hsincosl := fan_kit_aux_sincos hab hW hW0 (hsmJ l hl).1 (mul_nonneg hM0 (hψ l).le) a hτl
  have hFl : M * T.psi0 (l + 1) ≤ M := by nlinarith [hψle l hl]
  have hSl : (M * T.psi0 (l + 1) + 1) * (2 ^ a * M * ((M * T.psi0 (l + 1)) ^ 2 + 1) + 1) ^ a ≤
      S1 := by
    rw [hS1]; exact fan_kit_aux_cmono a hM0 (mul_nonneg hM0 (hψ l).le) hFl
  have hcosl : Kit.Weight.Bdd (M * S1) (fun i ↦ T.Ufan l k i) a (fun x ↦
      Real.cos (T.tauTilt l x)) (Icc a' b') :=
    hsincosl.2.mono le_rfl (hSl.trans (by nlinarith)) hW
  have hSl0 : 0 ≤ (M * T.psi0 (l + 1) + 1) *
      (2 ^ a * M * ((M * T.psi0 (l + 1)) ^ 2 + 1) + 1) ^ a := by
    have h1 : 0 ≤ M * T.psi0 (l + 1) := mul_nonneg hM0 (hψ l).le
    have h2 : 0 ≤ 2 ^ a * M * ((M * T.psi0 (l + 1)) ^ 2 + 1) :=
      mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) a) hM0) (by positivity)
    exact mul_nonneg (by linarith) (pow_nonneg (by linarith) a)
  have hsinl : Kit.Weight.Bdd (M * S1) (fun i ↦ T.Ufan l k i) a (fun x ↦
      Real.sin (T.tauTilt l x)) (Icc a' b') :=
    hsincosl.1.mono le_rfl (mul_le_mul hFl hSl hSl0 hM0) hW
  have hfeed_term : ∀ l' ∈ Finset.range l,
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (perp (unitVec (T.xiN l s))) (Reg.siteG T l' s)) (Icc a' b') ∧
      Kit.Weight.Bdd (Cfeed * T.Aflat l') (fun i ↦ T.Ufan l k i) a
        (fun s ↦ inner ℝ (perp (unitVec (T.xiN l s))) (Reg.siteG T l' s)) (Icc a' b') := by
    intro l' hl'm
    have hl'l : l' < l := Finset.mem_range.1 hl'm
    have hl'k : l' ≤ k := by omega
    have hAl'0 : 0 < T.Aflat l' := hAf l' (by omega)
    have hEC₂ : ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s)
        (Icc a₂ (T.t (k + 1))) := by
      rcases Nat.eq_zero_or_pos l' with rfl | h1
      · exact contDiffOn_const.congr fun y hy ↦
          fan_step_logA_aux_errG_base NStar Cg T hT y (ha₂0.trans hy.1) (lt_of_le_of_lt hy.2 htk1)
      · exact fan_read1_aux_errG_smooth NStar Cg hNuni T hT k hk l' h1 hl'k a₂
          ((hSF.t_strictMono.monotone hl'k).trans ha₂k.le) ((hsm l' hl'k).1.mono hsub₂)
            ((hsm l' hl'k).2.2.1.mono hsub₂)
    have hEC : ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Icc a' b') :=
      hEC₂.mono hsubJ₂
    have hGi : ∀ i : Fin 2, Kit.Weight.Bdd (8 * |C5| * |CM| * T.Aflat l') (fun i ↦ T.Ufan l k i) a
        (fun s ↦ inner ℝ (e i) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a' b') := by
      rcases Nat.eq_zero_or_pos l' with rfl | h1
      · intro i m _ y hy
        have h0 : ∀ z ∈ Icc a' b', inner ℝ (e i) (Reg.siteG T 0 z - T.Theta 0 z • T.xi 0 z) =
            (0 : ℝ) := fun z hz ↦ by
          rw [fan_step_logA_aux_errG_base NStar Cg T hT z (ha₂0.trans (hsubJ₂ hz).1)
              (hJ z hz).2.1, inner_zero_right]
        rw [iteratedDerivWithin_congr h0 hy, iteratedDerivWithin_const]
        simp only [ite_self, abs_zero]
        exact mul_nonneg (mul_nonneg (by positivity) hAl'0.le) ((hU l k hl).pos m).le
      · exact fan_step_logA_aux_Gi T l l' k a ha₂0 ha₂a hab hbk hAl'0.le (hU l k hl).pos
            (hU l' k hl'k).pos hEC₂
          (fun i' hi' z hz ↦
            (h5 i' hi' k hk l' h1 (by omega) z ⟨(hJ z hz).2.2.1, (hJ z hz).1.2⟩ (hJ z hz).2.1).2)
          (fun z hz ↦ ⟨by linarith [(hAwin l' hl'k z hz).1], (hAwin l' hl'k z hz).2⟩)
          (fun i' ↦ hCM l' l k i' hl'l.le hl) (by nlinarith [hψle l' hl'k, hψ l'])
    have hθξ : ∀ s ∈ Icc a' b', T.Theta l' s • T.xi l' s =
        -(T.Agrad l' s) • unitVec (T.xiN l' s) := by
      intro s hs
      rcases Nat.eq_zero_or_pos l' with rfl | h1
      · exact fan_step_logA_aux_theta_xi0 T s
      · exact (fan_read1_aux_theta_xi NStar Cg T hT k l' h1 hl'k s
          ⟨(hSF.t_strictMono.monotone hl'k).trans (hJ s hs).1.1.le, (hJ s hs).1.2.le⟩).2
    have h := fan_step_logA_aux_feedTerm T l l' k a hab hW hW0 hM0 (hneJ l (by omega))
        (hneJ l' (by omega))
      (hsmJ l hl).1 (hsmJ l' hl'k).1 (hsmJ l' hl'k).2.2.1 hEC hθξ (hψle l' hl'k) (hψ l').le hS2
      (hτl.mono le_rfl (mul_le_mul_of_nonneg_left (hψmono l' l hl'l.le) hM0) hW) (hτold l' hl'l.le)
      (hArow l' hl'l.le).1 hcosl hsinl hGi
    exact ⟨h.1, h.2.mono le_rfl (le_of_eq (by rw [hCfeed]; ring)) hW⟩
  have hFSC : ContDiffOn ℝ ∞ (fun s ↦ ∑ l' ∈ Finset.range l,
      inner ℝ (perp (unitVec (T.xiN l s))) (Reg.siteG T l' s))
      (Icc a' b') := ContDiffOn.sum fun l' hl' ↦ (hfeed_term l' hl').1
  have hFS : Kit.Weight.Bdd (Cfeed * (2 * T.Aflat (l - 1))) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ ∑ l' ∈ Finset.range l, inner ℝ (perp (unitVec (T.xiN l s))) (Reg.siteG T l' s))
        (Icc a' b') := by
    intro m hm y hy
    have h := fan_kit_aux_sum_gen hab (Finset.range l)
      (fun l' s ↦ inner ℝ (perp (unitVec (T.xiN l s))) (Reg.siteG T l' s))
        (fun l' ↦ Cfeed * T.Aflat l')
      (fun _ i ↦ T.Ufan l k i) (fun l' hl' ↦ (hfeed_term l' hl').1) (fun l' hl' ↦
        (hfeed_term l' hl').2) m hm y hy
    refine h.trans ?_
    have hsumA := fan_step_logA_aux_aflat_sum T (hAf 0 (by omega)).le hArec hρ10 l hl1
    calc ∑ l' ∈ Finset.range l, Cfeed * T.Aflat l' * T.Ufan l k m
        = Cfeed * T.Ufan l k m * ∑ l' ∈ Finset.range l, T.Aflat l' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Cfeed * T.Ufan l k m * (2 * T.Aflat (l - 1)) :=
          mul_le_mul_of_nonneg_left hsumA (mul_nonneg hCfeed0 ((hU l k hl).pos m).le)
      _ = Cfeed * (2 * T.Aflat (l - 1)) * T.Ufan l k m := by ring
  have hΩl := hΩold l le_rfl
  have hΩC := (hsmJ l hl).2.1
  have hinvC : ContDiffOn ℝ ∞ (fun x ↦ (T.Agrad l x)⁻¹) (Icc a' b') :=
    (hsmJ l hl).2.2.1.inv fun y hy ↦ by linarith [(hAwin l hl y hy).1, hAf l (by omega)]
  have hΩinv : Kit.Weight.Bdd (2 ^ a * M * (M * T.sigmaFlat l) * ((T.Aflat l / 2)⁻¹ * R))
      (fun i ↦ T.Ufan l k i) a
      (fun s ↦ T.Omega l s * (T.Agrad l s)⁻¹) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hΩC.of_le (by exact_mod_cast le_top))
      (hinvC.of_le (by exact_mod_cast le_top)) hΩl (hArow l le_rfl).2
  have hfeed :
      Kit.Weight.Bdd (2 ^ a * M * (2 ^ a * M * (M * T.sigmaFlat l) * ((T.Aflat l / 2)⁻¹ * R)) *
      (Cfeed * (2 * T.Aflat (l - 1)))) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ T.Omega l s * (T.Agrad l s)⁻¹ *
        ∑ l' ∈ Finset.range l, inner ℝ (perp (unitVec (T.xiN l s)))
          (Reg.siteG T l' s)) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW ((hΩC.mul hinvC).of_le (by exact_mod_cast le_top))
      (hFSC.of_le (by exact_mod_cast le_top)) hΩinv hFS
  have hfeedC : ContDiffOn ℝ ∞ (fun s ↦ T.Omega l s * (T.Agrad l s)⁻¹ *
      ∑ l' ∈ Finset.range l, inner ℝ (perp (unitVec (T.xiN l s))) (Reg.siteG T l' s)) (Icc a'
        b') := (hΩC.mul hinvC).mul hFSC
  have hfeed_size : 2 ^ a * M * (2 ^ a * M * (M * T.sigmaFlat l) * ((T.Aflat l / 2)⁻¹ * R)) *
      (Cfeed * (2 * T.Aflat (l - 1))) ≤ Cfd * T.varpiS l := by
    rw [hCfd]
    exact fan_step_logA_aux_feedSize a hM0 hR0 hCfeed0 hcρ (hAf l (by omega))
        (hAf (l - 1) (by omega)) (hArec l hl1)
      (hρψ l hl1) (hσp l) (hψ l) (hψle l hl) (hϖ l) (hCσ0 l)
  have hfeed' : Kit.Weight.Bdd (Cfd * T.varpiS l) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ T.Omega l s * (T.Agrad l s)⁻¹ *
        ∑ l' ∈ Finset.range l, inner ℝ (perp (unitVec (T.xiN l s)))
          (Reg.siteG T l' s)) (Icc a' b') :=
    hfeed.mono le_rfl hfeed_size hW
  have hstrain_term : ∀ l' ∈ Finset.range l,
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (unitVec (T.xiN l s))
        ((Reg.siteD T l' s) (unitVec (T.xiN l s)))) (Icc a' b') ∧
      Kit.Weight.Bdd (cE * (M * M * |Cσ| + M) * T.varpiS l') (fun i ↦ T.Ufan l k i) a
        (fun s ↦ inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (unitVec (T.xiN l s))))
          (Icc a' b') := by
    intro l' hl'm
    have hl'l : l' < l := Finset.mem_range.1 hl'm
    have hl'k : l' ≤ k := by omega
    exact fan_step_logA_aux_strainTerm T (T.Omega l') (Reg.siteD T l') l l' k a hab hW hW0 hM0
        (hψ l') (hψle l' hl'k) (hσp l') (hϖ l') (hCσ0 l') hcE
      (hneJ l (by omega)) (hneJ l' (by omega)) (hsmJ l hl).1 (hsmJ l' hl'k).1 (hsmJ l' hl'k).2.1
        (hsmJ l' hl'k).2.2.2.1
      (hsmJ l' hl'k).2.2.2.2 (hτl.mono le_rfl
        (mul_le_mul_of_nonneg_left (hψmono l' l hl'l.le) hM0) hW)
      (hτold l' hl'l.le) (hΩold l' hl'l.le) (fun i j ↦ hEold l' hl'l.le (by omega) i j)
  have hSTC : ContDiffOn ℝ ∞ (fun s ↦ ∑ l' ∈ Finset.range l,
      inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (unitVec (T.xiN l s)))) (Icc a' b') :=
    ContDiffOn.sum fun l' hl' ↦ (hstrain_term l' hl').1
  have hST : Kit.Weight.Bdd (Cst * T.varpiS l) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ ∑ l' ∈ Finset.range l,
        inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (unitVec (T.xiN l s))))
      (Icc a' b') := by
    intro m hm y hy
    have h := fan_kit_aux_sum_gen hab (Finset.range l)
      (fun l' s ↦ inner ℝ (unitVec (T.xiN l s)) ((Reg.siteD T l' s) (unitVec (T.xiN l s))))
      (fun l' ↦ cE * (M * M * |Cσ| + M) * T.varpiS l') (fun _ i ↦ T.Ufan l k i)
      (fun l' hl' ↦ (hstrain_term l' hl').1) (fun l' hl' ↦ (hstrain_term l' hl').2) m hm y hy
    refine h.trans ?_
    have hsumϖ : ∑ l' ∈ Finset.range l, T.varpiS l' ≤ |C10| * T.varpiS l := by
      have hs1 := h10 0 l hl1
      simp only [zero_add, pow_one] at hs1
      calc ∑ l' ∈ Finset.range l, T.varpiS l' ≤ C10 * T.varpiS (l - 1) := hs1
        _ ≤ |C10| * T.varpiS (l - 1) := mul_le_mul_of_nonneg_right (le_abs_self _) (hϖ _).le
        _ ≤ |C10| * T.varpiS l :=
          mul_le_mul_of_nonneg_left (hϖmono (l - 1) l (by omega)) (abs_nonneg _)
    calc ∑ l' ∈ Finset.range l, cE * (M * M * |Cσ| + M) * T.varpiS l' * T.Ufan l k m
        = cE * (M * M * |Cσ| + M) * T.Ufan l k m * ∑ l' ∈ Finset.range l, T.varpiS l' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ cE * (M * M * |Cσ| + M) * T.Ufan l k m * (|C10| * T.varpiS l) :=
          mul_le_mul_of_nonneg_left hsumϖ (mul_nonneg (by positivity) ((hU l k hl).pos m).le)
      _ = Cst * T.varpiS l * T.Ufan l k m := by rw [hCst]; ring
  have hA4 : T.Aflat4 l ≠ 0 := by
    obtain ⟨R', _, _, hA1', -⟩ :=
      fan_order0_aux_kin2 NStar Cg T hT l (k + 1) hl1 (by omega) _ ⟨le_rfl,
          (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
    have htInl : T.tIn l ≤ T.t (k + 1) := hSF.t_strictMono.monotone (show l - 1 ≤ k + 1 by omega)
    have : (T.bg l (T.t (k + 1))).Aflat = T.Aflat4 l := by
      simp only [TowerData.Aflat4, TowerData.Glt, Background.Aflat, Background.G, TowerData.bg,
          min_self, min_eq_left htInl]
    rw [← this]; linarith
  have hder : ∀ y ∈ Icc a' b', derivWithin (fun x ↦ Real.log (T.Agrad l x)) (Icc a' b') y =
      T.Omega l y * (T.Agrad l y)⁻¹ * (∑ l' ∈ Finset.range l,
        inner ℝ (perp (unitVec (T.xiN l y))) (Reg.siteG T l' y)) -
      ∑ l' ∈ Finset.range l, inner ℝ (unitVec (T.xiN l y))
        ((Reg.siteD T l' y) (unitVec (T.xiN l y))) := by
    intro y hy
    obtain ⟨-, -, -, hR2, hD, -⟩ := fan_ident NStar Cg T hT k hk y (hJ y hy).1 (hJ y hy).2.1
    have hd := (hR2 l hl1 hl).hasDerivWithinAt (s := Icc a' b')
    rw [hd.derivWithin (hUJ y hy)]
    have h0 := hneJ l (by omega) y hy
    have hΘneg : T.Theta l y < 0 := by
      have hΘ := (fan_read1_aux_theta_xi NStar Cg T hT k l hl1 hl y
        ⟨(hSF.t_strictMono.monotone hl).trans (hJ y hy).1.1.le, (hJ y hy).1.2.le⟩).1
      rcases lt_or_eq_of_le hΘ with h | h
      · exact h
      · exfalso
        have hA := (hAwin l hl y hy).1
        unfold TowerData.Agrad at hA; rw [h, abs_zero, zero_mul] at hA; linarith [hAf l (by omega)]
    rw [fan_step_logA_aux_feed_eq T l y hA4 h0 hΘneg,
      fan_step_logA_aux_Glt_sum NStar Cg T hT k l y
        ⟨(hSF.t_strictMono.monotone (show l - 1 ≤ k by omega)).trans
          (hJ y hy).1.1.le, (hJ y hy).1.2.le⟩,
      inner_sum, hD l (by omega), fan_kit_aux_Jdiag, mul_zero, zero_add, div_eq_mul_inv]
  have hcongr : iteratedDerivWithin (a + 1) (fun x ↦ Real.log (T.Agrad l x)) (Icc a' b') x =
      iteratedDerivWithin a (fun y ↦ T.Omega l y * (T.Agrad l y)⁻¹ *
          (∑ l' ∈ Finset.range l, inner ℝ (perp (unitVec (T.xiN l y))) (Reg.siteG T l' y)) -
        ∑ l' ∈ Finset.range l, inner ℝ (unitVec (T.xiN l y))
          ((Reg.siteD T l' y) (unitVec (T.xiN l y)))) (Icc a' b') x := by
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr (fun y hy ↦ hder y hy) hx]
  rw [hcongr]
  have hfin := fan_step_logA_aux_bddSub hab hfeedC hSTC hfeed' hST a le_rfl x hx
  refine hfin.trans ?_
  have hsh := hshift l l k a le_rfl hl
  have : (Cfd * T.varpiS l + Cst * T.varpiS l) * T.Ufan l k a =
      (Cfd + Cst) * (T.varpiS l * T.Ufan l k a) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hsh (by positivity)

/-- The fan step for the parent's tilt: derivatives up to `a + 1` at most
`C psi0 (k + 1) varpi k^i`. -/
theorem fan_step_aux_levertilt (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (a : ℕ) (hfan : FanBounds T a)
    (hcur : ((∀ l l', l ≤ l' → T.psi0 (l' + 1) ≤ T.psi0 (l + 1)) ∧
    (∀ l l', l ≤ l' → T.varpiS l ≤ T.varpiS l') ∧
    (∀ l, 0 < T.psi0 (l + 1) ∧ 0 < T.varpiS l ∧ 0 < T.sigmaFlat l) ∧
    (∃ C : ℝ, ∀ l, T.sigmaFlat l * T.psi0 (l + 1) ≤ C * T.varpiS l ∧
      T.varpiS l ≤ C * (T.sigmaFlat l * T.psi0 (l + 1))) ∧
    (∀ l, Kit.Weight.SubMult 1 (fun i ↦ T.varpiS l ^ i)) ∧
    (∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ T.Ufan l k i)) ∧
    (∀ l k i, l ≤ k → T.psi0 (l + 1) * T.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.psi0 (m + 1) * T.varpiS m ^ i) ∧
    (∀ l k i, l ≤ k → ∀ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ i ≤
      T.psi0 (l + 1) * T.Ufan l k i) ∧
    (∀ l' l k i, l' ≤ l → l ≤ k → T.varpiS l' * T.Ufan l k i ≤ T.Ufan l k (i + 1)) ∧
    (∃ C : ℝ, ∀ i l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.varpiS l' ^ (i + 1) ≤
      C * T.varpiS (l - 1) ^ (i + 1)) ∧
    (∀ a, ∃ C : ℝ, ∀ l k, l ≤ k → T.Ufan l k a ≤ C * T.varpiS l ^ a) ∧
    (∀ i, ∃ C : ℝ, ∀ k, ∑ l' ∈ Finset.range k,
      T.varpiS l' * (T.psi0 (l' + 1) * T.Ufan l' k i) ≤ C))) :
    ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.tauTilt k) (Ici 0) t'| ≤ C * T.psi0 (k + 1) * T.varpiS k ^ i := by
  obtain ⟨_, _, hpos, -, -, -, -, -, -, -, -, -⟩ := hcur
  obtain ⟨C7, h7⟩ := hfan.leverSlow
  have hSF := staircase_facts NStar Cg T hT
  have hκ := hT.klog.1
  obtain ⟨CC, hCC⟩ : ∃ CC : ℝ, CC = max 1 C7 := ⟨_, rfl⟩
  have hCC1 : 1 ≤ CC := by rw [hCC]; exact le_max_left _ _
  obtain ⟨CP, hCP0, hP⟩ := ReducedSystem.flatRealizedControl_derivs_bounded (a + 1)
    (-(2 * CC + 28 * (Real.exp (-4) / flatZ))) (2 * CC + 28 * (Real.exp (-4) / flatZ)) (1 / 5)
      (8 / 5) (99 / 100) 7
    (by norm_num) (by norm_num)
  refine ⟨CP * (1 + CC) ^ (a + 1), ?_⟩
  intro i hi k hk t' ht'
  have hk1 : 1 ≤ k + 1 := by omega
  have hψ := (hpos k).1
  have hϖ := (hpos k).2.1
  have hψle : T.psi0 (k + 1) ≤ 1 / 100 := by
    have :=
      ((TowerEstimates.TowerData.schedule_sizes T (k + 1) Cg (hT.state (k + 1) hk1)).1
          (k + 1) (by omega) le_rfl).2.1
    linarith
  obtain ⟨hc, hrunK⟩ := hT.run k hk
  obtain ⟨htD1, htD2⟩ := hrunK.tD_gt
  have htkk : T.t k < T.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  have ht0 : 0 ≤ T.t k := by
    have := hSF.t_strictMono.monotone (Nat.zero_le k); rwa [hSF.t_zero] at this
  have htk0 : 0 < T.t k := by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  obtain ⟨ψref, href0, hrefl, hexc⟩ := hrunK.manoeuvre
  have hlev := lever_excursion_rows T k _ (T.Strue k) ψref htD1 htD2 ht0 hrunK.smooth hrefl hexc
      (a + 1) (by omega) hψ hψle hϖ
    (hfan.strue_smooth k hk) CC hCC1 (fun i _ hiN s hs ↦ by
      have h := h7 i hiN k s hs 0 (Or.inl rfl)
      have hz : (fun s' ↦ T.zOf k s' 0) = fun s' ↦ T.childC k (T.ofSlow k s') := by
        funext s'; simp [Tower.TowerData.zOf]
      rw [hz] at h; exact h.trans (by rw [hCC]; exact le_max_right _ _))
    (hfan.childC_smooth k) (fun t' ht' ↦ hT.drive k t' ⟨ht'.1, ht'.2.le⟩) CP hCP0
    (fun σv D sv smax Cfun hσ hD hsv hsD hCf hrange hder hctl ↦
      hP (T.psi0 (k + 1)) σv D sv smax CC Cfun hψ hψle hσ hD hsv hsD (by linarith) hCf
          hrange hder hctl)
  obtain ⟨hexcC, hexcB⟩ := hlev
  have hprun := Tower.isPartialRun_of_isStageRun T T k ⟨T.Dsel k, hc.1, hc.2⟩ _ hrunK
      ht0 (T.t (k + 1))
      ⟨htkk.le, le_rfl⟩
  have hIk1 : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨-, -, ⟨R, _, -, K, hS4, -, -⟩, -⟩ :=
    hT.older (k + 1) hk1 (T.t (k + 1)) hIk1 k hk (by omega)
  have hms : T.manStart (k + 1) ≤ T.t (k + 1) := htD2.le
  obtain ⟨ψref', h1, h2, h3⟩ :=
    Tower.lever_tilt_eq_excursion_aux_hpe T T k _ _ (T.t (k + 1)) hprun hms hψ
    (by linarith [Real.pi_gt_three])
  obtain ⟨hwin, -, -, hman⟩ :=
    Tower.lever_tilt_eq_excursion T T k hk _ _ (T.t (k + 1)) hprun Cg (hT.state k hk)
    hS4.wf ⟨ψref', h1, h2, h3⟩
  have hman' := hman hms ψref href0 hrefl
  obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
  have hτC := (hsm k le_rfl).1
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = max a₀ (T.t k / 2) := ⟨_, rfl⟩
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; exact le_trans (by linarith) (le_max_right _ _)
  have ha₁k : a₁ < T.t k := by rw [ha₁]; exact max_lt ha₀ (by linarith)
  have hτC₁ : ContDiffOn ℝ ∞ (T.tauTilt k) (Icc a₁ (T.t (k + 1))) :=
    hτC.mono (Icc_subset_Icc (by rw [ha₁]; exact le_max_left _ _) le_rfl)
  have hB0 : 0 ≤ CP * (1 + CC) ^ (a + 1) * T.psi0 (k + 1) * T.varpiS k ^ i := by positivity
  rcases lt_or_ge t' (T.manStart (k + 1)) with htm | htm
  · have hg := fan_kit_aux_glue (f := T.tauTilt k) (i := i)
        (B := CP * (1 + CC) ^ (a + 1) * T.psi0 (k + 1) * T.varpiS k ^ i)
      ha₁0 ha₁k htD1 (hτC₁.mono (Icc_subset_Icc le_rfl htD2.le)) ?_
    · exact hg t' ⟨ht'.1, htm⟩
    intro a' b' hka _ hbm x hx
    have hz : Set.EqOn (T.tauTilt k) (fun _ ↦ (0 : ℝ)) (Icc a' b') := fun y hy ↦
      hwin y ⟨by linarith [hy.1], le_min (by linarith [hy.2]) (by linarith [hy.2])⟩
    rw [iteratedDerivWithin_congr hz hx]
    have h0 : iteratedDerivWithin i (fun _ : ℝ ↦ (0 : ℝ)) (Icc a' b') x = 0 := by norm_num
    rw [h0, abs_zero]
    exact hB0
  · have hg := fan_kit_aux_glue (f := T.tauTilt k) (i := i)
        (B := CP * (1 + CC) ^ (a + 1) * T.psi0 (k + 1) * T.varpiS k ^ i)
      ht0 htD1 htD2 (hτC.mono (Icc_subset_Icc ha₀.le le_rfl)) ?_
    · exact hg t' ⟨htm, ht'.2⟩
    intro a' b' hma hab hbk x hx
    have heq : Set.EqOn (T.tauTilt k) (fun x ↦ T.ψ x - ψref x) (Icc a' b') := fun y hy ↦
      hman' y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [iteratedDerivWithin_congr heq hx,
      iteratedDerivWithin_Icc_subset hab hma.le hbk.le hexcC hx]
    exact hexcB i hi x ⟨by linarith [hx.1], by linarith [hx.2]⟩

end SolutionConstruction
end BoussinesqBlowup
