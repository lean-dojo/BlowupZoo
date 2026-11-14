/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth
import EulerBlowup.SolutionConstruction.FanRing.Exceptional
import EulerBlowup.SolutionConstruction.FanRing.Induction.ErrorRows
import EulerBlowup.SolutionConstruction.FanRing.Order0
import EulerBlowup.SolutionConstruction.FanRing.SlowStep

public import EulerBlowup.SolutionConstruction.FanRing.Induction.TiltAndShear
public import EulerBlowup.SolutionConstruction.FanRing.ErrVBase.SiteRows

/-!
# The fan step and the fan induction

We bound the higher time derivatives of the tilt angles by the fan weights
(`fan_step_ring_s_rc_2_aux_tilt`), which gives one fan step (`fan_step_ring`) and the induction
that gives the fan bounds `FanBoundsR` at every order (`fan_induction_ring`). The error rows of the
fan and the true strain along a step are in
`EulerBlowup.SolutionConstruction.FanRing.Induction.ErrorRows`, and the tilt, lever and shear
rows in `EulerBlowup.SolutionConstruction.FanRing.Induction.TiltAndShear`.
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

set_option maxHeartbeats 800000 in
-- 633973 heartbeats: 31 `omega`, 29 `linarith`, 21 `positivity`; 575-line proof, 63-line statement
/-- The `(a+1)`-th time derivatives of the tilt angles are bounded by the fan weights. -/
private theorem fan_step_ring_s_rc_2_aux_tilt (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (a : ℕ) (hfan : FanBoundsR T a)
    (hcur : ((∀ l l', l ≤ l' → T.pl.psi0 (l' + 1) ≤ T.pl.psi0 (l + 1)) ∧
    (∀ l l', l ≤ l' → T.pl.varpiS l ≤ T.pl.varpiS l') ∧
    (∀ l, 0 < T.pl.psi0 (l + 1) ∧ 0 < T.pl.varpiS l ∧ 0 < T.pl.sigmaFlat l) ∧
    (∃ C : ℝ, ∀ l, T.pl.sigmaFlat l * T.pl.psi0 (l + 1) ≤ C * T.pl.varpiS l ∧
      T.pl.varpiS l ≤ C * (T.pl.sigmaFlat l * T.pl.psi0 (l + 1))) ∧
    (∀ l, Kit.Weight.SubMult 1 (fun i ↦ T.pl.varpiS l ^ i)) ∧
    (∃ C : ℝ, ∀ l k, l ≤ k → Kit.Weight.SubMult C (fun i ↦ T.pl.Ufan l k i)) ∧
    (∀ l k i, l ≤ k → T.pl.psi0 (l + 1) * T.pl.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i) ∧
    (∀ l k i, l ≤ k → ∀ m ∈ Finset.Icc l k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i ≤
      T.pl.psi0 (l + 1) * T.pl.Ufan l k i) ∧
    (∀ l' l k i, l' ≤ l → l ≤ k → T.pl.varpiS l' * T.pl.Ufan l k i ≤ T.pl.Ufan l k (i + 1)) ∧
    (∃ C : ℝ, ∀ i l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.pl.varpiS l' ^ (i + 1) ≤
      C * T.pl.varpiS (l - 1) ^ (i + 1)) ∧
    (∀ a, ∃ C : ℝ, ∀ l k, l ≤ k → T.pl.Ufan l k a ≤ C * T.pl.varpiS l ^ a) ∧
    (∀ i, ∃ C : ℝ, ∀ k, ∑ l' ∈ Finset.range k,
      T.pl.varpiS l' * (T.pl.psi0 (l' + 1) * T.pl.Ufan l' k i) ≤ C)))
    (hrho : ((∃ c : ℝ, 0 < c ∧ ∀ m, 1 ≤ m → c ≤ T.pl.rho m * T.pl.psi0 (m + 1) ^ 2) ∧
      (∀ m, 1 ≤ m → T.pl.Aflat m = T.pl.rho m * T.pl.Aflat (m - 1)) ∧
      (∀ m, 1 ≤ m → (1e10 : ℝ) ≤ T.pl.rho m) ∧
      (∃ C : ℝ, ∀ l k i, l ≤ k → ∑ l' ∈ Finset.Ico l k,
        T.pl.varpiS l' * (T.pl.psi0 (l' + 1) * T.pl.Ufan l' k i) ≤
        C * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (i + 1)))))
    (hlev : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt k) (Ici 0) t'| ≤
          C * T.pl.psi0 (k + 1) * T.pl.varpiS k ^ i)
    (hconj : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
          b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun i ↦ T.pl.Ufan lam k i) a (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) a
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b'))
    (hE : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
          b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam → l' < k →
        ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
          Layer.shearCLM (T.pl.xi l' s)) (Icc a' b') ∧
        ∀ i j : Fin 2, Kit.Weight.Bdd (C * T.pl.psi0 (l' + 1) * T.pl.varpiS l')
          (fun i ↦ T.pl.Ufan lam k i) a
          (fun s ↦
            inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
              Layer.shearCLM (T.pl.xi l' s)) (e j))) (Icc a' b'))
    (hET : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
          b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k →
        ContDiffOn ℝ ∞ (fun s ↦ Mgrad T l s) (Icc a' b') ∧ ∀ i j : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun i ↦ T.pl.Ufan lam k i) a
          (fun s ↦ inner ℝ (e i) ((Mgrad T l s) (e j))) (Icc a' b')) :
    ∃ C : ℝ, ∀ k, 1 ≤ k → ∀ l, l < k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin (a + 1) (T.pl.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ (a + 1) := by
  obtain ⟨M, hM1, hread⟩ := fan_kit_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode a hfan hcur
  obtain ⟨Mc, hMc0, hMc⟩ := hconj
  obtain ⟨C0, hC00, hErows⟩ := hE
  obtain ⟨CM2, hCM20, hMrows⟩ := hET
  obtain ⟨hψmono, hϖmono, hpos, ⟨Cσ, hσ⟩, _, ⟨CU, hU⟩, hcur_eq, hterm,
      hshift, ⟨C10, h10⟩, -, -⟩ := hcur
  obtain ⟨-, -, -, ⟨CI, hIco⟩⟩ := hrho
  obtain ⟨CL, hL⟩ := hlev
  obtain ⟨C1, _⟩ := hfan.tilt
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hM0 : 0 ≤ M := by linarith
  have hψ : ∀ m, 0 < T.pl.psi0 (m + 1) := fun m ↦ (hpos m).1
  have hϖ : ∀ m, 0 < T.pl.varpiS m := fun m ↦ (hpos m).2.1
  have hσp : ∀ m, 0 < T.pl.sigmaFlat m := fun m ↦ (hpos m).2.2
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = M + |Cσ| + |C10| + |CI| + |CL| + |C1| + Mc + C0 + CM2 + 1 :=
    ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    rw [hNdef]
    linarith [abs_nonneg Cσ, abs_nonneg C10, abs_nonneg CI, abs_nonneg CL, abs_nonneg C1]
  have hMcN : Mc ≤ N := by
    rw [hNdef]
    linarith [abs_nonneg Cσ, abs_nonneg C10, abs_nonneg CI, abs_nonneg CL, abs_nonneg C1]
  have hCM2N : CM2 ≤ N := by
    rw [hNdef]
    linarith [abs_nonneg Cσ, abs_nonneg C10, abs_nonneg CI, abs_nonneg CL, abs_nonneg C1]
  have hC0N : C0 ≤ N := by
    rw [hNdef]
    linarith [abs_nonneg Cσ, abs_nonneg C10, abs_nonneg CI, abs_nonneg CL, abs_nonneg C1]
  have hN0 : 0 ≤ N := by linarith
  have hMN : M ≤ N := by
    rw [hNdef]
    linarith [abs_nonneg Cσ, abs_nonneg C10, abs_nonneg CI, abs_nonneg CL, abs_nonneg C1]
  have hCσN : |Cσ| ≤ N := by
    rw [hNdef]; linarith [abs_nonneg C10, abs_nonneg CI, abs_nonneg CL, abs_nonneg C1]
  have hC10N : |C10| ≤ N := by
    rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg CI, abs_nonneg CL, abs_nonneg C1]
  have hCIN : |CI| ≤ N := by
    rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10, abs_nonneg CL, abs_nonneg C1]
  have hCLN : |CL| ≤ N := by
    rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10, abs_nonneg CI, abs_nonneg C1]
  obtain ⟨cE, hcE⟩ : ∃ cE : ℝ, cE = 16 * 4 ^ a * M ^ 2 * ((2 * (2 * N) + 1) ^ 4 *
      ((2 ^ a * M * (4 * (2 * N) ^ 2 + 1) + 1) ^ a) ^ 2) := ⟨_, rfl⟩
  have hcE0 : 0 ≤ cE := by rw [hcE]; positivity
  obtain ⟨cT, hcT⟩ : ∃ cT : ℝ, cT =
      8 * 4 ^ a * M ^ 2 * ((4 * M + 1) * (2 ^ a * M * ((4 * M) ^ 2 + 1) + 1) ^ a) ^ 2 *
      (4 * M + 1) := ⟨_, rfl⟩
  have hcT0 : 0 ≤ cT := by rw [hcT]; positivity
  obtain ⟨cM, hcM⟩ : ∃ cM : ℝ, cM =
      16 * 4 ^ a * M ^ 2 * ((2 * N + 1) ^ 4 * ((2 ^ a * M * (4 * N ^ 2 + 1) + 1) ^ a) ^ 2) :=
    ⟨_, rfl⟩
  have hcM0 : 0 ≤ cM := by rw [hcM]; positivity
  obtain ⟨Cfin, hCfin⟩ : ∃ Cfin : ℝ, Cfin = (2 * cT * N ^ 5 + 2 * N ^ 5 * cE + 2 * cM * N) +
      2 * N + N := ⟨_, rfl⟩
  refine ⟨Cfin, ?_⟩
  intro k hk l hl t' ht'
  have hlk : l ≤ k := hl.le
  have hk1 : 1 ≤ k + 1 := by omega
  have hψle : ∀ m, m ≤ k → T.pl.psi0 (m + 1) ≤ 1 := fun m hm ↦ by
    have hIk1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) :=
      ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
    obtain ⟨-, -, hst, -, -⟩ :=
      hT.older (k + 1) hk1 (T.pl.t (k + 1)) hIk1 (m + 1) (by omega) (by omega)
    have hst' : T.StagePDEAtRing Cr (m + 1) (T.pl.t (k + 1)) := hst
    obtain ⟨R, -, -, Kc, hH, -⟩ := hst'
    have h := hH.gauge.psi0_le
    change (T.pl.P (m + 1)).psi0 ≤ 1
    norm_num at h ⊢
    linarith
  have htkk : T.pl.t k < T.pl.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  have htk0 : 0 < T.pl.t k := by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = max a₀ (T.pl.t k / 2) := ⟨_, rfl⟩
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; exact le_trans (by linarith) (le_max_right _ _)
  have ha₁k : a₁ < T.pl.t k := by rw [ha₁]; exact max_lt ha₀ (by linarith)
  have hsub₁ : Icc a₁ (T.pl.t (k + 1)) ⊆ Icc a₀ (T.pl.t (k + 1)) :=
    Icc_subset_Icc (by rw [ha₁]; exact le_max_left _ _) le_rfl
  have hτC₁ : ContDiffOn ℝ ∞ (T.pl.tauTilt l) (Icc a₁ (T.pl.t (k + 1))) := (hsm l hlk).1.mono hsub₁
  have hcur0 : 0 ≤ ∑ m ∈ Finset.Icc l k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ (a + 1) :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (hψ m).le (pow_nonneg (hϖ m).le _)
  have hgoal := fan_kit_aux_glue (f := T.pl.tauTilt l) (i := a + 1)
    (B := Cfin * ∑ m ∈ Finset.Icc l k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ (a + 1)) ha₁0
      ha₁k htkk hτC₁ ?_
  · exact hgoal t' ht'
  intro a' b' hka hab hbk x hx
  obtain ⟨hne, hsmJ, hW, hW0, hτold, hτyoung, -, hEold, -⟩ := hread k hk l hlk a' b' hka hab hbk
  have hJ : ∀ y ∈ Icc a' b', y ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) ∧ y < T.pl.Tstar ∧
      y ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) :=
    fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩,
      lt_trans (by linarith [hy.2]) (hSF.t_lt (k + 1)),
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hUJ := uniqueDiffOn_Icc hab
  have hcΩC : ∀ lam, lam ≤ k → ∀ l', l' ≤ lam →
      ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') :=
    fun lam hlam l' hl' ↦ (hMc k hk lam hlam a' b' hka hab hbk l' hl').2.1
  have hcΩN : ∀ lam, lam ≤ k → ∀ l', l' ≤ lam →
      Kit.Weight.Bdd (N * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) a
      (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') := fun lam hlam l' hl' m hm y hy ↦
    ((hMc k hk lam hlam a' b' hka hab hbk l' hl').2.2.2 m hm y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMcN (hσp l').le)
        (le_of_lt ((hU lam k hlam).pos m)))
  have hEN : ∀ lam, lam ≤ k → ∀ l', l' ≤ lam → l' < k → ∀ i j : Fin 2,
      Kit.Weight.Bdd (N * T.pl.psi0 (l' + 1) * T.pl.varpiS l') (fun i ↦ T.pl.Ufan lam k i) a
        (fun s ↦
          inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s)) (e j)))
        (Icc a' b') :=
    fun lam hlam l' hl' hl'k i j m hm y hy ↦
      ((hErows k hk lam hlam a' b' hka hab hbk l' hl' hl'k).2 i j m hm y hy).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0N (hψ l').le) (hϖ l').le)
        (le_of_lt ((hU lam k hlam).pos m)))
  have le_top' : ∀ m : ℕ, ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun m ↦ by
    norm_cast; exact le_top
  have hcur_l : ∀ i, T.pl.psi0 (l + 1) * T.pl.Ufan l k i = ∑ m ∈ Finset.Icc l k,
      T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i :=
    fun i ↦ hcur_eq l k i hlk
  have hR2term : ∀ l' ∈ Finset.Ico l k,
      Kit.Weight.Bdd (2 * N ^ 4 * cE * T.pl.varpiS l' * T.pl.psi0 (l' + 1))
        (fun i ↦ T.pl.Ufan l' k i) a
        (fun s ↦ inner ℝ (unitVec (T.pl.xiN k s))
          ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN k s))))) (Icc a' b') := by
    intro l' hl'm
    obtain ⟨_, hl'2⟩ := Finset.mem_Ico.1 hl'm
    obtain ⟨hne', hsmJ', hW', hW0', hτold', hτyoung', -, _, -⟩ :=
      hread k hk l' hl'2.le a' b' hka hab hbk
    have hψl' := hψ l'
    have hϖl' := hϖ l'
    have hσl' := hσp l'
    have hP0 : 0 ≤ M * T.pl.psi0 (l' + 1) := mul_nonneg hM0 (hψ l').le
    have hEl' := hEN l' hl'2.le l' le_rfl hl'2
    have h :=
      (fan_entry_rows T.pl (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Reg.siteD T.pl l') k l'
          hab a hW' hW0' hP0
      (mul_nonneg hN0 (hσp l').le)
      (mul_nonneg (mul_nonneg hN0 (hψ l').le) (hϖ l').le) (hne' k (by omega)) (hne' l' (by omega))
      (hsmJ' k le_rfl).1 (hsmJ' l' hl'2.le).1 (hcΩC l' hl'2.le l' le_rfl) (hsmJ' l' hl'2.le).2.2.2.2
      (hτyoung' k hl'2.le le_rfl) (hτold' l' le_rfl) (hcΩN l' hl'2.le l' le_rfl) hEl').1
    refine fun m hm y hy ↦ (h m hm y hy).trans (mul_le_mul_of_nonneg_right ?_ ((hW'.pos m).le))
    have hPle : M * T.pl.psi0 (l' + 1) ≤ 2 * N := by nlinarith [hψle l' (by omega)]
    have hc_le : 16 * 4 ^ a * M ^ 2 * ((2 * (M * T.pl.psi0 (l' + 1)) + 1) ^ 4 *
        ((2 ^ a * M * (4 * (M * T.pl.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a) ^ 2) ≤ cE := by
      rw [hcE]
      have hq : (2 * (M * T.pl.psi0 (l' + 1)) + 1) ^ 4 ≤ (2 * (2 * N) + 1) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      have hr : (2 ^ a * M * (4 * (M * T.pl.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a ≤
          (2 ^ a * M * (4 * (2 * N) ^ 2 + 1) + 1) ^ a := by
        apply pow_le_pow_left₀ (by positivity)
        have : (M * T.pl.psi0 (l' + 1)) ^ 2 ≤ (2 * N) ^ 2 := pow_le_pow_left₀ hP0 hPle 2
        have h4 : 4 * (M * T.pl.psi0 (l' + 1)) ^ 2 + 1 ≤ 4 * (2 * N) ^ 2 + 1 := by linarith
        have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (pow_pos two_pos a).le hM0)
        linarith
      exact mul_le_mul_of_nonneg_left
          (mul_le_mul hq (pow_le_pow_left₀ (by positivity) hr 2) (by positivity) (by positivity))
        (by positivity)
    have hsize : N * T.pl.sigmaFlat l' * (M * T.pl.psi0 (l' + 1)) ^ 2 + N * T.pl.psi0 (l' + 1) *
        T.pl.varpiS l' ≤
        2 * N ^ 4 * T.pl.varpiS l' * T.pl.psi0 (l' + 1) := by
      have h1' : T.pl.sigmaFlat l' * T.pl.psi0 (l' + 1) ≤ N * T.pl.varpiS l' :=
        (hσ l').1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCσN) (hϖ l').le)
      have hx : 0 ≤ T.pl.psi0 (l' + 1) * T.pl.varpiS l' := mul_nonneg (hψ l').le (hϖ l').le
      have hM3N : N * M ^ 2 * N ≤ N ^ 4 := by
        calc N * M ^ 2 * N ≤ N * N ^ 2 * N :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hMN 2) hN0) hN0
          _ = N ^ 4 := by ring
      have hMN4 : N ≤ N ^ 4 := le_self_pow₀ hN1 (by norm_num)
      have t1 : N * T.pl.sigmaFlat l' * (M * T.pl.psi0 (l' + 1)) ^ 2 ≤
          N ^ 4 * (T.pl.psi0 (l' + 1) * T.pl.varpiS l') := by
        calc N * T.pl.sigmaFlat l' * (M * T.pl.psi0 (l' + 1)) ^ 2 =
              N * M ^ 2 * T.pl.psi0 (l' + 1) * (T.pl.sigmaFlat l' * T.pl.psi0 (l' + 1)) := by ring
          _ ≤ N * M ^ 2 * T.pl.psi0 (l' + 1) * (N * T.pl.varpiS l') :=
              mul_le_mul_of_nonneg_left h1'
                (mul_nonneg (mul_nonneg hN0 (pow_nonneg hM0 2)) (hψ l').le)
          _ = (N * M ^ 2 * N) * (T.pl.psi0 (l' + 1) * T.pl.varpiS l') := by ring
          _ ≤ N ^ 4 * (T.pl.psi0 (l' + 1) * T.pl.varpiS l') := mul_le_mul_of_nonneg_right hM3N hx
      have t2 : N * T.pl.psi0 (l' + 1) * T.pl.varpiS l' ≤
          N ^ 4 * (T.pl.psi0 (l' + 1) * T.pl.varpiS l') := by
        calc N * T.pl.psi0 (l' + 1) * T.pl.varpiS l' =
              N * (T.pl.psi0 (l' + 1) * T.pl.varpiS l') := by ring
          _ ≤ N ^ 4 * (T.pl.psi0 (l' + 1) * T.pl.varpiS l') := mul_le_mul_of_nonneg_right hMN4 hx
      calc _ ≤ N ^ 4 * (T.pl.psi0 (l' + 1) * T.pl.varpiS l') +
            N ^ 4 * (T.pl.psi0 (l' + 1) * T.pl.varpiS l') := add_le_add t1 t2
        _ = 2 * N ^ 4 * T.pl.varpiS l' * T.pl.psi0 (l' + 1) := by ring
    calc 16 * 4 ^ a * M ^ 2 * ((2 * (M * T.pl.psi0 (l' + 1)) + 1) ^ 4 *
          ((2 ^ a * M * (4 * (M * T.pl.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ a) ^ 2) *
          (N * T.pl.sigmaFlat l' * (M * T.pl.psi0 (l' + 1)) ^ 2 +
            N * T.pl.psi0 (l' + 1) * T.pl.varpiS l')
        ≤ cE * (2 * N ^ 4 * T.pl.varpiS l' * T.pl.psi0 (l' + 1)) :=
          mul_le_mul hc_le hsize (by positivity) hcE0
      _ = 2 * N ^ 4 * cE * T.pl.varpiS l' * T.pl.psi0 (l' + 1) := by ring
  have hR2C : ∀ l' ∈ Finset.Ico l k, ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (unitVec (T.pl.xiN k s))
        ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN k s))))) (Icc a' b') := by
    intro l' hl'm
    obtain ⟨-, hl'2⟩ := Finset.mem_Ico.1 hl'm
    have huC : ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.pl.xiN k s)) (Icc a' b') := by
      have h : ContDiffOn ℝ ∞ (fun s ↦
          ((-Real.sin (T.pl.tauTilt k s)) • e 0 + Real.cos (T.pl.tauTilt k s) • e 1 : R2))
          (Icc a' b') :=
        (((Real.contDiff_sin.comp_contDiffOn (hsmJ k le_rfl).1).neg.smul contDiffOn_const).add
          ((Real.contDiff_cos.comp_contDiffOn (hsmJ k le_rfl).1).smul contDiffOn_const))
      exact h.congr fun s hs ↦
          (fan_frame T.pl k k s (hne k (by omega) s hs) (hne k (by omega) s hs) 0).1
    have hpC : ContDiffOn ℝ ∞ (fun s ↦ perp (unitVec (T.pl.xiN k s))) (Icc a' b') := by
      have hp : ContDiff ℝ ∞ (perp : R2 → R2) := by
        have : (perp : R2 → R2) = fun v ↦ (-(v 1)) • e 0 + (v 0) • e 1 := rfl
        rw [this]
        exact (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.neg.smul contDiff_const).add
          ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const))
      exact hp.comp_contDiffOn huC
    exact huC.inner ℝ (((hsmJ l' hl'2.le).2.2.2.1).clm_apply hpC)
  have hψl_ := hψ l
  have hR2 : ∀ m ≤ a, ∀ y ∈ Icc a' b',
      |iteratedDerivWithin m (fun s ↦ ∑ l' ∈ Finset.Ico l k,
        inner ℝ (unitVec (T.pl.xiN k s)) ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN k s)))))
          (Icc a' b') y| ≤
        2 * N ^ 5 * cE * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (m + 1)) := by
    intro m hm y hy
    have h := fan_kit_aux_sum_gen hab (Finset.Ico l k) _ (fun l' ↦
        2 * N ^ 4 * cE * T.pl.varpiS l' * T.pl.psi0 (l' + 1))
      (fun l' i ↦ T.pl.Ufan l' k i) hR2C hR2term m hm y hy
    refine h.trans ?_
    have hs := hIco l k m hlk
    calc ∑ l' ∈ Finset.Ico l k, 2 * N ^ 4 * cE * T.pl.varpiS l' * T.pl.psi0 (l' + 1) *
          T.pl.Ufan l' k m
        = 2 * N ^ 4 * cE * ∑ l' ∈ Finset.Ico l k,
          T.pl.varpiS l' * (T.pl.psi0 (l' + 1) * T.pl.Ufan l' k m) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * N ^ 4 * cE * (CI * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (m + 1))) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ 2 * N ^ 4 * cE * (N * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (m + 1))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCIN)
              (mul_nonneg (hψ l).le (hW.pos _).le)
      _ = 2 * N ^ 5 * cE * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (m + 1)) := by ring
  have hτl := hτold l le_rfl
  have hτk := hτyoung k hlk le_rfl
  have hτlC := (hsmJ l hlk).1
  have hτkC := (hsmJ k le_rfl).1
  have hψl1 := hψle l (by omega)
  have hR1term : ∀ l' ∈ Finset.range l,
      Kit.Weight.Bdd (2 * cT * N ^ 4 * T.pl.psi0 (l + 1) * T.pl.varpiS l')
        (fun i ↦ T.pl.Ufan l k i) a
        (fun s ↦ inner ℝ (unitVec (T.pl.xiN k s))
          ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN k s)))) -
          inner ℝ (unitVec (T.pl.xiN l s)) ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN l s)))))
            (Icc a' b') := by
    intro l' hl'm
    have hl' : l' < l := Finset.mem_range.1 hl'm
    have hl'k : l' ≤ k := by omega
    have hψl' := hψ l'
    have hϖl' := hϖ l'
    have hσl' := hσp l'
    obtain ⟨hτ'C, -, -, -, hE'C⟩ := hsmJ l' hl'k
    have hΩ'C := hcΩC l hlk l' hl'.le
    have hPl : 0 ≤ M * T.pl.psi0 (l + 1) := mul_nonneg hM0 (hψ l).le
    have hPlP : M * T.pl.psi0 (l + 1) ≤ M * T.pl.psi0 (l' + 1) :=
      mul_le_mul_of_nonneg_left (hψmono l' l hl'.le) hM0
    have hPN : M * T.pl.psi0 (l' + 1) ≤ M := by nlinarith [hψle l' hl'k]
    have hEl' := hEN l hlk l' hl'.le (by omega)
    have h := fan_step_aux_tilt_diff T.pl k l l' (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) hab a
        hW hW0 hPl hPlP hPN
      (mul_nonneg hN0 (hσp l').le)
      (hne k (by omega)) (hne l (by omega)) (hne l' (by omega))
      hτkC hτlC hτ'C hΩ'C hE'C hτk hτl (hτold l' hl'.le) (hcΩN l hlk l' hl'.le) hEl'
    refine fun m hm y hy ↦ (h m hm y hy).trans (mul_le_mul_of_nonneg_right ?_ (hW.pos m).le)
    rw [← hcT]
    have hsize : N * T.pl.sigmaFlat l' * (M * T.pl.psi0 (l' + 1)) + N * T.pl.psi0 (l' + 1) *
        T.pl.varpiS l' ≤ 2 * N ^ 3 * T.pl.varpiS l' := by
      have h1' : T.pl.sigmaFlat l' * T.pl.psi0 (l' + 1) ≤ N * T.pl.varpiS l' :=
        (hσ l').1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCσN) (hϖ l').le)
      have e1 : N * T.pl.sigmaFlat l' * (M * T.pl.psi0 (l' + 1)) =
          (N * M) * (T.pl.sigmaFlat l' * T.pl.psi0 (l' + 1)) := by ring
      have hM2 : N * M ≤ N ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hMN hN0]
      have b1 : (N * M) * (T.pl.sigmaFlat l' * T.pl.psi0 (l' + 1)) ≤ N ^ 2 * (N * T.pl.varpiS l') :=
        mul_le_mul hM2 h1' (mul_nonneg (hσp l').le (hψ l').le) (by positivity)
      have b2 : N * T.pl.psi0 (l' + 1) * T.pl.varpiS l' ≤ N ^ 3 * T.pl.varpiS l' := by
        have : N * T.pl.psi0 (l' + 1) ≤ N ^ 3 := by
          calc N * T.pl.psi0 (l' + 1) ≤ N * 1 := mul_le_mul_of_nonneg_left (hψle l' hl'k) hN0
            _ ≤ N ^ 3 := by rw [mul_one]; exact le_self_pow₀ hN1 (by norm_num)
        exact mul_le_mul_of_nonneg_right this (hϖ l').le
      calc _ = (N * M) * (T.pl.sigmaFlat l' * T.pl.psi0 (l' + 1)) + N * T.pl.psi0 (l' + 1) *
            T.pl.varpiS l' := by rw [e1]
        _ ≤ N ^ 2 * (N * T.pl.varpiS l') + N ^ 3 * T.pl.varpiS l' := add_le_add b1 b2
        _ = 2 * N ^ 3 * T.pl.varpiS l' := by ring
    calc cT * (M * T.pl.psi0 (l + 1)) * (N * T.pl.sigmaFlat l' * (M * T.pl.psi0 (l' + 1)) +
        N * T.pl.psi0 (l' + 1) * T.pl.varpiS l')
        ≤ cT * (N * T.pl.psi0 (l + 1)) * (2 * N ^ 3 * T.pl.varpiS l') := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hMN (hψ l).le) hcT0) hsize
            (by positivity) (by positivity)
      _ = 2 * cT * N ^ 4 * T.pl.psi0 (l + 1) * T.pl.varpiS l' := by ring
  have huC : ∀ j, j ≤ k → ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.pl.xiN j s)) (Icc a' b') := by
    intro j hj
    have h : ContDiffOn ℝ ∞ (fun s ↦
        ((-Real.sin (T.pl.tauTilt j s)) • e 0 + Real.cos (T.pl.tauTilt j s) • e 1 : R2))
        (Icc a' b') :=
      (((Real.contDiff_sin.comp_contDiffOn (hsmJ j hj).1).neg.smul contDiffOn_const).add
        ((Real.contDiff_cos.comp_contDiffOn (hsmJ j hj).1).smul contDiffOn_const))
    exact h.congr fun s hs ↦
        (fan_frame T.pl j j s (hne j (by omega) s hs) (hne j (by omega) s hs) 0).1
  have hperpC : ContDiff ℝ ∞ (perp : R2 → R2) := by
    have : (perp : R2 → R2) = fun v ↦ (-(v 1)) • e 0 + (v 0) • e 1 := rfl
    rw [this]
    exact (((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.neg.smul contDiff_const).add
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.smul contDiff_const))
  have hentC : ∀ j, j ≤ k → ∀ l', l' ≤ k → ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (unitVec (T.pl.xiN j s))
        ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN j s))))) (Icc a' b') :=
    fun j hj l' hl' ↦
      (huC j hj).inner ℝ (((hsmJ l' hl').2.2.2.1).clm_apply (hperpC.comp_contDiffOn (huC j hj)))
  have hR1C : ∀ l' ∈ Finset.range l, ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (unitVec (T.pl.xiN k s))
        ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN k s)))) -
        inner ℝ (unitVec (T.pl.xiN l s)) ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN l s)))))
          (Icc a' b') := by
    intro l' hl'm
    have hl'k : l' ≤ k := by have := Finset.mem_range.1 hl'm; omega
    exact (hentC k le_rfl l' hl'k).sub (hentC l hlk l' hl'k)
  have hR1 : ∀ m ≤ a, ∀ y ∈ Icc a' b',
      |iteratedDerivWithin m (fun s ↦ ∑ l' ∈ Finset.range l,
        (inner ℝ (unitVec (T.pl.xiN k s)) ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN k s)))) -
          inner ℝ (unitVec (T.pl.xiN l s)) ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN l s))))))
            (Icc a' b') y| ≤
        2 * cT * N ^ 5 * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (m + 1)) := by
    intro m hm y hy
    have h := fan_kit_aux_sum_gen hab (Finset.range l) (fun l' s ↦
        inner ℝ (unitVec (T.pl.xiN k s)) ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN k s)))) -
          inner ℝ (unitVec (T.pl.xiN l s)) ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN l s)))))
      (fun l' ↦ 2 * cT * N ^ 4 * T.pl.psi0 (l + 1) * T.pl.varpiS l') (fun _ i ↦ T.pl.Ufan l k i)
      (fun l' hl' ↦ hR1C l' hl') (fun l' hl' ↦ hR1term l' hl') m hm y hy
    refine h.trans ?_
    have hsumϖ : ∑ l' ∈ Finset.range l, T.pl.varpiS l' ≤ N * T.pl.varpiS l := by
      rcases Nat.eq_zero_or_pos l with hl0 | hl1
      · subst hl0; simp only [Finset.range_zero, Finset.sum_empty]; exact mul_nonneg hN0 (hϖ 0).le
      · have hs1 := h10 0 l hl1
        simp only [zero_add, pow_one] at hs1
        calc ∑ l' ∈ Finset.range l, T.pl.varpiS l' ≤ C10 * T.pl.varpiS (l - 1) := hs1
          _ ≤ |C10| * T.pl.varpiS l :=
            mul_le_mul (le_abs_self _) (hϖmono (l - 1) l (by omega)) (hϖ _).le (abs_nonneg _)
          _ ≤ N * T.pl.varpiS l := mul_le_mul_of_nonneg_right hC10N (hϖ l).le
    have hshl := hshift l l k m le_rfl hlk
    calc ∑ l' ∈ Finset.range l, 2 * cT * N ^ 4 * T.pl.psi0 (l + 1) * T.pl.varpiS l' *
          T.pl.Ufan l k m
        = 2 * cT * N ^ 4 * T.pl.psi0 (l + 1) * T.pl.Ufan l k m * ∑ l' ∈ Finset.range l,
          T.pl.varpiS l' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * cT * N ^ 4 * T.pl.psi0 (l + 1) * T.pl.Ufan l k m * (N * T.pl.varpiS l) :=
          mul_le_mul_of_nonneg_left hsumϖ (by have := (hψ l).le; have := (hW.pos m).le; positivity)
      _ = 2 * cT * N ^ 5 * T.pl.psi0 (l + 1) * (T.pl.varpiS l * T.pl.Ufan l k m) := by ring
      _ ≤ 2 * cT * N ^ 5 * T.pl.psi0 (l + 1) * T.pl.Ufan l k (m + 1) :=
          mul_le_mul_of_nonneg_left hshl (by have := (hψ l).le; positivity)
      _ = 2 * cT * N ^ 5 * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (m + 1)) := by ring
  obtain ⟨hneK, hsmK, hWK, hW0K, hτoldK, -, -, -, -⟩ := hread k hk k le_rfl a' b' hka hab hbk
  have hτkN : Kit.Weight.Bdd N (fun i ↦ T.pl.Ufan k k i) a (T.pl.tauTilt k) (Icc a' b') :=
    fun m hm y hy ↦
    (hτoldK k le_rfl m hm y hy).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hψle k le_rfl) hM0).trans (by rw [mul_one]; exact hMN))
        (hWK.pos m).le)
  have hMk := fan_step_ring_s_rc_2_aux_Mterm T k (fun s ↦ Mgrad T k s) hab a hWK hW0K hN0
    (mul_nonneg (mul_nonneg hN0 (hψ k).le) (hϖ k).le) (hneK k (by omega)) (hsmK k le_rfl).1 hτkN
    (fun i j ↦
      ((((innerSL ℝ (e i : R2)).comp
        (ContinuousLinearMap.apply ℝ R2 (e j))).contDiff.comp_contDiffOn
      (hMrows k hk k le_rfl a' b' hka hab hbk k hk (by omega)).1).congr fun s _ ↦ by simp))
    (fun i j m hm y hy ↦ by
      have h := (hMrows k hk k le_rfl a' b' hka hab hbk k hk (by omega)).2 i j m hm y hy
      rw [min_self] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCM2N (hψ k).le) (hϖ k).le)
          (hWK.pos m).le))
  have hUkk : ∀ m, T.pl.Ufan k k m = T.pl.varpiS k ^ m := fun m ↦ by
    have h := hcur_eq k k m le_rfl
    rw [Finset.Icc_self, Finset.sum_singleton] at h
    exact mul_left_cancel₀ (hψ k).ne' h
  have hMkB : ∀ m ≤ a, ∀ y ∈ Icc a' b',
      |iteratedDerivWithin m (fun s ↦
          inner ℝ (unitVec (T.pl.xiN k s)) ((Mgrad T k s) (perp (unitVec (T.pl.xiN k s)))))
          (Icc a' b') y| ≤
        cM * N * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (m + 1)) := by
    intro m hm y hy
    have h := hMk.2.2.2 m hm y hy
    rw [← hcM] at h
    simp only [hUkk] at h
    have ht := hterm l k (m + 1) hlk k (Finset.mem_Icc.2 ⟨hlk, le_rfl⟩)
    calc _ ≤ cM * (N * T.pl.psi0 (k + 1) * T.pl.varpiS k) * T.pl.varpiS k ^ m := h
      _ = cM * N * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (m + 1)) := by ring
      _ ≤ cM * N * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (m + 1)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
  obtain ⟨mlT, hmlT⟩ : ∃ f : ℝ → ℝ, f = fun s ↦
      if l =
      0 then
      0 else inner ℝ (unitVec (T.pl.xiN l s)) ((Mgrad T l s)
              (perp (unitVec (T.pl.xiN l s)))) := ⟨_, rfl⟩
  have hml : ContDiffOn ℝ ∞ mlT (Icc a' b') ∧ ∀ m ≤ a, ∀ y ∈ Icc a' b',
      |iteratedDerivWithin m mlT (Icc a' b') y| ≤
          cM * N * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (m + 1)) := by
    rcases Nat.eq_zero_or_pos l with hl0 | hl1
    · have hz : mlT = fun _ ↦ 0 := by funext s; simp [hmlT, hl0]
      rw [hz]
      refine ⟨contDiffOn_const, fun m _ y _ ↦ ?_⟩
      have h0 : iteratedDerivWithin m (fun _ : ℝ ↦ (0 : ℝ)) (Icc a' b') y = 0 := by
        rw [iteratedDerivWithin_const]; simp
      rw [h0, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (hψ l).le (hW.pos _).le)
    · have hz : mlT = fun s ↦
          inner ℝ (unitVec (T.pl.xiN l s)) ((Mgrad T l s) (perp (unitVec (T.pl.xiN l s)))) := by
        funext s; simp [hmlT, show l ≠ 0 by omega]
      rw [hz]
      have hτlN : Kit.Weight.Bdd N (fun i ↦ T.pl.Ufan l k i) a (T.pl.tauTilt l) (Icc a' b') :=
        fun m hm y hy ↦
        (hτold l le_rfl m hm y hy).trans (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (hψle l hlk) hM0).trans (by rw [mul_one]; exact hMN))
            (hW.pos m).le)
      have hMl := fan_step_ring_s_rc_2_aux_Mterm T l (fun s ↦ Mgrad T l s) hab a hW hW0 hN0
        (mul_nonneg (mul_nonneg hN0 (hψ l).le) (hϖ l).le) (hne l (by omega)) (hsmJ l hlk).1 hτlN
        (fun i j ↦
          ((((innerSL ℝ (e i : R2)).comp
            (ContinuousLinearMap.apply ℝ R2 (e j))).contDiff.comp_contDiffOn
          (hMrows k hk l hlk a' b' hka hab hbk l hl1 (by omega)).1).congr fun s _ ↦ by simp))
        (fun i j m hm y hy ↦ by
          have h := (hMrows k hk l hlk a' b' hka hab hbk l hl1 (by omega)).2 i j m hm y hy
          rw [min_eq_left hlk] at h
          exact h.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCM2N (hψ l).le) (hϖ l).le)
              (hW.pos m).le))
      refine ⟨hMl.2.1, fun m hm y hy ↦ ?_⟩
      have h := hMl.2.2.2 m hm y hy
      rw [← hcM] at h
      have hshl := hshift l l k m le_rfl hlk
      calc _ ≤ cM * (N * T.pl.psi0 (l + 1) * T.pl.varpiS l) * T.pl.Ufan l k m := h
        _ = cM * N * T.pl.psi0 (l + 1) * (T.pl.varpiS l * T.pl.Ufan l k m) := by ring
        _ ≤ cM * N * T.pl.psi0 (l + 1) * T.pl.Ufan l k (m + 1) :=
          mul_le_mul_of_nonneg_left hshl (by have := (hψ l).le; positivity)
        _ = cM * N * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (m + 1)) := by ring
  clear hcM
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = 2 * cT * N ^ 5 + 2 * N ^ 5 * cE + 2 * cM * N := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQdef]; have := hcE0; positivity
  have hRC0 : ContDiffOn ℝ ∞ (fun s ↦ (∑ l' ∈ Finset.range l,
        (inner ℝ (unitVec (T.pl.xiN k s)) ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN k s)))) -
          inner ℝ (unitVec (T.pl.xiN l s))
            ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN l s)))))) +
      ∑ l' ∈ Finset.Ico l k, inner ℝ (unitVec (T.pl.xiN k s))
        ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN k s))))) (Icc a' b') :=
    (ContDiffOn.sum fun l' hl' ↦ hR1C l' hl').add (ContDiffOn.sum fun l' hl' ↦ hR2C l' hl')
  have hRC : ContDiffOn ℝ ∞ (fun s ↦ ((∑ l' ∈ Finset.range l,
        (inner ℝ (unitVec (T.pl.xiN k s)) ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN k s)))) -
          inner ℝ (unitVec (T.pl.xiN l s))
            ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN l s)))))) +
      ∑ l' ∈ Finset.Ico l k, inner ℝ (unitVec (T.pl.xiN k s))
        ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN k s))))) +
      (inner ℝ (unitVec (T.pl.xiN k s)) ((Mgrad T k s) (perp (unitVec (T.pl.xiN k s)))) - mlT s))
        (Icc a' b') :=
    hRC0.add (hMk.2.1.sub hml.1)
  have hRB : Kit.Weight.Bdd (Q * T.pl.psi0 (l + 1)) (fun i ↦ T.pl.Ufan l k (i + 1)) a (fun s ↦
      ((∑ l' ∈ Finset.range l,
        (inner ℝ (unitVec (T.pl.xiN k s)) ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN k s)))) -
          inner ℝ (unitVec (T.pl.xiN l s))
            ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN l s)))))) +
      ∑ l' ∈ Finset.Ico l k, inner ℝ (unitVec (T.pl.xiN k s))
        ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN k s))))) +
      (inner ℝ (unitVec (T.pl.xiN k s)) ((Mgrad T k s) (perp (unitVec (T.pl.xiN k s)))) - mlT s))
        (Icc a' b') := by
    intro m hm y hy
    rw [iteratedDerivWithin_fun_add hy hUJ ((hRC0.contDiffWithinAt hy).of_le (le_top' m))
        (((hMk.2.1.sub hml.1).contDiffWithinAt hy).of_le (le_top' m)),
      iteratedDerivWithin_fun_add hy hUJ
        (((ContDiffOn.sum fun l' hl' ↦ hR1C l' hl').contDiffWithinAt hy).of_le (le_top' m))
      (((ContDiffOn.sum fun l' hl' ↦ hR2C l' hl').contDiffWithinAt hy).of_le (le_top' m)),
      fan_kit_aux_dsub hy hUJ ((hMk.2.1.contDiffWithinAt hy).of_le (le_top' m))
        ((hml.1.contDiffWithinAt hy).of_le (le_top' m))]
    refine (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans le_rfl) ((abs_sub _ _).trans le_rfl) |>.trans ?_)
    have h1' := hR1 m hm y hy
    have h2' := hR2 m hm y hy
    have h3' := hMkB m hm y hy
    have h4' := hml.2 m hm y hy
    rw [hQdef]
    nlinarith [h1', h2', h3', h4', mul_nonneg (hψ l).le (hW.pos (m + 1)).le]
  have hPd : ∀ y ∈ Icc a' b', HasDerivWithinAt (fun x ↦ T.pl.tauTilt l x - T.pl.tauTilt k x)
      (((∑ l' ∈ Finset.range l,
        (inner ℝ (unitVec (T.pl.xiN k y)) ((Reg.siteD T.pl l' y) (perp (unitVec (T.pl.xiN k y)))) -
          inner ℝ (unitVec (T.pl.xiN l y))
            ((Reg.siteD T.pl l' y) (perp (unitVec (T.pl.xiN l y)))))) +
      ∑ l' ∈ Finset.Ico l k, inner ℝ (unitVec (T.pl.xiN k y))
        ((Reg.siteD T.pl l' y) (perp (unitVec (T.pl.xiN k y))))) +
      (inner ℝ (unitVec (T.pl.xiN k y)) ((Mgrad T k y) (perp (unitVec (T.pl.xiN k y)))) - mlT y))
        (Icc a' b') y := by
    intro y hy
    obtain ⟨-, -, hE1, -, hD, -⟩ :=
      fan_ident_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk y (hJ y hy).1 (hJ y hy).2.1
    have hl' : HasDerivAt (T.pl.tauTilt l)
        (-(inner ℝ (unitVec (T.pl.xiN l y)) ((T.pl.Dlt l y) (perp (unitVec (T.pl.xiN l y)))) +
          mlT y)) y := by
      rcases Nat.eq_zero_or_pos l with hl0 | hl1
      · have hz : mlT y = 0 := by simp [hmlT, hl0]
        rw [hz, add_zero]
        subst hl0
        exact fanBridge_base_tilt NStar Cr Cg K hK χ₀ hχ η T hT k hk y (hJ y hy).1
      · have hz : mlT y = inner ℝ (unitVec (T.pl.xiN l y))
            ((Mgrad T l y) (perp (unitVec (T.pl.xiN l y)))) := by
          simp [hmlT, show l ≠ 0 by omega]
        rw [hz]; convert hE1 l hl1 hlk using 1; rw [add_apply, inner_add_right]
    have hk' : HasDerivAt (T.pl.tauTilt k)
        (-(inner ℝ (unitVec (T.pl.xiN k y)) ((T.pl.Dlt k y) (perp (unitVec (T.pl.xiN k y)))) +
        inner ℝ (unitVec (T.pl.xiN k y)) ((Mgrad T k y) (perp (unitVec (T.pl.xiN k y)))))) y := by
      convert hE1 k hk le_rfl using 1; rw [add_apply, inner_add_right]
    have h := (hl'.sub hk').hasDerivWithinAt (s := Icc a' b')
    refine h.congr_deriv ?_
    rw [hD l (by omega), hD k (by omega), fan_kit_aux_Jframe _ (hne l (by omega) y hy),
      fan_kit_aux_Jframe _ (hne k (by omega) y hy), Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le l) hlk, Finset.sum_sub_distrib]
    ring
  have hPB : Kit.Weight.Bdd ((Q + 2 * N) * T.pl.psi0 (l + 1)) (fun i ↦ T.pl.Ufan l k i) (a + 1)
      (fun x ↦ T.pl.tauTilt l x - T.pl.tauTilt k x) (Icc a' b') := by
    refine Kit.Weight.Bdd.of_deriv hab hPd ?_ (fun y hy ↦ ?_)
    · intro m hm y hy
      exact (hRB m hm y hy).trans
          (mul_le_mul_of_nonneg_right (by nlinarith [(hψ l).le]) (hW.pos _).le)
    · have h1' := hτl 0 (Nat.zero_le _) y hy
      have h2' := hτk 0 (Nat.zero_le _) y hy
      simp only [iteratedDerivWithin_zero] at h1' h2'
      calc |T.pl.tauTilt l y - T.pl.tauTilt k y| ≤ |T.pl.tauTilt l y| +
            |T.pl.tauTilt k y| := abs_sub _ _
        _ ≤ M * T.pl.psi0 (l + 1) * T.pl.Ufan l k 0 + M * T.pl.psi0 (l + 1) * T.pl.Ufan l k 0 :=
          add_le_add h1' h2'
        _ ≤ (Q + 2 * N) * T.pl.psi0 (l + 1) * T.pl.Ufan l k 0 := by
            have h0 : 0 ≤ T.pl.psi0 (l + 1) * T.pl.Ufan l k 0 := mul_nonneg (hψ l).le (hW.pos 0).le
            have hMN' : M * (T.pl.psi0 (l + 1) * T.pl.Ufan l k 0) ≤
                N * (T.pl.psi0 (l + 1) * T.pl.Ufan l k 0) :=
              mul_le_mul_of_nonneg_right hMN h0
            have hQ' : 0 ≤ Q * (T.pl.psi0 (l + 1) * T.pl.Ufan l k 0) := mul_nonneg hQ0 h0
            linarith
  have hτkA : |iteratedDerivWithin (a + 1) (T.pl.tauTilt k) (Icc a' b') x| ≤
      N * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (a + 1)) := by
    obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = (T.pl.t k + a') / 2 := ⟨_, rfl⟩
    have ha₂k : T.pl.t k < a₂ := by rw [ha₂]; linarith
    have ha₂a : a₂ < a' := by rw [ha₂]; linarith
    have hτkC₂ : ContDiffOn ℝ ∞ (T.pl.tauTilt k) (Icc a₂ (T.pl.t (k + 1))) :=
      (hsm k le_rfl).1.mono (Icc_subset_Icc (by linarith) le_rfl)
    rw [iteratedDerivWithin_Icc_subset hab ha₂a.le hbk.le hτkC₂ hx]
    have hev : Icc a₂ (T.pl.t (k + 1)) =ᶠ[nhds x] Ici 0 := by
      have h1' : Ioo a₂ (T.pl.t (k + 1)) ∈ nhds x :=
        Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
      filter_upwards [h1'] with z hz
      simp only [eq_iff_iff]
      exact ⟨fun _ ↦ (by linarith [hz.1] : (0 : ℝ) ≤ z), fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
    rw [iteratedDerivWithin_congr_set hev]
    have h := hL (a + 1) le_rfl k hk x (hJ x hx).2.2
    have ht := hterm l k (a + 1) hlk k (Finset.mem_Icc.2 ⟨hlk, le_rfl⟩)
    calc |iteratedDerivWithin (a + 1) (T.pl.tauTilt k) (Ici 0) x| ≤
          CL * T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (a + 1) := h
      _ ≤ |CL| * (T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (a + 1)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (hψ k).le
            (pow_nonneg (hϖ k).le _))
      _ ≤ N * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (a + 1)) :=
        mul_le_mul hCLN ht (mul_nonneg (hψ k).le (pow_nonneg (hϖ k).le _)) hN0
  have hsplitτ : iteratedDerivWithin (a + 1) (T.pl.tauTilt l) (Icc a' b') x =
      iteratedDerivWithin (a + 1) (fun x ↦ T.pl.tauTilt l x - T.pl.tauTilt k x) (Icc a' b') x +
        iteratedDerivWithin (a + 1) (T.pl.tauTilt k) (Icc a' b') x := by
    rw [fan_kit_aux_dsub hx hUJ ((hτlC.contDiffWithinAt hx).of_le (le_top' _))
        ((hτkC.contDiffWithinAt hx).of_le (le_top' _))]
    ring
  rw [hsplitτ]
  have hP := hPB (a + 1) le_rfl x hx
  calc |iteratedDerivWithin (a + 1) (fun x ↦ T.pl.tauTilt l x - T.pl.tauTilt k x) (Icc a' b') x +
        iteratedDerivWithin (a + 1) (T.pl.tauTilt k) (Icc a' b') x|
      ≤ (Q + 2 * N) * T.pl.psi0 (l + 1) * T.pl.Ufan l k (a + 1) +
        N * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (a + 1)) :=
        (abs_add_le _ _).trans (add_le_add hP hτkA)
    _ = Cfin * (T.pl.psi0 (l + 1) * T.pl.Ufan l k (a + 1)) := by rw [hCfin, hQdef]; ring
    _ = Cfin * ∑ m ∈ Finset.Icc l k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ (a + 1) := by rw [hcur_l]

/-- One fan step: the fan bounds of order `a` and the weighted bounds on the gradient terms give the
fan bounds of order `a + 1`. -/
private theorem fan_step_ring (NStar Cr Cg : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (n a : ℕ) (ha : a ≤ n)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n) (hfan : FanBoundsR T a)
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k n)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (hET : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ Mgrad T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) a
          (fun s ↦ inner ℝ (e i₁) ((Mgrad T l s) (e j₁))) (Icc a' b'))
    (hETL : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ MgradLayers T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (a + 1)
          (fun s ↦ inner ℝ (e i₁) ((MgradLayers T l s) (e j₁))) (Icc a' b'))
    (hETG : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ steerG η T l s) (Icc a' b') ∧
        (∀ s ∈ Icc a' b', ∀ i₁ j₁ : Fin 2, |inner ℝ (e i₁) ((steerG η T l s) (e j₁))| ≤ 1e-12) ∧
        ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (a + 1)
          (fun s ↦ inner ℝ (e i₁) ((steerG η T l s) (e j₁))) (Icc a' b'))
    (hEOm : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (EOm T l) (Icc a' b') ∧
        Kit.Weight.Bdd (C * T.pl.sigmaFlat l * T.pl.varpiS l) (fun m ↦ T.pl.Ufan lam k m) a
          (EOm T l) (Icc a' b'))
    (hKap : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ kappaEff T l u - κc) (Icc a' b') ∧
        Kit.Weight.Bdd C (fun m ↦ T.pl.Ufan lam k m) (a + 1)
          (fun u ↦ kappaEff T l u - κc) (Icc a' b'))
    (hEA : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k →
        ContDiffOn ℝ ∞ (fun s ↦ MgradG T l s) (Icc a' b') ∧ ∀ i₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l a')
          (fun m ↦ T.pl.Ufan lam k m) (a + 1)
          (fun s ↦ inner ℝ (e i₁) (MgradG T l s)) (Icc a' b')) :
    FanBoundsR T (a + 1) := by
  have hcur := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hpsi100 : ∀ k, 1 ≤ k → T.pl.psi0 (k + 1) ≤ 1 / 100 := fun k _ ↦
    fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT k
  have hbase_shear : ∀ k, 1 ≤ k → ∀ u ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      HasDerivAt (T.pl.Omega 0) (κc * T.pl.Agrad 0 u * Real.sin (T.pl.tauTilt 0 u)) u :=
    fun k hk u hu ↦ fanBridge_base_shear NStar Cr Cg K hK χ₀ hχ η T hT k hk u hu
  have hΩa : ∃ CΩ : ℝ, 0 ≤ CΩ ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.pl.Omega l') (Icc a' b') ∧
        Kit.Weight.Bdd (CΩ * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) a (T.pl.Omega l')
          (Icc a' b') := by
    obtain ⟨M, hM1, hkit⟩ := fan_kit_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode a hfan hcur
    refine ⟨M, by linarith, fun k hk lam hlam a' b' h1 h2 h3 l' hl' ↦ ?_⟩
    obtain ⟨-, hsm, -, -, -, -, hΩold, -, -⟩ := hkit k hk lam hlam a' b' h1 h2 h3
    exact ⟨(hsm l' (by omega)).2.1, hΩold l' hl'⟩
  have hconjA := fanBridge_conjFactor_rows NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hNreg n a ha
      hsites hfan hxc hnode
    hsiteRows a (Nat.le_succ a) hΩa
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have htilt0a : ∃ C : ℝ, ∀ i ≤ a, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc 0 k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i := by
    obtain ⟨C, hC⟩ := hfan.tilt
    exact ⟨C, fun i hi k hk t' ht' hT' ↦ hC i hi k hk 0 (Nat.zero_le _) t' ht' hT'⟩
  have hconj0a : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
        ContDiffOn ℝ ∞ (T.conjFactor 0) (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor 0 s * T.pl.Omega 0 s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun i ↦ T.pl.Ufan 0 k i) a (T.conjFactor 0) (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat 0) (fun i ↦ T.pl.Ufan 0 k i) a
          (fun s ↦ T.conjFactor 0 s * T.pl.Omega 0 s) (Icc a' b') := by
    obtain ⟨Mc, hMc0, hMc⟩ := hconjA
    exact ⟨Mc, hMc0, fun k hk a' b' h1 h2 h3 ↦ hMc k hk 0 (Nat.zero_le _) a' b' h1 h2 h3 0 le_rfl⟩
  have hEV0a := fanBridge_errV_base_rows NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle thr4 Kc
      hKc hNring hΘ.cg
    hΘ.cutR hNreg n a ha hsites hfan hxc hnode a (Nat.le_succ a) htilt0a hconj0a
  have hEplA : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam → l' < k →
        ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
          Layer.shearCLM (T.pl.xi l' s)) (Icc a' b') ∧
        ∀ i j : Fin 2, Kit.Weight.Bdd (C * T.pl.psi0 (l' + 1) * T.pl.varpiS l')
          (fun i ↦ T.pl.Ufan lam k i) a
          (fun s ↦
            inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
              Layer.shearCLM (T.pl.xi l' s)) (e j))) (Icc a' b') := by
    obtain ⟨M, hM1, hkit⟩ := fan_kit_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode a hfan hcur
    obtain ⟨CM, hCM⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_mono
    obtain ⟨hV0sm, CV, hCV⟩ := hEV0a
    have hSF' := staircase_facts_ring NStar Cr Cg T hT
    obtain ⟨-, -, hpos', -, -, ⟨CU', hU'⟩, -⟩ := hcur
    refine ⟨M + |CV| * |CM|, by positivity, fun k hk lam hlam a' b' hka hab hbk l' hl' hl'k ↦ ?_⟩
    obtain ⟨_, hsm, hW, _, -, -, -, hEold, -⟩ := hkit k hk lam hlam a' b' hka hab hbk
    refine ⟨(hsm l' (by omega)).2.2.2.2, fun i j m hm y hy ↦ ?_⟩
    rcases Nat.eq_zero_or_pos l' with h0 | hpos''
    · subst h0
      obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = (T.pl.t k + a') / 2 := ⟨_, rfl⟩
      obtain ⟨b₂, hb₂⟩ : ∃ b₂ : ℝ, b₂ = (b' + T.pl.t (k + 1)) / 2 := ⟨_, rfl⟩
      have hka₂ : T.pl.t k < a₂ := by rw [ha₂]; linarith
      have ha₂a : a₂ < a' := by rw [ha₂]; linarith
      have hbb₂ : b' < b₂ := by rw [hb₂]; linarith
      have hb₂k : b₂ < T.pl.t (k + 1) := by rw [hb₂]; linarith
      have htk0 : 0 ≤ T.pl.t k := by
        have := hSF'.t_strictMono.monotone (Nat.zero_le k); rwa [hSF'.t_zero] at this
      have ha₂0 : 0 ≤ a₂ := by linarith
      have hψ0 : 0 < T.pl.psi0 (0 + 1) := (hpos' 0).1
      have hϖ0 : 0 < T.pl.varpiS 0 := (hpos' 0).2.1
      have hrow := fan_kit_aux_readE ((hV0sm k hk).mono (Icc_subset_Icc ha₂0 hb₂k.le))
          ha₂0 ha₂a hab hbb₂
        (B := fun i ↦ |CV| * T.pl.psi0 (0 + 1) * T.pl.varpiS 0 * T.pl.Ufan 0 k i)
          (n := a) fun i hi y hy ↦
        (hCV i hi k hk y ⟨hka.le.trans hy.1, lt_of_le_of_lt hy.2 hbk⟩).trans
          (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hψ0.le) hϖ0.le)
          ((hU' 0 k (Nat.zero_le _)).pos i).le)
      calc |iteratedDerivWithin m
              (fun s ↦
                inner ℝ (e i) ((Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) •
                  Layer.shearCLM (T.pl.xi 0 s)) (e j)))
              (Icc a' b') y|
          ≤ ‖iteratedDerivWithin m
              (fun s ↦ Reg.siteD T.pl 0 s - (T.conjFactor 0 s * T.pl.Omega 0 s) •
                Layer.shearCLM (T.pl.xi 0 s)) (Icc a' b') y‖ :=
            fan_kit_aux_entry (uniqueDiffOn_Icc hab) hy
              (((hsm 0 (by omega)).2.2.2.2.contDiffWithinAt hy).of_le
              (by norm_cast; exact le_top)) i j
        _ ≤ |CV| * T.pl.psi0 (0 + 1) * T.pl.varpiS 0 * T.pl.Ufan 0 k m := hrow m hm y hy
        _ ≤ |CV| * T.pl.psi0 (0 + 1) * T.pl.varpiS 0 * (|CM| * T.pl.Ufan lam k m) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (abs_nonneg _) hψ0.le) hϖ0.le)
            exact (hCM 0 lam k m (Nat.zero_le _) hlam).trans
                (mul_le_mul_of_nonneg_right (le_abs_self _) (hW.pos m).le)
        _ ≤ (M + |CV| * |CM|) * T.pl.psi0 (0 + 1) * T.pl.varpiS 0 * T.pl.Ufan lam k m := by
            have h0 : 0 ≤ T.pl.psi0 (0 + 1) * T.pl.varpiS 0 * T.pl.Ufan lam k m :=
              mul_nonneg (mul_nonneg hψ0.le hϖ0.le) (hW.pos m).le
            nlinarith [abs_nonneg CV, abs_nonneg CM]
    · exact (hEold l' hpos'' hl' hl'k i j m hm y hy).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg CV, abs_nonneg CM]) (hpos' l').1.le)
          (hpos' l').2.1.le) (hW.pos m).le)
  have hETlogA := hET
  have hETa : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k →
        ContDiffOn ℝ ∞ (fun s ↦ Mgrad T l s) (Icc a' b') ∧ ∀ i j : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun i ↦ T.pl.Ufan lam k i) a
          (fun s ↦ inner ℝ (e i) ((Mgrad T l s) (e j))) (Icc a' b') := by
    obtain ⟨C, hC0, hC⟩ := hET
    exact ⟨C, hC0, fun k hk lam hlam a' b' h1 h2 h3 l hl1 hlk ↦
      ⟨(hC k hk lam hlam a' b' h1 h2 h3 l hl1 (by omega) (fun h ↦ absurd h (by omega))).1,
        fun i j m hm ↦
        (hC k hk lam hlam a' b' h1 h2 h3 l hl1 (by omega) (fun h ↦ absurd h (by omega))).2 i
        j m (by omega)⟩⟩
  have hEOma := hEOm
  have hEAa : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k →
        ContDiffOn ℝ ∞ (fun s ↦ MgradG T l s) (Icc a' b') ∧ ∀ i₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l a') (fun m ↦ T.pl.Ufan lam k m) a
          (fun s ↦ inner ℝ (e i₁) (MgradG T l s)) (Icc a' b') := by
    obtain ⟨C, hC0, hC⟩ := hEA
    exact ⟨C, hC0, fun k hk lam hlam a' b' h1 h2 h3 l hl1 hlk ↦
      ⟨(hC k hk lam hlam a' b' h1 h2 h3 l hl1 hlk).1, fun i₁ m hm ↦
        (hC k hk lam hlam a' b' h1 h2 h3 l hl1 hlk).2 i₁ m (by omega)⟩⟩
  have hrho := fan_rho_psi_ring NStar Cr Cg T hT
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨_, _, hpos, -, -, ⟨CU, hU⟩, _, _, -, -, -, -⟩ := hcur
  have hψ : ∀ m, 0 < T.pl.psi0 (m + 1) := fun m ↦ (hpos m).1
  have hϖ : ∀ m, 0 < T.pl.varpiS m := fun m ↦ (hpos m).2.1
  have hσp : ∀ m, 0 < T.pl.sigmaFlat m := fun m ↦ (hpos m).2.2
  have hUp : ∀ l k i, l ≤ k → 0 < T.pl.Ufan l k i := fun l k i h ↦ (hU l k h).pos i
  have hcur0 : ∀ l k i, 0 ≤ ∑ m ∈ Finset.Icc l k, T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i :=
    fun l k i ↦ Finset.sum_nonneg fun m _ ↦ mul_nonneg (hψ m).le (pow_nonneg (hϖ m).le _)
  have hlev := fan_step_ring_s_pot_8_aux_levertilt NStar Cr Cg K hK χ₀ hχ η T hT hcore a hfan
      (SolutionConstruction.fan_currency NStar T.pl hT.toCore) hpsi100
  have htiltNew := fan_step_ring_s_rc_2_aux_tilt NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore hnode a hfan
      (SolutionConstruction.fan_currency NStar T.pl hT.toCore) hrho hlev hconjA hEplA hETa
  have htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i := by
    refine fan_step_aux_extend (fun i C ↦ ∀ k, 1 ≤ k → ∀ l, l ≤ k →
        ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i)
      (fun i C C' hCC' h k hk l hl t' ht' hT' ↦
          (h k hk l hl t' ht' hT').trans (mul_le_mul_of_nonneg_right hCC' (hcur0 l k i)))
      hfan.tilt ?_
    obtain ⟨C2, h2⟩ := htiltNew
    obtain ⟨CL, hL⟩ := hlev
    refine ⟨max C2 |CL|, fun k hk l hl t' ht' _ ↦ ?_⟩
    rcases lt_or_eq_of_le hl with hlt | heq
    · exact (h2 k hk l hlt t' ht').trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hcur0 l k _))
    · subst heq
      rw [Finset.Icc_self, Finset.sum_singleton]
      calc |iteratedDerivWithin (a + 1) (T.pl.tauTilt l) (Ici 0) t'| ≤
            CL * T.pl.psi0 (l + 1) * T.pl.varpiS l ^ (a + 1) :=
            hL (a + 1) le_rfl l hk t' ht'
        _ ≤ |CL| * (T.pl.psi0 (l + 1) * T.pl.varpiS l ^ (a + 1)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (hψ l).le
              (pow_nonneg (hϖ l).le _))
        _ ≤ max C2 |CL| * (T.pl.psi0 (l + 1) * T.pl.varpiS l ^ (a + 1)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg (hψ l).le (pow_nonneg (hϖ l).le _))
  have htilt0' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc 0 k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i := by
    obtain ⟨C, hC⟩ := htilt'
    exact ⟨C, fun i hi k hk t' ht' hT' ↦ hC i hi k hk 0 (Nat.zero_le _) t' ht' hT'⟩
  have hEG0 := fanBridge_errG_base_rows NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle thr4 Kc
      hKc hNring hΘ.cg
    hΘ.cutR hNreg n a ha hsites hfan hxc (a + 1) le_rfl htilt0'
  have herr0 : ∃ C : ℝ, ∀ i ≤ a, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      ‖iteratedDerivWithin i (fun s ↦
        Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Ici 0) t'‖ ≤
        C * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 t' * T.pl.Ufan 0 k i := by
    obtain ⟨C0, hC0⟩ := hEG0.2
    exact ⟨C0, fun i hi ↦ hC0 i (by omega)⟩
  have htilt'' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i := by
    obtain ⟨C, hC⟩ := htilt'
    exact ⟨C, fun i hi k hk l hl t' ht' ↦
        hC i hi k hk l hl t' ht' (lt_trans ht'.2 (hSF.t_lt (k + 1)))⟩
  have hshear' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.Omega l) (Ici 0) t'| ≤
          C * T.pl.sigmaFlat l * T.pl.Ufan l k i := by
    refine fan_step_aux_extend (fun i C ↦ ∀ k, 1 ≤ k → ∀ l, l ≤ k →
        ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.Omega l) (Ici 0) t'| ≤ C * T.pl.sigmaFlat l * T.pl.Ufan l k i)
      (fun i C C' hCC' h k hk l hl t' ht' hT' ↦ (h k hk l hl t' ht' hT').trans ?_) hfan.shear ?_
    · rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hCC' (mul_nonneg (hσp l).le (hUp l k i hl).le)
    · obtain ⟨C, hC⟩ := fan_step_ring_s_for_3_aux_shear NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore a
          hfan (SolutionConstruction.fan_currency NStar T.pl hT.toCore) hbase_shear hEOma
      exact ⟨C, fun k hk l hl t' ht' _ ↦ hC k hk l hl t' ht'⟩
  have hshear'' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.Omega l) (Ici 0) t'| ≤
          C * T.pl.sigmaFlat l * T.pl.Ufan l k i := by
    obtain ⟨C, hC⟩ := hshear'
    exact ⟨C, fun i hi k hk l hl t' ht' ↦
        hC i hi k hk l hl t' ht' (lt_trans ht'.2 (hSF.t_lt (k + 1)))⟩
  have hΩs : ∃ CΩ : ℝ, 0 ≤ CΩ ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.pl.Omega l') (Icc a' b') ∧
        Kit.Weight.Bdd (CΩ * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) (a + 1) (T.pl.Omega l')
          (Icc a' b') := by
    obtain ⟨M, _, hkit⟩ := fan_kit_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode a hfan
      (SolutionConstruction.fan_currency NStar T.pl hT.toCore)
    obtain ⟨CM, hCM⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_mono
    obtain ⟨CΩ, hCΩ⟩ := hshear''
    refine ⟨|CΩ| * |CM|, by positivity, fun k hk lam hlam a' b' hka hab hbk l' hl' ↦ ?_⟩
    obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = (T.pl.t k + a') / 2 := ⟨_, rfl⟩
    obtain ⟨b₂, hb₂⟩ : ∃ b₂ : ℝ, b₂ = (b' + T.pl.t (k + 1)) / 2 := ⟨_, rfl⟩
    have hka₂ : T.pl.t k < a₂ := by rw [ha₂]; linarith
    have ha₂a : a₂ < a' := by rw [ha₂]; linarith
    have hbb₂ : b' < b₂ := by rw [hb₂]; linarith
    have hb₂k : b₂ < T.pl.t (k + 1) := by rw [hb₂]; linarith
    have htk0 : 0 ≤ T.pl.t k := by
      have := hSF.t_strictMono.monotone (Nat.zero_le k); rwa [hSF.t_zero] at this
    have ha₂0 : 0 ≤ a₂ := by linarith
    obtain ⟨-, hsm₂, -, -, -, -, -, -, -⟩ := hkit k hk lam hlam a₂ b₂ hka₂ (by linarith) hb₂k
    obtain ⟨-, -, hW, -, -, -, -, -, -⟩ := hkit k hk lam hlam a' b' hka hab hbk
    have hΩC₂ := (hsm₂ l' (by omega)).2.1
    refine ⟨hΩC₂.mono (Icc_subset_Icc ha₂a.le hbb₂.le), ?_⟩
    refine fan_kit_aux_read hΩC₂ ha₂0 ha₂a hab hbb₂ fun i hi y hy ↦ ?_
    have hyI : y ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) := ⟨hka.le.trans hy.1, lt_of_le_of_lt hy.2 hbk⟩
    have h := hCΩ i hi k hk l' (by omega) y hyI
    have hUi := (hU l' k (by omega)).pos i
    calc |iteratedDerivWithin i (T.pl.Omega l') (Ici 0) y| ≤
          CΩ * T.pl.sigmaFlat l' * T.pl.Ufan l' k i := h
      _ ≤ |CΩ| * T.pl.sigmaFlat l' * T.pl.Ufan l' k i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (hσp l').le) hUi.le
      _ ≤ |CΩ| * T.pl.sigmaFlat l' * (|CM| * T.pl.Ufan lam k i) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (hσp l').le)
          exact (hCM l' lam k i hl' hlam).trans
              (mul_le_mul_of_nonneg_right (le_abs_self _) (hW.pos i).le)
      _ = |CΩ| * |CM| * T.pl.sigmaFlat l' * T.pl.Ufan lam k i := by ring
  have hconj := fanBridge_conjFactor_rows NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hNreg n a ha
      hsites hfan hxc hnode
    hsiteRows (a + 1) le_rfl hΩs
  have hconj0 : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
        ContDiffOn ℝ ∞ (T.conjFactor 0) (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor 0 s * T.pl.Omega 0 s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun i ↦ T.pl.Ufan 0 k i) (a + 1) (T.conjFactor 0) (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat 0) (fun i ↦ T.pl.Ufan 0 k i) (a + 1)
          (fun s ↦ T.conjFactor 0 s * T.pl.Omega 0 s) (Icc a' b') := by
    obtain ⟨Mc, hMc0, hMc⟩ := hconj
    exact ⟨Mc, hMc0, fun k hk a' b' h1 h2 h3 ↦ hMc k hk 0 (Nat.zero_le _) a' b' h1 h2 h3 0 le_rfl⟩
  have hEV0 := fanBridge_errV_base_rows NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle thr4 Kc
      hKc hNring hΘ.cg
    hΘ.cutR hNreg n a ha hsites hfan hxc hnode (a + 1) le_rfl htilt0' hconj0
  have hlogA' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
        |iteratedDerivWithin i (fun x ↦ Real.log (T.pl.Agrad l x)) (Ici 0) t'| ≤
            C * T.pl.Ufan l k i := by
    have h := fan_step_aux_extend (a := a) (fun i C ↦ 1 ≤ i → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
        ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
        |iteratedDerivWithin i (fun x ↦ Real.log (T.pl.Agrad l x)) (Ici 0) t'| ≤
            C * T.pl.Ufan l k i)
      (fun i C C' hCC' h hi k hk l hl t' ht' hT' ↦ (h hi k hk l hl t' ht' hT').trans
        (mul_le_mul_of_nonneg_right hCC' (hUp l k i hl).le))
      (by obtain ⟨C, hC⟩ := hfan.logA; exact ⟨C, fun i hi hi1 ↦ hC i hi1 hi⟩)
      (by obtain ⟨C, hC⟩ := fan_step_logA_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore hnode a hfan
            hconjA hEplA herr0 hETlogA hEAa
          exact ⟨C, fun _ k hk l hl t' ht' _ ↦ hC k hk l hl t' ht'⟩)
    obtain ⟨C, hC⟩ := h
    exact ⟨C, fun i hi1 hi ↦ hC i hi hi1⟩
  have hlogA'' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (fun x ↦ Real.log (T.pl.Agrad l x)) (Ici 0) t'| ≤
          C * T.pl.Ufan l k i := by
    obtain ⟨C, hC⟩ := hlogA'
    exact ⟨C, fun i hi1 hi k hk l hl t' ht' ↦
        hC i hi1 hi k hk l hl t' ht' (lt_trans ht'.2 (hSF.t_lt (k + 1)))⟩
  have hxinorm' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
        |iteratedDerivWithin i (fun x ↦ Real.log ‖T.pl.xiN l x‖) (Ici 0) t'| ≤
            C * T.pl.Ufan (l - 1) k i := by
    have h := fan_step_aux_extend (a := a) (fun i C ↦ 1 ≤ i → ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
        ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
        |iteratedDerivWithin i (fun x ↦ Real.log ‖T.pl.xiN l x‖) (Ici 0) t'| ≤
            C * T.pl.Ufan (l - 1) k i)
      (fun i C C' hCC' h hi k hk l hl1 hl t' ht' hT' ↦ (h hi k hk l hl1 hl t' ht' hT').trans
        (mul_le_mul_of_nonneg_right hCC' (hUp (l - 1) k i (by omega)).le))
      (by obtain ⟨C, hC⟩ := hfan.xinorm; exact ⟨C, fun i hi hi1 ↦ hC i hi1 hi⟩)
      (by obtain ⟨C, hC⟩ := fan_step_ring_s_rc_2_aux_xinorm NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore
            hnode a hfan (SolutionConstruction.fan_currency NStar T.pl hT.toCore) hconjA hEplA hETa
          exact ⟨C, fun _ k hk l hl1 hl t' ht' _ ↦ hC k hk l hl1 hl t' ht'⟩)
    obtain ⟨C, hC⟩ := h
    exact ⟨C, fun i hi1 hi ↦ hC i hi hi1⟩
  have hxinorm'' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
        |iteratedDerivWithin i (fun x ↦ Real.log ‖T.pl.xiN l x‖) (Ici 0) t'| ≤
            C * T.pl.Ufan (l - 1) k i := by
    obtain ⟨C, hC⟩ := hxinorm'
    exact ⟨C, fun i hi1 hi k hk l hl1 hl t' ht' ↦
        hC i hi1 hi k hk l hl1 hl t' ht' (lt_trans ht'.2 (hSF.t_lt (k + 1)))⟩
  have herr' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), T.pl.manStart (l' + 1) ≤ t' →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s))
          (Ici 0) t'‖ ≤
            C * T.pl.psi0 (l' + 1) * T.pl.varpiS l' * T.pl.Ufan l' k i ∧
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s) (Ici 0) t'‖ ≤
            C * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' t' * T.pl.Ufan l' k i ∧
        |iteratedDerivWithin i
            (fun s ↦ inner ℝ (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)
              ((Reg.siteD T.pl l' s) (perp (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)))) (Ici 0) t'| ≤
            C * T.pl.psi0 (l' + 1) ^ 3 * T.pl.varpiS l' * T.pl.Ufan l' k i := by
    obtain ⟨CS, hS⟩ := fan_err_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hCrle hcore n hsiteRows
    obtain ⟨CE, hE⟩ := fan_err_exceptional_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode n a ha hsites
        hfan hconj htilt'' hlogA''
    refine ⟨max CS CE, fun i hi k hk l' hl1 hl' t' ht' hms ↦ ?_⟩
    have hT' : t' < T.pl.Tstar := lt_trans ht'.2 (hSF.t_lt (k + 1))
    have hA0 : 0 ≤ T.pl.Agrad l' t' := by unfold Tower.TowerData.Agrad; positivity
    have hm1 : 0 ≤ T.pl.psi0 (l' + 1) * T.pl.varpiS l' * T.pl.Ufan l' k i := by
      have := (hψ l').le; have := (hϖ l').le; have := (hUp l' k i hl').le; positivity
    have hm2 : 0 ≤ T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' t' * T.pl.Ufan l' k i := by cas
    have hm3 : 0 ≤ T.pl.psi0 (l' + 1) ^ 3 * T.pl.varpiS l' * T.pl.Ufan l' k i := by nlinarith
    by_cases hstr : n ≤ (T.pl.P l').m0
    · obtain ⟨h1, h2, h3⟩ := hS i (by omega) k hk l' hl1 hl' hstr t' ht' hT' hms
      exact ⟨h1.trans (by nlinarith [le_max_left CS CE]),
          h2.trans (by nlinarith [le_max_left CS CE]),
        h3.trans (by nlinarith [le_max_left CS CE])⟩
    · obtain ⟨h1, h2, h3⟩ := hE i hi k hk l' hl1 hl' (by omega) t' ht' hms
      exact ⟨h1.trans (by nlinarith [le_max_right CS CE]),
          h2.trans (by nlinarith [le_max_right CS CE]),
        h3.trans (by nlinarith [le_max_right CS CE])⟩
  have herrFB : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' < k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s))
          (Ici 0) t'‖ ≤
            C * T.pl.psi0 (l' + 1) * T.pl.varpiS l' * T.pl.Ufan l' k i ∧
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s) (Ici 0) t'‖ ≤
            C * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' t' * T.pl.Ufan l' k i := by
    obtain ⟨C, hC⟩ := herr'
    refine ⟨C, fun i hi k hk l' hl1 hl' t' ht' _ ↦ ?_⟩
    have hms : T.pl.manStart (l' + 1) ≤ t' := by
      obtain ⟨hDsel', hrun'⟩ := hT.run l' hl1
      exact (hrun'.tD_gt.2.le.trans
          (hSF.t_strictMono.monotone (show l' + 1 ≤ k by omega))).trans ht'.1
    obtain ⟨h1, h2, -⟩ := hC i hi k hk l' hl1 hl'.le t' ht' hms
    exact ⟨h1, h2⟩
  have herrD1 : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), T.pl.manStart (l' + 1) ≤ t' →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s))
          (Ici 0) t'‖ ≤
          C * T.pl.psi0 (l' + 1) * T.pl.varpiS l' * T.pl.Ufan l' k i := by
    obtain ⟨C, hC⟩ := herr'
    exact ⟨C, fun i hi k hk l' hl1 hl' t' ht' hms ↦ (hC i hi k hk l' hl1 hl' t' ht' hms).1⟩
  have hEpl' := fanBridge_errConj_entry_rows_succ NStar Cr Cg K hK χ₀ hχ η T hT hΘ a hfan
    herrD1 hEV0
  have hstrueNew := fan_step_strue_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore hnode a hfan
      hconj hEpl' htilt''
  have hstrue' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.Strue k) (Ici 0) t'| ≤ C := by
    refine fan_step_aux_extend (fun i C ↦ ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
        t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.Strue k) (Ici 0) t'| ≤ C) (fun i C C' hCC' h k hk t' ht' hT' ↦
          (h k hk t' ht' hT').trans hCC')
      hfan.strue ?_
    obtain ⟨C, hC⟩ := hstrueNew
    exact ⟨C, fun k hk t' ht' _ ↦ hC k hk t' ht'⟩
  obtain ⟨hslots, hleverNew⟩ :=
    fan_step_slow_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hcore hnode a hfan hconj hEpl' htilt''
        hshear'' hlogA'' herr' hEG0 hstrueNew hETL hETG hKap
  have hleverSlow' : ∃ C : ℝ, ∀ i ≤ a + 1 + 1, ∀ k, ∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))),
      ∀ j : Fin 4, (j = 0 ∨ j = 1) →
      |iteratedDerivWithin i (fun s' ↦ T.pl.zOf k s' j)
      (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C := by
    refine fan_step_aux_extend (a := a + 1) (fun i C ↦
        ∀ k, ∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))),
      ∀ j : Fin 4, (j = 0 ∨ j = 1) →
        |iteratedDerivWithin i (fun s' ↦ T.pl.zOf k s' j)
        (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C)
      (fun i C C' hCC' h k s hs j hj ↦ (h k s hs j hj).trans hCC') hfan.leverSlow hleverNew
  have hslots' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, ∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))),
      |iteratedDerivWithin i (T.pl.realEps1 k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.pl.realEps2 k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.pl.realEps3 k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.pl.realLam k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.pl.realEta k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C := by
    refine fan_step_aux_extend (fun i C ↦ ∀ k, ∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))),
      |iteratedDerivWithin i (T.pl.realEps1 k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.pl.realEps2 k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.pl.realEps3 k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.pl.realLam k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin i (T.pl.realEta k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C)
      (fun i C C' hCC' h k s hs ↦ ?_) hfan.slots hslots
    obtain ⟨h1, h2, h3, h4, h5⟩ := h k s hs
    exact ⟨h1.trans hCC', h2.trans hCC', h3.trans hCC', h4.trans hCC', h5.trans hCC'⟩
  exact ⟨htilt', hshear', hlogA', hxinorm', herrFB, hstrue', hleverSlow', hslots',
      hfan.strue_smooth, hfan.childC_smooth,
    hfan.smooth⟩

/-- The fan induction: the fan bounds `FanBoundsR T (n + 1)` at every order. -/
theorem fan_induction_ring (NStar Cr Cg : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (n : ℕ)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n)
    (hsiteRows : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k n)
    (hET : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ Mgrad T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) n
          (fun s ↦ inner ℝ (e i₁) ((Mgrad T l s) (e j₁))) (Icc a' b'))
    (hETL : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ MgradLayers T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (n + 1)
          (fun s ↦ inner ℝ (e i₁) ((MgradLayers T l s) (e j₁))) (Icc a' b'))
    (hETG : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ steerG η T l s) (Icc a' b') ∧
        (∀ s ∈ Icc a' b', ∀ i₁ j₁ : Fin 2, |inner ℝ (e i₁) ((steerG η T l s) (e j₁))| ≤ 1e-12) ∧
        ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (n + 1)
          (fun s ↦ inner ℝ (e i₁) ((steerG η T l s) (e j₁))) (Icc a' b'))
    (hEOm : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (EOm T l) (Icc a' b') ∧
        Kit.Weight.Bdd (C * T.pl.sigmaFlat l * T.pl.varpiS l) (fun m ↦ T.pl.Ufan lam k m) n
          (EOm T l) (Icc a' b'))
    (hKap : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ kappaEff T l u - κc) (Icc a' b') ∧
        Kit.Weight.Bdd C (fun m ↦ T.pl.Ufan lam k m) (n + 1)
          (fun u ↦ kappaEff T l u - κc) (Icc a' b'))
    (hEA : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k →
        ContDiffOn ℝ ∞ (fun s ↦ MgradG T l s) (Icc a' b') ∧ ∀ i₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l a')
          (fun m ↦ T.pl.Ufan lam k m) (n + 1)
          (fun s ↦ inner ℝ (e i₁) (MgradG T l s)) (Icc a' b')) :
    FanBoundsR T (n + 1) := by
  have hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))) :=
    fun k ↦ (hT.state (k + 1) (by omega)).1.xc_smooth
  have hETa : ∀ a, a ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' →
      a' < b' → b' < T.pl.t (k + 1) →
        ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
          ContDiffOn ℝ ∞ (fun s ↦ Mgrad T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
          Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
            (fun m ↦ T.pl.Ufan lam k m) a
            (fun s ↦ inner ℝ (e i₁) ((Mgrad T l s) (e j₁))) (Icc a' b') := by
    intro a ha
    obtain ⟨C, hC0, hC⟩ := hET
    refine ⟨C, hC0, fun k hk lam hlam a' b' h1 h2 h3 l hl hlk hg ↦ ?_⟩
    obtain ⟨hsm, hbdd⟩ := hC k hk lam hlam a' b' h1 h2 h3 l hl hlk hg
    exact ⟨hsm, fun i0 i1 m hm x hx ↦ hbdd i0 i1 m (by omega) x hx⟩
  have hETLa : ∀ a, a ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' →
      a' < b' → b' < T.pl.t (k + 1) →
        ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
          ContDiffOn ℝ ∞ (fun s ↦ MgradLayers T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
          Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
            (fun m ↦ T.pl.Ufan lam k m) (a + 1)
            (fun s ↦ inner ℝ (e i₁) ((MgradLayers T l s) (e j₁))) (Icc a' b') := by
    intro a ha
    obtain ⟨C, hC0, hC⟩ := hETL
    refine ⟨C, hC0, fun k hk lam hlam a' b' h1 h2 h3 l hl hlk hg ↦ ?_⟩
    obtain ⟨hsm, hbdd⟩ := hC k hk lam hlam a' b' h1 h2 h3 l hl hlk hg
    exact ⟨hsm, fun i0 i1 m hm x hx ↦ hbdd i0 i1 m (by omega) x hx⟩
  have hETGa : ∀ a, a ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' →
      a' < b' → b' < T.pl.t (k + 1) →
        ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
          ContDiffOn ℝ ∞ (fun s ↦ steerG η T l s) (Icc a' b') ∧
          (∀ s ∈ Icc a' b', ∀ i₁ j₁ : Fin 2, |inner ℝ (e i₁) ((steerG η T l s) (e j₁))| ≤ 1e-12) ∧
          ∀ i₁ j₁ : Fin 2,
          Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
            (fun m ↦ T.pl.Ufan lam k m) (a + 1)
            (fun s ↦ inner ℝ (e i₁) ((steerG η T l s) (e j₁))) (Icc a' b') := by
    intro a ha
    obtain ⟨C, hC0, hC⟩ := hETG
    refine ⟨C, hC0, fun k hk lam hlam a' b' h1 h2 h3 l hl hlk hg ↦ ?_⟩
    obtain ⟨hsm, h0, hbdd⟩ := hC k hk lam hlam a' b' h1 h2 h3 l hl hlk hg
    exact ⟨hsm, h0, fun i0 i1 m hm x hx ↦ hbdd i0 i1 m (by omega) x hx⟩
  have hEOma : ∀ a, a ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' →
      a' < b' → b' < T.pl.t (k + 1) →
        ∀ l, 1 ≤ l → l ≤ lam →
          ContDiffOn ℝ ∞ (EOm T l) (Icc a' b') ∧
          Kit.Weight.Bdd (C * T.pl.sigmaFlat l * T.pl.varpiS l) (fun m ↦ T.pl.Ufan lam k m) a
            (EOm T l) (Icc a' b') := by
    intro a ha
    obtain ⟨C, hC0, hC⟩ := hEOm
    refine ⟨C, hC0, fun k hk lam hlam a' b' h1 h2 h3 l hl hlk ↦ ?_⟩
    obtain ⟨hsm, hbdd⟩ := hC k hk lam hlam a' b' h1 h2 h3 l hl hlk
    exact ⟨hsm, fun m hm x hx ↦ hbdd m (by omega) x hx⟩
  have hKapa : ∀ a, a ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' →
      a' < b' → b' < T.pl.t (k + 1) →
        ∀ l, 1 ≤ l → l ≤ lam →
          ContDiffOn ℝ ∞ (fun u ↦ kappaEff T l u - κc) (Icc a' b') ∧
          Kit.Weight.Bdd C (fun m ↦ T.pl.Ufan lam k m) (a + 1) (fun u ↦ kappaEff T l u - κc)
            (Icc a' b') := by
    intro a ha
    obtain ⟨C, hC0, hC⟩ := hKap
    refine ⟨C, hC0, fun k hk lam hlam a' b' h1 h2 h3 l hl hlk ↦ ?_⟩
    obtain ⟨hsm, hbdd⟩ := hC k hk lam hlam a' b' h1 h2 h3 l hl hlk
    exact ⟨hsm, fun m hm x hx ↦ hbdd m (by omega) x hx⟩
  have hEAa : ∀ a, a ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' →
      a' < b' → b' < T.pl.t (k + 1) →
        ∀ l, 1 ≤ l → l ≤ k →
          ContDiffOn ℝ ∞ (fun s ↦ MgradG T l s) (Icc a' b') ∧ ∀ i₁ : Fin 2,
          Kit.Weight.Bdd (C * T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l a')
            (fun m ↦ T.pl.Ufan lam k m) (a + 1)
            (fun s ↦ inner ℝ (e i₁) (MgradG T l s)) (Icc a' b') := by
    intro a ha
    obtain ⟨C, hC0, hC⟩ := hEA
    refine ⟨C, hC0, fun k hk lam hlam a' b' h1 h2 h3 l hl hlk ↦ ?_⟩
    obtain ⟨hsm, hbdd⟩ := hC k hk lam hlam a' b' h1 h2 h3 l hl hlk
    exact ⟨hsm, fun i0 m hm x hx ↦ hbdd i0 m (by omega) x hx⟩
  have h : ∀ a, a ≤ n + 1 → FanBoundsR T a := by
    intro a
    induction a with
    | zero => intro _; exact fan_order0_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore
    | succ a ih =>
      intro ha
      exact fan_step_ring NStar Cr Cg hNreg K hK χ₀ hχ η T hT hΘ hCrle hcore n a (by omega) hsites
        (ih (by omega)) hsiteRows hxc hnode (hETa a (by omega)) (hETLa a (by omega))
          (hETGa a (by omega)) (hEOma a (by omega))
        (hKapa a (by omega)) (hEAa a (by omega))
  exact h (n + 1) le_rfl

end SolutionConstruction
end Ring
end EulerBlowup
