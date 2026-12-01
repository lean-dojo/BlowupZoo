/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit.WeightedBounds
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates
import EulerBlowup.SolutionConstruction.FanRing.Exceptional

public import EulerBlowup.SolutionConstruction.FanRing.LogA.Front

/-!
# The logarithm of the amplitude along a fan step

Along a fan step the logarithm of the amplitude has bounded time derivatives: the `(a+1)`-th time
derivative of `log A_grad` of each layer is at most `C Ufan` (`fan_step_logA_ring`), from the
Riccati form of the slow equations. The Riccati split and the weighted bounds are in
`EulerBlowup.SolutionConstruction.FanRing.LogA.Riccati`, and the front of the child equation
in `EulerBlowup.SolutionConstruction.FanRing.LogA.Front`.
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

set_option maxHeartbeats 1000000 in
-- 590079 heartbeats: 35 `omega`, 33 `linarith`, 13 `positivity`; 487-line proof, 48-line statement
/-- Along a fan step, the `(a+1)`-th time derivative of `log A_grad` of each layer is at most
`C Ufan`. -/
theorem fan_step_logA_ring (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (a : ℕ) (hfan : FanBoundsR T a)
    (hconj : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun i ↦ T.pl.Ufan lam k i) (a) (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) (a)
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b'))
    (hEpl : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam → l' < k →
        ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
          Layer.shearCLM (T.pl.xi l' s)) (Icc a' b') ∧
        ∀ i j : Fin 2, Kit.Weight.Bdd (C * T.pl.psi0 (l' + 1) * T.pl.varpiS l')
          (fun i ↦ T.pl.Ufan lam k i) (a)
          (fun s ↦
            inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
              Layer.shearCLM (T.pl.xi l' s)) (e j))) (Icc a' b'))
    (herr0 : ∃ C : ℝ, ∀ i ≤ a, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      ‖iteratedDerivWithin i (fun s ↦
        Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Ici 0) t'‖ ≤
        C * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 t' * T.pl.Ufan 0 k i)
    (hET : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k + 1 → (l = k + 1 → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ Mgrad T l s) (Icc a' b') ∧ ∀ i₁ j₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (min l k + 1) * T.pl.varpiS (min l k))
          (fun m ↦ T.pl.Ufan lam k m) (a)
          (fun s ↦ inner ℝ (e i₁) ((Mgrad T l s) (e j₁))) (Icc a' b'))
    (hEA : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ k →
        ContDiffOn ℝ ∞ (fun s ↦ MgradG T l s) (Icc a' b') ∧ ∀ i₁ : Fin 2,
        Kit.Weight.Bdd (C * T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l a') (fun m ↦ T.pl.Ufan lam k m) (a)
          (fun s ↦ inner ℝ (e i₁) (MgradG T l s)) (Icc a' b')) :
    ∃ C : ℝ, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin (a + 1) (fun x ↦ Real.log (T.pl.Agrad l x)) (Ici 0) t'| ≤
          C * T.pl.Ufan l k (a + 1) := by
  have hcur := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨⟨cρ, hcρ, hρψ⟩, hArec, hρ10, -⟩ := fan_rho_psi_ring NStar Cr Cg T hT
  obtain ⟨CE, hCE0, hEent⟩ := hEpl
  obtain ⟨Mc, hMc0, hconjR⟩ := hconj
  obtain ⟨CT, hCT0, hETr⟩ := hET
  obtain ⟨CA, hCA0, hEAr⟩ := hEA
  obtain ⟨M, hM1, hread⟩ := fan_kit_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode a hfan hcur
  obtain ⟨M₂, hM₂⟩ : ∃ M₂ : ℝ, M₂ = M + CE + Mc + CT := ⟨_, rfl⟩
  have hMM₂ : M ≤ M₂ := by rw [hM₂]; linarith
  have hCEM₂ : CE ≤ M₂ := by rw [hM₂]; linarith
  have hMcM₂ : Mc ≤ M₂ := by rw [hM₂]; linarith
  have hCTM₂ : CT ≤ M₂ := by rw [hM₂]; linarith
  have hM₂0 : 0 ≤ M₂ := by rw [hM₂]; linarith
  obtain ⟨hψmono, hϖmono, hpos, ⟨Cσ, hσ⟩, _, ⟨CU, hU⟩, _, _, hshift, ⟨C10, h10⟩, -, -⟩ := hcur
  obtain ⟨C5, h5⟩ := hfan.err
  obtain ⟨C0, h0r⟩ := herr0
  obtain ⟨C5', hC5'⟩ : ∃ C5' : ℝ, C5' = |C5| + |C0| := ⟨_, rfl⟩
  have hC5le : |C5| ≤ C5' := by rw [hC5']; linarith [abs_nonneg C0]
  have hC0le : |C0| ≤ C5' := by rw [hC5']; linarith [abs_nonneg C5]
  obtain ⟨CM, hCM⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_mono
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hM0 : 0 ≤ M := by linarith
  have hψ : ∀ m, 0 < T.pl.psi0 (m + 1) := fun m ↦ (hpos m).1
  have hϖ : ∀ m, 0 < T.pl.varpiS m := fun m ↦ (hpos m).2.1
  have hσp : ∀ m, 0 < T.pl.sigmaFlat m := fun m ↦ (hpos m).2.2
  have hCσ0 : ∀ m, T.pl.sigmaFlat m * T.pl.psi0 (m + 1) ≤ |Cσ| * T.pl.varpiS m := fun m ↦
    (hσ m).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hϖ m).le)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2 ^ a * M * M + 1) ^ a := ⟨_, rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ S1 : ℝ, S1 = (M + 1) * (2 ^ a * M * (M ^ 2 + 1) + 1) ^ a := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2 : ℝ, S2 = (2 * M + 1) * (2 ^ a * M * ((2 * M) ^ 2 + 1) + 1) ^ a :=
    ⟨_, rfl⟩
  obtain ⟨cE, hcE⟩ : ∃ cE : ℝ, cE =
      16 * 4 ^ a * M₂ ^ 2 * ((2 * M₂ + 1) ^ 4 * ((2 ^ a * M₂ * (4 * M₂ ^ 2 + 1) + 1) ^ a) ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨Cfeed, hCfeed⟩ : ∃ Cfeed : ℝ,
      Cfeed = 2 ^ a * M * (8 * R) * (2 * M * S2) +
        2 * (2 ^ a * M * (M * S1) * (8 * |C5'| * |CM|)) := ⟨_, rfl⟩
  obtain ⟨Cfd, hCfd⟩ : ∃ Cfd : ℝ, Cfd = 4 ^ a * M ^ 2 * M * (2 * R) * (2 * Cfeed) * cρ⁻¹ * |Cσ| :=
    ⟨_, rfl⟩
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = cE * (M₂ * M₂ * |Cσ| + M₂) * |C10| := ⟨_, rfl⟩
  obtain ⟨Cfc, hCfc⟩ : ∃ Cfc : ℝ, Cfc = 2 ^ a * M * Mc * Cfd := ⟨_, rfl⟩
  obtain ⟨CEA, hCEA⟩ : ∃ CEA : ℝ, CEA =
      2 ^ a * M * Mc * (2 ^ a * M * (2 ^ a * M * (M * 1) * (2 * R)) *
        (2 * (2 ^ a * M * (M * S1) * (CA * 8)))) * |Cσ| := ⟨_, rfl⟩
  obtain ⟨CsM, hCsM⟩ : ∃ CsM : ℝ, CsM = cE * (M₂ * M₂ * |Cσ| + M₂) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hS10 : 0 ≤ S1 := by rw [hS1]; positivity
  have hS20 : 0 ≤ S2 := by rw [hS2]; positivity
  have hcE0 : 0 ≤ cE := by rw [hcE]; positivity
  have hCfeed0 : 0 ≤ Cfeed := by rw [hCfeed]; positivity
  have hCfd0 : 0 ≤ Cfd := by rw [hCfd]; positivity
  have hCst0 : 0 ≤ Cst := by rw [hCst]; positivity
  have hCsM0 : 0 ≤ CsM := by rw [hCsM]; positivity
  have hCfc0 : 0 ≤ Cfc := by rw [hCfc]; positivity
  have hCEA0 : 0 ≤ CEA := by rw [hCEA]; positivity
  refine ⟨Cfc + CEA + Cst + CsM, ?_⟩
  intro k hk l hl t' ht'
  have hk1 : 1 ≤ k + 1 := by omega
  have hAf : ∀ m, m ≤ k + 1 → 0 < T.pl.Aflat m := fun m hm ↦ (hT.state (k + 1) hk1).1.Aflat_pos m hm
  have htkk : T.pl.t k < T.pl.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  have htk1 : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have hUpos : 0 < T.pl.Ufan l k (a + 1) := (hU l k hl).pos (a + 1)
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have hconst : (fun x ↦ Real.log (T.pl.Agrad 0 x)) = fun _ ↦ Real.log T.pl.base.A0 := by
      funext x; rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl x).2.2.1]
    rw [hconst, iteratedDerivWithin_const, ite_eq_right (Nat.succ_ne_zero a), abs_zero]
    exact mul_nonneg (add_nonneg (add_nonneg (add_nonneg hCfc0 hCEA0) hCst0) hCsM0) hUpos.le
  have hψle : ∀ m, m ≤ k → T.pl.psi0 (m + 1) ≤ 1 := fun m _ ↦
    (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT m).trans (by norm_num)
  obtain ⟨a₀, ha₀, hsm, -⟩ := hfan.smooth k hk
  have hψsm : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t (k + 1))) := by
    obtain ⟨hD', hrun⟩ := hT.run k hk
    exact hrun.smooth
  have hAwinI : ∀ l', 1 ≤ l' → l' ≤ k → ∀ y ∈ T.pl.I k, T.pl.Aflat l' / 2 ≤ T.pl.Agrad l' y ∧
      T.pl.Agrad l' y ≤ 8 * T.pl.Aflat l' := by
    intro l' h1 h2 y hy
    exact (hT.older k hk y hy l' h1 h2).1.L.A_window y
      ⟨(hSF.t_strictMono.monotone (show l' - 1 ≤ k by omega)).trans hy.1, le_rfl⟩
      ((hSF.t_strictMono.monotone h2).trans hy.1)
  have hAC₀ : ContinuousOn (T.pl.Agrad l) (Icc a₀ (T.pl.t (k + 1))) := (hsm l hl).2.2.1.continuousOn
  have htkm : T.pl.t k ∈ Icc a₀ (T.pl.t (k + 1)) := ⟨ha₀.le, htkk.le⟩
  have hAtk : 0 < T.pl.Agrad l (T.pl.t k) := by
    have := (hAwinI l hl1 hl (T.pl.t k) ⟨le_rfl, htkk.le⟩).1; linarith [hAf l (by omega)]
  obtain ⟨δ, hδ, hδ'⟩ := (Metric.continuousWithinAt_iff.1 (hAC₀ _ htkm)) _ hAtk
  have ht0le : 0 ≤ T.pl.t (k - 1) := by
    have := hSF.t_strictMono.monotone (Nat.zero_le (k - 1)); rwa [hSF.t_zero] at this
  have htkmk : T.pl.t (k - 1) < T.pl.t k := hSF.t_strictMono (by omega)
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ =
      max (max a₀ ((T.pl.t (k - 1) + T.pl.t k) / 2)) (T.pl.t k - δ / 2) := ⟨_, rfl⟩
  have ha₁k : a₁ < T.pl.t k := by rw [ha₁]; exact max_lt (max_lt ha₀ (by linarith)) (by linarith)
  have ha₁0 : 0 ≤ a₁ := by
    rw [ha₁]; exact le_trans (le_trans (by linarith) (le_max_right _ _)) (le_max_left _ _)
  have hsub₁ : Icc a₁ (T.pl.t (k + 1)) ⊆ Icc a₀ (T.pl.t (k + 1)) :=
    Icc_subset_Icc (by rw [ha₁]; exact (le_max_left _ _).trans (le_max_left _ _)) le_rfl
  have hApos₁ : ∀ y ∈ Icc a₁ (T.pl.t (k + 1)), 0 < T.pl.Agrad l y := by
    intro y hy
    by_cases hyk : T.pl.t k ≤ y
    · have := (hAwinI l hl1 hl y ⟨hyk, hy.2⟩).1; linarith [hAf l (by omega)]
    · push Not at hyk
      have hdist : dist y (T.pl.t k) < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
        have : T.pl.t k - δ / 2 ≤ y := by rw [ha₁] at hy; exact (le_max_right _ _).trans hy.1
        linarith
      have h := hδ' (hsub₁ hy) hdist
      rw [Real.dist_eq] at h
      by_contra hle; push Not at hle
      have := abs_lt.1 h; linarith
  have hlogC₁ : ContDiffOn ℝ ∞ (fun x ↦ Real.log (T.pl.Agrad l x)) (Icc a₁ (T.pl.t (k + 1))) :=
    ((hsm l hl).2.2.1.mono hsub₁).log fun y hy ↦ (hApos₁ y hy).ne'
  have hgoal := fan_kit_aux_glue (f := fun x ↦ Real.log (T.pl.Agrad l x)) (i := a + 1)
    (B := (Cfc + CEA + Cst + CsM) * T.pl.Ufan l k (a + 1)) ha₁0 ha₁k htkk hlogC₁ ?_
  · exact hgoal t' ht'
  intro a' b' hka hab hbk x hx
  obtain ⟨hneJ, hsmJ, hW, hW0, hτold, -, hΩold, -, hlog⟩ := hread k hk l hl a' b' hka hab hbk
  have hJ : ∀ y ∈ Icc a' b', y ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) ∧ y < T.pl.Tstar ∧ y ∈ T.pl.I k :=
    fun y hy ↦ ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, lt_trans (by linarith [hy.2]) htk1,
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hUJ := uniqueDiffOn_Icc hab
  have hAwin : ∀ l', l' ≤ k → ∀ y ∈ Icc a' b', T.pl.Aflat l' / 2 ≤ T.pl.Agrad l' y ∧
      T.pl.Agrad l' y ≤ 8 * T.pl.Aflat l' := by
    intro l' hl' y hy
    rcases Nat.eq_zero_or_pos l' with rfl | h1
    · have h1 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl y).2.2.1
      have h2 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl (T.pl.t 0)).2.2.1
      have heq : T.pl.Agrad 0 y = T.pl.Aflat 0 := by unfold Tower.TowerData.Aflat; rw [h1, h2]
      rw [heq]; constructor <;> linarith [hAf 0 (by omega)]
    · exact hAwinI l' h1 hl' y (hJ y hy).2.2
  have hArow : ∀ l', l' ≤ l →
      Kit.Weight.Bdd (8 * T.pl.Aflat l' * R) (fun i ↦ T.pl.Ufan l k i) a
        (T.pl.Agrad l') (Icc a' b') ∧
      Kit.Weight.Bdd ((T.pl.Aflat l' / 2)⁻¹ * R) (fun i ↦ T.pl.Ufan l k i) a
        (fun x ↦ (T.pl.Agrad l' x)⁻¹) (Icc a' b') := by
    intro l' hl'
    have h := fan_step_logA_aux_Arow hab hW hW0 (hsmJ l' (by omega)).2.2.1
        (by linarith [hAf l' (by omega)] : 0 < T.pl.Aflat l' / 2)
      (hAwin l' (by omega)) hM0 a (hlog l' hl')
    rw [hR]; exact h
  obtain ⟨a₂, ha₂⟩ : ∃ a₂ : ℝ, a₂ = (T.pl.t k + a') / 2 := ⟨_, rfl⟩
  have ha₂k : T.pl.t k < a₂ := by rw [ha₂]; linarith
  have ha₂a : a₂ < a' := by rw [ha₂]; linarith
  have ha₂0 : 0 ≤ a₂ := by linarith [hSF.t_strictMono.monotone (Nat.zero_le k), hSF.t_zero]
  have hsub₂ : Icc a₂ (T.pl.t (k + 1)) ⊆ Icc a₀ (T.pl.t (k + 1)) :=
    Icc_subset_Icc (by linarith) le_rfl
  have hsubJ₂ : Icc a' b' ⊆ Icc a₂ (T.pl.t (k + 1)) := Icc_subset_Icc ha₂a.le hbk.le
  have hτl : Kit.Weight.Bdd (M * T.pl.psi0 (l + 1)) (fun i ↦ T.pl.Ufan l k i) a (T.pl.tauTilt l)
      (Icc a' b') := hτold l le_rfl
  have hsincosl := fan_kit_aux_sincos hab hW hW0 (hsmJ l hl).1 (mul_nonneg hM0 (hψ l).le) a hτl
  have hFl : M * T.pl.psi0 (l + 1) ≤ M := by nlinarith [hψle l hl]
  have hSl : (M * T.pl.psi0 (l + 1) + 1) * (2 ^ a * M * ((M * T.pl.psi0 (l + 1)) ^ 2 + 1) + 1) ^ a ≤
      S1 := by
    rw [hS1]; exact fan_kit_aux_cmono a hM0 (mul_nonneg hM0 (hψ l).le) hFl
  have hcosl : Kit.Weight.Bdd (M * S1) (fun i ↦ T.pl.Ufan l k i) a (fun x ↦
      Real.cos (T.pl.tauTilt l x)) (Icc a' b') :=
    hsincosl.2.mono le_rfl (hSl.trans (by nlinarith)) hW
  have hSl0 : 0 ≤ (M * T.pl.psi0 (l + 1) + 1) *
      (2 ^ a * M * ((M * T.pl.psi0 (l + 1)) ^ 2 + 1) + 1) ^ a := by
    have h1 : 0 ≤ M * T.pl.psi0 (l + 1) := mul_nonneg hM0 (hψ l).le
    have h2 : 0 ≤ 2 ^ a * M * ((M * T.pl.psi0 (l + 1)) ^ 2 + 1) :=
      mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) a) hM0) (by positivity)
    exact mul_nonneg (by linarith) (pow_nonneg (by linarith) a)
  have hsinl : Kit.Weight.Bdd (M * S1) (fun i ↦ T.pl.Ufan l k i) a (fun x ↦
      Real.sin (T.pl.tauTilt l x)) (Icc a' b') :=
    hsincosl.1.mono le_rfl (mul_le_mul hFl hSl hSl0 hM0) hW
  have hfeed_term : ∀ l' ∈ Finset.range l,
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (perp (unitVec (T.pl.xiN l s))) (Reg.siteG T.pl l' s))
        (Icc a' b') ∧
      Kit.Weight.Bdd (Cfeed * T.pl.Aflat l') (fun i ↦ T.pl.Ufan l k i) a
        (fun s ↦ inner ℝ (perp (unitVec (T.pl.xiN l s))) (Reg.siteG T.pl l' s)) (Icc a' b') := by
    intro l' hl'm
    have hl'l : l' < l := Finset.mem_range.1 hl'm
    have hl'k : l' ≤ k := by omega
    have hAl'0 : 0 < T.pl.Aflat l' := hAf l' (by omega)
    have hEC₂ : ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s)
        (Icc a₂ (T.pl.t (k + 1))) := by
      rcases Nat.eq_zero_or_pos l' with rfl | h1
      · have hsG := fan_read1_ring_s_for_2_aux_siteG_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ k 0
            (Nat.zero_le _) a₂
          (by rw [hSF.t_zero]; exact ha₂0)
        have hξ0 : ContDiffOn ℝ ∞ (fun s ↦ T.pl.Theta 0 s • T.pl.xi 0 s)
            (Icc a₂ (T.pl.t (k + 1))) := by
          have hψC := hψsm.mono (Icc_subset_Icc ha₂0 le_rfl)
          have hfr : ContDiffOn ℝ ∞ (fun s ↦ frameE2 (T.pl.ψ s)) (Icc a₂ (T.pl.t (k + 1))) := by
            unfold frameE2
            exact ((Real.contDiff_sin.comp_contDiffOn hψC).neg.smul contDiffOn_const).add
              ((Real.contDiff_cos.comp_contDiffOn hψC).smul contDiffOn_const)
          have hc : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ T.pl.base.Theta0 * T.pl.base.N0)
              (Icc a₂ (T.pl.t (k + 1))) := contDiffOn_const
          have hprod : ContDiffOn ℝ ∞ (fun s ↦
              (T.pl.base.Theta0 * T.pl.base.N0) • frameE2 (T.pl.ψ s)) (Icc a₂ (T.pl.t (k + 1))) :=
            hc.smul hfr
          refine hprod.congr fun s _ ↦ ?_
          simp only [Tower.TowerData.Theta, Tower.TowerData.xi, Tower.TowerData.N,
              Tower.TowerData.xiN,
              ↓reduceIte, smul_smul]
        exact hsG.sub hξ0
      · exact fan_read1_ring_s_for_2_aux_errG_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ k
            l' h1 hl'k a₂
          ((hSF.t_strictMono.monotone hl'k).trans ha₂k.le) ((hsm l' hl'k).1.mono hsub₂)
            ((hsm l' hl'k).2.2.1.mono hsub₂)
    have hEC : ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s)
        (Icc a' b') := hEC₂.mono hsubJ₂
    have hGi : ∀ i : Fin 2, Kit.Weight.Bdd (8 * |C5'| * |CM| * T.pl.Aflat l')
        (fun i ↦ T.pl.Ufan l k i) a
        (fun s ↦ inner ℝ (e i) (Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s))
          (Icc a' b') := by
      have hrow : ∀ i' ≤ a, ∀ z ∈ Icc a' b',
          ‖iteratedDerivWithin i' (fun s ↦
            Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s) (Ici 0) z‖ ≤
            C5' * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' z * T.pl.Ufan l' k i' := by
        intro i' hi' z hz
        have hX : 0 ≤ T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' z * T.pl.Ufan l' k i' :=
          mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [(hAwin l' hl'k z hz).1, hAl'0.le]))
            ((hU l' k hl'k).pos i').le
        have key : ∀ c : ℝ, c ≤ C5' →
            ‖iteratedDerivWithin i' (fun s ↦
              Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s) (Ici 0) z‖ ≤
              c * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' z * T.pl.Ufan l' k i' →
            ‖iteratedDerivWithin i' (fun s ↦
              Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s) (Ici 0) z‖ ≤
              C5' * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' z * T.pl.Ufan l' k i' := by
          intro c hc h
          have h2 := mul_le_mul_of_nonneg_right hc hX
          refine h.trans (le_of_le_of_eq (le_of_eq_of_le (by ring) h2) (by ring))
        rcases Nat.eq_zero_or_pos l' with h0 | h1
        · subst h0
          exact key C0 ((le_abs_self C0).trans hC0le)
              (h0r i' hi' k hk z ⟨(hJ z hz).2.2.1, (hJ z hz).1.2⟩ (hJ z hz).2.1)
        · exact key C5 ((le_abs_self C5).trans hC5le)
            ((h5 i' hi' k hk l' h1 (by omega) z ⟨(hJ z hz).2.2.1, (hJ z hz).1.2⟩ (hJ z hz).2.1).2)
      exact fan_step_logA_aux_Gi T.pl l l' k a ha₂0 ha₂a hab hbk hAl'0.le (hU l k hl).pos
          (hU l' k hl'k).pos hEC₂ hrow
        (fun z hz ↦ ⟨by linarith [(hAwin l' hl'k z hz).1], (hAwin l' hl'k z hz).2⟩)
        (fun i' ↦ hCM l' l k i' hl'l.le hl) (pow_le_one₀ (hψ l').le (hψle l' hl'k))
    have hθξ : ∀ s ∈ Icc a' b', T.pl.Theta l' s • T.pl.xi l' s =
        -(T.pl.Agrad l' s) • unitVec (T.pl.xiN l' s) := by
      intro s hs
      rcases Nat.eq_zero_or_pos l' with rfl | h1
      · exact fan_step_logA_aux_theta_xi0 T.pl s
      · exact (fan_step_logA_ring_s_cyl_8_aux_theta_xi NStar Cr Cg K hK χ₀ hχ η T hT k
            l' h1 hl'k s
          ⟨(hSF.t_strictMono.monotone hl'k).trans (hJ s hs).1.1.le, (hJ s hs).1.2.le⟩
            (hneJ l' (by omega) s hs)).2
    have h := fan_step_logA_aux_feedTerm T.pl l l' k a hab hW hW0 hM0 (hneJ l (by omega))
        (hneJ l' (by omega))
      (hsmJ l hl).1 (hsmJ l' hl'k).1 (hsmJ l' hl'k).2.2.1 hEC hθξ (hψle l' hl'k) (hψ l').le hS2
      (hτl.mono le_rfl (mul_le_mul_of_nonneg_left (hψmono l' l hl'l.le) hM0) hW) (hτold l' hl'l.le)
      (hArow l' hl'l.le).1 hcosl hsinl hGi
    exact ⟨h.1, h.2.mono le_rfl (le_of_eq (by rw [hCfeed]; ring)) hW⟩
  have hFSC : ContDiffOn ℝ ∞ (fun s ↦ ∑ l' ∈ Finset.range l,
      inner ℝ (perp (unitVec (T.pl.xiN l s))) (Reg.siteG T.pl l' s))
      (Icc a' b') := ContDiffOn.sum fun l' hl' ↦ (hfeed_term l' hl').1
  have hFS : Kit.Weight.Bdd (Cfeed * (2 * T.pl.Aflat (l - 1))) (fun i ↦ T.pl.Ufan l k i) a
      (fun s ↦ ∑ l' ∈ Finset.range l, inner ℝ (perp (unitVec (T.pl.xiN l s))) (Reg.siteG T.pl l' s))
        (Icc a' b') := by
    intro m hm y hy
    have h := fan_kit_aux_sum_gen hab (Finset.range l)
      (fun l' s ↦ inner ℝ (perp (unitVec (T.pl.xiN l s))) (Reg.siteG T.pl l' s)) (fun l' ↦
        Cfeed * T.pl.Aflat l')
      (fun _ i ↦ T.pl.Ufan l k i) (fun l' hl' ↦ (hfeed_term l' hl').1) (fun l' hl' ↦
        (hfeed_term l' hl').2) m hm y hy
    refine h.trans ?_
    have hsumA := fan_step_logA_aux_aflat_sum T.pl (hAf 0 (by omega)).le hArec hρ10 l hl1
    calc ∑ l' ∈ Finset.range l, Cfeed * T.pl.Aflat l' * T.pl.Ufan l k m
        = Cfeed * T.pl.Ufan l k m * ∑ l' ∈ Finset.range l, T.pl.Aflat l' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Cfeed * T.pl.Ufan l k m * (2 * T.pl.Aflat (l - 1)) :=
          mul_le_mul_of_nonneg_left hsumA (mul_nonneg hCfeed0 ((hU l k hl).pos m).le)
      _ = Cfeed * (2 * T.pl.Aflat (l - 1)) * T.pl.Ufan l k m := by ring
  have hΩl := hΩold l le_rfl
  have hΩC := (hsmJ l hl).2.1
  have hinvC : ContDiffOn ℝ ∞ (fun x ↦ (T.pl.Agrad l x)⁻¹) (Icc a' b') :=
    (hsmJ l hl).2.2.1.inv fun y hy ↦ by linarith [(hAwin l hl y hy).1, hAf l (by omega)]
  have hΩinv : Kit.Weight.Bdd (2 ^ a * M * (M * T.pl.sigmaFlat l) * ((T.pl.Aflat l / 2)⁻¹ * R))
      (fun i ↦ T.pl.Ufan l k i) a
      (fun s ↦ T.pl.Omega l s * (T.pl.Agrad l s)⁻¹) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hΩC.of_le (by exact_mod_cast le_top))
      (hinvC.of_le (by exact_mod_cast le_top)) hΩl (hArow l le_rfl).2
  have hfeed :
      Kit.Weight.Bdd (2 ^ a * M *
        (2 ^ a * M * (M * T.pl.sigmaFlat l) * ((T.pl.Aflat l / 2)⁻¹ * R)) *
      (Cfeed * (2 * T.pl.Aflat (l - 1)))) (fun i ↦ T.pl.Ufan l k i) a
      (fun s ↦ T.pl.Omega l s * (T.pl.Agrad l s)⁻¹ *
        ∑ l' ∈ Finset.range l, inner ℝ (perp (unitVec (T.pl.xiN l s)))
          (Reg.siteG T.pl l' s)) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW ((hΩC.mul hinvC).of_le (by exact_mod_cast le_top))
      (hFSC.of_le (by exact_mod_cast le_top)) hΩinv hFS
  have hfeedC : ContDiffOn ℝ ∞ (fun s ↦ T.pl.Omega l s * (T.pl.Agrad l s)⁻¹ *
      ∑ l' ∈ Finset.range l, inner ℝ (perp (unitVec (T.pl.xiN l s))) (Reg.siteG T.pl l' s)) (Icc a'
        b') := (hΩC.mul hinvC).mul hFSC
  have hfeed_size : 2 ^ a * M * (2 ^ a * M * (M * T.pl.sigmaFlat l) * ((T.pl.Aflat l / 2)⁻¹ * R)) *
      (Cfeed * (2 * T.pl.Aflat (l - 1))) ≤ Cfd * T.pl.varpiS l := by
    rw [hCfd]
    exact fan_step_logA_aux_feedSize a hM0 hR0 hCfeed0 hcρ (hAf l (by omega))
        (hAf (l - 1) (by omega)) (hArec l hl1)
      (hρψ l hl1) (hσp l) (hψ l) (hψle l hl) (hϖ l) (hCσ0 l)
  have hfeed' : Kit.Weight.Bdd (Cfd * T.pl.varpiS l) (fun i ↦ T.pl.Ufan l k i) a
      (fun s ↦ T.pl.Omega l s * (T.pl.Agrad l s)⁻¹ *
        ∑ l' ∈ Finset.range l, inner ℝ (perp (unitVec (T.pl.xiN l s)))
          (Reg.siteG T.pl l' s)) (Icc a' b') :=
    hfeed.mono le_rfl hfeed_size hW
  have hcj := hconjR k hk l hl a' b' hka hab hbk l le_rfl
  have hfeedCj : ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l s * (T.pl.Omega l s * (T.pl.Agrad l s)⁻¹ *
      ∑ l' ∈ Finset.range l, inner ℝ (perp (unitVec (T.pl.xiN l s))) (Reg.siteG T.pl l' s))) (Icc a'
        b') := hcj.1.mul hfeedC
  have hfeedj : Kit.Weight.Bdd (Cfc * T.pl.varpiS l) (fun i ↦ T.pl.Ufan l k i) a
      (fun s ↦ T.conjFactor l s * (T.pl.Omega l s * (T.pl.Agrad l s)⁻¹ *
        ∑ l' ∈ Finset.range l, inner ℝ (perp (unitVec (T.pl.xiN l s)))
          (Reg.siteG T.pl l' s))) (Icc a' b') :=
    (Kit.Weight.Bdd.mul hab hW (hcj.1.of_le (by exact_mod_cast le_top))
      (hfeedC.of_le (by exact_mod_cast le_top))
      hcj.2.2.1 hfeed').mono le_rfl (le_of_eq (by rw [hCfc]; ring)) hW
  have hEAl := hEAr k hk l hl a' b' hka hab hbk l hl1 hl
  have hAa' : T.pl.Agrad l a' ≤ 8 * T.pl.Aflat l := (hAwin l hl a' (left_mem_Icc.2 hab.le)).2
  have hGi : ∀ i : Fin 2, Kit.Weight.Bdd (CA * 8 * T.pl.Aflat l * T.pl.psi0 (l + 1) ^ 2)
      (fun i ↦ T.pl.Ufan l k i) a
      (fun s ↦ inner ℝ (e i) (MgradG T l s)) (Icc a' b') := fun i ↦
    (hEAl.2 i).mono le_rfl (le_of_le_of_eq
      (mul_le_mul_of_nonneg_left hAa'
        (mul_nonneg hCA0 (sq_nonneg (T.pl.psi0 (l + 1))))) (by ring)) hW
  have hEAcell := fan_step_logA_ring_s_cyl_8_aux_EAterm T.pl (T.conjFactor l) (MgradG T l) l k a hab
      hW (hneJ l (by omega))
    (hsmJ l hl).1 hcj.1 hcj.2.2.1 (hΩC.mul hinvC) hΩinv hcosl hsinl hEAl.1 hGi
  have hEAfC := hEAcell.1
  have hEAf0 := hEAcell.2
  have hEAf : Kit.Weight.Bdd (CEA * T.pl.varpiS l) (fun i ↦ T.pl.Ufan l k i) a
      (fun s ↦ T.conjFactor l s * (T.pl.Omega l s * (T.pl.Agrad l s)⁻¹ *
        inner ℝ (perp (unitVec (T.pl.xiN l s))) (MgradG T l s))) (Icc a' b') := by
    refine hEAf0.mono le_rfl ?_ hW
    rw [hCEA]
    exact fan_step_logA_ring_s_cyl_8_aux_EAsize a M Mc R S1 CA Cσ (T.pl.sigmaFlat l) (T.pl.Aflat l)
        (T.pl.psi0 (l + 1))
      (T.pl.varpiS l) hM0 hMc0 hR0 hS10 hCA0 (hAf l (by omega)) (hσp l).le (hψ l).le
        (hψle l hl) (hCσ0 l)
  have hFT_C := hfeedCj.add hEAfC
  have hFT := Kit.Weight.Bdd.add hab (hfeedCj.of_le (by exact_mod_cast le_top))
      (hEAfC.of_le (by exact_mod_cast le_top)) hfeedj hEAf
  have hstrain_term : ∀ l' ∈ Finset.range l,
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (unitVec (T.pl.xiN l s))
        ((Reg.siteD T.pl l' s) (unitVec (T.pl.xiN l s)))) (Icc a' b') ∧
      Kit.Weight.Bdd (cE * (M₂ * M₂ * |Cσ| + M₂) * T.pl.varpiS l') (fun i ↦ T.pl.Ufan l k i) a
        (fun s ↦ inner ℝ (unitVec (T.pl.xiN l s)) ((Reg.siteD T.pl l' s) (unitVec (T.pl.xiN l s))))
          (Icc a' b') := by
    intro l' hl'm
    have hl'l : l' < l := Finset.mem_range.1 hl'm
    have hl'k : l' ≤ k := by omega
    have hEJ := hEent k hk l hl a' b' hka hab hbk l' hl'l.le (by omega)
    have hW₂ : Kit.Weight.SubMult M₂ (fun i ↦ T.pl.Ufan l k i) :=
      ⟨hW.pos, fun i j ↦ (hW.mul_le i j).trans (mul_le_mul_of_nonneg_right hMM₂ (hW.pos _).le)⟩
    have hcj := hconjR k hk l hl a' b' hka hab hbk l' hl'l.le
    exact fan_step_logA_aux_strainTerm T.pl (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s)
        (Reg.siteD T.pl l') l l' k a hab hW₂ hW0 hM₂0
      (hψ l') (hψle l' hl'k) (hσp l') (hϖ l') (hCσ0 l') hcE
      (hneJ l (by omega)) (hneJ l' (by omega)) (hsmJ l hl).1 (hsmJ l' hl'k).1 hcj.2.1
        (hsmJ l' hl'k).2.2.2.1
      hEJ.1 (hτl.mono le_rfl (mul_le_mul (hMM₂) (hψmono l' l hl'l.le) (hψ l).le hM₂0) hW)
      ((hτold l' hl'l.le).mono le_rfl (mul_le_mul_of_nonneg_right hMM₂ (hψ l').le) hW)
      (hcj.2.2.2.mono le_rfl (mul_le_mul_of_nonneg_right hMcM₂ (hσp l').le) hW)
      (fun i j ↦ (hEJ.2 i j).mono le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCEM₂ (hψ l').le) (hϖ l').le) hW)
  have hSTC : ContDiffOn ℝ ∞ (fun s ↦ ∑ l' ∈ Finset.range l,
      inner ℝ (unitVec (T.pl.xiN l s))
        ((Reg.siteD T.pl l' s) (unitVec (T.pl.xiN l s)))) (Icc a' b') :=
    ContDiffOn.sum fun l' hl' ↦ (hstrain_term l' hl').1
  have hST : Kit.Weight.Bdd (Cst * T.pl.varpiS l) (fun i ↦ T.pl.Ufan l k i) a
      (fun s ↦ ∑ l' ∈ Finset.range l,
        inner ℝ (unitVec (T.pl.xiN l s)) ((Reg.siteD T.pl l' s) (unitVec (T.pl.xiN l s))))
      (Icc a' b') := by
    intro m hm y hy
    have h := fan_kit_aux_sum_gen hab (Finset.range l)
      (fun l' s ↦ inner ℝ (unitVec (T.pl.xiN l s)) ((Reg.siteD T.pl l' s) (unitVec (T.pl.xiN l s))))
      (fun l' ↦ cE * (M₂ * M₂ * |Cσ| + M₂) * T.pl.varpiS l') (fun _ i ↦ T.pl.Ufan l k i)
      (fun l' hl' ↦ (hstrain_term l' hl').1) (fun l' hl' ↦ (hstrain_term l' hl').2) m hm y hy
    refine h.trans ?_
    have hsumϖ : ∑ l' ∈ Finset.range l, T.pl.varpiS l' ≤ |C10| * T.pl.varpiS l := by
      have hs1 := h10 0 l hl1
      simp only [zero_add, pow_one] at hs1
      calc ∑ l' ∈ Finset.range l, T.pl.varpiS l' ≤ C10 * T.pl.varpiS (l - 1) := hs1
        _ ≤ |C10| * T.pl.varpiS (l - 1) := mul_le_mul_of_nonneg_right (le_abs_self _) (hϖ _).le
        _ ≤ |C10| * T.pl.varpiS l :=
          mul_le_mul_of_nonneg_left (hϖmono (l - 1) l (by omega)) (abs_nonneg _)
    calc ∑ l' ∈ Finset.range l, cE * (M₂ * M₂ * |Cσ| + M₂) * T.pl.varpiS l' * T.pl.Ufan l k m
        = cE * (M₂ * M₂ * |Cσ| + M₂) * T.pl.Ufan l k m * ∑ l' ∈ Finset.range l, T.pl.varpiS l' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ cE * (M₂ * M₂ * |Cσ| + M₂) * T.pl.Ufan l k m * (|C10| * T.pl.varpiS l) :=
          mul_le_mul_of_nonneg_left hsumϖ (mul_nonneg (by positivity) ((hU l k hl).pos m).le)
      _ = Cst * T.pl.varpiS l * T.pl.Ufan l k m := by rw [hCst]; ring
  have hW₂ : Kit.Weight.SubMult M₂ (fun i ↦ T.pl.Ufan l k i) :=
    ⟨hW.pos, fun i j ↦ (hW.mul_le i j).trans (mul_le_mul_of_nonneg_right hMM₂ (hW.pos _).le)⟩
  have hMe := hETr k hk l hl a' b' hka hab hbk l hl1 (by omega) (fun h ↦ absurd h (by omega))
  have hMC : ContDiffOn ℝ ∞ (fun s ↦ Mgrad T l s) (Icc a' b') := hMe.1
  have hMT := fan_step_logA_aux_strainTerm T.pl (fun _ ↦ (0 : ℝ)) (fun s ↦ Mgrad T l s) l l k a
      hab hW₂ hW0 hM₂0
      (hψ l) (hψle l hl) (hσp l) (hϖ l) (hCσ0 l) hcE
      (hneJ l (by omega)) (hneJ l (by omega)) (hsmJ l hl).1 (hsmJ l hl).1 contDiffOn_const hMC
      (by
        have hfun : (fun s ↦ Mgrad T l s - (fun _ : ℝ ↦ (0 : ℝ)) s • Layer.shearCLM (T.pl.xi l s)) =
            fun s ↦ Mgrad T l s := by
          funext s; change Mgrad T l s - (0 : ℝ) • Layer.shearCLM (T.pl.xi l s) = Mgrad T l s
          have h0 : (0 : ℝ) • Layer.shearCLM (T.pl.xi l s) = 0 := ContinuousLinearMap.ext fun v ↦ by
            norm_num
          rw [h0, sub_zero]
        rw [hfun]; exact hMC)
      (hτl.mono le_rfl (mul_le_mul_of_nonneg_right hMM₂ (hψ l).le) hW)
            (hτl.mono le_rfl (mul_le_mul_of_nonneg_right hMM₂ (hψ l).le) hW)
      (fun m _ y _ ↦ by
        rw [iteratedDerivWithin_const]
        simp only [ite_self, abs_zero]
        exact mul_nonneg (mul_nonneg hM₂0 (hσp l).le) ((hW.pos m).le))
      (fun i j ↦ by
        have h := hMe.2 i j
        have h' : Kit.Weight.Bdd (M₂ * T.pl.psi0 (l + 1) * T.pl.varpiS l)
            (fun i ↦ T.pl.Ufan l k i) a
            (fun s ↦ inner ℝ (e i) ((Mgrad T l s) (e j))) (Icc a' b') := by
          refine h.mono le_rfl ?_ hW
          rw [min_eq_left hl]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCTM₂ (hψ l).le) (hϖ l).le
        simpa using h')
  have hA4 : T.pl.Aflat4 l ≠ 0 := by
    have hkf := (fanBridge_kin_facts NStar Cr Cg K hK χ₀ hχ η T hT hcore l (k + 1) hl1 (by omega) _
      ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩).2.2.2.2
    rw [← hkf.2]; exact (lt_of_lt_of_le zero_lt_one hkf.1).ne'
  have hder : ∀ y ∈ Icc a' b', derivWithin (fun x ↦ Real.log (T.pl.Agrad l x)) (Icc a' b') y =
      (T.conjFactor l y * (T.pl.Omega l y * (T.pl.Agrad l y)⁻¹ *
          ∑ l' ∈ Finset.range l, inner ℝ (perp (unitVec (T.pl.xiN l y))) (Reg.siteG T.pl l' y)) +
        T.conjFactor l y * (T.pl.Omega l y * (T.pl.Agrad l y)⁻¹ *
          inner ℝ (perp (unitVec (T.pl.xiN l y))) (MgradG T l y))) -
      (∑ l' ∈ Finset.range l, inner ℝ (unitVec (T.pl.xiN l y))
        ((Reg.siteD T.pl l' y) (unitVec (T.pl.xiN l y))) +
        inner ℝ (unitVec (T.pl.xiN l y)) ((Mgrad T l y) (unitVec (T.pl.xiN l y)))) := by
    intro y hy
    obtain ⟨-, -, -, hR2, hD, -⟩ :=
      fan_ident_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk y (hJ y hy).1 (hJ y hy).2.1
    have hd := (hR2 l hl1 hl).hasDerivWithinAt (s := Icc a' b')
    rw [hd.derivWithin (hUJ y hy)]
    have h0 := hneJ l (by omega) y hy
    have hΘneg : T.pl.Theta l y < 0 := by
      have hΘ :=
        (fan_step_logA_ring_s_cyl_8_aux_theta_xi NStar Cr Cg K hK χ₀ hχ η T hT k l hl1 hl y
        ⟨(hSF.t_strictMono.monotone hl).trans (hJ y hy).1.1.le, (hJ y hy).1.2.le⟩ h0).1
      rcases lt_or_eq_of_le hΘ with h | h
      · exact h
      · exfalso
        have hA := (hAwin l hl y hy).1
        unfold Tower.TowerData.Agrad at hA
        rw [h, abs_zero, zero_mul] at hA
        linarith [hAf l (by omega)]
    have hEAid : T.conjFactor l y * inner ℝ (perp (T.pl.xiN l y)) (MgradG T l y) * T.pl.Omega l y /
          (T.pl.N l * ‖T.pl.xiN l y‖ ^ 2 * T.pl.Theta l y) =
        -(T.conjFactor l y * (T.pl.Omega l y * (T.pl.Agrad l y)⁻¹ *
          inner ℝ (perp (unitVec (T.pl.xiN l y))) (MgradG T l y))) := by
      rw [← fan_step_logA_ring_s_cyl_8_aux_EAid T.pl l y (T.conjFactor l y)
          (MgradG T l y) h0 hΘneg, neg_neg]
    rw [fan_step_logA_aux_feed_eq T.pl l y hA4 h0 hΘneg,
      fan_step_logA_ring_s_cyl_8_aux_Glt_sum NStar Cr Cg K hK χ₀ hχ η T hT k l y
        ⟨(hSF.t_strictMono.monotone (show l - 1 ≤ k by omega)).trans
          (hJ y hy).1.1.le, (hJ y hy).1.2.le⟩,
      hEAid, sub_neg_eq_add,
      add_apply, inner_add_right,
      inner_sum, hD l (by omega), fan_kit_aux_Jdiag, mul_zero, zero_add, div_eq_mul_inv]
  have hcongr : iteratedDerivWithin (a + 1) (fun x ↦ Real.log (T.pl.Agrad l x)) (Icc a' b') x =
      iteratedDerivWithin a (fun y ↦ (T.conjFactor l y * (T.pl.Omega l y * (T.pl.Agrad l y)⁻¹ *
          ∑ l' ∈ Finset.range l, inner ℝ (perp (unitVec (T.pl.xiN l y))) (Reg.siteG T.pl l' y)) +
        T.conjFactor l y * (T.pl.Omega l y * (T.pl.Agrad l y)⁻¹ *
          inner ℝ (perp (unitVec (T.pl.xiN l y))) (MgradG T l y))) -
        (∑ l' ∈ Finset.range l, inner ℝ (unitVec (T.pl.xiN l y))
          ((Reg.siteD T.pl l' y) (unitVec (T.pl.xiN l y))) +
          inner ℝ (unitVec (T.pl.xiN l y)) ((Mgrad T l y) (unitVec (T.pl.xiN l y)))))
            (Icc a' b') x := by
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr (fun y hy ↦ hder y hy) hx]
  rw [hcongr]
  have hSTC' := hSTC.add hMT.1
  have hST' : Kit.Weight.Bdd (Cst * T.pl.varpiS l + CsM * T.pl.varpiS l) (fun i ↦ T.pl.Ufan l k i) a
      (fun y ↦ (∑ l' ∈ Finset.range l,
        inner ℝ (unitVec (T.pl.xiN l y)) ((Reg.siteD T.pl l' y) (unitVec (T.pl.xiN l y)))) +
        inner ℝ (unitVec (T.pl.xiN l y)) ((Mgrad T l y) (unitVec (T.pl.xiN l y)))) (Icc a' b') :=
    Kit.Weight.Bdd.add hab (hSTC.of_le (by exact_mod_cast le_top))
      (hMT.1.of_le (by exact_mod_cast le_top)) hST
      (by rw [hCsM]; exact hMT.2)
  have hfin := fan_step_logA_aux_bddSub hab hFT_C hSTC' hFT hST' a le_rfl x hx
  refine hfin.trans ?_
  have hsh := hshift l l k a le_rfl hl
  have : (Cfc * T.pl.varpiS l + CEA * T.pl.varpiS l + (Cst * T.pl.varpiS l + CsM * T.pl.varpiS l)) *
      T.pl.Ufan l k a =
      (Cfc + CEA + Cst + CsM) * (T.pl.varpiS l * T.pl.Ufan l k a) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hsh (by positivity)

end SolutionConstruction
end Ring
end EulerBlowup
