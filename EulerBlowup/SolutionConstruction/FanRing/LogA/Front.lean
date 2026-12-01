/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStepSlow.Riccati
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.CovectorRates
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness
import EulerBlowup.SolutionConstruction.FanRing.ErrGBase
import EulerBlowup.SolutionConstruction.FanRing.Exceptional.FanKit

public import EulerBlowup.SolutionConstruction.FanRing.LogA.Riccati

/-!
# The front of the child equation on the manoeuvre

The coefficient pipeline of the child equation is built from the site gradients of the older
layers, and it and the linear coefficient of the equation have weighted bounds. These give weighted
bounds on the front of the child equation on the manoeuvre
(`fan_step_slow_ring_s_unq_4_aux_front`), the core of `fan_step_logA_ring`.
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

/-- Where `ξ_k` does not vanish and the tilt `τ_k` is smooth, the unit vector `û` of `ξ_k` and
`û⊥` are smooth. -/
private theorem contDiffOn_unitVec_xiN {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    {s : Set ℝ} (hne : ∀ y ∈ s, T.xiN k y ≠ 0) (hτC : ContDiffOn ℝ ∞ (T.tauTilt k) s) :
    ContDiffOn ℝ ∞ (fun y ↦ unitVec (T.xiN k y)) s ∧
      ContDiffOn ℝ ∞ (fun y ↦ perp (unitVec (T.xiN k y))) s := by
  have h : ContDiffOn ℝ ∞ (fun y ↦
      ((-Real.sin (T.tauTilt k y)) • e 0 + Real.cos (T.tauTilt k y) • e 1 : R2)) s :=
    ((Real.contDiff_sin.comp_contDiffOn hτC).neg.smul contDiffOn_const).add
      ((Real.contDiff_cos.comp_contDiffOn hτC).smul contDiffOn_const)
  have huC : ContDiffOn ℝ ∞ (fun y ↦ unitVec (T.xiN k y)) s :=
    h.congr fun y hy ↦ (fan_frame T k k y (hne y hy) (hne y hy) 0).1
  exact ⟨huC, (Jop.contDiff.comp_contDiffOn huC).congr fun y _ ↦
    (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _).symm⟩

/-- The sum over the older layers of `⟨v, D_l w⟩` is smooth when `v`, `w` and the site
gradients `D_l` are. -/
private theorem contDiffOn_sum_inner_siteD {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    {s : Set ℝ} (hD : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (Reg.siteD T l') s) (v w : ℝ → R2)
    (hv : ContDiffOn ℝ ∞ v s) (hw : ContDiffOn ℝ ∞ w s) :
    ContDiffOn ℝ ∞ (fun y ↦ ∑ l' ∈ Finset.range k, inner ℝ (v y) ((Reg.siteD T l' y) (w y))) s :=
  ContDiffOn.sum fun l' hl' ↦ hv.inner ℝ ((hD l' (Finset.mem_range.1 hl').le).clm_apply hw)

section CoefPipe

variable {κ : ℝ}
    (T : TowerData κ Pr) (k : ℕ)
    (Om : ℕ → ℝ → ℝ)
    (Mk Mk1 : ℝ → (R2 →L[ℝ] R2)) {ms b' : ℝ} (hmb : ms < b') (n : ℕ)
    {M N CM Cσ cE cR cA cF Hc : ℝ} (hM1 : 1 ≤ M) (hcR0 : 0 ≤ cR) (hcA0 : 0 ≤ cA)
    (hcF : cF = (4 * 4 ^ n * M ^ 2 * ((M + 1) ^ 2 * (2 ^ n * M * (M ^ 2 + 1) + 1) ^ n) ^ 2))
    (hHc : ((cA + cF * M) + 2 * (cR + cF * M)) * |CM| + M * |Cσ| + 3 * cF * M ≤ Hc)
    (hψ : 0 < T.psi0 (k + 1)) (hψ1 : T.psi0 (k + 1) ≤ 1) (hϖ : 0 < T.varpiS k)
    (hWk : Kit.Weight.SubMult M (fun i ↦ T.Ufan k k i)) (hWk0 : 1 ≤ T.Ufan k k 0)
    (hWm : Kit.Weight.SubMult M (fun i ↦ T.Ufan (k - 1) k i)) (hWm0 : 1 ≤ T.Ufan (k - 1) k 0)
    (hUmono : ∀ i, T.Ufan (k - 1) k i ≤ |CM| * T.Ufan k k i)
    (hshift : ∀ i, T.varpiS k * T.Ufan k k i ≤ T.Ufan k k (i + 1))
    (hσψ : T.sigmaFlat k * T.psi0 (k + 1) ≤ |Cσ| * T.varpiS k)
    (hBR' : 8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k,
      T.varpiS l' + cF * (M / 3 * T.psi0 (k + 1) * T.varpiS k) ≤ (cR + cF * M) * T.varpiS k)
    (hBA' : T.psi0 (k + 1) * (2 * N ^ 2 * cE * ∑ l' ∈ Finset.range k,
      T.sigmaFlat l' + cF * (M / 3 * T.psi0 (k + 1) * T.varpiS k)) ≤
      (cA + cF * M) * T.varpiS k)
    (hSw0 : 0 ≤ 8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k, T.varpiS l')
    (hSs0 : 0 ≤ 2 * N ^ 2 * cE * ∑ l' ∈ Finset.range k, T.sigmaFlat l')
    (hneJ : ∀ l', l' ≤ k + 1 → ∀ y ∈ Icc ms b', T.xiN l' y ≠ 0)
    (hsmJ' : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.tauTilt l') (Icc ms b') ∧
      ContDiffOn ℝ ∞ (Om l') (Icc ms b') ∧
        ContDiffOn ℝ ∞ (T.Agrad l') (Icc ms b') ∧ ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc ms b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T l' s -
          Om l' s • Layer.shearCLM (T.xi l' s)) (Icc ms b'))
    (hbuu : Kit.Weight.Bdd (8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k, T.varpiS l')
      (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ ∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (unitVec (T.xiN k s)))) (Icc ms b'))
    (hbup : Kit.Weight.Bdd (8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k, T.varpiS l')
      (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ ∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))))
        (Icc ms b'))
    (hbpp : Kit.Weight.Bdd (8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k, T.varpiS l')
      (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ ∑ l' ∈ Finset.range k,
        inner ℝ (perp (unitVec (T.xiN k s))) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))))
        (Icc ms b'))
    (hbpu : Kit.Weight.Bdd (2 * N ^ 2 * cE * ∑ l' ∈ Finset.range k, T.sigmaFlat l')
      (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ ∑ l' ∈ Finset.range k,
        inner ℝ (perp (unitVec (T.xiN k s))) ((Reg.siteD T l' s) (unitVec (T.xiN k s))))
        (Icc ms b'))
    (hΩtk : Kit.Weight.Bdd (M * T.sigmaFlat k) (fun i ↦ T.Ufan k k i) n (Om k) (Icc ms b'))
    (hτk : Kit.Weight.Bdd (M * T.psi0 (k + 1)) (fun i ↦ T.Ufan k k i) n (T.tauTilt k) (Icc ms b'))
    (hτm : Kit.Weight.Bdd M (fun i ↦ T.Ufan (k - 1) k i) n (T.tauTilt k) (Icc ms b'))
    (hElev : ∀ i j : Fin 2, Kit.Weight.Bdd (M / 3 * T.psi0 (k + 1) * T.varpiS k)
      (fun i ↦ T.Ufan k k i) n
      (fun s ↦ inner ℝ (e i) ((Reg.siteD T k s - Om k s • Layer.shearCLM (T.xi k s)) (e j)))
        (Icc ms b'))
    (hMkC : ContDiffOn ℝ ∞ Mk (Icc ms b')) (hMk1C : ContDiffOn ℝ ∞ Mk1 (Icc ms b'))
    (hMke : ∀ i j : Fin 2, Kit.Weight.Bdd (M / 3 * T.psi0 (k + 1) * T.varpiS k)
      (fun i ↦ T.Ufan k k i) n
      (fun s ↦ inner ℝ (e i) ((Mk s) (e j))) (Icc ms b'))
    (hMk1e : ∀ i j : Fin 2, Kit.Weight.Bdd (M / 3 * T.psi0 (k + 1) * T.varpiS k)
      (fun i ↦ T.Ufan k k i) n
      (fun s ↦ inner ℝ (e i) ((Mk1 s) (e j))) (Icc ms b'))
    (hMkem : ∀ i j : Fin 2, Kit.Weight.Bdd (M / 3 * T.psi0 (k + 1) * T.varpiS k)
      (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ inner ℝ (e i) ((Mk s) (e j))) (Icc ms b'))
    (hUeq : (fun i ↦ T.Ufan k k i) = fun i ↦ T.varpiS k ^ i)

include hmb hM1 hcR0 hcA0 hcF hHc hψ hψ1 hϖ hWk hWk0 hWm hWm0 hUmono hshift hσψ hBR' hBA' hSw0 hSs0
    hneJ hsmJ' hbuu hbup hbpp hbpu hΩtk hτk hτm hElev hMkC hMk1C hMke hMk1e hMkem hUeq

/-- Weighted bounds on the coefficient pipeline of the child equation built from the site
gradients. -/
private theorem fan_step_slow_ring_s_unq_4_aux_coefPipe :
    let û : ℝ → R2 := fun t ↦ unitVec (T.xiN k t)
    let E : ℝ → (R2 →L[ℝ] R2) := fun t ↦
      Reg.siteD T k t - Om k t • Layer.shearCLM (T.xi k t) + (Mk1 t - Mk t)
    let bUU : ℝ → ℝ := fun s ↦
      (∑ l' ∈ Finset.range k, inner ℝ (û s) ((Reg.siteD T l' s) (û s)) +
        inner ℝ (û s) ((Mk s) (û s)))
    let bUP : ℝ → ℝ := fun s ↦
      (∑ l' ∈ Finset.range k, inner ℝ (û s) ((Reg.siteD T l' s) (perp (û s))) +
        inner ℝ (û s) ((Mk s) (perp (û s))))
    let bPP : ℝ → ℝ := fun s ↦
      (∑ l' ∈ Finset.range k, inner ℝ (perp (û s)) ((Reg.siteD T l' s) (perp (û s))) +
        inner ℝ (perp (û s)) ((Mk s) (perp (û s))))
    let bPU : ℝ → ℝ := fun s ↦
      (∑ l' ∈ Finset.range k, inner ℝ (perp (û s)) ((Reg.siteD T l' s) (û s)) +
        inner ℝ (perp (û s)) ((Mk s) (û s)))
    let α : ℝ → ℝ := fun t ↦ bUU t + inner ℝ (û t) (E t (û t))
    let β : ℝ → ℝ := fun t ↦ bPU t + Om k t + inner ℝ (perp (û t)) (E t (û t)) + bUP t
    let γ : ℝ → ℝ := fun t ↦ inner ℝ (û t) (E t (perp (û t)))
    let δ : ℝ → ℝ := fun t ↦ bPP t + inner ℝ (perp (û t)) (E t (perp (û t)))
    (ContDiffOn ℝ ∞ (fun t ↦ T.psi0 (k + 1) * β t) (Icc ms b') ∧
      ContDiffOn ℝ ∞ (fun t ↦ -(α t - δ t)) (Icc ms b') ∧
      ContDiffOn ℝ ∞ (fun t ↦ -(γ t / T.psi0 (k + 1))) (Icc ms b') ∧ ContDiffOn ℝ ∞ γ (Icc ms b') ∧
      ContDiffOn ℝ ∞ δ (Icc ms b')) ∧
    Kit.Weight.Bdd Hc (fun i ↦ T.varpiS k ^ (i + 1)) n (fun t ↦ T.psi0 (k + 1) * β t) (Icc ms b') ∧
    Kit.Weight.Bdd Hc (fun i ↦ T.varpiS k ^ (i + 1)) n (fun t ↦ -(α t - δ t)) (Icc ms b') ∧
    Kit.Weight.Bdd Hc (fun i ↦ T.varpiS k ^ (i + 1)) n (fun t ↦ -(γ t / T.psi0 (k + 1)))
      (Icc ms b') ∧
    Kit.Weight.Bdd Hc (fun i ↦ T.varpiS k ^ (i + 1)) n (fun t ↦ γ t / T.psi0 (k + 1)) (Icc ms b') ∧
    Kit.Weight.Bdd Hc (fun i ↦ T.varpiS k ^ (i + 1)) n δ (Icc ms b') := by
  dsimp only
  subst hcF
  have hM0 : 0 ≤ M := by linarith
  have hcF0 : 0 ≤ (4 * 4 ^ n * M ^ 2 * ((M + 1) ^ 2 * (2 ^ n * M * (M ^ 2 + 1) + 1) ^ n) ^ 2) := by
    positivity
  have htop0 : ((n : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast; exact le_top
  have hentC : ∀ (X : ℝ → (R2 →L[ℝ] R2)), ContDiffOn ℝ ∞ X (Icc ms b') →
      ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i) (X s (e j))) (Icc ms b') :=
    fun X hX i j ↦ contDiffOn_const.inner ℝ (hX.clm_apply contDiffOn_const)
  have hEC0 := (hsmJ' k le_rfl).2.2.2.2
  have hEC' : ContDiffOn ℝ ∞ (fun s ↦
      Reg.siteD T k s - Om k s • Layer.shearCLM (T.xi k s) + (Mk1 s - Mk s)) (Icc ms b') :=
    hEC0.add (hMk1C.sub hMkC)
  have hElev' : ∀ i j : Fin 2,
      Kit.Weight.Bdd (M * T.psi0 (k + 1) * T.varpiS k) (fun i ↦ T.Ufan k k i) n
        (fun s ↦
          inner ℝ (e i) ((Reg.siteD T k s -
            Om k s • Layer.shearCLM (T.xi k s) + (Mk1 s - Mk s)) (e j))) (Icc ms b') := by
    intro i j
    have h1 := Kit.Weight.Bdd.add hmb ((hentC _ hMk1C i j).of_le htop0)
        ((hentC _ hMkC i j).neg.of_le htop0) (hMk1e i j)
      (fan_step_slow_aux_bdd_neg (hMke i j))
    have h2 := Kit.Weight.Bdd.add hmb ((hentC _ hEC0 i j).of_le htop0)
      (((hentC _ hMk1C i j).add (hentC _ hMkC i j).neg).of_le htop0) (hElev i j) h1
    refine (fan_step_slow_aux_bdd_congr h2 fun x _ ↦ ?_).mono le_rfl (le_of_eq (by ring)) hWk
    simp only [add_apply, sub_apply, inner_add_right, inner_sub_right]
    ring
  have hframe : ∀ s ∈ Icc ms b', unitVec (T.xiN k s) = (-Real.sin (T.tauTilt k s)) • e 0 +
      Real.cos (T.tauTilt k s) • e 1 :=
    fun s hs ↦ (fan_frame T k k s (hneJ k (by omega) s hs) (hneJ k (by omega) s hs) 0).1
  have hframeP : ∀ s ∈ Icc ms b', perp (unitVec (T.xiN k s)) =
      (-Real.cos (T.tauTilt k s)) • e 0 + (-Real.sin (T.tauTilt k s)) • e 1 := by
    intro s hs; rw [hframe s hs]; exact (fan_step_slow_aux_pq_frame 0 (T.tauTilt k s)).2.2
  have hτCk : ContDiffOn ℝ ∞ (T.tauTilt k) (Icc ms b') := (hsmJ' k le_rfl).1
  obtain ⟨huC, hpC⟩ := contDiffOn_unitVec_xiN T k (hneJ k (by omega)) hτCk
  have hsumC := contDiffOn_sum_inner_siteD T k fun l' hl' ↦ (hsmJ' l' hl').2.2.2.1
  obtain ⟨bm_uu, bm_up, bm_pu, bm_pp⟩ := fan_step_slow_aux_frameE (E := Mk) hmb hWm hWm0 hM0 hτCk
    (hentC _ hMkC) hτm hMkem
  have congW :=
    fun {F : ℝ} {f g : ℝ → ℝ} (hF : Kit.Weight.Bdd F (fun i ↦ T.Ufan (k - 1) k i) n f (Icc ms b'))
      (hfg : ∀ x ∈ Icc ms b', f x = g x) ↦ fan_step_slow_aux_bdd_congr hF hfg
  have addW :=
    fun {F G : ℝ} {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc ms b'))
        (hg : ContDiffOn ℝ ∞ g (Icc ms b'))
      (hF : Kit.Weight.Bdd F (fun i ↦ T.Ufan (k - 1) k i) n f (Icc ms b'))
      (hG : Kit.Weight.Bdd G (fun i ↦ T.Ufan (k - 1) k i) n g (Icc ms b')) ↦
      Kit.Weight.Bdd.add hmb (hf.of_le htop0) (hg.of_le htop0) hF hG
  have hco := fan_step_slow_aux_coef_perturbed T k (Om k) Mk Mk1 hmb n hM1
    (abs_nonneg CM) (abs_nonneg Cσ) (add_nonneg hcR0 (mul_nonneg hcF0 hM0))
      (add_nonneg hcA0 (mul_nonneg hcF0 hM0))
    (add_nonneg hSw0 (mul_nonneg hcF0 (mul_nonneg (mul_nonneg (by linarith) hψ.le) hϖ.le)))
    (add_nonneg hSs0 (mul_nonneg hcF0 (mul_nonneg (mul_nonneg (by linarith) hψ.le) hϖ.le)))
    hψ hψ1 hϖ hWk hWk0 hUmono hshift hBR' hBA' hσψ (hneJ k (by omega)) (hsmJ' k le_rfl).1
      (hsmJ' k le_rfl).2.1
    (fun l' hl' ↦ (hsmJ' l' hl').2.2.2.1) hEC' hMkC
    (addW (hsumC _ _ huC huC) (huC.inner ℝ (hMkC.clm_apply huC)) hbuu
      (congW bm_uu fun x hx ↦ by rw [hframe x hx]))
    (addW (hsumC _ _ huC hpC) (huC.inner ℝ (hMkC.clm_apply hpC)) hbup
      (congW bm_up fun x hx ↦ by rw [hframeP x hx, hframe x hx]))
    (addW (hsumC _ _ hpC hpC) (hpC.inner ℝ (hMkC.clm_apply hpC)) hbpp
      (congW bm_pp fun x hx ↦ by rw [hframeP x hx]))
    (addW (hsumC _ _ hpC huC) (hpC.inner ℝ (hMkC.clm_apply huC)) hbpu
      (congW bm_pu fun x hx ↦ by rw [hframeP x hx, hframe x hx])) hΩtk hτk hElev'
  dsimp only at hco
  obtain ⟨⟨hfC, hgC, hhC, hγC, hδC⟩, hf', hg', hh', hγr', hδr'⟩ := hco
  have hU' : ∀ i, T.Ufan k k i = T.varpiS k ^ i := fun i ↦ congrFun hUeq i
  have hmonoU : ∀ {F G : ℝ} {f : ℝ → ℝ},
      Kit.Weight.Bdd F (fun i ↦ T.Ufan k k (i + 1)) n f (Icc ms b') → F ≤ G →
      Kit.Weight.Bdd G (fun i ↦ T.varpiS k ^ (i + 1)) n f (Icc ms b') :=
    fun hF hle i hi x hx ↦ (hF i hi x hx).trans
      (by dsimp only; rw [hU']; exact mul_le_mul_of_nonneg_right hle (pow_pos hϖ (i + 1)).le)
  exact ⟨⟨hfC, hgC, hhC, hγC, hδC⟩, hmonoU hf' hHc, hmonoU hg' hHc, hmonoU hh' hHc,
      hmonoU hγr' hHc, hmonoU hδr' hHc⟩

/-- Weighted bounds on the linear coefficient of the child equation. -/
private theorem fan_step_slow_ring_s_unq_4_aux_coefLin :
    let û : ℝ → R2 := fun t ↦ unitVec (T.xiN k t)
    let D : ℝ → (R2 →L[ℝ] R2) := fun t ↦ Mk1 t - Mk t
    let α : ℝ → ℝ := fun t ↦ inner ℝ (û t) ((Mk t) (û t)) + inner ℝ (û t) ((D t) (û t))
    let β : ℝ → ℝ := fun t ↦ inner ℝ (perp (û t)) ((Mk t) (û t)) +
      inner ℝ (perp (û t)) ((D t) (û t)) + inner ℝ (û t) ((Mk t) (perp (û t)))
    let γ : ℝ → ℝ := fun t ↦ inner ℝ (û t) ((D t) (perp (û t)))
    let δ : ℝ → ℝ := fun t ↦
      inner ℝ (perp (û t)) ((Mk t) (perp (û t))) + inner ℝ (perp (û t)) ((D t) (perp (û t)))
    (ContDiffOn ℝ ∞ (fun t ↦ T.psi0 (k + 1) * β t) (Icc ms b') ∧
      ContDiffOn ℝ ∞ (fun t ↦ -(α t - δ t)) (Icc ms b') ∧
      ContDiffOn ℝ ∞ (fun t ↦ -(γ t / T.psi0 (k + 1))) (Icc ms b') ∧
      ContDiffOn ℝ ∞ (fun t ↦ γ t / T.psi0 (k + 1)) (Icc ms b') ∧ ContDiffOn ℝ ∞ δ (Icc ms b')) ∧
    Kit.Weight.Bdd (Hc + Hc) (fun i ↦ T.varpiS k ^ (i + 1)) n (fun t ↦ T.psi0 (k + 1) * β t)
      (Icc ms b') ∧
    Kit.Weight.Bdd (Hc + Hc) (fun i ↦ T.varpiS k ^ (i + 1)) n (fun t ↦ -(α t - δ t)) (Icc ms b') ∧
    Kit.Weight.Bdd (Hc + Hc) (fun i ↦ T.varpiS k ^ (i + 1)) n (fun t ↦ -(γ t / T.psi0 (k + 1)))
      (Icc ms b') ∧
    Kit.Weight.Bdd (Hc + Hc) (fun i ↦ T.varpiS k ^ (i + 1)) n (fun t ↦ γ t / T.psi0 (k + 1))
      (Icc ms b') ∧
    Kit.Weight.Bdd (Hc + Hc) (fun i ↦ T.varpiS k ^ (i + 1)) n δ (Icc ms b') := by
  dsimp only
  have htop0 : ((n : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast; exact le_top
  obtain ⟨⟨h1C, h2C, h3C, h4C, h5C⟩, h1, h2, h3, h4, h5⟩ :=
    fan_step_slow_ring_s_unq_4_aux_coefPipe T k Om Mk Mk1 hmb n hM1 hcR0 hcA0 hcF hHc hψ hψ1 hϖ hWk
        hWk0 hWm hWm0 hUmono hshift hσψ hBR' hBA' hSw0 hSs0 hneJ hsmJ' hbuu hbup hbpp hbpu hΩtk hτk
        hτm hElev hMkC hMk1C hMke hMk1e hMkem hUeq
  have h0C : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (0 : R2 →L[ℝ] R2)) (Icc ms b') := contDiffOn_const
  have hF0 : 0 ≤ M / 3 * T.psi0 (k + 1) * T.varpiS k :=
    mul_nonneg (mul_nonneg (by linarith) hψ.le) hϖ.le
  have hz : ∀ {K : ℝ} {W : ℕ → ℝ} (_ : Kit.Weight.SubMult K W) (_ : 1 ≤ W 0) (i j : Fin 2),
      Kit.Weight.Bdd (M / 3 * T.psi0 (k + 1) * T.varpiS k) W n (fun s ↦
        inner ℝ (e i) (((fun _ : ℝ ↦ (0 : R2 →L[ℝ] R2)) s) (e j))) (Icc ms b') := by
    intro K W hW hW0 i j
    have h :=
      (BoussinesqBlowup.SolutionConstruction.fan_step_slow_aux_rho_const hW hW0 (0 : ℝ) n
        (Icc ms b')).mono le_rfl
        ((abs_zero (α := ℝ)).trans_le hF0) hW
    exact fan_step_slow_aux_bdd_congr h fun x _ ↦ by simp
  obtain ⟨⟨h1C0, h2C0, h3C0, h4C0, h5C0⟩, h10, h20, h30, h40, h50⟩ :=
    fan_step_slow_ring_s_unq_4_aux_coefPipe T k Om (fun _ ↦ 0) (fun _ ↦ 0) hmb n hM1 hcR0 hcA0 hcF
        hHc hψ hψ1 hϖ hWk hWk0 hWm hWm0 hUmono hshift hσψ hBR' hBA' hSw0 hSs0 hneJ hsmJ' hbuu hbup
        hbpp hbpu hΩtk hτk hτm hElev h0C h0C (hz hWk hWk0) (hz hWk hWk0) (hz hWm hWm0) hUeq
  have sub :=
    fun {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc ms b')) (hg : ContDiffOn ℝ ∞ g (Icc ms b'))
      (hF : Kit.Weight.Bdd Hc (fun i ↦ T.varpiS k ^ (i + 1)) n f (Icc ms b'))
      (hG : Kit.Weight.Bdd Hc (fun i ↦ T.varpiS k ^ (i + 1)) n g (Icc ms b')) ↦
      Kit.Weight.Bdd.add hmb (hf.of_le htop0) (hg.neg.of_le htop0) hF (fan_step_slow_aux_bdd_neg hG)
  have cg :=
    fun {F : ℝ} {f g : ℝ → ℝ} (hF : Kit.Weight.Bdd F (fun i ↦ T.varpiS k ^ (i + 1)) n f (Icc ms b'))
        (hfg : ∀ x ∈ Icc ms b', f x = g x) ↦
      fan_step_slow_aux_bdd_congr hF hfg
  refine ⟨⟨(h1C.sub h1C0).congr ?_, (h2C.sub h2C0).congr ?_, (h3C.sub h3C0).congr ?_,
      ((h4C.div_const (T.psi0 (k + 1))).sub (h4C0.div_const (T.psi0 (k + 1)))).congr ?_,
      (h5C.sub h5C0).congr ?_⟩,
    cg (sub h1C h1C0 h1 h10) ?_, cg (sub h2C h2C0 h2 h20) ?_, cg (sub h3C h3C0 h3 h30) ?_,
      cg (sub (h4C.div_const (T.psi0 (k + 1))) (h4C0.div_const (T.psi0 (k + 1))) h4 h40) ?_,
      cg (sub h5C h5C0 h5 h50) ?_⟩
  all_goals
    intro x _
    simp only [add_apply, sub_apply, zero_apply, smul_apply,
      inner_add_right, inner_sub_right, inner_zero_right, sub_zero]
    ring

end CoefPipe

set_option maxHeartbeats 1000000 in
-- 355438 heartbeats: 42 `omega`, 19 `linarith`, 13 `positivity`; 666-line proof, 86-line statement
/-- Core of `fan_step_logA_ring`: weighted bounds on the front of the child equation on the
manoeuvre. -/
theorem fan_step_slow_ring_s_unq_4_aux_front (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (a : ℕ) (hfan : FanBoundsR T a)
    (hconj : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun i ↦ T.pl.Ufan lam k i) (a + 1) (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b'))
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i)
    (hshear' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.Omega l) (Ici 0) t'| ≤ C * T.pl.sigmaFlat l * T.pl.Ufan l k i)
    (hlogA' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (fun x ↦ Real.log (T.pl.Agrad l x)) (Ici 0) t'| ≤ C * T.pl.Ufan l k i)
    (herr' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k →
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
            C * T.pl.psi0 (l' + 1) ^ 3 * T.pl.varpiS l' * T.pl.Ufan l' k i)
    (hEpl' : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
            b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam → l' ≤ k → (l' = k → T.pl.manStart (k + 1) ≤ a') →
        ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s)) (Icc a' b') ∧
        ∀ i j : Fin 2, Kit.Weight.Bdd (C * T.pl.psi0 (l' + 1) * T.pl.varpiS l')
            (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦
            inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
              Layer.shearCLM (T.pl.xi l' s)) (e j))) (Icc a' b'))
    (hstrue' : ∃ C : ℝ, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin (a + 1) (T.pl.Strue k) (Ici 0) t'| ≤ C)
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
    (hKap : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
          b' < T.pl.t (k + 1) →
      ∀ l, 1 ≤ l → l ≤ lam →
        ContDiffOn ℝ ∞ (fun u ↦ kappaEff T l u - κc) (Icc a' b') ∧
        Kit.Weight.Bdd C (fun m ↦ T.pl.Ufan lam k m) (a + 1)
          (fun u ↦ kappaEff T l u - κc) (Icc a' b')) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ b', T.pl.manStart (k + 1) < b' → b' < T.pl.t (k + 1) →
      ContDiffOn ℝ ∞ (fun s ↦ Mgrad T k s) (Icc (T.pl.manStart (k + 1)) b') ∧
      ContDiffOn ℝ ∞ (fun s ↦ Mgrad T (k + 1) s) (Icc (T.pl.manStart (k + 1)) b') ∧
      (∀ i j : Fin 2, Kit.Weight.Bdd (C * T.pl.psi0 (k + 1) * T.pl.varpiS k)
          (fun i ↦ T.pl.Ufan k k i) (a + 1)
        (fun s ↦ inner ℝ (e i) ((Mgrad T k s) (e j))) (Icc (T.pl.manStart (k + 1)) b')) ∧
      (∀ i j : Fin 2, Kit.Weight.Bdd (C * T.pl.psi0 (k + 1) * T.pl.varpiS k)
          (fun i ↦ T.pl.Ufan k k i) (a + 1)
        (fun s ↦ inner ℝ (e i) ((Mgrad T (k + 1) s) (e j))) (Icc (T.pl.manStart (k + 1)) b')) ∧
      (∀ i j : Fin 2, Kit.Weight.Bdd (C * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun i ↦
          T.pl.Ufan (k - 1) k i) (a + 1)
        (fun s ↦ inner ℝ (e i) ((Mgrad T k s) (e j))) (Icc (T.pl.manStart (k + 1)) b')) := by
  have hcur := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨hψmono, hϖmono, hpos, ⟨Cσ, hσ⟩, _, ⟨_, _⟩, hcur_eq, _, hshift, ⟨C10, h10⟩, -, -⟩ :=
    id hcur
  obtain ⟨M', hM1', hread'⟩ :=
    fan_read1_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ a hfan hcur hconj htilt' hshear' hlogA' herr'
  obtain ⟨CM, hCM⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_mono
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hκ := hT.kpos
  obtain ⟨-, hArec, hρ10, -⟩ := fan_rho_psi_ring NStar Cr Cg T hT
  have hψ : ∀ m, 0 < T.pl.psi0 (m + 1) := fun m ↦ (hpos m).1
  have hϖ : ∀ m, 0 < T.pl.varpiS m := fun m ↦ (hpos m).2.1
  have hσp : ∀ m, 0 < T.pl.sigmaFlat m := fun m ↦ (hpos m).2.2
  have hAflat_pos : ∀ m, 0 < T.pl.Aflat m :=
    fun m ↦ fan_step_slow_ring_s_unq_4_aux_Apos NStar Cr Cg K hK χ₀ hχ η T hT hΘ m
  obtain ⟨CE, _, hEpl⟩ := hEpl'
  obtain ⟨Mc, _, hconjR⟩ := hconj
  obtain ⟨CLη, _, hETLR⟩ := id hETL
  obtain ⟨CGη, _, hETGR⟩ := hETG
  obtain ⟨CK, _, hKapR⟩ := hKap
  obtain ⟨M, hM'M, hEM, hMcM, hLM, hGM⟩ : ∃ M : ℝ, M' ≤ M ∧ CE ≤ M / 3 ∧ Mc ≤ M ∧ CLη ≤ M / 3 ∧
      CGη ≤ M / 3 := by
    refine ⟨3 * (M' + |CE| + |Mc| + |CLη| + |CGη|), ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [abs_nonneg CE, abs_nonneg Mc, abs_nonneg CLη, abs_nonneg CGη, le_abs_self CE,
        le_abs_self Mc, le_abs_self CLη, le_abs_self CGη]
  have hM1 : 1 ≤ M := hM1'.trans hM'M
  have hM3 : M / 3 ≤ M := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hread := fan_step_slow_ring_s_unq_4_aux_readMono T a hM'M hψ hϖ hσp hAflat_pos hread'
  obtain ⟨N, hN1, hMN, hCσN, hC10N⟩ : ∃ N : ℝ, 1 ≤ N ∧ M ≤ N ∧ |Cσ| ≤ N ∧ |C10| ≤ N := by
    refine ⟨M + |Cσ| + |C10| + 1, ?_, ?_, ?_, ?_⟩ <;> linarith [abs_nonneg Cσ, abs_nonneg C10]
  have hN0 : 0 ≤ N := by linarith
  set n := a + 1
  obtain ⟨cE, hcE⟩ : ∃ cE : ℝ, cE =
      16 * 4 ^ n * M ^ 2 * ((2 * (2 * N) + 1) ^ 4 *
        ((2 ^ n * M * (4 * (2 * N) ^ 2 + 1) + 1) ^ n) ^ 2) :=
    ⟨_, rfl⟩
  have hcE0 : 0 ≤ cE := by rw [hcE]; positivity
  obtain ⟨cR, hcR⟩ : ∃ cR : ℝ, cR = 8 * N ^ 6 * cE := ⟨_, rfl⟩
  obtain ⟨cA, hcA⟩ : ∃ cA : ℝ, cA = 4 * N ^ 3 * cE := ⟨_, rfl⟩
  have hcR0 : 0 ≤ cR := by rw [hcR]; positivity
  have hcA0 : 0 ≤ cA := by rw [hcA]; positivity
  set cF : ℝ := 4 * 4 ^ n * M ^ 2 * ((M + 1) ^ 2 * (2 ^ n * M * (M ^ 2 + 1) + 1) ^ n) ^ 2 with hcF
  set Hc : ℝ := ((cA + cF * M) + 2 * (cR + cF * M)) * |CM| + M * |Cσ| + 3 * cF * M + cF * M with hHc
  have hcF0 : 0 ≤ cF := by positivity
  have hHc0 : 0 ≤ Hc := by positivity
  obtain ⟨KP, KC, hP3cR⟩ :=
    fan_step_slow_ring_s_unq_4_aux_p3c_package NStar Cr Cg K hK χ₀ hχ η T hT a hfan
  obtain ⟨Ξ1, hΞ1⟩ := SolutionConstruction.Xi_bound NStar T.pl hT.toCore 1
  obtain ⟨w0, hw0def⟩ : ∃ w0 : ℝ, w0 = min 1 (T.pl.varpiS 0) := ⟨_, rfl⟩
  have hw0pos : 0 < w0 := by rw [hw0def]; exact lt_min one_pos (hϖ 0)
  have hw01 : w0 ≤ 1 := by rw [hw0def]; exact min_le_left _ _
  obtain ⟨Lw, hLwdef⟩ : ∃ Lw : ℝ, Lw = (w0 ^ (n + 1))⁻¹ := ⟨_, rfl⟩
  have hLw0 : 0 < Lw := by rw [hLwdef]; exact inv_pos.2 (pow_pos hw0pos _)
  obtain ⟨ASDL, hASDL0, hSDLabsR⟩ := fan_step_slow_ring_s_unq_4_aux_SDL_abs NStar Cr Cg K hK
    χ₀ hχ η T hT hΘ hcore a hfan htilt' hstrue' hETL
  obtain ⟨Qf, hQf⟩ : ∃ Qf : ℕ → ℝ → ℝ, ∀ m F, Qf m F =
      (Hc + Hc + ASDL * Lw) + (2 ^ m * M * F * (Hc + Hc + ASDL * Lw) +
        2 ^ m * M * (2 ^ m * M * F * F) * (Hc + Hc + ASDL * Lw)) := ⟨_, fun _ _ ↦ rfl⟩
  choose KD _ hKD using fun (m : ℕ) (F : ℝ) ↦
    fan_step_slow_ring_s_unq_4_aux_denom_rows M (cF * (M / 3) * Ξ1)
      (2 ^ m * M * (KC m F * Ξ1) * Qf m F) m
  obtain ⟨RC, RC', h7RC, hJ1⟩ :=
    fan_step_slow_ring_s_unq_4_aux_Gfront_C_rows M 7 (Hc + Hc + ASDL * Lw) (cF * (M / 3) * Ξ1)
    (by norm_num) (fun m F ↦ KP m F * Ξ1) KD n
  obtain ⟨Rg, _, _⟩ := fan_weight_inv M (cF * (M / 3) * Ξ1 + 1) (1 / 2) (by norm_num) n
  choose Ξf hΞf using SolutionConstruction.Xi_bound NStar T.pl hT.toCore
  obtain ⟨Ξs, hΞsdef⟩ : ∃ Ξs : ℝ, Ξs = ∑ j ∈ Finset.range (n + 3), Ξf j := ⟨_, rfl⟩
  have hΞf0 : ∀ j, 0 ≤ Ξf j :=
    fun j ↦ le_trans (mul_nonneg (hψ 0).le (pow_nonneg (hϖ 0).le j)) (hΞf j 0)
  have hΞle : ∀ j, j ≤ n + 2 → Ξf j ≤ Ξs := fun j hj ↦ by
    rw [hΞsdef]; exact Finset.single_le_sum (fun i _ ↦ hΞf0 i) (Finset.mem_range.2 (by omega))
  have hΞs0 : 0 ≤ Ξs := (hΞf0 0).trans (hΞle 0 (by omega))
  obtain ⟨Rg1, hRg10, hRg1⟩ := fan_weight_inv 1 (cF * (M / 3) * Ξs + 1) (1 / 2) (by norm_num) n
  obtain ⟨Lfl, hLfldef⟩ : ∃ Lfl : ℝ, Lfl = (w0 ^ n)⁻¹ := ⟨_, rfl⟩
  have hLfl0 : 0 < Lfl := by rw [hLfldef]; exact inv_pos.2 (pow_pos hw0pos _)
  have hRC0 : 0 ≤ RC := le_trans (by norm_num) h7RC
  obtain ⟨Pψ, hPψdef⟩ : ∃ Pψ : ℝ, Pψ =
      2 ^ n * 1 * (ASDL + |KP n RC| * Ξs + 2 ^ n * 1 * (2 ^ n * M * |KC n RC| * RC * Ξs) * 1) *
      Rg1 := ⟨_, rfl⟩
  have hPψ0 : 0 ≤ Pψ := by rw [hPψdef]; positivity
  obtain ⟨Cfr, hCfrdef⟩ : ∃ Cfr : ℝ, Cfr = M / 3 + 2 ^ n * Lfl * Pψ * (M / 3) := ⟨_, rfl⟩
  have hCfr0 : 0 ≤ Cfr := by rw [hCfrdef]; positivity
  have hW1sub : Kit.Weight.SubMult 1 (fun _ : ℕ ↦ (1 : ℝ)) :=
    ⟨fun _ ↦ one_pos, fun _ _ ↦ by norm_num⟩
  have hW10 : (1 : ℝ) ≤ (fun _ : ℕ ↦ (1 : ℝ)) 0 := le_rfl
  refine ⟨Cfr, hCfr0, fun k hk b' hmb hbt ↦ ?_⟩
  set ms := T.pl.manStart (k + 1)
  obtain ⟨hc, hrun⟩ := hT.run k hk
  have hkm : T.pl.t k < ms := hrun.tD_gt.1
  have hk1 : 1 ≤ k + 1 := by omega
  have hψle : ∀ m, m ≤ k → T.pl.psi0 (m + 1) ≤ 1 := fun m _ ↦
    (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT m).trans (by norm_num)
  have hUeq : (fun i ↦ T.pl.Ufan k k i) = fun i ↦ T.pl.varpiS k ^ i := by
    funext i
    have h := hcur_eq k k i le_rfl
    rw [Finset.Icc_self, Finset.sum_singleton] at h
    exact mul_left_cancel₀ (hψ k).ne' h
  obtain ⟨hneJ, hsmJ, hWk, hWk0, hτoldk, -, _, _, -, -, _⟩ := hread k hk k le_rfl ms b' hkm hmb hbt
  have hcjk := hconjR k hk k le_rfl ms b' hkm hmb hbt
  have hcjm := hconjR k hk (k - 1) (by omega) ms b' hkm hmb hbt
  have hLtk := hETLR k hk k le_rfl ms b' hkm hmb hbt
  have hLtm := hETLR k hk (k - 1) (by omega) ms b' hkm hmb hbt
  have hGtk := hETGR k hk k le_rfl ms b' hkm hmb hbt
  have hGtm := hETGR k hk (k - 1) (by omega) ms b' hkm hmb hbt
  have hMLkC : ContDiffOn ℝ ∞ (fun s ↦ MgradLayers T k s) (Icc ms b') :=
    (hLtk k hk (by omega) (fun h ↦ absurd h (by omega))).1
  have hMLk1C : ContDiffOn ℝ ∞ (fun s ↦ MgradLayers T (k + 1) s) (Icc ms b') :=
    (hLtk (k + 1) (by omega) le_rfl (fun _ ↦ le_rfl)).1
  have hGkC : ContDiffOn ℝ ∞ (fun s ↦ steerG η T k s) (Icc ms b') :=
    (hGtk k hk (by omega) (fun h ↦ absurd h (by omega))).1
  have hGk1C : ContDiffOn ℝ ∞ (fun s ↦ steerG η T (k + 1) s) (Icc ms b') :=
    (hGtk (k + 1) (by omega) le_rfl (fun _ ↦ le_rfl)).1
  have hG0k : ∀ s ∈ Icc ms b', ∀ i j : Fin 2, |inner ℝ (e i) ((steerG η T k s) (e j))| ≤ 1e-12 :=
    (hGtk k hk (by omega) (fun h ↦ absurd h (by omega))).2.1
  have hG0k1 : ∀ s ∈ Icc ms b', ∀ i j : Fin 2,
      |inner ℝ (e i) ((steerG η T (k + 1) s) (e j))| ≤ 1e-12 :=
    (hGtk (k + 1) (by omega) le_rfl (fun _ ↦ le_rfl)).2.1
  have hmink : min k k = k := Nat.min_self k
  have hmink1 : min (k + 1) k = k := Nat.min_eq_right (Nat.le_succ k)
  have hψϖL : CLη * T.pl.psi0 (k + 1) * T.pl.varpiS k ≤ M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLM (hψ k).le) (hϖ k).le
  have hψϖG : CGη * T.pl.psi0 (k + 1) * T.pl.varpiS k ≤ M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGM (hψ k).le) (hϖ k).le
  have hMLke : ∀ i j : Fin 2,
      Kit.Weight.Bdd (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun i ↦ T.pl.Ufan k k i) n
      (fun s ↦ inner ℝ (e i) ((MgradLayers T k s) (e j))) (Icc ms b') := fun i j ↦
    ((hLtk k hk (by omega) (fun h ↦ absurd h (by omega))).2 i j).mono le_rfl
      (by rw [hmink]; exact hψϖL) hWk
  have hMLk1e : ∀ i j : Fin 2,
      Kit.Weight.Bdd (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun i ↦ T.pl.Ufan k k i) n
      (fun s ↦ inner ℝ (e i) ((MgradLayers T (k + 1) s) (e j))) (Icc ms b') := fun i j ↦
    ((hLtk (k + 1) (by omega) le_rfl (fun _ ↦ le_rfl)).2 i j).mono le_rfl
      (by rw [hmink1]; exact hψϖL) hWk
  have hGke : ∀ i j : Fin 2,
      Kit.Weight.Bdd (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun i ↦ T.pl.Ufan k k i) n
      (fun s ↦ inner ℝ (e i) ((steerG η T k s) (e j))) (Icc ms b') := fun i j ↦
    ((hGtk k hk (by omega) (fun h ↦ absurd h (by omega))).2.2 i j).mono le_rfl
      (by rw [hmink]; exact hψϖG) hWk
  have hGk1e : ∀ i j : Fin 2,
      Kit.Weight.Bdd (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun i ↦ T.pl.Ufan k k i) n
      (fun s ↦ inner ℝ (e i) ((steerG η T (k + 1) s) (e j))) (Icc ms b') := fun i j ↦
    ((hGtk (k + 1) (by omega) le_rfl (fun _ ↦ le_rfl)).2.2 i j).mono le_rfl
      (by rw [hmink1]; exact hψϖG) hWk
  have hsmJ' : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.pl.tauTilt l') (Icc ms b') ∧
      ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc ms b') ∧
      ContDiffOn ℝ ∞ (T.pl.Agrad l') (Icc ms b') ∧ ContDiffOn ℝ ∞ (Reg.siteD T.pl l') (Icc ms b') ∧
      ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
        Layer.shearCLM (T.pl.xi l' s)) (Icc ms b') := fun l' hl' ↦
    ⟨(hsmJ l' hl').1, (hcjk l' hl').2.1, (hsmJ l' hl').2.2.1, (hsmJ l' hl').2.2.2.1,
      (hEpl k hk k le_rfl ms b' hkm hmb hbt l' hl' hl' (fun _ ↦ le_rfl)).1⟩
  obtain ⟨-, -, hWm, hWm0, hτoldm, hτyoungm, _, _, -, -, -⟩ :=
    hread k hk (k - 1) (by omega) ms b' hkm hmb hbt
  have hMLkem : ∀ i j : Fin 2, Kit.Weight.Bdd (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun i ↦
      T.pl.Ufan (k - 1) k i) n
      (fun s ↦ inner ℝ (e i) ((MgradLayers T k s) (e j))) (Icc ms b') := fun i j ↦
    ((hLtm k hk (by omega) (fun h ↦ absurd h (by omega))).2 i j).mono le_rfl
      (by rw [hmink]; exact hψϖL) hWm
  have hGkem : ∀ i j : Fin 2, Kit.Weight.Bdd (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun i ↦
      T.pl.Ufan (k - 1) k i) n
      (fun s ↦ inner ℝ (e i) ((steerG η T k s) (e j))) (Icc ms b') := fun i j ↦
    ((hGtm k hk (by omega) (fun h ↦ absurd h (by omega))).2.2 i j).mono le_rfl
      (by rw [hmink]; exact hψϖG) hWm
  have hEold : ∀ l', l' ≤ k - 1 → l' < k → ∀ i j : Fin 2,
      Kit.Weight.Bdd (M * T.pl.psi0 (l' + 1) * T.pl.varpiS l') (fun i ↦ T.pl.Ufan (k - 1) k i) n
        (fun s ↦
          inner ℝ (e i) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s)) (e j))) (Icc ms b') :=
    fun l' hl' hl'k i j ↦
      ((hEpl k hk (k - 1) (by omega) ms b' hkm hmb hbt l' hl' (by omega)
        (fun h ↦ absurd h (by omega))).2 i j).mono
      le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hEM.trans hM3) (hψ l').le) (hϖ l').le) hWm
  have hElev : ∀ i j : Fin 2,
      Kit.Weight.Bdd (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun i ↦ T.pl.Ufan k k i) n
        (fun s ↦
          inner ℝ (e i) ((Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
            Layer.shearCLM (T.pl.xi k s)) (e j))) (Icc ms b') :=
    fun i j ↦ ((hEpl k hk k le_rfl ms b' hkm hmb hbt k le_rfl le_rfl (fun _ ↦ le_rfl)).2 i j).mono
      le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEM (hψ k).le) (hϖ k).le) hWk
  have hΩtm : ∀ l', l' ≤ k - 1 →
      Kit.Weight.Bdd (M * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan (k - 1) k i) n
      (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc ms b') := fun l' hl' ↦
    ((hcjm l' hl').2.2.2).mono le_rfl (mul_le_mul_of_nonneg_right hMcM (hσp l').le) hWm
  have hΩtk : Kit.Weight.Bdd (M * T.pl.sigmaFlat k) (fun i ↦ T.pl.Ufan k k i) n
      (fun s ↦ T.conjFactor k s * T.pl.Omega k s) (Icc ms b') :=
    ((hcjk k le_rfl).2.2.2).mono le_rfl (mul_le_mul_of_nonneg_right hMcM (hσp k).le) hWk
  obtain ⟨hbup, hbuu, hbpp, hbpu⟩ :=
    fan_step_slow_aux_Bsum T.pl k (fun l' s ↦ T.conjFactor l' s * T.pl.Omega l' s) hk hmb n hM0 hN1
        hMN hcE hψ hϖ hσp hψle hψmono
    (fun l ↦ (hσ l).1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCσN) (hϖ l).le))
    (fun l ↦
      (hσ l).2.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCσN)
        (mul_nonneg (hσp l).le (hψ l).le)))
    hWm hWm0 hneJ hsmJ' hτoldm (hτyoungm k (by omega) le_rfl) hΩtm hEold
  have hτCk : ContDiffOn ℝ ∞ (T.pl.tauTilt k) (Icc ms b') := (hsmJ' k le_rfl).1
  obtain ⟨huC, hpC⟩ := contDiffOn_unitVec_xiN T.pl k (hneJ k (by omega)) hτCk
  have hτm : Kit.Weight.Bdd M (fun i ↦ T.pl.Ufan (k - 1) k i) n (T.pl.tauTilt k) (Icc ms b') :=
    fun m hm x hx ↦
    ((hτyoungm k (by omega) le_rfl) m hm x hx).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hM0 (hψle (k - 1) (by omega))) ((hWm.pos m).le))
  have hsumϖ : ∑ l' ∈ Finset.range k, T.pl.varpiS l' ≤ N * T.pl.varpiS k := by
    have hs1 := h10 0 k hk
    simp only [zero_add, pow_one] at hs1
    exact hs1.trans ((mul_le_mul_of_nonneg_right ((le_abs_self _).trans hC10N) (hϖ _).le).trans
      (mul_le_mul_of_nonneg_left (hϖmono (k - 1) k (by omega)) hN0))
  have hSR := (hT.state k hk).1
  have hA0 : 0 ≤ T.pl.Aflat 0 := (hSR.Aflat_pos 0 (Nat.zero_le _)).le
  have hσmono : T.pl.sigmaFlat (k - 1) ≤ T.pl.sigmaFlat k := by
    unfold TowerData.sigmaFlat
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hκ.le)
    rw [hArec k hk]
    exact le_mul_of_one_le_left (hSR.Aflat_pos (k - 1) (by omega)).le
      (le_trans (by norm_num) (hρ10 k hk))
  have hsumσ : ∑ l' ∈ Finset.range k, T.pl.sigmaFlat l' ≤ 2 * T.pl.sigmaFlat k :=
    (fan_step_slow_aux_sigma_sum T.pl hκ hA0 hArec hρ10 k hk).trans (by linarith [hσmono])
  have hBR : 8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k, T.pl.varpiS l' ≤ cR * T.pl.varpiS k := by
    rw [hcR]
    exact (mul_le_mul_of_nonneg_left hsumϖ (by positivity)).trans_eq (by ring)
  have hBA : T.pl.psi0 (k + 1) * (2 * N ^ 2 * cE * ∑ l' ∈ Finset.range k, T.pl.sigmaFlat l') ≤
      cA * T.pl.varpiS k := by
    rw [hcA]
    have h1 : T.pl.sigmaFlat k * T.pl.psi0 (k + 1) ≤ N * T.pl.varpiS k :=
      (hσ k).1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCσN) (hϖ k).le)
    linarith [mul_le_mul_of_nonneg_left hsumσ
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * N ^ 2 * cE) (hψ k).le),
      mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * N ^ 2 * cE)]
  have hσψ : T.pl.sigmaFlat k * T.pl.psi0 (k + 1) ≤ |Cσ| * T.pl.varpiS k :=
    (hσ k).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hϖ k).le)
  have hUmono : ∀ i, T.pl.Ufan (k - 1) k i ≤ |CM| * T.pl.Ufan k k i := fun i ↦
    (hCM (k - 1) k k i (by omega) le_rfl).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (hWk.pos i).le)
  have hSw0 : 0 ≤ 8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k, T.pl.varpiS l' :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ (hϖ l).le)
  have hSs0 : 0 ≤ 2 * N ^ 2 * cE * ∑ l' ∈ Finset.range k, T.pl.sigmaFlat l' :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ (hσp l).le)
  have heM : cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) ≤ cF * M * T.pl.varpiS k := by
    have h1 : M / 3 * T.pl.psi0 (k + 1) ≤ M := by
      have := mul_le_of_le_one_right (by linarith : 0 ≤ M / 3) (hψle k le_rfl); linarith
    rw [mul_assoc cF M]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (hϖ k).le) hcF0
  have hBR' : 8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k,
      T.pl.varpiS l' + cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) ≤
      (cR + cF * M) * T.pl.varpiS k := by linarith
  have hBA' : T.pl.psi0 (k + 1) * (2 * N ^ 2 * cE * ∑ l' ∈ Finset.range k, T.pl.sigmaFlat l' +
      cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k)) ≤
      (cA + cF * M) * T.pl.varpiS k := by
    have h2 := (mul_le_of_le_one_left (mul_nonneg hcF0 (mul_nonneg (mul_nonneg (by linarith)
      (hψ k).le) (hϖ k).le)) (hψle k le_rfl)).trans heM
    linarith
  have hH'c : ((cA + cF * M) + 2 * (cR + cF * M)) * |CM| + M * |Cσ| + 3 * cF * M ≤ Hc := by
    rw [hHc]; linarith [mul_nonneg hcF0 hM0]
  have hLpipe := fan_step_slow_ring_s_unq_4_aux_coefPipe T.pl k (fun l s ↦
      T.conjFactor l s * T.pl.Omega l s)
    (fun s ↦ MgradLayers T k s) (fun s ↦ MgradLayers T (k + 1) s) hmb n hM1 hcR0 hcA0 hcF hH'c
      (hψ k) (hψle k le_rfl) (hϖ k)
    hWk hWk0 hWm hWm0 hUmono (fun i ↦ hshift k k k i le_rfl le_rfl) hσψ hBR' hBA' hSw0 hSs0 hneJ
      hsmJ' hbuu hbup hbpp hbpu hΩtk
    (hτoldk k le_rfl) hτm hElev hMLkC hMLk1C hMLke hMLk1e hMLkem hUeq
  dsimp only at hLpipe
  obtain ⟨⟨hf0C, hg0C, hh0C, -, -⟩, hf0r, hg0r, hh0r, -, -⟩ := hLpipe
  have hGpipe := fan_step_slow_ring_s_unq_4_aux_coefLin T.pl k (fun l s ↦
      T.conjFactor l s * T.pl.Omega l s)
    (fun s ↦ steerG η T k s) (fun s ↦ steerG η T (k + 1) s) hmb n hM1 hcR0 hcA0 hcF hH'c (hψ k)
      (hψle k le_rfl) (hϖ k)
    hWk hWk0 hWm hWm0 hUmono (fun i ↦ hshift k k k i le_rfl le_rfl) hσψ hBR' hBA' hSw0 hSs0 hneJ
      hsmJ' hbuu hbup hbpp hbpu hΩtk
    (hτoldk k le_rfl) hτm hElev hGkC hGk1C hGke hGk1e hGkem hUeq
  dsimp only at hGpipe
  obtain ⟨⟨hfqC, hgqC, hhqC, -, -⟩, hfqr, hgqr, hhqr, -, -⟩ := hGpipe
  have hWϖ : Kit.Weight.SubMult M (fun i ↦ T.pl.varpiS k ^ i) := hUeq ▸ hWk
  have hϖ0 : 1 ≤ T.pl.varpiS k ^ 0 := by rw [pow_zero]
  have hτMϖ : Kit.Weight.Bdd M (fun i ↦ T.pl.varpiS k ^ i) n (T.pl.tauTilt k) (Icc ms b') := by
    have h := hτoldk k le_rfl
    rw [hUeq] at h
    exact h.mono le_rfl (mul_le_of_le_one_right hM0 (hψle k le_rfl)) hWϖ
  have hGkeϖ : ∀ i j : Fin 2,
      Kit.Weight.Bdd (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun i ↦ T.pl.varpiS k ^ i) n
      (fun s ↦ inner ℝ (e i) ((steerG η T k s) (e j))) (Icc ms b') := by rw [← hUeq]; exact hGke
  have hgk := fan_step_slow_ring_s_unq_4_aux_Gk η T k n hmb hWϖ hM0 (hneJ k (by omega)) hτCk
      hτMϖ hGkC hG0k hGkeϖ
  obtain ⟨hgkC, hgk0, hgkr⟩ := hgk
  obtain ⟨ψref, hψref0, href, hexc, hidD⟩ :=
    fan_step_slow_ring_s_unq_4_aux_psiDot_man NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hPk⟩ := hP3cR k hk b' hmb hbt ψref hψref0 href hexc
  have hψ100 : T.pl.psi0 (k + 1) ≤ 1 / 100 := fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT k
  have hΞ1k : T.pl.psi0 (k + 1) * T.pl.varpiS k ≤ Ξ1 := by have h := hΞ1 k; rwa [pow_one] at h
  have hric := fan_step_slow_ring_s_unq_4_aux_riccati_split NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k
      hk ms b' hkm hbt le_rfl
  have hC7 : ∀ t ∈ Icc ms b', |T.pl.childC k t| ≤ 7 := fun t ht ↦ (hric t ht).2.1
  have hCsm : ContDiffOn ℝ ∞ (T.pl.childC k) (Icc ms b') :=
    (fan_step_slow_ring_s_unq_4_aux_pq_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk
      ms b' hkm hbt le_rfl).2.2.1
  have hw0ϖ : w0 ≤ T.pl.varpiS k := by
    rw [hw0def]; exact (min_le_right _ _).trans (hϖmono 0 k (Nat.zero_le _))
  have hϖpow : ∀ i, 0 < T.pl.varpiS k ^ i := fun i ↦ pow_pos (hϖ k) i
  have hΞs1 : ∀ i ≤ n, T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (i + 1) ≤ Ξs :=
    fun i hi ↦ (hΞf (i + 1) k).trans (hΞle (i + 1) (by omega))
  have hfloor : ∀ i ≤ n + 1, 1 ≤ Lw * T.pl.varpiS k ^ i := fun i hi ↦ by
    rw [hLwdef, le_inv_mul_iff₀ (pow_pos hw0pos _), mul_one]
    exact (pow_le_pow_of_le_one hw0pos.le hw01 hi).trans (pow_le_pow_left₀ hw0pos.le hw0ϖ i)
  have habsW : ∀ {A : ℝ} {f : ℝ → ℝ} {m : ℕ} {J : Set ℝ}, m ≤ n + 1 → 0 ≤ A →
      (∀ i ≤ m, ∀ x ∈ J, |iteratedDerivWithin i f J x| ≤ A) →
      Kit.Weight.Bdd (A * Lw) (fun i ↦ T.pl.varpiS k ^ i) m f J := fun hm hA h i hi x hx ↦
    (h i hi x hx).trans ((le_mul_of_one_le_right hA (hfloor i (hi.trans hm))).trans_eq
      (mul_assoc _ _ _).symm)
  have hΞabs : ∀ {F : ℝ} {f : ℝ → ℝ} {m : ℕ} {J : Set ℝ}, 0 ≤ F →
      Kit.Weight.Bdd (F * T.pl.psi0 (k + 1)) (fun i ↦ T.pl.varpiS k ^ (i + 1)) m f J →
      Kit.Weight.Bdd (F * Ξ1) (fun i ↦ T.pl.varpiS k ^ i) m f J := by
    intro F f m J hF h i hi x hx
    refine (h i hi x hx).trans ?_
    calc F * T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (i + 1) = F * (T.pl.psi0 (k + 1) * T.pl.varpiS k) *
          T.pl.varpiS k ^ i := by ring
      _ ≤ F * Ξ1 * T.pl.varpiS k ^ i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΞ1k hF) (hϖpow i).le
  have hmonoR : ∀ {F G : ℝ} {f : ℝ → ℝ} {m : ℕ} {J : Set ℝ},
      Kit.Weight.Bdd F (fun i ↦ T.pl.varpiS k ^ (i + 1)) m f J → F ≤ G →
      Kit.Weight.Bdd G (fun i ↦ T.pl.varpiS k ^ (i + 1)) m f J :=
    fun hF hle i hi x hx ↦ (hF i hi x hx).trans (mul_le_mul_of_nonneg_right hle (hϖpow (i + 1)).le)
  have hmonoA : ∀ {F G : ℝ} {f : ℝ → ℝ} {m : ℕ} {J : Set ℝ},
      Kit.Weight.Bdd F (fun i ↦ T.pl.varpiS k ^ i) m f J → F ≤ G →
      Kit.Weight.Bdd G (fun i ↦ T.pl.varpiS k ^ i) m f J :=
    fun hF hle i hi x hx ↦ (hF i hi x hx).trans (mul_le_mul_of_nonneg_right hle (hϖpow i).le)
  have hAL0 : 0 ≤ ASDL * Lw := mul_nonneg hASDL0 hLw0.le
  have hHH : Hc ≤ Hc + Hc + ASDL * Lw := by linarith only [hHc0, hAL0]
  have hHH' : Hc + Hc ≤ Hc + Hc + ASDL * Lw := by linarith only [hAL0]
  obtain ⟨SDL, hSDLdef⟩ : ∃ SDL : ℝ → ℝ, ∀ t, SDL t =
      (∑ l' ∈ Finset.range k, inner ℝ (unitVec (T.pl.xiN k t))
        ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
      inner ℝ (unitVec (T.pl.xiN k t)) ((MgradLayers T k t) (perp (unitVec (T.pl.xiN k t)))) :=
        ⟨_, fun _ ↦ rfl⟩
  have hSDLfun : SDL = fun t ↦
      (∑ l' ∈ Finset.range k, inner ℝ (unitVec (T.pl.xiN k t))
        ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
      inner ℝ (unitVec (T.pl.xiN k t)) ((MgradLayers T k t) (perp (unitVec (T.pl.xiN k t)))) :=
        funext hSDLdef
  have hSDLC' : ContDiffOn ℝ ∞ SDL (Icc ms b') := by
    rw [hSDLfun]
    exact (contDiffOn_sum_inner_siteD T.pl k (fun l' hl' ↦ (hsmJ' l' hl').2.2.2.1) _ _ huC
      hpC).add (huC.inner ℝ (hMLkC.clm_apply hpC))
  have hSDLbdd : Kit.Weight.Bdd (Hc + Hc + ASDL * Lw) (fun i ↦ T.pl.varpiS k ^ i) n SDL
      (Icc ms b') := by
    have h := habsW (f := SDL) (m := n) (J := Icc ms b') (Nat.le_succ n) hASDL0 (fun i hi x hx ↦ by
      rw [hSDLfun]; exact hSDLabsR k hk b' hmb hbt i hi x hx)
    exact hmonoA h (by linarith only [hHc0, hAL0])
  obtain ⟨gk, hgkdef⟩ : ∃ gk : ℝ → ℝ, gk = fun s ↦
      -inner ℝ (unitVec (T.pl.xiN k s)) ((steerG η T k s) (perp (unitVec (T.pl.xiN k s)))) :=
    ⟨_, rfl⟩
  have hgkCf : ContDiffOn ℝ ∞ gk (Icc ms b') := by rw [hgkdef]; exact hgkC
  have hgk8 : ∀ x ∈ Icc ms b', |gk x| ≤ 1 / 8 := fun x hx ↦ by
    rw [hgkdef]; exact (hgk0 x hx).trans (by norm_num)
  have hgk8' : ∀ x ∈ Icc ms b', |gk x| ≤ 1 / 2 := fun x hx ↦ (hgk8 x hx).trans (by norm_num)
  have hgkB : Kit.Weight.Bdd (cF * (M / 3) * Ξ1) (fun i ↦ T.pl.varpiS k ^ i) n gk (Icc ms b') := by
    rw [hgkdef]
    intro i hi x hx
    refine (hgkr i hi x hx).trans ?_
    have hcFψ : 0 ≤ cF * (M / 3) := by positivity
    calc cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) * T.pl.varpiS k ^ i
        = cF * (M / 3) * (T.pl.psi0 (k + 1) * T.pl.varpiS k) * T.pl.varpiS k ^ i := by
          rw [hcF]; ring
      _ ≤ cF * (M / 3) * Ξ1 * T.pl.varpiS k ^ i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΞ1k hcFψ) (hϖpow i).le
  have hsk_gk : ∀ t, sk η T k t = gk t := fun t ↦ by rw [hgkdef]; rfl
  obtain ⟨fq, hfqdef⟩ : ∃ fq : ℝ → ℝ, fq =
      (fun t ↦ T.pl.psi0 (k + 1) *
        (inner ℝ (perp (unitVec (T.pl.xiN k t))) ((steerG η T k t) (unitVec (T.pl.xiN k t))) +
          inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((steerG η T (k + 1) t - steerG η T k t) (unitVec (T.pl.xiN k t))) +
          inner ℝ (unitVec (T.pl.xiN k t)) ((steerG η T k t) (perp (unitVec (T.pl.xiN k t)))))) :=
    ⟨_, rfl⟩
  obtain ⟨gq, hgqdef⟩ : ∃ gq : ℝ → ℝ, gq =
      (fun t ↦
        -((inner ℝ (unitVec (T.pl.xiN k t)) ((steerG η T k t) (unitVec (T.pl.xiN k t))) +
          inner ℝ (unitVec (T.pl.xiN k t))
          ((steerG η T (k + 1) t - steerG η T k t) (unitVec (T.pl.xiN k t)))) -
      (inner ℝ (perp (unitVec (T.pl.xiN k t))) ((steerG η T k t) (perp (unitVec (T.pl.xiN k t)))) +
        inner ℝ (perp (unitVec (T.pl.xiN k t)))
        ((steerG η T (k + 1) t - steerG η T k t) (perp (unitVec (T.pl.xiN k t))))))) := ⟨_, rfl⟩
  obtain ⟨hq, hhqdef⟩ : ∃ hq : ℝ → ℝ, hq =
      (fun t ↦
        -(inner ℝ (unitVec (T.pl.xiN k t))
          ((steerG η T (k + 1) t - steerG η T k t) (perp (unitVec (T.pl.xiN k t)))) /
          T.pl.psi0 (k + 1))) := ⟨_, rfl⟩
  have hfqCn : ContDiffOn ℝ ∞ fq (Icc ms b') := by rw [hfqdef]; exact hfqC
  have hgqCn : ContDiffOn ℝ ∞ gq (Icc ms b') := by rw [hgqdef]; exact hgqC
  have hhqCn : ContDiffOn ℝ ∞ hq (Icc ms b') := by rw [hhqdef]; exact hhqC
  have hfqB : Kit.Weight.Bdd (Hc + Hc + ASDL * Lw) (fun i ↦ T.pl.varpiS k ^ (i + 1)) n fq
      (Icc ms b') := by rw [hfqdef]; exact hmonoR hfqr hHH'
  have hgqB : Kit.Weight.Bdd (Hc + Hc + ASDL * Lw) (fun i ↦ T.pl.varpiS k ^ (i + 1)) n gq
      (Icc ms b') := by rw [hgqdef]; exact hmonoR hgqr hHH'
  have hhqB : Kit.Weight.Bdd (Hc + Hc + ASDL * Lw) (fun i ↦ T.pl.varpiS k ^ (i + 1)) n hq
      (Icc ms b') := by rw [hhqdef]; exact hmonoR hhqr hHH'
  obtain ⟨QG, hQGdef⟩ : ∃ QG : ℝ → ℝ, QG = fun t ↦
      fq t + gq t * T.pl.childC k t + hq t * T.pl.childC k t ^ 2 := ⟨_, rfl⟩
  have hQGC : ContDiffOn ℝ ∞ QG (Icc ms b') := by
    rw [hQGdef]; exact (hfqCn.add (hgqCn.mul hCsm)).add (hhqCn.mul (hCsm.pow 2))
  have hQG8 : ∀ x ∈ Icc ms b', ∀ P : ℝ, |P| ≤ 100 * T.pl.psi0 (k + 1) → |P * QG x| ≤ 1 / 8 := by
    intro x hx P hP
    have hu : ‖unitVec (T.pl.xiN k x)‖ ≤ 1 :=
      (Tower.frame2D_facts_aux_unit_norm _ (hneJ k (by omega) x hx)).le
    have h := fan_step_slow_ring_s_unq_4_aux_hden0 (steerG η T k x) (steerG η T (k + 1) x)
        (unitVec (T.pl.xiN k x)) hu
      (T.pl.childC k x) (T.pl.psi0 (k + 1)) P (hG0k x hx) (hG0k1 x hx) (hC7 x hx) (hψ k) hψ100 hP
    rw [abs_mul, mul_comm]
    refine (congrArg (fun y ↦ |y| * |P|) ?_).trans_le h
    simp only [hQGdef, hfqdef, hgqdef, hhqdef]; ring
  have hT1T : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have ht00 : T.pl.t 0 = 0 := (hT.state (k + 1) (by omega)).1.t_zero
  have htk0 : 0 ≤ T.pl.t k := by
    rw [← ht00]
    exact (hT.state (k + 1) (by omega)).1.t_mono.monotoneOn (by simp) (by simp) (Nat.zero_le _)
  have hms0 : 0 < ms := lt_of_le_of_lt htk0 hkm
  have hψsm : ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t (k + 1))) :=
    fanBridge_bg_coeff_smooth_s_cyl_8_aux_psi_smooth NStar Cr Cg K hK χ₀ hχ η T hT _ hT1T
  obtain ⟨dψ, hdψdef⟩ : ∃ dψ : ℝ → ℝ, dψ = fun u ↦ derivWithin T.pl.ψ (Ici 0) u := ⟨_, rfl⟩
  have hdψeq : ∀ u ∈ Icc ms b', dψ u = deriv T.pl.ψ u := fun u hu ↦ by
    rw [hdψdef]; exact derivWithin_of_mem_nhds (Ici_mem_nhds (hms0.trans_le hu.1))
  have hdψeq' : ∀ u ∈ Icc ms b', derivWithin T.pl.ψ (Icc 0 (T.pl.t (k + 1))) u =
      dψ u := fun u hu ↦ by
    rw [hdψeq u hu]
    exact derivWithin_of_mem_nhds (Icc_mem_nhds (hms0.trans_le hu.1) (lt_of_le_of_lt hu.2 hbt))
  have hdψC : ContDiffOn ℝ ∞ dψ (Icc ms b') := by
    have h : ContDiffOn ℝ ∞ (derivWithin T.pl.ψ (Icc 0 (T.pl.t (k + 1)))) (Icc ms b') :=
      (hψsm.derivWithin (uniqueDiffOn_Icc (htk0.trans_lt (hkm.trans (hmb.trans hbt))))
        (by norm_cast)).mono
        (Icc_subset_Icc hms0.le hbt.le)
    exact h.congr fun u hu ↦ (hdψeq' u hu).symm
  have hxch := fan_step_slow_ring_s_unq_4_aux_xc_half NStar Cr Cg K hK χ₀ hχ η T hT hΘ k
  have hsplit : ∀ l, l = k ∨ l = k + 1 → ∀ u ∈ Icc ms b', Mgrad T l u = MgradLayers T l u +
      dψ u • steerG η T l u := by
    intro l _ u hu
    have huI : u ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) := ⟨hkm.trans_le hu.1, lt_of_le_of_lt hu.2 hbt⟩
    have huT : u < T.pl.Tstar := huI.2.trans hT1T
    rw [hdψdef]
    change MgradLayers T l u + Msteer T l u = _
    rw [Msteer_eq_ring NStar Cr Cg K hK χ₀ hχ η T hT l u (hms0.trans_le hu.1) huT (hxch u huI huT)]
  have hflpow : ∀ j m i : ℕ, i ≤ n → i ≤ m → T.pl.varpiS j ^ (m - i) ≤ Lfl * T.pl.varpiS j ^ m := by
    intro j m i hin him
    have hw0j : w0 ≤ T.pl.varpiS j := by
      rw [hw0def]; exact (min_le_right _ _).trans (hϖmono 0 j (Nat.zero_le _))
    have hpj : ∀ q : ℕ, 0 < T.pl.varpiS j ^ q := fun q ↦ pow_pos (hϖ j) q
    rw [hLfldef, le_inv_mul_iff₀ (pow_pos hw0pos _)]
    calc w0 ^ n * T.pl.varpiS j ^ (m - i) ≤ w0 ^ i * T.pl.varpiS j ^ (m - i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hw0pos.le hw01 hin) (hpj _).le
      _ ≤ T.pl.varpiS j ^ i * T.pl.varpiS j ^ (m - i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0pos.le hw0j i) (hpj _).le
      _ = T.pl.varpiS j ^ m := by rw [← pow_add, Nat.add_sub_cancel' him]
  have hWflU : ∀ lam, ∀ m ≤ n, ∀ i ≤ m, T.pl.Ufan lam k (m - i) ≤ Lfl * T.pl.Ufan lam k m := by
    intro lam m hm i hi
    unfold TowerData.Ufan
    rw [← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (hψ lam).le
    calc T.pl.psi0 (j + 1) * T.pl.varpiS j ^ (m - i) ≤
          T.pl.psi0 (j + 1) * (Lfl * T.pl.varpiS j ^ m) :=
          mul_le_mul_of_nonneg_left (hflpow j m i (hi.trans hm) hi) (hψ j).le
      _ = Lfl * (T.pl.psi0 (j + 1) * T.pl.varpiS j ^ m) := by ring
  have hPiece : ∀ a₁ b₁ : ℝ, ms ≤ a₁ → a₁ < b₁ → b₁ ≤ b' →
      (b₁ ≤ c₁ ∨ (c₁ ≤ a₁ ∧ b₁ ≤ c₂) ∨ c₂ ≤ a₁) →
      Kit.Weight.Bdd RC (fun i ↦ T.pl.varpiS k ^ i) (n + 1) (T.pl.childC k) (Icc a₁ b₁) ∧
      Kit.Weight.Bdd Pψ (fun _ : ℕ ↦ (1 : ℝ)) n dψ (Icc a₁ b₁) := by
    intro a₁ b₁ ha₁ hab₁ hb₁ hpc
    have hsub : Icc a₁ b₁ ⊆ Icc ms b' := Icc_subset_Icc ha₁ hb₁
    obtain ⟨Ps, PC, hPsC, hPCC, hpeC, hPC0, hPsr, hPCr⟩ := hPk a₁ b₁ ha₁ hab₁ hb₁ hpc
    have rA :=
      fun {F' : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc ms b')) (h : Kit.Weight.Bdd F'
          (fun i ↦ T.pl.varpiS k ^ i) n f (Icc ms b')) ↦
      fan_step_slow_ring_s_unq_4_aux_GBdd_restrict hab₁ ha₁ hb₁ hf h
    have rR :=
      fun {F' : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc ms b')) (h : Kit.Weight.Bdd F' (fun i ↦
          T.pl.varpiS k ^ (i + 1)) n f (Icc ms b')) ↦
      fan_step_slow_ring_s_unq_4_aux_GBdd_restrict hab₁ ha₁ hb₁ hf h
    have hC₁ : ContDiffOn ℝ ∞ (T.pl.childC k) (Icc a₁ b₁) := hCsm.mono hsub
    have hQG₁ : ContDiffOn ℝ ∞ QG (Icc a₁ b₁) := hQGC.mono hsub
    have hgk₁ : ContDiffOn ℝ ∞ gk (Icc a₁ b₁) := hgkCf.mono hsub
    have hgkB₁ := rA hgkCf hgkB
    have hKC0 : ∀ m ≤ n, ∀ F, 7 ≤ F →
        Kit.Weight.Bdd F (fun i ↦ T.pl.varpiS k ^ i) m (T.pl.childC k) (Icc a₁ b₁) →
        0 ≤ KC m F := fun m hm F hF hB ↦ nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans (hPCr m hm F hF hB 0 (Nat.zero_le _) a₁ ⟨le_rfl, hab₁.le⟩))
      (hϖpow 0)) (hψ k)
    have hKP0 : ∀ m ≤ n, ∀ F, 7 ≤ F →
        Kit.Weight.Bdd F (fun i ↦ T.pl.varpiS k ^ i) m (T.pl.childC k) (Icc a₁ b₁) →
        0 ≤ KP m F := fun m hm F hF hB ↦ nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans (hPsr m hm F hF hB 0 (Nat.zero_le _) a₁ ⟨le_rfl, hab₁.le⟩))
      (hϖpow (0 + 1))) (hψ k)
    have hDen : ∀ m ≤ n, ∀ F, 7 ≤ F →
        Kit.Weight.Bdd F (fun i ↦ T.pl.varpiS k ^ i) m (T.pl.childC k) (Icc a₁ b₁) →
        ContDiffOn ℝ ∞ (fun x ↦ (1 + gk x) - PC x * QG x) (Icc a₁ b₁) ∧
        (∀ x ∈ Icc a₁ b₁, (1 + gk x) - PC x * QG x ≠ 0) ∧
        Kit.Weight.Bdd (KD m F) (fun i ↦ T.pl.varpiS k ^ i) m (fun x ↦ ((1 + gk x) - PC x * QG x)⁻¹)
          (Icc a₁ b₁) := by
      intro m hm F hF hCm
      have le_top' : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
      have resR : ∀ {F' : ℝ} {f : ℝ → ℝ},
          Kit.Weight.Bdd F' (fun i ↦ T.pl.varpiS k ^ (i + 1)) n f (Icc a₁ b₁) →
          Kit.Weight.Bdd F' (fun i ↦ T.pl.varpiS k ^ (i + 1)) m f (Icc a₁ b₁) :=
            fun h i hi t ht ↦ h i (hi.trans hm) t ht
      have resA : ∀ {F' : ℝ} {f : ℝ → ℝ},
          Kit.Weight.Bdd F' (fun i ↦ T.pl.varpiS k ^ i) n f (Icc a₁ b₁) →
          Kit.Weight.Bdd F' (fun i ↦ T.pl.varpiS k ^ i) m f (Icc a₁ b₁) :=
            fun h i hi t ht ↦ h i (hi.trans hm) t ht
      have q1 := fan_step_slow_aux_ricW_step hab₁ hWϖ hC₁ (hfqCn.mono hsub) (hgqCn.mono hsub)
          (hhqCn.mono hsub) m
        (resR (rR hfqCn hfqB)) (resR (rR hgqCn hgqB)) (resR (rR hhqCn hhqB)) hCm
      have q1' : Kit.Weight.Bdd (Qf m F) (fun i ↦ T.pl.varpiS k ^ (i + 1)) m QG (Icc a₁ b₁) := by
        rw [hQf, hQGdef]; exact q1
      have r1 := Kit.Weight.Bdd.mul_shift hab₁ hWϖ ((hPCC).of_le le_top') (hQG₁.of_le le_top')
          (hPCr m hm F hF hCm) q1'
      have r2 : Kit.Weight.Bdd (2 ^ m * M * (KC m F * Ξ1) * Qf m F) (fun i ↦ T.pl.varpiS k ^ i) m
          (fun x ↦ PC x * QG x) (Icc a₁ b₁) := by
        have hF0 : (0 : ℝ) ≤ F := le_trans (by norm_num) hF
        have hA : 0 ≤ (2 : ℝ) ^ m * M := mul_nonneg (pow_nonneg (by norm_num) m) hM0
        have hH : 0 ≤ Hc + Hc + ASDL * Lw := add_nonneg (add_nonneg hHc0 hHc0) hAL0
        have hQ0 : 0 ≤ Qf m F := by
          rw [hQf]
          exact add_nonneg hH (add_nonneg (mul_nonneg (mul_nonneg hA hF0) hH)
            (mul_nonneg (mul_nonneg hA (mul_nonneg (mul_nonneg hA hF0) hF0)) hH))
        have h := hΞabs (F := 2 ^ m * M * KC m F * Qf m F)
            (mul_nonneg (mul_nonneg hA (hKC0 m hm F hF hCm)) hQ0)
          (fun i hi x hx ↦ (r1 i hi x hx).trans (le_of_eq (by ring)))
        exact fun i hi x hx ↦ (h i hi x hx).trans (le_of_eq (by ring))
      have hr8 : ∀ x ∈ Icc a₁ b₁, |PC x * QG x| ≤ 1 / 8 :=
        fun x hx ↦ hQG8 x (hsub hx) (PC x) (hPC0 x hx)
      have hD := hKD m F (fun i ↦ T.pl.varpiS k ^ i) hWϖ hϖ0 a₁ b₁ hab₁ gk (fun x ↦ PC x * QG x)
          hgk₁ (hPCC.mul hQG₁)
        (fun x hx ↦ hgk8 x (hsub hx)) hr8 (resA hgkB₁) r2
      exact ⟨hD.1, hD.2.2.1, hD.2.2.2.2⟩
    have hC70 : Kit.Weight.Bdd 7 (fun i ↦ T.pl.varpiS k ^ i) 0 (T.pl.childC k) (Icc a₁ b₁) :=
      fun i hi x hx ↦ by
        obtain rfl := Nat.le_zero.1 hi
        simpa only [iteratedDerivWithin_zero, pow_zero, mul_one] using hC7 x (hsub hx)
    obtain ⟨hDC0, hDne, -⟩ := hDen 0 (Nat.zero_le _) 7 le_rfl hC70
    obtain ⟨Dinv, hDinvdef⟩ : ∃ Dinv : ℝ → ℝ, Dinv = fun x ↦
        ((1 + gk x) - PC x * QG x)⁻¹ := ⟨_, rfl⟩
    have hDinvC : ContDiffOn ℝ ∞ Dinv (Icc a₁ b₁) := by rw [hDinvdef]; exact hDC0.inv hDne
    have hsol := fan_step_slow_ring_s_unq_4_aux_riccati_solved NStar Cr Cg K hK χ₀ hχ η T hT hΘ
        hcore k hk a₁ b₁
      (hkm.trans_le ha₁) (lt_of_le_of_lt hb₁ hbt) hab₁ ha₁ ψref Ps PC href hpeC
      fun t ht h0 ↦ hDne t ht (by
        rw [← h0, hsk_gk]
        simp only [hQGdef, hfqdef, hgqdef, hhqdef]; ring)
    have hJ := hJ1 (fun i ↦ T.pl.varpiS k ^ i) hWϖ hϖ0 a₁ b₁ hab₁ (T.pl.childC k) _ _ _ fq gq hq
      SDL gk Ps Dinv hC₁ (hf0C.mono hsub) (hg0C.mono hsub) (hh0C.mono hsub) (hfqCn.mono hsub)
      (hgqCn.mono hsub) (hhqCn.mono hsub) (hSDLC'.mono hsub) hgk₁ hPsC hDinvC
      (fun t ht ↦ hC7 t (hsub ht)) (fun t ht ↦ (hsol t ht).congr_deriv (by
        simp only [hfqdef, hgqdef, hhqdef, hSDLfun, hgkdef, hDinvdef, hQGdef, sk_eq_ring,
          div_eq_mul_inv]
        ring))
      (rR hf0C (hmonoR hf0r hHH)) (rR hg0C (hmonoR hg0r hHH)) (rR hh0C (hmonoR hh0r hHH))
      (rR hfqCn hfqB) (rR hgqCn hgqB) (rR hhqCn hhqB) (rA hSDLC' hSDLbdd) hgkB₁
      (fun m hm F hF hCm ↦ hΞabs (hKP0 m hm F hF hCm) (hPsr m hm F hF hCm))
      (fun m hm F hF hCm ↦ by rw [hDinvdef]; exact (hDen m hm F hF hCm).2.2)
    have hCB := hJ.1
    have hCBn : Kit.Weight.Bdd RC (fun i ↦ T.pl.varpiS k ^ i) n (T.pl.childC k) (Icc a₁ b₁) :=
      fun i hi ↦ hCB i (Nat.le_succ_of_le hi)
    have le_topn : ((n : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    obtain ⟨dC1, hdC1def⟩ : ∃ dC1 : ℝ → ℝ, dC1 = derivWithin (T.pl.childC k) (Icc a₁ b₁) := ⟨_, rfl⟩
    have hdC1C : ContDiffOn ℝ ∞ dC1 (Icc a₁ b₁) := by
      rw [hdC1def]; exact hC₁.derivWithin (uniqueDiffOn_Icc hab₁) (by norm_cast)
    have hdC1B : Kit.Weight.Bdd RC (fun i ↦ T.pl.varpiS k ^ (i + 1)) n dC1 (Icc a₁ b₁) := by
      intro i hi x hx
      rw [hdC1def, ← iteratedDerivWithin_succ']
      exact hCB (i + 1) (by omega) x hx
    have hCd : ∀ t ∈ Icc a₁ b₁, HasDerivWithinAt (T.pl.childC k) (dC1 t) (Icc a₁ b₁) t :=
      fun t ht ↦ by
      rw [hdC1def]; exact ((hC₁.differentiableOn (by simp)) t ht).hasDerivWithinAt
    have hPCdabs : Kit.Weight.Bdd (2 ^ n * M * |KC n RC| * RC * Ξs)
        (fun _ : ℕ ↦ (1 : ℝ)) n (fun t ↦ PC t * dC1 t) (Icc a₁ b₁) := by
      have hp := Kit.Weight.Bdd.mul_shift hab₁ hWϖ (hPCC.of_le le_topn) (hdC1C.of_le le_topn)
          (hPCr n le_rfl RC h7RC hCBn) hdC1B
      intro i hi x hx
      refine (hp i hi x hx).trans ?_
      have h2nMR : 0 ≤ (2 : ℝ) ^ n * M * RC :=
        mul_nonneg (mul_nonneg (pow_nonneg zero_le_two n) hM0) hRC0
      change 2 ^ n * M * (KC n RC * T.pl.psi0 (k + 1)) * RC * T.pl.varpiS k ^ (i + 1) ≤
        2 ^ n * M * |KC n RC| * RC * Ξs * 1
      linarith only [mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self (KC n RC)) h2nMR)
        (hΞs1 i hi) (mul_nonneg (hψ k).le (hϖpow (i + 1)).le) (mul_nonneg h2nMR (abs_nonneg _))]
    have hPsabs : Kit.Weight.Bdd (|KP n RC| * Ξs) (fun _ : ℕ ↦ (1 : ℝ)) n Ps (Icc a₁ b₁) := by
      have hp := hPsr n le_rfl RC h7RC hCBn
      intro i hi x hx
      refine (hp i hi x hx).trans ?_
      change KP n RC * T.pl.psi0 (k + 1) * T.pl.varpiS k ^ (i + 1) ≤ |KP n RC| * Ξs * 1
      linarith only [mul_le_mul (le_abs_self (KP n RC)) (hΞs1 i hi)
        (mul_nonneg (hψ k).le (hϖpow (i + 1)).le) (abs_nonneg _)]
    have hSabs : Kit.Weight.Bdd ASDL (fun _ : ℕ ↦ (1 : ℝ)) n (fun t ↦ -SDL t) (Icc a₁ b₁) := by
      intro i hi x hx
      rw [iteratedDerivWithin_fun_neg, abs_neg,
          fan_step_slow_ring_s_unq_4_aux_Gwithin_restrict SDL hab₁ ha₁ hb₁ hSDLC' i x hx, mul_one,
        hSDLfun]
      exact hSDLabsR k hk b' hmb hbt i hi x (hsub hx)
    have hgkabs : Kit.Weight.Bdd (cF * (M / 3) * Ξs) (fun _ : ℕ ↦ (1 : ℝ)) n gk (Icc a₁ b₁) := by
      intro i hi x hx
      rw [fan_step_slow_ring_s_unq_4_aux_Gwithin_restrict gk hab₁ ha₁ hb₁ hgkCf i x hx]
      have h := hgkr i hi x (hsub hx)
      rw [← hgkdef] at h
      refine h.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (hΞs1 i hi)
        (mul_nonneg hcF0 (div_nonneg hM0 three_pos.le))
      rw [pow_succ] at h1
      change cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) * T.pl.varpiS k ^ i ≤
        cF * (M / 3) * Ξs * 1
      linarith only [h1]
    have hgk2 : ∀ x ∈ Icc a₁ b₁, |gk x| ≤ 1 / 2 := fun x hx ↦ hgk8' x (hsub hx)
    obtain ⟨hi1C, hi1ne, -, hi1B⟩ :=
      fan_step_slow_ring_s_unq_4_aux_Ginv hab₁ hW1sub hW10 hgk₁ hgk2 hgkabs le_rfl hRg1
    have honeB : Kit.Weight.Bdd 1 (fun _ : ℕ ↦ (1 : ℝ)) n (fun _ : ℝ ↦ (1 : ℝ)) (Icc a₁ b₁) :=
      fan_step_slow_ring_s_unq_4_aux_one_rows hW1sub hW10 n _
    have hdψ₁ : ContDiffOn ℝ ∞ dψ (Icc a₁ b₁) := hdψC.mono hsub
    have hidI : ∀ u ∈ Ioo a₁ b₁, dψ u * (1 + gk u) = -(-SDL u) + Ps u + PC u * dC1 u * 1 := by
      intro u hu
      have huJ : u ∈ Icc a₁ b₁ := ⟨hu.1.le, hu.2.le⟩
      have hpe := (hpeC u huJ (dC1 u) (hCd u huJ)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
      have h := hidD u ⟨lt_of_le_of_lt ha₁ hu.1, (hu.2.trans_le hb₁).trans hbt⟩ _ hpe
      rw [hdψeq u (hsub huJ), ← hsk_gk u, h, hSDLdef]; ring
    have hLC : ContinuousOn (fun u ↦ dψ u * (1 + gk u)) (Icc a₁ b₁) :=
      (hdψ₁.mul (contDiffOn_const.add hgk₁)).continuousOn
    have hRC : ContinuousOn (fun u ↦ -(-SDL u) + Ps u + PC u * dC1 u * 1) (Icc a₁ b₁) :=
      ((((hSDLC'.mono hsub).neg.neg.add hPsC).add
        ((hPCC.mul hdC1C).mul contDiffOn_const))).continuousOn
    have hid : ∀ u ∈ Icc a₁ b₁, dψ u * (1 + gk u) = -(-SDL u) + Ps u + PC u * dC1 u * 1 :=
      Set.EqOn.of_subset_closure hidI hLC hRC Ioo_subset_Icc_self (closure_Ioo hab₁.ne).ge
    have hDrows := fan_step_slow_ring_s_unq_4_aux_GpsiDot_rows dψ gk (fun t ↦ -SDL t) Ps
        (fun t ↦ PC t * dC1 t) (fun _ ↦ (1 : ℝ))
      hab₁ hW1sub hi1C hi1ne hi1B ((hSDLC'.mono hsub).neg) hPsC (hPCC.mul hdC1C) contDiffOn_const
      hSabs hPsabs hPCdabs honeB hid
    refine ⟨hCB, ?_⟩
    rw [hPψdef]; exact hDrows
  have hGlue : ∀ {Wg : ℕ → ℝ} {F : ℝ} {m : ℕ} {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc ms b') →
      (∀ a₁ b₁ : ℝ, ms ≤ a₁ → a₁ < b₁ → b₁ ≤ b' → (b₁ ≤ c₁ ∨ (c₁ ≤ a₁ ∧ b₁ ≤ c₂) ∨ c₂ ≤ a₁) →
        Kit.Weight.Bdd F Wg m f (Icc a₁ b₁)) →
      Kit.Weight.Bdd F Wg m f (Icc ms b') := by
    intro Wg F m f hf hP
    rcases le_or_gt b' c₁ with h1 | h1
    · exact hP ms b' le_rfl hmb le_rfl (Or.inl h1)
    rcases le_or_gt b' c₂ with h2 | h2
    · exact fan_step_slow_ring_s_unq_4_aux_GBdd_glue hc₁ h1 hf
          (hP ms c₁ le_rfl hc₁ h1.le (Or.inl le_rfl))
        (hP c₁ b' hc₁.le h1 le_rfl (Or.inr (Or.inl ⟨le_rfl, h2⟩)))
    rcases eq_or_lt_of_le hc₁₂ with h12 | h12
    · exact fan_step_slow_ring_s_unq_4_aux_GBdd_glue hc₁ h1 hf
          (hP ms c₁ le_rfl hc₁ h1.le (Or.inl le_rfl))
        (hP c₁ b' hc₁.le h1 le_rfl (Or.inr (Or.inr (le_of_eq h12.symm))))
    · exact fan_step_slow_ring_s_unq_4_aux_GBdd_glue3 hc₁ h12 h2 hf
          (hP ms c₁ le_rfl hc₁ (hc₁₂.trans h2.le) (Or.inl le_rfl))
        (hP c₁ c₂ hc₁.le h12 h2.le (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩)))
          (hP c₂ b' (hc₁.le.trans hc₁₂) h2 le_rfl (Or.inr (Or.inr le_rfl)))
  have hdψrows : Kit.Weight.Bdd Pψ (fun _ : ℕ ↦ (1 : ℝ)) n dψ (Icc ms b') :=
    hGlue hdψC fun a₁ b₁ h1 h2 h3 h4 ↦ (hPiece a₁ b₁ h1 h2 h3 h4).2
  have hdψabs : ∀ j ≤ n, ∀ x ∈ Icc ms b', |iteratedDerivWithin j dψ (Icc ms b') x| ≤ Pψ :=
    fun j hj x hx ↦ by simpa using hdψrows j hj x hx
  have hEk := fan_step_slow_ring_s_unq_4_aux_GMsplit_rows_floor η T k n dψ hmb
      (fun i ↦ hWk.pos i) (hWflU k)
    (hsplit k (Or.inl rfl)) hMLkC hMLke hGkC hGke hdψC hPψ0 hdψabs
  have hEk1 := fan_step_slow_ring_s_unq_4_aux_GMsplit_rows_floor η T (k + 1) n dψ hmb
      (fun i ↦ hWk.pos i) (hWflU k)
    (hsplit (k + 1) (Or.inr rfl)) hMLk1C hMLk1e hGk1C hGk1e hdψC hPψ0 hdψabs
  have hEkm := fan_step_slow_ring_s_unq_4_aux_GMsplit_rows_floor η T k n dψ hmb (fun i ↦ hWm.pos i)
      (hWflU (k - 1))
    (hsplit k (Or.inl rfl)) hMLkC hMLkem hGkC hGkem hdψC hPψ0 hdψabs
  have hconst : M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k +
      2 ^ n * Lfl * Pψ * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) =
      Cfr * T.pl.psi0 (k + 1) * T.pl.varpiS k := by rw [hCfrdef]; ring
  exact ⟨hEk.1, hEk1.1, fun i j ↦ hconst ▸ hEk.2 i j, fun i j ↦ hconst ▸ hEk1.2 i j,
    fun i j ↦ hconst ▸ hEkm.2 i j⟩

end SolutionConstruction
end Ring
end EulerBlowup
