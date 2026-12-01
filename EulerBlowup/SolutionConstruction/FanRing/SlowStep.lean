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
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth
import EulerBlowup.SolutionConstruction.FanRing.Exceptional.FanKit

public import EulerBlowup.SolutionConstruction.FanRing.SlowStep.Base

/-!
# The slow fan step

Bounds on the time derivatives of the slow variables of a fan step at every stage
(`fan_step_slow_ring`): given time-derivative bounds on the rotation rates, tilts, gradient errors,
strain and steering, every slow-time derivative of the dressing errors is bounded
(`fan_step_slow_ring_s_unq_4_aux_core`). The step at the base is in
`EulerBlowup.SolutionConstruction.FanRing.SlowStep.Base`.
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

/-- Bound for the slow-time derivatives of a dressing slot from bounds on `log A_grad` and the
weights. -/
private theorem fan_step_slow_ring_s_unq_4_aux_PhiRe {κ : ℝ} {Pr : Profiles}
    (T : TowerData κ Pr) (k : ℕ)
    {a' b' : ℝ} (hab : a' < b') (n : ℕ) {K M H Φ₀ : ℝ} (e : ℝ → ℝ) {Ee YR : ℝ}
    (hκ : 0 < κ) (hW : Kit.Weight.SubMult K (fun i ↦ T.varpiS k ^ i)) (hϖ : 0 < T.varpiS k)
    (hψ : 0 < T.psi0 (k + 1))
    (hψ1 : T.psi0 (k + 1) ≤ 1) (hM : 0 ≤ M) (hH : 0 ≤ H) (hΦ₀ : 0 ≤ Φ₀)
    (hτC : ContDiffOn ℝ ∞ (T.tauTilt k) (Icc a' b'))
    (hAC : ContDiffOn ℝ ∞ (T.Agrad k) (Icc a' b')) (hApos : ∀ t ∈ Icc a' b', 0 < T.Agrad k t)
    (hAms : 0 < T.Agrad k (T.manStart (k + 1)))
    (htorque : ∀ t ∈ Icc a' b',
      HasDerivWithinAt (T.Omega k)
      ((κ + e t) * T.Agrad k t * Real.sin (T.tauTilt k t)) (Icc a' b') t)
    (hYR : 0 ≤ YR) (heC : ContDiffOn ℝ ∞ e (Icc a' b'))
    (he : Kit.Weight.Bdd Ee (fun i ↦ T.varpiS k ^ i) n e (Icc a' b'))
    (hEe : 2 ^ n * K * Ee * (2 ^ n * K * (1.0015 * (2 ^ n * K * H + 1) ^ n) *
      (M * ((M + 1) * (2 ^ n * K * (M ^ 2 + 1) + 1) ^ n))) ≤ YR * κ)
    (hlogA : ∀ m, m + 1 ≤ n → ∀ y ∈ Icc a' b',
      |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.Agrad k x)) (Icc a' b')) (Icc a' b')
          y| ≤ H * T.varpiS k ^ (m + 1))
    (hτ : Kit.Weight.Bdd (M * T.psi0 (k + 1)) (fun i ↦ T.varpiS k ^ i) n (T.tauTilt k) (Icc a' b'))
    (hratio : ∀ t ∈ Icc a' b', T.Agrad k t / T.Agrad k (T.manStart (k + 1)) ≤ 1.0015)
    (hΦ0 : ∀ t ∈ Icc a' b', |(T.Omega k t - T.Omega k (T.manStart (k + 1))) /
          Real.sqrt (κ * T.Agrad k (T.manStart (k + 1)))| ≤ Φ₀) :
    Kit.Weight.Bdd (1.0015 * (2 ^ n * K * H + 1) ^ n) (fun i ↦ T.varpiS k ^ i) n
      (fun t ↦ T.Agrad k t / T.Agrad k (T.manStart (k + 1))) (Icc a' b') ∧
    Kit.Weight.Bdd (Φ₀ + 2 ^ n * K * (1.0015 * (2 ^ n * K * H + 1) ^ n) *
          (M * ((M + 1) * (2 ^ n * K * (M ^ 2 + 1) + 1) ^ n)) + YR)
      (fun i ↦ T.varpiS k ^ i) (n + 1)
      (fun t ↦ (T.Omega k t - T.Omega k (T.manStart (k + 1))) /
          Real.sqrt (κ * T.Agrad k (T.manStart (k + 1)))) (Icc a' b') := by
  have hU := uniqueDiffOn_Icc hab
  have hK := hW.K_pos
  have hW0 : (fun i ↦ T.varpiS k ^ i) 0 = 1 := pow_zero _
  set Ams := T.Agrad k (T.manStart (k + 1)) with hAmsdef
  set s := κ * Ams with hsdef
  have hs : 0 < s := mul_pos hκ hAms
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hϖeq : T.varpiS k = T.psi0 (k + 1) * Real.sqrt s := rfl
  set r : ℝ → ℝ := fun t ↦ T.Agrad k t / Ams with hr
  set h : ℝ → ℝ := derivWithin (fun x ↦ Real.log (T.Agrad k x)) (Icc a' b') with hh
  have hAne : ∀ t ∈ Icc a' b', T.Agrad k t ≠ 0 := fun t ht ↦ (hApos t ht).ne'
  have hlogC : ContDiffOn ℝ ∞ (fun x ↦ Real.log (T.Agrad k x)) (Icc a' b') := hAC.log hAne
  have hrC : ContDiffOn ℝ ∞ r (Icc a' b') := hAC.div_const _
  have hhC : ContDiffOn ℝ ∞ h (Icc a' b') := hlogC.derivWithin hU (by exact_mod_cast le_top)
  have hrd : ∀ x ∈ Icc a' b', HasDerivWithinAt r (h x * r x) (Icc a' b') x := by
    intro x hx
    have hAd : HasDerivWithinAt (T.Agrad k) (derivWithin (T.Agrad k) (Icc a' b') x) (Icc a' b') x :=
      ((hAC.differentiableOn (by simp)) x hx).hasDerivWithinAt
    have hlogd : HasDerivWithinAt (fun y ↦ Real.log (T.Agrad k y))
        (derivWithin (T.Agrad k) (Icc a' b') x / T.Agrad k x)
        (Icc a' b') x := hAd.log (hAne x hx)
    have hhx : h x = derivWithin (T.Agrad k) (Icc a' b') x / T.Agrad k x := by
      rw [hh]; exact hlogd.derivWithin (hU x hx)
    refine (hAd.div_const Ams).congr_deriv ?_
    rw [hhx, hr]
    have := hAne x hx
    field_simp
  have hr0 : ∀ x ∈ Icc a' b', |r x| ≤ 1.0015 * (fun i ↦ T.varpiS k ^ i) 0 := by
    intro x hx
    rw [hW0, mul_one, hr]
    simp only
    rw [abs_of_pos (div_pos (hApos x hx) hAms)]
    exact hratio x hx
  have hrB := fan_kit_aux_ode hab hW hrC hhC hrd hH hr0 n hlogA
  have h1W : (1 : ℝ) ≤ (fun i ↦ T.varpiS k ^ i) 0 := by rw [hW0]
  have hsin := (fan_kit_aux_sincos hab hW h1W hτC (by positivity : 0 ≤ M * T.psi0 (k + 1)) n hτ).1
  have hsinC : ContDiffOn ℝ ∞ (fun x ↦ Real.sin (T.tauTilt k x)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hτC
  have hG := Kit.Weight.Bdd.mul hab hW (hrC.of_le (by exact_mod_cast le_top))
      (hsinC.of_le (by exact_mod_cast le_top)) hrB hsin
  set Y : ℝ := 2 ^ n * K * (1.0015 * (2 ^ n * K * H + 1) ^ n) *
      (M * ((M + 1) * (2 ^ n * K * (M ^ 2 + 1) + 1) ^ n)) with hY
  have hSG : 2 ^ n * K * (1.0015 * (2 ^ n * K * H + 1) ^ n) *
      (M * T.psi0 (k + 1) * ((M * T.psi0 (k + 1) + 1) *
        (2 ^ n * K * ((M * T.psi0 (k + 1)) ^ 2 + 1) + 1) ^ n)) ≤
      T.psi0 (k + 1) * Y := by
    have hMψ : M * T.psi0 (k + 1) ≤ M := mul_le_of_le_one_right hM hψ1
    have hMψ0 : 0 ≤ M * T.psi0 (k + 1) := by positivity
    have h2 : (M * T.psi0 (k + 1)) ^ 2 + 1 ≤ M ^ 2 + 1 := by nlinarith [pow_le_pow_left₀ hMψ0 hMψ 2]
    have h3 : (M * T.psi0 (k + 1) + 1) * (2 ^ n * K * ((M * T.psi0 (k + 1)) ^ 2 + 1) + 1) ^ n ≤
        (M + 1) * (2 ^ n * K * (M ^ 2 + 1) + 1) ^ n := by gcongr
    have e : T.psi0 (k + 1) * Y = 2 ^ n * K * (1.0015 * (2 ^ n * K * H + 1) ^ n) *
        (M * T.psi0 (k + 1) * ((M + 1) * (2 ^ n * K * (M ^ 2 + 1) + 1) ^ n)) := by rw [hY]; ring
    rw [e]
    gcongr
  have hGC : ContDiffOn ℝ ∞ (fun x ↦ r x * Real.sin (T.tauTilt k x)) (Icc a' b') := hrC.mul hsinC
  have hAG := Kit.Weight.Bdd.const_mul hab Ams (hGC.of_le (by exact_mod_cast le_top)) hG
  rw [abs_of_pos hAms] at hAG
  have hAGC : ContDiffOn ℝ ∞ (fun x ↦ Ams * (r x * Real.sin (T.tauTilt k x))) (Icc a' b') :=
    contDiffOn_const.mul hGC
  have hR0 := Kit.Weight.Bdd.mul hab hW (heC.of_le (by exact_mod_cast le_top))
      (hAGC.of_le (by exact_mod_cast le_top)) he hAG
  have hEe0 : 0 ≤ Ee := he.nonneg hW ⟨a', left_mem_Icc.2 hab.le⟩
  have hR1 : Kit.Weight.Bdd (YR * T.psi0 (k + 1) * κ * Ams) (fun i ↦ T.varpiS k ^ i) n
      (fun x ↦ e x * (Ams * (r x * Real.sin (T.tauTilt k x)))) (Icc a' b') := by
    refine hR0.mono le_rfl ?_ hW
    calc 2 ^ n * K * Ee * (Ams * (2 ^ n * K * (1.0015 * (2 ^ n * K * H + 1) ^ n) *
            (M * T.psi0 (k + 1) * ((M * T.psi0 (k + 1) + 1) *
              (2 ^ n * K * ((M * T.psi0 (k + 1)) ^ 2 + 1) + 1) ^ n))))
        ≤ 2 ^ n * K * Ee * (Ams * (T.psi0 (k + 1) * Y)) := by gcongr
      _ = (2 ^ n * K * Ee * Y) * T.psi0 (k + 1) * Ams := by ring
      _ ≤ (YR * κ) * T.psi0 (k + 1) * Ams := by rw [hY]; gcongr
      _ = YR * T.psi0 (k + 1) * κ * Ams := by ring
  have hR : Kit.Weight.Bdd (YR * T.psi0 (k + 1) * κ * Ams) (fun i ↦ T.varpiS k ^ i) n
      (fun t ↦ e t * T.Agrad k t * Real.sin (T.tauTilt k t)) (Icc a' b') :=
    fan_step_slow_aux_bdd_congr hR1 fun x _ ↦ by rw [hr]; simp only; field_simp
  have hRC : ContDiffOn ℝ ∞ (fun t ↦ e t * T.Agrad k t * Real.sin (T.tauTilt k t)) (Icc a' b') :=
    (heC.mul hAC).mul hsinC
  have hRs : |(Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))))⁻¹| *
      (YR * T.psi0 (k + 1) * κ * Ams) ≤ YR * T.varpiS k := by
    rw [← hAmsdef, ← hsdef, abs_of_pos (inv_pos.2 hsq), hϖeq]
    have e2 : κ * Ams = Real.sqrt s * Real.sqrt s := by rw [Real.mul_self_sqrt hs.le]
    have e3 : (Real.sqrt s)⁻¹ * (YR * T.psi0 (k + 1) * κ * Ams) =
        YR * (T.psi0 (k + 1) * Real.sqrt s) := by
      grind
    rw [e3]
  have htorque' : ∀ t ∈ Icc a' b', HasDerivWithinAt (T.Omega k)
      (κ * T.Agrad k t * Real.sin (T.tauTilt k t) +
        (fun t ↦ e t * T.Agrad k t * Real.sin (T.tauTilt k t)) t) (Icc a' b') t :=
    fun t ht ↦ (htorque t ht).congr_deriv (by simp only; ring)
  exact fan_step_slow_aux_Phi_forced T k hab n (fun t ↦
      e t * T.Agrad k t * Real.sin (T.tauTilt k t)) hκ hW hϖ hψ hψ1 hM hH hΦ₀
    hτC hAC hApos hAms htorque' hYR hRC hR hRs hlogA hτ hratio hΦ0

set_option maxHeartbeats 1000000 in
-- 684198 heartbeats: 32 `linarith`, 18 `omega`, 16 `positivity`; 675-line proof, 89-line statement
/-- Core of `fan_step_slow_ring`: the slow-time derivatives of the dressing errors of stage `k` are
bounded from the row bounds on rotations, tilts, gradients and steering. -/
private theorem fan_step_slow_ring_s_unq_4_aux_core (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (hsm : ∀ k, 1 ≤ k → ∃ a < T.pl.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.pl.tauTilt l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Omega l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.pl.Agrad l) (Icc a (T.pl.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun x ↦ ‖T.pl.xiN l x‖) (Icc a (T.pl.t (k + 1)))) ∧
    ContDiffOn ℝ ∞ (T.pl.Strue k) (Icc a (T.pl.t (k + 1)))) (a : ℕ) (hfan : FanBoundsR T a)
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
    (herr0' : (∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (fun s ↦
            Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Icc 0 (T.pl.t (k + 1)))) ∧
      ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
        ‖iteratedDerivWithin i (fun s ↦
            Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Ici 0) t'‖ ≤
          C * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 t' * T.pl.Ufan 0 k i)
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
    ∃ K₀ : ℝ, ∀ k, 1 ≤ k → ∀ b', T.pl.manStart (k + 1) < b' → b' < T.pl.t (k + 1) →
      let û : ℝ → R2 := fun t ↦ unitVec (T.pl.xiN k t)
      let E : ℝ → (R2 →L[ℝ] R2) := fun t ↦
          Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t)
      let α : ℝ → ℝ := fun t ↦ (∑ l' ∈ Finset.range k,
          inner ℝ (û t) ((Reg.siteD T.pl l' t) (û t))) + inner ℝ (û t) (E t (û t))
      let δ : ℝ → ℝ := fun t ↦ (∑ l' ∈ Finset.range k,
          inner ℝ (perp (û t)) ((Reg.siteD T.pl l' t) (perp (û t)))) +
        inner ℝ (perp (û t)) (E t (perp (û t)))
      Kit.Weight.Bdd K₀ (fun i ↦ T.pl.varpiS k ^ i) (a + 2) (T.pl.childC k)
          (Icc (T.pl.manStart (k + 1)) b') ∧
      Kit.Weight.Bdd K₀ (fun i ↦ T.pl.varpiS k ^ i) (a + 2)
        (fun t ↦ (T.pl.Omega k t - T.pl.Omega k (T.pl.manStart (k + 1))) /
          Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1))))
        (Icc (T.pl.manStart (k + 1)) b') ∧
      Kit.Weight.Bdd K₀ (fun i ↦ T.pl.varpiS k ^ i) (a + 1) (fun t ↦
          T.pl.Agrad k t / T.pl.Agrad k (T.pl.manStart (k + 1)) - 1)
        (Icc (T.pl.manStart (k + 1)) b') ∧
      Kit.Weight.Bdd K₀ (fun i ↦ T.pl.varpiS k ^ i) (a + 1) (fun t ↦
          (T.pl.varpiS k)⁻¹ * -(α t - δ t)) (Icc (T.pl.manStart (k + 1)) b') ∧
      Kit.Weight.Bdd K₀ (fun i ↦ T.pl.varpiS k ^ i) (a + 2) (fun t ↦
          T.pl.khat k t / T.pl.khat k (T.pl.manStart (k + 1)) - 1)
        (Icc (T.pl.manStart (k + 1)) b') ∧
      Kit.Weight.Bdd K₀ (fun i ↦ T.pl.varpiS k ^ i) (a + 2) (fun t ↦
          (T.pl.khat k t / T.pl.khat k (T.pl.manStart (k + 1)))⁻¹)
        (Icc (T.pl.manStart (k + 1)) b') ∧
      Kit.Weight.Bdd K₀ (fun i ↦ T.pl.varpiS k ^ i) (a + 1)
        (fun t ↦ -((inner ℝ (û t) (T.pl.Glt (k + 1) t) / T.pl.Agrad k (T.pl.manStart (k + 1))) +
          T.pl.childC k t * (inner ℝ (perp (û t)) (T.pl.Glt (k + 1) t) /
            (T.pl.psi0 (k + 1) * T.pl.Agrad k (T.pl.manStart (k + 1))))) *
          (T.pl.khat k t / T.pl.khat k (T.pl.manStart (k + 1)))⁻¹ -
            1) (Icc (T.pl.manStart (k + 1)) b') ∧
      Kit.Weight.Bdd K₀ (fun i ↦ T.pl.varpiS k ^ i) (a + 1)
        (fun t ↦ T.pl.psi0 (k + 1) *
          ((fun t ↦ ((-(inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (T.pl.xiN k t))) -
            inner ℝ (T.pl.Dlt k t (T.pl.xiN (k + 1) t)) (T.pl.xiN k t)) *
              inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) -
          inner ℝ (T.pl.xiN (k + 1) t) (T.pl.xiN k t) *
            (inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (perp (T.pl.xiN k t))) -
            inner ℝ (T.pl.Dlt k t (perp (T.pl.xiN (k + 1) t))) (T.pl.xiN k t))) /
          inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) ^ 2) t) / T.pl.varpiS k -
          (T.pl.Omega k t - T.pl.Omega k (T.pl.manStart (k + 1))) /
            Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1))) -
          ((T.pl.varpiS k)⁻¹ * -(α t - δ t)) * T.pl.childC k t) (Icc
            (T.pl.manStart (k + 1)) b') := by
  obtain ⟨CT, _, hFront⟩ :=
    fan_step_slow_ring_s_unq_4_aux_front NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore a hfan
    hconj htilt' hshear' hlogA' herr' hEpl' hstrue' hETL hETG hKap
  have hcur := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨hψmono, hϖmono, hpos, ⟨Cσ, hσ⟩, hW1, ⟨_, _⟩, hcur_eq, _, hshift, ⟨C10, h10⟩, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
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
  obtain ⟨CK, hCK0, hKapR⟩ := hKap
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 3 * max (max (max M' CE) Mc) CT := ⟨_, rfl⟩
  have hM'M : M' ≤ M := by
    rw [hMdef]; have :=
      (le_max_left M' CE).trans ((le_max_left _ Mc).trans (le_max_left _ CT)); linarith
  have hEM : CE ≤ M / 3 := by cas
  have hMcM : Mc ≤ M := by
    rw [hMdef]; have := (le_max_right (max M' CE) Mc).trans (le_max_left _ CT); linarith
  have hTM : CT ≤ M / 3 := by rw [hMdef]; have := le_max_right (max (max M' CE) Mc) CT; linarith
  have hM3 : M / 3 ≤ M := by rw [hMdef]; linarith
  have hM1 : 1 ≤ M := hM1'.trans hM'M
  have hM0 : 0 ≤ M := by linarith
  have hread := fan_step_slow_ring_s_unq_4_aux_readMono T a hM'M hψ hϖ hσp hAflat_pos hread'
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = M + |Cσ| + |C10| + |CM| + 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10, abs_nonneg CM]
  have hN0 : 0 ≤ N := by linarith
  have hMN : M ≤ N := by rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg C10, abs_nonneg CM]
  have hCσN : |Cσ| ≤ N := by rw [hNdef]; linarith [abs_nonneg C10, abs_nonneg CM]
  have hC10N : |C10| ≤ N := by rw [hNdef]; linarith [abs_nonneg Cσ, abs_nonneg CM]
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
  obtain ⟨RC, h7R, hRic⟩ := fan_step_slow_aux_ricW M Hc 7 (by norm_num) n
  have hRC0 : 0 ≤ RC := le_trans (by norm_num) h7R
  obtain ⟨R₁, R₂, R₃, _, hR₂, hR₃, hRho⟩ := fan_step_slow_aux_rho M Hc RC n
  obtain ⟨CL, hCL⟩ := hfan.leverSlow
  obtain ⟨cΦ, hcΦ⟩ : ∃ cΦ : ℝ, cΦ = |CL| + 2 ^ n * 1 * (1.0015 * (2 ^ n * 1 * M + 1) ^ n) *
      (M * ((M + 1) * (2 ^ n * 1 * (M ^ 2 + 1) + 1) ^ n)) +
      2 ^ n * 1 * CK * (2 ^ n * 1 * (1.0015 * (2 ^ n * 1 * M + 1) ^ n) *
        (M * ((M + 1) * (2 ^ n * 1 * (M ^ 2 + 1) + 1) ^ n))) / κc := ⟨_, rfl⟩
  have hcΦ0 : 0 ≤ cΦ := by rw [hcΦ]; positivity
  obtain ⟨cr, hcr⟩ : ∃ cr : ℝ, cr = 1.0015 * (2 ^ n * 1 * M + 1) ^ n := ⟨_, rfl⟩
  have hcr0 : 0 ≤ cr := by rw [hcr]; positivity
  obtain ⟨G₁, G₂, hG⟩ := fan_step_slow_ring_s_cyl_0_aux_Grows NStar Cr Cg K hK χ₀ hχ η T hT hΘ a M
      hM1 herr0'.1 herr0'.2 hread
  obtain ⟨cE2, hcE2⟩ : ∃ cE2 : ℝ, cE2 = 2 ^ n * M * (|G₁| + 2 ^ n * M * RC * |G₂|) * R₂ +
      |(-1 : ℝ)| := ⟨_, rfl⟩
  obtain ⟨cM, hcM⟩ : ∃ cM : ℝ, cM =
      2 * (4 * 4 ^ n * M ^ 2 * ((M + 1) ^ 2 * (2 ^ n * M * (M ^ 2 + 1) + 1) ^ n) ^ 2) * M *
      (2 ^ n * M * RC + 1 + 4 ^ n * M ^ 2 * RC ^ 2) := ⟨_, rfl⟩
  obtain ⟨cη, hcη⟩ : ∃ cη : ℝ, cη = RC + cM + cΦ + 2 ^ n * M * Hc * RC := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = RC + cΦ + (cr + 1) + Hc + R₃ + R₂ + cE2 + cη := ⟨_, rfl⟩
  have hcE20 : 0 ≤ cE2 := by rw [hcE2]; positivity
  have hcη0 : 0 ≤ cη := by rw [hcη, hcM]; positivity
  have hKE2 : cE2 ≤ K₀ := by rw [hK₀]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  have hKη : cη ≤ K₀ := by rw [hK₀]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  have hKRC : RC ≤ K₀ := by rw [hK₀]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  have hKΦ : cΦ ≤ K₀ := by rw [hK₀]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  have hKr : cr + |(-1 : ℝ)| ≤ K₀ := by
    rw [hK₀, abs_neg, abs_one]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  have hKH : Hc ≤ K₀ := by rw [hK₀]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  have hK3 : R₃ ≤ K₀ := by rw [hK₀]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  have hK2 : R₂ ≤ K₀ := by rw [hK₀]; linarith only [hcΦ0, hcr0, hHc0, hR₃, hR₂, hcE20, hcη0, hRC0]
  refine ⟨K₀, fun k hk b' hmb hbt ↦ ?_⟩
  dsimp only
  set ms := T.pl.manStart (k + 1) with hms
  obtain ⟨hc, hrun⟩ := hT.run k hk
  have hkm : T.pl.t k < ms := hrun.tD_gt.1
  have hk1 : 1 ≤ k + 1 := by omega
  have hψle : ∀ m, m ≤ k → T.pl.psi0 (m + 1) ≤ 1 := fun m _ ↦ by
    exact (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT m).trans (by norm_num)
  have hUeq : (fun i ↦ T.pl.Ufan k k i) = fun i ↦ T.pl.varpiS k ^ i := by
    funext i
    have h := hcur_eq k k i le_rfl
    rw [Finset.Icc_self, Finset.sum_singleton] at h
    exact mul_left_cancel₀ (hψ k).ne' h
  obtain ⟨hneJ, hsmJ, hWk, hWk0, hτoldk, -, hΩk, hEk, -, -, hlogAk⟩ :=
    hread k hk k le_rfl ms b' hkm hmb hbt
  have hcjk := hconjR k hk k le_rfl ms b' hkm hmb hbt
  have hcjm := hconjR k hk (k - 1) (by omega) ms b' hkm hmb hbt
  obtain ⟨hMkC, hMk1C, hfrk, hfrk1, hfrm⟩ := hFront k hk b' hmb hbt
  have hmink : min k k = k := Nat.min_self k
  have hmink1 : min (k + 1) k = k := Nat.min_eq_right (Nat.le_succ k)
  have hψϖ3 : CT * T.pl.psi0 (k + 1) * T.pl.varpiS k ≤ M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTM (hψ k).le) (hϖ k).le
  have hMke : ∀ i j : Fin 2,
      Kit.Weight.Bdd (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun i ↦ T.pl.Ufan k k i) n
      (fun s ↦ inner ℝ (e i) ((Mgrad T k s) (e j))) (Icc ms b') := fun i j ↦
    (hfrk i j).mono le_rfl hψϖ3 hWk
  have hMk1e : ∀ i j : Fin 2,
      Kit.Weight.Bdd (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun i ↦ T.pl.Ufan k k i) n
      (fun s ↦ inner ℝ (e i) ((Mgrad T (k + 1) s) (e j))) (Icc ms b') := fun i j ↦
    (hfrk1 i j).mono le_rfl hψϖ3 hWk
  have hsmJ' : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (T.pl.tauTilt l') (Icc ms b') ∧
      ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc ms b') ∧
      ContDiffOn ℝ ∞ (T.pl.Agrad l') (Icc ms b') ∧ ContDiffOn ℝ ∞ (Reg.siteD T.pl l') (Icc ms b') ∧
      ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
        Layer.shearCLM (T.pl.xi l' s)) (Icc ms b') := fun l' hl' ↦
    ⟨(hsmJ l' hl').1, (hcjk l' hl').2.1, (hsmJ l' hl').2.2.1, (hsmJ l' hl').2.2.2.1,
      (hEpl k hk k le_rfl ms b' hkm hmb hbt l' hl' hl' (fun _ ↦ le_rfl)).1⟩
  obtain ⟨-, -, hWm, hWm0, hτoldm, hτyoungm, hΩm, hEm, -, -, -⟩ :=
    hread k hk (k - 1) (by omega) ms b' hkm hmb hbt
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
  have htop0 : ((n : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast; exact le_top
  have hentC : ∀ (X : ℝ → (R2 →L[ℝ] R2)), ContDiffOn ℝ ∞ X (Icc ms b') →
      ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i) (X s (e j))) (Icc ms b') :=
    fun X hX i j ↦ contDiffOn_const.inner ℝ (hX.clm_apply contDiffOn_const)
  have hEC0 := (hsmJ' k le_rfl).2.2.2.2
  have hEC' : ContDiffOn ℝ ∞ (fun s ↦
      Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) • Layer.shearCLM (T.pl.xi k s) +
      (Mgrad T (k + 1) s - Mgrad T k s)) (Icc ms b') := hEC0.add (hMk1C.sub hMkC)
  have hElev' : ∀ i j : Fin 2,
      Kit.Weight.Bdd (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun i ↦ T.pl.Ufan k k i) n
        (fun s ↦
          inner ℝ (e i) ((Reg.siteD T.pl k s - (T.conjFactor k s * T.pl.Omega k s) •
            Layer.shearCLM (T.pl.xi k s) +
          (Mgrad T (k + 1) s - Mgrad T k s)) (e j))) (Icc ms b') := by
    intro i j
    have h1 := Kit.Weight.Bdd.add hmb ((hentC _ hMk1C i j).of_le htop0)
        ((hentC _ hMkC i j).neg.of_le htop0) (hMk1e i j)
      (fan_step_slow_aux_bdd_neg (hMke i j))
    have h2 := Kit.Weight.Bdd.add hmb ((hentC _ hEC0 i j).of_le htop0)
      (((hentC _ hMk1C i j).add (hentC _ hMkC i j).neg).of_le htop0) (hElev i j) h1
    refine (fan_step_slow_aux_bdd_congr h2 fun x _ ↦ ?_).mono le_rfl (le_of_eq (by ring)) hWk
    simp only [add_apply, sub_apply, inner_add_right, inner_sub_right]
    ring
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
  have hMkem : ∀ i j : Fin 2, Kit.Weight.Bdd (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun i ↦
      T.pl.Ufan (k - 1) k i) n
      (fun s ↦ inner ℝ (e i) ((Mgrad T k s) (e j))) (Icc ms b') := fun i j ↦
    (hfrm i j).mono le_rfl hψϖ3 hWm
  have hframe : ∀ s ∈ Icc ms b', unitVec (T.pl.xiN k s) = (-Real.sin (T.pl.tauTilt k s)) • e 0 +
      Real.cos (T.pl.tauTilt k s) • e 1 :=
    fun s hs ↦ (fan_frame T.pl k k s (hneJ k (by omega) s hs) (hneJ k (by omega) s hs) 0).1
  have hframeP : ∀ s ∈ Icc ms b', perp (unitVec (T.pl.xiN k s)) =
      (-Real.cos (T.pl.tauTilt k s)) • e 0 + (-Real.sin (T.pl.tauTilt k s)) • e 1 := by
    intro s hs; rw [hframe s hs]; exact (fan_step_slow_aux_pq_frame 0 (T.pl.tauTilt k s)).2.2
  have hτCk : ContDiffOn ℝ ∞ (T.pl.tauTilt k) (Icc ms b') := (hsmJ' k le_rfl).1
  have huC : ContDiffOn ℝ ∞ (fun s ↦ unitVec (T.pl.xiN k s)) (Icc ms b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦
        ((-Real.sin (T.pl.tauTilt k s)) • e 0 + Real.cos (T.pl.tauTilt k s) • e 1 : R2))
        (Icc ms b') :=
      (((Real.contDiff_sin.comp_contDiffOn hτCk).neg.smul contDiffOn_const).add
        ((Real.contDiff_cos.comp_contDiffOn hτCk).smul contDiffOn_const))
    exact h.congr hframe
  have hpC : ContDiffOn ℝ ∞ (fun s ↦ perp (unitVec (T.pl.xiN k s))) (Icc ms b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦ Jop (unitVec (T.pl.xiN k s))) (Icc ms b') :=
      Jop.contDiff.comp_contDiffOn huC
    exact h.congr fun s _ ↦ (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _).symm
  have hpairC : ∀ (X : ℝ → (R2 →L[ℝ] R2)), ContDiffOn ℝ ∞ X (Icc ms b') →
      ∀ (v w : ℝ → R2), ContDiffOn ℝ ∞ v (Icc ms b') →
      ContDiffOn ℝ ∞ w (Icc ms b') →
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (v s) (X s (w s))) (Icc ms b') :=
    fun X hX v w hv hw ↦ hv.inner ℝ (hX.clm_apply hw)
  have hsumC : ∀ (v w : ℝ → R2), ContDiffOn ℝ ∞ v (Icc ms b') → ContDiffOn ℝ ∞ w (Icc ms b') →
      ContDiffOn ℝ ∞ (fun s ↦ ∑ l' ∈ Finset.range k, inner ℝ (v s) ((Reg.siteD T.pl l' s) (w s)))
        (Icc ms b') := by
    intro v w hv hw
    refine ContDiffOn.sum fun l' hl' ↦ ?_
    have hl'k : l' ≤ k := by have := Finset.mem_range.1 hl'; omega
    exact hv.inner ℝ (((hsmJ' l' hl'k).2.2.2.1).clm_apply hw)
  have hτm : Kit.Weight.Bdd M (fun i ↦ T.pl.Ufan (k - 1) k i) n (T.pl.tauTilt k) (Icc ms b') :=
    fun m hm x hx ↦
    ((hτyoungm k (by omega) le_rfl) m hm x hx).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hM0 (hψle (k - 1) (by omega))) ((hWm.pos m).le))
  obtain ⟨bm_uu, bm_up, bm_pu, bm_pp⟩ :=
    fan_step_slow_aux_frameE (E := fun s ↦ Mgrad T k s) hmb hWm hWm0 hM0 hτCk
    (hentC _ hMkC) hτm hMkem
  have congW :=
    fun {F : ℝ} {f g : ℝ → ℝ} (hF : Kit.Weight.Bdd F (fun i ↦
        T.pl.Ufan (k - 1) k i) n f (Icc ms b'))
      (hfg : ∀ x ∈ Icc ms b', f x = g x) ↦ fan_step_slow_aux_bdd_congr hF hfg
  have addW :=
    fun {F G : ℝ} {f g : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc ms b'))
        (hg : ContDiffOn ℝ ∞ g (Icc ms b'))
      (hF : Kit.Weight.Bdd F (fun i ↦ T.pl.Ufan (k - 1) k i) n f (Icc ms b'))
      (hG : Kit.Weight.Bdd G (fun i ↦ T.pl.Ufan (k - 1) k i) n g (Icc ms b')) ↦
      Kit.Weight.Bdd.add hmb (hf.of_le htop0) (hg.of_le htop0) hF hG
  have hbuu' : Kit.Weight.Bdd (8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k,
      T.pl.varpiS l' + cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun i ↦ T.pl.Ufan (k - 1) k i) n (fun s ↦
        (∑ l' ∈ Finset.range k, inner ℝ (unitVec (T.pl.xiN k s))
          ((Reg.siteD T.pl l' s) (unitVec (T.pl.xiN k s)))
        + inner ℝ (unitVec (T.pl.xiN k s)) ((Mgrad T k s) (unitVec (T.pl.xiN k s))))) (Icc ms b') :=
    addW (hsumC _ _ huC huC) (hpairC _ hMkC _ _ huC huC) hbuu
      (congW bm_uu fun x hx ↦ by rw [hframe x hx])
  have hbup' : Kit.Weight.Bdd (8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k,
      T.pl.varpiS l' + cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun i ↦ T.pl.Ufan (k - 1) k i) n (fun s ↦
        (∑ l' ∈ Finset.range k, inner ℝ (unitVec (T.pl.xiN k s))
          ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN k s))))
        + inner ℝ (unitVec (T.pl.xiN k s))
          ((Mgrad T k s) (perp (unitVec (T.pl.xiN k s)))))) (Icc ms b') :=
    addW (hsumC _ _ huC hpC) (hpairC _ hMkC _ _ huC hpC) hbup (congW bm_up fun x hx ↦ by
      rw [hframeP x hx, hframe x hx])
  have hbpp' : Kit.Weight.Bdd (8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k,
      T.pl.varpiS l' + cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun i ↦ T.pl.Ufan (k - 1) k i) n (fun s ↦
        (∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.pl.xiN k s)))
          ((Reg.siteD T.pl l' s) (perp (unitVec (T.pl.xiN k s))))
        + inner ℝ (perp (unitVec (T.pl.xiN k s)))
          ((Mgrad T k s) (perp (unitVec (T.pl.xiN k s)))))) (Icc ms b') :=
    addW (hsumC _ _ hpC hpC) (hpairC _ hMkC _ _ hpC hpC) hbpp
      (congW bm_pp fun x hx ↦ by rw [hframeP x hx])
  have hbpu' : Kit.Weight.Bdd (2 * N ^ 2 * cE * ∑ l' ∈ Finset.range k, T.pl.sigmaFlat l' +
      cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun i ↦ T.pl.Ufan (k - 1) k i) n (fun s ↦
        (∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.pl.xiN k s)))
          ((Reg.siteD T.pl l' s) (unitVec (T.pl.xiN k s)))
        + inner ℝ (perp (unitVec (T.pl.xiN k s)))
          ((Mgrad T k s) (unitVec (T.pl.xiN k s))))) (Icc ms b') :=
    addW (hsumC _ _ hpC huC) (hpairC _ hMkC _ _ hpC huC) hbpu (congW bm_pu fun x hx ↦ by
      rw [hframeP x hx, hframe x hx])
  have hsumϖ : ∑ l' ∈ Finset.range k, T.pl.varpiS l' ≤ N * T.pl.varpiS k := by
    have hs1 := h10 0 k hk
    simp only [zero_add, pow_one] at hs1
    exact hs1.trans ((mul_le_mul_of_nonneg_right ((le_abs_self _).trans hC10N) (hϖ _).le).trans
      (mul_le_mul_of_nonneg_left (hϖmono (k - 1) k (by omega)) hN0))
  have hSR := (hT.state k hk).1
  have hA0 : 0 ≤ T.pl.Aflat 0 := (hSR.Aflat_pos 0 (Nat.zero_le _)).le
  have hσmono : T.pl.sigmaFlat (k - 1) ≤ T.pl.sigmaFlat k := by
    unfold TowerData.sigmaFlat
    apply Real.sqrt_le_sqrt
    have h1 := hArec k hk
    have h2 := hρ10 k hk
    have h3 : 0 ≤ T.pl.Aflat (k - 1) := (hSR.Aflat_pos (k - 1) (by omega)).le
    have hρ1 : (1 : ℝ) ≤ T.pl.rho k := le_trans (by norm_num) h2
    have h4 : T.pl.Aflat (k - 1) ≤ T.pl.Aflat k := by rw [h1]; exact le_mul_of_one_le_left h3 hρ1
    exact mul_le_mul_of_nonneg_left h4 hκ.le
  have hsumσ : ∑ l' ∈ Finset.range k, T.pl.sigmaFlat l' ≤ 2 * T.pl.sigmaFlat k :=
    (fan_step_slow_aux_sigma_sum T.pl hκ hA0 hArec hρ10 k hk).trans (by linarith)
  have hBR : 8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k, T.pl.varpiS l' ≤ cR * T.pl.varpiS k := by
    rw [hcR]
    calc 8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k, T.pl.varpiS l' ≤
          8 * N ^ 5 * cE * (N * T.pl.varpiS k) :=
          mul_le_mul_of_nonneg_left hsumϖ (by positivity)
      _ = 8 * N ^ 6 * cE * T.pl.varpiS k := by ring
  have hBA : T.pl.psi0 (k + 1) * (2 * N ^ 2 * cE * ∑ l' ∈ Finset.range k, T.pl.sigmaFlat l') ≤
      cA * T.pl.varpiS k := by
    rw [hcA]
    have h1 : T.pl.sigmaFlat k * T.pl.psi0 (k + 1) ≤ N * T.pl.varpiS k :=
      (hσ k).1.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCσN) (hϖ k).le)
    calc T.pl.psi0 (k + 1) * (2 * N ^ 2 * cE * ∑ l' ∈ Finset.range k, T.pl.sigmaFlat l')
        ≤ T.pl.psi0 (k + 1) * (2 * N ^ 2 * cE * (2 * T.pl.sigmaFlat k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumσ (by positivity)) (hψ k).le
      _ = 4 * N ^ 2 * cE * (T.pl.sigmaFlat k * T.pl.psi0 (k + 1)) := by ring
      _ ≤ 4 * N ^ 2 * cE * (N * T.pl.varpiS k) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * N ^ 3 * cE * T.pl.varpiS k := by ring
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
    calc cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) =
          cF * ((M / 3 * T.pl.psi0 (k + 1)) * T.pl.varpiS k) := by ring
      _ ≤ cF * (M * T.pl.varpiS k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (hϖ k).le) hcF0
      _ = cF * M * T.pl.varpiS k := by ring
  have hBR' : 8 * N ^ 5 * cE * ∑ l' ∈ Finset.range k,
      T.pl.varpiS l' + cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) ≤
      (cR + cF * M) * T.pl.varpiS k := by
    have e : (cR + cF * M) * T.pl.varpiS k = cR * T.pl.varpiS k + cF * M * T.pl.varpiS k := by ring
    rw [e]; exact add_le_add hBR heM
  have hBA' : T.pl.psi0 (k + 1) * (2 * N ^ 2 * cE * ∑ l' ∈ Finset.range k, T.pl.sigmaFlat l' +
      cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k)) ≤
      (cA + cF * M) * T.pl.varpiS k := by
    have h2 : T.pl.psi0 (k + 1) * (cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k)) ≤
        cF * M * T.pl.varpiS k := by
      have h0 : 0 ≤ cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) :=
        mul_nonneg hcF0 (mul_nonneg (mul_nonneg (by linarith) (hψ k).le) (hϖ k).le)
      exact (mul_le_of_le_one_left h0 (hψle k le_rfl)).trans heM
    rw [mul_add, show (cA + cF * M) * T.pl.varpiS k = cA * T.pl.varpiS k +
        cF * M * T.pl.varpiS k by ring]
    exact add_le_add hBA h2
  have hco := fan_step_slow_aux_coef_perturbed T.pl k (fun s ↦ T.conjFactor k s * T.pl.Omega k s)
      (fun s ↦ Mgrad T k s) (fun s ↦ Mgrad T (k + 1) s) hmb n hM1
    (abs_nonneg CM) (abs_nonneg Cσ) (add_nonneg hcR0 (mul_nonneg hcF0 hM0))
      (add_nonneg hcA0 (mul_nonneg hcF0 hM0))
    (add_nonneg hSw0 (mul_nonneg hcF0 (mul_nonneg (mul_nonneg (by linarith) (hψ k).le) (hϖ k).le)))
    (add_nonneg hSs0 (mul_nonneg hcF0 (mul_nonneg (mul_nonneg (by linarith) (hψ k).le) (hϖ k).le)))
    (hψ k) (hψle k le_rfl) (hϖ k) hWk hWk0 hUmono
    (fun i ↦ hshift k k k i le_rfl le_rfl) hBR' hBA' hσψ (hneJ k (by omega)) (hsmJ' k le_rfl).1
      (hsmJ' k le_rfl).2.1
    (fun l' hl' ↦ (hsmJ' l' hl').2.2.2.1) hEC' hMkC hbuu' hbup' hbpp' hbpu' hΩtk (hτoldk k le_rfl)
    hElev'
  dsimp only at hco
  obtain ⟨⟨hfC, hgC, hhC, hγC, hδC⟩, hf', hg', hh', hγr', hδr'⟩ := hco
  have hH'c : ((cA + cF * M) + 2 * (cR + cF * M)) * |CM| + M * |Cσ| + 3 * cF * M ≤ Hc := by
    rw [hHc]; linarith [mul_nonneg hcF0 hM0]
  have hmonoU : ∀ {F G : ℝ} {f : ℝ → ℝ},
      Kit.Weight.Bdd F (fun i ↦ T.pl.Ufan k k (i + 1)) n f (Icc ms b') → F ≤ G →
      Kit.Weight.Bdd G (fun i ↦ T.pl.Ufan k k (i + 1)) n f (Icc ms b') :=
    fun hF hle i hi x hx ↦ (hF i hi x hx).trans
      (mul_le_mul_of_nonneg_right hle (hWk.pos (i + 1)).le)
  have hf := hmonoU hf' hH'c; have hg := hmonoU hg' hH'c; have hh := hmonoU hh' hH'c
  have hγr := hmonoU hγr' hH'c; have hδr := hmonoU hδr' hH'c
  have hric := fan_step_slow_ring_s_unq_4_aux_riccati NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk ms
      b' hkm hbt le_rfl
  have hCsm :=
    (fan_step_slow_ring_s_unq_4_aux_pq_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk
        ms b' hkm hbt le_rfl).2.2.1
  have hB := hRic (fun i ↦ T.pl.Ufan k k i) hWk hWk0 ms b' hmb (T.pl.childC k) _ _ _
      hCsm hfC hgC hhC
    (fun t ht ↦ (hric t ht).2.2.1.congr_deriv (by ring)) (fun t ht ↦ (hric t ht).2.1) hf hg hh
  rw [hUeq] at hB
  have hWϖ : Kit.Weight.SubMult M (fun i ↦ T.pl.varpiS k ^ i) := hUeq ▸ hWk
  have hϖpos : ∀ i, 0 < T.pl.varpiS k ^ i := fun i ↦ pow_pos (hϖ k) i
  have hϖ0 : (1 : ℝ) ≤ T.pl.varpiS k ^ 0 := by rw [pow_zero]
  have hmono : ∀ {F G : ℝ} {m : ℕ} {f : ℝ → ℝ},
      Kit.Weight.Bdd F (fun i ↦ T.pl.varpiS k ^ i) m f (Icc ms b') → F ≤ G →
      Kit.Weight.Bdd G (fun i ↦ T.pl.varpiS k ^ i) m f (Icc ms b') :=
    fun hF hle i hi x hx ↦ (hF i hi x hx).trans (mul_le_mul_of_nonneg_right hle (hϖpos i).le)
  have hJI : ∀ t ∈ Icc ms b', t ∈ T.pl.I k ∧ t ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)) ∧
      t < T.pl.Tstar := fun t ht ↦
    ⟨⟨(hkm.trans_le ht.1).le, (ht.2.trans_lt hbt).le⟩, ⟨hkm.trans_le ht.1, ht.2.trans_lt hbt⟩,
      (ht.2.trans_lt hbt).trans (hSF.t_lt (k + 1))⟩
  have hmsI : ms ∈ T.pl.I k := (hJI ms ⟨le_rfl, hmb.le⟩).1
  have hdict := fun t (ht : t ∈ Icc ms b') ↦
      fanBridge_dict NStar Cr Cg K hK χ₀ hχ η T hT hCrle hcore k hk k hk le_rfl t (hJI t ht).1
  have hAflat : 0 < T.pl.Aflat k := (hdict ms ⟨le_rfl, hmb.le⟩).1
  have hApos : ∀ t ∈ Icc ms b', 0 < T.pl.Agrad k t := fun t ht ↦ by
    have h := (hdict t ht).2.2.1; linarith
  have hAms : 0 < T.pl.Agrad k ms := hApos ms ⟨le_rfl, hmb.le⟩
  have htorque : ∀ t ∈ Icc ms b',
      HasDerivWithinAt (T.pl.Omega k)
      (κc * T.pl.Agrad k t * Real.sin (T.pl.tauTilt k t) + EOm T k t) (Icc ms b') t := by
    intro t ht
    obtain ⟨-, hΩ', -⟩ := fan_ident_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk t
        (hJI t ht).2.1 (hJI t ht).2.2
    exact (hΩ' k hk le_rfl).hasDerivWithinAt
  have hslowI : ∀ t ∈ Icc ms b', T.pl.slow k t ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))) := by
    intro t ht
    unfold TowerData.slow
    have hc : 0 ≤ T.pl.psi0 (k + 1) * Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1))) :=
      mul_nonneg (hψ k).le (Real.sqrt_nonneg _)
    exact ⟨mul_nonneg hc (by rw [← hms]; linarith [ht.1]),
      mul_le_mul_of_nonneg_left (by rw [← hms]; linarith [ht.2, hbt.le]) hc⟩
  have hofslow : ∀ t, T.pl.ofSlow k (T.pl.slow k t) = t := by
    intro t
    have hne : T.pl.varpiS k ≠ 0 := (hϖ k).ne'
    have e : T.pl.slow k t = T.pl.varpiS k * (t - T.pl.manStart (k + 1)) := by
      unfold TowerData.slow TowerData.varpiS; ring
    rw [e]; unfold TowerData.ofSlow
    field_simp
    ring
  have hratio : ∀ t ∈ Icc ms b', T.pl.Agrad k t / T.pl.Agrad k ms ≤ 1.0015 := by
    intro t ht
    have h := (hT.slotbox k (T.pl.slow k t) (hslowI t ht)).1
    unfold TowerData.realEps1 at h
    rw [hofslow] at h
    have := (abs_le.1 h).2
    norm_num at this ⊢; linarith
  have hΦ0 : ∀ t ∈ Icc ms b', |(T.pl.Omega k t - T.pl.Omega k (T.pl.manStart (k + 1))) /
      Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1)))| ≤ |CL| := by
    intro t ht
    have h := hCL 0 (Nat.zero_le _) k (T.pl.slow k t) (hslowI t ht) 1 (Or.inr rfl)
    rw [iteratedDerivWithin_zero] at h
    have hz : T.pl.zOf k (T.pl.slow k t) 1 =
        (T.pl.Omega k t - T.pl.Omega k (T.pl.manStart (k + 1))) /
        Real.sqrt (κc * T.pl.Agrad k (T.pl.manStart (k + 1))) := by
      simp [TowerData.zOf, hofslow]
    rw [hz] at h
    exact h.trans (le_abs_self _)
  have hτϖ : Kit.Weight.Bdd (M * T.pl.psi0 (k + 1)) (fun i ↦ T.pl.varpiS k ^ i) n (T.pl.tauTilt k)
      (Icc ms b') := hUeq ▸ hτoldk k le_rfl
  have hlogAϖ : ∀ m, m + 1 ≤ n → ∀ y ∈ Icc ms b',
      |iteratedDerivWithin m (derivWithin (fun x ↦ Real.log (T.pl.Agrad k x)) (Icc ms b'))
          (Icc ms b') y| ≤ M * T.pl.varpiS k ^ (m + 1) := by
    intro m hm y hy
    have h := hlogAk k le_rfl m hm y hy
    have he : T.pl.Ufan k k (m + 1) = T.pl.varpiS k ^ (m + 1) := congrFun hUeq (m + 1)
    rw [he] at h; exact h
  have hkap := hKapR k hk k le_rfl ms b' hkm hmb hbt k hk le_rfl
  have hKϖ : Kit.Weight.Bdd CK (fun i ↦ T.pl.varpiS k ^ i) n
      (fun u ↦ kappaEff T k u - κc) (Icc ms b') :=
    hUeq ▸ hkap.2
  have htorque' : ∀ t ∈ Icc ms b', HasDerivWithinAt (T.pl.Omega k)
      ((κc + (kappaEff T k t - κc)) * T.pl.Agrad k t * Real.sin (T.pl.tauTilt k t)) (Icc ms b') t :=
    fun t ht ↦ (htorque t ht).congr_deriv (by unfold EOm; ring)
  have hEe : 2 ^ n * 1 * CK *
      (2 ^ n * 1 * (1.0015 * (2 ^ n * 1 * M + 1) ^ n) *
        (M * ((M + 1) * (2 ^ n * 1 * (M ^ 2 + 1) + 1) ^ n))) ≤
      2 ^ n * 1 * CK * (2 ^ n * 1 * (1.0015 * (2 ^ n * 1 * M + 1) ^ n) *
        (M * ((M + 1) * (2 ^ n * 1 * (M ^ 2 + 1) + 1) ^ n))) / κc * κc :=
    (div_mul_cancel₀ _ hκ.ne').ge
  obtain ⟨hr, hΦ⟩ := fan_step_slow_ring_s_unq_4_aux_PhiRe T.pl k hmb n (fun u ↦ kappaEff T k u - κc)
      hκ (hW1 k) (hϖ k) (hψ k) (hψle k le_rfl) hM0 hM0
    (abs_nonneg CL) (hsmJ' k le_rfl).1 (hsmJ' k le_rfl).2.2.1 hApos hAms htorque'
      (by positivity) hkap.1 hKϖ hEe
    hlogAϖ hτϖ hratio hΦ0
  have hE1 : Kit.Weight.Bdd (cr + |(-1 : ℝ)|) (fun i ↦ T.pl.varpiS k ^ i) n (fun t ↦
      T.pl.Agrad k t / T.pl.Agrad k ms - 1) (Icc ms b') := by
    have h := fan_step_slow_aux_bdd_add_const (c := (-1 : ℝ)) (hcr ▸ hr) hϖpos hϖ0
    exact fan_step_slow_aux_bdd_congr h fun x _ ↦ by ring
  have hΛ' : Kit.Weight.Bdd (((cA + cF * M) + 2 * (cR + cF * M)) * |CM| + M * |Cσ| + 3 * cF * M)
      (fun i ↦ T.pl.varpiS k ^ i) n (fun t ↦
        (T.pl.varpiS k)⁻¹ *
        -(((∑ l' ∈ Finset.range k,
          inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (unitVec (T.pl.xiN k t))) +
          inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T k t) (unitVec (T.pl.xiN k t))))) +
      inner ℝ (unitVec (T.pl.xiN k t))
        ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t) +
          (Mgrad T (k + 1) t - Mgrad T k t)) (unitVec (T.pl.xiN k t))) -
      (((∑ l' ∈ Finset.range k,
        inner ℝ (perp (unitVec (T.pl.xiN k t)))
        ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t)))) +
        inner ℝ (perp (unitVec (T.pl.xiN k t))) ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t)))))) +
      inner ℝ (perp (unitVec (T.pl.xiN k t)))
        ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t) +
          (Mgrad T (k + 1) t - Mgrad T k t)) (perp (unitVec (T.pl.xiN k t))))))) (Icc ms b') := by
    have htop : ((n : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast; exact le_top
    have h := Kit.Weight.Bdd.const_mul hmb (T.pl.varpiS k)⁻¹ (hgC.of_le htop) hg'
    intro m hm x hx
    have h1 := h m hm x hx
    dsimp only at h1
    have he : T.pl.Ufan k k (m + 1) = T.pl.varpiS k ^ (m + 1) := congrFun hUeq (m + 1)
    rw [he, abs_of_pos (inv_pos.2 (hϖ k))] at h1
    have hgen : ∀ c : ℝ, (T.pl.varpiS k)⁻¹ * c * T.pl.varpiS k ^ (m + 1) =
        c * T.pl.varpiS k ^ m := by
      intro c
      have hne : T.pl.varpiS k ≠ 0 := (hϖ k).ne'
      rw [pow_succ]; field_simp
    rw [hcF]
    exact h1.trans (le_of_eq (hgen _))
  have hτMk : Kit.Weight.Bdd M (fun i ↦ T.pl.Ufan k k i) n (T.pl.tauTilt k) (Icc ms b') :=
    fun m hm x hx ↦
    ((hτoldk k le_rfl) m hm x hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM0 (hψle k le_rfl)) ((hWk.pos m).le))
  obtain ⟨ak_uu, -, -, ak_pp⟩ :=
    fan_step_slow_aux_frameE (E := fun s ↦ Mgrad T (k + 1) s) hmb hWk hWk0 hM0 hτCk
    (hentC _ hMk1C) hτMk hMk1e
  have congK :=
    fun {F : ℝ} {f g : ℝ → ℝ} (hF : Kit.Weight.Bdd F (fun i ↦ T.pl.Ufan k k i) n f (Icc ms b'))
      (hfg : ∀ x ∈ Icc ms b', f x = g x) ↦ fan_step_slow_aux_bdd_congr hF hfg
  have rak_uu : Kit.Weight.Bdd (cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun i ↦ T.pl.Ufan k k i) n
      (fun s ↦ inner ℝ (unitVec (T.pl.xiN k s)) ((Mgrad T (k + 1) s) (unitVec (T.pl.xiN k s))))
        (Icc ms b') :=
    congK ak_uu fun x hx ↦ by rw [hframe x hx]
  have rak_pp : Kit.Weight.Bdd (cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun i ↦ T.pl.Ufan k k i) n
      (fun s ↦ inner ℝ (perp (unitVec (T.pl.xiN k s)))
        ((Mgrad T (k + 1) s) (perp (unitVec (T.pl.xiN k s))))) (Icc ms b') :=
    congK ak_pp fun x hx ↦ by rw [hframeP x hx]
  have hdiffC : ContDiffOn ℝ ∞ (fun s ↦
      inner ℝ (unitVec (T.pl.xiN k s)) ((Mgrad T (k + 1) s) (unitVec (T.pl.xiN k s))) -
      inner ℝ (perp (unitVec (T.pl.xiN k s)))
        ((Mgrad T (k + 1) s) (perp (unitVec (T.pl.xiN k s))))) (Icc ms b') :=
    (hpairC _ hMk1C _ _ huC huC).sub (hpairC _ hMk1C _ _ hpC hpC)
  have hdiff : Kit.Weight.Bdd (cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
      cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k))
      (fun i ↦ T.pl.Ufan k k i) n (fun s ↦
        inner ℝ (unitVec (T.pl.xiN k s)) ((Mgrad T (k + 1) s) (unitVec (T.pl.xiN k s))) -
      inner ℝ (perp (unitVec (T.pl.xiN k s)))
        ((Mgrad T (k + 1) s) (perp (unitVec (T.pl.xiN k s))))) (Icc ms b') :=
    congK (Kit.Weight.Bdd.add hmb ((hpairC _ hMk1C _ _ huC huC).of_le htop0)
      ((hpairC _ hMk1C _ _ hpC hpC).neg.of_le htop0) rak_uu
      (fan_step_slow_aux_bdd_neg rak_pp)) fun x _ ↦ by ring
  have hMlam0 := Kit.Weight.Bdd.const_mul hmb (T.pl.varpiS k)⁻¹ (hdiffC.of_le htop0) hdiff
  rw [hUeq] at hMlam0
  have hMlam : Kit.Weight.Bdd (cF * M) (fun i ↦ T.pl.varpiS k ^ i) n (fun s ↦ (T.pl.varpiS k)⁻¹ *
      (inner ℝ (unitVec (T.pl.xiN k s)) ((Mgrad T (k + 1) s) (unitVec (T.pl.xiN k s))) -
      inner ℝ (perp (unitVec (T.pl.xiN k s)))
        ((Mgrad T (k + 1) s) (perp (unitVec (T.pl.xiN k s)))))) (Icc ms b') := by
    intro m hm x hx
    refine (hMlam0 m hm x hx).trans (mul_le_mul_of_nonneg_right ?_ (hϖpos m).le)
    rw [abs_of_pos (inv_pos.2 (hϖ k))]
    have hne : T.pl.varpiS k ≠ 0 := (hϖ k).ne'
    have e1 : (T.pl.varpiS k)⁻¹ * (cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k) +
        cF * (M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k)) =
        cF * M * (2 / 3 * T.pl.psi0 (k + 1)) := by field_simp; ring
    rw [e1]
    have h23 : 2 / 3 * T.pl.psi0 (k + 1) ≤ 1 := by have := hψle k le_rfl; linarith
    exact mul_le_of_le_one_right (by positivity) h23
  have hΛC' : ContDiffOn ℝ ∞ (fun t ↦
      (T.pl.varpiS k)⁻¹ *
      -(((∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (unitVec (T.pl.xiN k t))) +
        inner ℝ (unitVec (T.pl.xiN k t)) ((Mgrad T k t) (unitVec (T.pl.xiN k t))))) +
      inner ℝ (unitVec (T.pl.xiN k t))
        ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t) +
          (Mgrad T (k + 1) t - Mgrad T k t)) (unitVec (T.pl.xiN k t))) -
      (((∑ l' ∈ Finset.range k,
        inner ℝ (perp (unitVec (T.pl.xiN k t)))
        ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t)))) +
        inner ℝ (perp (unitVec (T.pl.xiN k t))) ((Mgrad T k t) (perp (unitVec (T.pl.xiN k t)))))) +
      inner ℝ (perp (unitVec (T.pl.xiN k t)))
        ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t) +
          (Mgrad T (k + 1) t - Mgrad T k t)) (perp (unitVec (T.pl.xiN k t))))))) (Icc ms
        b') := contDiffOn_const.mul hgC
  have hΛCM : ContDiffOn ℝ ∞ (fun s ↦ (T.pl.varpiS k)⁻¹ *
      (inner ℝ (unitVec (T.pl.xiN k s)) ((Mgrad T (k + 1) s) (unitVec (T.pl.xiN k s))) -
      inner ℝ (perp (unitVec (T.pl.xiN k s)))
        ((Mgrad T (k + 1) s) (perp (unitVec (T.pl.xiN k s)))))) (Icc ms b') :=
    contDiffOn_const.mul hdiffC
  have hΛ : Kit.Weight.Bdd Hc (fun i ↦ T.pl.varpiS k ^ i) n (fun t ↦
      (T.pl.varpiS k)⁻¹ * -((∑ l' ∈ Finset.range k,
      inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (unitVec (T.pl.xiN k t)))) +
      inner ℝ (unitVec (T.pl.xiN k t))
        ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
          (unitVec (T.pl.xiN k t))) -
      ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.pl.xiN k t)))
        ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
      inner ℝ (perp (unitVec (T.pl.xiN k t)))
        ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
          (perp (unitVec (T.pl.xiN k t))))))) (Icc ms b') := by
    have h := Kit.Weight.Bdd.add hmb (hΛC'.of_le htop0) (hΛCM.of_le htop0) hΛ' hMlam
    refine hmono (fan_step_slow_aux_bdd_congr h fun x _ ↦ ?_) (le_of_eq (by rw [hHc]))
    simp only [add_apply, sub_apply, inner_add_right, inner_sub_right]
    ring
  have hgCfree : ContDiffOn ℝ ∞ (fun t ↦ -((∑ l' ∈ Finset.range k,
      inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (unitVec (T.pl.xiN k t)))) +
      inner ℝ (unitVec (T.pl.xiN k t))
        ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
          (unitVec (T.pl.xiN k t))) -
      ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.pl.xiN k t)))
        ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
      inner ℝ (perp (unitVec (T.pl.xiN k t)))
        ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
          (perp (unitVec (T.pl.xiN k t))))))) (Icc ms b') := by
    fun_prop
  have hAf4 : 0 < T.pl.Aflat4 (k + 1) := by
    have hI1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) :=
      ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self (k + 1))).le⟩
    have h :=
      (fanBridge_dict NStar Cr Cg K hK χ₀ hχ η T hT hCrle hcore (k + 1) hk1 (k + 1) hk1 le_rfl
          (T.pl.t (k + 1)) hI1).2.2.2.1
    linarith
  have hkq : ∀ s, T.pl.khat k s = -inner ℝ (T.pl.xiN (k + 1) s) (perp (unitVec (T.pl.xiN k s))) :=
    fan_step_slow_aux_alg_khat T.pl k
  have hkms : T.pl.khat k ms ≠ 0 := by
    have hq := (hric ms ⟨le_rfl, hmb.le⟩).1
    rw [hkq]; linarith
  have hρ1 : ∀ t ∈ Icc ms b', |T.pl.khat k t / T.pl.khat k ms - 1| ≤ 0.0015 := by
    intro t ht
    have h := (hT.slotbox k (T.pl.slow k t) (hslowI t ht)).2.2.1
    rw [fan_step_slow_aux_alg2_eps3 T.pl k (T.pl.slow k t) (hψ k).ne'
        (Real.sqrt_pos.2 (mul_pos hκ hAms)).ne'
      (Real.sqrt_pos.2 (mul_pos hκ hAf4)).ne', hofslow] at h
    exact h
  have hρsm :=
    (fan_step_slow_ring_s_unq_4_aux_pq_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore k hk
        ms b' hkm hbt le_rfl).2.2.2
  have hBn : Kit.Weight.Bdd RC (fun i ↦ T.pl.Ufan k k i) n (T.pl.childC k) (Icc ms b') :=
    fun m hm x hx ↦ (hUeq ▸ hB) m (by omega) x hx
  obtain ⟨hρB, hρinv, hρm1⟩ :=
    hRho (fun i ↦ T.pl.Ufan k k i) hWk hWk0 ms b' hmb (T.pl.psi0 (k + 1)) _ (T.pl.childC k) _ _
        hρsm hCsm hγC hδC
    (fun t ht ↦ (hric t ht).2.2.2.congr_deriv (by ring)) hBn hγr hδr hρ1
  rw [hUeq] at hρinv hρm1
  have htop : ((n : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast; exact le_top
  obtain ⟨hgUC, hgPC, hgU, hgP⟩ := hG k hk ms b' hkm hmb hbt le_rfl
  rw [hUeq] at hgU hgP
  have hM3ψϖ : M / 3 * T.pl.psi0 (k + 1) * T.pl.varpiS k ≤ M * T.pl.psi0 (k + 1) * T.pl.varpiS k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM3 (hψ k).le) (hϖ k).le
  have hMkeU : ∀ i j : Fin 2,
      Kit.Weight.Bdd (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun i ↦ T.pl.Ufan k k i) n
      (fun s ↦ inner ℝ (e i) ((Mgrad T k s) (e j))) (Icc ms b') :=
        fun i j ↦ (hMke i j).mono le_rfl hM3ψϖ hWk
  have hMk1eU : ∀ i j : Fin 2,
      Kit.Weight.Bdd (M * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun i ↦ T.pl.Ufan k k i) n
      (fun s ↦ inner ℝ (e i) ((Mgrad T (k + 1) s) (e j))) (Icc ms b') :=
        fun i j ↦ (hMk1e i j).mono le_rfl hM3ψϖ hWk
  rw [hUeq] at hMkeU hMk1eU
  obtain ⟨hE2', hη⟩ := fan_step_slow_ring_s_unq_4_aux_core2 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore
      hnode hsm k hk n hmb hbt hkm hWϖ (hϖ k) hofslow hCsm hρsm hρ1
    (hsmJ k le_rfl).2.1 hgCfree hgUC hgPC hgU hgP hB hΦ hΛ hρinv (hneJ k (by omega)) (hψ k)
      (hψle k le_rfl) hM1 hRC0 hτCk hτϖ hMkC hMk1C
    hMkeU hMk1eU
  exact ⟨hmono hB hKRC, hmono hΦ (by rw [hcΦ] at hKΦ; exact hKΦ), hmono hE1 hKr, hmono hΛ hKH,
      hmono hρm1 hK3, hmono hρinv hK2,
    hmono hE2' (by rw [hcE2] at hKE2; exact hKE2),
      hmono hη (by rw [hcη, hcM, hcΦ] at hKη; exact hKη)⟩

/-- The slow fan step at every stage: given time-derivative bounds on the rotation rates, tilts,
gradient errors, strain and steering, every slow-time derivative of the dressing errors and of the
first two state coordinates of stage `k` is bounded. -/
theorem fan_step_slow_ring (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (a : ℕ) (hfan : FanBoundsR T a)
    (hconj : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.conjFactor l') (Icc a' b') ∧
        ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd Mc (fun i ↦ T.pl.Ufan lam k i) (a + 1) (T.conjFactor l') (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) (a + 1)
          (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b'))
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
    (herr0' : (∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (fun s ↦
            Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Icc 0 (T.pl.t (k + 1)))) ∧
      ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
        ‖iteratedDerivWithin i (fun s ↦
            Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Ici 0) t'‖ ≤
          C * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 t' * T.pl.Ufan 0 k i)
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
    (∃ C : ℝ, ∀ k, ∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))),
      |iteratedDerivWithin (a + 1) (T.pl.realEps1 k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.pl.realEps2 k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.pl.realEps3 k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.pl.realLam k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C ∧
      |iteratedDerivWithin (a + 1) (T.pl.realEta k) (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C) ∧
    (∃ C : ℝ, ∀ k, ∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))), ∀ j : Fin 4, (j = 0 ∨ j = 1) →
      |iteratedDerivWithin (a + 2) (fun s' ↦ T.pl.zOf k s' j)
          (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ C) := by
  obtain ⟨⟨C₁, hb1⟩, ⟨C₂, hb2⟩⟩ := fan_step_slow_base_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore a
  obtain ⟨K₀, hcoreR⟩ := fan_step_slow_ring_s_unq_4_aux_core NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle
      hcore hnode hfan.smooth a hfan hconj htilt' hshear' hlogA' herr' herr0' hEpl'
      hstrue' hETL hETG hKap
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hκ := hT.kpos
  have hψ : ∀ m, 0 < T.pl.psi0 (m + 1) :=
    fun m ↦ ((SolutionConstruction.fan_currency NStar T.pl hT.toCore).2.2.1 m).1
  have hpack : ∀ k, 1 ≤ k →
      (∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))),
        |iteratedDerivWithin (a + 1) (T.pl.realEps1 k)
            (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ K₀ ∧
        |iteratedDerivWithin (a + 1) (T.pl.realEps2 k)
            (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ K₀ ∧
        |iteratedDerivWithin (a + 1) (T.pl.realEps3 k)
            (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ K₀ ∧
        |iteratedDerivWithin (a + 1) (T.pl.realLam k)
            (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ K₀ ∧
        |iteratedDerivWithin (a + 1) (T.pl.realEta k)
            (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ K₀) ∧
      (∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))), ∀ j : Fin 4, (j = 0 ∨ j = 1) →
        |iteratedDerivWithin (a + 2) (fun s' ↦ T.pl.zOf k s' j)
            (Icc 0 (T.pl.slow k (T.pl.t (k + 1)))) s| ≤ K₀) := by
    intro k hk
    obtain ⟨hmt, hkm, hϖ, hofI, _, _⟩ :=
      fan_step_slow_ring_s_unq_4_aux_stagefacts NStar Cr Cg K hK χ₀ hχ η T hT k hk
    obtain ⟨⟨hξk, hξk1, huC, hpC⟩, ⟨hCC, hkhC, hρC⟩, ⟨hτC, hΩC, hAC, -⟩,
        ⟨hsD, hDk, hDk1, hGC⟩, hrawC, hnz⟩ :=
      fan_step_slow_ring_s_unq_4_aux_smooth_closed NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore hnode
        hfan.smooth k hk
    obtain ⟨hΛC, hLam⟩ := fan_step_slow_ring_s_unq_4_aux_lam_slow NStar Cr Cg K hK χ₀ hχ η T hT hΘ
        hcore hnode hfan.smooth k hk
    obtain ⟨hz0, hz1, he1, -⟩ := fan_step_slow_aux_compose T.pl k
    set ms := T.pl.manStart (k + 1)
    set Jc := Icc ms (T.pl.t (k + 1))
    have hk1 : 1 ≤ k + 1 := by omega
    have hmsI : ms ∈ T.pl.I k := ⟨hkm.le, hmt.le⟩
    have hAms : 0 < T.pl.Agrad k ms := by
      have h := fanBridge_dict NStar Cr Cg K hK χ₀ hχ η T hT hCrle hcore k hk k hk le_rfl ms hmsI;
          linarith [h.1, h.2.2.1]
    have hAf4 : 0 < T.pl.Aflat4 (k + 1) := by
      have hI1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) :=
        ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self (k + 1))).le⟩
      have h :=
        (fanBridge_dict NStar Cr Cg K hK χ₀ hχ η T hT hCrle hcore (k + 1) hk1 (k + 1) hk1 le_rfl
            (T.pl.t (k + 1)) hI1).2.2.2.1
      linarith
    have hkms : T.pl.khat k ms ≠ 0 := (hnz ms ⟨le_rfl, hmt.le⟩).2.2.2
    have hρne : ∀ t ∈ Jc, T.pl.khat k t / T.pl.khat k ms ≠ 0 :=
      fun t ht ↦ div_ne_zero (hnz t ht).2.2.2 hkms
    have hrow := fun b' (hmb : ms < b') (hbt : b' < T.pl.t (k + 1)) ↦ hcoreR k hk b' hmb hbt
    have hslow := fun (F f : ℝ → ℝ) (hfF : ∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))),
        f s = F (T.pl.ofSlow k s)) (hF : ContDiffOn ℝ ∞ F Jc)
      (i : ℕ) (hB : ∀ b', ms < b' → b' < T.pl.t (k + 1) →
        ∀ t ∈ Icc ms b', |iteratedDerivWithin i F (Icc ms b') t| ≤ K₀ * T.pl.varpiS k ^ i) ↦
      fan_step_slow_aux_slowify T.pl k hϖ hmt F f hfF hF i K₀ hB
    have r1 := hslow (fun t ↦ T.pl.Agrad k t / T.pl.Agrad k ms - 1) (T.pl.realEps1 k)
        (fun s _ ↦ he1 s)
      ((hAC.div_const _).sub contDiffOn_const) (a + 1) (fun b' hmb hbt t ht ↦ by
        have h := (hrow b' hmb hbt).2.2.1; exact h (a + 1) le_rfl t ht)
    have r3 := hslow (fun t ↦ T.pl.khat k t / T.pl.khat k ms - 1) (T.pl.realEps3 k) (fun s _ ↦
        fan_step_slow_aux_alg2_eps3 T.pl k s (hψ k).ne' (Real.sqrt_pos.2 (mul_pos hκ hAms)).ne'
          (Real.sqrt_pos.2 (mul_pos hκ hAf4)).ne')
      (hρC.sub contDiffOn_const) (a + 1) (fun b' hmb hbt t ht ↦ by
        have h := (hrow b' hmb hbt).2.2.2.2.1; exact h (a + 1) (by omega) t ht)
    have r4 := hslow _ (T.pl.realLam k) hLam hΛC (a + 1) (fun b' hmb hbt t ht ↦ by
        have h := (hrow b' hmb hbt).2.2.2.1; exact h (a + 1) le_rfl t ht)
    have hgUC : ContDiffOn ℝ ∞ (fun t ↦
        inner ℝ (unitVec (T.pl.xiN k t)) (T.pl.Glt (k + 1) t) / T.pl.Agrad k ms) Jc :=
      (huC.inner ℝ hGC).div_const _
    have hgPC : ContDiffOn ℝ ∞ (fun t ↦
        inner ℝ (perp (unitVec (T.pl.xiN k t))) (T.pl.Glt (k + 1) t) /
        (T.pl.psi0 (k + 1) * T.pl.Agrad k ms)) Jc :=
      (hpC.inner ℝ hGC).div_const _
    have hE2C : ContDiffOn ℝ ∞ (fun t ↦
        -((inner ℝ (unitVec (T.pl.xiN k t)) (T.pl.Glt (k + 1) t) / T.pl.Agrad k ms) +
        T.pl.childC k t * (inner ℝ (perp (unitVec (T.pl.xiN k t))) (T.pl.Glt (k + 1) t) /
          (T.pl.psi0 (k + 1) * T.pl.Agrad k ms))) *
        (T.pl.khat k t / T.pl.khat k ms)⁻¹ - 1) Jc :=
      ((hgUC.add (hCC.mul hgPC)).neg.mul (hρC.inv hρne)).sub contDiffOn_const
    have r2 := hslow _ (T.pl.realEps2 k) (fun s hs ↦ by
        have ht := hofI s hs
        obtain ⟨hw, -, -, hkt⟩ := hnz _ ht
        rw [fan_step_slow_aux_alg2_eps2 T.pl k s hκ hw hkt hkms (hψ k).ne' hAf4 hAms]
        have hgen : ∀ (gu gp C ρ A ψ : ℝ), A ≠ 0 → ψ ≠ 0 → ρ ≠ 0 →
            -(gu + C * gp / ψ) / (A * ρ) - 1 = -(gu / A + C * (gp / (ψ * A))) * ρ⁻¹ - 1 := by
          intro gu gp C ρ A ψ hA hψ' hρ; field_simp
        exact hgen _ _ _ _ _ _ hAms.ne' (hψ k).ne' (hρne _ ht)) hE2C (a +
              1) (fun b' hmb hbt t ht ↦ by
        have h := (hrow b' hmb hbt).2.2.2.2.2.2.1; exact h (a + 1) le_rfl t ht)
    have hΦC : ContDiffOn ℝ ∞ (fun t ↦
        (T.pl.Omega k t - T.pl.Omega k ms) / Real.sqrt (κc * T.pl.Agrad k ms)) Jc :=
      (hΩC.sub contDiffOn_const).div_const _
    have hηC : ContDiffOn ℝ ∞ (fun t ↦
        T.pl.psi0 (k + 1) * (fun t ↦
          ((-(inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (T.pl.xiN k t))) -
            inner ℝ (T.pl.Dlt k t (T.pl.xiN (k + 1) t)) (T.pl.xiN k t)) *
              inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) -
          inner ℝ (T.pl.xiN (k + 1) t) (T.pl.xiN k t) *
            (inner ℝ (T.pl.xiN (k + 1) t) (T.pl.Dlt (k + 1) t (perp (T.pl.xiN k t))) -
            inner ℝ (T.pl.Dlt k t (perp (T.pl.xiN (k + 1) t))) (T.pl.xiN k t))) /
          inner ℝ (perp (T.pl.xiN (k + 1) t)) (T.pl.xiN k t) ^ 2) t / T.pl.varpiS k -
        (T.pl.Omega k t - T.pl.Omega k ms) / Real.sqrt (κc * T.pl.Agrad k ms) -
          (fun t ↦ (T.pl.varpiS k)⁻¹ *
            -((∑ l' ∈ Finset.range k,
              inner ℝ (unitVec (T.pl.xiN k t)) ((Reg.siteD T.pl l' t) (unitVec (T.pl.xiN k t)))) +
        inner ℝ (unitVec (T.pl.xiN k t))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (unitVec (T.pl.xiN k t))) -
        ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl l' t) (perp (unitVec (T.pl.xiN k t))))) +
        inner ℝ (perp (unitVec (T.pl.xiN k t)))
          ((Reg.siteD T.pl k t - (T.conjFactor k t * T.pl.Omega k t) • Layer.shearCLM (T.pl.xi k t))
            (perp (unitVec (T.pl.xiN k t))))))) t * T.pl.childC k t) Jc :=
      ((((contDiffOn_const (c := T.pl.psi0 (k + 1))).mul hrawC).div_const _).sub hΦC).sub
        (hΛC.mul hCC)
    have r5 := hslow _ (T.pl.realEta k) (fun s hs ↦ by
        unfold TowerData.realEta
        rw [hLam s hs, fan_step_slow_aux_rawLab_eq]) hηC (a + 1) (fun b' hmb hbt t ht ↦ by
        have h := (hrow b' hmb hbt).2.2.2.2.2.2.2; exact h (a + 1) le_rfl t ht)
    have rC := hslow (T.pl.childC k) (fun s ↦ T.pl.zOf k s 0) (fun s _ ↦ hz0 s) hCC (a + 2)
        (fun b' hmb hbt t ht ↦ by
        have h := (hrow b' hmb hbt).1; exact h (a + 2) le_rfl t ht)
    have rΦ := hslow _ (fun s ↦ T.pl.zOf k s 1) (fun s _ ↦ hz1 s) hΦC (a + 2)
        (fun b' hmb hbt t ht ↦ by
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
end Ring
end EulerBlowup
