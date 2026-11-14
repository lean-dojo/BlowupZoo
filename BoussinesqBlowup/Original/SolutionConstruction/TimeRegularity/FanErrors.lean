/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanKit.WeightedBounds
import BoussinesqBlowup.Original.TowerEstimates.TheoremR.Rates.ScheduleSizes

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanErrors.StructGauge

/-!
# Error rows of the fan for the exceptional layers

Bounds the time derivatives of the errors of the site velocity gradient, the site temperature
gradient and the cross shear for the finitely many exceptional layers, the ones that cannot afford
the order (`fan_err_exceptional_aux_D`, `fan_err_exceptional_aux_G`,
`fan_err_exceptional_aux_cross`). Together these give `fan_err_exceptional`, in the same form as
`fan_err_rows`. The gauge `LayersStructGauge` and `fan_err_rows` are in
`BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanErrors.StructGauge`.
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

/-- Weighted bounds on `sin (2 tauTilt)` and `cos (2 tauTilt)` read off the fan bounds. -/
private theorem fan_err_exceptional_aux_read (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (a : ℕ) (hfan : FanBounds T a)
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i)
    (hshear' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.Omega l) (Ici 0) t'| ≤ C * T.sigmaFlat l * T.Ufan l k i) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, 1 ≤ k → ∀ l', l' ≤ k → ∀ a' b', T.t k < a' → a' < b' → b' < T.t (k + 1) →
      Kit.Weight.SubMult M (fun i ↦ T.Ufan l' k i) ∧ 1 ≤ T.Ufan l' k 0 ∧
      (∀ y ∈ Icc a' b', T.xiN l' y ≠ 0) ∧
      ContDiffOn ℝ ∞ (T.tauTilt l') (Icc a' b') ∧ ContDiffOn ℝ ∞ (T.Omega l') (Icc a' b') ∧
      ContDiffOn ℝ ∞ (T.Agrad l') (Icc a' b') ∧ ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc a' b') ∧
      Kit.Weight.Bdd (M * T.psi0 (l' + 1)) (fun i ↦ T.Ufan l' k i) (a + 1)
          (T.tauTilt l') (Icc a' b') ∧
      Kit.Weight.Bdd (M * T.sigmaFlat l') (fun i ↦ T.Ufan l' k i) (a + 1) (T.Omega l') (Icc a' b') ∧
      Kit.Weight.Bdd M (fun i ↦ T.Ufan l' k i) (a + 1) (fun x ↦
          Real.sin (T.tauTilt l' x)) (Icc a' b') ∧
      Kit.Weight.Bdd M (fun i ↦ T.Ufan l' k i) (a + 1) (fun x ↦
          Real.cos (T.tauTilt l' x)) (Icc a' b') ∧
      Kit.Weight.Bdd M (fun i ↦ T.Ufan l' k i) (a + 1) (fun x ↦
          Real.sin (2 * T.tauTilt l' x)) (Icc a' b') ∧
      Kit.Weight.Bdd M (fun i ↦ T.Ufan l' k i) (a + 1) (fun x ↦ Real.cos (2 * T.tauTilt l' x))
          (Icc a' b') := by
  have hcur := fan_currency NStar T hT.toCore
  obtain ⟨M₀, hM₀1, hkit⟩ := fan_kit NStar Cg hNuni T hT a hfan hcur
  obtain ⟨hψmono, -, hpos3, -, -, -, hUsum, -, -, -, -, -⟩ := hcur
  obtain ⟨Cτ, hCτ⟩ := htilt'
  obtain ⟨CΩ, hCΩ⟩ := hshear'
  have hSF := staircase_facts NStar Cg T hT
  set Cτ' : ℝ := max Cτ 0
  set CΩ' : ℝ := max CΩ 0
  have hCτ'0 : 0 ≤ Cτ' := le_max_right _ _
  have hCΩ'0 : 0 ≤ CΩ' := le_max_right _ _
  set Fτ : ℝ := 2 * Cτ' * T.psi0 1 with hFτ
  have hψ1 : 0 < T.psi0 1 := (hpos3 0).1
  have hFτ0 : 0 ≤ Fτ := by rw [hFτ]; positivity
  have hM₀0 : 0 ≤ M₀ := by linarith
  set Csc : ℝ := (Fτ + 1) * (2 ^ (a + 1) * M₀ * (Fτ ^ 2 + 1) + 1) ^ (a + 1) with hCsc
  have hCsc0 : 0 ≤ Csc := by rw [hCsc]; positivity
  set M : ℝ := M₀ + Cτ' + CΩ' + (Fτ + 1) * Csc with hMdef
  have hFC0 : 0 ≤ (Fτ + 1) * Csc := by positivity
  have hM1 : 1 ≤ M := by rw [hMdef]; linarith
  have hMM₀ : M₀ ≤ M := by rw [hMdef]; linarith
  refine ⟨M, hM1, fun k hk l' hl' a' b' ha' hab' hb' ↦ ?_⟩
  have htk0 : 0 ≤ T.t k := by
    have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; exact this
  set a₀ : ℝ := (T.t k + a') / 2 with ha₀
  set b₀ : ℝ := (b' + T.t (k + 1)) / 2 with hb₀
  have ha₀k : T.t k < a₀ := by rw [ha₀]; linarith
  have ha₀a : a₀ < a' := by rw [ha₀]; linarith
  have hbb₀ : b' < b₀ := by rw [hb₀]; linarith
  have hb₀k : b₀ < T.t (k + 1) := by rw [hb₀]; linarith
  have ha₀0 : 0 ≤ a₀ := by linarith
  obtain ⟨_, hsm0, -, -, -⟩ := hkit k hk l' hl' a₀ b₀ ha₀k (by linarith) hb₀k
  obtain ⟨hxi, hsm, hSub, hU0, -⟩ := hkit k hk l' hl' a' b' ha' hab' hb'
  obtain ⟨hτs0, hΩs0, -, -, -⟩ := hsm0 l' hl'
  obtain ⟨hτs, hΩs, hAs, hDs, -⟩ := hsm l' hl'
  have hIco : ∀ x ∈ Icc a' b', x ∈ Ico (T.t k) (T.t (k + 1)) := fun x hx ↦
    ⟨(ha₀k.trans ha₀a).le.trans hx.1, lt_of_le_of_lt hx.2 (hbb₀.trans hb₀k)⟩
  have hSubM : Kit.Weight.SubMult M (fun i ↦ T.Ufan l' k i) :=
    ⟨hSub.pos, fun m n ↦ (hSub.mul_le m n).trans (mul_le_mul_of_nonneg_right hMM₀ (hSub.pos _).le)⟩
  have hWnn : ∀ i, 0 ≤ T.Ufan l' k i := fun i ↦ (hSub.pos i).le
  have hψl : 0 < T.psi0 (l' + 1) := (hpos3 l').1
  have hσl : 0 < T.sigmaFlat l' := (hpos3 l').2.2
  have hFl : 0 ≤ Cτ' * T.psi0 (l' + 1) := by positivity
  have hτB : Kit.Weight.Bdd (Cτ' * T.psi0 (l' + 1)) (fun i ↦ T.Ufan l' k i) (a + 1) (T.tauTilt l')
      (Icc a' b') := by
    refine fan_kit_aux_read hτs0 ha₀0 ha₀a hab' hbb₀ fun i hi x hx ↦ ?_
    have h := hCτ i hi k hk l' hl' x (hIco x hx)
    rw [← hUsum l' k i hl'] at h
    calc |iteratedDerivWithin i (T.tauTilt l') (Ici 0) x| ≤
          Cτ * (T.psi0 (l' + 1) * T.Ufan l' k i) := h
      _ ≤ Cτ' * (T.psi0 (l' + 1) * T.Ufan l' k i) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hψl.le (hWnn i))
      _ = Cτ' * T.psi0 (l' + 1) * T.Ufan l' k i := by ring
  have hΩB : Kit.Weight.Bdd (CΩ' * T.sigmaFlat l') (fun i ↦ T.Ufan l' k i) (a + 1) (T.Omega l')
      (Icc a' b') := by
    refine fan_kit_aux_read hΩs0 ha₀0 ha₀a hab' hbb₀ fun i hi x hx ↦ ?_
    have h := hCΩ i hi k hk l' hl' x (hIco x hx)
    calc |iteratedDerivWithin i (T.Omega l') (Ici 0) x| ≤ CΩ * T.sigmaFlat l' * T.Ufan l' k i := h
      _ ≤ CΩ' * T.sigmaFlat l' * T.Ufan l' k i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hσl.le) (hWnn i)
  have hψle : T.psi0 (l' + 1) ≤ T.psi0 1 := by cas
  have hFlle : Cτ' * T.psi0 (l' + 1) ≤ Fτ := by rw [hFτ]; nlinarith
  have h2Flle : 2 * (Cτ' * T.psi0 (l' + 1)) ≤ Fτ := by rw [hFτ]; nlinarith
  obtain ⟨hsin, hcos⟩ := fan_kit_aux_sincos hab' hSub hU0 hτs hFl (a + 1) hτB
  have hcm := fan_kit_aux_cmono (a + 1) hM₀0 hFl hFlle
  have h2τB : Kit.Weight.Bdd (2 * (Cτ' * T.psi0 (l' + 1))) (fun i ↦ T.Ufan l' k i) (a + 1)
      (fun x ↦ 2 * T.tauTilt l' x) (Icc a' b') := by
    have h := hτB.const_mul hab' 2 (hτs.of_le (by exact_mod_cast le_top))
    rwa [show |(2 : ℝ)| = 2 by norm_num] at h
  have h2τs : ContDiffOn ℝ ∞ (fun x ↦ 2 * T.tauTilt l' x) (Icc a' b') := contDiffOn_const.mul hτs
  obtain ⟨hsin2, hcos2⟩ := fan_kit_aux_sincos hab' hSub hU0 h2τs (by positivity) (a + 1) h2τB
  have hcm2 :=
    fan_kit_aux_cmono (a + 1) hM₀0 (by positivity : 0 ≤ 2 * (Cτ' * T.psi0 (l' + 1))) h2Flle
  have hmonoF : ∀ {F F' : ℝ} {f : ℝ → ℝ},
      Kit.Weight.Bdd F (fun i ↦ T.Ufan l' k i) (a + 1) f (Icc a' b') → F ≤ F' →
      Kit.Weight.Bdd F' (fun i ↦ T.Ufan l' k i) (a + 1) f (Icc a' b') :=
        fun h hF ↦ h.mono le_rfl hF hSub
  have hsz1 : Cτ' * T.psi0 (l' + 1) *
      ((Cτ' * T.psi0 (l' + 1) + 1) *
        (2 ^ (a + 1) * M₀ * ((Cτ' * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ (a + 1)) ≤ M := by
    calc _ ≤ Fτ * Csc := mul_le_mul hFlle hcm (by positivity) hFτ0
      _ ≤ (Fτ + 1) * Csc := mul_le_mul_of_nonneg_right (by linarith) hCsc0
      _ ≤ M := by rw [hMdef]; linarith
  have hsz2 : (Cτ' * T.psi0 (l' + 1) + 1) *
      (2 ^ (a + 1) * M₀ * ((Cτ' * T.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ (a + 1) ≤ M := by
    calc _ ≤ Csc := hcm
      _ ≤ (Fτ + 1) * Csc := le_mul_of_one_le_left hCsc0 (by linarith)
      _ ≤ M := by rw [hMdef]; linarith
  have hsz3 : 2 * (Cτ' * T.psi0 (l' + 1)) * ((2 * (Cτ' * T.psi0 (l' + 1)) + 1) *
      (2 ^ (a + 1) * M₀ * ((2 * (Cτ' * T.psi0 (l' + 1))) ^ 2 + 1) + 1) ^ (a + 1)) ≤ M := by
    calc _ ≤ Fτ * Csc := mul_le_mul h2Flle hcm2 (by positivity) hFτ0
      _ ≤ (Fτ + 1) * Csc := mul_le_mul_of_nonneg_right (by linarith) hCsc0
      _ ≤ M := by rw [hMdef]; linarith
  have hsz4 : ((2 * (Cτ' * T.psi0 (l' + 1))) + 1) *
      (2 ^ (a + 1) * M₀ * ((2 * (Cτ' * T.psi0 (l' + 1))) ^ 2 + 1) + 1) ^ (a + 1) ≤ M := by
    calc _ ≤ Csc := hcm2
      _ ≤ (Fτ + 1) * Csc := le_mul_of_one_le_left hCsc0 (by linarith)
      _ ≤ M := by rw [hMdef]; linarith
  refine ⟨hSubM, hU0, hxi l' (by omega), hτs, hΩs, hAs, hDs, ?_, ?_, hmonoF hsin hsz1,
      hmonoF hcos hsz2,
    hmonoF hsin2 hsz3, hmonoF hcos2 hsz4⟩
  · exact hmonoF hτB (mul_le_mul_of_nonneg_right (by rw [hMdef]; linarith) hψl.le)
  · exact hmonoF hΩB (mul_le_mul_of_nonneg_right (by rw [hMdef]; linarith) hσl.le)

/-- Weighted bounds on the entries of an exceptional layer's site velocity gradient. -/
private theorem fan_err_exceptional_aux_crude (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (a : ℕ) (hfan : FanBounds T a)
    (n : ℕ) (hsites : LayersStructGauge Cg T n) (l' : ℕ) (hl1 : 1 ≤ l') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, l' ≤ k → ∀ a' b', T.t k < a' → a' < b' → b' < T.t (k + 1) → ∀ p q : Fin 2,
      Kit.Weight.Bdd C (fun i ↦ T.Ufan l' k i) (n + 1) (fun t ↦
        inner ℝ (e p) (Reg.siteD T l' t (e q))) (Icc a' b') := by
  obtain ⟨K, -, hlay⟩ := hsites
  obtain ⟨L, Ls, -, -, -, hrows⟩ := hlay l' hl1
  have hSF := staircase_facts NStar Cg T hT
  have hFS := fan_sched NStar T hT.toCore
  have hcur := fan_currency NStar T hT.toCore
  obtain ⟨M₀, -, hkit⟩ := fan_kit NStar Cg hNuni T hT a hfan hcur
  obtain ⟨C₁, hC₁0, hC₁⟩ := fan_kit_aux_finmax
    (fun j C ↦ j ≤ n + 1 → ∀ t ∈ Ico 0 T.Tstar, T.tIn l' < t →
      ‖iteratedDerivWithin j (Reg.siteD T l') (Ici 0) t‖ ≤ C)
    (fun j C C' hCC' h hj t ht htin ↦ (h hj t ht htin).trans hCC')
    (fun j ↦ by
      by_cases hj : j ≤ n + 1
      · obtain ⟨C, hC⟩ := hrows.siteCrude j hj
        exact ⟨C, fun _ t ht htin ↦ (hC t ht htin).2⟩
      · exact ⟨0, fun h ↦ absurd h hj⟩) (n + 1)
  have hϖ : 0 < T.varpiS l' := (hFS.pos l').2
  set c : ℝ := (max 1 (T.varpiS l')⁻¹) ^ (n + 1) with hcdef
  have hc1 : 1 ≤ c := one_le_pow₀ (le_max_left _ _)
  refine ⟨C₁ * c, by positivity, fun k hlk a' b' ha' hab' hb' p q ↦ ?_⟩
  have hk : 1 ≤ k := hl1.trans hlk
  have htk0 : 0 ≤ T.t k := by
    have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; exact this
  set a₀ : ℝ := (T.t k + a') / 2 with ha₀
  set b₀ : ℝ := (b' + T.t (k + 1)) / 2 with hb₀
  have ha₀k : T.t k < a₀ := by rw [ha₀]; linarith
  have ha₀a : a₀ < a' := by rw [ha₀]; linarith
  have hbb₀ : b' < b₀ := by rw [hb₀]; linarith
  have hb₀k : b₀ < T.t (k + 1) := by rw [hb₀]; linarith
  have ha₀0 : 0 ≤ a₀ := by linarith
  obtain ⟨-, hsm0, -, -, -⟩ := hkit k hk l' hlk a₀ b₀ ha₀k (by linarith) hb₀k
  obtain ⟨-, -, -, hDs0, -⟩ := hsm0 l' hlk
  have hEs0 : ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (e p) (Reg.siteD T l' t (e q))) (Icc a₀ b₀) := by
    have : (fun t ↦ inner ℝ (e p) (Reg.siteD T l' t (e q))) =
        fun t ↦ ((innerSL ℝ (e p : R2)).comp (ContinuousLinearMap.apply ℝ R2 (e q)))
          (Reg.siteD T l' t) := by
      rfl
    rw [this]; exact (ContinuousLinearMap.contDiff _).comp_contDiffOn hDs0
  have hUc : ∀ i ≤ n + 1, 1 ≤ c * T.Ufan l' k i := by
    intro i hi
    have hUi : T.varpiS l' ^ i ≤ T.Ufan l' k i := hFS.U_own l' k i hlk
    have h1 : 1 ≤ (max 1 (T.varpiS l')⁻¹) * T.varpiS l' := by
      calc (1 : ℝ) = (T.varpiS l')⁻¹ * T.varpiS l' := by field_simp
        _ ≤ (max 1 (T.varpiS l')⁻¹) * T.varpiS l' :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hϖ.le
    have h2 : 1 ≤ ((max 1 (T.varpiS l')⁻¹) * T.varpiS l') ^ i := one_le_pow₀ h1
    rw [mul_pow] at h2
    have h3 : (max 1 (T.varpiS l')⁻¹) ^ i ≤ c := by
      rw [hcdef]; exact pow_le_pow_right₀ (le_max_left _ _) hi
    calc (1 : ℝ) ≤ (max 1 (T.varpiS l')⁻¹) ^ i * T.varpiS l' ^ i := h2
      _ ≤ c * T.Ufan l' k i := mul_le_mul h3 hUi (pow_nonneg hϖ.le i) (by linarith)
  refine fan_kit_aux_read hEs0 ha₀0 ha₀a hab' hbb₀ fun i hi x hx ↦ ?_
  have hx0 : 0 ≤ x := htk0.trans ((ha₀k.trans ha₀a).le.trans hx.1)
  have hxT : x < T.Tstar := (lt_of_le_of_lt hx.2 (hbb₀.trans hb₀k)).trans (hSF.t_lt (k + 1))
  have hxin : T.tIn l' < x := by
    have h1 : T.tIn l' ≤ T.t k := by
      change T.t (l' - 1) ≤ T.t k; exact hSF.t_strictMono.monotone (by omega)
    exact lt_of_le_of_lt h1 (ha₀k.trans (lt_of_lt_of_le ha₀a hx.1))
  have hcd : ContDiffWithinAt ℝ i (Reg.siteD T l') (Ici 0) x :=
    (fan_err_exceptional_aux_cdwa hDs0 (lt_of_lt_of_le ha₀a hx.1) (lt_of_le_of_lt hx.2 hbb₀)).of_le
      (by exact_mod_cast le_top)
  have hent := fan_kit_aux_entry (uniqueDiffOn_Ici 0) (show x ∈ Ici (0 : ℝ) from hx0) hcd p q
  have hcr := hC₁ i hi hi x ⟨hx0, hxT⟩ hxin
  calc |iteratedDerivWithin i (fun t ↦ inner ℝ (e p) (Reg.siteD T l' t (e q))) (Ici 0) x|
      ≤ ‖iteratedDerivWithin i (Reg.siteD T l') (Ici 0) x‖ := hent
    _ ≤ C₁ := hcr
    _ = C₁ * 1 := (mul_one _).symm
    _ ≤ C₁ * (c * T.Ufan l' k i) := mul_le_mul_of_nonneg_left (hUc i hi) hC₁0
    _ = C₁ * c * T.Ufan l' k i := by ring

/-- An entry of the unit shear factors into two functions with the weighted bounds of `cos τ` and
`sin τ`. -/
theorem fan_err_exceptional_aux_uv {W : ℕ → ℝ} {n : ℕ} {τ : ℝ → ℝ} {s : Set ℝ} {M : ℝ}
    (hcos : Kit.Weight.Bdd M W n (fun x ↦ Real.cos (τ x)) s)
    (hnsin : Kit.Weight.Bdd M W n (fun x ↦ -Real.sin (τ x)) s)
    (hncos : Kit.Weight.Bdd M W n (fun x ↦ -Real.cos (τ x)) s)
    (csin : ContDiffOn ℝ ∞ (fun x ↦ Real.sin (τ x)) s)
    (ccos : ContDiffOn ℝ ∞ (fun x ↦ Real.cos (τ x)) s)
    (p q : Fin 2) :
    ∃ u v : ℝ → ℝ, Kit.Weight.Bdd M W n u s ∧ Kit.Weight.Bdd M W n v s ∧ ContDiffOn ℝ ∞ u s ∧
    ContDiffOn ℝ ∞ v s ∧
      ∀ x, (![-Real.sin (τ x), Real.cos (τ x)] q) * (![-Real.cos (τ x), -Real.sin (τ x)] p) =
        u x * v x := by
  fin_cases p <;> fin_cases q
  · exact ⟨fun x ↦ -Real.sin (τ x), fun x ↦ -Real.cos (τ x), hnsin, hncos, csin.neg,
        ccos.neg, fun x ↦ by simp⟩
  · exact ⟨fun x ↦ Real.cos (τ x), fun x ↦ -Real.cos (τ x), hcos, hncos, ccos,
        ccos.neg, fun x ↦ by simp⟩
  · exact ⟨fun x ↦ -Real.sin (τ x), fun x ↦ -Real.sin (τ x), hnsin, hnsin, csin.neg,
        csin.neg, fun x ↦ by simp⟩
  · exact ⟨fun x ↦ Real.cos (τ x), fun x ↦ -Real.sin (τ x), hcos, hnsin, ccos,
        csin.neg, fun x ↦ by simp⟩

/-- The entries of the unit shear along `xi l'` in terms of its tilt. -/
theorem fan_err_exceptional_aux_dyad_entry (T : TowerData κ Pr) (l' : ℕ) (hl1 : 1 ≤ l') (s : ℝ)
    (h0 : T.xiN l' s ≠ 0) (p q : Fin 2) :
    inner ℝ (e p) (Layer.shearCLM (T.xi l' s) (e q)) =
      (![-Real.sin (T.tauTilt l' s), Real.cos (T.tauTilt l' s)] q) *
        (![-Real.cos (T.tauTilt l' s), -Real.sin (T.tauTilt l' s)] p) := by
  have hN : T.N l' ≠ 0 := by
    simp only [TowerData.N, show l' ≠ 0 by omega, ↓reduceIte, ne_eq]; unfold LayerParams.N;
        exact (Real.exp_pos _).ne'
  have hxi : T.xi l' s = T.N l' • T.xiN l' s := rfl
  rw [hxi, fan_frame_aux_shear_smul (T.N l') hN (T.xiN l' s), fan_frame_aux_shear_apply _ _ h0,
    (fan_frame T l' l' s h0 h0 0).1]
  have hperp : perp ((-Real.sin (T.tauTilt l' s)) • e 0 + Real.cos (T.tauTilt l' s) • e 1 : R2) =
      (-Real.cos (T.tauTilt l' s)) • e 0 + (-Real.sin (T.tauTilt l' s)) • e 1 := by
    ext i; fin_cases i <;> simp [perp, e]
  rw [hperp, inner_smul_right]
  fin_cases p <;> fin_cases q <;>
      simp [e, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]

/-- For an exceptional layer the time derivatives of the site velocity gradient error are at most a
constant times the fan sums. -/
private theorem fan_err_exceptional_aux_D (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n a : ℕ) (ha : a ≤ n)
    (hsites : LayersStructGauge Cg T n) (hfan : FanBounds T a)
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i)
    (hshear' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.Omega l) (Ici 0) t'| ≤ C * T.sigmaFlat l * T.Ufan l k i)
    (l' : ℕ) (hl1 : 1 ≤ l') :
    ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, l' ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), T.manStart (l' + 1) ≤ t' →
      ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (Ici 0) t'‖ ≤
        C * T.Ufan l' k i := by
  obtain ⟨M, _, hread⟩ := fan_err_exceptional_aux_read NStar Cg hNuni T hT a hfan htilt' hshear'
  obtain ⟨CD, _, hcrude⟩ := fan_err_exceptional_aux_crude NStar Cg hNuni T hT a hfan n hsites l' hl1
  have hSF := staircase_facts NStar Cg T hT
  have hFS := fan_sched NStar T hT.toCore
  set FE : ℝ := CD + 2 ^ (a + 1) * M * (M * T.sigmaFlat l') * (2 ^ (a + 1) * M * M * M)
  refine ⟨4 * FE, fun i hi k hlk t' ht' hman ↦ ?_⟩
  have hk : 1 ≤ k := hl1.trans hlk
  have htk0 : 0 ≤ T.t k := by
    have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; exact this
  have htl0 : 0 ≤ T.t l' := by
    have := hSF.t_strictMono.monotone (Nat.zero_le l'); rw [hSF.t_zero] at this; exact this
  have hU0 : ∀ j, 0 ≤ T.Ufan l' k j := fun j ↦ (hFS.U_pos l' k j hlk).le
  have hBdd : ∀ a₁ b₁, T.t k < a₁ → a₁ < b₁ → b₁ < T.t (k + 1) → ∀ p q : Fin 2,
      Kit.Weight.Bdd FE (fun j ↦ T.Ufan l' k j) (a + 1)
        (fun s ↦
          inner ℝ (e p) ((Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (e q)))
          (Icc a₁ b₁) := by
    intro a₁ b₁ ha₁ hab₁ hb₁ p q
    obtain ⟨hSub, _, hxi, hτs, hΩs, -, hDs, _, hΩB, hsin, hcos, -, -⟩ :=
      hread k hk l' hlk a₁ b₁ ha₁ hab₁ hb₁
    have hDpq := hcrude k hlk a₁ b₁ ha₁ hab₁ hb₁ p q
    have hsins : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (T.tauTilt l' s)) (Icc a₁ b₁) :=
      Real.contDiff_sin.comp_contDiffOn hτs
    have hcoss : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (T.tauTilt l' s)) (Icc a₁ b₁) :=
      Real.contDiff_cos.comp_contDiffOn hτs
    have hnsin : Kit.Weight.Bdd M (fun j ↦ T.Ufan l' k j) (a + 1) (fun s ↦
        -Real.sin (T.tauTilt l' s)) (Icc a₁ b₁) := by
      have h := hsin.const_mul hab₁ (-1) (hsins.of_le (by exact_mod_cast le_top))
      rw [abs_neg, abs_one, one_mul] at h
      exact fun m hm x hx ↦ by have := h m hm x hx; simpa only [neg_mul, one_mul] using this
    have hncos : Kit.Weight.Bdd M (fun j ↦ T.Ufan l' k j) (a + 1) (fun s ↦
        -Real.cos (T.tauTilt l' s)) (Icc a₁ b₁) := by
      have h := hcos.const_mul hab₁ (-1) (hcoss.of_le (by exact_mod_cast le_top))
      rw [abs_neg, abs_one, one_mul] at h
      exact fun m hm x hx ↦ by have := h m hm x hx; simpa only [neg_mul, one_mul] using this
    obtain ⟨u, v, huB, hvB, hus, hvs, huv⟩ :=
      fan_err_exceptional_aux_uv hcos hnsin hncos hsins hcoss p q
    have htop : ((a + 1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    have huvB : Kit.Weight.Bdd (2 ^ (a + 1) * M * M * M) (fun j ↦ T.Ufan l' k j) (a + 1)
        (fun s ↦ u s * v s) (Icc a₁ b₁) :=
      Kit.Weight.Bdd.mul hab₁ hSub (hus.of_le htop) (hvs.of_le htop) huB hvB
    have huvs : ContDiffOn ℝ ∞ (fun s ↦ u s * v s) (Icc a₁ b₁) := hus.mul hvs
    have hΩuv : Kit.Weight.Bdd (2 ^ (a + 1) * M * (M * T.sigmaFlat l') * (2 ^ (a + 1) * M * M * M))
        (fun j ↦ T.Ufan l' k j) (a + 1)
        (fun s ↦ T.Omega l' s * (u s * v s)) (Icc a₁ b₁) :=
      Kit.Weight.Bdd.mul hab₁ hSub (hΩs.of_le htop) (huvs.of_le htop) hΩB huvB
    have hΩuvs : ContDiffOn ℝ ∞ (fun s ↦ T.Omega l' s * (u s * v s)) (Icc a₁ b₁) := hΩs.mul huvs
    have hneg : Kit.Weight.Bdd (2 ^ (a + 1) * M * (M * T.sigmaFlat l') * (2 ^ (a + 1) * M * M * M))
        (fun j ↦ T.Ufan l' k j) (a + 1)
        (fun s ↦ (-1) * (T.Omega l' s * (u s * v s))) (Icc a₁ b₁) := by
      have h := hΩuv.const_mul hab₁ (-1) (hΩuvs.of_le htop)
      rwa [abs_neg, abs_one, one_mul] at h
    have hDs' : ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (e p) (Reg.siteD T l' t (e q))) (Icc a₁ b₁) := by
      have : (fun t ↦ inner ℝ (e p) (Reg.siteD T l' t (e q))) =
          fun t ↦ ((innerSL ℝ (e p : R2)).comp (ContinuousLinearMap.apply ℝ R2 (e q)))
            (Reg.siteD T l' t) := by
        rfl
      rw [this]; exact (ContinuousLinearMap.contDiff _).comp_contDiffOn hDs
    have ha_succ : a + 1 ≤ n + 1 := Nat.succ_le_succ ha
    have hsum := Kit.Weight.Bdd.add hab₁ (hDs'.of_le htop) ((contDiffOn_const.mul hΩuvs).of_le htop)
        (hDpq.mono ha_succ le_rfl hSub) hneg
    have heq :
        EqOn (fun s ↦
          inner ℝ (e p) ((Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (e q)))
        (fun s ↦ inner ℝ (e p) (Reg.siteD T l' s (e q)) + (-1) * (T.Omega l' s * (u s * v s)))
          (Icc a₁ b₁) := by
      intro s hs
      simp only [sub_apply, smul_apply, inner_sub_right, inner_smul_right,
        fan_err_exceptional_aux_dyad_entry T l' hl1 s (hxi s hs) p q, huv s]
      ring
    intro m hm x hx
    rw [iteratedDerivWithin_congr heq hx]
    exact hsum m hm x hx
  obtain ⟨a_s, ha_s, hsmk, -⟩ := hfan.smooth k hk
  obtain ⟨hτsm, hΩsm, -, -⟩ := hsmk l' hlk
  have hdata : ∃ c a₂ : ℝ, T.t l' ≤ a₂ ∧ 0 ≤ a₂ ∧ a₂ < c ∧ c ≤ t' ∧ T.t k ≤ c ∧ c < T.t (k + 1) ∧
      Icc a₂ (T.t (k + 1)) ⊆ Icc a_s (T.t (k + 1)) := by
    rcases Nat.lt_or_ge l' k with hlt | hge
    · exact ⟨T.t k, max a_s (T.t l'), le_max_right _ _, htl0.trans (le_max_right _ _),
        max_lt ha_s (hSF.t_strictMono hlt), ht'.1, le_rfl, hSF.t_strictMono (Nat.lt_succ_self k),
        Icc_subset_Icc (le_max_left _ _) le_rfl⟩
    · have hkl : k = l' := le_antisymm hge hlk
      have hmm := (hT.state (k + 1) (by omega)).1.man_mem (k + 1) (by omega) le_rfl
      rw [Nat.add_sub_cancel] at hmm
      rw [← hkl] at hman
      have h1 : T.t k < T.manStart (k + 1) := hmm.1
      have h2 : T.manStart (k + 1) < T.t (k + 1) := hmm.2
      refine ⟨(T.t k + T.manStart (k + 1)) / 2, T.t k, by rw [hkl], htk0, by linarith, by linarith,
        by linarith, by linarith, Icc_subset_Icc ha_s.le le_rfl⟩
  obtain ⟨c, a₂, hla₂, ha₂0, ha₂c, hct', hkc, hck1, hsubs⟩ := hdata
  have hEsm := fan_kit_aux_err_smooth NStar Cg hNuni T hT k hk l' hlk a₂ hla₂ (hτsm.mono hsubs)
      (hΩsm.mono hsubs)
  have hEpq : ∀ p q : Fin 2, ContDiffOn ℝ ∞
      (fun s ↦ inner ℝ (e p) ((Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (e q)))
        (Icc a₂ (T.t (k + 1))) := by
    intro p q
    have :
        (fun s ↦
          inner ℝ (e p) ((Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (e q))) =
        fun s ↦ ((innerSL ℝ (e p : R2)).comp (ContinuousLinearMap.apply ℝ R2 (e q)))
          (Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) := by rfl
    rw [this]; exact (ContinuousLinearMap.contDiff _).comp_contDiffOn hEsm
  have hglue : ∀ p q : Fin 2,
      |iteratedDerivWithin i (fun s ↦
          inner ℝ (e p) ((Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (e q)))
        (Ici 0) t'| ≤ FE * T.Ufan l' k i := by
    intro p q
    refine fan_kit_aux_glue ha₂0 ha₂c hck1 (hEpq p q) (fun a₁ b₁ hca hab₁ hb₁ x hx ↦ ?_)
        t' ⟨hct', ht'.2⟩
    exact hBdd a₁ b₁ (lt_of_le_of_lt hkc hca) hab₁ hb₁ p q i hi x hx
  have hcd : ContDiffWithinAt ℝ i (fun s ↦
      Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (Ici 0) t' :=
    (fan_err_exceptional_aux_cdwa hEsm (lt_of_lt_of_le ha₂c hct') ht'.2).of_le
      (by exact_mod_cast le_top)
  calc ‖iteratedDerivWithin i (fun s ↦
        Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (Ici 0) t'‖
      ≤ ∑ p : Fin 2, ∑ q : Fin 2, |iteratedDerivWithin i
          (fun s ↦
            inner ℝ (e p) ((Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (e q)))
            (Ici 0) t'| :=
        fan_err_exceptional_aux_normDeriv_clm (uniqueDiffOn_Ici 0) (show t' ∈
          Ici (0 : ℝ) from htk0.trans ht'.1) hcd
    _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, FE * T.Ufan l' k i :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hglue p q
    _ = 4 * FE * T.Ufan l' k i := by simp [Finset.sum_const]; ring

/-- Scaling a vector does not change its unit vector. -/
theorem fan_err_exceptional_aux_G_unit (v : R2) (N : ℝ) (hN : 0 < N) :
    ‖N • v‖ = N * ‖v‖ ∧ ‖N • v‖⁻¹ • (N • v) = unitVec v ∧ (v ≠ 0 → v = ‖v‖ • unitVec v) := by
  have hN0 : N ≠ 0 := hN.ne'
  have hn : ‖N • v‖ = N * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN]
  refine ⟨hn, ?_, fun hv ↦ ?_⟩
  · rw [hn, unitVec, smul_smul, one_div]
    rcases eq_or_ne v 0 with h0 | h0
    · rw [h0, smul_zero, smul_zero]
    · congr 1
      have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
      field_simp
  · rw [unitVec, smul_smul, one_div, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

/-- A fan sum dominates its own rate, is nonnegative, and the rate powers are controlled by
`max 1 varpi⁻¹`. -/
theorem fan_err_exceptional_aux_G_varpi (T : TowerData κ Pr) (hFS : FanSched T) (l' k : ℕ)
    (hl'k : l' ≤ k) (i : ℕ) :
    T.varpiS l' ^ i ≤ T.Ufan l' k i ∧ 0 ≤ T.Ufan l' k i ∧
    ∀ n, i ≤ n + 1 → 1 ≤ (max 1 (T.varpiS l')⁻¹) ^ (n + 1) * T.varpiS l' ^ i := by
  have hψ : ∀ m, 0 < T.psi0 (m + 1) := fun m ↦ (hFS.pos m).1
  have hϖ : ∀ m, 0 < T.varpiS m := fun m ↦ (hFS.pos m).2
  have hsum : T.psi0 (l' + 1) * T.varpiS l' ^ i ≤ ∑ m ∈ Finset.Icc l' k,
      T.psi0 (m + 1) * T.varpiS m ^ i :=
    Finset.single_le_sum (f := fun m ↦ T.psi0 (m + 1) * T.varpiS m ^ i)
      (fun m _ ↦ mul_nonneg (hψ m).le (pow_nonneg (hϖ m).le _)) (Finset.mem_Icc.2 ⟨le_rfl, hl'k⟩)
  have hU : T.varpiS l' ^ i ≤ T.Ufan l' k i := by
    unfold TowerData.Ufan
    rw [le_div_iff₀ (hψ l')]
    linarith
  refine ⟨hU, (pow_nonneg (hϖ l').le _).trans hU, fun n hin ↦ ?_⟩
  have hb : 1 ≤ max 1 (T.varpiS l')⁻¹ := le_max_left _ _
  have h1 : 1 ≤ max 1 (T.varpiS l')⁻¹ * T.varpiS l' := by
    rcases le_or_gt 1 (T.varpiS l') with h | _
    · exact h.trans (le_mul_of_one_le_left (hϖ l').le hb)
    · have : (T.varpiS l')⁻¹ * T.varpiS l' = 1 := inv_mul_cancel₀ (hϖ l').ne'
      nlinarith [le_max_right 1 (T.varpiS l')⁻¹, (hϖ l').le]
  calc (1 : ℝ) = 1 ^ i := (one_pow i).symm
    _ ≤ (max 1 (T.varpiS l')⁻¹ * T.varpiS l') ^ i := pow_le_pow_left₀ zero_le_one h1 i
    _ = (max 1 (T.varpiS l')⁻¹) ^ i * T.varpiS l' ^ i := mul_pow _ _ _
    _ ≤ (max 1 (T.varpiS l')⁻¹) ^ (n + 1) * T.varpiS l' ^ i :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hin) (pow_nonneg (hϖ l').le _)

/-- The facts about a parked layer used for the temperature errors: wave vectors, gradient sizes in
`[Aflat / 2, 8 Aflat]`, `Theta |xi| = -Agrad`, and the order of the times. -/
private theorem fan_err_exceptional_aux_G_pack (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (hk : 1 ≤ k) (l' : ℕ) (hl1 : 1 ≤ l')
    (hl'k : l' ≤ k) :
    ContDiffOn ℝ ∞ (Reg.siteG T l') (Icc (T.tIn l') (T.t (k + 1))) ∧
    ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc (T.tIn l') (T.t (k + 1))) ∧
    ContDiffOn ℝ ∞ (T.Theta l') (Icc (T.tIn l') (T.t (k + 1))) ∧
    ContDiffOn ℝ ∞ (T.xi l') (Icc (T.tIn l') (T.t (k + 1))) ∧
    (∀ u ∈ Icc (T.tIn l') (T.t (k + 1)), T.xi l' u ≠ 0 ∧ T.xiN l' u ≠ 0) ∧
    (∀ u ∈ Icc (T.tIn l') (T.t (k + 1)), T.t l' ≤ u →
        T.Aflat l' / 2 ≤ T.Agrad l' u ∧ T.Agrad l' u ≤ 8 * T.Aflat l' ∧ T.Theta l' u * ‖T.xi l' u‖ =
          -T.Agrad l' u) ∧
    0 < T.Aflat l' ∧ 0 ≤ T.tIn l' ∧ T.tIn l' < T.t k ∧ T.t l' ≤ T.t k ∧ 0 < T.N l' := by
  have hSF := staircase_facts NStar Cg T hT
  have hmono := hSF.t_strictMono.monotone
  have hIk : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨hIL, -, ⟨R, hKin, hAmp, K', hS4, hG, -⟩, -⟩ :=
    hT.older (k + 1) (by omega) (T.t (k + 1)) hIk l' hl1 (by omega)
  have hNl : 0 < T.N l' := TowerEstimates.TowerData.amp_ode_aux_N_pos T l'
  have hl0 : l' ≠ 0 := by omega
  obtain ⟨hθ, -, hu⟩ := bg_coeff_smooth_aux_layer_cut NStar Cg hNuni T hT l' hl1 (k + 2)
      (by omega) (by omega)
  have hsub : Icc (T.tIn l') (T.t (k + 1)) ×ˢ (univ : Set R2) ⊆ Iic (T.t (k + 2)) ×ˢ univ :=
    prod_mono (fun s hs ↦ (hs.2.trans (hmono (by omega)) : s ≤ T.t (k + 2))) le_rfl
  have hθJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.θL l' z.1 z.2)
      (Icc (T.tIn l') (T.t (k + 1)) ×ˢ univ) :=
    (hθ.mono hsub).congr fun z hz ↦ by simp only [ite_eq_left (show T.tIn l' ≤ z.1 from hz.1.1)]
  have huJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.uL l' z.1 z.2)
      (Icc (T.tIn l') (T.t (k + 1)) ×ˢ univ) := by
    rw [contDiffOn_euclidean]; intro c
    exact ((hu c).mono hsub).congr fun z hz ↦ by
      simp only [ite_eq_left (show T.tIn l' ≤ z.1 from hz.1.1)]
  have hline : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2))
      (Icc (T.tIn l') (T.t (k + 1))) :=
    contDiffOn_id.prodMk contDiffOn_const
  have hlineM : MapsTo (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) (Icc (T.tIn l') (T.t (k + 1)))
      (Icc (T.tIn l') (T.t (k + 1)) ×ˢ univ) := fun s hs ↦ ⟨hs, mem_univ _⟩
  have hDθ : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (T.θL l' s) 0) (Icc (T.tIn l') (T.t (k + 1))) :=
    (Kit.fderiv_slice_contDiffOn (T.θL l') (T.tIn l') (T.t (k + 1)) hθJ).2.comp hline hlineM
  have hsiteG : ContDiffOn ℝ ∞ (Reg.siteG T l') (Icc (T.tIn l') (T.t (k + 1))) := by
    change ContDiffOn ℝ ∞ (fun s ↦ (fderiv ℝ (T.θL l' s) 0 (e 0)) • (e 0 : R2) +
      (fderiv ℝ (T.θL l' s) 0 (e 1)) • (e 1 : R2)) (Icc (T.tIn l') (T.t (k + 1)))
    exact ((hDθ.clm_apply contDiffOn_const).smul contDiffOn_const).add
      ((hDθ.clm_apply contDiffOn_const).smul contDiffOn_const)
  have hsiteD : ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc (T.tIn l') (T.t (k + 1))) := by
    change ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (T.uL l' s) 0) (Icc (T.tIn l') (T.t (k + 1)))
    exact (Kit.fderiv_slice_contDiffOn (T.uL l') (T.tIn l') (T.t (k + 1)) huJ).2.comp hline hlineM
  have hwf := hS4.wf
  have hab : T.tIn l' < T.t (k + 1) := hwf.tIn_lt
  have hξlo : ∀ t ∈ Icc (T.tIn l') (T.t (k + 1)), (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ :=
    fun t ht ↦ (hS4.stretch t ht).1
  obtain ⟨-, hRhat⟩ := Layer.piece_jointSmooth_auxProps R hwf hG.Aflat.1 hξlo
  have htInI : T.tIn l' ∈ Icc (T.tIn l') (T.t (k + 1)) := ⟨le_rfl, hab.le⟩
  have hRh : ContDiffOn ℝ ∞ (fun s ↦ R.Rhat s (T.tIn l')) (Icc (T.tIn l') (T.t (k + 1))) :=
    hRhat.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, htInI⟩)
  have hgrowth : ContDiffOn ℝ ∞ R.growth (Icc (T.tIn l') (T.t (k + 1))) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hRh.clm_apply contDiffOn_const)
  have hxiNs : ContDiffOn ℝ ∞ (fun s ↦ R.xiN s) (Icc (T.tIn l') (T.t (k + 1))) :=
    (Layer.piece_jointSmooth_auxxiN R hwf).2
  have hident : ∀ u ∈ Icc (T.tIn l') (T.t (k + 1)), R.growth u = T.growth l' u ∧
      R.xiN u = T.xiN l' u := by
    intro u hu
    have hR := hKin.Rhat_eq (T.tIn l') htInI u hu
    have hX : Analysis.Poly.eval (R.Xt u) = T.X l' u := funext fun x ↦ hKin.X_eq u hu x
    refine ⟨?_, ?_⟩
    · change R.Rhat u (T.tIn l') (e 0) 0 = T.Rhat l' u (T.tIn l') (e 0) 0; rw [hR]
    · unfold RecipeKin.xiN Layer.xiN
      rw [TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
      simp only [TowerData.xiN, ite_eq_right hl0]
  have hramp : ContDiffOn ℝ ∞ (T.ramp l') (Icc (T.tIn l') (T.t (k + 1))) := by
    have h : ContDiff ℝ ∞ (fun t : ℝ ↦ Pr.wb (T.N (l' - 1) * (t - T.tIn l'))) :=
      Pr.hw.smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    exact h.contDiffOn
  have hTheta : ContDiffOn ℝ ∞ (T.Theta l') (Icc (T.tIn l') (T.t (k + 1))) := by
    have h : ContDiffOn ℝ ∞ (fun u ↦
        TowerData.sgnAmp * (T.ramp l' u * (T.P l').thetaSeed * R.growth u))
        (Icc (T.tIn l') (T.t (k + 1))) :=
          contDiffOn_const.mul ((hramp.mul contDiffOn_const).mul hgrowth)
    refine h.congr fun u hu ↦ ?_
    show T.Theta l' u = _
    simp only [TowerData.Theta, ite_eq_right hl0, (hident u hu).1]
  have hxi : ContDiffOn ℝ ∞ (T.xi l') (Icc (T.tIn l') (T.t (k + 1))) := by
    have h : ContDiffOn ℝ ∞ (fun u ↦ T.N l' • R.xiN u) (Icc (T.tIn l') (T.t (k + 1))) :=
      hxiNs.const_smul (T.N l')
    refine h.congr fun u hu ↦ ?_
    change T.N l' • T.xiN l' u = _
    rw [(hident u hu).2]
  have hxine : ∀ u ∈ Icc (T.tIn l') (T.t (k + 1)), T.xi l' u ≠ 0 ∧ T.xiN l' u ≠ 0 := by
    intro u hu
    have hne := fan_kit_aux_xi_ne NStar Cg T hT k hk l' hl1 (by omega) u hu
    exact ⟨smul_ne_zero hNl.ne' hne, hne⟩
  have hth : 0 < (T.P l').thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hA : ∀ u ∈ Icc (T.tIn l') (T.t (k + 1)), T.t l' ≤ u →
      T.Aflat l' / 2 ≤ T.Agrad l' u ∧ T.Agrad l' u ≤ 8 * T.Aflat l' ∧ T.Theta l' u * ‖T.xi l' u‖ =
        -T.Agrad l' u := by
    intro u hu htu
    obtain ⟨hlo, hhi⟩ := hIL.A_window u hu htu
    refine ⟨hlo, hhi, ?_⟩
    have hr : 0 ≤ T.ramp l' u := (Layer.wb_mem_Icc Pr _).1
    have hg : 0 ≤ T.growth l' u := by rw [← (hident u hu).1]; exact (hAmp u hu).1
    have hΘ : T.Theta l' u ≤ 0 := by
      have hnn : 0 ≤ T.ramp l' u * (T.P l').thetaSeed * T.growth l' u :=
        mul_nonneg (mul_nonneg hr hth.le) hg
      simp only [TowerData.Theta, ite_eq_right hl0, TowerData.sgnAmp]
      linarith
    change T.Theta l' u * ‖T.xi l' u‖ = -(|T.Theta l' u| * ‖T.xi l' u‖)
    rw [abs_of_nonpos hΘ, neg_mul, neg_neg]
  refine ⟨hsiteG, hsiteD, hTheta, hxi, hxine, hA, hSF.A_pos l', ?_, ?_, hmono (by omega), hNl⟩
  · change 0 ≤ T.t (l' - 1); rw [← hSF.t_zero]; exact hmono (Nat.zero_le _)
  · change T.t (l' - 1) < T.t k; exact hSF.t_strictMono (by omega)

/-- Bounds on the log derivatives of a positive function give weighted bounds on the function. -/
theorem fan_err_exceptional_aux_G_Arows {A : ℝ → ℝ} {a₀ b₀ a b Q H M : ℝ} {W : ℕ → ℝ} {n : ℕ}
    (hW : Kit.Weight.SubMult M W) (hW0 : 1 ≤ W 0) (h₀ : 0 ≤ a₀) (ha : a₀ < a)
    (hab : a < b) (hb : b < b₀)
    (hA : ContDiffOn ℝ ∞ A (Icc a₀ b₀)) (hpos : ∀ x ∈ Icc a₀ b₀, 0 < A x)
    (hQ : ∀ x ∈ Icc a₀ b₀, A x ≤ Q) (hH : 0 ≤ H)
    (hrow : ∀ i, 1 ≤ i → i ≤ n →
      ∀ x ∈ Icc a b, |iteratedDerivWithin i (fun y ↦ Real.log (A y)) (Ici 0) x| ≤ H * W i) :
    Kit.Weight.Bdd (Q * (2 ^ n * M * H + 1) ^ n) W n A (Icc a b) := by
  have hsub : Icc a b ⊆ Icc a₀ b₀ := Icc_subset_Icc ha.le hb.le
  have hlog : ContDiffOn ℝ ∞ (fun y ↦ Real.log (A y)) (Icc a₀ b₀) :=
    hA.log fun x hx ↦ (hpos x hx).ne'
  have hlogab := hlog.mono hsub
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hhC : ContDiffOn ℝ ∞ (fun x ↦ derivWithin (fun y ↦ Real.log (A y)) (Icc a b) x) (Icc a b) :=
    ((contDiffOn_infty_iff_derivWithin hU).1 hlogab).2
  have hd : DifferentiableOn ℝ (fun y ↦ Real.log (A y)) (Icc a b) :=
    hlogab.differentiableOn (by simp)
  have hq : ∀ x ∈ Icc a b, HasDerivWithinAt A
      (derivWithin (fun y ↦ Real.log (A y)) (Icc a b) x * A x) (Icc a b) x := by
    intro x hx
    have h1 := ((hd x hx).hasDerivWithinAt).exp
    have h2 :
        HasDerivWithinAt A (Real.exp (Real.log (A x)) *
          derivWithin (fun y ↦ Real.log (A y)) (Icc a b) x) (Icc a b) x :=
      h1.congr_of_mem (fun y hy ↦ (Real.exp_log (hpos y (hsub hy))).symm) hx
    refine h2.congr_deriv ?_
    rw [Real.exp_log (hpos x (hsub hx)), mul_comm]
  have hQ0 : 0 ≤ Q := (hpos a₀ ⟨le_rfl, (ha.trans (hab.trans hb)).le⟩).le.trans
      (hQ a₀ ⟨le_rfl, (ha.trans (hab.trans hb)).le⟩)
  have h0 : ∀ x ∈ Icc a b, |A x| ≤ Q * W 0 := fun x hx ↦ by
    rw [abs_of_pos (hpos x (hsub hx))]
    exact (hQ x (hsub hx)).trans (le_mul_of_one_le_right hQ0 hW0)
  have hev : ∀ x ∈ Icc a b, Icc a₀ b₀ =ᶠ[nhds x] Ici 0 := by
    intro x hx
    have h1 : Ioo a₀ b₀ ∈ nhds x := Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
    filter_upwards [h1] with z hz
    simp only [eq_iff_iff]
    exact ⟨fun _ ↦ (h₀.trans hz.1.le : (0 : ℝ) ≤ z), fun _ ↦ ⟨hz.1.le, hz.2.le⟩⟩
  have hh : ∀ m, m + 1 ≤ n → ∀ x ∈ Icc a b,
      |iteratedDerivWithin m (fun x ↦ derivWithin (fun y ↦ Real.log (A y)) (Icc a b) x) (Icc a b)
          x| ≤ H * W (m + 1) := by
    intro m hm x hx
    rw [← iteratedDerivWithin_succ', iteratedDerivWithin_Icc_subset hab ha.le hb.le hlog hx,
        iteratedDerivWithin_congr_set (hev x hx)]
    exact hrow (m + 1) (by omega) hm x hx
  exact fan_kit_aux_ode hab hW (hA.mono hsub) hhC hq hH h0 n hh

/-- Weighted bounds on the coordinates of an exceptional layer's site temperature gradient. -/
private theorem fan_err_exceptional_aux_G_crude (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n : ℕ) (hsites : LayersStructGauge Cg T n)
    (l' : ℕ) (hl1 : 1 ≤ l') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → l' ≤ k → ∀ a b, T.t k < a → a < b → b < T.t (k + 1) → ∀ p : Fin 2,
      Kit.Weight.Bdd C (fun i ↦ T.Ufan l' k i) (n + 1) (fun t ↦ inner ℝ (e p) (Reg.siteG T l' t))
        (Icc a b) := by
  have hSF := staircase_facts NStar Cg T hT
  have hFS := fan_sched NStar T hT.toCore
  obtain ⟨K, -, hlay⟩ := hsites
  obtain ⟨L, Ls, -, -, -, hLTR⟩ := hlay l' hl1
  obtain ⟨C₀, hC₀0, hC₀⟩ := fan_kit_aux_finmax
    (fun j C ↦ j ≤ n + 1 → ∀ t ∈ Ico 0 T.Tstar, T.tIn l' < t →
      ‖iteratedDerivWithin j (Reg.siteG T l') (Ici 0) t‖ ≤ C)
    (fun j C C' hCC' h hj t ht htin ↦ (h hj t ht htin).trans hCC')
    (fun j ↦ by
      by_cases hj : j ≤ n + 1
      · obtain ⟨C, hC⟩ := hLTR.siteCrude j hj
        exact ⟨C, fun _ t ht htin ↦ (hC t ht htin).1⟩
      · exact ⟨0, fun h ↦ absurd h hj⟩) (n + 1)
  set c₁ : ℝ := (max 1 (T.varpiS l')⁻¹) ^ (n + 1)
  have hc₁0 : 0 ≤ c₁ := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  refine ⟨C₀ * c₁, mul_nonneg hC₀0 hc₁0, fun k hk hl'k a b ha hab hb p ↦ ?_⟩
  obtain ⟨hsiteG, -, -, -, -, -, -, htIn0, htInk, -, -⟩ :=
    fan_err_exceptional_aux_G_pack NStar Cg hNuni T hT k hk l' hl1 hl'k
  have hf : ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (e p) (Reg.siteG T l' t))
      (Icc (T.tIn l') (T.t (k + 1))) :=
    contDiffOn_const.inner ℝ hsiteG
  refine fan_kit_aux_read hf htIn0 (htInk.trans ha) hab hb (fun i hi x hx ↦ ?_)
  have hx0 : T.tIn l' < x := htInk.trans (ha.trans_le hx.1)
  have hx1 : x < T.t (k + 1) := lt_of_le_of_lt hx.2 hb
  have hcd : ContDiffWithinAt ℝ i (Reg.siteG T l') (Ici 0) x :=
    (fan_err_exceptional_aux_cdwa hsiteG hx0 hx1).of_le (by exact_mod_cast le_top)
  have hxI : x ∈ Ici (0 : ℝ) := (htIn0.trans hx0.le : (0 : ℝ) ≤ x)
  have h1 := fan_read1_aux_ventry (uniqueDiffOn_Ici 0) hxI hcd p
  have h2 : ‖iteratedDerivWithin i (Reg.siteG T l') (Ici 0) x‖ ≤ C₀ :=
    hC₀ i hi hi x ⟨hxI, hx1.trans (hSF.t_lt _)⟩ hx0
  obtain ⟨hU, -, hc⟩ := fan_err_exceptional_aux_G_varpi T hFS l' k hl'k i
  calc |iteratedDerivWithin i (fun t ↦ inner ℝ (e p) (Reg.siteG T l' t)) (Ici 0) x| ≤
        C₀ := h1.trans h2
    _ ≤ C₀ * (c₁ * T.varpiS l' ^ i) := le_mul_of_one_le_right hC₀0 (hc n hi)
    _ ≤ C₀ * c₁ * T.Ufan l' k i := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hc₁0) hC₀0

/-- Weighted bounds pass to a function equal to the bounded one on the set. -/
theorem fan_err_exceptional_aux_G_congr {F : ℝ} {W : ℕ → ℝ} {n : ℕ} {f g : ℝ → ℝ} {s : Set ℝ}
    (hfg : ∀ x ∈ s, f x = g x) (h : Kit.Weight.Bdd F W n g s) : Kit.Weight.Bdd F W n f s :=
      fun m hm x hx ↦ by
  rw [iteratedDerivWithin_congr hfg hx]; exact h m hm x hx

/-- For an exceptional layer the time derivatives of the site temperature gradient error are at most
a constant times `Agrad` and the fan sums. -/
private theorem fan_err_exceptional_aux_G (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n a : ℕ) (ha : a ≤ n)
    (hsites : LayersStructGauge Cg T n) (hfan : FanBounds T a)
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i)
    (hshear' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.Omega l) (Ici 0) t'| ≤ C * T.sigmaFlat l * T.Ufan l k i)
    (hlogA' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
          ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (fun x ↦ Real.log (T.Agrad l x)) (Ici 0) t'| ≤ C * T.Ufan l k i)
    (l' : ℕ) (hl1 : 1 ≤ l') :
    ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, l' ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), T.manStart (l' + 1) ≤ t' →
      ‖iteratedDerivWithin i (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) t'‖ ≤
        C * T.Agrad l' t' * T.Ufan l' k i := by
  have hSF := staircase_facts NStar Cg T hT
  have hFS := fan_sched NStar T hT.toCore
  obtain ⟨M, hM1, hread⟩ := fan_err_exceptional_aux_read NStar Cg hNuni T hT a hfan htilt' hshear'
  obtain ⟨CG, hCG0, hcrude⟩ := fan_err_exceptional_aux_G_crude NStar Cg hNuni T hT n hsites l' hl1
  obtain ⟨CA, hCA⟩ := hlogA'
  have hAfl : 0 < T.Aflat l' := hSF.A_pos l'
  obtain ⟨QA, hQA⟩ : ∃ QA : ℝ, QA = 8 * T.Aflat l' * (2 ^ (a + 1) * M * max CA 0 + 1) ^ (a + 1) :=
    ⟨_, rfl⟩
  have hQA0 : 0 ≤ QA := by rw [hQA]; positivity
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = CG + 2 ^ (a + 1) * M * QA * M := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  refine ⟨4 * F / T.Aflat l', fun i hi k hl'k t' ht' _ ↦ ?_⟩
  have hk : 1 ≤ k := hl1.trans hl'k
  obtain ⟨hsiteG, -, hTheta, hxi, hxine, hA, -, htIn0, htInk, htlk, hNl⟩ :=
    fan_err_exceptional_aux_G_pack NStar Cg hNuni T hT k hk l' hl1 hl'k
  have htkk : T.t k < T.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  have hgs : ∀ p : Fin 2, ContDiffOn ℝ ∞ (fun s ↦
      inner ℝ (e p) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s))
      (Icc (T.tIn l') (T.t (k + 1))) :=
        fun p ↦ contDiffOn_const.inner ℝ (hsiteG.sub (hTheta.smul hxi))
  have hIcc : ∀ p : Fin 2, ∀ a₁ b₁, T.t k < a₁ → a₁ < b₁ → b₁ < T.t (k + 1) → ∀ x ∈ Icc a₁ b₁,
      |iteratedDerivWithin i (fun s ↦ inner ℝ (e p) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s))
          (Icc a₁ b₁) x| ≤
        F * T.Ufan l' k i := by
    intro p a₁ b₁ ha₁ hab₁ hb₁
    have hsubE : Icc a₁ b₁ ⊆ Icc (T.tIn l') (T.t (k + 1)) :=
      Icc_subset_Icc (htInk.trans ha₁).le hb₁.le
    have htl : ∀ x ∈ Icc a₁ b₁, T.t l' ≤ x := fun x hx ↦ htlk.trans (ha₁.le.trans hx.1)
    obtain ⟨hW, hW0, -, hτs, -, hAs, -, -, -, hsin, hcos, -, -⟩ :=
      hread k hk l' hl'k a₁ b₁ ha₁ hab₁ hb₁
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = (T.t k + a₁) / 2 := ⟨_, rfl⟩
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = (b₁ + T.t (k + 1)) / 2 := ⟨_, rfl⟩
    have hka₀ : T.t k < a₀ := by rw [ha₀]; linarith
    have ha₀a : a₀ < a₁ := by rw [ha₀]; linarith
    have hbb₀ : b₁ < b₀ := by rw [hb₀]; linarith
    have hb₀k : b₀ < T.t (k + 1) := by rw [hb₀]; linarith
    obtain ⟨-, -, -, -, -, hA0s, -⟩ :=
      hread k hk l' hl'k a₀ b₀ hka₀ (ha₀a.trans (hab₁.trans hbb₀)) hb₀k
    have hsub0 : Icc a₀ b₀ ⊆ Icc (T.tIn l') (T.t (k + 1)) :=
      Icc_subset_Icc (htInk.trans hka₀).le hb₀k.le
    have htl0 : ∀ x ∈ Icc a₀ b₀, T.t l' ≤ x := fun x hx ↦ htlk.trans (hka₀.le.trans hx.1)
    have h0a₀ : 0 ≤ a₀ := htIn0.trans (htInk.trans hka₀).le
    have hArow : Kit.Weight.Bdd QA (fun i ↦ T.Ufan l' k i) (a + 1) (T.Agrad l') (Icc a₁ b₁) := by
      rw [hQA]
      refine fan_err_exceptional_aux_G_Arows hW hW0 h0a₀ ha₀a hab₁ hbb₀ hA0s
        (fun x hx ↦ lt_of_lt_of_le (by linarith) (hA x (hsub0 hx) (htl0 x hx)).1)
        (fun x hx ↦ (hA x (hsub0 hx) (htl0 x hx)).2.1) (le_max_right _ _) (fun j hj1 hj x hx ↦ ?_)
      have hxI : x ∈ Ico (T.t k) (T.t (k + 1)) := ⟨(ha₁.trans_le hx.1).le, lt_of_le_of_lt hx.2 hb₁⟩
      exact (hCA j hj1 hj k hk l' hl'k x hxI).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (fan_err_exceptional_aux_G_varpi T hFS l' k hl'k j).2.1)
    have htr : ∀ p : Fin 2, ∃ tr : ℝ → ℝ, ContDiffOn ℝ ∞ tr (Icc a₁ b₁) ∧
        Kit.Weight.Bdd M (fun i ↦ T.Ufan l' k i) (a + 1) tr (Icc a₁ b₁) ∧
        ∀ s ∈ Icc a₁ b₁, unitVec (T.xiN l' s) p = tr s := by
      have hu : ∀ s ∈ Icc a₁ b₁, unitVec (T.xiN l' s) =
          (-Real.sin (T.tauTilt l' s)) • e 0 + Real.cos (T.tauTilt l' s) • e 1 := fun s hs ↦
        (fan_frame T l' l' s (hxine s (hsubE hs)).2 (hxine s (hsubE hs)).2 0).1
      refine Fin.forall_fin_two.2 ⟨⟨fun s ↦ -1 * Real.sin (T.tauTilt l' s), ?_, ?_, fun s hs ↦ ?_⟩,
        ⟨fun s ↦ Real.cos (T.tauTilt l' s),
          Real.contDiff_cos.comp_contDiffOn hτs, hcos, fun s hs ↦ ?_⟩⟩
      · exact contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn hτs)
      · have := Kit.Weight.Bdd.const_mul hab₁ (-1)
            ((Real.contDiff_sin.comp_contDiffOn hτs).of_le (by exact_mod_cast le_top)) hsin
        rwa [show |(-1 : ℝ)| * M = M by norm_num] at this
      · rw [hu s hs]; simp [e]
      · rw [hu s hs]; simp [e]
    obtain ⟨tr, htrs, htrB, htreq⟩ := htr p
    have heq : EqOn (fun s ↦ inner ℝ (e p) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s))
        (fun s ↦ inner ℝ (e p) (Reg.siteG T l' s) + T.Agrad l' s * tr s) (Icc a₁ b₁) := by
      intro s hs
      obtain ⟨_, hξNne⟩ := hxine s (hsubE hs)
      have hΘ := (hA s (hsubE hs) (htl s hs)).2.2
      have hdec : T.xi l' s = ‖T.xi l' s‖ • unitVec (T.xiN l' s) := by
        obtain ⟨hnorm, -, h3⟩ := fan_err_exceptional_aux_G_unit (T.xiN l' s) (T.N l') hNl
        change T.N l' • T.xiN l' s = ‖T.N l' • T.xiN l' s‖ • unitVec (T.xiN l' s)
        rw [hnorm, ← smul_smul, ← h3 hξNne]
      change inner ℝ (e p) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s) =
          inner ℝ (e p) (Reg.siteG T l' s) + T.Agrad l' s * tr s
      rw [inner_sub_right, inner_smul_right, inner_e_left,
          inner_e_left,
        ← htreq s hs]
      conv_lhs => rw [hdec]
      rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, hΘ]
      ring
    have hEs : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e p) (Reg.siteG T l' s)) (Icc a₁ b₁) :=
      (contDiffOn_const.inner ℝ hsiteG).mono hsubE
    have hEB : Kit.Weight.Bdd CG (fun i ↦ T.Ufan l' k i) (a + 1) (fun s ↦
        inner ℝ (e p) (Reg.siteG T l' s)) (Icc a₁ b₁) :=
      (hcrude k hk hl'k a₁ b₁ ha₁ hab₁ hb₁ p).mono (by omega) le_rfl hW
    have hprod := Kit.Weight.Bdd.mul hab₁ hW (hAs.of_le (by exact_mod_cast le_top))
        (htrs.of_le (by exact_mod_cast le_top))
      hArow htrB
    have hsum := Kit.Weight.Bdd.add hab₁ (hEs.of_le (by exact_mod_cast le_top))
      ((hAs.mul htrs).of_le (by exact_mod_cast le_top)) hEB hprod
    have hB : Kit.Weight.Bdd F (fun i ↦ T.Ufan l' k i) (a + 1)
        (fun s ↦ inner ℝ (e p) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Icc a₁ b₁) := by
      rw [hF]; exact fan_err_exceptional_aux_G_congr heq hsum
    exact hB i hi
  have hglue : ∀ p : Fin 2,
      |iteratedDerivWithin i (fun s ↦ inner ℝ (e p) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s))
      (Ici 0) t'| ≤ F * T.Ufan l' k i := fun p ↦
    fan_kit_aux_glue htIn0 htInk htkk (hgs p) (fun a₁ b₁ ha₁ hab₁ hb₁ ↦
      hIcc p a₁ b₁ ha₁ hab₁ hb₁) t' ht'
  have htIn' : T.tIn l' < t' := htInk.trans_le ht'.1
  have hcd : ContDiffWithinAt ℝ i (fun s ↦
      Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) t' :=
    (fan_err_exceptional_aux_cdwa (hsiteG.sub (hTheta.smul hxi)) htIn' ht'.2).of_le
      (by exact_mod_cast le_top)
  have hvec := fan_err_exceptional_aux_normDeriv_vec (uniqueDiffOn_Ici 0)
      (htIn0.trans htIn'.le : (0 : ℝ) ≤ t') hcd
  have hAt : T.Aflat l' / 2 ≤ T.Agrad l' t' := (hA t' ⟨htIn'.le, ht'.2.le⟩ (htlk.trans ht'.1)).1
  have hU0 : 0 ≤ T.Ufan l' k i := (fan_err_exceptional_aux_G_varpi T hFS l' k hl'k i).2.1
  calc ‖iteratedDerivWithin i (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) t'‖
      ≤ ∑ p : Fin 2, |iteratedDerivWithin i (fun s ↦
        inner ℝ (e p) (Reg.siteG T l' s - T.Theta l' s • T.xi l' s)) (Ici 0) t'| := hvec
    _ ≤ ∑ _ : Fin 2, F * T.Ufan l' k i := Finset.sum_le_sum fun p _ ↦ hglue p
    _ = 2 * F * T.Ufan l' k i := by rw [Fin.sum_univ_two]; ring
    _ ≤ 4 * F / T.Aflat l' * T.Agrad l' t' * T.Ufan l' k i := by
        refine mul_le_mul_of_nonneg_right ?_ hU0
        rw [div_mul_eq_mul_div, le_div_iff₀ hAfl]
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : T.Aflat l' ≤ 2 * T.Agrad l' t') hF0]

/-- For an exceptional layer the time derivatives of the cross shear are at most a constant times
the fan sums. -/
private theorem fan_err_exceptional_aux_cross (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n a : ℕ) (ha : a ≤ n)
    (hsites : LayersStructGauge Cg T n) (hfan : FanBounds T a)
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i)
    (hshear' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.Omega l) (Ici 0) t'| ≤ C * T.sigmaFlat l * T.Ufan l k i)
    (l' : ℕ) (hl1 : 1 ≤ l') :
    ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, l' ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), T.manStart (l' + 1) ≤ t' →
      |iteratedDerivWithin i
          (fun s ↦ inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
            ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s)))) (Ici 0) t'| ≤
        C * T.Ufan l' k i := by
  have hSF := staircase_facts NStar Cg T hT
  obtain ⟨M, _, hread⟩ := fan_err_exceptional_aux_read NStar Cg hNuni T hT a hfan htilt' hshear'
  obtain ⟨CD, _, hcrude⟩ := fan_err_exceptional_aux_crude NStar Cg hNuni T hT a hfan n hsites l' hl1
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = (CD + CD) / 2 + 2 ^ (a + 1) * M * ((CD + CD) / 2) * M +
      2 ^ (a + 1) * M * ((CD + CD) / 2) * M :=
    ⟨_, rfl⟩
  refine ⟨F, fun i hi k hl'k t' ht' _ ↦ ?_⟩
  have hk : 1 ≤ k := hl1.trans hl'k
  obtain ⟨-, hsiteD, -, hxi, hxine, -, -, htIn0, htInk, -, hNl⟩ :=
    fan_err_exceptional_aux_G_pack NStar Cg hNuni T hT k hk l' hl1 hl'k
  have htkk : T.t k < T.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  obtain ⟨Lp, hLp⟩ := timeRows_props_aux_perpL
  have hne' : ∀ s ∈ Icc (T.tIn l') (T.t (k + 1)), ‖T.xi l' s‖ ≠ 0 :=
    fun s hs ↦ norm_ne_zero_iff.2 (hxine s hs).1
  have hunit : ContDiffOn ℝ ∞ (fun s ↦ ‖T.xi l' s‖⁻¹ • T.xi l' s) (Icc (T.tIn l') (T.t (k + 1))) :=
    ((hxi.norm ℝ fun s hs ↦ (hxine s hs).1).inv hne').smul hxi
  have hperp : ContDiffOn ℝ ∞ (fun s ↦ perp (‖T.xi l' s‖⁻¹ • T.xi l' s))
      (Icc (T.tIn l') (T.t (k + 1))) :=
    (Lp.contDiff.comp_contDiffOn hunit).congr fun s _ ↦ (hLp _).symm
  have hXs : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
      ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s)))) (Icc (T.tIn l') (T.t (k + 1))) :=
    hunit.inner ℝ (hsiteD.clm_apply hperp)
  have hIcc : ∀ a₁ b₁, T.t k < a₁ → a₁ < b₁ → b₁ < T.t (k + 1) → ∀ x ∈ Icc a₁ b₁,
      |iteratedDerivWithin i (fun s ↦ inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
        ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s)))) (Icc a₁ b₁) x| ≤
          F * T.Ufan l' k i := by
    intro a₁ b₁ ha₁ hab₁ hb₁
    have hsubE : Icc a₁ b₁ ⊆ Icc (T.tIn l') (T.t (k + 1)) :=
      Icc_subset_Icc (htInk.trans ha₁).le hb₁.le
    obtain ⟨hW, -, -, hτs, -, -, hDs, -, -, -, -, hsin2, hcos2⟩ :=
      hread k hk l' hl'k a₁ b₁ ha₁ hab₁ hb₁
    have hE := fun p q ↦ hcrude k hl'k a₁ b₁ ha₁ hab₁ hb₁ p q
    have hEs : ∀ p q : Fin 2,
        ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (e p) (Reg.siteD T l' t (e q))) (Icc a₁ b₁) :=
      fun p q ↦ contDiffOn_const.inner ℝ (hDs.clm_apply contDiffOn_const)
    have hEB : ∀ p q : Fin 2, Kit.Weight.Bdd CD (fun i ↦ T.Ufan l' k i) (a + 1)
        (fun t ↦ inner ℝ (e p) (Reg.siteD T l' t (e q))) (Icc a₁ b₁) :=
          fun p q ↦ (hE p q).mono (by omega) le_rfl hW
    have hhalf : ∀ (f g : ℝ → ℝ), ContDiffOn ℝ ∞ f (Icc a₁ b₁) → ContDiffOn ℝ ∞ g (Icc a₁ b₁) →
        Kit.Weight.Bdd CD (fun i ↦ T.Ufan l' k i) (a + 1) f (Icc a₁ b₁) →
        Kit.Weight.Bdd CD (fun i ↦ T.Ufan l' k i) (a + 1) g (Icc a₁ b₁) → ∀ σ : ℝ, |σ| = 1 →
        ContDiffOn ℝ ∞ (fun t ↦ (f t + σ * g t) / 2) (Icc a₁ b₁) ∧
        Kit.Weight.Bdd ((CD + CD) / 2) (fun i ↦ T.Ufan l' k i) (a + 1) (fun t ↦ (f t + σ * g t) / 2)
          (Icc a₁ b₁) := by
      intro f g hf hg hfB hgB σ hσ
      have hσg := Kit.Weight.Bdd.const_mul hab₁ σ (hg.of_le (by exact_mod_cast le_top)) hgB
      rw [hσ, one_mul] at hσg
      have hs := Kit.Weight.Bdd.add hab₁ (hf.of_le (by exact_mod_cast le_top))
        ((contDiffOn_const.mul hg).of_le (by exact_mod_cast le_top)) hfB hσg
      have h2 :=
        Kit.Weight.Bdd.const_mul hab₁ (1 / 2)
            ((hf.add (contDiffOn_const.mul hg)).of_le (by exact_mod_cast le_top)) hs
      refine ⟨(hf.add (contDiffOn_const.mul hg)).div_const _, ?_⟩
      have habs : |(1 / 2 : ℝ)| * (CD + CD) = (CD + CD) / 2 := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
      rw [habs] at h2
      exact fan_err_exceptional_aux_G_congr (fun t _ ↦ by
        change (f t + σ * g t) / 2 = 1 / 2 * (f t + σ * g t); ring) h2
    obtain ⟨hc1s, hc1B⟩ := hhalf _ _ (hEs 0 1) (hEs 1 0) (hEB 0 1) (hEB 1 0) (-1) (by norm_num)
    obtain ⟨hc2s, hc2B⟩ := hhalf _ _ (hEs 0 0) (hEs 1 1) (hEB 0 0) (hEB 1 1) (-1) (by norm_num)
    obtain ⟨hc3s, hc3B⟩ := hhalf _ _ (hEs 0 1) (hEs 1 0) (hEB 0 1) (hEB 1 0) 1 (by norm_num)
    have hs2s : ContDiffOn ℝ ∞ (fun x ↦ Real.sin (2 * T.tauTilt l' x)) (Icc a₁ b₁) :=
      Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul hτs)
    have hc2s' : ContDiffOn ℝ ∞ (fun x ↦ Real.cos (2 * T.tauTilt l' x)) (Icc a₁ b₁) :=
      Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.mul hτs)
    have hP2 := Kit.Weight.Bdd.mul hab₁ hW (hc2s.of_le (by exact_mod_cast le_top))
        (hs2s.of_le (by exact_mod_cast le_top)) hc2B hsin2
    have hP3 := Kit.Weight.Bdd.mul hab₁ hW (hc3s.of_le (by exact_mod_cast le_top))
        (hc2s'.of_le (by exact_mod_cast le_top)) hc3B hcos2
    have hP3' :=
      Kit.Weight.Bdd.const_mul hab₁ (-1) ((hc3s.mul hc2s').of_le (by exact_mod_cast le_top)) hP3
    rw [show |(-1 : ℝ)| * (2 ^ (a + 1) * M * ((CD + CD) / 2) * M) =
        2 ^ (a + 1) * M * ((CD + CD) / 2) * M by norm_num] at hP3'
    have hS12 := Kit.Weight.Bdd.add hab₁ (hc1s.of_le (by exact_mod_cast le_top))
        ((hc2s.mul hs2s).of_le (by exact_mod_cast le_top))
      hc1B hP2
    have hS := Kit.Weight.Bdd.add hab₁ ((hc1s.add (hc2s.mul hs2s)).of_le (by exact_mod_cast le_top))
      ((contDiffOn_const.mul (hc3s.mul hc2s')).of_le (by exact_mod_cast le_top)) hS12 hP3'
    have heq :
        EqOn (fun s ↦ inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
          ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s))))
        (fun s ↦
          ((inner ℝ (e 0) (Reg.siteD T l' s (e 1)) +
            (-1) * inner ℝ (e 1) (Reg.siteD T l' s (e 0))) / 2 +
          (inner ℝ (e 0) (Reg.siteD T l' s (e 0)) +
            (-1) * inner ℝ (e 1) (Reg.siteD T l' s (e 1))) / 2 *
            Real.sin (2 * T.tauTilt l' s)) +
          (-1) * ((inner ℝ (e 0) (Reg.siteD T l' s (e 1)) +
            1 * inner ℝ (e 1) (Reg.siteD T l' s (e 0))) / 2 *
            Real.cos (2 * T.tauTilt l' s))) (Icc a₁ b₁) := by
      intro s hs
      obtain ⟨_, hξNne⟩ := hxine s (hsubE hs)
      obtain ⟨-, hunitN, -⟩ := fan_err_exceptional_aux_G_unit (T.xiN l' s) (T.N l') hNl
      have hu : ‖T.xi l' s‖⁻¹ • T.xi l' s = unitVec (T.xiN l' s) := hunitN
      have h4 := (fan_frame T l' l' s hξNne hξNne (Reg.siteD T l' s)).2.2.2.1
      change inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
          ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s))) = _
      rw [hu, h4]
      ring
    exact (fan_err_exceptional_aux_G_congr heq (by rw [hF]; exact hS)) i hi
  exact fan_kit_aux_glue htIn0 htInk htkk hXs hIcc t' ht'

/-- The error rows of the fan for the finitely many exceptional layers, the ones that cannot afford
the order, in the same form as `fan_err_rows`. -/
theorem fan_err_exceptional (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n a : ℕ) (ha : a ≤ n)
    (hsites : LayersStructGauge Cg T n) (hfan : FanBounds T a)
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i)
    (hshear' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k → ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (T.Omega l) (Ici 0) t'| ≤ C * T.sigmaFlat l * T.Ufan l k i)
    (hlogA' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
          ∀ t' ∈ Ico (T.t k) (T.t (k + 1)),
      |iteratedDerivWithin i (fun x ↦ Real.log (T.Agrad l x)) (Ici 0) t'| ≤ C * T.Ufan l k i) :
    ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k → (T.P l').m0 < n →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), T.manStart (l' + 1) ≤ t' →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (Ici 0) t'‖ ≤
            C * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k i ∧
        ‖iteratedDerivWithin i (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) t'‖ ≤
            C * T.psi0 (l' + 1) ^ 2 * T.Agrad l' t' * T.Ufan l' k i ∧
        |iteratedDerivWithin i
            (fun s ↦ inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
              ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s)))) (Ici 0) t'| ≤
            C * T.psi0 (l' + 1) ^ 3 * T.varpiS l' * T.Ufan l' k i := by
  have hFS := fan_sched NStar T hT.toCore
  obtain ⟨l₀, hl₀⟩ := hFS.exceptional n
  set P : ℕ → ℝ → Prop := fun l C ↦ 1 ≤ l → (T.P l).m0 < n → ∀ i ≤ a + 1, ∀ k, 1 ≤ k → l ≤ k →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), T.manStart (l + 1) ≤ t' →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T l s - T.Omega l s • Layer.shearCLM (T.xi l s)) (Ici 0) t'‖ ≤
            C * T.psi0 (l + 1) * T.varpiS l * T.Ufan l k i ∧
        ‖iteratedDerivWithin i (fun s ↦ Reg.siteG T l s - T.Theta l s • T.xi l s) (Ici 0) t'‖ ≤
            C * T.psi0 (l + 1) ^ 2 * T.Agrad l t' * T.Ufan l k i ∧
        |iteratedDerivWithin i
            (fun s ↦ inner ℝ (‖T.xi l s‖⁻¹ • T.xi l s)
              ((Reg.siteD T l s) (perp (‖T.xi l s‖⁻¹ • T.xi l s)))) (Ici 0) t'| ≤
            C * T.psi0 (l + 1) ^ 3 * T.varpiS l * T.Ufan l k i
  have hmono : ∀ l C C', C ≤ C' → P l C → P l C' := by
    intro l C C' hCC' h hl1 hg i hi k hk hlk t' ht' hman
    obtain ⟨h1, h2, h3⟩ := h hl1 hg i hi k hk hlk t' ht' hman
    have hψ : 0 ≤ T.psi0 (l + 1) := (hFS.pos l).1.le
    have hϖ : 0 ≤ T.varpiS l := (hFS.pos l).2.le
    have hU : 0 ≤ T.Ufan l k i := (hFS.U_pos l k i hlk).le
    have hA : 0 ≤ T.Agrad l t' := by unfold TowerData.Agrad; positivity
    exact ⟨h1.trans (by gcongr), h2.trans (by gcongr), h3.trans (by gcongr)⟩
  have hex : ∀ l, ∃ C, P l C := by
    intro l
    by_cases hl1 : 1 ≤ l
    · obtain ⟨CD, hCD⟩ := fan_err_exceptional_aux_D NStar Cg hNuni T hT n a ha hsites hfan
          htilt' hshear' l hl1
      obtain ⟨CG, hCG⟩ := fan_err_exceptional_aux_G NStar Cg hNuni T hT n a ha hsites hfan htilt'
          hshear' hlogA' l hl1
      obtain ⟨CX, hCX⟩ := fan_err_exceptional_aux_cross NStar Cg hNuni T hT n a ha hsites hfan
          htilt' hshear' l hl1
      have hψ : 0 < T.psi0 (l + 1) := (hFS.pos l).1
      have hϖ : 0 < T.varpiS l := (hFS.pos l).2
      refine ⟨max (CD / (T.psi0 (l + 1) * T.varpiS l))
          (max (CG / T.psi0 (l + 1) ^ 2) (CX / (T.psi0 (l + 1) ^ 3 * T.varpiS l))),
        fun _ _ i hi k _ hlk t' ht' hman ↦ ⟨?_, ?_, ?_⟩⟩
      · have h := hCD i hi k hlk t' ht' hman
        have hU : 0 ≤ T.Ufan l k i := (hFS.U_pos l k i hlk).le
        calc _ ≤ CD * T.Ufan l k i := h
          _ = (CD / (T.psi0 (l + 1) * T.varpiS l)) * T.psi0 (l + 1) * T.varpiS l *
              T.Ufan l k i := by
              field_simp
          _ ≤ _ := by gcongr; exact le_max_left _ _
      · have h := hCG i hi k hlk t' ht' hman
        have hU : 0 ≤ T.Ufan l k i := (hFS.U_pos l k i hlk).le
        have hA : 0 ≤ T.Agrad l t' := by unfold TowerData.Agrad; positivity
        calc _ ≤ CG * T.Agrad l t' * T.Ufan l k i := h
          _ = (CG / T.psi0 (l + 1) ^ 2) * T.psi0 (l + 1) ^ 2 * T.Agrad l t' * T.Ufan l k i := by
              field_simp
          _ ≤ _ := by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
      · have h := hCX i hi k hlk t' ht' hman
        have hU : 0 ≤ T.Ufan l k i := (hFS.U_pos l k i hlk).le
        calc _ ≤ CX * T.Ufan l k i := h
          _ = (CX / (T.psi0 (l + 1) ^ 3 * T.varpiS l)) * T.psi0 (l + 1) ^ 3 * T.varpiS l *
              T.Ufan l k i := by
              field_simp
          _ ≤ _ := by gcongr; exact (le_max_right _ _).trans (le_max_right _ _)
    · exact ⟨0, fun h ↦ absurd h hl1⟩
  obtain ⟨C, -, hC⟩ := fan_kit_aux_finmax P hmono hex l₀
  refine ⟨C, fun i hi k hk l' hl1 hlk hguard t' ht' hman ↦ ?_⟩
  have hl' : l' ≤ l₀ := by
    by_contra h
    push Not at h
    have h1 := hl₀ l' h.le
    have h2 : Tower.m0β (T.P l').β = (T.P l').m0 := rfl
    rw [h2] at h1
    omega
  exact hC l' hl' hl1 hguard i hi k hk hlk t' ht' hman

end SolutionConstruction
end BoussinesqBlowup
