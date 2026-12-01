/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStepSlow.Riccati
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness

public import EulerBlowup.SolutionConstruction.FanRing.Exceptional.FanKit

/-!
# The exceptional error

The bounds on the exceptional error of the site fields (`fan_err_exceptional_ring`): time rows of
the velocity and swirl gradient errors and of the cross strain of each older layer at order
`a + 1`, from crude weighted rows of the site velocity and swirl gradients
(`fan_err_exceptional_ring_s_cyl_0_aux_crude`, `fan_err_exceptional_ring_s_cyl_0_aux_G_crude`). The
`fan_step_logA_ring_s_cyl_8_aux_...` lemmas bound the amplitude error term
`c Omega A_grad⁻¹ ⟨ξ̂^⊥, G⟩` of the step for `log A_grad`. The fan kit, the reduced form it gives
and the first reading of the fan are in
`EulerBlowup.SolutionConstruction.FanRing.Exceptional.FanKit`.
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

/-- `siteD - f shear` is smooth on a set where the wave vector is nonzero. -/
private theorem fan_err_exceptional_ring_s_cyl_0_aux_errsm (T : TowerData κc Pr) (l' : ℕ)
    (S : Set ℝ) (f : ℝ → ℝ)
    (hne' : ∀ s ∈ S, T.xiN l' s ≠ 0) (hsite : ContDiffOn ℝ ∞ (Reg.siteD T l') S)
    (hτ : ContDiffOn ℝ ∞ (T.tauTilt l') S) (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fun s ↦ Reg.siteD T l' s - f s • Layer.shearCLM (T.xi l' s)) S := by
  set dy : ℝ → (R2 →L[ℝ] R2) := fun τ ↦
    (innerSL ℝ ((-Real.sin τ) • e 0 + Real.cos τ • e 1 : R2)).smulRight
      (perp ((-Real.sin τ) • e 0 + Real.cos τ • e 1)) with hdydef
  have hdy : ∀ s ∈ S, Layer.shearCLM (T.xi l' s) = dy (T.tauTilt l' s) := by
    intro s hs
    obtain ⟨hu, -⟩ := fan_frame T l' l' s (hne' s hs) (hne' s hs) 0
    have hN : 0 < T.N l' := TowerEstimates.TowerData.amp_ode_aux_N_pos T l'
    rw [show T.xi l' s = T.N l' • T.xiN l' s from rfl, fan_frame_aux_shear_smul _ hN.ne']
    ext x i
    rw [fan_frame_aux_shear_apply _ _ (hne' s hs), hu, hdydef]
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hdyC : ContDiffOn ℝ ∞ (fun s ↦ Layer.shearCLM (T.xi l' s)) S := by
    have h := fan_kit_aux_dyad_smooth.comp_contDiffOn hτ
    exact h.congr fun s hs ↦ hdy s hs
  exact hsite.sub (hf.smul hdyC)

/-- Each node is smooth along the stage. -/
private theorem fan_err_exceptional_ring_s_cyl_0_aux_node_smooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
      ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hIk : T.pl.t (k + 1) ∈ T.pl.I (k + 1) := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨-, -, hSt, -, -⟩ := hT.older (k + 1) (by omega) (T.pl.t (k + 1)) hIk i hi1 hik
  obtain ⟨R, -, -, Kc', hH, -, -⟩ := hSt
  refine hH.wf.smoothxc.congr fun τ hτ ↦ ?_
  have hτ' : T.pl.tIn i ≤ τ ∧ τ ≤ T.pl.t (k + 1) := hτ
  change T.node i τ = T.node i (max (min τ (T.pl.t (k + 1))) (T.pl.tIn i)) +
      (τ - max (min τ (T.pl.t (k + 1))) (T.pl.tIn i)) •
    derivWithin (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1)))
      (max (min τ (T.pl.t (k + 1))) (T.pl.tIn i))
  rw [min_eq_left hτ'.2, max_eq_left hτ'.1]; simp

/-- Each conjugation factor is smooth along the stage. -/
private theorem fan_err_exceptional_ring_s_cyl_0_aux_conj_smooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k + 1) :
      ContDiffOn ℝ ∞ (T.conjFactor i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))) := by
  have hrad : ContDiff ℝ ∞ (fun y : R2 ↦ g.rad y) := by
    have e1 : (fun y : R2 ↦ g.rad y) = fun y ↦ g.r₀ + y 1 := by
      funext y; simp [RingGeom.rad, Ring3D.rr]
    rw [e1]; exact contDiff_const.add (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  unfold Tower.TowerData.conjFactor
  exact (hrad.comp_contDiffOn (fan_err_exceptional_ring_s_cyl_0_aux_node_smooth NStar Cr Cg K hK χ₀
      hχ η T hT k i hi1 hik)).div_const _

/-- The readers of the exceptional error: smoothness and rows of its ingredients. -/
private theorem fan_err_exceptional_ring_s_cyl_0_aux_read (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (a : ℕ) (hfan : FanBoundsR T a)
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i)
    (hconjΩ : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
          b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam → ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) (a + 1) (fun s ↦
          T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b')) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, 1 ≤ k → ∀ l', l' ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
          b' < T.pl.t (k + 1) →
      Kit.Weight.SubMult M (fun i ↦ T.pl.Ufan l' k i) ∧ 1 ≤ T.pl.Ufan l' k 0 ∧
      (∀ y ∈ Icc a' b', T.pl.xiN l' y ≠ 0) ∧
      ContDiffOn ℝ ∞ (T.pl.tauTilt l') (Icc a' b') ∧
          ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
      ContDiffOn ℝ ∞ (T.pl.Agrad l') (Icc a' b') ∧ ContDiffOn ℝ ∞ (Reg.siteD T.pl l') (Icc a' b') ∧
      Kit.Weight.Bdd (M * T.pl.psi0 (l' + 1)) (fun i ↦ T.pl.Ufan l' k i) (a + 1)
          (T.pl.tauTilt l') (Icc a' b') ∧
      Kit.Weight.Bdd (M * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan l' k i) (a + 1) (fun s ↦
          T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
      Kit.Weight.Bdd M (fun i ↦ T.pl.Ufan l' k i) (a + 1) (fun x ↦
          Real.sin (T.pl.tauTilt l' x)) (Icc a' b') ∧
      Kit.Weight.Bdd M (fun i ↦ T.pl.Ufan l' k i) (a + 1) (fun x ↦
          Real.cos (T.pl.tauTilt l' x)) (Icc a' b') ∧
      Kit.Weight.Bdd M (fun i ↦ T.pl.Ufan l' k i) (a + 1) (fun x ↦
          Real.sin (2 * T.pl.tauTilt l' x)) (Icc a' b') ∧
      Kit.Weight.Bdd M (fun i ↦ T.pl.Ufan l' k i) (a + 1) (fun x ↦ Real.cos (2 * T.pl.tauTilt l' x))
          (Icc a' b') := by
  have hcur := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨M₀, hM₀1, hkit⟩ := fan_kit_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode a hfan hcur
  obtain ⟨hψmono, -, hpos3, -, -, -, hUsum, -, -, -, -, -⟩ := hcur
  obtain ⟨Cτ, hCτ⟩ := htilt'
  obtain ⟨CΩ, _, hCΩ⟩ := hconjΩ
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  set Cτ' : ℝ := max Cτ 0
  set CΩ' : ℝ := max CΩ 0
  have hCτ'0 : 0 ≤ Cτ' := le_max_right _ _
  have hCΩ'0 : 0 ≤ CΩ' := le_max_right _ _
  set Fτ : ℝ := 2 * Cτ' * T.pl.psi0 1 with hFτ
  have hψ1 : 0 < T.pl.psi0 1 := (hpos3 0).1
  have hFτ0 : 0 ≤ Fτ := by rw [hFτ]; positivity
  have hM₀0 : 0 ≤ M₀ := by linarith
  set Csc : ℝ := (Fτ + 1) * (2 ^ (a + 1) * M₀ * (Fτ ^ 2 + 1) + 1) ^ (a + 1) with hCsc
  have hCsc0 : 0 ≤ Csc := by rw [hCsc]; positivity
  set M : ℝ := M₀ + Cτ' + CΩ' + (Fτ + 1) * Csc with hMdef
  have hFC0 : 0 ≤ (Fτ + 1) * Csc := by positivity
  have hM1 : 1 ≤ M := by rw [hMdef]; linarith
  have hMM₀ : M₀ ≤ M := by rw [hMdef]; linarith
  refine ⟨M, hM1, fun k hk l' hl' a' b' ha' hab' hb' ↦ ?_⟩
  have htk0 : 0 ≤ T.pl.t k := by
    have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; exact this
  set a₀ : ℝ := (T.pl.t k + a') / 2 with ha₀
  set b₀ : ℝ := (b' + T.pl.t (k + 1)) / 2 with hb₀
  have ha₀k : T.pl.t k < a₀ := by rw [ha₀]; linarith
  have ha₀a : a₀ < a' := by rw [ha₀]; linarith
  have hbb₀ : b' < b₀ := by rw [hb₀]; linarith
  have hb₀k : b₀ < T.pl.t (k + 1) := by rw [hb₀]; linarith
  have ha₀0 : 0 ≤ a₀ := by linarith
  obtain ⟨_, hsm0, -, -, -⟩ := hkit k hk l' hl' a₀ b₀ ha₀k (by linarith) hb₀k
  obtain ⟨hxi, hsm, hSub, hU0, -⟩ := hkit k hk l' hl' a' b' ha' hab' hb'
  obtain ⟨hτs0, _, -, -, -⟩ := hsm0 l' hl'
  obtain ⟨hτs, _, hAs, hDs, -⟩ := hsm l' hl'
  obtain ⟨hΩs', hΩB0⟩ := hCΩ k hk l' hl' a' b' ha' hab' hb' l' le_rfl
  have hIco : ∀ x ∈ Icc a' b', x ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) := fun x hx ↦
    ⟨(ha₀k.trans ha₀a).le.trans hx.1, lt_of_le_of_lt hx.2 (hbb₀.trans hb₀k)⟩
  have hSubM : Kit.Weight.SubMult M (fun i ↦ T.pl.Ufan l' k i) :=
    ⟨hSub.pos, fun m n ↦ (hSub.mul_le m n).trans (mul_le_mul_of_nonneg_right hMM₀ (hSub.pos _).le)⟩
  have hWnn : ∀ i, 0 ≤ T.pl.Ufan l' k i := fun i ↦ (hSub.pos i).le
  have hψl : 0 < T.pl.psi0 (l' + 1) := (hpos3 l').1
  have hσl : 0 < T.pl.sigmaFlat l' := (hpos3 l').2.2
  have hFl : 0 ≤ Cτ' * T.pl.psi0 (l' + 1) := by positivity
  have hτB : Kit.Weight.Bdd (Cτ' * T.pl.psi0 (l' + 1)) (fun i ↦ T.pl.Ufan l' k i) (a + 1)
      (T.pl.tauTilt l') (Icc a' b') := by
    refine fan_kit_aux_read hτs0 ha₀0 ha₀a hab' hbb₀ fun i hi x hx ↦ ?_
    have h := hCτ i hi k hk l' hl' x (hIco x hx)
    rw [← hUsum l' k i hl'] at h
    calc |iteratedDerivWithin i (T.pl.tauTilt l') (Ici 0) x| ≤
          Cτ * (T.pl.psi0 (l' + 1) * T.pl.Ufan l' k i) := h
      _ ≤ Cτ' * (T.pl.psi0 (l' + 1) * T.pl.Ufan l' k i) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hψl.le (hWnn i))
      _ = Cτ' * T.pl.psi0 (l' + 1) * T.pl.Ufan l' k i := by ring
  have hΩB : Kit.Weight.Bdd (CΩ' * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan l' k i) (a + 1) (fun s ↦
      T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') :=
    hΩB0.mono le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) hσl.le) hSub
  have hψle : T.pl.psi0 (l' + 1) ≤ T.pl.psi0 1 := by cas
  have hFlle : Cτ' * T.pl.psi0 (l' + 1) ≤ Fτ := by rw [hFτ]; nlinarith
  have h2Flle : 2 * (Cτ' * T.pl.psi0 (l' + 1)) ≤ Fτ := by rw [hFτ]; nlinarith
  obtain ⟨hsin, hcos⟩ := fan_kit_aux_sincos hab' hSub hU0 hτs hFl (a + 1) hτB
  have hcm := fan_kit_aux_cmono (a + 1) hM₀0 hFl hFlle
  have h2τB : Kit.Weight.Bdd (2 * (Cτ' * T.pl.psi0 (l' + 1))) (fun i ↦ T.pl.Ufan l' k i) (a + 1)
      (fun x ↦ 2 * T.pl.tauTilt l' x) (Icc a' b') := by
    have h := hτB.const_mul hab' 2 (hτs.of_le (by exact_mod_cast le_top))
    rwa [show |(2 : ℝ)| = 2 by norm_num] at h
  have h2τs : ContDiffOn ℝ ∞ (fun x ↦ 2 * T.pl.tauTilt l' x) (Icc a' b') := contDiffOn_const.mul hτs
  obtain ⟨hsin2, hcos2⟩ := fan_kit_aux_sincos hab' hSub hU0 h2τs (by positivity) (a + 1) h2τB
  have hcm2 :=
    fan_kit_aux_cmono (a + 1) hM₀0 (by positivity : 0 ≤ 2 * (Cτ' * T.pl.psi0 (l' + 1))) h2Flle
  have hmonoF : ∀ {F F' : ℝ} {f : ℝ → ℝ},
      Kit.Weight.Bdd F (fun i ↦ T.pl.Ufan l' k i) (a + 1) f (Icc a' b') → F ≤ F' →
      Kit.Weight.Bdd F' (fun i ↦ T.pl.Ufan l' k i) (a + 1) f (Icc a' b') :=
        fun h hF ↦ h.mono le_rfl hF hSub
  have hsz1 : Cτ' * T.pl.psi0 (l' + 1) *
      ((Cτ' * T.pl.psi0 (l' + 1) + 1) *
        (2 ^ (a + 1) * M₀ * ((Cτ' * T.pl.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ (a + 1)) ≤ M := by
    calc _ ≤ Fτ * Csc := mul_le_mul hFlle hcm (by positivity) hFτ0
      _ ≤ (Fτ + 1) * Csc := mul_le_mul_of_nonneg_right (by linarith) hCsc0
      _ ≤ M := by rw [hMdef]; linarith
  have hsz2 : (Cτ' * T.pl.psi0 (l' + 1) + 1) *
      (2 ^ (a + 1) * M₀ * ((Cτ' * T.pl.psi0 (l' + 1)) ^ 2 + 1) + 1) ^ (a + 1) ≤ M := by
    calc _ ≤ Csc := hcm
      _ ≤ (Fτ + 1) * Csc := le_mul_of_one_le_left hCsc0 (by linarith)
      _ ≤ M := by rw [hMdef]; linarith
  have hsz3 : 2 * (Cτ' * T.pl.psi0 (l' + 1)) * ((2 * (Cτ' * T.pl.psi0 (l' + 1)) + 1) *
      (2 ^ (a + 1) * M₀ * ((2 * (Cτ' * T.pl.psi0 (l' + 1))) ^ 2 + 1) + 1) ^ (a + 1)) ≤ M := by
    calc _ ≤ Fτ * Csc := mul_le_mul h2Flle hcm2 (by positivity) hFτ0
      _ ≤ (Fτ + 1) * Csc := mul_le_mul_of_nonneg_right (by linarith) hCsc0
      _ ≤ M := by rw [hMdef]; linarith
  have hsz4 : ((2 * (Cτ' * T.pl.psi0 (l' + 1))) + 1) *
      (2 ^ (a + 1) * M₀ * ((2 * (Cτ' * T.pl.psi0 (l' + 1))) ^ 2 + 1) + 1) ^ (a + 1) ≤ M := by
    calc _ ≤ Csc := hcm2
      _ ≤ (Fτ + 1) * Csc := le_mul_of_one_le_left hCsc0 (by linarith)
      _ ≤ M := by rw [hMdef]; linarith
  refine ⟨hSubM, hU0, hxi l' (by omega), hτs, hΩs', hAs, hDs, ?_, ?_, hmonoF hsin hsz1,
      hmonoF hcos hsz2,
    hmonoF hsin2 hsz3, hmonoF hcos2 hsz4⟩
  · exact hmonoF hτB (mul_le_mul_of_nonneg_right (by rw [hMdef]; linarith) hψl.le)
  · exact hmonoF hΩB (mul_le_mul_of_nonneg_right (by rw [hMdef]; linarith) hσl.le)

/-- Crude weighted rows of the entries of the site velocity gradient from the layer structure. -/
private theorem fan_err_exceptional_ring_s_cyl_0_aux_crude (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (a : ℕ) (hfan : FanBoundsR T a)
    (n : ℕ) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n) (l' : ℕ) (hl1 : 1 ≤ l') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, l' ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
    b' < T.pl.t (k + 1) → ∀ p q : Fin 2,
      Kit.Weight.Bdd C (fun i ↦ T.pl.Ufan l' k i) (n + 1) (fun t ↦
        inner ℝ (e p) (Reg.siteD T.pl l' t (e q))) (Icc a' b') := by
  obtain ⟨Kc', -, hlay⟩ := hsites
  obtain ⟨L, Ls, Ls', Lv, Lv', -, -, -, -, -, -, -, -, -, -, hrows⟩ := hlay l' hl1
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hcur := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨M₀, -, hkit⟩ := fan_kit_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode a hfan hcur
  obtain ⟨C₁, hC₁0, hC₁⟩ := fan_kit_aux_finmax
    (fun j C ↦ j ≤ n + 1 → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn l' < t →
      ‖iteratedDerivWithin j (Reg.siteD T.pl l') (Ici 0) t‖ ≤ C)
    (fun j C C' hCC' h hj t ht htin ↦ (h hj t ht htin).trans hCC')
    (fun j ↦ by
      by_cases hj : j ≤ n + 1
      · obtain ⟨C, hC⟩ := hrows.siteCrude j hj
        exact ⟨C, fun _ t ht htin ↦ (hC t ht htin).2.2.2⟩
      · exact ⟨0, fun h ↦ absurd h hj⟩) (n + 1)
  have hϖ : 0 < T.pl.varpiS l' := (hFS.pos l').2
  set c : ℝ := (max 1 (T.pl.varpiS l')⁻¹) ^ (n + 1) with hcdef
  have hc1 : 1 ≤ c := one_le_pow₀ (le_max_left _ _)
  refine ⟨C₁ * c, by positivity, fun k hlk a' b' ha' hab' hb' p q ↦ ?_⟩
  have hk : 1 ≤ k := hl1.trans hlk
  have htk0 : 0 ≤ T.pl.t k := by
    have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; exact this
  set a₀ : ℝ := (T.pl.t k + a') / 2 with ha₀
  set b₀ : ℝ := (b' + T.pl.t (k + 1)) / 2 with hb₀
  have ha₀k : T.pl.t k < a₀ := by rw [ha₀]; linarith
  have ha₀a : a₀ < a' := by rw [ha₀]; linarith
  have hbb₀ : b' < b₀ := by rw [hb₀]; linarith
  have hb₀k : b₀ < T.pl.t (k + 1) := by rw [hb₀]; linarith
  have ha₀0 : 0 ≤ a₀ := by linarith
  obtain ⟨-, hsm0, -, -, -⟩ := hkit k hk l' hlk a₀ b₀ ha₀k (by linarith) hb₀k
  obtain ⟨-, -, -, hDs0, -⟩ := hsm0 l' hlk
  have hEs0 : ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (e p) (Reg.siteD T.pl l' t (e q))) (Icc a₀ b₀) := by
    have : (fun t ↦ inner ℝ (e p) (Reg.siteD T.pl l' t (e q))) =
        fun t ↦ ((innerSL ℝ (e p : R2)).comp (ContinuousLinearMap.apply ℝ R2 (e q)))
          (Reg.siteD T.pl l' t) := by
      rfl
    rw [this]; exact (ContinuousLinearMap.contDiff _).comp_contDiffOn hDs0
  have hUc : ∀ i ≤ n + 1, 1 ≤ c * T.pl.Ufan l' k i := by
    intro i hi
    have hUi : T.pl.varpiS l' ^ i ≤ T.pl.Ufan l' k i := hFS.U_own l' k i hlk
    have h1 : 1 ≤ (max 1 (T.pl.varpiS l')⁻¹) * T.pl.varpiS l' := by
      calc (1 : ℝ) = (T.pl.varpiS l')⁻¹ * T.pl.varpiS l' := by field_simp
        _ ≤ (max 1 (T.pl.varpiS l')⁻¹) * T.pl.varpiS l' :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hϖ.le
    have h2 : 1 ≤ ((max 1 (T.pl.varpiS l')⁻¹) * T.pl.varpiS l') ^ i := one_le_pow₀ h1
    rw [mul_pow] at h2
    have h3 : (max 1 (T.pl.varpiS l')⁻¹) ^ i ≤ c := by
      rw [hcdef]; exact pow_le_pow_right₀ (le_max_left _ _) hi
    calc (1 : ℝ) ≤ (max 1 (T.pl.varpiS l')⁻¹) ^ i * T.pl.varpiS l' ^ i := h2
      _ ≤ c * T.pl.Ufan l' k i := mul_le_mul h3 hUi (pow_nonneg hϖ.le i) (by linarith)
  refine fan_kit_aux_read hEs0 ha₀0 ha₀a hab' hbb₀ fun i hi x hx ↦ ?_
  have hx0 : 0 ≤ x := htk0.trans ((ha₀k.trans ha₀a).le.trans hx.1)
  have hxT : x < T.pl.Tstar := (lt_of_le_of_lt hx.2 (hbb₀.trans hb₀k)).trans (hSF.t_lt (k + 1))
  have hxin : T.pl.tIn l' < x := by
    have h1 : T.pl.tIn l' ≤ T.pl.t k := by
      change T.pl.t (l' - 1) ≤ T.pl.t k; exact hSF.t_strictMono.monotone (by omega)
    exact lt_of_le_of_lt h1 (ha₀k.trans (lt_of_lt_of_le ha₀a hx.1))
  have hcd : ContDiffWithinAt ℝ i (Reg.siteD T.pl l') (Ici 0) x :=
    (fan_err_exceptional_aux_cdwa hDs0 (lt_of_lt_of_le ha₀a hx.1) (lt_of_le_of_lt hx.2 hbb₀)).of_le
      (by exact_mod_cast le_top)
  have hent := fan_kit_aux_entry (uniqueDiffOn_Ici 0) (show x ∈ Ici (0 : ℝ) from hx0) hcd p q
  have hcr := hC₁ i hi hi x ⟨hx0, hxT⟩ hxin
  calc |iteratedDerivWithin i (fun t ↦ inner ℝ (e p) (Reg.siteD T.pl l' t (e q))) (Ici 0) x|
      ≤ ‖iteratedDerivWithin i (Reg.siteD T.pl l') (Ici 0) x‖ := hent
    _ ≤ C₁ := hcr
    _ = C₁ * 1 := (mul_one _).symm
    _ ≤ C₁ * (c * T.pl.Ufan l' k i) := mul_le_mul_of_nonneg_left (hUc i hi) hC₁0
    _ = C₁ * c * T.pl.Ufan l' k i := by ring

/-- Weighted rows of the velocity gradient error at order `a + 1`. -/
private theorem fan_err_exceptional_ring_s_cyl_0_aux_D (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (n a : ℕ) (ha : a ≤ n)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n) (hfan : FanBoundsR T a)
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i)
    (hconjΩ : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
          b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam → ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) (a + 1) (fun s ↦
          T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b'))
    (l' : ℕ) (hl1 : 1 ≤ l') :
    ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, l' ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
          T.pl.manStart (l' + 1) ≤ t' →
      ‖iteratedDerivWithin i (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
          Layer.shearCLM (T.pl.xi l' s)) (Ici 0) t'‖ ≤
        C * T.pl.Ufan l' k i := by
  obtain ⟨M, _, hread⟩ := fan_err_exceptional_ring_s_cyl_0_aux_read NStar Cr Cg K hK χ₀ hχ η T hT hΘ
      hnode a hfan htilt' hconjΩ
  obtain ⟨CD, _, hcrude⟩ :=
    fan_err_exceptional_ring_s_cyl_0_aux_crude NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode a hfan
        n hsites l' hl1
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  set FE : ℝ := CD + 2 ^ (a + 1) * M * (M * T.pl.sigmaFlat l') * (2 ^ (a + 1) * M * M * M)
  refine ⟨4 * FE, fun i hi k hlk t' ht' hman ↦ ?_⟩
  have hk : 1 ≤ k := hl1.trans hlk
  have htk0 : 0 ≤ T.pl.t k := by
    have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; exact this
  have htl0 : 0 ≤ T.pl.t l' := by
    have := hSF.t_strictMono.monotone (Nat.zero_le l'); rw [hSF.t_zero] at this; exact this
  have hU0 : ∀ j, 0 ≤ T.pl.Ufan l' k j := fun j ↦ (hFS.U_pos l' k j hlk).le
  have hBdd : ∀ a₁ b₁, T.pl.t k < a₁ → a₁ < b₁ → b₁ < T.pl.t (k + 1) → ∀ p q : Fin 2,
      Kit.Weight.Bdd FE (fun j ↦ T.pl.Ufan l' k j) (a + 1)
        (fun s ↦
          inner ℝ (e p) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s)) (e q))) (Icc a₁ b₁) := by
    intro a₁ b₁ ha₁ hab₁ hb₁ p q
    obtain ⟨hSub, _, hxi, hτs, hΩs, -, hDs, _, hΩB, hsin, hcos, -, -⟩ :=
      hread k hk l' hlk a₁ b₁ ha₁ hab₁ hb₁
    have hDpq := hcrude k hlk a₁ b₁ ha₁ hab₁ hb₁ p q
    have hsins : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (T.pl.tauTilt l' s)) (Icc a₁ b₁) :=
      Real.contDiff_sin.comp_contDiffOn hτs
    have hcoss : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (T.pl.tauTilt l' s)) (Icc a₁ b₁) :=
      Real.contDiff_cos.comp_contDiffOn hτs
    have hnsin : Kit.Weight.Bdd M (fun j ↦ T.pl.Ufan l' k j) (a + 1) (fun s ↦
        -Real.sin (T.pl.tauTilt l' s)) (Icc a₁ b₁) := by
      have h := hsin.const_mul hab₁ (-1) (hsins.of_le (by exact_mod_cast le_top))
      rw [abs_neg, abs_one, one_mul] at h
      exact fun m hm x hx ↦ by have := h m hm x hx; simpa only [neg_mul, one_mul] using this
    have hncos : Kit.Weight.Bdd M (fun j ↦ T.pl.Ufan l' k j) (a + 1) (fun s ↦
        -Real.cos (T.pl.tauTilt l' s)) (Icc a₁ b₁) := by
      have h := hcos.const_mul hab₁ (-1) (hcoss.of_le (by exact_mod_cast le_top))
      rw [abs_neg, abs_one, one_mul] at h
      exact fun m hm x hx ↦ by have := h m hm x hx; simpa only [neg_mul, one_mul] using this
    obtain ⟨u, v, huB, hvB, hus, hvs, huv⟩ :=
      fan_err_exceptional_aux_uv hcos hnsin hncos hsins hcoss p q
    have htop : ((a + 1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    have huvB : Kit.Weight.Bdd (2 ^ (a + 1) * M * M * M) (fun j ↦ T.pl.Ufan l' k j) (a + 1)
        (fun s ↦ u s * v s) (Icc a₁ b₁) :=
      Kit.Weight.Bdd.mul hab₁ hSub (hus.of_le htop) (hvs.of_le htop) huB hvB
    have huvs : ContDiffOn ℝ ∞ (fun s ↦ u s * v s) (Icc a₁ b₁) := hus.mul hvs
    have hΩuv : Kit.Weight.Bdd (2 ^ (a + 1) * M * (M * T.pl.sigmaFlat l') *
        (2 ^ (a + 1) * M * M * M)) (fun j ↦ T.pl.Ufan l' k j) (a + 1)
        (fun s ↦ (T.conjFactor l' s * T.pl.Omega l' s) * (u s * v s)) (Icc a₁ b₁) :=
      Kit.Weight.Bdd.mul hab₁ hSub (hΩs.of_le htop) (huvs.of_le htop) hΩB huvB
    have hΩuvs : ContDiffOn ℝ ∞ (fun s ↦ (T.conjFactor l' s * T.pl.Omega l' s) * (u s * v s))
        (Icc a₁ b₁) := hΩs.mul huvs
    have hneg : Kit.Weight.Bdd (2 ^ (a + 1) * M * (M * T.pl.sigmaFlat l') *
        (2 ^ (a + 1) * M * M * M)) (fun j ↦ T.pl.Ufan l' k j) (a + 1)
        (fun s ↦ (-1) * ((T.conjFactor l' s * T.pl.Omega l' s) * (u s * v s))) (Icc a₁ b₁) := by
      have h := hΩuv.const_mul hab₁ (-1) (hΩuvs.of_le htop)
      rwa [abs_neg, abs_one, one_mul] at h
    have hDs' : ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (e p) (Reg.siteD T.pl l' t (e q))) (Icc a₁ b₁) := by
      have : (fun t ↦ inner ℝ (e p) (Reg.siteD T.pl l' t (e q))) =
          fun t ↦ ((innerSL ℝ (e p : R2)).comp (ContinuousLinearMap.apply ℝ R2 (e q)))
            (Reg.siteD T.pl l' t) := by
        rfl
      rw [this]; exact (ContinuousLinearMap.contDiff _).comp_contDiffOn hDs
    have ha_succ : a + 1 ≤ n + 1 := Nat.succ_le_succ ha
    have hsum := Kit.Weight.Bdd.add hab₁ (hDs'.of_le htop) ((contDiffOn_const.mul hΩuvs).of_le htop)
        (hDpq.mono ha_succ le_rfl hSub) hneg
    have heq :
        EqOn (fun s ↦
          inner ℝ (e p) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s)) (e q)))
        (fun s ↦ inner ℝ (e p) (Reg.siteD T.pl l' s (e q)) +
          (-1) * ((T.conjFactor l' s * T.pl.Omega l' s) * (u s * v s))) (Icc a₁ b₁) := by
      intro s hs
      simp only [sub_apply, smul_apply, inner_sub_right, inner_smul_right,
        fan_err_exceptional_aux_dyad_entry T.pl l' hl1 s (hxi s hs) p q, huv s]
      ring
    intro m hm x hx
    rw [iteratedDerivWithin_congr heq hx]
    exact hsum m hm x hx
  obtain ⟨a_s, ha_s, hsmk, -⟩ := hfan.smooth k hk
  obtain ⟨hτsm, hΩsm, -, -⟩ := hsmk l' hlk
  have hdata : ∃ c a₂ : ℝ, T.pl.t l' ≤ a₂ ∧ 0 ≤ a₂ ∧ a₂ < c ∧ c ≤ t' ∧ T.pl.t k ≤ c ∧
      c < T.pl.t (k + 1) ∧
      Icc a₂ (T.pl.t (k + 1)) ⊆ Icc a_s (T.pl.t (k + 1)) := by
    rcases Nat.lt_or_ge l' k with hlt | hge
    · exact ⟨T.pl.t k, max a_s (T.pl.t l'), le_max_right _ _, htl0.trans (le_max_right _ _),
        max_lt ha_s (hSF.t_strictMono hlt), ht'.1, le_rfl, hSF.t_strictMono (Nat.lt_succ_self k),
        Icc_subset_Icc (le_max_left _ _) le_rfl⟩
    · have hkl : k = l' := le_antisymm hge hlk
      have hmm := (hT.state (k + 1) (by omega)).1.man_mem (k + 1) (by omega) le_rfl
      rw [Nat.add_sub_cancel] at hmm
      rw [← hkl] at hman
      have h1 : T.pl.t k < T.pl.manStart (k + 1) := hmm.1
      have h2 : T.pl.manStart (k + 1) < T.pl.t (k + 1) := hmm.2
      refine ⟨(T.pl.t k + T.pl.manStart (k + 1)) / 2, T.pl.t k, by rw [hkl], htk0,
          by linarith, by linarith,
        by linarith, by linarith, Icc_subset_Icc ha_s.le le_rfl⟩
  obtain ⟨c, a₂, hla₂, ha₂0, ha₂c, hct', hkc, hck1, hsubs⟩ := hdata
  obtain ⟨-, hsiteDera, -, -, hxinera, -, -, -, -, -, -⟩ :=
    fanBridge_G_pack NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.nring.choose hΘ.nring.choose_spec.choose
      hΘ.nring.choose_spec.choose_spec.1 hΘ.nring.choose_spec.choose_spec.2 hΘ.cg hΘ.cutR
      k hk l' hl1 hlk
  have htInl' : T.pl.tIn l' ≤ T.pl.t l' := by
    rw [show T.pl.tIn l' = T.pl.t (l' - 1) from rfl]; exact hSF.t_strictMono.monotone (by omega)
  have heraSub : Icc a₂ (T.pl.t (k + 1)) ⊆ Icc (T.pl.tIn l') (T.pl.t (k + 1)) :=
    Icc_subset_Icc (htInl'.trans hla₂) le_rfl
  have hconjF : ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s)
      (Icc a₂ (T.pl.t (k + 1))) :=
    ((fan_err_exceptional_ring_s_cyl_0_aux_conj_smooth NStar Cr Cg K hK χ₀ hχ η T
      hT k l' hl1 (by omega)).mono heraSub).mul (hΩsm.mono hsubs)
  have hEsm := fan_err_exceptional_ring_s_cyl_0_aux_errsm T.pl l' (Icc a₂ (T.pl.t (k + 1))) (fun s ↦
      T.conjFactor l' s * T.pl.Omega l' s)
    (fun s hs ↦ (hxinera s (heraSub hs)).2) (hsiteDera.mono heraSub) (hτsm.mono hsubs) hconjF
  have hEpq : ∀ p q : Fin 2, ContDiffOn ℝ ∞
      (fun s ↦
        inner ℝ (e p) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
          Layer.shearCLM (T.pl.xi l' s)) (e q))) (Icc a₂ (T.pl.t (k + 1))) := by
    intro p q
    have :
        (fun s ↦
          inner ℝ (e p) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s)) (e q))) =
        fun s ↦ ((innerSL ℝ (e p : R2)).comp (ContinuousLinearMap.apply ℝ R2 (e q)))
          (Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s)) := by
      rfl
    rw [this]; exact (ContinuousLinearMap.contDiff _).comp_contDiffOn hEsm
  have hglue : ∀ p q : Fin 2,
      |iteratedDerivWithin i (fun s ↦
          inner ℝ (e p) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
            Layer.shearCLM (T.pl.xi l' s)) (e q)))
        (Ici 0) t'| ≤ FE * T.pl.Ufan l' k i := by
    intro p q
    refine fan_kit_aux_glue ha₂0 ha₂c hck1 (hEpq p q) (fun a₁ b₁ hca hab₁ hb₁ x hx ↦ ?_)
        t' ⟨hct', ht'.2⟩
    exact hBdd a₁ b₁ (lt_of_le_of_lt hkc hca) hab₁ hb₁ p q i hi x hx
  have hcd : ContDiffWithinAt ℝ i (fun s ↦
      Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) • Layer.shearCLM (T.pl.xi l' s))
      (Ici 0) t' :=
    (fan_err_exceptional_aux_cdwa hEsm (lt_of_lt_of_le ha₂c hct') ht'.2).of_le
      (by exact_mod_cast le_top)
  calc ‖iteratedDerivWithin i (fun s ↦ Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
        Layer.shearCLM (T.pl.xi l' s)) (Ici 0) t'‖
      ≤ ∑ p : Fin 2, ∑ q : Fin 2, |iteratedDerivWithin i
          (fun s ↦
            inner ℝ (e p) ((Reg.siteD T.pl l' s - (T.conjFactor l' s * T.pl.Omega l' s) •
              Layer.shearCLM (T.pl.xi l' s)) (e q))) (Ici 0) t'| :=
        fan_err_exceptional_aux_normDeriv_clm (uniqueDiffOn_Ici 0) (show t' ∈
          Ici (0 : ℝ) from htk0.trans ht'.1) hcd
    _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, FE * T.pl.Ufan l' k i :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hglue p q
    _ = 4 * FE * T.pl.Ufan l' k i := by simp [Finset.sum_const]; ring

/-- Crude weighted rows of the site swirl gradient. -/
private theorem fan_err_exceptional_ring_s_cyl_0_aux_G_crude (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n : ℕ) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n) (l' : ℕ) (hl1 : 1 ≤ l') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → l' ≤ k → ∀ a b, T.pl.t k < a → a < b →
    b < T.pl.t (k + 1) → ∀ p : Fin 2,
      Kit.Weight.Bdd C (fun i ↦ T.pl.Ufan l' k i) (n + 1) (fun t ↦
        inner ℝ (e p) (Reg.siteG T.pl l' t)) (Icc a b) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨Kc', -, hlay⟩ := hsites
  obtain ⟨L, Ls, Ls', Lv, Lv', -, -, -, -, -, -, -, -, -, -, hLTR⟩ := hlay l' hl1
  obtain ⟨C₀, hC₀0, hC₀⟩ := fan_kit_aux_finmax
    (fun j C ↦ j ≤ n + 1 → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn l' < t →
      ‖iteratedDerivWithin j (Reg.siteG T.pl l') (Ici 0) t‖ ≤ C)
    (fun j C C' hCC' h hj t ht htin ↦ (h hj t ht htin).trans hCC')
    (fun j ↦ by
      by_cases hj : j ≤ n + 1
      · obtain ⟨C, hC⟩ := hLTR.siteCrude j hj
        exact ⟨C, fun _ t ht htin ↦ (hC t ht htin).2.2.1⟩
      · exact ⟨0, fun h ↦ absurd h hj⟩) (n + 1)
  set c₁ : ℝ := (max 1 (T.pl.varpiS l')⁻¹) ^ (n + 1)
  have hc₁0 : 0 ≤ c₁ := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  refine ⟨C₀ * c₁, mul_nonneg hC₀0 hc₁0, fun k hk hl'k a b ha hab hb p ↦ ?_⟩
  obtain ⟨hsiteG, -, -, -, -, -, -, htIn0, htInk, -, -⟩ :=
    fanBridge_G_pack NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.nring.choose hΘ.nring.choose_spec.choose
        hΘ.nring.choose_spec.choose_spec.1 hΘ.nring.choose_spec.choose_spec.2 hΘ.cg hΘ.cutR
        k hk l' hl1 hl'k
  have hf : ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (e p) (Reg.siteG T.pl l' t))
      (Icc (T.pl.tIn l') (T.pl.t (k + 1))) :=
    contDiffOn_const.inner ℝ hsiteG
  refine fan_kit_aux_read hf htIn0 (htInk.trans ha) hab hb (fun i hi x hx ↦ ?_)
  have hx0 : T.pl.tIn l' < x := htInk.trans (ha.trans_le hx.1)
  have hx1 : x < T.pl.t (k + 1) := lt_of_le_of_lt hx.2 hb
  have hcd : ContDiffWithinAt ℝ i (Reg.siteG T.pl l') (Ici 0) x :=
    (fan_err_exceptional_aux_cdwa hsiteG hx0 hx1).of_le (by exact_mod_cast le_top)
  have hxI : x ∈ Ici (0 : ℝ) := (htIn0.trans hx0.le : (0 : ℝ) ≤ x)
  have h1 := fan_read1_aux_ventry (uniqueDiffOn_Ici 0) hxI hcd p
  have h2 : ‖iteratedDerivWithin i (Reg.siteG T.pl l') (Ici 0) x‖ ≤ C₀ :=
    hC₀ i hi hi x ⟨hxI, hx1.trans (hSF.t_lt _)⟩ hx0
  obtain ⟨hU, -, hc⟩ := fan_err_exceptional_aux_G_varpi T.pl hFS l' k hl'k i
  calc |iteratedDerivWithin i (fun t ↦ inner ℝ (e p) (Reg.siteG T.pl l' t)) (Ici 0) x| ≤
        C₀ := h1.trans h2
    _ ≤ C₀ * (c₁ * T.pl.varpiS l' ^ i) := le_mul_of_one_le_right hC₀0 (hc n hi)
    _ ≤ C₀ * c₁ * T.pl.Ufan l' k i := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hc₁0) hC₀0

/-- Weighted rows of the swirl gradient error at order `a + 1`. -/
private theorem fan_err_exceptional_ring_s_cyl_0_aux_G (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (n a : ℕ) (ha : a ≤ n)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n) (hfan : FanBoundsR T a)
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i)
    (hconjΩ : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
          b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam → ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) (a + 1) (fun s ↦
          T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b'))
    (hlogA' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (fun x ↦ Real.log (T.pl.Agrad l x)) (Ici 0) t'| ≤ C * T.pl.Ufan l k i)
    (l' : ℕ) (hl1 : 1 ≤ l') :
    ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, l' ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
          T.pl.manStart (l' + 1) ≤ t' →
      ‖iteratedDerivWithin i (fun s ↦
          Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s) (Ici 0) t'‖ ≤
        C * T.pl.Agrad l' t' * T.pl.Ufan l' k i := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨M, hM1, hread⟩ :=
    fan_err_exceptional_ring_s_cyl_0_aux_read NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode a
        hfan htilt' hconjΩ
  obtain ⟨CG, hCG0, hcrude⟩ :=
    fan_err_exceptional_ring_s_cyl_0_aux_G_crude NStar Cr Cg K hK χ₀ hχ η T hT hΘ n hsites l' hl1
  obtain ⟨CA, hCA⟩ := hlogA'
  have hAfl : 0 < T.pl.Aflat l' := hSF.A_pos l'
  obtain ⟨QA, hQA⟩ : ∃ QA : ℝ, QA = 8 * T.pl.Aflat l' * (2 ^ (a + 1) * M * max CA 0 + 1) ^
      (a + 1) := ⟨_, rfl⟩
  have hQA0 : 0 ≤ QA := by rw [hQA]; positivity
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = CG + 2 ^ (a + 1) * M * QA * M := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  refine ⟨4 * F / T.pl.Aflat l', fun i hi k hl'k t' ht' _ ↦ ?_⟩
  have hk : 1 ≤ k := hl1.trans hl'k
  obtain ⟨hsiteG, -, hTheta, hxi, hxine, hA, -, htIn0, htInk, htlk, hNl⟩ :=
    fanBridge_G_pack NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.nring.choose hΘ.nring.choose_spec.choose
      hΘ.nring.choose_spec.choose_spec.1 hΘ.nring.choose_spec.choose_spec.2 hΘ.cg hΘ.cutR
      k hk l' hl1 hl'k
  have htkk : T.pl.t k < T.pl.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  have hgs : ∀ p : Fin 2, ContDiffOn ℝ ∞ (fun s ↦
      inner ℝ (e p) (Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s))
      (Icc (T.pl.tIn l') (T.pl.t (k + 1))) :=
        fun p ↦ contDiffOn_const.inner ℝ (hsiteG.sub (hTheta.smul hxi))
  have hIcc : ∀ p : Fin 2, ∀ a₁ b₁, T.pl.t k < a₁ → a₁ < b₁ → b₁ < T.pl.t (k + 1) → ∀ x ∈ Icc a₁ b₁,
      |iteratedDerivWithin i (fun s ↦
          inner ℝ (e p) (Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s)) (Icc a₁ b₁) x| ≤
        F * T.pl.Ufan l' k i := by
    intro p a₁ b₁ ha₁ hab₁ hb₁
    have hsubE : Icc a₁ b₁ ⊆ Icc (T.pl.tIn l') (T.pl.t (k + 1)) :=
      Icc_subset_Icc (htInk.trans ha₁).le hb₁.le
    have htl : ∀ x ∈ Icc a₁ b₁, T.pl.t l' ≤ x := fun x hx ↦ htlk.trans (ha₁.le.trans hx.1)
    obtain ⟨hW, hW0, -, hτs, -, hAs, -, -, -, hsin, hcos, -, -⟩ :=
      hread k hk l' hl'k a₁ b₁ ha₁ hab₁ hb₁
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = (T.pl.t k + a₁) / 2 := ⟨_, rfl⟩
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = (b₁ + T.pl.t (k + 1)) / 2 := ⟨_, rfl⟩
    have hka₀ : T.pl.t k < a₀ := by rw [ha₀]; linarith
    have ha₀a : a₀ < a₁ := by rw [ha₀]; linarith
    have hbb₀ : b₁ < b₀ := by rw [hb₀]; linarith
    have hb₀k : b₀ < T.pl.t (k + 1) := by rw [hb₀]; linarith
    obtain ⟨-, -, -, -, -, hA0s, -⟩ :=
      hread k hk l' hl'k a₀ b₀ hka₀ (ha₀a.trans (hab₁.trans hbb₀)) hb₀k
    have hsub0 : Icc a₀ b₀ ⊆ Icc (T.pl.tIn l') (T.pl.t (k + 1)) :=
      Icc_subset_Icc (htInk.trans hka₀).le hb₀k.le
    have htl0 : ∀ x ∈ Icc a₀ b₀, T.pl.t l' ≤ x := fun x hx ↦ htlk.trans (hka₀.le.trans hx.1)
    have h0a₀ : 0 ≤ a₀ := htIn0.trans (htInk.trans hka₀).le
    have hArow : Kit.Weight.Bdd QA (fun i ↦ T.pl.Ufan l' k i) (a + 1) (T.pl.Agrad l')
        (Icc a₁ b₁) := by
      rw [hQA]
      refine fan_err_exceptional_aux_G_Arows hW hW0 h0a₀ ha₀a hab₁ hbb₀ hA0s
        (fun x hx ↦ lt_of_lt_of_le (by linarith) (hA x (hsub0 hx) (htl0 x hx)).1)
        (fun x hx ↦ (hA x (hsub0 hx) (htl0 x hx)).2.1) (le_max_right _ _) (fun j hj1 hj x hx ↦ ?_)
      have hxI : x ∈ Ico (T.pl.t k) (T.pl.t (k + 1)) :=
        ⟨(ha₁.trans_le hx.1).le, lt_of_le_of_lt hx.2 hb₁⟩
      exact (hCA j hj1 hj k hk l' hl'k x hxI).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (fan_err_exceptional_aux_G_varpi T.pl hFS l' k hl'k j).2.1)
    have htr : ∀ p : Fin 2, ∃ tr : ℝ → ℝ, ContDiffOn ℝ ∞ tr (Icc a₁ b₁) ∧
        Kit.Weight.Bdd M (fun i ↦ T.pl.Ufan l' k i) (a + 1) tr (Icc a₁ b₁) ∧
        ∀ s ∈ Icc a₁ b₁, unitVec (T.pl.xiN l' s) p = tr s := by
      have hu : ∀ s ∈ Icc a₁ b₁, unitVec (T.pl.xiN l' s) =
          (-Real.sin (T.pl.tauTilt l' s)) • e 0 + Real.cos (T.pl.tauTilt l' s) • e 1 := fun s hs ↦
        (fan_frame T.pl l' l' s (hxine s (hsubE hs)).2 (hxine s (hsubE hs)).2 0).1
      refine Fin.forall_fin_two.2
          ⟨⟨fun s ↦ -1 * Real.sin (T.pl.tauTilt l' s), ?_, ?_, fun s hs ↦ ?_⟩,
        ⟨fun s ↦ Real.cos (T.pl.tauTilt l' s),
          Real.contDiff_cos.comp_contDiffOn hτs, hcos, fun s hs ↦ ?_⟩⟩
      · exact contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn hτs)
      · have := Kit.Weight.Bdd.const_mul hab₁ (-1)
            ((Real.contDiff_sin.comp_contDiffOn hτs).of_le (by exact_mod_cast le_top)) hsin
        rwa [show |(-1 : ℝ)| * M = M by norm_num] at this
      · rw [hu s hs]; simp [e]
      · rw [hu s hs]; simp [e]
    obtain ⟨tr, htrs, htrB, htreq⟩ := htr p
    have heq : EqOn (fun s ↦ inner ℝ (e p) (Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s))
        (fun s ↦ inner ℝ (e p) (Reg.siteG T.pl l' s) + T.pl.Agrad l' s * tr s) (Icc a₁ b₁) := by
      intro s hs
      obtain ⟨_, hξNne⟩ := hxine s (hsubE hs)
      have hΘ := (hA s (hsubE hs) (htl s hs)).2.2
      have hdec : T.pl.xi l' s = ‖T.pl.xi l' s‖ • unitVec (T.pl.xiN l' s) := by
        obtain ⟨hnorm, -, h3⟩ := fan_err_exceptional_aux_G_unit (T.pl.xiN l' s) (T.pl.N l') hNl
        change T.pl.N l' • T.pl.xiN l' s = ‖T.pl.N l' • T.pl.xiN l' s‖ • unitVec (T.pl.xiN l' s)
        rw [hnorm, ← smul_smul, ← h3 hξNne]
      change inner ℝ (e p) (Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s) =
          inner ℝ (e p) (Reg.siteG T.pl l' s) + T.pl.Agrad l' s * tr s
      rw [inner_sub_right, inner_smul_right, inner_e_left,
          inner_e_left,
        ← htreq s hs]
      conv_lhs => rw [hdec]
      rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, hΘ]
      ring
    have hEs : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e p) (Reg.siteG T.pl l' s)) (Icc a₁ b₁) :=
      (contDiffOn_const.inner ℝ hsiteG).mono hsubE
    have hEB : Kit.Weight.Bdd CG (fun i ↦ T.pl.Ufan l' k i) (a + 1) (fun s ↦
        inner ℝ (e p) (Reg.siteG T.pl l' s)) (Icc a₁ b₁) :=
      (hcrude k hk hl'k a₁ b₁ ha₁ hab₁ hb₁ p).mono (by omega) le_rfl hW
    have hprod := Kit.Weight.Bdd.mul hab₁ hW (hAs.of_le (by exact_mod_cast le_top))
        (htrs.of_le (by exact_mod_cast le_top))
      hArow htrB
    have hsum := Kit.Weight.Bdd.add hab₁ (hEs.of_le (by exact_mod_cast le_top))
      ((hAs.mul htrs).of_le (by exact_mod_cast le_top)) hEB hprod
    have hB : Kit.Weight.Bdd F (fun i ↦ T.pl.Ufan l' k i) (a + 1)
        (fun s ↦ inner ℝ (e p) (Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s))
          (Icc a₁ b₁) := by
      rw [hF]; exact fan_err_exceptional_aux_G_congr heq hsum
    exact hB i hi
  have hglue : ∀ p : Fin 2,
      |iteratedDerivWithin i (fun s ↦
        inner ℝ (e p) (Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s))
      (Ici 0) t'| ≤ F * T.pl.Ufan l' k i := fun p ↦
    fan_kit_aux_glue htIn0 htInk htkk (hgs p) (fun a₁ b₁ ha₁ hab₁ hb₁ ↦
      hIcc p a₁ b₁ ha₁ hab₁ hb₁) t' ht'
  have htIn' : T.pl.tIn l' < t' := htInk.trans_le ht'.1
  have hcd : ContDiffWithinAt ℝ i (fun s ↦
      Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s) (Ici 0) t' :=
    (fan_err_exceptional_aux_cdwa (hsiteG.sub (hTheta.smul hxi)) htIn' ht'.2).of_le
      (by exact_mod_cast le_top)
  have hvec := fan_err_exceptional_aux_normDeriv_vec (uniqueDiffOn_Ici 0)
      (htIn0.trans htIn'.le : (0 : ℝ) ≤ t') hcd
  have hAt : T.pl.Aflat l' / 2 ≤ T.pl.Agrad l' t' :=
    (hA t' ⟨htIn'.le, ht'.2.le⟩ (htlk.trans ht'.1)).1
  have hU0 : 0 ≤ T.pl.Ufan l' k i := (fan_err_exceptional_aux_G_varpi T.pl hFS l' k hl'k i).2.1
  calc ‖iteratedDerivWithin i (fun s ↦
        Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s) (Ici 0) t'‖
      ≤ ∑ p : Fin 2, |iteratedDerivWithin i (fun s ↦
        inner ℝ (e p) (Reg.siteG T.pl l' s - T.pl.Theta l' s • T.pl.xi l' s)) (Ici 0) t'| := hvec
    _ ≤ ∑ _ : Fin 2, F * T.pl.Ufan l' k i := Finset.sum_le_sum fun p _ ↦ hglue p
    _ = 2 * F * T.pl.Ufan l' k i := by rw [Fin.sum_univ_two]; ring
    _ ≤ 4 * F / T.pl.Aflat l' * T.pl.Agrad l' t' * T.pl.Ufan l' k i := by
        refine mul_le_mul_of_nonneg_right ?_ hU0
        rw [div_mul_eq_mul_div, le_div_iff₀ hAfl]
        nlinarith [mul_le_mul_of_nonneg_left
            (by linarith : T.pl.Aflat l' ≤ 2 * T.pl.Agrad l' t') hF0]

/-- Weighted rows of the cross strain at order `a + 1`. -/
private theorem fan_err_exceptional_ring_s_cyl_0_aux_cross (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (n a : ℕ) (ha : a ≤ n)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n) (hfan : FanBoundsR T a)
    (htilt' : ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i)
    (hconjΩ : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
          b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam → ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) (a + 1) (fun s ↦
          T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b'))
    (l' : ℕ) (hl1 : 1 ≤ l') :
    ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, l' ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
          T.pl.manStart (l' + 1) ≤ t' →
      |iteratedDerivWithin i
          (fun s ↦ inner ℝ (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)
            ((Reg.siteD T.pl l' s) (perp (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)))) (Ici 0) t'| ≤
        C * T.pl.Ufan l' k i := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨M, _, hread⟩ := fan_err_exceptional_ring_s_cyl_0_aux_read NStar Cr Cg K hK χ₀ hχ η T hT hΘ
      hnode a hfan htilt' hconjΩ
  obtain ⟨CD, _, hcrude⟩ :=
    fan_err_exceptional_ring_s_cyl_0_aux_crude NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnode a hfan
        n hsites l' hl1
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = (CD + CD) / 2 + 2 ^ (a + 1) * M * ((CD + CD) / 2) * M +
      2 ^ (a + 1) * M * ((CD + CD) / 2) * M :=
    ⟨_, rfl⟩
  refine ⟨F, fun i hi k hl'k t' ht' _ ↦ ?_⟩
  have hk : 1 ≤ k := hl1.trans hl'k
  obtain ⟨-, hsiteD, -, hxi, hxine, -, -, htIn0, htInk, -, hNl⟩ :=
    fanBridge_G_pack NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.nring.choose hΘ.nring.choose_spec.choose
      hΘ.nring.choose_spec.choose_spec.1 hΘ.nring.choose_spec.choose_spec.2 hΘ.cg hΘ.cutR
      k hk l' hl1 hl'k
  have htkk : T.pl.t k < T.pl.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  obtain ⟨Lp, hLp⟩ := timeRows_props_aux_perpL
  have hne' : ∀ s ∈ Icc (T.pl.tIn l') (T.pl.t (k + 1)), ‖T.pl.xi l' s‖ ≠ 0 :=
    fun s hs ↦ norm_ne_zero_iff.2 (hxine s hs).1
  have hunit : ContDiffOn ℝ ∞ (fun s ↦ ‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)
      (Icc (T.pl.tIn l') (T.pl.t (k + 1))) :=
    ((hxi.norm ℝ fun s hs ↦ (hxine s hs).1).inv hne').smul hxi
  have hperp : ContDiffOn ℝ ∞ (fun s ↦ perp (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s))
      (Icc (T.pl.tIn l') (T.pl.t (k + 1))) :=
    (Lp.contDiff.comp_contDiffOn hunit).congr fun s _ ↦ (hLp _).symm
  have hXs : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)
      ((Reg.siteD T.pl l' s) (perp (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)))) (Icc (T.pl.tIn l')
        (T.pl.t (k + 1))) :=
    hunit.inner ℝ (hsiteD.clm_apply hperp)
  have hIcc : ∀ a₁ b₁, T.pl.t k < a₁ → a₁ < b₁ → b₁ < T.pl.t (k + 1) → ∀ x ∈ Icc a₁ b₁,
      |iteratedDerivWithin i (fun s ↦ inner ℝ (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)
        ((Reg.siteD T.pl l' s) (perp (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)))) (Icc a₁ b₁) x| ≤
          F * T.pl.Ufan l' k i := by
    intro a₁ b₁ ha₁ hab₁ hb₁
    have hsubE : Icc a₁ b₁ ⊆ Icc (T.pl.tIn l') (T.pl.t (k + 1)) :=
      Icc_subset_Icc (htInk.trans ha₁).le hb₁.le
    obtain ⟨hW, -, -, hτs, -, -, hDs, -, -, -, -, hsin2, hcos2⟩ :=
      hread k hk l' hl'k a₁ b₁ ha₁ hab₁ hb₁
    have hE := fun p q ↦ hcrude k hl'k a₁ b₁ ha₁ hab₁ hb₁ p q
    have hEs : ∀ p q : Fin 2,
        ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (e p) (Reg.siteD T.pl l' t (e q))) (Icc a₁ b₁) :=
      fun p q ↦ contDiffOn_const.inner ℝ (hDs.clm_apply contDiffOn_const)
    have hEB : ∀ p q : Fin 2, Kit.Weight.Bdd CD (fun i ↦ T.pl.Ufan l' k i) (a + 1)
        (fun t ↦ inner ℝ (e p) (Reg.siteD T.pl l' t (e q))) (Icc a₁ b₁) :=
          fun p q ↦ (hE p q).mono (by omega) le_rfl hW
    have hhalf : ∀ (f g : ℝ → ℝ), ContDiffOn ℝ ∞ f (Icc a₁ b₁) → ContDiffOn ℝ ∞ g (Icc a₁ b₁) →
        Kit.Weight.Bdd CD (fun i ↦ T.pl.Ufan l' k i) (a + 1) f (Icc a₁ b₁) →
        Kit.Weight.Bdd CD (fun i ↦ T.pl.Ufan l' k i) (a + 1) g (Icc a₁ b₁) → ∀ σ : ℝ, |σ| = 1 →
        ContDiffOn ℝ ∞ (fun t ↦ (f t + σ * g t) / 2) (Icc a₁ b₁) ∧
        Kit.Weight.Bdd ((CD + CD) / 2) (fun i ↦ T.pl.Ufan l' k i) (a + 1)
          (fun t ↦ (f t + σ * g t) / 2) (Icc a₁ b₁) := by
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
    have hs2s : ContDiffOn ℝ ∞ (fun x ↦ Real.sin (2 * T.pl.tauTilt l' x)) (Icc a₁ b₁) :=
      Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul hτs)
    have hc2s' : ContDiffOn ℝ ∞ (fun x ↦ Real.cos (2 * T.pl.tauTilt l' x)) (Icc a₁ b₁) :=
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
        EqOn (fun s ↦ inner ℝ (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)
          ((Reg.siteD T.pl l' s) (perp (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s))))
        (fun s ↦
          ((inner ℝ (e 0) (Reg.siteD T.pl l' s (e 1)) +
            (-1) * inner ℝ (e 1) (Reg.siteD T.pl l' s (e 0))) / 2 +
          (inner ℝ (e 0) (Reg.siteD T.pl l' s (e 0)) +
            (-1) * inner ℝ (e 1) (Reg.siteD T.pl l' s (e 1))) / 2 *
            Real.sin (2 * T.pl.tauTilt l' s)) +
          (-1) * ((inner ℝ (e 0) (Reg.siteD T.pl l' s (e 1)) +
            1 * inner ℝ (e 1) (Reg.siteD T.pl l' s (e 0))) / 2 *
            Real.cos (2 * T.pl.tauTilt l' s))) (Icc a₁ b₁) := by
      intro s hs
      obtain ⟨_, hξNne⟩ := hxine s (hsubE hs)
      obtain ⟨-, hunitN, -⟩ := fan_err_exceptional_aux_G_unit (T.pl.xiN l' s) (T.pl.N l') hNl
      have hu : ‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s = unitVec (T.pl.xiN l' s) := hunitN
      have h4 := (fan_frame T.pl l' l' s hξNne hξNne (Reg.siteD T.pl l' s)).2.2.2.1
      change inner ℝ (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s)
          ((Reg.siteD T.pl l' s) (perp (‖T.pl.xi l' s‖⁻¹ • T.pl.xi l' s))) = _
      rw [hu, h4]
      ring
    exact (fan_err_exceptional_aux_G_congr heq (by rw [hF]; exact hS)) i hi
  exact fan_kit_aux_glue htIn0 htInk htkk hXs hIcc t' ht'

/-- The exceptional error bounds: time rows of the velocity and swirl gradient errors and of the
cross strain of each older layer, of sizes `ψ₀ varpiS`, `ψ₀² A_grad` and `ψ₀³ varpiS` times
`Ufan`. -/
theorem fan_err_exceptional_ring (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hnode : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))))
    (n a : ℕ) (ha : a ≤ n)
    (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n) (hfan : FanBoundsR T a)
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
    (hlogA' : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
          ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (fun x ↦ Real.log (T.pl.Agrad l x)) (Ici 0) t'| ≤
          C * T.pl.Ufan l k i) :
    ∃ C : ℝ, ∀ i ≤ a + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k → (T.pl.P l').m0 < n →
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
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hconjΩ : ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam → ContDiffOn ℝ ∞ (fun s ↦ T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') ∧
        Kit.Weight.Bdd (Mc * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) (a + 1) (fun s ↦
          T.conjFactor l' s * T.pl.Omega l' s) (Icc a' b') := by
    grind
  obtain ⟨l₀, hl₀⟩ := hFS.exceptional n
  set P : ℕ → ℝ → Prop := fun l C ↦ 1 ≤ l → (T.pl.P l).m0 < n → ∀ i ≤ a + 1, ∀ k, 1 ≤ k → l ≤ k →
      ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), T.pl.manStart (l + 1) ≤ t' →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T.pl l s - (T.conjFactor l s * T.pl.Omega l s) • Layer.shearCLM (T.pl.xi l s))
          (Ici 0) t'‖ ≤
            C * T.pl.psi0 (l + 1) * T.pl.varpiS l * T.pl.Ufan l k i ∧
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteG T.pl l s - T.pl.Theta l s • T.pl.xi l s) (Ici 0) t'‖ ≤
            C * T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l t' * T.pl.Ufan l k i ∧
        |iteratedDerivWithin i
            (fun s ↦ inner ℝ (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)
              ((Reg.siteD T.pl l s) (perp (‖T.pl.xi l s‖⁻¹ • T.pl.xi l s)))) (Ici 0) t'| ≤
            C * T.pl.psi0 (l + 1) ^ 3 * T.pl.varpiS l * T.pl.Ufan l k i
  have hmono : ∀ l C C', C ≤ C' → P l C → P l C' := by
    intro l C C' hCC' h hl1 hg i hi k hk hlk t' ht' hman
    obtain ⟨h1, h2, h3⟩ := h hl1 hg i hi k hk hlk t' ht' hman
    have hψ : 0 ≤ T.pl.psi0 (l + 1) := (hFS.pos l).1.le
    have hϖ : 0 ≤ T.pl.varpiS l := (hFS.pos l).2.le
    have hU : 0 ≤ T.pl.Ufan l k i := (hFS.U_pos l k i hlk).le
    have hA : 0 ≤ T.pl.Agrad l t' := by unfold TowerData.Agrad; positivity
    exact ⟨h1.trans (by gcongr), h2.trans (by gcongr), h3.trans (by gcongr)⟩
  have hex : ∀ l, ∃ C, P l C := by
    intro l
    by_cases hl1 : 1 ≤ l
    · obtain ⟨CD, hCD⟩ := fan_err_exceptional_ring_s_cyl_0_aux_D NStar Cr Cg K hK χ₀ hχ η T hT hΘ
          hnode n a ha hsites hfan htilt' hconjΩ l hl1
      obtain ⟨CG, hCG⟩ := fan_err_exceptional_ring_s_cyl_0_aux_G NStar Cr Cg K hK χ₀ hχ η T hT hΘ
          hnode n a ha hsites hfan htilt' hconjΩ hlogA' l hl1
      obtain ⟨CX, hCX⟩ := fan_err_exceptional_ring_s_cyl_0_aux_cross NStar Cr Cg K hK χ₀ hχ η T hT
          hΘ hnode n a ha hsites hfan htilt' hconjΩ l hl1
      have hψ : 0 < T.pl.psi0 (l + 1) := (hFS.pos l).1
      have hϖ : 0 < T.pl.varpiS l := (hFS.pos l).2
      refine ⟨max (CD / (T.pl.psi0 (l + 1) * T.pl.varpiS l))
          (max (CG / T.pl.psi0 (l + 1) ^ 2) (CX / (T.pl.psi0 (l + 1) ^ 3 * T.pl.varpiS l))),
        fun _ _ i hi k _ hlk t' ht' hman ↦ ⟨?_, ?_, ?_⟩⟩
      · have h := hCD i hi k hlk t' ht' hman
        have hU : 0 ≤ T.pl.Ufan l k i := (hFS.U_pos l k i hlk).le
        calc _ ≤ CD * T.pl.Ufan l k i := h
          _ = (CD / (T.pl.psi0 (l + 1) * T.pl.varpiS l)) * T.pl.psi0 (l + 1) * T.pl.varpiS l *
              T.pl.Ufan l k i := by
              field_simp
          _ ≤ _ := by gcongr; exact le_max_left _ _
      · have h := hCG i hi k hlk t' ht' hman
        have hU : 0 ≤ T.pl.Ufan l k i := (hFS.U_pos l k i hlk).le
        have hA : 0 ≤ T.pl.Agrad l t' := by unfold TowerData.Agrad; positivity
        calc _ ≤ CG * T.pl.Agrad l t' * T.pl.Ufan l k i := h
          _ = (CG / T.pl.psi0 (l + 1) ^ 2) * T.pl.psi0 (l + 1) ^ 2 * T.pl.Agrad l t' *
              T.pl.Ufan l k i := by
              field_simp
          _ ≤ _ := by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
      · have h := hCX i hi k hlk t' ht' hman
        have hU : 0 ≤ T.pl.Ufan l k i := (hFS.U_pos l k i hlk).le
        calc _ ≤ CX * T.pl.Ufan l k i := h
          _ = (CX / (T.pl.psi0 (l + 1) ^ 3 * T.pl.varpiS l)) * T.pl.psi0 (l + 1) ^ 3 *
              T.pl.varpiS l * T.pl.Ufan l k i := by
              field_simp
          _ ≤ _ := by gcongr; exact (le_max_right _ _).trans (le_max_right _ _)
    · exact ⟨0, fun h ↦ absurd h hl1⟩
  obtain ⟨C, -, hC⟩ := fan_kit_aux_finmax P hmono hex l₀
  refine ⟨C, fun i hi k hk l' hl1 hlk hguard t' ht' hman ↦ ?_⟩
  have hl' : l' ≤ l₀ := by
    by_contra h
    push Not at h
    have h1 := hl₀ l' h.le
    have h2 : Tower.m0β (T.pl.P l').β = (T.pl.P l').m0 := rfl
    rw [h2] at h1
    omega
  exact hC l' hl' hl1 hguard i hi k hk hlk t' ht' hman

/-- The planar swirl gradient `Glt l` is the sum of the site swirl gradients of the layers below
`l`. -/
theorem fan_step_logA_ring_s_cyl_8_aux_Glt_sum (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ)
    (l : ℕ) (u : ℝ) (hu : u ∈ Icc (T.pl.t (l - 1)) (T.pl.t (k + 1))) :
    T.pl.Glt l u = ∑ l' ∈ Finset.range l, Reg.siteG T.pl l' u := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hG : ∀ m, T.pl.Glt m u = (T.pl.bg m (T.pl.t (k + 1))).G u := by
    intro m; simp [Tower.TowerData.Glt, Background.G, Tower.TowerData.bg,
        min_self, min_eq_left hu.2]
  have h0 : (T.pl.bg 0 (T.pl.t (k + 1))).G u = 0 := by
    have hTh : (T.pl.bg 0 (T.pl.t (k + 1))).Th u = fun _ ↦ 0 := by rfl
    simp [Background.G, hTh, pd]
  have htel : ∀ l' ∈ Finset.range l, Reg.siteG T.pl l' u =
      (T.pl.bg (l' + 1) (T.pl.t (k + 1))).G u - (T.pl.bg l' (T.pl.t (k + 1))).G u := by
    intro l' hl'
    have hl'l : l' < l := Finset.mem_range.1 hl'
    exact fan_read1_ring_s_for_2_aux_siteG_eq NStar Cr Cg T hT k l' u
      ⟨(hSF.t_strictMono.monotone (show l' ≤ l - 1 by omega)).trans hu.1, hu.2⟩
  rw [Finset.sum_congr rfl htel,
      Finset.sum_range_sub (fun m ↦ (T.pl.bg m (T.pl.t (k + 1))).G u), h0, sub_zero, hG]

/-- Algebraic identity rewriting the amplitude error term with `Theta = -A_grad / |ξ|`. -/
theorem fan_step_logA_ring_s_cyl_8_aux_EAid {κ : ℝ}
    (T : BoussinesqBlowup.Tower.TowerData κ Pr) (l : ℕ)
    (u c : ℝ) (G : R2)
    (hne : T.xiN l u ≠ 0) (hΘ : T.Theta l u < 0) :
    -(c * inner ℝ (perp (T.xiN l u)) G * T.Omega l u / (T.N l * ‖T.xiN l u‖ ^ 2 * T.Theta l u)) =
      c * (T.Omega l u * (T.Agrad l u)⁻¹ * inner ℝ (perp (unitVec (T.xiN l u))) G) := by
  have hN : 0 < T.N l := TowerEstimates.TowerData.amp_ode_aux_N_pos T l
  have hν : 0 < ‖T.xiN l u‖ := norm_pos_iff.2 hne
  have hA : T.Agrad l u = -(T.Theta l u) * (T.N l * ‖T.xiN l u‖) := by
    unfold Tower.TowerData.Agrad Tower.TowerData.xi
    rw [abs_of_neg hΘ, norm_smul, Real.norm_eq_abs, abs_of_pos hN]
  have hperp : perp (T.xiN l u) = ‖T.xiN l u‖ • perp (unitVec (T.xiN l u)) := by
    have hu : T.xiN l u = ‖T.xiN l u‖ • unitVec (T.xiN l u) := by
      unfold unitVec; rw [smul_smul, mul_one_div_cancel hν.ne', one_smul]
    conv_lhs => rw [hu]
    unfold perp
    ext i; fin_cases i <;> simp [e, smul_add, smul_smul, mul_comm]
  rw [hperp, inner_smul_left, hA]
  simp only [conj_trivial]
  field_simp

/-- Weighted rows of the amplitude error term `c Omega A_grad⁻¹ ⟨ξ̂^⊥, G⟩`. -/
theorem fan_step_logA_ring_s_cyl_8_aux_EAterm {κ : ℝ}
    (T : BoussinesqBlowup.Tower.TowerData κ Pr) (c : ℝ → ℝ)
    (G : ℝ → R2) (l k a : ℕ)
    {a' b' M Mc S1 X Gc : ℝ} (hab : a' < b') (hW : Kit.Weight.SubMult M (fun i ↦ T.Ufan l k i))
    (hne : ∀ s ∈ Icc a' b', T.xiN l s ≠ 0)
    (hτC : ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a' b'))
    (hcC : ContDiffOn ℝ ∞ c (Icc a' b'))
    (hcB : Kit.Weight.Bdd Mc (fun i ↦ T.Ufan l k i) a c (Icc a' b'))
    (hΩAC : ContDiffOn ℝ ∞ (fun s ↦ T.Omega l s * (T.Agrad l s)⁻¹) (Icc a' b'))
    (hΩA : Kit.Weight.Bdd X (fun i ↦ T.Ufan l k i) a (fun s ↦
      T.Omega l s * (T.Agrad l s)⁻¹) (Icc a' b'))
    (hcosl : Kit.Weight.Bdd (M * S1) (fun i ↦ T.Ufan l k i) a (fun x ↦
      Real.cos (T.tauTilt l x)) (Icc a' b'))
    (hsinl : Kit.Weight.Bdd (M * S1) (fun i ↦ T.Ufan l k i) a (fun x ↦
      Real.sin (T.tauTilt l x)) (Icc a' b'))
    (hGC : ContDiffOn ℝ ∞ G (Icc a' b'))
    (hGi : ∀ i : Fin 2, Kit.Weight.Bdd Gc (fun i ↦ T.Ufan l k i) a
      (fun s ↦ inner ℝ (e i) (G s)) (Icc a' b')) :
    ContDiffOn ℝ ∞ (fun s ↦ c s *
      (T.Omega l s * (T.Agrad l s)⁻¹ * inner ℝ (perp (unitVec (T.xiN l s))) (G s))) (Icc a' b') ∧
    Kit.Weight.Bdd (2 ^ a * M * Mc * (2 ^ a * M * X * (2 * (2 ^ a * M * (M * S1) * Gc))))
      (fun i ↦ T.Ufan l k i) a
      (fun s ↦ c s * (T.Omega l s * (T.Agrad l s)⁻¹ * inner ℝ (perp (unitVec (T.xiN l s))) (G s)))
        (Icc a' b') := by
  have hGiC : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i) (G s)) (Icc a' b') :=
    fun i ↦ contDiffOn_const.inner ℝ hGC
  have hcoslC : ContDiffOn ℝ ∞ (fun x ↦ Real.cos (T.tauTilt l x)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hτC
  have hsinlC : ContDiffOn ℝ ∞ (fun x ↦ Real.sin (T.tauTilt l x)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hτC
  have hcG : Kit.Weight.Bdd (2 ^ a * M * (M * S1) * Gc) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ Real.cos (T.tauTilt l s) * inner ℝ (e 0) (G s)) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hcoslC.of_le (by exact_mod_cast le_top))
      ((hGiC 0).of_le (by exact_mod_cast le_top)) hcosl (hGi 0)
  have hsG : Kit.Weight.Bdd (2 ^ a * M * (M * S1) * Gc) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ Real.sin (T.tauTilt l s) * inner ℝ (e 1) (G s)) (Icc a' b') :=
    Kit.Weight.Bdd.mul hab hW (hsinlC.of_le (by exact_mod_cast le_top))
      ((hGiC 1).of_le (by exact_mod_cast le_top)) hsinl (hGi 1)
  have hGsumC : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (T.tauTilt l s) * inner ℝ (e 0) (G s) +
      Real.sin (T.tauTilt l s) * inner ℝ (e 1) (G s)) (Icc a' b') := (hcoslC.mul (hGiC 0)).add
        (hsinlC.mul (hGiC 1))
  have hGsum := Kit.Weight.Bdd.add hab ((hcoslC.mul (hGiC 0)).of_le (by exact_mod_cast le_top))
    ((hsinlC.mul (hGiC 1)).of_le (by exact_mod_cast le_top)) hcG hsG
  have hGid : ∀ s ∈ Icc a' b', inner ℝ (perp (unitVec (T.xiN l s))) (G s) =
      -(Real.cos (T.tauTilt l s) * inner ℝ (e 0) (G s) +
        Real.sin (T.tauTilt l s) * inner ℝ (e 1) (G s)) := by
    intro s hs
    rw [(fan_step_logA_aux_perp_inner T l l s (hne s hs) (hne s hs)).1]; ring
  have hGAC : ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (perp (unitVec (T.xiN l s))) (G s)) (Icc a' b') :=
    hGsumC.neg.congr fun s hs ↦ by rw [hGid s hs]
  have hGA : Kit.Weight.Bdd (2 * (2 ^ a * M * (M * S1) * Gc)) (fun i ↦ T.Ufan l k i) a
      (fun s ↦ inner ℝ (perp (unitVec (T.xiN l s))) (G s)) (Icc a' b') :=
    fan_err_exceptional_aux_G_congr hGid
      ((fan_step_slow_aux_bdd_neg hGsum).mono le_rfl (le_of_eq (by ring)) hW)
  have hE0C : ContDiffOn ℝ ∞ (fun s ↦
      T.Omega l s * (T.Agrad l s)⁻¹ * inner ℝ (perp (unitVec (T.xiN l s))) (G s)) (Icc a' b') :=
    hΩAC.mul hGAC
  have hE0 := Kit.Weight.Bdd.mul hab hW (hΩAC.of_le (by exact_mod_cast le_top))
      (hGAC.of_le (by exact_mod_cast le_top)) hΩA hGA
  exact ⟨hcC.mul hE0C, Kit.Weight.Bdd.mul hab hW (hcC.of_le (by exact_mod_cast le_top))
      (hE0C.of_le (by exact_mod_cast le_top)) hcB hE0⟩

/-- Arithmetic bounding the size of the amplitude error term by `|Cσ| ϖ`. -/
theorem fan_step_logA_ring_s_cyl_8_aux_EAsize (a : ℕ) (M Mc R S1 CA Cσ σ Af ψ ϖ : ℝ) (hM : 0 ≤ M)
    (hMc : 0 ≤ Mc) (hR : 0 ≤ R)
    (hS1 : 0 ≤ S1) (hCA : 0 ≤ CA) (hAf : 0 < Af) (hσ : 0 ≤ σ) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1)
    (hσψ : σ * ψ ≤ |Cσ| * ϖ) :
    2 ^ a * M * Mc * (2 ^ a * M * (2 ^ a * M * (M * σ) * ((Af / 2)⁻¹ * R)) *
      (2 * (2 ^ a * M * (M * S1) * (CA * 8 * Af * ψ ^ 2)))) ≤
      2 ^ a * M * Mc * (2 ^ a * M * (2 ^ a * M * (M * 1) * (2 * R)) *
        (2 * (2 ^ a * M * (M * S1) * (CA * 8)))) * |Cσ| * ϖ := by
  have hkey : σ * ((Af / 2)⁻¹) * (Af * ψ ^ 2) ≤ 2 * |Cσ| * ϖ := by
    have h1 : σ * ((Af / 2)⁻¹) * (Af * ψ ^ 2) = 2 * (σ * ψ) * ψ := by field_simp
    rw [h1]
    nlinarith [hσψ, hψ1, hψ0, abs_nonneg Cσ, mul_nonneg hσ hψ0]
  have hP : 0 ≤ 2 ^ a * M * Mc *
      (2 ^ a * M * (2 ^ a * M * (M * 1) * R) * (2 * (2 ^ a * M * (M * S1) * (CA * 8)))) := by
    positivity
  calc 2 ^ a * M * Mc * (2 ^ a * M * (2 ^ a * M * (M * σ) * ((Af / 2)⁻¹ * R)) *
      (2 * (2 ^ a * M * (M * S1) * (CA * 8 * Af * ψ ^ 2))))
      = (2 ^ a * M * Mc * (2 ^ a * M * (2 ^ a * M * (M * 1) * R) *
        (2 * (2 ^ a * M * (M * S1) * (CA * 8))))) *
          (σ * ((Af / 2)⁻¹) * (Af * ψ ^ 2)) := by ring
    _ ≤ (2 ^ a * M * Mc * (2 ^ a * M * (2 ^ a * M * (M * 1) * R) *
        (2 * (2 ^ a * M * (M * S1) * (CA * 8))))) * (2 * |Cσ| * ϖ) :=
        mul_le_mul_of_nonneg_left hkey hP
    _ = _ := by ring

end SolutionConstruction
end Ring
end EulerBlowup
