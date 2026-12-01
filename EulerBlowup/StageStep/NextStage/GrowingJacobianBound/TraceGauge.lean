/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.TowerEstimates.Angles.GapRate

import EulerBlowup.StageStep.NextStage.OlderLayerInputs
public import EulerBlowup.StageStep.NextStage.Schedule
import CAS.CEGA
import EulerBlowup.StageStep.NextStage.Drive

/-!
# The trace gauge and the child background field

Removing a scalar part `θ` from a linear flow changes the propagator by the factor `exp (∫ θ)`, and
likewise for dual transport (`growing_H2strict_ring_s_asm_2_aux_traceGauge`). The child background
field is close to the class matrix (`growing_H2strict_ring_s_asm_2_aux_classForm`), so its
propagator has the core bound `growing_H2strict_ring_s_root_1_aux_core`. The frame `Phi (k + 1)` is
the propagator of the child background field, the parent wave vector is dual transported by the
parent field, and the residuals of the background fields and the jet error budgets over the step
are small (`growing_H2strict_ring_s_root_1_aux_residW`, `growing_H2strict_ring_s_for_3_aux_lin`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- For `|c| ≤ M`, a linear map is at most `exp M` times the norm of `exp (-c) X`. -/
private theorem growing_H2strict_ring_s_asm_2_aux_traceGauge_norm (c M : ℝ) (hc : |c| ≤ M)
    (X : R2 →L[ℝ] R2) :
    ‖X‖ ≤ Real.exp M * ‖Real.exp (-c) • X‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
  have h0 : 0 ≤ M + -c := by linarith [le_abs_self c]
  calc ‖X‖ = 1 * ‖X‖ := (one_mul _).symm
    _ ≤ Real.exp (M + -c) * ‖X‖ := mul_le_mul_of_nonneg_right (Real.one_le_exp h0) (norm_nonneg _)

/-- The trace `tr2` is continuous on linear maps of `R2`. -/
private theorem growing_H2strict_ring_s_asm_2_aux_traceGauge_tr2_cont :
    Continuous (fun L : R2 →L[ℝ] R2 ↦ Tower.tr2 L) := by
  unfold Tower.tr2
  have h0 : Continuous (fun L : R2 →L[ℝ] R2 ↦ L (e 0)) :=
    (ContinuousLinearMap.apply ℝ R2 (e 0)).continuous
  have h1 : Continuous (fun L : R2 →L[ℝ] R2 ↦ L (e 1)) :=
    (ContinuousLinearMap.apply ℝ R2 (e 1)).continuous
  exact ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp h0).add
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp h1)

/-- Subtracting `θ` times the identity lowers the trace by `2 θ`. -/
private theorem growing_H2strict_ring_s_asm_2_aux_traceGauge_tr2_sub_smul_one (L : R2 →L[ℝ] R2)
    (θ : ℝ) :
    Tower.tr2 (L - θ • (1 : R2 →L[ℝ] R2)) = Tower.tr2 L - 2 * θ := by
  unfold Tower.tr2
  have h0 : (e 0 : R2) 0 = 1 := by simp [e]
  have h1 : (e 1 : R2) 1 = 1 := by simp [e]
  simp only [sub_apply, smul_apply, one_apply_eq_self,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0, h1]
  ring

/-- The adjoint of `L - θ · 1` is the adjoint of `L` minus `θ · 1`. -/
private theorem growing_H2strict_ring_s_asm_2_aux_traceGauge_adjoint (L : R2 →L[ℝ] R2)
    (θ : ℝ) (v : R2) :
    ContinuousLinearMap.adjoint (L - θ • (1 : R2 →L[ℝ] R2)) v =
      ContinuousLinearMap.adjoint L v - θ • v := by
  norm_num

/-- Trace gauge for dual transport: if `ξ` is dual transported by `B`, then `exp (∫ θ) ξ` is dual
transported by `B - θ · 1`. -/
theorem growing_H2strict_ring_s_asm_2_aux_traceGauge_transfer (B : ℝ → (R2 →L[ℝ] R2))
    (θ : ℝ → ℝ)
    (hθ : Continuous θ)
    (s₀ s₁ : ℝ) (ξ : ℝ → R2) (hξ : Tower.IsDualTransported B (Icc s₀ s₁) ξ) :
    Tower.IsDualTransported (fun u ↦ B u - θ u • (1 : R2 →L[ℝ] R2)) (Icc s₀ s₁)
      (fun t ↦ Real.exp (∫ τ in s₀..t, θ τ) • ξ t) := by
  intro t ht
  have hF : HasDerivAt (fun τ ↦ ∫ x in s₀..τ, θ x) (θ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hθ.intervalIntegrable _ _)
      (hθ.stronglyMeasurableAtFilter _ _) hθ.continuousAt
  have hg : HasDerivWithinAt (fun τ ↦ Real.exp (∫ x in s₀..τ, θ x))
      (Real.exp (∫ x in s₀..t, θ x) * θ t) (Icc s₀ s₁) t := hF.exp.hasDerivWithinAt
  have hprod := hg.smul (hξ t ht)
  refine hprod.congr_deriv ?_
  rw [growing_H2strict_ring_s_asm_2_aux_traceGauge_adjoint, map_smul]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul, neg_sub]
  ring

/-- Trace gauge for a linear flow `Φ` of `A`: removing a scalar part `θ` changes the propagator by
the factor `exp (∫ θ)`, so `‖Φ s t‖` is at most `exp (∫ |θ|)` times the norm of the gauged
propagator, and dual transport by `A` becomes dual transport by `A - θ · 1` after the same
rescaling. -/
theorem growing_H2strict_ring_s_asm_2_aux_traceGauge
    (A : ℝ → (R2 →L[ℝ] R2)) (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (s₀ s₁ : ℝ) (hle : s₀ ≤ s₁)
    (hA : ContinuousOn A (Icc s₀ s₁)) (hflow : Layer.IsLinPropagator A (Icc s₀ s₁) Φ) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ u ∈ Icc s₀ s₁, θ u = Tower.tr2 (A u) / 2) ∧
      ContinuousOn (fun u ↦ A u - θ u • (1 : R2 →L[ℝ] R2)) (Icc s₀ s₁) ∧
      (∀ u ∈ Icc s₀ s₁, Tower.tr2 (A u - θ u • (1 : R2 →L[ℝ] R2)) = 0) ∧
      Layer.IsLinPropagator (fun u ↦ A u - θ u • (1 : R2 →L[ℝ] R2)) (Icc s₀ s₁)
        (fun t s ↦ Real.exp (-∫ τ in s..t, θ τ) • Φ t s) ∧
      (∀ s ∈ Icc s₀ s₁, ∀ t ∈ Icc s₀ s₁, s ≤ t →
        ‖Φ t s‖ ≤ Real.exp (∫ τ in s..t, |θ τ|) * ‖Real.exp (-∫ τ in s..t, θ τ) • Φ t s‖ ∧
        ‖Φ s t‖ ≤ Real.exp (∫ τ in s..t, |θ τ|) * ‖Real.exp (-∫ τ in t..s, θ τ) • Φ s t‖) ∧
      (∀ ξ : ℝ → R2, Tower.IsDualTransported A (Icc s₀ s₁) ξ →
        Tower.IsDualTransported (fun u ↦ A u - θ u • (1 : R2 →L[ℝ] R2)) (Icc s₀ s₁)
          (fun t ↦ Real.exp (∫ τ in s₀..t, θ τ) • ξ t)) := by
  set J := Icc s₀ s₁
  set cl : ℝ → ℝ := fun u ↦ max s₀ (min u s₁)
  have hcl_mem : ∀ u, cl u ∈ J := fun u ↦ ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩
  have hcl_id : ∀ u ∈ J, cl u = u := fun u hu ↦ by grind
  have hcl_cont : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  set θ : ℝ → ℝ := fun u ↦ Tower.tr2 (A (cl u)) / 2
  have hθc : Continuous θ := by
    have h1 : Continuous (fun u ↦ A (cl u)) := hA.comp_continuous hcl_cont hcl_mem
    exact (growing_H2strict_ring_s_asm_2_aux_traceGauge_tr2_cont.comp h1).div_const _
  have hθeq : ∀ u ∈ J, θ u = Tower.tr2 (A u) / 2 := fun u hu ↦ by grind
  refine ⟨θ, hθc, hθeq, ?_, ?_, ?_, ?_, ?_⟩
  · exact hA.sub (hθc.continuousOn.smul continuousOn_const)
  · intro u hu
    rw [growing_H2strict_ring_s_asm_2_aux_traceGauge_tr2_sub_smul_one, hθeq u hu]; ring
  · refine ⟨fun s hs ↦ ?_, fun s hs t ht ↦ ?_⟩
    · show Real.exp (-∫ τ in s..s, θ τ) • Φ s s = ContinuousLinearMap.id ℝ R2
      rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_smul, hflow.init s hs]
    · have hF : HasDerivAt (fun τ ↦ ∫ x in s..τ, θ x) (θ t) t :=
        intervalIntegral.integral_hasDerivAt_right (hθc.intervalIntegrable _ _)
          (hθc.stronglyMeasurableAtFilter _ _) hθc.continuousAt
      have hg : HasDerivWithinAt (fun τ ↦ Real.exp (-∫ x in s..τ, θ x))
          (Real.exp (-∫ x in s..t, θ x) * (-θ t)) J t := (hF.neg.exp).hasDerivWithinAt
      have hprod := hg.smul (hflow.eqn s hs t ht)
      refine hprod.congr_deriv ?_
      set g := Real.exp (-∫ x in s..t, θ x)
      ext v i
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        sub_apply, one_apply_eq_self, map_smul, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      ring
  · intro s _ t _ hst
    have habs : |∫ τ in s..t, θ τ| ≤ ∫ τ in s..t, |θ τ| :=
      intervalIntegral.abs_integral_le_integral_abs hst
    refine ⟨growing_H2strict_ring_s_asm_2_aux_traceGauge_norm _ _ habs _, ?_⟩
    have habs' : |∫ τ in t..s, θ τ| ≤ ∫ τ in s..t, |θ τ| := by
      rw [intervalIntegral.integral_symm, abs_neg]; exact habs
    exact growing_H2strict_ring_s_asm_2_aux_traceGauge_norm _ _ habs' _
  · intro ξ hξ t ht
    have hF : HasDerivAt (fun τ ↦ ∫ x in s₀..τ, θ x) (θ t) t :=
      intervalIntegral.integral_hasDerivAt_right (hθc.intervalIntegrable _ _)
        (hθc.stronglyMeasurableAtFilter _ _) hθc.continuousAt
    have hg : HasDerivWithinAt (fun τ ↦ Real.exp (∫ x in s₀..τ, θ x))
        (Real.exp (∫ x in s₀..t, θ x) * θ t) J t := hF.exp.hasDerivWithinAt
    have hprod := hg.smul (hξ t ht)
    refine hprod.congr_deriv ?_
    set g := Real.exp (∫ x in s₀..t, θ x)
    rw [growing_H2strict_ring_s_asm_2_aux_traceGauge_adjoint, map_smul]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply,
        smul_eq_mul, neg_sub]
    ring

/-- The child background field is close to the class matrix: on `(t k, w]`, `(nbg (k + 1) w).D u` is
within `∑_{i ≤ k} epsJRing Cε i · sigmaFlat i + 2 AM` of the class matrix of the first `k + 1`
layers. -/
theorem growing_H2strict_ring_s_asm_2_aux_classForm (T' : TowerData g κc Pr) (AM w : ℝ)
    (htIn : T'.pl.tIn k ≤ T.pl.t k)
    (hres : ∀ u ∈ Ioc (T.pl.t k) w,
      ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u - fderiv ℝ (T'.pl.uL k u) 0‖ ≤ AM ∧
      ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ AM ∧
      (|Tower.tr2 ((T'.nbg k u).D u)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1) ∧
        |Tower.tr2 ((T'.nbg (k + 1) u).D u)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1)) ∧
      AM ≤ 1e-8 * T.pl.sigmaFlat (k - 1))
    (hjets : ∀ u ∈ Icc (T.pl.t k) w, StageJets Cε T' k u) :
    ∀ u ∈ Ioc (T.pl.t k) w,
      ‖(T'.nbg (k + 1) w).D u - Tower.classMGradient (deriv T'.pl.ψ u) (fun i ↦
        T'.conjFactor i u * T'.pl.Omega i u)
          (fun i ↦ Tower.unitVec (T'.pl.xi i u)) (k + 1)‖ ≤
            (∑ i ∈ Finset.range (k + 1), T'.epsJRing Cε i * T'.pl.sigmaFlat i) + 2 * AM := by
  have _ := htIn
  intro u hu
  have huI : u ∈ Icc (T.pl.t k) w := ⟨hu.1.le, hu.2⟩
  obtain ⟨h1, h2, -, -⟩ := hres u hu
  have hJ := hjets u huI
  have hdiff1 : ∀ i < k + 1, DifferentiableAt ℝ (T'.pl.uL i u) 0 :=
    fun i hi ↦ (hJ i (by omega)).diffu
  have hdiffk : ∀ i < k, DifferentiableAt ℝ (T'.pl.uL i u) 0 := fun i hi ↦ (hJ i (by omega)).diffu
  have hDlt : T'.pl.Dlt (k + 1) u = T'.pl.Dlt k u + fderiv ℝ (T'.pl.uL k u) 0 := by
    rw [pdeR_rowE_aux_Dlt T' (k + 1) u hdiff1, pdeR_rowE_aux_Dlt T' k u hdiffk,
        Finset.sum_range_succ, add_assoc]
  have hsite := chainR_drive_window_aux_site T' (T'.epsJRing Cε) (k + 1) u
      (fun i' hi' ↦ hJ i' (by omega))
  have hhor : (T'.nbg (k + 1) w).D u = (T'.nbg (k + 1) u).D u :=
    row11_Lnode_parked_ring_s_pr_1_aux_D_horizon T' (k + 1) w u u hu.2 le_rfl
  rw [hhor]
  set Dk1 := (T'.nbg (k + 1) u).D u
  set Dk := (T'.nbg k u).D u
  set G := fderiv ℝ (T'.pl.uL k u) 0
  set CM := Tower.classMGradient (deriv T'.pl.ψ u) (fun i ↦ T'.conjFactor i u * T'.pl.Omega i u)
    (fun i ↦ Tower.unitVec (T'.pl.xi i u)) (k + 1)
  have e : Dk1 - CM = (Dk1 - Dk - G) + (Dk - T'.pl.Dlt k u) + (T'.pl.Dlt (k + 1) u - CM) := by
    rw [hDlt]; abel
  rw [e]
  calc ‖(Dk1 - Dk - G) + (Dk - T'.pl.Dlt k u) + (T'.pl.Dlt (k + 1) u - CM)‖
      ≤ ‖(Dk1 - Dk - G) + (Dk - T'.pl.Dlt k u)‖ + ‖T'.pl.Dlt (k + 1) u - CM‖ := norm_add_le _ _
    _ ≤ (‖Dk1 - Dk - G‖ + ‖Dk - T'.pl.Dlt k u‖) + ‖T'.pl.Dlt (k + 1) u - CM‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (AM + AM) + ∑ i ∈ Finset.range (k + 1), T'.epsJRing Cε i * T'.pl.sigmaFlat i := by linarith
    _ = (∑ i ∈ Finset.range (k + 1), T'.epsJRing Cε i * T'.pl.sigmaFlat i) + 2 * AM := by ring

/-- Core propagator bound: if `A` is within `η` of a class matrix with shear rates `a i`, then both
`‖Φ u s‖` and `‖Φ s u‖` are at most `1.034 + 1.07 (∫ ∑ |a i| + 2 ∫ η)` over `[s, u]`. -/
theorem growing_H2strict_ring_s_root_1_aux_core
    (A : ℝ → (R2 →L[ℝ] R2)) (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (ξ : ℝ → R2) (Nf : ℝ → (R2 →L[ℝ] R2))
    (t₀ τ ε B : ℝ) (hτ0 : t₀ ≤ τ)
    (hflow : Layer.IsLinPropagator A (Icc t₀ τ) Φ) (hcont : ContinuousOn A (Icc t₀ τ))
    (htr : ∀ t ∈ Icc t₀ τ, Tower.tr2 (A t) = 0)
    (hpar : Tower.IsDualTransported (fun u ↦ A u - Nf u) (Icc t₀ τ) ξ)
    (hN : ∀ u ∈ Icc t₀ τ, ‖ContinuousLinearMap.adjoint (Nf u) (ξ u)‖ ≤ ε * ‖ξ u‖)
    (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hr : ∀ u ∈ Icc t₀ τ, ∀ v ∈ Icc t₀ τ, ‖ξ u‖ ≤ Real.exp 0.01 * ‖ξ v‖)
    (hξne : ∀ u ∈ Icc t₀ τ, ξ u ≠ 0)
    (hweak : ∀ s ∈ Icc t₀ τ, ∀ u ∈ Icc t₀ τ, ‖Φ u s‖ ≤ B)
    (hlin : B * (ε * (τ - t₀)) ≤ 0.011)
    (m : ℕ) (ψd : ℝ → ℝ) (a : ℕ → ℝ → ℝ) (v : ℕ → ℝ → R2)
    (ha : ∀ i < m, ContinuousOn (a i) (Icc t₀ τ)) (hv : ∀ i < m, ∀ u ∈ Icc t₀ τ, v i u ≠ 0)
    (η : ℝ → ℝ) (hηc : ContinuousOn η (Icc t₀ τ))
    (hDM : ∀ u ∈ Icc t₀ τ, ‖A u - Tower.classMGradient (ψd u) (fun i ↦ a i u)
      (fun i ↦ Tower.unitVec (v i u)) m‖ ≤ η u) :
    ∀ s ∈ Icc t₀ τ, ∀ u ∈ Icc t₀ τ, s ≤ u →
      ‖Φ u s‖ ≤ 1.034 + 1.07 * ((∫ σ in s..u, ∑ i ∈ Finset.range m, |a i σ|) +
        2 * ∫ σ in s..u, η σ) ∧
      ‖Φ s u‖ ≤ 1.034 + 1.07 * ((∫ σ in s..u, ∑ i ∈ Finset.range m, |a i σ|) +
        2 * ∫ σ in s..u, η σ) := by
  set J := Icc t₀ τ
  have ht₀J : t₀ ∈ J := left_mem_Icc.2 hτ0
  obtain ⟨ζ, hζdual, hζ0, hζrep, hζne⟩ :=
    Tower.child_records_aux_deform_aux_twin A t₀ τ hcont Φ hflow t₀ ht₀J (ξ t₀) (hξne t₀ ht₀J)
  have hξeq : ∀ t ∈ J, HasDerivWithinAt ξ (-(ContinuousLinearMap.adjoint (A t)) (ξ t) +
      ContinuousLinearMap.adjoint (Nf t) (ξ t)) J t := by
    intro t ht
    refine (hpar t ht).congr_deriv ?_
    rw [map_sub]
    simp only [sub_apply]
    abel
  have he := Tower.child_records_aux_deform_aux_e01
  set X := Real.exp 0.01 * ‖ξ t₀‖
  have hX0 : 0 ≤ X := by positivity
  have hξX : ∀ r ∈ J, ‖ξ r‖ ≤ X := fun r hrJ ↦ hr r hrJ t₀ ht₀J
  have hg : ∀ r ∈ J, ‖ContinuousLinearMap.adjoint (Nf r) (ξ r)‖ ≤ ε * X := by
    intro r hrJ
    exact (hN r hrJ).trans (mul_le_mul_of_nonneg_left (hξX r hrJ) hε)
  have hdev := Tower.child_records_aux_deform_aux_dev A t₀ τ Φ hflow ξ
    (fun r ↦ ContinuousLinearMap.adjoint (Nf r) (ξ r)) hξeq B (ε * X) hB (by positivity)
    (fun r hr u hu ↦ hweak u hu r hr) hg
  have hdevu : ∀ u ∈ J, ‖ξ u - ζ u‖ ≤ 0.0113 * ‖ξ u‖ := by
    intro u hu
    have h1 := hdev t₀ ht₀J u hu
    rw [← hζ0, ← hζrep t₀ ht₀J u hu] at h1
    have hut : |u - t₀| ≤ τ - t₀ := by
      rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
    have h4 : B * (ε * |u - t₀|) ≤ 0.011 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hut hε) hB).trans hlin
    have h5 : X ≤ Real.exp 0.01 * (Real.exp 0.01 * ‖ξ u‖) :=
      mul_le_mul_of_nonneg_left (hr t₀ ht₀J u hu) (Real.exp_pos _).le
    have h6 : Real.exp 0.01 * (Real.exp 0.01 * ‖ξ u‖) ≤ 1.0101 * (1.0101 * ‖ξ u‖) := by
      have e2 : Real.exp 0.01 * Real.exp 0.01 ≤ 1.0101 * 1.0101 :=
        mul_le_mul he he (Real.exp_pos _).le (by norm_num)
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
    have h7 : B * (ε * X) * |u - t₀| = (B * (ε * |u - t₀|)) * X := by ring
    calc ‖ξ u - ζ u‖ ≤ B * (ε * X) * |u - t₀| := h1
      _ = (B * (ε * |u - t₀|)) * X := h7
      _ ≤ 0.011 * (1.0101 * (1.0101 * ‖ξ u‖)) := mul_le_mul h4 (h5.trans h6) hX0 (by norm_num)
      _ ≤ 0.0113 * ‖ξ u‖ := by nlinarith [norm_nonneg (ξ u)]
  have hζup : ∀ u ∈ J, ‖ζ u‖ ≤ 1.0113 * ‖ξ u‖ := by
    intro u hu
    have h := hdevu u hu
    calc ‖ζ u‖ = ‖ξ u - (ξ u - ζ u)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖ξ u‖ + ‖ξ u - ζ u‖ := norm_sub_le _ _
      _ ≤ 1.0113 * ‖ξ u‖ := by linarith
  have hζlo : ∀ u ∈ J, 0.9887 * ‖ξ u‖ ≤ ‖ζ u‖ := by
    intro u hu
    have h := hdevu u hu
    have := norm_sub_norm_le (ξ u) (ζ u)
    linarith
  have hG : ∀ s ∈ J, ∀ u ∈ J, ‖ζ u‖ ≤ 1.034 * ‖ζ s‖ := by
    intro s hs u hu
    have h1 := hζup u hu
    have h2 := hr u hu s hs
    have h3 := hζlo s hs
    have h4 : ‖ξ u‖ ≤ 1.0101 * ‖ξ s‖ := by nlinarith [norm_nonneg (ξ s)]
    nlinarith [norm_nonneg (ξ s), norm_nonneg (ξ u)]
  have hW : ∀ s ∈ J, ∀ u ∈ J, ∀ τ₁ ∈ Icc s u, ‖ζ s‖ * ‖ζ u‖ ≤ 1.07 * ‖ζ τ₁‖ ^ 2 := by
    intro s hs u hu τ₁ hτ₁
    have hτ₁J : τ₁ ∈ J := ⟨hs.1.trans hτ₁.1, hτ₁.2.trans hu.2⟩
    have h1 := hζup u hu
    have h2 := hζup s hs
    have h3 := hζlo τ₁ hτ₁J
    have h4 : ‖ξ u‖ ≤ 1.0101 * ‖ξ τ₁‖ := by
      have := hr u hu τ₁ hτ₁J; nlinarith [norm_nonneg (ξ τ₁)]
    have h5 : ‖ξ s‖ ≤ 1.0101 * ‖ξ τ₁‖ := by
      have := hr s hs τ₁ hτ₁J; nlinarith [norm_nonneg (ξ τ₁)]
    have h6 : ‖ζ s‖ * ‖ζ u‖ ≤ (1.0113 * ‖ξ s‖) * (1.0113 * ‖ξ u‖) :=
      mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    have h7 : (1.0113 * ‖ξ s‖) * (1.0113 * ‖ξ u‖) ≤
        (1.0113 * (1.0101 * ‖ξ τ₁‖)) * (1.0113 * (1.0101 * ‖ξ τ₁‖)) :=
      mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    have h9 : (0.9887 * ‖ξ τ₁‖) ^ 2 ≤ ‖ζ τ₁‖ ^ 2 := by
      have : 0 ≤ 0.9887 * ‖ξ τ₁‖ := by positivity
      nlinarith
    nlinarith [norm_nonneg (ξ τ₁)]
  have hset : Tower.StrainSetting A Φ ζ t₀ τ := ⟨hτ0, hcont, htr, hflow, hζdual, hζne⟩
  exact norm_flow_le_of_classMGradient_approx A Φ ζ t₀ τ hset 1.034 1.07 hG hW m ψd a v
      ha hv η hηc hDM

/-- The frame `Phi (k + 1)` is the linear propagator of the child background field on `[t k, w]`,
and the field and the propagator are continuous. -/
theorem growing_H2strict_ring_s_lit3_2_aux_flow (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁) (hlt : T.pl.t k < w) :
    Layer.IsLinPropagator (fun u ↦ (T'.nbg (k + 1) w).D u) (Icc (T.pl.t k) w) (T'.pl.Phi (k + 1)) ∧
    ContinuousOn (fun u ↦ (T'.nbg (k + 1) w).D u) (Icc (T.pl.t k) w) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ T'.pl.Phi (k + 1) p.1 p.2)
      (Icc (T.pl.t k) w ×ˢ Icc (T.pl.t k) w) := by
  have htk : T'.pl.t k = T.pl.t k := (hrun.1.pl.times k le_rfl).1
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by cas
  have hlt₁ : T'.pl.tIn (k + 1) < t₁ := by rw [htIn]; exact hlt.trans_le hw.2
  have hsub : Icc (T.pl.t k) w ⊆ Icc (T'.pl.tIn (k + 1)) t₁ := by
    rw [htIn]; exact Icc_subset_Icc_right hw.2
  obtain ⟨hwf, -⟩ :=
    nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg (k + 1)
      (by omega) le_rfl hlt₁
  have hDc₁ : ContinuousOn (fun u ↦ (T'.nbg (k + 1) t₁).D u) (Icc (T'.pl.tIn (k + 1)) t₁) :=
    Layer.NodeBackground.WellFormed.continuousOn_D hwf
  have hDeq : ∀ u ∈ Icc (T.pl.t k) w, (T'.nbg (k + 1) t₁).D u = (T'.nbg (k + 1) w).D u := fun u hu ↦
    row11_Lnode_parked_ring_s_pr_1_aux_D_horizon T' (k + 1) t₁ w u (hu.2.trans hw.2) hu.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hkin, -, -, hreal, -, -⟩ := hrun
  obtain ⟨R, hKR, -⟩ := hreal (k + 1) (by omega) le_rfl
  refine ⟨⟨fun s hs ↦ ?_, fun s hs t ht ↦ ?_⟩,
      (hDc₁.mono hsub).congr (fun u hu ↦ (hDeq u hu).symm), ?_⟩
  · have h := R.flow.init s (show s ∈
        Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ from hsub hs)
    rw [hKR.Phi_eq s (hsub hs) s (hsub hs)] at h
    exact h
  · have h : HasDerivWithinAt (fun τ ↦ R.Phi τ s) (((T'.nbg (k + 1) t₁).D t).comp (R.Phi t s))
        (Icc (T'.pl.tIn (k + 1)) t₁) t :=
      R.flow.eqn s (show s ∈ Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ from hsub hs)
        t (show t ∈ Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ from hsub ht)
    have h' := (h.mono hsub).congr (fun τ hτ ↦ (hKR.Phi_eq s (hsub hs) τ (hsub hτ)).symm)
      (hKR.Phi_eq s (hsub hs) t (hsub ht)).symm
    exact h'.congr_deriv (by rw [hKR.Phi_eq s (hsub hs) t (hsub ht), hDeq t ht])
  · obtain ⟨hPhi, -⟩ := hkin (k + 1) (by omega) le_rfl
    exact hPhi.mono (Set.prod_mono hsub hsub)

/-- Regularity of the older layers on a carried window: the conjugated shears are continuous, the
wave vectors are nonzero and the conjugation factors are positive. -/
theorem growing_H2strict_ring_s_lit3_2_aux_ampReg
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁)
    (hcar : ∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) :
    (∀ i ≤ k, ContinuousOn (fun u ↦ T'.conjFactor i u * T'.pl.Omega i u) (Icc (T.pl.t k) w)) ∧
    (∀ i ≤ k, ∀ u ∈ Icc (T.pl.t k) w, T'.pl.xi i u ≠ 0) ∧
    (∀ i ≤ k, ∀ u ∈ Icc (T.pl.t k) w, 0 < T'.conjFactor i u) := by
  obtain ⟨-, hk, -, -, -, -, -, -, -, hlay, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hSR := hD.state.1
  have hti : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hj ↦ by
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hSR.t_mono (show i ∈ {i | i ≤ k} by change i ≤ k; omega)
          (show j ∈ {i | i ≤ k} from hj) h).le
  have ht0 : 0 ≤ T.pl.t k := by rw [← hSR.t_zero]; exact hti 0 k (Nat.zero_le k) le_rfl
  have ht' : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i := fun i hi ↦ (hlay i hi).2.2.1
  have hAf : ∀ i, i ≤ k → 0 < T'.pl.Aflat i := fun i hi ↦ (hlay i hi).1
  have htin : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    change T'.pl.t (m - 1) ≤ T.pl.t k; rw [ht' (m - 1) (by omega)]; exact hti (m - 1) k
        (by omega) le_rfl
  have hsubI : ∀ i ≤ k, Icc (T.pl.t k) w ⊆ Icc (T'.pl.tIn i) t₁ :=
    fun i hi ↦ Icc_subset_Icc (htin i (by omega)) hw.2
  have hcf : ∀ i ≤ k, ContDiffOn ℝ 1 (T'.conjFactor i) (Icc (T'.pl.tIn i) t₁) ∧
      (∀ u ∈ Icc (T'.pl.tIn i) t₁, 0 < T'.conjFactor i u) := by
    intro i hi
    have h := manR_laws_aux_smoothK T' i t₁ (hreg.nodes i (by omega)) (hreg.nodesOK i (by omega))
      (hreg.site.mono (Icc_subset_Icc_left (hreg.tIn_nonneg i (by omega)))) hreg.gamBar
      (fun i' hi' ↦ (hreg.thL i' (by omega)).mono
        (Set.prod_mono (Icc_subset_Icc_left (hreg.tIn_mono i' i hi'.le (by omega))) Subset.rfl))
    exact ⟨h.1, h.2.1⟩
  have hΩ := stage_strain_boundR_aux_cont K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T'
      t₁ hrun ht0 htin
  refine ⟨fun i hi ↦ ((hcf i hi).1.continuousOn.mono (hsubI i hi)).mul
      ((hΩ i hi).mono (Icc_subset_Icc_right hw.2)),
    ?_, fun i hi u hu ↦ (hcf i hi).2 u (hsubI i hi hu)⟩
  intro i hi u hu hzero
  have hSC := (hcar u hu).1.1
  have hApos : 0 < T'.pl.Agrad i u := by
    rcases eq_or_lt_of_le hi with heq | hlt'
    · rw [heq]
      obtain ⟨h1, -⟩ := hSC.2.2.2.2.1 u ⟨hu.1, le_rfl⟩
      rw [le_div_iff₀ (hAf k le_rfl)] at h1
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hAf k le_rfl)) h1
    · have hmem : u ∈ Icc (T'.pl.tIn i) u := ⟨(htin i (by omega)).trans hu.1, le_rfl⟩
      have hg : T'.pl.t i ≤ u := by rw [ht' i hi]; exact (hti i k hi le_rfl).trans hu.1
      have h1 : Real.exp (-(1e-6 : ℝ)) ≤ T'.pl.Agrad i u / T'.pl.Aflat i := by
        rcases Nat.lt_or_ge (i + 1) k with hi2 | hi1
        · exact ((hSC.1 i hi2).grad u hmem hg).1
        · exact ((hSC.2.1 i (by omega)).grad u hmem hg).1
      rw [le_div_iff₀ (hAf i hi)] at h1
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hAf i hi)) h1
  unfold Tower.TowerData.Agrad at hApos
  rw [hzero, norm_zero, mul_zero] at hApos
  exact lt_irrefl _ hApos

/-- The parent wave vector is dual transported by the parent background field on `[t k, w]`. -/
theorem growing_H2strict_ring_s_root_1_aux_xiDual (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁)
    (hk : 1 ≤ k) (htIn : T'.pl.tIn k ≤ T.pl.t k)
    (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁) (hlt : T.pl.t k < w) :
    Tower.IsDualTransported (fun u ↦ (T'.nbg k w).D u) (Icc (T.pl.t k) w) (T'.pl.xi k) := by
  intro u hu
  have htIn_lt : T'.pl.tIn k < t₁ := lt_of_le_of_lt htIn (hlt.trans_le hw.2)
  have h := chainR_drive_window_aux_xi K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁ hrun hreg k
      hk (by omega) htIn_lt u
    ⟨htIn.trans hu.1, hu.2.trans hw.2⟩
  have h' := (h.mono (Icc_subset_Icc htIn hw.2)).const_smul (T'.pl.N k)
  rw [row11_Lnode_parked_ring_s_pr_1_aux_D_horizon T' k t₁ w u (hu.2.trans hw.2) hu.2] at h'
  have hfun : T'.pl.N k • T'.pl.xiN k = T'.pl.xi k := by funext x; rfl
  rw [hfun] at h'
  refine h'.congr_deriv ?_
  change T'.pl.N k • -(ContinuousLinearMap.adjoint ((T'.nbg k w).D u) (T'.pl.xiN k u)) =
    -(ContinuousLinearMap.adjoint ((T'.nbg k w).D u) (T'.pl.xi k u))
  rw [show T'.pl.xi k u = T'.pl.N k • T'.pl.xiN k u from rfl, map_smul, smul_neg]

/-- Residuals of the background fields on `(t k, w]`: the child field minus the parent field minus
the parent velocity gradient, and the parent field minus `Dlt k`, are at most `AM`, and the child
field has trace at most `10⁻⁸ sigmaFlat (k - 1)`. -/
theorem growing_H2strict_ring_s_root_1_aux_residW (T' : TowerData g κc Pr) (AM w : ℝ)
    (hres : ∀ u ∈ Ioc (T.pl.t k) w,
        ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u - fderiv ℝ (T'.pl.uL k u) 0‖ ≤ AM ∧
        ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ AM ∧
        (|Tower.tr2 ((T'.nbg k u).D u)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1) ∧
          |Tower.tr2 ((T'.nbg (k + 1) u).D u)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1)) ∧
        AM ≤ 1e-8 * T.pl.sigmaFlat (k - 1)) :
    ∀ u ∈ Ioc (T.pl.t k) w,
      ‖(T'.nbg (k + 1) w).D u - (T'.nbg k w).D u - fderiv ℝ (T'.pl.uL k u) 0‖ ≤ AM ∧
      ‖(T'.nbg k w).D u - T'.pl.Dlt k u‖ ≤ AM ∧
      |Tower.tr2 ((T'.nbg (k + 1) w).D u)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1) := by
  intro u hu
  obtain ⟨h1, h2, ⟨-, h4⟩, -⟩ := hres u hu
  rw [row11_Lnode_parked_ring_s_pr_1_aux_D_horizon T' (k + 1) u w u le_rfl hu.2,
    row11_Lnode_parked_ring_s_pr_1_aux_D_horizon T' k u w u le_rfl hu.2] at h1
  rw [row11_Lnode_parked_ring_s_pr_1_aux_D_horizon T' k u w u le_rfl hu.2] at h2
  rw [row11_Lnode_parked_ring_s_pr_1_aux_D_horizon T' (k + 1) u w u le_rfl hu.2] at h4
  exact ⟨h1, h2, h4⟩

/-- For a scheduled layer `j + 1`, the jet error times the amplitude ratio is tiny:
`epsJ Ce (j + 1) · rho (j + 1) ≤ 3.84·10⁻¹⁴`. -/
theorem growing_H2strict_ring_s_asm_2_aux_lcbRho (pde : PDEIface g κc Pr) (Cx Ce : ℝ → ℝ)
    (Tr : TowerData g κc Pr) (j : ℕ) (hj : 1 ≤ j)
    (hS : Tr.State pde Cx (j + 1))
    (hN : Tower.NthrAbs (Tr.pl.P (j + 1)).β (Ce (Tr.pl.P (j + 1)).β) ≤ Tr.pl.N (j + 1))
    (hamp : Tr.pl.growth (j + 1) (Tr.pl.t (j + 1)) * (Tr.pl.P (j + 1)).thetaSeed ≤
      32 * (Tr.pl.P (j + 1)).thetaPark)
    (hsched : (Tr.pl.P (j + 1)).steer = Tr.pl.steerSched (j + 1)) (hκ : 0 < κc) :
    Tr.pl.epsJ Ce (j + 1) * Tr.pl.rho (j + 1) ≤ 3.84e-14 := by
  obtain ⟨hSR, hPDE⟩ := hS
  set p : LayerParams := Tr.pl.P (j + 1) with hp
  set β : ℝ := p.β with hβdef
  set N : ℝ := p.N with hNdef
  clear_value p β N
  set m0r : ℝ := (p.m0 : ℝ) with hm0r
  clear_value m0r
  have hm0r0 : 0 ≤ m0r := by rw [hm0r]; exact Nat.cast_nonneg _
  have hβ0 : 0 < β := by rw [hβdef]; exact p.β_pos
  have hβ1 : β ≤ 1 / 80 := by rw [hβdef]; exact p.β_le
  have hNk : Tr.pl.N (j + 1) = N := by rw [hNdef, hp]; simp [Tower.TowerData.N]
  rw [hNk] at hN
  obtain ⟨hNe, -, hthr⟩ := Tower.nthrAbs_spec β (Ce β) N hN hβ0 hβ1
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hNe
  set L : ℝ := Real.log N with hLdef
  clear_value L
  have hL1 : 1 ≤ L := by rw [hLdef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hLβ : 1 ≤ L / β := by rw [le_div_iff₀ hβ0]; linarith
  set Q : ℝ := N ^ (-(β / 2)) * L ^ (Ce β) * (L / β) ^ 2 with hQ
  clear_value Q
  have hQ1 : Q ≤ 1e-6 := hthr
  have hε : Tr.pl.epsJ Ce (j + 1) = N ^ (-(3 * β / 2)) * L ^ (Ce β) := by
    unfold Tower.TowerData.epsJ Tower.TowerData.gaugeJ; rw [ite_eq_right (Nat.succ_ne_zero j), hNk,
        ← hp, ← hβdef, ← hLdef]
  have hε0 : 0 ≤ Tr.pl.epsJ Ce (j + 1) := by rw [hε]; positivity
  have hsplitN : N ^ (-(3 * β / 2)) = N ^ (-β) * N ^ (-(β / 2)) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hεQ : Tr.pl.epsJ Ce (j + 1) * (N ^ β * (L / β) ^ 2) = Q := by
    rw [hε, hQ]
    have : N ^ (-(3 * β / 2)) * N ^ β = N ^ (-(β / 2)) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    calc N ^ (-(3 * β / 2)) * L ^ (Ce β) * (N ^ β * (L / β) ^ 2)
        = (N ^ (-(3 * β / 2)) * N ^ β) * L ^ (Ce β) * (L / β) ^ 2 := by ring
      _ = _ := by rw [this]
  have hεβ : Tr.pl.epsJ Ce (j + 1) ≤ N ^ (-β) * β ^ 2 := by
    have h1 : Tr.pl.epsJ Ce (j + 1) = N ^ (-β) * β ^ 2 * (Q / L ^ 2) := by
      rw [hε, hsplitN, hQ]; field_simp
    rw [h1]
    have h2 : Q / L ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ N ^ (-β) * β ^ 2 := by positivity
    nlinarith
  have hframe : ∀ a : ℝ, ‖frameE2 a‖ = 1 :=
    BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2
  have hA0 : Tr.pl.Aflat 0 = Tr.pl.base.A0 := by
    unfold Tower.TowerData.Aflat Tower.TowerData.Agrad Tower.TowerData.Theta Tower.TowerData.xi
        Tower.TowerData.N
        Tower.TowerData.xiN
    simp only [ite_true, norm_smul, hframe, mul_one, Real.norm_eq_abs, Tower.BaseParams.Theta0]
    rw [abs_neg, abs_div, abs_of_pos Tr.pl.base.N0_pos,
        abs_of_pos (lt_of_lt_of_le one_pos Tr.pl.base.A0_ge),
      div_mul_cancel₀ _ Tr.pl.base.N0_pos.ne']
  have hAind : ∀ i, i ≤ j + 1 → (1e10 : ℝ) ^ i * Tr.pl.base.A0 ≤ Tr.pl.Aflat i := by
    intro i
    induction i with
    | zero => intro _; rw [hA0]; simp
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hpos : 0 < Tr.pl.Aflat i := hSR.Aflat_pos i (by omega)
      have hrho : (1e10 : ℝ) ≤ Tr.pl.rho (i + 1) := hSR.S7_rho (i + 1) (by omega) hi
      have heq : Tr.pl.Aflat (i + 1) = Tr.pl.rho (i + 1) * Tr.pl.Aflat i := by
        unfold Tower.TowerData.rho; rw [Nat.add_sub_cancel, div_mul_cancel₀ _ hpos.ne']
      rw [heq, pow_succ]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1e10 by norm_num) i]
  have hAk : (1e10 : ℝ) ≤ Tr.pl.Aflat j := by
    have h1 := hAind j (by omega)
    have h2 : (1e10 : ℝ) ^ 1 ≤ (1e10 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj
    nlinarith [Tr.pl.base.A0_ge, pow_nonneg (show (0 : ℝ) ≤ 1e10 by norm_num) j]
  have hAkpos : 0 < Tr.pl.Aflat j := by linarith
  have hfrakA : ∀ i, i ≤ j + 1 → (1e5 : ℝ) * (1e10 : ℝ) ^ i ≤ Tr.pl.frakA i := by
    intro i hi
    unfold Tower.TowerData.frakA
    have h1 := hAind i hi
    have h2 : (1e5 : ℝ) ≤ κc * Tr.pl.base.A0 := hSR.S7_base
    calc (1e5 : ℝ) * (1e10 : ℝ) ^ i ≤ (κc * Tr.pl.base.A0) * (1e10 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg (by norm_num) i)
      _ = κc * ((1e10 : ℝ) ^ i * Tr.pl.base.A0) := by ring
      _ ≤ κc * Tr.pl.Aflat i := mul_le_mul_of_nonneg_left h1 hκ.le
  have hfrakA1 : ∀ i, i ≤ j + 1 → (1 : ℝ) ≤ Tr.pl.frakA i := fun i hi ↦
    le_trans
      (by have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 1e10 by norm_num) (Nat.zero_le i);
           simp at this; nlinarith)
      (hfrakA i hi)
  have hfrakApos : ∀ i, i ≤ j + 1 → 0 < Tr.pl.frakA i :=
    fun i hi ↦ lt_of_lt_of_le one_pos (hfrakA1 i hi)
  have hρkpos : 0 < Tr.pl.rho j := lt_of_lt_of_le (by norm_num) (hSR.S7_rho j hj (by omega))
  have hramp : Tr.pl.ramp (j + 1) (Tr.pl.t (j + 1)) = 1 := by
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    have hre := hSR.ramp_end (j + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hre
    have hNk0 : 0 < Tr.pl.N j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; simp [Tower.TowerData.N, Tr.pl.base.N0_pos]
      · simp only [Tower.TowerData.N, h0.ne', ↓reduceIte]; unfold LayerParams.N;
            exact Real.exp_pos _
    rw [Nat.add_sub_cancel]
    have : (Tr.pl.N j)⁻¹ ≤ Tr.pl.t (j + 1) - Tr.pl.tIn (j + 1) := by linarith
    calc (1 : ℝ) = Tr.pl.N j * (Tr.pl.N j)⁻¹ := by field_simp
      _ ≤ Tr.pl.N j * (Tr.pl.t (j + 1) - Tr.pl.tIn (j + 1)) :=
        mul_le_mul_of_nonneg_left this hNk0.le
  have hTheta : |Tr.pl.Theta (j + 1) (Tr.pl.t (j + 1))| ≤ 32 * N ^ (β - 1) := by
    unfold Tower.TowerData.Theta
    have hseedpos : 0 < p.thetaSeed := by
      unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos
          (by unfold LayerParams.N; exact Real.exp_pos _) _
    obtain ⟨tv, -, -, -, -, -, -, hΛg, -⟩ := hPDE.birth (j + 1) (by omega) le_rfl
    have hgpos : 0 ≤ Tr.pl.growth (j + 1) (Tr.pl.t (j + 1)) := (Real.exp_pos _).le.trans hΛg
    have hpark : p.thetaPark = N ^ (β - 1) := by
      unfold LayerParams.thetaPark; rw [← hNdef, ← hβdef]; congr 1; ring
    rw [ite_eq_right (Nat.succ_ne_zero j), hramp, one_mul, Tower.TowerData.sgnAmp, abs_mul, abs_neg,
        abs_one, one_mul, abs_mul, ← hp,
      abs_of_pos hseedpos, abs_of_nonneg hgpos, ← hpark, mul_comm]
    exact hamp
  have hψ₀pos : 0 < p.psi0 := by
    unfold LayerParams.psi0
    have : 0 < p.steer := by
      rw [hsched]; unfold Tower.TowerData.steerSched Tower.Schedule.steerR
      split_ifs
      · positivity
      · exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hfrakApos _ (by omega)) _))
          (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num)
            (hSR.S7_rho _ (by omega) (by omega))) _)
    exact mul_pos this (Real.rpow_pos_of_pos p.aPrev_pos _)
  have hxiN : ‖Tr.pl.xiN (j + 1) (Tr.pl.t (j + 1))‖ ≤ 5.7 / p.psi0 := by
    have hW := (hSR.W3_stretch (j + 1) (by omega) le_rfl).2
    rw [le_div_iff₀ hψ₀pos]; unfold Tower.TowerData.psi0 at hW; rw [← hp] at hW; linarith
  have hAnew : Tr.pl.Aflat (j + 1) ≤ 182.4 * N ^ β / p.psi0 := by
    unfold Tower.TowerData.Aflat Tower.TowerData.Agrad Tower.TowerData.xi
    rw [norm_smul, hNk, Real.norm_eq_abs, abs_of_pos hNpos]
    calc |Tr.pl.Theta (j + 1) (Tr.pl.t (j + 1))| * (N * ‖Tr.pl.xiN (j + 1) (Tr.pl.t (j + 1))‖)
        ≤ (32 * N ^ (β - 1)) * (N * (5.7 / p.psi0)) :=
          mul_le_mul hTheta (mul_le_mul_of_nonneg_left hxiN hNpos.le) (by positivity)
            (by positivity)
      _ = 182.4 * (N ^ (β - 1) * N ^ (1 : ℝ)) / p.psi0 := by rw [Real.rpow_one]; ring
      _ = 182.4 * N ^ β / p.psi0 := by rw [← Real.rpow_add hNpos, show β - 1 + 1 = β by ring]
  have haPrev : p.aPrev ≤ 8 * Tr.pl.frakA j := by
    rw [hp, (hSR.sched (j + 1) (by omega) le_rfl).2, Nat.add_sub_cancel]
    unfold Tower.TowerData.frakA
    have hman := hSR.man_mem (j + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hman
    have hAw := (hPDE.L j hj (by omega)).A_window (Tr.pl.manStart (j + 1))
      ⟨(show Tr.pl.tIn j ≤ Tr.pl.t j from by
          unfold Tower.TowerData.tIn
          exact (hSR.t_mono.le_iff_le (by simp only [Set.mem_ofPred_eq]; omega)
            (by simp only [Set.mem_ofPred_eq]; omega)).2 (Nat.sub_le j 1)).trans hman.1.le,
        hman.2.le⟩ hman.1.le
    calc κc * Tr.pl.Agrad j (Tr.pl.manStart (j + 1)) ≤
          κc * (8 * Tr.pl.Aflat j) := mul_le_mul_of_nonneg_left hAw.2 hκ.le
      _ = 8 * (κc * Tr.pl.Aflat j) := by ring
  have hst : 0 < p.steer := by
    rw [hsched]; unfold Tower.TowerData.steerSched Tower.Schedule.steerR
    split_ifs
    · positivity
    · exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hfrakApos _ (by omega)) _))
        (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) (hSR.S7_rho _ (by omega) (by omega))) _)
  have hFk := hfrakApos j (by omega)
  have h8 : (8 * Tr.pl.frakA j) ^ (-(1 / 3 : ℝ)) = Tr.pl.frakA j ^ (-(1 / 3 : ℝ)) / 2 := by
    rw [Real.mul_rpow (by norm_num) hFk.le,
      show (8 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 2 by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)];
            norm_num [Real.rpow_neg_one]]
    ring
  have hψlow : p.steer * Tr.pl.frakA j ^ (-(1 / 3 : ℝ)) / 2 ≤ p.psi0 := by
    unfold LayerParams.psi0
    rw [mul_div_assoc, ← h8]
    exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos p.aPrev_pos haPrev (by norm_num)) hst.le
  have hcancel : Tr.pl.frakA j ^ (1 / 3 : ℝ) * Tr.pl.frakA j ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hFk]; norm_num
  have hinvψ : 1 / p.psi0 ≤ 2 * Tr.pl.frakA j ^ (1 / 3 : ℝ) / p.steer := by
    rw [div_le_div_iff₀ hψ₀pos hst]
    calc 1 * p.steer = 2 * Tr.pl.frakA j ^ (1 / 3 : ℝ) *
          (p.steer * Tr.pl.frakA j ^ (-(1 / 3 : ℝ)) / 2) := by
          grind
      _ ≤ 2 * Tr.pl.frakA j ^ (1 / 3 : ℝ) * p.psi0 :=
        mul_le_mul_of_nonneg_left hψlow (by positivity)
  have hθ : Tr.pl.frakA j ^ (1 / 3 : ℝ) / p.steer ≤ (L / β) ^ 2 := by
    rw [hsched]
    unfold Tower.TowerData.steerSched Tower.Schedule.steerR
    split_ifs with hk2
    · have hk1 : j = 1 := by omega
      have hN2 : Tr.pl.N (1 + 1) = N := by rw [← hNk, hk1]
      have hP2 : Tr.pl.P (1 + 1) = p := by rw [hp, hk1]
      have hx0 : 0 < L / (5 * β) := by positivity
      have hx1 : 1 ≤ L / (5 * β) := by rw [le_div_iff₀ (by positivity)]; linarith only [hβ1, hL1]
      have e1 : Real.log (Tr.pl.N (1 + 1)) = L := by rw [hN2, hLdef]
      have e2 : (Tr.pl.P (1 + 1)).β = β := by rw [hP2, hβdef]
      have hx1' : 1 ≤ Real.log (Tr.pl.N (1 + 1)) / (5 * (Tr.pl.P (1 + 1)).β) := by
        rw [e1, e2]; exact hx1
      have hg3' : Tr.pl.frakA 1 ≤ (L / (5 * β)) ^ (6 : ℕ) := by
        obtain ⟨-, -, hg3, -⟩ := hSR.S7_gauge 1 le_rfl (by omega)
        have h6 :=
          hg3.trans (Real.rpow_le_rpow_of_exponent_le hx1' (show (3.1 : ℝ) ≤ 6 by norm_num))
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, e1, e2] at h6
        exact h6
      have hsq : Real.sqrt 2 ≤ 3 / 2 := by
        rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hst2 : (3 / 10 : ℝ) ≤ 0.45 / Real.sqrt 2 := by
        rw [le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]; linarith only [hsq]
      have hF13 : Tr.pl.frakA 1 ^ (1 / 3 : ℝ) ≤ (L / (5 * β)) ^ 2 := by
        calc Tr.pl.frakA 1 ^ (1 / 3 : ℝ) ≤ ((L / (5 * β)) ^ (6 : ℕ)) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (hfrakApos 1 (by omega)).le hg3' (by norm_num)
          _ = (L / (5 * β)) ^ ((6 : ℝ) * (1 / 3)) := by
              rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hx0.le]; norm_num
          _ = (L / (5 * β)) ^ 2 := by norm_num
      have h25 : (L / (5 * β)) ^ 2 = (L / β) ^ 2 / 25 := by ring
      rw [hk1, div_le_iff₀ (by positivity)]
      have hLβ0 : 0 ≤ (L / β) ^ 2 := by positivity
      have hprod := mul_le_mul_of_nonneg_left hst2 hLβ0
      linarith only [hprod, hF13, h25, hLβ0]
    · rw [Nat.add_sub_cancel]
      have hρj : 0 < Tr.pl.rho j := lt_of_lt_of_le (by norm_num) (hSR.S7_rho j hj (by omega))
      have hρhalf : 0 < Tr.pl.rho j ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρj _
      have heq : Tr.pl.frakA j ^ (1 / 3 : ℝ) /
          (55.2 * Tr.pl.frakA j ^ (1 / 3 : ℝ) * Tr.pl.rho j ^ (-(1 / 2 : ℝ))) =
          Tr.pl.rho j ^ (1 / 2 : ℝ) / 55.2 := by
        rw [Real.rpow_neg hρj.le]
        field_simp
      rw [heq, div_le_iff₀ (by norm_num)]
      have hg1 := (hSR.S7_gauge j hj le_rfl).1
      rw [hNk, ← hp, ← hβdef, ← hLdef] at hg1
      have h1 : Tr.pl.rho j ^ (1 / 2 : ℝ) ≤ L / β := by
        rw [le_div_iff₀ hβ0]; nlinarith only [hg1, mul_pos hβ0 hρhalf]
      have h3 : L / β ≤ (L / β) ^ 2 := le_self_pow₀ hLβ two_ne_zero
      nlinarith only [h1, h3, sq_nonneg (L / β), hρhalf]
  have hAnew' : Tr.pl.Aflat (j + 1) ≤ 364.8 * (N ^ β * (L / β) ^ 2) := by
    calc Tr.pl.Aflat (j + 1) ≤ 182.4 * N ^ β / p.psi0 := hAnew
      _ = 182.4 * N ^ β * (1 / p.psi0) := by ring
      _ ≤ 182.4 * N ^ β * (2 * Tr.pl.frakA j ^ (1 / 3 : ℝ) / p.steer) :=
        mul_le_mul_of_nonneg_left hinvψ (by positivity)
      _ = 364.8 * N ^ β * (Tr.pl.frakA j ^ (1 / 3 : ℝ) / p.steer) := by ring
      _ ≤ 364.8 * N ^ β * (L / β) ^ 2 := mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = 364.8 * (N ^ β * (L / β) ^ 2) := by ring
  have hρnew : Tr.pl.rho (j + 1) ≤ 3.648e-8 * (N ^ β * (L / β) ^ 2) := by
    unfold Tower.TowerData.rho
    rw [Nat.add_sub_cancel, div_le_iff₀ hAkpos]
    have hX0 : 0 ≤ 3.648e-8 * (N ^ β * (L / β) ^ 2) := by positivity
    have hprod := mul_le_mul_of_nonneg_left hAk hX0
    linarith only [hprod, hAnew']
  have hερ : Tr.pl.epsJ Ce (j + 1) * Tr.pl.rho (j + 1) ≤ 3.84e-14 := by
    calc Tr.pl.epsJ Ce (j + 1) * Tr.pl.rho (j + 1) ≤
          Tr.pl.epsJ Ce (j + 1) * (3.648e-8 * (N ^ β * (L / β) ^ 2)) :=
          mul_le_mul_of_nonneg_left hρnew hε0
      _ = 3.648e-8 * Q := by rw [← hεQ]; ring
      _ ≤ 3.648e-8 * 1e-6 := mul_le_mul_of_nonneg_left hQ1 (by norm_num)
      _ ≤ 3.84e-14 := by norm_num
  exact hερ

/-- The weighted jet errors of the layers up to `k` stay small over the step:
`(∑_{i ≤ k} epsJRing Cε i · sigmaFlat i) (w - t k) ≤ 10⁻³`. -/
theorem growing_H2strict_ring_s_for_3_aux_jet
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hera : t₁ - T.pl.t k ≤ T.pl.varsigma k) (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁) :
    (∑ i ∈ Finset.range (k + 1), T'.epsJRing Cε i * T'.pl.sigmaFlat i) * (w - T.pl.t k) ≤ 1e-3 := by
  obtain ⟨hκ, hk, -, -, -, -, -, -, -, hlay, hsumσ, hεk, -, hσpos, hεold, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hσeq : ∀ i ≤ k, T'.pl.sigmaFlat i = T.pl.sigmaFlat i := fun i hi ↦ (hlay i hi).2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlast⟩ :=
    schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state
  obtain ⟨-, h12, -⟩ := hlast k hk le_rfl
  have hσk1 : 0 ≤ T'.pl.sigmaFlat (k - 1) := hσpos.le
  have hσnn : ∀ i, 0 ≤ T'.pl.sigmaFlat i := fun i ↦ by
    unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_nonneg _
  have hS : ∑ i ∈ Finset.range (k + 1), T'.epsJRing Cε i * T'.pl.sigmaFlat i ≤
      (2.7e-8 * (1 + 1.1e-5) + 1e-5) * T'.pl.sigmaFlat (k - 1) := by
    rw [Finset.sum_range_succ]
    have h1 : ∑ i ∈ Finset.range k, T'.epsJRing Cε i * T'.pl.sigmaFlat i ≤
        2.7e-8 * ∑ i ∈ Finset.range k, T'.pl.sigmaFlat i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.1 hi
      exact mul_le_mul_of_nonneg_right (hεold i hik).2 (hσnn i)
    have h2 : ∑ i ∈ Finset.range k, T'.pl.sigmaFlat i ≤ (1 + 1.1e-5) * T'.pl.sigmaFlat (k - 1) := by
      have e : Finset.range k = Finset.range (k - 1 + 1) := by rw [Nat.sub_add_cancel hk]
      rw [e, Finset.sum_range_succ]; linarith
    linarith
  have hdur0 : 0 ≤ w - T.pl.t k := by linarith [hw.1]
  have hdur : w - T.pl.t k ≤ T.pl.varsigma k := by linarith [hw.2]
  calc (∑ i ∈ Finset.range (k + 1), T'.epsJRing Cε i * T'.pl.sigmaFlat i) * (w - T.pl.t k)
      ≤ (2.7e-8 * (1 + 1.1e-5) + 1e-5) * T'.pl.sigmaFlat (k - 1) * T.pl.varsigma k :=
        mul_le_mul hS hdur hdur0 (mul_nonneg (by norm_num) hσk1)
    _ = (2.7e-8 * (1 + 1.1e-5) + 1e-5) * (T.pl.sigmaFlat (k - 1) * T.pl.varsigma k) := by
      rw [hσeq (k - 1) (Nat.sub_le k 1)]; ring
    _ ≤ (2.7e-8 * (1 + 1.1e-5) + 1e-5) * 1.2 := mul_le_mul_of_nonneg_left h12 (by norm_num)
    _ ≤ 1e-3 := by norm_num

/-- The steering angle of the child is in `(0, 1/100]`. -/
theorem growing_H2strict_ring_s_for_3_aux_psi0
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrevNext ∧
      aPrevNext ≤ κc * (Real.exp 0.123 * T.pl.Aflat k)) :
    0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1 / 100 := by
  have hψpin : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * aPrevNext ^ (-(1 / 3 : ℝ)) := by
    change (T'.pl.P (k + 1)).psi0 = _
    unfold LayerParams.psi0
    rw [hrun.2.2.1, hrun.2.2.2.2.2.2.2.1]
  have h := psi0_next_facts (hD := hD) (T' := T') (hlam := hlam) (hpa := hpa) (hCr := hD.cg)
      (hψpin := hψpin)
  exact ⟨h.1, h.2.1⟩

/-- Under the stage hypotheses the parent growth at `t k` is at least `exp Λ` and seed times growth
is at most `32 thetaPark`. -/
private theorem growing_H2strict_ring_s_for_3_aux_birth32
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext) :
    Real.exp (T.pl.P k).Λ ≤ T.pl.growth k (T.pl.t k) ∧
      T.pl.growth k (T.pl.t k) * (T.pl.P k).thetaSeed ≤ 32 * (T.pl.P k).thetaPark := by
  obtain ⟨c, -, hexp, hamp, -⟩ := hD.self
  refine ⟨hexp, hamp.trans ?_⟩
  have h0 : 0 ≤ (T.pl.P k).thetaPark := by
    unfold Layer.LayerParams.thetaPark Layer.LayerParams.N; exact Real.rpow_nonneg
        (Real.exp_pos _).le _
  exact mul_le_mul_of_nonneg_right (by norm_num) h0

/-- Budget of the parent jet error:
`epsJ Cε k · sigmaFlat k · varsigma k ≤ 10⁻³ exp (-0.05) psi0Sched (k + 1)`. -/
private theorem growing_H2strict_ring_s_for_3_aux_leverCrossBudget
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext) :
    T.pl.epsJ Cε k * T.pl.sigmaFlat k * T.pl.varsigma k ≤
      1e-3 * (Real.exp (-0.05) * T.pl.psi0Sched (k + 1)) := by
  have hκ := hD.kpos
  have hk := hD.hk
  obtain ⟨hSR, hPDE⟩ := hD.state
  have hN' : Tower.NthrAbs (T.pl.P k).β (Cε (T.pl.P k).β) ≤ T.pl.N k :=
    (hD.nabs _ (T.pl.P k).β_pos).trans (hD.thr k hk le_rfl)
  have hexp : (0.95 : ℝ) ≤ Real.exp (-0.05) := by
    have := Real.add_one_le_exp (-0.05 : ℝ); linarith only [this]
  have hframe : ∀ a : ℝ, ‖frameE2 a‖ = 1 := fun a ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hc : frameE2 a 0 = -Real.sin a ∧ frameE2 a 1 = Real.cos a := by
      constructor <;> simp [frameE2, e]
    rw [hc.1, hc.2, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have hAg0 : ∀ t', T.pl.Agrad 0 t' = T.pl.base.A0 := by
    intro t'
    unfold Tower.TowerData.Agrad Tower.TowerData.Theta Tower.TowerData.xi Tower.TowerData.N
        Tower.TowerData.xiN
    simp only [ite_true, norm_smul, hframe, mul_one, Real.norm_eq_abs, Tower.BaseParams.Theta0]
    rw [abs_neg, abs_div, abs_of_pos T.pl.base.N0_pos,
        abs_of_pos (lt_of_lt_of_le one_pos T.pl.base.A0_ge),
      div_mul_cancel₀ _ T.pl.base.N0_pos.ne']
  have hA0 : T.pl.Aflat 0 = T.pl.base.A0 := hAg0 _
  have hAind : ∀ i, i ≤ k → (1e10 : ℝ) ^ i * T.pl.base.A0 ≤ T.pl.Aflat i := by
    intro i
    induction i with
    | zero => intro _; rw [hA0]; simp
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hpos : 0 < T.pl.Aflat i := hSR.Aflat_pos i (by omega)
      have hrho : (1e10 : ℝ) ≤ T.pl.rho (i + 1) := hSR.S7_rho (i + 1) (by omega) hi
      have heq : T.pl.Aflat (i + 1) = T.pl.rho (i + 1) * T.pl.Aflat i := by
        unfold Tower.TowerData.rho; rw [Nat.add_sub_cancel, div_mul_cancel₀ _ hpos.ne']
      rw [heq, pow_succ]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1e10 by norm_num) i]
  have hfrakA : ∀ i, i ≤ k → (1e5 : ℝ) * (1e10 : ℝ) ^ i ≤ T.pl.frakA i := by
    intro i hi
    unfold Tower.TowerData.frakA
    have h1 := hAind i hi
    have h2 : (1e5 : ℝ) ≤ κc * T.pl.base.A0 := hSR.S7_base
    calc (1e5 : ℝ) * (1e10 : ℝ) ^ i ≤ (κc * T.pl.base.A0) * (1e10 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg (by norm_num) i)
      _ = κc * ((1e10 : ℝ) ^ i * T.pl.base.A0) := by ring
      _ ≤ κc * T.pl.Aflat i := mul_le_mul_of_nonneg_left h1 hκ.le
  have hfrakA1 : ∀ i, i ≤ k → (1 : ℝ) ≤ T.pl.frakA i := fun i hi ↦
    le_trans
      (by have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 1e10 by norm_num) (Nat.zero_le i);
           simp at this; nlinarith)
      (hfrakA i hi)
  have hfrakApos : ∀ i, i ≤ k → 0 < T.pl.frakA i := fun i hi ↦ lt_of_lt_of_le one_pos (hfrakA1 i hi)
  rcases Nat.lt_or_ge k 2 with hlt | hk2
  · obtain rfl : k = 1 := by omega
    set p : Layer.LayerParams := T.pl.P 1 with hp
    set β : ℝ := p.β with hβdef
    set N : ℝ := p.N with hNdef
    clear_value p β N
    set m0r : ℝ := (p.m0 : ℝ) with hm0r
    clear_value m0r
    have hm0r0 : 0 ≤ m0r := by rw [hm0r]; exact Nat.cast_nonneg _
    have hβ0 : 0 < β := by rw [hβdef]; exact p.β_pos
    have hβ1 : β ≤ 1 / 80 := by rw [hβdef]; exact p.β_le
    have hNk : T.pl.N 1 = N := by rw [hNdef, hp]; simp [Tower.TowerData.N]
    rw [hNk] at hN'
    have hN1 : Tower.NthrAbs β (Cε β) ≤ N := hN'
    obtain ⟨hNe, hthr3, -⟩ := Tower.nthrAbs_spec β (Cε β) N hN1 hβ0 hβ1
    have hNpos : 0 < N := (Real.exp_pos 1).trans_le hNe
    set L : ℝ := Real.log N with hLdef
    clear_value L
    have hL1 : 1 ≤ L := by rw [hLdef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
    have hL0 : 0 < L := by linarith
    have hC1 : 1 ≤ Cε β := by
      have h1 := hD.cg β hβ0 hβ1
      have h2 := hD.ceps β
      have h2' := hD.cn β
      have h3 : 0 ≤ 8 / β := by positivity
      linarith
    have hroom : N ^ (-(β / 2)) * L ^ (Cε β) * L ^ 4 ≤ 1e-6 / 6400 := by
      have hthr3' : N ^ (-(β / 2)) * (L ^ (Cε β)) ^ 3 * (L / β) ^ 2 ≤ 1e-6 := by
        have h := hthr3; unfold Tower.gaugeP at h; rwa [← hLdef] at h
      have hLC : L ≤ L ^ (Cε β) := by
        have := Real.rpow_le_rpow_of_exponent_le hL1 hC1; rwa [Real.rpow_one] at this
      have hLC0 : 0 ≤ L ^ (Cε β) := by positivity
      have hLβ80 : 80 * L ≤ L / β := by
        rw [le_div_iff₀ hβ0]; nlinarith
      have hLβ2 : 6400 * L ^ 2 ≤ (L / β) ^ 2 := by nlinarith [hLβ80, hL0]
      have hN0 : 0 ≤ N ^ (-(β / 2)) := Real.rpow_nonneg hNpos.le _
      have e1 : 6400 * (L ^ (Cε β) * L ^ 4) ≤ (L ^ (Cε β)) ^ 3 * (L / β) ^ 2 := by
        rw [show (L ^ (Cε β)) ^ 3 * (L / β) ^ 2 =
            L ^ (Cε β) * (L ^ (Cε β) * L ^ (Cε β) * (L / β) ^ 2) by ring,
          show 6400 * (L ^ (Cε β) * L ^ 4) = L ^ (Cε β) * (L * L * (6400 * L ^ 2)) by ring]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul hLC hLC hL0.le hLC0) hLβ2 (by positivity) (by positivity)) hLC0
      have e2 : 6400 * (N ^ (-(β / 2)) * L ^ (Cε β) * L ^ 4) ≤ 1e-6 :=
        calc 6400 * (N ^ (-(β / 2)) * L ^ (Cε β) * L ^ 4) =
              N ^ (-(β / 2)) * (6400 * (L ^ (Cε β) * L ^ 4)) := by ring
          _ ≤ N ^ (-(β / 2)) * ((L ^ (Cε β)) ^ 3 * (L / β) ^ 2) := mul_le_mul_of_nonneg_left e1 hN0
          _ = N ^ (-(β / 2)) * (L ^ (Cε β)) ^ 3 * (L / β) ^ 2 := by ring
          _ ≤ 1e-6 := hthr3'
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6400)]; linarith
    have hε : T.pl.epsJ Cε 1 = N ^ (-(3 * β / 2)) * L ^ (Cε β) := by
      unfold Tower.TowerData.epsJ Tower.TowerData.gaugeJ; rw [ite_eq_right one_ne_zero, hNk,
          ← hp, ← hβdef, ← hLdef]
    have hε0 : 0 ≤ T.pl.epsJ Cε 1 := by rw [hε]; positivity
    have hF0eq : T.pl.frakA 0 = κc * T.pl.base.A0 := by unfold Tower.TowerData.frakA; rw [hA0]
    have hF0ge : (1e5 : ℝ) ≤ T.pl.frakA 0 := by rw [hF0eq]; exact hSR.S7_base
    have hF0pos : 0 < T.pl.frakA 0 := by linarith
    have hsq : Real.sqrt (κc * T.pl.base.A0) ≤ L := by
      have h := hD.basesmall.2.2.1; rwa [hNk, ← hLdef] at h
    have hF0L : T.pl.frakA 0 ≤ L ^ 2 := by
      rw [hF0eq]
      have h0 : 0 ≤ κc * T.pl.base.A0 := by nlinarith [T.pl.base.A0_ge]
      calc κc * T.pl.base.A0 = Real.sqrt (κc * T.pl.base.A0) ^ 2 := (Real.sq_sqrt h0).symm
        _ ≤ L ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    have hκL : κc ≤ L ^ 2 := by
      have h1 : κc ≤ κc * T.pl.base.A0 := le_mul_of_one_le_right hκ.le T.pl.base.A0_ge
      rw [← hF0eq] at h1
      exact h1.trans hF0L
    set θ : ℝ := 0.45 / Real.sqrt 2 with hθ
    have hθlo : (0.318 : ℝ) ≤ θ := by
      have hs : Real.sqrt 2 ≤ 1.4143 := by
        rw [show (1.4143 : ℝ) = Real.sqrt (1.4143 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      rw [hθ, le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]; nlinarith
    have hθpos : 0 < θ := by linarith
    have hst1 : T.pl.steerSched 1 = θ := by
      unfold Tower.TowerData.steerSched Tower.Schedule.steerR; rw [ite_eq_left (by norm_num)]
    have hst2 : T.pl.steerSched 2 = θ := by
      unfold Tower.TowerData.steerSched Tower.Schedule.steerR; rw [ite_eq_left le_rfl]
    have hsched := hSR.sched 1 le_rfl le_rfl
    have haPrev : p.aPrev = T.pl.frakA 0 := by
      rw [hp, hsched.2, Nat.sub_self, hAg0, hF0eq]
    have hsteer : p.steer = θ := by rw [hp, hsched.1, hst1]
    have hψ : p.psi0 = θ * T.pl.frakA 0 ^ (-(1 / 3 : ℝ)) := by
      unfold Layer.LayerParams.psi0; rw [hsteer, haPrev]
    have hψ₀pos : 0 < p.psi0 := by rw [hψ]; exact mul_pos hθpos (Real.rpow_pos_of_pos hF0pos _)
    have hinvψ : 1 / p.psi0 ≤ L ^ 2 / θ := by
      rw [hψ, div_le_div_iff₀ (mul_pos hθpos (Real.rpow_pos_of_pos hF0pos _)) hθpos]
      have h13 : T.pl.frakA 0 ^ (1 / 3 : ℝ) ≤ L ^ 2 := by
        calc T.pl.frakA 0 ^ (1 / 3 : ℝ) ≤ T.pl.frakA 0 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = T.pl.frakA 0 := Real.rpow_one _
          _ ≤ L ^ 2 := hF0L
      have hcancel : T.pl.frakA 0 ^ (-(1 / 3 : ℝ)) * T.pl.frakA 0 ^ (1 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add hF0pos]; norm_num
      calc 1 * θ =
            θ * (T.pl.frakA 0 ^ (-(1 / 3 : ℝ)) *
              T.pl.frakA 0 ^ (1 / 3 : ℝ)) := by rw [hcancel]; ring
        _ = T.pl.frakA 0 ^ (1 / 3 : ℝ) * (θ * T.pl.frakA 0 ^ (-(1 / 3 : ℝ))) := by ring
        _ ≤ L ^ 2 * (θ * T.pl.frakA 0 ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_right h13 (mul_pos hθpos (Real.rpow_pos_of_pos hF0pos _)).le
    obtain ⟨hexpΛle, hamp32⟩ := growing_H2strict_ring_s_for_3_aux_birth32 (hD := hD)
    have hgpos : 0 < T.pl.growth 1 (T.pl.t 1) := lt_of_lt_of_le (Real.exp_pos _) hexpΛle
    have hpark : p.thetaPark = N ^ (β - 1) := by
      unfold Layer.LayerParams.thetaPark; rw [← hNdef, ← hβdef, show -1 + β = β - 1 by ring]
    have hamp32' : T.pl.growth 1 (T.pl.t 1) * p.thetaSeed ≤ 32 * N ^ (β - 1) := by
      have h := hamp32; rw [← hp, hpark] at h; exact h
    have hramp : T.pl.ramp 1 (T.pl.t 1) = 1 := by
      unfold Tower.TowerData.ramp
      apply Pr.hw.one
      have hre := hSR.ramp_end 1 le_rfl le_rfl
      rw [Nat.sub_self] at hre ⊢
      have hNk0 : 0 < T.pl.N 0 := by simp [Tower.TowerData.N, T.pl.base.N0_pos]
      have : (T.pl.N 0)⁻¹ ≤ T.pl.t 1 - T.pl.tIn 1 := by linarith
      calc (1 : ℝ) = T.pl.N 0 * (T.pl.N 0)⁻¹ := by field_simp
        _ ≤ T.pl.N 0 * (T.pl.t 1 - T.pl.tIn 1) := mul_le_mul_of_nonneg_left this hNk0.le
    have hTheta : |T.pl.Theta 1 (T.pl.t 1)| ≤ 32 * N ^ (β - 1) := by
      unfold Tower.TowerData.Theta
      have hseedpos : 0 < p.thetaSeed := by
        unfold Layer.LayerParams.thetaSeed; exact Real.rpow_pos_of_pos
            (by unfold Layer.LayerParams.N; exact Real.exp_pos _) _
      rw [ite_eq_right one_ne_zero, hramp, one_mul, Tower.TowerData.sgnAmp, abs_mul,
          abs_neg, abs_one,
          one_mul, abs_mul, ← hp,
        abs_of_pos hseedpos, abs_of_pos hgpos]
      calc p.thetaSeed * T.pl.growth 1 (T.pl.t 1) =
            T.pl.growth 1 (T.pl.t 1) * p.thetaSeed := by ring
        _ ≤ 32 * N ^ (β - 1) := hamp32'
    have hxiN : ‖T.pl.xiN 1 (T.pl.t 1)‖ ≤ 5.7 / p.psi0 := by
      have hW := (hSR.W3_stretch 1 le_rfl le_rfl).2
      rw [le_div_iff₀ hψ₀pos]; unfold Tower.TowerData.psi0 at hW; rw [← hp] at hW; linarith
    have hAnew : T.pl.Aflat 1 ≤ 182.4 * N ^ β / p.psi0 := by
      unfold Tower.TowerData.Aflat Tower.TowerData.Agrad Tower.TowerData.xi
      rw [norm_smul, hNk, Real.norm_eq_abs, abs_of_pos hNpos]
      have h32 : 0 ≤ 32 * N ^ (β - 1) := mul_nonneg (by norm_num) (Real.rpow_nonneg hNpos.le _)
      calc |T.pl.Theta 1 (T.pl.t 1)| * (N * ‖T.pl.xiN 1 (T.pl.t 1)‖)
          ≤ (32 * N ^ (β - 1)) * (N * (5.7 / p.psi0)) :=
            mul_le_mul hTheta (mul_le_mul_of_nonneg_left hxiN hNpos.le) (by positivity) h32
        _ = 182.4 * (N ^ (β - 1) * N ^ (1 : ℝ)) / p.psi0 := by rw [Real.rpow_one]; ring
        _ = 182.4 * N ^ β / p.psi0 := by rw [← Real.rpow_add hNpos, show β - 1 + 1 = β by ring]
    have hF1 : T.pl.frakA 1 ≤ 182.4 / θ * N ^ β * L ^ 4 := by
      unfold Tower.TowerData.frakA
      have h1 : T.pl.Aflat 1 ≤ 182.4 * N ^ β * (L ^ 2 / θ) := by
        calc T.pl.Aflat 1 ≤ 182.4 * N ^ β / p.psi0 := hAnew
          _ = 182.4 * N ^ β * (1 / p.psi0) := by ring
          _ ≤ 182.4 * N ^ β * (L ^ 2 / θ) := mul_le_mul_of_nonneg_left hinvψ (by positivity)
      calc κc * T.pl.Aflat 1 ≤ L ^ 2 * (182.4 * N ^ β * (L ^ 2 / θ)) :=
            mul_le_mul hκL h1 (hSR.Aflat_pos 1 le_rfl).le (by positivity)
        _ = 182.4 / θ * N ^ β * L ^ 4 := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    have hFpos : 0 < T.pl.frakA 1 := hfrakApos 1 le_rfl
    have hFge1 : 1 ≤ T.pl.frakA 1 := hfrakA1 1 le_rfl
    have hσ : T.pl.sigmaFlat 1 = T.pl.frakA 1 ^ (1 / 2 : ℝ) := by
      unfold Tower.TowerData.sigmaFlat Tower.TowerData.frakA; rw [Real.sqrt_eq_rpow]
    have hς : T.pl.varsigma 1 = 1.09 * T.pl.frakA 0 ^ (-(1 / 2 : ℝ)) + 3.8 * θ⁻¹ * T.pl.frakA 1 ^
        (-(1 / 6 : ℝ)) := by
      unfold Tower.TowerData.varsigma; rw [Nat.sub_self, hst2]
    have hψS : T.pl.psi0Sched (1 + 1) = θ * T.pl.frakA 1 ^ (-(1 / 3 : ℝ)) := by
      unfold Tower.TowerData.psi0Sched; rw [show 1 + 1 = 2 by rfl, hst2, show 2 - 1 = 1 by rfl]
    rw [hσ, hς, hψS]
    have hF3pos : 0 < T.pl.frakA 1 ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hFpos _
    rw [Real.rpow_neg hFpos.le (1 / 3 : ℝ),
        show 1e-3 * (Real.exp (-0.05) * (θ * (T.pl.frakA 1 ^ (1 / 3 : ℝ))⁻¹)) =
      1e-3 * Real.exp (-0.05) * θ / T.pl.frakA 1 ^ (1 / 3 : ℝ) by rw [div_eq_mul_inv]; ring,
        le_div_iff₀ hF3pos]
    have h56 : T.pl.frakA 1 ^ (1 / 2 : ℝ) * T.pl.frakA 1 ^ (1 / 3 : ℝ) ≤ T.pl.frakA 1 := by
      rw [← Real.rpow_add hFpos]
      calc T.pl.frakA 1 ^ (1 / 2 + 1 / 3 : ℝ) ≤ T.pl.frakA 1 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hFge1 (by norm_num)
        _ = T.pl.frakA 1 := Real.rpow_one _
    have hF0m : T.pl.frakA 0 ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hF1m : T.pl.frakA 1 ^ (-(1 / 6 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hFge1 (by norm_num)
    have hθinv : θ⁻¹ ≤ 1 / 0.318 := by rw [one_div]; exact inv_anti₀ (by norm_num) hθlo
    have hbr : 1.09 * T.pl.frakA 0 ^ (-(1 / 2 : ℝ)) + 3.8 * θ⁻¹ * T.pl.frakA 1 ^
        (-(1 / 6 : ℝ)) ≤ 13.04 := by
      have h1 : 1.09 * T.pl.frakA 0 ^ (-(1 / 2 : ℝ)) ≤ 1.09 :=
        mul_le_of_le_one_right (by norm_num) hF0m
      have h2 : 3.8 * θ⁻¹ * T.pl.frakA 1 ^ (-(1 / 6 : ℝ)) ≤ 3.8 * (1 / 0.318) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hθinv (by norm_num)) hF1m
          (Real.rpow_nonneg hFpos.le _) (by positivity)
      norm_num at h2; linarith
    have hbr0 : 0 ≤ 1.09 * T.pl.frakA 0 ^ (-(1 / 2 : ℝ)) + 3.8 * θ⁻¹ * T.pl.frakA 1 ^
        (-(1 / 6 : ℝ)) := by positivity
    have hεF : T.pl.epsJ Cε 1 * T.pl.frakA 1 ≤ 182.4 / θ * (1e-6 / 6400) := by
      calc T.pl.epsJ Cε 1 * T.pl.frakA 1 ≤
            T.pl.epsJ Cε 1 * (182.4 / θ * N ^ β * L ^ 4) := mul_le_mul_of_nonneg_left hF1 hε0
        _ = 182.4 / θ * ((N ^ (-(3 * β / 2)) * N ^ β) * L ^ (Cε β) * L ^ 4) := by rw [hε]; ring
        _ = 182.4 / θ * (N ^ (-(β / 2)) * L ^ (Cε β) * L ^ 4) := by
            rw [← Real.rpow_add hNpos]; congr 2; congr 2; ring
        _ ≤ 182.4 / θ * (1e-6 / 6400) := mul_le_mul_of_nonneg_left hroom (by positivity)
    have hcθ : 182.4 / θ ≤ 182.4 / 0.318 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hθlo
    calc T.pl.epsJ Cε 1 * T.pl.frakA 1 ^ (1 / 2 : ℝ) *
          (1.09 * T.pl.frakA 0 ^ (-(1 / 2 : ℝ)) + 3.8 * θ⁻¹ * T.pl.frakA 1 ^ (-(1 / 6 : ℝ))) *
            T.pl.frakA 1 ^ (1 / 3 : ℝ)
        = T.pl.epsJ Cε 1 * (T.pl.frakA 1 ^ (1 / 2 : ℝ) * T.pl.frakA 1 ^ (1 / 3 : ℝ)) *
          (1.09 * T.pl.frakA 0 ^ (-(1 / 2 : ℝ)) + 3.8 * θ⁻¹ * T.pl.frakA 1 ^ (-(1 / 6 : ℝ))) := by
            ring
      _ ≤ T.pl.epsJ Cε 1 * T.pl.frakA 1 * 13.04 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h56 hε0) hbr hbr0 (by positivity)
      _ ≤ 182.4 / 0.318 * (1e-6 / 6400) * 13.04 :=
          mul_le_mul_of_nonneg_right
            (hεF.trans (mul_le_mul_of_nonneg_right hcθ (by norm_num))) (by norm_num)
      _ ≤ 1e-3 * 0.95 * 0.318 := by norm_num
      _ ≤ 1e-3 * Real.exp (-0.05) * θ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hθlo (by norm_num) (by positivity)
  · obtain ⟨_, hamp32⟩ := growing_H2strict_ring_s_for_3_aux_birth32 (hD := hD)
    have hερ : T.pl.epsJ Cε k * T.pl.rho k ≤ 3.84e-14 := by
      have hS' : T.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn (k - 1 + 1) := by
        rw [Nat.sub_add_cancel hk]; exact ⟨hSR, hPDE⟩
      have hN1 : Tower.NthrAbs (T.pl.P (k - 1 + 1)).β (Cε (T.pl.P (k - 1 + 1)).β) ≤
          T.pl.N (k - 1 + 1) := by
        rw [Nat.sub_add_cancel hk]; exact hN'
      have hsched : (T.pl.P (k - 1 + 1)).steer = T.pl.steerSched (k - 1 + 1) := by
        rw [Nat.sub_add_cancel hk]; exact (hSR.sched k hk le_rfl).1
      have hamp' : T.pl.growth (k - 1 + 1) (T.pl.t (k - 1 + 1)) * (T.pl.P (k - 1 + 1)).thetaSeed ≤
          32 * (T.pl.P (k - 1 + 1)).thetaPark := by
        rw [Nat.sub_add_cancel hk]; exact hamp32
      have h := growing_H2strict_ring_s_asm_2_aux_lcbRho (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn
          Cε T (k - 1) (by omega) hS' hN1 hamp' hsched hκ
      rwa [Nat.sub_add_cancel hk] at h
    have hF : 0 < T.pl.frakA k := hfrakApos k le_rfl
    have hF' : 0 < T.pl.frakA (k - 1) := hfrakApos (k - 1) (by omega)
    have hρ : 0 < T.pl.rho k := lt_of_lt_of_le (by norm_num) (hSR.S7_rho k hk le_rfl)
    set r : ℝ := T.pl.rho k ^ (1 / 2 : ℝ) with hr
    have hr0 : 0 < r := Real.rpow_pos_of_pos hρ _
    have hrne : r ≠ 0 := hr0.ne'
    have hr2 : r ^ 2 = T.pl.rho k := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
    have hrinv : T.pl.rho k ^ (-(1 / 2 : ℝ)) = r⁻¹ := by rw [hr, Real.rpow_neg hρ.le]
    have hρF : T.pl.rho k = T.pl.frakA k / T.pl.frakA (k - 1) := by
      unfold Tower.TowerData.rho Tower.TowerData.frakA
      rw [mul_div_mul_left _ _ hκ.ne']
    have hrF : T.pl.frakA k ^ (1 / 2 : ℝ) * T.pl.frakA (k - 1) ^ (-(1 / 2 : ℝ)) = r := by
      rw [hr, hρF, Real.div_rpow hF.le hF'.le, Real.rpow_neg hF'.le, ← div_eq_mul_inv]
    have hF13 : T.pl.frakA k ^ (1 / 2 : ℝ) * T.pl.frakA k ^ (-(1 / 6 : ℝ)) =
        T.pl.frakA k ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hF]; norm_num
    have hF0 : T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.frakA k ^ (-(1 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add hF]; norm_num
    have hF3ne : T.pl.frakA k ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hF _).ne'
    have hσ : T.pl.sigmaFlat k = T.pl.frakA k ^ (1 / 2 : ℝ) := by
      unfold Tower.TowerData.sigmaFlat Tower.TowerData.frakA; rw [Real.sqrt_eq_rpow]
    have hθ : T.pl.steerSched (k + 1) = 55.2 * T.pl.frakA k ^ (1 / 3 : ℝ) * r⁻¹ := by
      unfold Tower.TowerData.steerSched Tower.Schedule.steerR
      rw [ite_eq_right (by omega), Nat.add_sub_cancel, hrinv]
    have hψS : T.pl.psi0Sched (k + 1) = 55.2 * r⁻¹ := by
      unfold Tower.TowerData.psi0Sched; rw [hθ, Nat.add_sub_cancel]
      calc 55.2 * T.pl.frakA k ^ (1 / 3 : ℝ) * r⁻¹ * T.pl.frakA k ^ (-(1 / 3 : ℝ))
          = 55.2 * r⁻¹ * (T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.frakA k ^ (-(1 / 3 : ℝ))) := by ring
        _ = 55.2 * r⁻¹ := by rw [hF0, mul_one]
    have hθinv : (55.2 * T.pl.frakA k ^ (1 / 3 : ℝ) * r⁻¹)⁻¹ * T.pl.frakA k ^
        (1 / 3 : ℝ) = r / 55.2 := by
      field_simp
    have hLHS : T.pl.epsJ Cε k * T.pl.sigmaFlat k * T.pl.varsigma k =
        T.pl.epsJ Cε k * r * (1.09 + 3.8 / 55.2) := by
      unfold Tower.TowerData.varsigma
      rw [hσ, hθ]
      calc T.pl.epsJ Cε k * T.pl.frakA k ^ (1 / 2 : ℝ) *
            (1.09 * T.pl.frakA (k - 1) ^ (-(1 / 2 : ℝ)) +
              3.8 * (55.2 * T.pl.frakA k ^ (1 / 3 : ℝ) * r⁻¹)⁻¹ * T.pl.frakA k ^ (-(1 / 6 : ℝ)))
          = T.pl.epsJ Cε k * (1.09 *
            (T.pl.frakA k ^ (1 / 2 : ℝ) * T.pl.frakA (k - 1) ^ (-(1 / 2 : ℝ))) +
              3.8 * ((55.2 * T.pl.frakA k ^ (1 / 3 : ℝ) * r⁻¹)⁻¹ *
                (T.pl.frakA k ^ (1 / 2 : ℝ) * T.pl.frakA k ^ (-(1 / 6 : ℝ))))) := by
            ring
        _ = T.pl.epsJ Cε k * (1.09 * r + 3.8 * (r / 55.2)) := by rw [hrF, hF13, hθinv]
        _ = T.pl.epsJ Cε k * r * (1.09 + 3.8 / 55.2) := by ring
    rw [hLHS, hψS, show 1e-3 * (Real.exp (-0.05) * (55.2 * r⁻¹)) =
        1e-3 * Real.exp (-0.05) * 55.2 / r by
      rw [div_eq_mul_inv]; ring, le_div_iff₀ hr0]
    have e3 : T.pl.epsJ Cε k * r * (1.09 + 3.8 / 55.2) * r =
        T.pl.epsJ Cε k * T.pl.rho k * (1.09 + 3.8 / 55.2) := by
      rw [← hr2]; ring
    rw [e3]
    have h1 : T.pl.epsJ Cε k * T.pl.rho k * (1.09 + 3.8 / 55.2) ≤ 3.84e-14 * (1.09 + 3.8 / 55.2) :=
      mul_le_mul_of_nonneg_right hερ (by norm_num)
    nlinarith [hexp, h1]

/-- The parent jet error over the step is small against the child angle:
`epsJRing Cε k · sigmaFlat k · (w - t k) ≤ 10⁻³ psi0 (k + 1)`. -/
theorem growing_H2strict_ring_s_for_3_aux_lin
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrevNext ∧
      aPrevNext ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hera : t₁ - T.pl.t k ≤ T.pl.varsigma k) (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁) :
    T'.epsJRing Cε k * T'.pl.sigmaFlat k * (w - T.pl.t k) ≤ 1e-3 * T'.pl.psi0 (k + 1) := by
  obtain ⟨hκ, hk, -, -, -, -, -, -, -, hlay, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hσeq : T'.pl.sigmaFlat k = T.pl.sigmaFlat k := (hlay k le_rfl).2.2.2.1
  have hepsJ : T'.epsJRing Cε k = T.pl.epsJ Cε k := by
    rw [K0i_epsJRing_succ T' Cε k hk]
    unfold Tower.TowerData.epsJ Tower.TowerData.gaugeJ Tower.TowerData.N
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), (hrun.1.pl.params k le_rfl).1]
  have hbud := growing_H2strict_ring_s_for_3_aux_leverCrossBudget (hD := hD)
  have hε0 : 0 ≤ T.pl.epsJ Cε k := (hD.abs10.1 k le_rfl).1
  have hσ0 : 0 ≤ T.pl.sigmaFlat k := by unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_nonneg _
  have hψpin : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * aPrevNext ^ (-(1 / 3 : ℝ)) := by
    change (T'.pl.P (k + 1)).psi0 = _
    unfold LayerParams.psi0
    rw [hrun.2.2.1, hrun.2.2.2.2.2.2.2.1]
  have hAf : 0 < T.pl.Aflat k := hD.state.1.Aflat_pos k le_rfl
  have hF : 0 < T.pl.frakA k := by unfold Tower.TowerData.frakA; exact mul_pos hκ hAf
  have ha0 : 0 < aPrevNext := lt_of_lt_of_le (by positivity) hpa.1
  have hθk : 0 ≤ T.pl.steerSched (k + 1) := by
    have hA : ∀ m, m ≤ k → 0 < T.pl.Aflat m := hD.state.1.Aflat_pos
    unfold Tower.TowerData.steerSched Tower.Schedule.steerR
    split_ifs with h
    · positivity
    · have h1 :
          0 <
          T.pl.frakA
          (k + 1 - 1) := by
            unfold Tower.TowerData.frakA; simp only [add_tsub_cancel_right]; exact mul_pos
                hκ (hA k le_rfl)
      have h2 : 0 < T.pl.rho (k + 1 - 1) := by
        unfold Tower.TowerData.rho; simp only [add_tsub_cancel_right]; exact div_pos (hA k le_rfl)
            (hA (k - 1) (Nat.sub_le k 1))
      exact (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos h1 _))
          (Real.rpow_pos_of_pos h2 _)).le
  have hS : T.pl.psi0Sched (k + 1) = T.pl.steerSched (k + 1) * T.pl.frakA k ^ (-(1 / 3 : ℝ)) := by
    rfl
  have hlo : Real.exp (-0.041) * T.pl.frakA k ^ (-(1 / 3 : ℝ)) ≤ aPrevNext ^ (-(1 / 3 : ℝ)) := by
    have e1 : κc * (Real.exp 0.123 * T.pl.Aflat k) = Real.exp 0.123 * T.pl.frakA k := by
      unfold Tower.TowerData.frakA; ring
    have h1 : aPrevNext ≤ Real.exp 0.123 * T.pl.frakA k := by rw [← e1]; exact hpa.2
    have h2 : (Real.exp 0.123 * T.pl.frakA k) ^ (-(1 / 3 : ℝ)) ≤ aPrevNext ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ha0 h1 (by norm_num)
    have h3 : (Real.exp 0.123 * T.pl.frakA k) ^ (-(1 / 3 : ℝ)) =
        Real.exp (-0.041) * T.pl.frakA k ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow (Real.exp_pos _).le hF.le, ← Real.exp_mul]; norm_num
    rw [← h3]; exact h2
  have hpinψ : Real.exp (-0.05) * T.pl.psi0Sched (k + 1) ≤ T'.pl.psi0 (k + 1) := by
    rw [hS, hψpin]
    have he : Real.exp (-0.05) ≤ Real.exp (-0.041) := Real.exp_le_exp.2 (by norm_num)
    have hF3 : 0 ≤ T.pl.frakA k ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hF.le _
    calc Real.exp (-0.05) * (T.pl.steerSched (k + 1) * T.pl.frakA k ^ (-(1 / 3 : ℝ)))
        = T.pl.steerSched (k + 1) * (Real.exp (-0.05) * T.pl.frakA k ^ (-(1 / 3 : ℝ))) := by ring
      _ ≤ T.pl.steerSched (k + 1) * (Real.exp (-0.041) * T.pl.frakA k ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hF3) hθk
      _ ≤ T.pl.steerSched (k + 1) * aPrevNext ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hlo hθk
  have hdur : w - T.pl.t k ≤ T.pl.varsigma k := by linarith [hw.2]
  have hεσ0 : 0 ≤ T.pl.epsJ Cε k * T.pl.sigmaFlat k := mul_nonneg hε0 hσ0
  rw [hepsJ, hσeq]
  calc T.pl.epsJ Cε k * T.pl.sigmaFlat k * (w - T.pl.t k)
      ≤ T.pl.epsJ Cε k * T.pl.sigmaFlat k * T.pl.varsigma k := mul_le_mul_of_nonneg_left hdur hεσ0
    _ ≤ 1e-3 * (Real.exp (-0.05) * T.pl.psi0Sched (k + 1)) := hbud
    _ ≤ 1e-3 * T'.pl.psi0 (k + 1) := mul_le_mul_of_nonneg_left hpinψ (by norm_num)

end Chain
end Tower
end EulerBlowup.Ring
