/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.ScheduleSizes

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanKit
import CAS.CEGA
import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanOrderZero.Bounds

/-!
# The Riccati equation of the child tilt

After the manoeuvre start the child tilt `psi0 ⟨ξ_{k+1}, ξ_k⟩ / ⟨ξ_{k+1}^⊥, ξ_k⟩` solves a Riccati
equation whose coefficients are read off the backgrounds (`fan_step_slow_aux_riccati`), from the
transport of both wave vectors (`fan_step_slow_aux_raw_childC`) and the equations of the child's
coordinates in the parent's frame (`fan_step_slow_aux_pq_ode`). `fan_step_slow_aux_ricW` turns
weighted bounds on the coefficients of a Riccati equation `x' = f + g x + h x^2` into weighted
bounds on `x`, and `fan_step_slow_aux_coef` bounds the coefficients of the parent's equation in the
slow time. The `fan_step_slow_aux_alg_...` lemmas write `realLam` and `realEps2` in the parent's
frame.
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

/-- The orthonormal frame `u`, `u^⊥` of a unit vector. -/
theorem fan_step_slow_aux_frame (u : R2) (hu : ‖u‖ = 1) :
    inner ℝ u (perp u) = 0 ∧ inner ℝ (perp u) (perp u) = 1 ∧ inner ℝ u u = 1 ∧
    inner ℝ (perp u) u = 0 := by
  refine ⟨frame2D_facts_aux_inner_self_perp u, ?_, ?_, frame2D_facts_aux_inner_perp_self u⟩
  · rw [real_inner_self_eq_norm_sq, frame2D_facts_aux_norm_perp, hu, one_pow]
  · rw [real_inner_self_eq_norm_sq, hu, one_pow]

/-- The unit shear along `c u` maps `u` to `u^⊥` and kills `u^⊥`. -/
theorem fan_step_slow_aux_shear_frame (u : R2) (hu : ‖u‖ = 1) (c : ℝ) (hc : c ≠ 0) :
    Layer.shearCLM (c • u) u = perp u ∧ Layer.shearCLM (c • u) (perp u) = 0 := by
  have h : ∀ w, Layer.shearCLM (c • u) w = inner ℝ u w • perp u := by
    intro w
    unfold Layer.shearCLM
    rw [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_left,
      frame2D_facts_aux_perp_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
        smul_smul, smul_smul]
    congr 1
    field_simp
  obtain ⟨h1, -, h3, -⟩ := fan_step_slow_aux_frame u hu
  refine ⟨?_, ?_⟩
  · rw [h, h3, one_smul]
  · rw [h, h1, zero_smul]

/-- The cancellation in the rate of the child's tilt coordinates: the stirrer and the parent's own
shear drop out, leaving the error and older strain terms. -/
theorem fan_step_slow_aux_cancel (u ξ : R2) (hu : ‖u‖ = 1) (c : ℝ) (hc : c ≠ 0)
    (A B Bs E : R2 →L[ℝ] R2) (dψ Ω p q ψ₀ τd : ℝ) (hψ : ψ₀ ≠ 0)
    (hA : A = dψ • Jop + (Bs + (Ω • Layer.shearCLM (c • u) + E))) (hB : B = dψ • Jop + Bs)
    (hξ : ξ = (p / ψ₀) • u + q • perp u) (hτ : τd = -inner ℝ u (B (perp u))) :
    ψ₀ * (-inner ℝ ξ (A u) + τd * q) =
      -p * (inner ℝ u (Bs u) + inner ℝ u (E u)) -
        ψ₀ * q * (inner ℝ (perp u) (Bs u) + Ω + inner ℝ (perp u) (E u) + inner ℝ u (Bs (perp u))) ∧
    -inner ℝ ξ (A (perp u)) - τd * p / ψ₀ =
      -(p / ψ₀) * inner ℝ u (E (perp u)) -
        q * (inner ℝ (perp u) (Bs (perp u)) + inner ℝ (perp u) (E (perp u))) := by
  obtain ⟨f1, f2, f3, f4⟩ := fan_step_slow_aux_frame u hu
  obtain ⟨s1, s2⟩ := fan_step_slow_aux_shear_frame u hu c hc
  have hJ1 : inner ℝ u (Jop u) = 0 := by
    rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]; exact f1
  have hJ2 : inner ℝ (perp u) (Jop u) = 1 := by
    rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]; exact f2
  have hJ3 : inner ℝ u (Jop (perp u)) = -1 := by
    rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux,
        perp_perp, inner_neg_right, f3]
  have hJ4 : inner ℝ (perp u) (Jop (perp u)) = 0 := by
    rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux, perp_perp,
        inner_neg_right, f4, neg_zero]
  have eA : ∀ v w : R2, inner ℝ v (A w) = dψ * inner ℝ v (Jop w) + inner ℝ v (Bs w) +
      Ω * inner ℝ v (Layer.shearCLM (c • u) w) +
      inner ℝ v (E w) := by
    intro v w
    rw [hA]
    simp only [add_apply, smul_apply, inner_add_right, real_inner_smul_right]
    ring
  have eB : ∀ v w : R2, inner ℝ v (B w) = dψ * inner ℝ v (Jop w) + inner ℝ v (Bs w) := by
    intro v w
    rw [hB]
    simp only [add_apply, smul_apply, inner_add_right, real_inner_smul_right]
  have eξ : ∀ w : R2, inner ℝ ξ w = (p / ψ₀) * inner ℝ u w + q * inner ℝ (perp u) w := by
    intro w; rw [hξ, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  constructor
  · rw [eξ, eA, eA, hτ, eB, hJ1, hJ2, hJ3, s1, f1, f2]
    field_simp
    ring
  · rw [eξ, eA, eA, hτ, eB, hJ3, hJ4, s2, inner_zero_right, inner_zero_right]
    field_simp
    ring

/-- The derivative of `⟨ξ, w⟩` for a covector transported by `-Aᵀ`. -/
private theorem fan_step_slow_aux_comp_deriv {ξ : ℝ → R2} {A : R2 →L[ℝ] R2} {u : ℝ}
    (hξ : HasDerivAt ξ (-(ContinuousLinearMap.adjoint A (ξ u))) u) (w : R2) :
    HasDerivAt (fun t ↦ inner ℝ (ξ t) w) (-inner ℝ (ξ u) (A w)) u := by
  have h := hξ.inner ℝ (hasDerivAt_const u w)
  simp only [inner_zero_right, zero_add] at h
  refine h.congr_deriv ?_
  rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]

/-- The derivative of the child's coordinate along the parent's unit wave vector. -/
theorem fan_step_slow_aux_pq_deriv {ξ : ℝ → R2} {τ : ℝ → ℝ} {A : R2 →L[ℝ] R2} {u τd : ℝ} (ψ₀ : ℝ)
    (hξ : HasDerivAt ξ (-(ContinuousLinearMap.adjoint A (ξ u))) u) (hτ : HasDerivAt τ τd u) :
    HasDerivAt (fun t ↦ ψ₀ * (-Real.sin (τ t) * inner ℝ (ξ t) (e 0) +
      Real.cos (τ t) * inner ℝ (ξ t) (e 1)))
      (ψ₀ * (Real.sin (τ u) * inner ℝ (ξ u) (A (e 0)) - Real.cos (τ u) * inner ℝ (ξ u) (A (e 1))) +
        ψ₀ * τd * (-Real.cos (τ u) * inner ℝ (ξ u) (e 0) -
          Real.sin (τ u) * inner ℝ (ξ u) (e 1))) u ∧
    HasDerivAt (fun t ↦ -Real.cos (τ t) * inner ℝ (ξ t) (e 0) -
      Real.sin (τ t) * inner ℝ (ξ t) (e 1))
      ((Real.cos (τ u) * inner ℝ (ξ u) (A (e 0)) + Real.sin (τ u) * inner ℝ (ξ u) (A (e 1))) -
        τd * (-Real.sin (τ u) * inner ℝ (ξ u) (e 0) + Real.cos (τ u) * inner ℝ (ξ u) (e 1))) u := by
  have h0 := fan_step_slow_aux_comp_deriv hξ (e 0)
  have h1 := fan_step_slow_aux_comp_deriv hξ (e 1)
  have hs : HasDerivAt (fun t ↦ Real.sin (τ t)) (Real.cos (τ u) * τd) u := hτ.sin
  have hc : HasDerivAt (fun t ↦ Real.cos (τ t)) (-Real.sin (τ u) * τd) u := hτ.cos
  constructor
  · have h := ((((hs.mul h0).neg).add (hc.mul h1)).const_mul ψ₀)
    have hfun :
        (fun t ↦ ψ₀ * (-Real.sin (τ t) * inner ℝ (ξ t) (e 0) +
          Real.cos (τ t) * inner ℝ (ξ t) (e 1))) =
        fun t ↦ ψ₀ * (-(Real.sin (τ t) * inner ℝ (ξ t) (e 0)) +
          Real.cos (τ t) * inner ℝ (ξ t) (e 1)) := by
      norm_num
    rw [hfun]
    refine h.congr_deriv ?_
    ring
  · have h := ((hc.mul h0).neg).sub (hs.mul h1)
    have hfun : (fun t ↦ -Real.cos (τ t) * inner ℝ (ξ t) (e 0) -
        Real.sin (τ t) * inner ℝ (ξ t) (e 1)) =
        fun t ↦ -(Real.cos (τ t) * inner ℝ (ξ t) (e 0)) - Real.sin (τ t) * inner ℝ (ξ t) (e 1) := by
      norm_num
    rw [hfun]
    refine h.congr_deriv ?_
    ring

/-- Pairings with the frame `(-sin τ, cos τ)` and its perpendicular in coordinates. -/
theorem fan_step_slow_aux_pq_frame (ξ : R2) (τ : ℝ) :
    inner ℝ ξ ((-Real.sin τ) • e 0 + Real.cos τ • e 1) = -Real.sin τ * inner ℝ ξ (e 0) +
      Real.cos τ * inner ℝ ξ (e 1) ∧
    inner ℝ ξ (perp ((-Real.sin τ) • e 0 + Real.cos τ • e 1)) = -Real.cos τ * inner ℝ ξ (e 0) -
      Real.sin τ * inner ℝ ξ (e 1) ∧
    perp ((-Real.sin τ) • e 0 + Real.cos τ • e 1) = (-Real.cos τ) • e 0 + (-Real.sin τ) • e 1 := by
  have hperp : perp ((-Real.sin τ) • e 0 + Real.cos τ • e 1) = (-Real.cos τ) • e 0 +
      (-Real.sin τ) • e 1 := by
    ext j; fin_cases j <;> simp [perp, e]
  refine ⟨?_, ?_, hperp⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  · rw [hperp, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring

/-- Bounds on every shorter interval `[0, S']` pass to `[0, S]` for a smooth function. -/
theorem fan_step_slow_aux_endpt {f : ℝ → ℝ} {S B : ℝ} {i : ℕ} (hS : 0 < S)
    (hf : ContDiffOn ℝ ∞ f (Icc 0 S))
    (hB : ∀ S', 0 < S' → S' < S → ∀ x ∈ Icc 0 S', |iteratedDerivWithin i f (Icc 0 S') x| ≤ B) :
    ∀ x ∈ Icc 0 S, |iteratedDerivWithin i f (Icc 0 S) x| ≤ B := by
  set g : ℝ → ℝ := fun y ↦ iteratedDerivWithin i f (Icc 0 S) y with hg
  have hgc : ContinuousOn g (Icc 0 S) :=
    hf.continuousOn_iteratedDerivWithin (by norm_cast; exact le_top) (uniqueDiffOn_Icc hS)
  have hint : ∀ x ∈ Ico 0 S, |g x| ≤ B := by
    intro x hx
    set S' := (x + S) / 2 with hS'
    have hxS' : x < S' := by rw [hS']; linarith [hx.2]
    have hS'S : S' < S := by rw [hS']; linarith [hx.2]
    have hS'0 : 0 < S' := by linarith [hx.1]
    have h := hB S' hS'0 hS'S x ⟨hx.1, hxS'.le⟩
    have hsub : Icc 0 S' ⊆ Icc 0 S := Icc_subset_Icc le_rfl hS'S.le
    have heq : iteratedDerivWithin i f (Icc 0 S') x = g x := by
      simp only [hg, iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hS'0) (uniqueDiffOn_Icc hS)
          (hf.of_le (by norm_cast; exact le_top))
        ⟨hx.1, hxS'.le⟩]
    rw [heq] at h; exact h
  intro x hx
  rcases eq_or_lt_of_le hx.2 with heq | hlt
  · rw [heq]
    have hcw : ContinuousWithinAt g (Ico 0 S) S :=
      (hgc S ⟨hS.le, le_rfl⟩).mono (fun y hy ↦ ⟨hy.1, hy.2.le⟩)
    have hmem : S ∈ closure (Ico 0 S) := by rw [closure_Ico hS.ne]; exact ⟨hS.le, le_rfl⟩
    have : (nhdsWithin S (Ico 0 S)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have hlim : Filter.Tendsto (fun y ↦ |g y|) (nhdsWithin S (Ico 0 S)) (nhds |g S|) :=
      (continuous_abs.tendsto _).comp hcw.tendsto
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun y hy ↦ hint y hy)
  · exact hint x ⟨hx.1, hlt⟩

/-- Bounds `C varpi^n` on derivatives in real time become bounds `C` in slow time. -/
theorem fan_step_slow_aux_toSlow (ϖ m b C : ℝ) (hϖ : 0 < ϖ) (hmb : m < b)
    (n : ℕ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f (Icc 0 (ϖ * (b - m))))
    (hF : ∀ t ∈ Icc m b, |iteratedDerivWithin n (fun t' ↦ f (ϖ * (t' - m)))
      (Icc m b) t| ≤ C * ϖ ^ n) :
    ∀ s ∈ Icc 0 (ϖ * (b - m)), |iteratedDerivWithin n f (Icc 0 (ϖ * (b - m))) s| ≤ C := by
  intro s hs
  set t := m + s / ϖ with ht
  have hts : ϖ * (t - m) = s := by rw [ht]; field_simp; ring
  have htI : t ∈ Icc m b := by
    constructor
    · rw [ht]; linarith [div_nonneg hs.1 hϖ.le]
    · rw [ht]
      have : s / ϖ ≤ b - m := by rw [div_le_iff₀ hϖ]; linarith [hs.2]
      linarith
  have h := lever_excursion_rows_aux_affine ϖ m b (ϖ * (b - m)) hϖ hmb rfl n f hf t htI
  have hb := hF t htI
  rw [h, hts, abs_mul, abs_of_pos (pow_pos hϖ n)] at hb
  have hpow : 0 < ϖ ^ n := pow_pos hϖ n
  calc |iteratedDerivWithin n f (Icc 0 (ϖ * (b - m))) s|
      = ϖ ^ n * |iteratedDerivWithin n f (Icc 0 (ϖ * (b - m))) s| / ϖ ^ n := by field_simp
    _ ≤ C * ϖ ^ n / ϖ ^ n := div_le_div_of_nonneg_right hb hpow.le
    _ = C := by field_simp

/-- The child tilt as `psi0 ⟨ξ_{k+1}, ξ_k⟩ / ⟨ξ_{k+1}^⊥, ξ_k⟩`. -/
theorem fan_step_slow_aux_raw_childC_eq {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (k : ℕ) (t : ℝ) :
    T.childC k t = T.psi0 (k + 1) *
      (inner ℝ (T.xiN (k + 1) t) (T.xiN k t) / inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t)) := by
  unfold TowerData.childC
  rw [inner_smul_right, inner_smul_right]
  by_cases hw : T.xiN k t = 0
  · simp [hw]
  · rw [mul_div_assoc, mul_div_mul_left _ _ (inv_ne_zero (norm_ne_zero_iff.2 hw))]

/-- The derivative of the child tilt from the transport of both wave vectors. -/
private theorem fan_step_slow_aux_raw_childC {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (k : ℕ) (t : ℝ)
    (hξ : HasDerivAt (T.xiN (k + 1))
      (-(ContinuousLinearMap.adjoint (T.Dlt (k + 1) t) (T.xiN (k + 1) t))) t)
    (hη : HasDerivAt (T.xiN k) (-(ContinuousLinearMap.adjoint (T.Dlt k t) (T.xiN k t))) t)
    (hden : inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) ≠ 0) :
    HasDerivAt (T.childC k) (T.psi0 (k + 1) *
      ((((-(inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (T.xiN k t)))) -
        inner ℝ (T.Dlt k t (T.xiN (k + 1) t)) (T.xiN k t)) *
          inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) -
        inner ℝ (T.xiN (k + 1) t) (T.xiN k t) *
          (inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (perp (T.xiN k t))) -
            inner ℝ (T.Dlt k t (perp (T.xiN (k + 1) t))) (T.xiN k t))) /
        inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) ^ 2)) t := by
  have hfun : T.childC k = fun t' ↦ T.psi0 (k + 1) *
      (inner ℝ (T.xiN (k + 1) t') (T.xiN k t') / inner ℝ (perp (T.xiN (k + 1) t')) (T.xiN k t')) :=
    funext fun t' ↦ fan_step_slow_aux_raw_childC_eq T k t'
  rw [hfun]
  exact (Tower.reduced_dressed_prefix_aux_sweep_c hξ hη hden).const_mul (T.psi0 (k + 1))

/-- The child tilt has derivative `psi0 realRaw` at every slow time. -/
theorem fan_step_slow_aux_raw_realRaw {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (k : ℕ) (s : ℝ)
    (hξ : HasDerivAt (T.xiN (k + 1))
      (-(ContinuousLinearMap.adjoint (T.Dlt (k + 1) (T.ofSlow k s)) (T.xiN (k + 1) (T.ofSlow k s))))
        (T.ofSlow k s))
    (hη : HasDerivAt (T.xiN k)
      (-(ContinuousLinearMap.adjoint (T.Dlt k (T.ofSlow k s)) (T.xiN k (T.ofSlow k s))))
      (T.ofSlow k s))
    (hden : inner ℝ (perp (T.xiN (k + 1) (T.ofSlow k s))) (T.xiN k (T.ofSlow k s)) ≠ 0) :
    HasDerivAt (T.childC k) (T.psi0 (k + 1) * T.realRaw k s) (T.ofSlow k s) :=
  fan_step_slow_aux_raw_childC T k (T.ofSlow k s) hξ hη hden

/-- `‖w‖⁻¹ w = unitVec w`. -/
theorem fan_step_slow_aux_alg_unit (w : R2) : (‖w‖)⁻¹ • w = unitVec w := by
  rw [unitVec, one_div]

/-- `khat = -⟨ξ_{k+1}, ξ̂_k^⊥⟩`. -/
theorem fan_step_slow_aux_alg_khat {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ) (t : ℝ) :
    T.khat k t = -inner ℝ (T.xiN (k + 1) t) (perp (unitVec (T.xiN k t))) := by
  unfold TowerData.khat
  rw [fan_step_slow_aux_alg_unit, inner_perp_left]

/-- The child tilt in terms of the coordinates of the child's wave vector in the parent's frame. -/
theorem fan_step_slow_aux_alg_childC {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ) (t : ℝ) :
    T.childC k t = -(T.psi0 (k + 1) * inner ℝ (T.xiN (k + 1) t) (unitVec (T.xiN k t))) /
      inner ℝ (T.xiN (k + 1) t) (perp (unitVec (T.xiN k t))) := by
  unfold TowerData.childC
  rw [fan_step_slow_aux_alg_unit, inner_perp_left, div_neg, neg_div]

/-- `realLam` in terms of the child's background gradient in the parent's frame. -/
theorem fan_step_slow_aux_alg_lam {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ) (s : ℝ) :
    T.realLam k s =
      -(inner ℝ (unitVec (T.xiN k (T.ofSlow k s)))
        (T.Dlt (k + 1) (T.ofSlow k s) (unitVec (T.xiN k (T.ofSlow k s)))) -
      inner ℝ (perp (unitVec (T.xiN k (T.ofSlow k s))))
        (T.Dlt (k + 1) (T.ofSlow k s) (perp (unitVec (T.xiN k (T.ofSlow k s)))))) / T.varpiS k := by
  unfold TowerData.realLam
  set w := T.xiN k (T.ofSlow k s)
  set A := T.Dlt (k + 1) (T.ofSlow k s)
  set B := T.Dlt k (T.ofSlow k s)
  have hnum : (inner ℝ w ((A - B) w) - inner ℝ (perp w) ((A - B) (perp w))) +
      (inner ℝ w (B w) - inner ℝ (perp w) (B (perp w))) =
      inner ℝ w (A w) - inner ℝ (perp w) (A (perp w)) := by
    simp only [sub_apply, inner_sub_right]; ring
  rw [hnum]
  by_cases h0 : w = 0
  · simp [h0, unitVec, perp, e]
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have hu : unitVec w = (‖w‖)⁻¹ • w := by rw [unitVec, one_div]
    rw [hu, Tower.frame2D_facts_aux_perp_smul, map_smul, map_smul, real_inner_smul_left,
        real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]
    field_simp

/-- `realEps2` in terms of the coordinates in the parent's frame. -/
private theorem fan_step_slow_aux_alg_eps2 {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (k : ℕ) (s : ℝ)
    (hw : T.xiN k (T.ofSlow k s) ≠ 0)
    (hq : inner ℝ (T.xiN (k + 1) (T.ofSlow k s)) (perp (unitVec (T.xiN k (T.ofSlow k s)))) ≠ 0)
    (hA4 : T.Aflat4 (k + 1) ≠ 0) (hlam : T.levelScale k ≠ 0) (hϖ : T.varpiS k ≠ 0) :
    T.realEps2 k s =
      -Real.sqrt (κ * T.Aflat4 (k + 1)) *
          ((T.psi0 (k + 1) * inner ℝ (T.xiN (k + 1) (T.ofSlow k s))
            (unitVec (T.xiN k (T.ofSlow k s)))) *
              inner ℝ (perp (unitVec (T.xiN k (T.ofSlow k s)))) (T.Glt (k + 1) (T.ofSlow k s)) -
            T.psi0 (k + 1) * inner ℝ (T.xiN (k + 1) (T.ofSlow k s))
              (perp (unitVec (T.xiN k (T.ofSlow k s)))) *
              inner ℝ (unitVec (T.xiN k (T.ofSlow k s))) (T.Glt (k + 1) (T.ofSlow k s))) /
          (T.Aflat4 (k + 1) * T.levelScale k * T.varpiS k *
            inner ℝ (T.xiN (k + 1) (T.ofSlow k s)) (perp (unitVec (T.xiN k (T.ofSlow k s)))) ^
              2) - 1 := by
  unfold TowerData.realEps2
  rw [fan_step_slow_aux_alg_childC]
  set v := T.xiN (k + 1) (T.ofSlow k s)
  set u := unitVec (T.xiN k (T.ofSlow k s)) with hu
  set G := T.Glt (k + 1) (T.ofSlow k s)
  set ψ₀ := T.psi0 (k + 1)
  obtain ⟨-, hun, huu, hpp, hup, hpu, -⟩ := Tower.reduced_dressed_prefix_aux_eps23_frame _ hw
  rw [← hu] at hun huu hpp hup hpu
  have hexp : v = inner ℝ u v • u + inner ℝ (perp u) v • perp u :=
    Tower.frame2D_facts_aux_expand u v hun
  have hq' : inner ℝ (perp u) v = inner ℝ v (perp u) := real_inner_comm _ _
  have hp' : inner ℝ u v = inner ℝ v u := real_inner_comm _ _
  have hperpv : perp v = inner ℝ v u • perp u - inner ℝ v (perp u) • u := by
    conv_lhs => rw [hexp]
    rw [Tower.frame2D_facts_aux_perp_add, Tower.frame2D_facts_aux_perp_smul,
        Tower.frame2D_facts_aux_perp_smul,
      perp_perp, hq', hp', smul_neg, sub_eq_add_neg]
  have hpG : inner ℝ (perp v) G = inner ℝ v u * inner ℝ (perp u) G - inner ℝ v (perp u) *
      inner ℝ u G := by
    rw [hperpv, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have hnorm : ‖v‖ ^ 2 = inner ℝ v u ^ 2 + inner ℝ v (perp u) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hexp]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, huu, hpp, hup, hpu]
    rw [hq', hp']
    ring
  have hv0 : ‖v‖ ^ 2 ≠ 0 := by
    rw [hnorm]; intro h0
    have : inner ℝ v (perp u) ^ 2 = 0 := by
      nlinarith [sq_nonneg (inner ℝ v u), sq_nonneg (inner ℝ v (perp u))]
    exact hq (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  rw [hpG, hnorm]
  rw [hnorm] at hv0
  unfold feedDen
  field_simp
  ring

/-- Weighted bounds on the Riccati right side `f + g x + h x^2`. -/
theorem fan_step_slow_aux_ricW_step {K H F : ℝ} {W : ℕ → ℝ} {x f g h : ℝ → ℝ}
    {a b : ℝ} (hab : a < b)
    (hW : Kit.Weight.SubMult K W)
    (hxC : ContDiffOn ℝ ∞ x (Icc a b)) (hfC : ContDiffOn ℝ ∞ f (Icc a b))
    (hgC : ContDiffOn ℝ ∞ g (Icc a b))
    (hhC : ContDiffOn ℝ ∞ h (Icc a b)) (m : ℕ)
    (hf : Kit.Weight.Bdd H (fun m ↦ W (m + 1)) m f (Icc a b))
    (hg : Kit.Weight.Bdd H (fun m ↦ W (m + 1)) m g (Icc a b))
    (hh : Kit.Weight.Bdd H (fun m ↦ W (m + 1)) m h (Icc a b))
    (hxm : Kit.Weight.Bdd F W m x (Icc a b)) :
    Kit.Weight.Bdd (H + (2 ^ m * K * F * H + 2 ^ m * K * (2 ^ m * K * F * F) * H))
      (fun m ↦ W (m + 1)) m
      (fun t ↦ f t + g t * x t + h t * x t ^ 2) (Icc a b) := by
  have htop : ((m : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast; exact le_top
  have p1 := Kit.Weight.Bdd.mul_shift hab hW (hxC.of_le htop) (hgC.of_le htop) hxm hg
  have p2 := Kit.Weight.Bdd.mul hab hW (hxC.of_le htop) (hxC.of_le htop) hxm hxm
  have p3 := Kit.Weight.Bdd.mul_shift hab hW ((hxC.mul hxC).of_le htop) (hhC.of_le htop) p2 hh
  have s1 := Kit.Weight.Bdd.add hab ((hxC.mul hgC).of_le htop)
      (((hxC.mul hxC).mul hhC).of_le htop) p1 p3
  have s2 := Kit.Weight.Bdd.add hab (hfC.of_le htop)
      (((hxC.mul hgC).add ((hxC.mul hxC).mul hhC)).of_le htop) hf s1
  intro i hi t ht
  have hst := s2 i hi t ht
  have hfun : (fun t ↦ f t + (x t * g t + x t * x t * h t)) = fun t ↦
      f t + g t * x t + h t * x t ^ 2 := by
    grind
  rw [hfun] at hst
  exact hst

/-- Weighted bounds for a Riccati equation: if `x' = f + g x + h x^2` with weighted bounds on the
coefficients of order `n`, then `x` has weighted bounds of order `n + 1`. -/
theorem fan_step_slow_aux_ricW (K H X : ℝ) (hX : 0 ≤ X) (n : ℕ) :
    ∃ R : ℝ, X ≤ R ∧ ∀ (W : ℕ → ℝ), Kit.Weight.SubMult K W → 1 ≤ W 0 → ∀ (a b : ℝ), a < b →
    ∀ (x f g h : ℝ → ℝ),
      ContDiffOn ℝ ∞ x (Icc a b) → ContDiffOn ℝ ∞ f (Icc a b) → ContDiffOn ℝ ∞ g (Icc a b) →
      ContDiffOn ℝ ∞ h (Icc a b) →
      (∀ t ∈ Icc a b, HasDerivWithinAt x (f t + g t * x t + h t * x t ^ 2) (Icc a b) t) →
      (∀ t ∈ Icc a b, |x t| ≤ X) →
      Kit.Weight.Bdd H (fun m ↦ W (m + 1)) n f (Icc a b) →
      Kit.Weight.Bdd H (fun m ↦ W (m + 1)) n g (Icc a b) →
      Kit.Weight.Bdd H (fun m ↦ W (m + 1)) n h (Icc a b) →
      Kit.Weight.Bdd R W (n + 1) x (Icc a b) := by
  induction n with
  | zero =>
    refine ⟨max X (H + (2 ^ 0 * K * X * H + 2 ^ 0 * K * (2 ^ 0 * K * X * X) * H)),
        le_max_left _ _, ?_⟩
    intro W hW hW0 a b hab x f g h hxC hfC hgC hhC hx hx0 hf hg hh
    have hx0' : Kit.Weight.Bdd X W 0 x (Icc a b) := by
      intro m hm t ht; have : m = 0 := by omega
      subst this; simpa using (hx0 t ht).trans (le_mul_of_one_le_right hX hW0)
    have r := fan_step_slow_aux_ricW_step hab hW hxC hfC hgC hhC 0 hf hg hh hx0'
    exact Kit.Weight.Bdd.of_deriv hab hx
      (fun i hi t ht ↦ (r i hi t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hW.pos _).le))
      (fun t ht ↦ ((hx0 t ht).trans (le_mul_of_one_le_right hX hW0)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hW.pos 0).le))
  | succ n ih =>
    obtain ⟨Rn, hXR, hRn⟩ := ih
    refine ⟨max Rn (H + (2 ^ (n + 1) * K * Rn * H +
        2 ^ (n + 1) * K * (2 ^ (n + 1) * K * Rn * Rn) * H)),
      hXR.trans (le_max_left _ _), ?_⟩
    intro W hW hW0 a b hab x f g h hxC hfC hgC hhC hx hx0 hf hg hh
    have hxn := hRn W hW hW0 a b hab x f g h hxC hfC hgC hhC hx hx0 (fun m hm t ht ↦
        hf m (by omega) t ht)
      (fun m hm t ht ↦ hg m (by omega) t ht) (fun m hm t ht ↦ hh m (by omega) t ht)
    have r := fan_step_slow_aux_ricW_step hab hW hxC hfC hgC hhC (n + 1) hf hg hh hxn
    exact Kit.Weight.Bdd.of_deriv hab hx
      (fun i hi t ht ↦ (r i hi t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hW.pos _).le))
      (fun t ht ↦ ((hx0 t ht).trans ((le_mul_of_one_le_right hX hW0).trans
        (mul_le_mul_of_nonneg_right hXR (hW.pos 0).le))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hW.pos 0).le))

/-- Weighted bounds pass to the negative. -/
theorem fan_step_slow_aux_bdd_neg {F : ℝ} {W : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ} {s : Set ℝ}
    (h : Kit.Weight.Bdd F W n f s) : Kit.Weight.Bdd F W n (fun x ↦ -f x) s := by
  intro m hm x hx
  rw [iteratedDerivWithin_fun_neg, abs_neg]
  exact h m hm x hx

/-- Weighted bounds on a bilinear reading `⟨a e_0 + b e_1, E (c e_0 + d e_1)⟩`. -/
private theorem fan_step_slow_aux_bilin {K cS e₀ : ℝ} {W : ℕ → ℝ} {n : ℕ} {a b c d : ℝ → ℝ}
    {E : ℝ → (R2 →L[ℝ] R2)} {a' b' : ℝ}
    (hab : a' < b') (hW : Kit.Weight.SubMult K W)
    (haC : ContDiffOn ℝ ∞ a (Icc a' b')) (hbC : ContDiffOn ℝ ∞ b (Icc a' b'))
    (hcC : ContDiffOn ℝ ∞ c (Icc a' b'))
    (hdC : ContDiffOn ℝ ∞ d (Icc a' b'))
    (hEC : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i) (E s (e j))) (Icc a' b'))
    (ha : Kit.Weight.Bdd cS W n a (Icc a' b')) (hb : Kit.Weight.Bdd cS W n b (Icc a' b'))
    (hc : Kit.Weight.Bdd cS W n c (Icc a' b')) (hd : Kit.Weight.Bdd cS W n d (Icc a' b'))
    (hE : ∀ i j : Fin 2, Kit.Weight.Bdd e₀ W n (fun s ↦ inner ℝ (e i) (E s (e j))) (Icc a' b')) :
    Kit.Weight.Bdd (4 * 4 ^ n * K ^ 2 * cS ^ 2 * e₀) W n
      (fun s ↦ inner ℝ (a s • e 0 + b s • e 1) (E s (c s • e 0 + d s • e 1))) (Icc a' b') := by
  have htop : ((n : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast; exact le_top
  have hexp : (fun s ↦ inner ℝ (a s • e 0 + b s • e 1) (E s (c s • e 0 + d s • e 1))) = fun s ↦
      a s * c s * inner ℝ (e 0) (E s (e 0)) + a s * d s * inner ℝ (e 0) (E s (e 1)) +
        (b s * c s * inner ℝ (e 1) (E s (e 0)) + b s * d s * inner ℝ (e 1) (E s (e 1))) := by
    funext s
    rw [map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    ring
  rw [hexp]
  have hterm : ∀ (u v : ℝ → ℝ) (i j : Fin 2), ContDiffOn ℝ ∞ u (Icc a' b') →
      ContDiffOn ℝ ∞ v (Icc a' b') →
      Kit.Weight.Bdd cS W n u (Icc a' b') → Kit.Weight.Bdd cS W n v (Icc a' b') →
      Kit.Weight.Bdd (4 ^ n * K ^ 2 * cS ^ 2 * e₀) W n (fun s ↦
        u s * v s * inner ℝ (e i) (E s (e j))) (Icc a' b') := by
    intro u v i j huC hvC hu hv
    have p1 := Kit.Weight.Bdd.mul hab hW (huC.of_le htop) (hvC.of_le htop) hu hv
    have p2 := Kit.Weight.Bdd.mul hab hW ((huC.mul hvC).of_le htop)
        ((hEC i j).of_le htop) p1 (hE i j)
    intro m hm x hx
    refine (p2 m hm x hx).trans (le_of_eq ?_)
    rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
    ring
  have t1 := hterm a c 0 0 haC hcC ha hc
  have t2 := hterm a d 0 1 haC hdC ha hd
  have t3 := hterm b c 1 0 hbC hcC hb hc
  have t4 := hterm b d 1 1 hbC hdC hb hd
  have hC3 : ∀ (u v : ℝ → ℝ) (i j : Fin 2), ContDiffOn ℝ ∞ u (Icc a' b') →
      ContDiffOn ℝ ∞ v (Icc a' b') →
      ContDiffOn ℝ n (fun s ↦ u s * v s * inner ℝ (e i) (E s (e j))) (Icc a' b') :=
    fun u v i j huC hvC ↦ ((huC.mul hvC).mul (hEC i j)).of_le htop
  have s1 := Kit.Weight.Bdd.add hab (hC3 a c 0 0 haC hcC) (hC3 a d 0 1 haC hdC) t1 t2
  have s2 := Kit.Weight.Bdd.add hab (hC3 b c 1 0 hbC hcC) (hC3 b d 1 1 hbC hdC) t3 t4
  have s3 := Kit.Weight.Bdd.add hab ((hC3 a c 0 0 haC hcC).add (hC3 a d 0 1 haC hdC))
    ((hC3 b c 1 0 hbC hcC).add (hC3 b d 1 1 hbC hdC)) s1 s2
  intro m hm x hx
  refine (s3 m hm x hx).trans (le_of_eq ?_)
  ring

/-- Weighted bounds on a matrix read in the frame of the tilt `τ`. -/
theorem fan_step_slow_aux_frameE {K P e₀ : ℝ} {W : ℕ → ℝ} {n : ℕ} {τ : ℝ → ℝ}
    {E : ℝ → (R2 →L[ℝ] R2)} {a' b' : ℝ}
    (hab : a' < b') (hW : Kit.Weight.SubMult K W) (hW0 : 1 ≤ W 0) (hP : 0 ≤ P)
    (hτC : ContDiffOn ℝ ∞ τ (Icc a' b'))
    (hEC : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i) (E s (e j))) (Icc a' b'))
    (hτ : Kit.Weight.Bdd P W n τ (Icc a' b'))
    (hE : ∀ i j : Fin 2, Kit.Weight.Bdd e₀ W n (fun s ↦ inner ℝ (e i) (E s (e j))) (Icc a' b')) :
    Kit.Weight.Bdd (4 * 4 ^ n * K ^ 2 *
      ((P + 1) ^ 2 * (2 ^ n * K * (P ^ 2 + 1) + 1) ^ n) ^ 2 * e₀) W n
      (fun s ↦ inner ℝ ((-Real.sin (τ s)) • e 0 + Real.cos (τ s) • e 1)
        (E s ((-Real.sin (τ s)) • e 0 + Real.cos (τ s) • e 1)))
      (Icc a' b') ∧
    Kit.Weight.Bdd (4 * 4 ^ n * K ^ 2 *
      ((P + 1) ^ 2 * (2 ^ n * K * (P ^ 2 + 1) + 1) ^ n) ^ 2 * e₀) W n
      (fun s ↦ inner ℝ ((-Real.sin (τ s)) • e 0 + Real.cos (τ s) • e 1)
        (E s ((-Real.cos (τ s)) • e 0 + (-Real.sin (τ s)) • e 1)))
      (Icc a' b') ∧
    Kit.Weight.Bdd (4 * 4 ^ n * K ^ 2 *
      ((P + 1) ^ 2 * (2 ^ n * K * (P ^ 2 + 1) + 1) ^ n) ^ 2 * e₀) W n
      (fun s ↦ inner ℝ ((-Real.cos (τ s)) • e 0 + (-Real.sin (τ s)) • e 1)
        (E s ((-Real.sin (τ s)) • e 0 + Real.cos (τ s) • e 1)))
      (Icc a' b') ∧
    Kit.Weight.Bdd (4 * 4 ^ n * K ^ 2 *
      ((P + 1) ^ 2 * (2 ^ n * K * (P ^ 2 + 1) + 1) ^ n) ^ 2 * e₀) W n
      (fun s ↦ inner ℝ ((-Real.cos (τ s)) • e 0 + (-Real.sin (τ s)) • e 1)
        (E s ((-Real.cos (τ s)) • e 0 + (-Real.sin (τ s)) • e 1)))
      (Icc a' b') := by
  obtain ⟨hs, hc⟩ := fan_kit_aux_sincos hab hW hW0 hτC hP n hτ
  have hK := hW.K_pos
  have hbase : (1 : ℝ) ≤ (2 ^ n * K * (P ^ 2 + 1) + 1) ^ n :=
    one_le_pow₀
      (by nlinarith [mul_nonneg (mul_nonneg (pow_pos two_pos n).le hK.le)
           (by positivity : (0 : ℝ) ≤ P ^ 2 + 1)])
  have hcP0 : 0 ≤ (P + 1) * (2 ^ n * K * (P ^ 2 + 1) + 1) ^ n := by positivity
  have hle1 : P * ((P + 1) * (2 ^ n * K * (P ^ 2 + 1) + 1) ^ n) ≤
      (P + 1) ^ 2 * (2 ^ n * K * (P ^ 2 + 1) + 1) ^ n := by
    linarith
  have hle2 : (P + 1) * (2 ^ n * K * (P ^ 2 + 1) + 1) ^ n ≤
      (P + 1) ^ 2 * (2 ^ n * K * (P ^ 2 + 1) + 1) ^ n := by
    nlinarith
  have hsin : Kit.Weight.Bdd ((P + 1) ^ 2 * (2 ^ n * K * (P ^ 2 + 1) + 1) ^ n) W n
      (fun s ↦ Real.sin (τ s)) (Icc a' b') :=
    fun m hm x hx ↦ (hs m hm x hx).trans (mul_le_mul_of_nonneg_right hle1 (hW.pos m).le)
  have hcos : Kit.Weight.Bdd ((P + 1) ^ 2 * (2 ^ n * K * (P ^ 2 + 1) + 1) ^ n) W n
      (fun s ↦ Real.cos (τ s)) (Icc a' b') :=
    fun m hm x hx ↦ (hc m hm x hx).trans (mul_le_mul_of_nonneg_right hle2 (hW.pos m).le)
  have hnsin := fan_step_slow_aux_bdd_neg hsin
  have hncos := fan_step_slow_aux_bdd_neg hcos
  have hsC : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (τ s)) (Icc a' b') :=
    Real.contDiff_sin.comp_contDiffOn hτC
  have hcC : ContDiffOn ℝ ∞ (fun s ↦ Real.cos (τ s)) (Icc a' b') :=
    Real.contDiff_cos.comp_contDiffOn hτC
  exact ⟨fan_step_slow_aux_bilin hab hW hsC.neg hcC hsC.neg hcC hEC hnsin hcos hnsin hcos hE,
    fan_step_slow_aux_bilin hab hW hsC.neg hcC hcC.neg hsC.neg hEC hnsin hcos hncos hnsin hE,
    fan_step_slow_aux_bilin hab hW hcC.neg hsC.neg hsC.neg hcC hEC hncos hnsin hnsin hcos hE,
    fan_step_slow_aux_bilin hab hW hcC.neg hsC.neg hcC.neg hsC.neg hEC hncos hnsin hncos hnsin hE⟩

/-- The older rates sum to at most twice the last one. -/
theorem fan_step_slow_aux_sigma_sum (T : TowerData κ Pr) (hκ : 0 < κ) (hA0 : 0 ≤ T.Aflat 0)
    (hrec : ∀ m, 1 ≤ m → T.Aflat m = T.rho m * T.Aflat (m - 1))
    (hrho : ∀ m, 1 ≤ m → (1e10 : ℝ) ≤ T.rho m) :
    ∀ l, 1 ≤ l → ∑ l' ∈ Finset.range l, T.sigmaFlat l' ≤ 2 * T.sigmaFlat (l - 1) := by
  have hApos : ∀ m, 0 ≤ T.Aflat m := by
    intro m
    induction m with
    | zero => exact hA0
    | succ m ih =>
        rw [hrec (m + 1) (by omega),
          show m + 1 - 1 = m by omega]; exact mul_nonneg (by linarith [hrho (m + 1) (by omega)]) ih
  have hσpos : ∀ m, 0 ≤ T.sigmaFlat m := fun m ↦ Real.sqrt_nonneg _
  have hstep : ∀ l, 1 ≤ l → T.sigmaFlat (l - 1) ≤ T.sigmaFlat l / 1e5 := by
    intro l hl
    unfold TowerData.sigmaFlat
    rw [le_div_iff₀ (by norm_num), show (1e5 : ℝ) = Real.sqrt (1e10) by
      rw [show (1e10 : ℝ) = 1e5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          ← Real.sqrt_mul (mul_nonneg hκ.le (hApos _))]
    apply Real.sqrt_le_sqrt
    rw [hrec l hl]
    nlinarith [hrho l hl, hApos (l - 1), mul_nonneg hκ.le (hApos (l - 1))]
  intro l hl
  induction l with
  | zero => omega
  | succ l ih =>
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; simp; linarith [hσpos 0]
    · rw [Finset.sum_range_succ, show l + 1 - 1 = l by omega]
      have h1 := ih hpos
      have h2 := hstep l hpos
      have := hσpos l
      linarith

/-- Weighted bounds pass to a function equal on the interval. -/
theorem fan_step_slow_aux_bdd_congr {F : ℝ} {W : ℕ → ℝ} {n : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : Kit.Weight.Bdd F W n f (Icc a b)) (hfg : ∀ x ∈ Icc a b, f x = g x) :
      Kit.Weight.Bdd F W n g (Icc a b) := by
  intro m hm x hx
  rw [← iteratedDerivWithin_congr (fun y hy ↦ hfg y hy) hx]
  exact h m hm x hx

/-- A weighted bound `F ≤ c varpi` turns into a bound `c` with shifted weights. -/
private theorem fan_step_slow_aux_rate {F c ϖ : ℝ} {W : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ} {s : Set ℝ}
    (hF : Kit.Weight.Bdd F W n f s)
    (hc : 0 ≤ c) (hFc : F ≤ c * ϖ) (hpos : ∀ i, 0 < W i) (hshift : ∀ i, ϖ * W i ≤ W (i + 1)) :
    Kit.Weight.Bdd c (fun i ↦ W (i + 1)) n f s := by
  have h1 : Kit.Weight.Bdd (c * ϖ) W n f s := fun m hm x hx ↦
    (hF m hm x hx).trans (mul_le_mul_of_nonneg_right hFc (hpos m).le)
  exact fan_kit_aux_toRate h1 hc (fun i _ ↦ hshift i)

/-- `fan_step_slow_aux_coef` for a general shear `Om` and an extra term `Mk1 - Mk` in the error,
with `Mk` also added
  to the background sums. -/
theorem fan_step_slow_aux_coef_perturbed (T : TowerData κ Pr) (k : ℕ) (Om : ℝ → ℝ)
    (Mk Mk1 : ℝ → (R2 →L[ℝ] R2)) {a' b' : ℝ} (hab : a' < b') (n : ℕ)
    {M CM Cσ cR cA BR BA : ℝ} (hM1 : 1 ≤ M) (hCM : 0 ≤ CM) (hCσ : 0 ≤ Cσ)
    (hcR : 0 ≤ cR) (hcA : 0 ≤ cA)
    (hBR0 : 0 ≤ BR) (hBA0 : 0 ≤ BA)
    (hψ : 0 < T.psi0 (k + 1)) (hψ1 : T.psi0 (k + 1) ≤ 1) (hϖ : 0 < T.varpiS k)
    (hW : Kit.Weight.SubMult M (fun i ↦ T.Ufan k k i)) (hW0 : 1 ≤ T.Ufan k k 0)
    (hUmono : ∀ i, T.Ufan (k - 1) k i ≤ CM * T.Ufan k k i)
    (hshift : ∀ i, T.varpiS k * T.Ufan k k i ≤ T.Ufan k k (i + 1))
    (hBR : BR ≤ cR * T.varpiS k) (hBA : T.psi0 (k + 1) * BA ≤ cA * T.varpiS k)
    (hσψ : T.sigmaFlat k * T.psi0 (k + 1) ≤ Cσ * T.varpiS k)
    (hne : ∀ y ∈ Icc a' b', T.xiN k y ≠ 0)
    (hτC : ContDiffOn ℝ ∞ (T.tauTilt k) (Icc a' b')) (hΩC : ContDiffOn ℝ ∞ (Om) (Icc a' b'))
    (hDC : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc a' b'))
    (hEC : ContDiffOn ℝ ∞ (fun s ↦
      Reg.siteD T k s - Om s • Layer.shearCLM (T.xi k s) + (Mk1 s - Mk s)) (Icc a' b'))
    (hMkC : ContDiffOn ℝ ∞ Mk (Icc a' b'))
    (hbuu : Kit.Weight.Bdd BR (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ (∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (unitVec (T.xiN k s))) +
        inner ℝ (unitVec (T.xiN k s)) ((Mk s) (unitVec (T.xiN k s))))) (Icc a' b'))
    (hbup : Kit.Weight.Bdd BR (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ (∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))) +
        inner ℝ (unitVec (T.xiN k s)) ((Mk s) (perp (unitVec (T.xiN k s)))))) (Icc a' b'))
    (hbpp : Kit.Weight.Bdd BR (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ (∑ l' ∈ Finset.range k,
        inner ℝ (perp (unitVec (T.xiN k s))) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))) +
        inner ℝ (perp (unitVec (T.xiN k s))) ((Mk s) (perp (unitVec (T.xiN k s))))))
      (Icc a' b'))
    (hbpu : Kit.Weight.Bdd BA (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ (∑ l' ∈ Finset.range k,
        inner ℝ (perp (unitVec (T.xiN k s))) ((Reg.siteD T l' s) (unitVec (T.xiN k s))) +
        inner ℝ (perp (unitVec (T.xiN k s))) ((Mk s) (unitVec (T.xiN k s))))) (Icc a' b'))
    (hΩ : Kit.Weight.Bdd (M * T.sigmaFlat k) (fun i ↦ T.Ufan k k i) n (Om) (Icc a' b'))
    (hτ : Kit.Weight.Bdd (M * T.psi0 (k + 1)) (fun i ↦ T.Ufan k k i) n (T.tauTilt k) (Icc a' b'))
    (hE : ∀ i j : Fin 2, Kit.Weight.Bdd (M * T.psi0 (k + 1) * T.varpiS k) (fun i ↦ T.Ufan k k i) n
      (fun s ↦
        inner ℝ (e i) ((Reg.siteD T k s - Om s • Layer.shearCLM (T.xi k s) + (Mk1 s - Mk s)) (e j)))
        (Icc a' b')) :
    let û : ℝ → R2 := fun t ↦ unitVec (T.xiN k t)
    let E : ℝ → (R2 →L[ℝ] R2) := fun t ↦
      Reg.siteD T k t - Om t • Layer.shearCLM (T.xi k t) + (Mk1 t - Mk t)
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
    let β : ℝ → ℝ := fun t ↦ bPU t + Om t + inner ℝ (perp (û t)) (E t (û t)) + bUP t
    let γ : ℝ → ℝ := fun t ↦ inner ℝ (û t) (E t (perp (û t)))
    let δ : ℝ → ℝ := fun t ↦ bPP t + inner ℝ (perp (û t)) (E t (perp (û t)))
    let cF : ℝ := 4 * 4 ^ n * M ^ 2 * ((M + 1) ^ 2 * (2 ^ n * M * (M ^ 2 + 1) + 1) ^ n) ^ 2
    let H : ℝ := (cA + 2 * cR) * CM + M * Cσ + 3 * cF * M
    (ContDiffOn ℝ ∞ (fun t ↦ T.psi0 (k + 1) * β t) (Icc a' b') ∧
      ContDiffOn ℝ ∞ (fun t ↦ -(α t - δ t)) (Icc a' b') ∧
      ContDiffOn ℝ ∞ (fun t ↦ -(γ t / T.psi0 (k + 1))) (Icc a' b') ∧ ContDiffOn ℝ ∞ γ (Icc a' b') ∧
      ContDiffOn ℝ ∞ δ (Icc a' b')) ∧
    Kit.Weight.Bdd H (fun i ↦ T.Ufan k k (i + 1)) n (fun t ↦ T.psi0 (k + 1) * β t) (Icc a' b') ∧
    Kit.Weight.Bdd H (fun i ↦ T.Ufan k k (i + 1)) n (fun t ↦ -(α t - δ t)) (Icc a' b') ∧
    Kit.Weight.Bdd H (fun i ↦ T.Ufan k k (i + 1)) n (fun t ↦ -(γ t / T.psi0 (k + 1))) (Icc a' b') ∧
    Kit.Weight.Bdd H (fun i ↦ T.Ufan k k (i + 1)) n (fun t ↦ γ t / T.psi0 (k + 1)) (Icc a' b') ∧
    Kit.Weight.Bdd H (fun i ↦ T.Ufan k k (i + 1)) n δ (Icc a' b') := by
  intro û E bUU bUP bPP bPU α β γ δ cF H
  have hM0 : 0 ≤ M := by linarith
  have htop : ((n : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by norm_cast; exact le_top
  have hpos : ∀ i, 0 < T.Ufan k k i := hW.pos
  have hframe : ∀ s ∈ Icc a' b', û s = (-Real.sin (T.tauTilt k s)) • e 0 +
      Real.cos (T.tauTilt k s) • e 1 := fun s hs ↦
    (fan_frame T k k s (hne s hs) (hne s hs) 0).1
  have huC : ContDiffOn ℝ ∞ û (Icc a' b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦
        ((-Real.sin (T.tauTilt k s)) • e 0 + Real.cos (T.tauTilt k s) • e 1 : R2)) (Icc a' b') :=
      (((Real.contDiff_sin.comp_contDiffOn hτC).neg.smul contDiffOn_const).add
        ((Real.contDiff_cos.comp_contDiffOn hτC).smul contDiffOn_const))
    exact h.congr hframe
  have hpC : ContDiffOn ℝ ∞ (fun s ↦ perp (û s)) (Icc a' b') := by
    have h : ContDiffOn ℝ ∞ (fun s ↦ Jop (û s)) (Icc a' b') := Jop.contDiff.comp_contDiffOn huC
    exact h.congr fun s _ ↦ (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _).symm
  have hentC : ∀ (v w : ℝ → R2), ContDiffOn ℝ ∞ v (Icc a' b') → ContDiffOn ℝ ∞ w (Icc a' b') →
      ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (v s) (E s (w s))) (Icc a' b') :=
    fun v w hv hw ↦ hv.inner ℝ (hEC.clm_apply hw)
  have hsumC : ∀ (v w : ℝ → R2), ContDiffOn ℝ ∞ v (Icc a' b') → ContDiffOn ℝ ∞ w (Icc a' b') →
      ContDiffOn ℝ ∞ (fun s ↦ (∑ l' ∈ Finset.range k, inner ℝ (v s) ((Reg.siteD T l' s) (w s)) +
        inner ℝ (v s) ((Mk s) (w s)))) (Icc a' b') := by
    intro v w hv hw
    refine (ContDiffOn.sum fun l' hl' ↦ ?_).add (hv.inner ℝ (hMkC.clm_apply hw))
    have hl'k : l' ≤ k := by have := Finset.mem_range.1 hl'; omega
    exact hv.inner ℝ ((hDC l' hl'k).clm_apply hw)
  have hbUUC : ContDiffOn ℝ ∞ bUU (Icc a' b') := hsumC _ _ huC huC
  have hbUPC : ContDiffOn ℝ ∞ bUP (Icc a' b') := hsumC _ _ huC hpC
  have hbPPC : ContDiffOn ℝ ∞ bPP (Icc a' b') := hsumC _ _ hpC hpC
  have hbPUC : ContDiffOn ℝ ∞ bPU (Icc a' b') := hsumC _ _ hpC huC
  have hEuu := hentC _ _ huC huC
  have hEup := hentC _ _ huC hpC
  have hEpu := hentC _ _ hpC huC
  have hEpp := hentC _ _ hpC hpC
  have hαC : ContDiffOn ℝ ∞ α (Icc a' b') := hbUUC.add hEuu
  have hβC : ContDiffOn ℝ ∞ β (Icc a' b') := ((hbPUC.add hΩC).add hEpu).add hbUPC
  have hγC : ContDiffOn ℝ ∞ γ (Icc a' b') := hEup
  have hδC : ContDiffOn ℝ ∞ δ (Icc a' b') := hbPPC.add hEpp
  refine ⟨⟨contDiffOn_const.mul hβC, (hαC.sub hδC).neg, (hγC.div_const _).neg, hγC, hδC⟩, ?_⟩
  set ψ₀ := T.psi0 (k + 1)
  set ϖ := T.varpiS k
  have hlabC : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ inner ℝ (e i) (E s (e j))) (Icc a' b') :=
    fun i j ↦ contDiffOn_const.inner ℝ (hEC.clm_apply contDiffOn_const)
  have hτM : Kit.Weight.Bdd M (fun i ↦ T.Ufan k k i) n (T.tauTilt k) (Icc a' b') := fun m hm x hx ↦
    (hτ m hm x hx).trans (mul_le_mul_of_nonneg_right (by nlinarith) (hpos m).le)
  obtain ⟨fUU, fUP, fPU, fPP⟩ := fan_step_slow_aux_frameE hab hW hW0 hM0 hτC hlabC hτM hE
  have tUU : Kit.Weight.Bdd (cF * (M * ψ₀ * ϖ)) (fun i ↦ T.Ufan k k i) n (fun t ↦
      inner ℝ (û t) (E t (û t))) (Icc a' b') :=
    fan_step_slow_aux_bdd_congr fUU fun x hx ↦ by simp only [hframe x hx]
  have tUP : Kit.Weight.Bdd (cF * (M * ψ₀ * ϖ)) (fun i ↦ T.Ufan k k i) n (fun t ↦
      inner ℝ (û t) (E t (perp (û t)))) (Icc a' b') :=
    fan_step_slow_aux_bdd_congr fUP fun x hx ↦ by
      simp only [hframe x hx, (fan_step_slow_aux_pq_frame 0 (T.tauTilt k x)).2.2]
  have tPU : Kit.Weight.Bdd (cF * (M * ψ₀ * ϖ)) (fun i ↦ T.Ufan k k i) n (fun t ↦
      inner ℝ (perp (û t)) (E t (û t))) (Icc a' b') :=
    fan_step_slow_aux_bdd_congr fPU fun x hx ↦ by
      simp only [hframe x hx, (fan_step_slow_aux_pq_frame 0 (T.tauTilt k x)).2.2]
  have tPP : Kit.Weight.Bdd (cF * (M * ψ₀ * ϖ)) (fun i ↦ T.Ufan k k i) n (fun t ↦
      inner ℝ (perp (û t)) (E t (perp (û t))))
      (Icc a' b') :=
    fan_step_slow_aux_bdd_congr fPP fun x hx ↦ by
      simp only [hframe x hx, (fan_step_slow_aux_pq_frame 0 (T.tauTilt k x)).2.2]
  have hcF0 : 0 ≤ cF := by positivity
  have wUU : Kit.Weight.Bdd (CM * BR) (fun i ↦ T.Ufan k k i) n bUU (Icc a' b') :=
    Kit.Weight.Bdd.weight_le_mul hbuu hBR0 fun m _ ↦ hUmono m
  have wUP : Kit.Weight.Bdd (CM * BR) (fun i ↦ T.Ufan k k i) n bUP (Icc a' b') :=
    Kit.Weight.Bdd.weight_le_mul hbup hBR0 fun m _ ↦ hUmono m
  have wPP : Kit.Weight.Bdd (CM * BR) (fun i ↦ T.Ufan k k i) n bPP (Icc a' b') :=
    Kit.Weight.Bdd.weight_le_mul hbpp hBR0 fun m _ ↦ hUmono m
  have wPU : Kit.Weight.Bdd (CM * BA) (fun i ↦ T.Ufan k k i) n bPU (Icc a' b') :=
    Kit.Weight.Bdd.weight_le_mul hbpu hBA0 fun m _ ↦ hUmono m
  have hCB : CM * BR ≤ cR * CM * ϖ := by nlinarith [mul_le_mul_of_nonneg_left hBR hCM]
  have rUU : Kit.Weight.Bdd (cR * CM) (fun i ↦ T.Ufan k k (i + 1)) n bUU (Icc a' b') :=
    fan_step_slow_aux_rate wUU (mul_nonneg hcR hCM) hCB hpos hshift
  have rPP : Kit.Weight.Bdd (cR * CM) (fun i ↦ T.Ufan k k (i + 1)) n bPP (Icc a' b') :=
    fan_step_slow_aux_rate wPP (mul_nonneg hcR hCM) hCB hpos hshift
  have hEsz : cF * (M * ψ₀ * ϖ) ≤ cF * M * ϖ := by
    have : M * ψ₀ ≤ M := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hϖ.le, hcF0,
        mul_nonneg hcF0 (mul_nonneg (mul_nonneg hM0 hψ.le) hϖ.le)]
  have rEUU : Kit.Weight.Bdd (cF * M) (fun i ↦ T.Ufan k k (i + 1)) n (fun t ↦
      inner ℝ (û t) (E t (û t))) (Icc a' b') :=
    fan_step_slow_aux_rate tUU (mul_nonneg hcF0 hM0) hEsz hpos hshift
  have rEPP : Kit.Weight.Bdd (cF * M) (fun i ↦ T.Ufan k k (i + 1)) n (fun t ↦
      inner ℝ (perp (û t)) (E t (perp (û t)))) (Icc a' b') :=
    fan_step_slow_aux_rate tPP (mul_nonneg hcF0 hM0) hEsz hpos hshift
  have hψβ1 : Kit.Weight.Bdd (|ψ₀| * (CM * BA)) (fun i ↦ T.Ufan k k i) n
      (fun t ↦ ψ₀ * bPU t) (Icc a' b') :=
    Kit.Weight.Bdd.const_mul hab ψ₀ (hbPUC.of_le htop) wPU
  have hψβ2 : Kit.Weight.Bdd (|ψ₀| * (M * T.sigmaFlat k)) (fun i ↦ T.Ufan k k i) n
      (fun t ↦ ψ₀ * Om t) (Icc a' b') :=
    Kit.Weight.Bdd.const_mul hab ψ₀ (hΩC.of_le htop) hΩ
  have hψβ3 : Kit.Weight.Bdd (|ψ₀| * (cF * (M * ψ₀ * ϖ))) (fun i ↦ T.Ufan k k i) n (fun t ↦
      ψ₀ * inner ℝ (perp (û t)) (E t (û t)))
      (Icc a' b') := Kit.Weight.Bdd.const_mul hab ψ₀ (hEpu.of_le htop) tPU
  have hψβ4 : Kit.Weight.Bdd (|ψ₀| * (CM * BR)) (fun i ↦ T.Ufan k k i) n
      (fun t ↦ ψ₀ * bUP t) (Icc a' b') :=
    Kit.Weight.Bdd.const_mul hab ψ₀ (hbUPC.of_le htop) wUP
  have haψ : |ψ₀| = ψ₀ := abs_of_pos hψ
  have rβ1 : Kit.Weight.Bdd (cA * CM) (fun i ↦ T.Ufan k k (i + 1)) n
      (fun t ↦ ψ₀ * bPU t) (Icc a' b') :=
    fan_step_slow_aux_rate hψβ1 (mul_nonneg hcA hCM) (by
      rw [haψ, show ψ₀ * (CM * BA) = CM * (ψ₀ * BA) by ring]
      nlinarith [mul_le_mul_of_nonneg_left hBA hCM]) hpos hshift
  have rβ2 : Kit.Weight.Bdd (M * Cσ) (fun i ↦ T.Ufan k k (i + 1)) n
      (fun t ↦ ψ₀ * Om t) (Icc a' b') :=
    fan_step_slow_aux_rate hψβ2 (mul_nonneg hM0 hCσ) (by
      rw [haψ, show ψ₀ * (M * T.sigmaFlat k) = M * (T.sigmaFlat k * ψ₀) by ring]
      nlinarith [mul_le_mul_of_nonneg_left hσψ hM0]) hpos hshift
  have rβ3 : Kit.Weight.Bdd (cF * M) (fun i ↦ T.Ufan k k (i + 1)) n (fun t ↦
      ψ₀ * inner ℝ (perp (û t)) (E t (û t))) (Icc a' b') :=
    fan_step_slow_aux_rate hψβ3 (mul_nonneg hcF0 hM0) (by
      rw [haψ]
      have h1 : ψ₀ * (cF * (M * ψ₀ * ϖ)) ≤ 1 * (cF * M * ϖ) :=
        mul_le_mul hψ1 hEsz (mul_nonneg hcF0 (mul_nonneg (mul_nonneg hM0 hψ.le) hϖ.le)) zero_le_one
      linarith) hpos hshift
  have rβ4 : Kit.Weight.Bdd (cR * CM) (fun i ↦ T.Ufan k k (i + 1)) n
      (fun t ↦ ψ₀ * bUP t) (Icc a' b') :=
    fan_step_slow_aux_rate hψβ4 (mul_nonneg hcR hCM) (by
      rw [haψ]
      have h1 : ψ₀ * (CM * BR) ≤ 1 * (cR * CM * ϖ) :=
        mul_le_mul hψ1 hCB (mul_nonneg hCM hBR0) zero_le_one
      linarith) hpos hshift
  have hγ' : Kit.Weight.Bdd (|ψ₀⁻¹| * (cF * (M * ψ₀ * ϖ))) (fun i ↦ T.Ufan k k i) n (fun t ↦
      ψ₀⁻¹ * inner ℝ (û t) (E t (perp (û t))))
      (Icc a' b') := Kit.Weight.Bdd.const_mul hab ψ₀⁻¹ (hEup.of_le htop) tUP
  have rγ : Kit.Weight.Bdd (cF * M) (fun i ↦ T.Ufan k k (i + 1)) n (fun t ↦
      ψ₀⁻¹ * inner ℝ (û t) (E t (perp (û t)))) (Icc a' b') :=
    fan_step_slow_aux_rate hγ' (mul_nonneg hcF0 hM0) (by
      rw [abs_of_pos (inv_pos.2 hψ), show ψ₀⁻¹ * (cF * (M * ψ₀ * ϖ)) =
          cF * M * ϖ by field_simp]) hpos hshift
  have hWs : ∀ {F G : ℝ} {f g : ℝ → ℝ}, ContDiffOn ℝ ∞ f (Icc a' b') →
      ContDiffOn ℝ ∞ g (Icc a' b') →
      Kit.Weight.Bdd F (fun i ↦ T.Ufan k k (i + 1)) n f (Icc a' b') →
      Kit.Weight.Bdd G (fun i ↦ T.Ufan k k (i + 1)) n g (Icc a' b') →
      Kit.Weight.Bdd (F + G) (fun i ↦ T.Ufan k k (i + 1)) n (fun x ↦ f x + g x) (Icc a' b') :=
    fun hf hg hF hG ↦ Kit.Weight.Bdd.add hab (hf.of_le htop) (hg.of_le htop) hF hG
  have hpos1 : ∀ i, 0 < T.Ufan k k (i + 1) := fun i ↦ hpos (i + 1)
  have hmonoH : ∀ {F : ℝ} {f : ℝ → ℝ},
      Kit.Weight.Bdd F (fun i ↦ T.Ufan k k (i + 1)) n f (Icc a' b') → F ≤ H →
      Kit.Weight.Bdd H (fun i ↦ T.Ufan k k (i + 1)) n f (Icc a' b') :=
    fun hF hle m hm x hx ↦ (hF m hm x hx).trans (mul_le_mul_of_nonneg_right hle (hpos1 m).le)
  have hH1 : cA * CM + M * Cσ + cF * M + cR * CM ≤ H := by
    change cA * CM + M * Cσ + cF * M + cR * CM ≤ (cA + 2 * cR) * CM + M * Cσ + 3 * cF * M
    nlinarith [mul_nonneg hcR hCM, mul_nonneg hcF0 hM0]
  have hH2 : cR * CM + cF * M + (cR * CM + cF * M) ≤ H := by
    change cR * CM + cF * M + (cR * CM + cF * M) ≤ (cA + 2 * cR) * CM + M * Cσ + 3 * cF * M
    nlinarith [mul_nonneg hcA hCM, mul_nonneg hcF0 hM0, mul_nonneg hM0 hCσ]
  have hH3 : cF * M ≤ H := by
    change cF * M ≤ (cA + 2 * cR) * CM + M * Cσ + 3 * cF * M
    nlinarith [mul_nonneg hcA hCM, mul_nonneg hcR hCM, mul_nonneg hcF0 hM0, mul_nonneg hM0 hCσ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have s := hWs (((contDiffOn_const.mul hbPUC).add (contDiffOn_const.mul hΩC)).add
        (contDiffOn_const.mul hEpu))
      (contDiffOn_const.mul hbUPC)
        (hWs ((contDiffOn_const.mul hbPUC).add (contDiffOn_const.mul hΩC))
          (contDiffOn_const.mul hEpu)
      (hWs (contDiffOn_const.mul hbPUC) (contDiffOn_const.mul hΩC) rβ1 rβ2) rβ3) rβ4
    refine hmonoH (fan_step_slow_aux_bdd_congr s fun x _ ↦ ?_) hH1
    change ψ₀ * bPU x + ψ₀ * Om x + ψ₀ * inner ℝ (perp (û x)) (E x (û x)) + ψ₀ * bUP x = ψ₀ * β x
    simp only [β]; ring
  · have nUU := fan_step_slow_aux_bdd_neg rUU
    have nEUU := fan_step_slow_aux_bdd_neg rEUU
    have s := hWs (hbPPC.add hEpp) (hbUUC.neg.add hEuu.neg) (hWs hbPPC hEpp rPP rEPP)
        (hWs hbUUC.neg hEuu.neg nUU nEUU)
    refine hmonoH (fan_step_slow_aux_bdd_congr s fun x _ ↦ ?_) hH2
    change bPP x + inner ℝ (perp (û x)) (E x (perp (û x))) + (-bUU x + -inner ℝ (û x) (E x (û x))) =
        -(α x - δ x)
    simp only [α, δ]; ring
  · have s := fan_step_slow_aux_bdd_neg rγ
    refine hmonoH (fan_step_slow_aux_bdd_congr s fun x _ ↦ ?_) hH3
    show -(ψ₀⁻¹ * inner ℝ (û x) (E x (perp (û x)))) = -(γ x / ψ₀)
    simp only [γ]; rw [div_eq_inv_mul]
  · refine hmonoH (fan_step_slow_aux_bdd_congr rγ fun x _ ↦ ?_) hH3
    show ψ₀⁻¹ * inner ℝ (û x) (E x (perp (û x))) = γ x / ψ₀
    simp only [γ]; rw [div_eq_inv_mul]
  · exact hmonoH (hWs hbPPC hEpp rPP rEPP) (by linarith)

/-- Weighted bounds on the coefficients of the parent's Riccati equation in the slow time. -/
theorem fan_step_slow_aux_coef (T : TowerData κ Pr) (k : ℕ) {a' b' : ℝ}
    (hab : a' < b') (n : ℕ)
    {M CM Cσ cR cA BR BA : ℝ} (hM1 : 1 ≤ M) (hCM : 0 ≤ CM) (hCσ : 0 ≤ Cσ)
    (hcR : 0 ≤ cR) (hcA : 0 ≤ cA)
    (hBR0 : 0 ≤ BR) (hBA0 : 0 ≤ BA)
    (hψ : 0 < T.psi0 (k + 1)) (hψ1 : T.psi0 (k + 1) ≤ 1) (hϖ : 0 < T.varpiS k)
    (hW : Kit.Weight.SubMult M (fun i ↦ T.Ufan k k i)) (hW0 : 1 ≤ T.Ufan k k 0)
    (hUmono : ∀ i, T.Ufan (k - 1) k i ≤ CM * T.Ufan k k i)
    (hshift : ∀ i, T.varpiS k * T.Ufan k k i ≤ T.Ufan k k (i + 1))
    (hBR : BR ≤ cR * T.varpiS k) (hBA : T.psi0 (k + 1) * BA ≤ cA * T.varpiS k)
    (hσψ : T.sigmaFlat k * T.psi0 (k + 1) ≤ Cσ * T.varpiS k)
    (hne : ∀ y ∈ Icc a' b', T.xiN k y ≠ 0)
    (hτC : ContDiffOn ℝ ∞ (T.tauTilt k) (Icc a' b')) (hΩC : ContDiffOn ℝ ∞ (T.Omega k) (Icc a' b'))
    (hDC : ∀ l', l' ≤ k → ContDiffOn ℝ ∞ (Reg.siteD T l') (Icc a' b'))
    (hEC : ContDiffOn ℝ ∞ (fun s ↦
      Reg.siteD T k s - T.Omega k s • Layer.shearCLM (T.xi k s)) (Icc a' b'))
    (hbuu : Kit.Weight.Bdd BR (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ ∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (unitVec (T.xiN k s)))) (Icc a' b'))
    (hbup : Kit.Weight.Bdd BR (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ ∑ l' ∈ Finset.range k,
        inner ℝ (unitVec (T.xiN k s)) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))))
        (Icc a' b'))
    (hbpp : Kit.Weight.Bdd BR (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ ∑ l' ∈ Finset.range k,
        inner ℝ (perp (unitVec (T.xiN k s))) ((Reg.siteD T l' s) (perp (unitVec (T.xiN k s)))))
      (Icc a' b'))
    (hbpu : Kit.Weight.Bdd BA (fun i ↦ T.Ufan (k - 1) k i) n
      (fun s ↦ ∑ l' ∈ Finset.range k,
        inner ℝ (perp (unitVec (T.xiN k s))) ((Reg.siteD T l' s) (unitVec (T.xiN k s))))
        (Icc a' b'))
    (hΩ : Kit.Weight.Bdd (M * T.sigmaFlat k) (fun i ↦ T.Ufan k k i) n (T.Omega k) (Icc a' b'))
    (hτ : Kit.Weight.Bdd (M * T.psi0 (k + 1)) (fun i ↦ T.Ufan k k i) n (T.tauTilt k) (Icc a' b'))
    (hE : ∀ i j : Fin 2, Kit.Weight.Bdd (M * T.psi0 (k + 1) * T.varpiS k) (fun i ↦ T.Ufan k k i) n
      (fun s ↦ inner ℝ (e i) ((Reg.siteD T k s - T.Omega k s • Layer.shearCLM (T.xi k s)) (e j)))
        (Icc a' b')) :
    let û : ℝ → R2 := fun t ↦ unitVec (T.xiN k t)
    let E : ℝ → (R2 →L[ℝ] R2) := fun t ↦ Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t)
    let bUU : ℝ → ℝ := fun s ↦ ∑ l' ∈ Finset.range k, inner ℝ (û s) ((Reg.siteD T l' s) (û s))
    let bUP : ℝ → ℝ := fun s ↦ ∑ l' ∈ Finset.range k,
      inner ℝ (û s) ((Reg.siteD T l' s) (perp (û s)))
    let bPP : ℝ → ℝ := fun s ↦ ∑ l' ∈ Finset.range k,
      inner ℝ (perp (û s)) ((Reg.siteD T l' s) (perp (û s)))
    let bPU : ℝ → ℝ := fun s ↦ ∑ l' ∈ Finset.range k,
      inner ℝ (perp (û s)) ((Reg.siteD T l' s) (û s))
    let α : ℝ → ℝ := fun t ↦ bUU t + inner ℝ (û t) (E t (û t))
    let β : ℝ → ℝ := fun t ↦ bPU t + T.Omega k t + inner ℝ (perp (û t)) (E t (û t)) + bUP t
    let γ : ℝ → ℝ := fun t ↦ inner ℝ (û t) (E t (perp (û t)))
    let δ : ℝ → ℝ := fun t ↦ bPP t + inner ℝ (perp (û t)) (E t (perp (û t)))
    let cF : ℝ := 4 * 4 ^ n * M ^ 2 * ((M + 1) ^ 2 * (2 ^ n * M * (M ^ 2 + 1) + 1) ^ n) ^ 2
    let H : ℝ := (cA + 2 * cR) * CM + M * Cσ + 3 * cF * M
    (ContDiffOn ℝ ∞ (fun t ↦ T.psi0 (k + 1) * β t) (Icc a' b') ∧
      ContDiffOn ℝ ∞ (fun t ↦ -(α t - δ t)) (Icc a' b') ∧
      ContDiffOn ℝ ∞ (fun t ↦ -(γ t / T.psi0 (k + 1))) (Icc a' b') ∧ ContDiffOn ℝ ∞ γ (Icc a' b') ∧
      ContDiffOn ℝ ∞ δ (Icc a' b')) ∧
    Kit.Weight.Bdd H (fun i ↦ T.Ufan k k (i + 1)) n (fun t ↦ T.psi0 (k + 1) * β t) (Icc a' b') ∧
    Kit.Weight.Bdd H (fun i ↦ T.Ufan k k (i + 1)) n (fun t ↦ -(α t - δ t)) (Icc a' b') ∧
    Kit.Weight.Bdd H (fun i ↦ T.Ufan k k (i + 1)) n (fun t ↦ -(γ t / T.psi0 (k + 1))) (Icc a' b') ∧
    Kit.Weight.Bdd H (fun i ↦ T.Ufan k k (i + 1)) n (fun t ↦ γ t / T.psi0 (k + 1)) (Icc a' b') ∧
    Kit.Weight.Bdd H (fun i ↦ T.Ufan k k (i + 1)) n δ (Icc a' b') := by
  have h := fan_step_slow_aux_coef_perturbed T k (T.Omega k) (fun _ ↦ 0) (fun _ ↦ 0)
      hab n hM1 hCM hCσ
    hcR hcA hBR0 hBA0 hψ hψ1 hϖ hW hW0 hUmono hshift hBR hBA hσψ hne hτC hΩC hDC
    (by simpa only [sub_self, add_zero] using hEC) contDiffOn_const
    (by simpa only [zero_apply, inner_zero_right, add_zero] using hbuu)
    (by simpa only [zero_apply, inner_zero_right, add_zero] using hbup)
    (by simpa only [zero_apply, inner_zero_right, add_zero] using hbpp)
    (by simpa only [zero_apply, inner_zero_right, add_zero] using hbpu) hΩ hτ
    (fun i j ↦ by simpa only [sub_self, add_zero] using hE i j)
  simpa only [sub_self, add_zero, zero_apply, inner_zero_right] using h

/-- A vector expands in the frame `u`, `u^⊥`. -/
theorem fan_step_slow_aux_pq_expand (u ξ : R2) (hu : ‖u‖ = 1) :
    ξ = (inner ℝ ξ u) • u + (inner ℝ ξ (perp u)) • perp u := by
  have hn : u 0 * u 0 + u 1 * u 1 = 1 := by
    have h := real_inner_self_eq_norm_sq u
    rw [hu, one_pow, inner_coord] at h
    exact h
  have hp : inner ℝ ξ (perp u) = -(ξ 0 * u 1) + ξ 1 * u 0 := by
    rw [inner_coord]; simp [perp, e]
  have hi : inner ℝ ξ u = ξ 0 * u 0 + ξ 1 * u 1 := inner_coord ξ u
  ext i
  fin_cases i
  · rw [hi, hp]; simp [perp, e]
    linear_combination (-(ξ 0)) * hn
  · rw [hi, hp]; simp [perp, e]
    linear_combination (-(ξ 1)) * hn

/-- The equations of the child's two coordinates in the parent's frame on the stage. -/
private theorem fan_step_slow_aux_pq_ode (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (k : ℕ) (hk : 1 ≤ k) (a' b' : ℝ) (ha' : T.t k < a') (hb' : b' < T.t (k + 1)) :
    ∀ t ∈ Icc a' b',
      HasDerivWithinAt (fun t ↦ T.psi0 (k + 1) * inner ℝ (T.xiN (k + 1) t) (unitVec (T.xiN k t)))
        (-((∑ l' ∈ Finset.range k,
          inner ℝ (unitVec (T.xiN k t)) (Reg.siteD T l' t (unitVec (T.xiN k t)))) +
              inner ℝ (unitVec (T.xiN k t))
                ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
                  (unitVec (T.xiN k t)))) *
            (T.psi0 (k + 1) * inner ℝ (T.xiN (k + 1) t) (unitVec (T.xiN k t))) -
          T.psi0 (k + 1) *
            ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
              (Reg.siteD T l' t (unitVec (T.xiN k t)))) +
              T.Omega k t +
              inner ℝ (perp (unitVec (T.xiN k t)))
                ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
                  (unitVec (T.xiN k t))) +
              (∑ l' ∈ Finset.range k, inner ℝ (unitVec (T.xiN k t))
                (Reg.siteD T l' t (perp (unitVec (T.xiN k t)))))) *
            inner ℝ (T.xiN (k + 1) t) (perp (unitVec (T.xiN k t))))
        (Icc a' b') t ∧
      HasDerivWithinAt (fun t ↦ inner ℝ (T.xiN (k + 1) t) (perp (unitVec (T.xiN k t))))
        (-(inner ℝ (unitVec (T.xiN k t))
              ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
                (perp (unitVec (T.xiN k t)))) / T.psi0 (k + 1)) *
            (T.psi0 (k + 1) * inner ℝ (T.xiN (k + 1) t) (unitVec (T.xiN k t))) -
          ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
            (Reg.siteD T l' t (perp (unitVec (T.xiN k t))))) +
              inner ℝ (perp (unitVec (T.xiN k t)))
                ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
                  (perp (unitVec (T.xiN k t))))) *
            inner ℝ (T.xiN (k + 1) t) (perp (unitVec (T.xiN k t))))
        (Icc a' b') t := by
  intro t ht
  have hSF := staircase_facts NStar Cg T hT
  have hψ : T.psi0 (k + 1) ≠ 0 := ((fan_sched NStar T hT.toCore).pos k).1.ne'
  have hstage : ∀ s ∈ Icc a' b', s ∈ Ioo (T.t k) (T.t (k + 1)) ∧ s < T.Tstar := fun s hs ↦
    ⟨⟨ha'.trans_le hs.1, hs.2.trans_lt hb'⟩, (hs.2.trans_lt hb').trans (hSF.t_lt _)⟩
  obtain ⟨hIoo, htT⟩ := hstage t ht
  obtain ⟨h1, -, h3, -, h5, -⟩ := fan_ident NStar Cg T hT k hk t hIoo htT
  obtain ⟨hne, hξ⟩ := h1 (k + 1) (by omega) le_rfl
  obtain ⟨hne0, -⟩ := h1 k hk (by omega)
  have hτ := h3 k hk le_rfl
  set ψ₀ := T.psi0 (k + 1)
  set ξ := T.xiN (k + 1) t
  set u : R2 := unitVec (T.xiN k t)
  set A : R2 →L[ℝ] R2 := T.Dlt (k + 1) t
  set B : R2 →L[ℝ] R2 := T.Dlt k t
  set Bs : R2 →L[ℝ] R2 := ∑ l' ∈ Finset.range k, Reg.siteD T l' t with hBsdef
  set E : R2 →L[ℝ] R2 := Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t) with hEdef
  set dψ := deriv T.ψ t
  set τd := -inner ℝ u (B (perp u))
  set p := ψ₀ * inner ℝ ξ u with hpdef
  set q := inner ℝ ξ (perp u) with hqdef
  have hu : ‖u‖ = 1 := Tower.frame2D_facts_aux_unit_norm _ hne0
  set c := T.N k * ‖T.xiN k t‖
  have hNk := TowerEstimates.TowerData.amp_ode_aux_N_pos T k
  have hc : c ≠ 0 := mul_ne_zero hNk.ne' (norm_ne_zero_iff.2 hne0)
  have hxi : T.xi k t = c • u := by
    change T.N k • T.xiN k t = (T.N k * ‖T.xiN k t‖) • unitVec (T.xiN k t)
    rw [mul_smul, unitVec, smul_smul (‖T.xiN k t‖),
        mul_one_div_cancel (norm_ne_zero_iff.2 hne0), one_smul]
  have hBs_apply : ∀ w : R2, Bs w = ∑ l' ∈ Finset.range k, Reg.siteD T l' t w := fun w ↦ by cas
  have hB : B = dψ • Jop + Bs := by
    refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℝ fun v ↦ ?_
    rw [h5 k (by omega) v w, add_apply, smul_apply, inner_add_right,
      real_inner_smul_right, hBs_apply, inner_sum]
  have hA : A = dψ • Jop + (Bs + (T.Omega k t • Layer.shearCLM (c • u) + E)) := by
    refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℝ fun v ↦ ?_
    rw [h5 (k + 1) le_rfl v w, Finset.sum_range_succ, ← hxi]
    simp only [add_apply, smul_apply, sub_apply, inner_add_right,
      inner_sub_right, real_inner_smul_right, hBs_apply, inner_sum, hEdef]
    ring
  have hξexp : ξ = (p / ψ₀) • u + q • perp u := by
    rw [hpdef, mul_div_cancel_left₀ _ hψ]; exact fan_step_slow_aux_pq_expand u ξ hu
  obtain ⟨hc1, hc2⟩ := fan_step_slow_aux_cancel u ξ hu c hc A B Bs E dψ (T.Omega k t) p q ψ₀ τd hψ
      hA hB hξexp rfl
  have hframe : ∀ s ∈ Icc a' b', unitVec (T.xiN k s) =
      (-Real.sin (T.tauTilt k s)) • e 0 + Real.cos (T.tauTilt k s) • e 1 := by
    intro s hs
    obtain ⟨hIoo', htT'⟩ := hstage s hs
    obtain ⟨h1', -⟩ := fan_ident NStar Cg T hT k hk s hIoo' htT'
    have hne0' := (h1' k hk (by omega)).1
    exact (fan_frame T k k s hne0' hne0' (0 : R2 →L[ℝ] R2)).1
  obtain ⟨hP, hQ⟩ := fan_step_slow_aux_pq_deriv (ξ := T.xiN (k + 1)) (τ := T.tauTilt k) ψ₀ hξ hτ
  have hPeq : EqOn (fun t ↦ T.psi0 (k + 1) * inner ℝ (T.xiN (k + 1) t) (unitVec (T.xiN k t)))
      (fun t ↦ ψ₀ * (-Real.sin (T.tauTilt k t) * inner ℝ (T.xiN (k + 1) t) (e 0) +
        Real.cos (T.tauTilt k t) * inner ℝ (T.xiN (k + 1) t) (e 1))) (Icc a' b') := by
    intro s hs
    change T.psi0 (k + 1) * inner ℝ (T.xiN (k + 1) s) (unitVec (T.xiN k s)) = _
    rw [hframe s hs, (fan_step_slow_aux_pq_frame _ _).1]
  have hQeq : EqOn (fun t ↦ inner ℝ (T.xiN (k + 1) t) (perp (unitVec (T.xiN k t))))
      (fun t ↦ -Real.cos (T.tauTilt k t) * inner ℝ (T.xiN (k + 1) t) (e 0) -
        Real.sin (T.tauTilt k t) * inner ℝ (T.xiN (k + 1) t) (e 1)) (Icc a' b') := by
    intro s hs
    change inner ℝ (T.xiN (k + 1) s) (perp (unitVec (T.xiN k s))) = _
    rw [hframe s hs, (fan_step_slow_aux_pq_frame _ _).2.1]
  have hu_eq : u = (-Real.sin (T.tauTilt k t)) • e 0 + Real.cos (T.tauTilt k t) • e 1 := hframe t ht
  have hAu : Real.sin (T.tauTilt k t) * inner ℝ ξ (A (e 0)) - Real.cos (T.tauTilt k t) *
      inner ℝ ξ (A (e 1)) =
      -inner ℝ ξ (A u) := by
    rw [hu_eq, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]; ring
  have hAup : Real.cos (T.tauTilt k t) * inner ℝ ξ (A (e 0)) + Real.sin (T.tauTilt k t) *
      inner ℝ ξ (A (e 1)) =
      -inner ℝ ξ (A (perp u)) := by
    rw [hu_eq, (fan_step_slow_aux_pq_frame ξ _).2.2, map_add, map_smul, map_smul, inner_add_right,
        real_inner_smul_right,
      real_inner_smul_right]; ring
  have hq_eq : -Real.cos (T.tauTilt k t) * inner ℝ ξ (e 0) - Real.sin (T.tauTilt k t) *
      inner ℝ ξ (e 1) = q := by
    rw [hqdef, hu_eq, (fan_step_slow_aux_pq_frame ξ _).2.1]
  have hp_eq : -Real.sin (T.tauTilt k t) * inner ℝ ξ (e 0) + Real.cos (T.tauTilt k t) *
      inner ℝ ξ (e 1) = p / ψ₀ := by
    rw [hpdef, mul_div_cancel_left₀ _ hψ, hu_eq, (fan_step_slow_aux_pq_frame ξ _).1]
  have hb : ∀ v w : R2, inner ℝ v (Bs w) = ∑ l' ∈ Finset.range k, inner ℝ v (Reg.siteD T l' t w) :=
    fun v w ↦ by
    rw [hBs_apply, inner_sum]
  constructor
  · refine (hP.hasDerivWithinAt.congr hPeq (hPeq ht)).congr_deriv ?_
    have e1 : ψ₀ * (Real.sin (T.tauTilt k t) * inner ℝ ξ (A (e 0)) -
        Real.cos (T.tauTilt k t) * inner ℝ ξ (A (e 1))) +
        ψ₀ * τd * (-Real.cos (T.tauTilt k t) * inner ℝ ξ (e 0) -
          Real.sin (T.tauTilt k t) * inner ℝ ξ (e 1)) =
        ψ₀ * (-inner ℝ ξ (A u) + τd * q) := by rw [hAu, hq_eq]; ring
    rw [e1, hc1, hb, hb, hb]
    ring
  · refine (hQ.hasDerivWithinAt.congr hQeq (hQeq ht)).congr_deriv ?_
    have e1 : Real.cos (T.tauTilt k t) * inner ℝ ξ (A (e 0)) + Real.sin (T.tauTilt k t) *
        inner ℝ ξ (A (e 1)) -
        τd * (-Real.sin (T.tauTilt k t) * inner ℝ ξ (e 0) +
          Real.cos (T.tauTilt k t) * inner ℝ ξ (e 1)) =
        -inner ℝ ξ (A (perp u)) - τd * p / ψ₀ := by rw [hAup, hp_eq]; ring
    rw [e1, hc2, hb]
    field_simp

/-- After the manoeuvre start the child tilt solves a Riccati equation whose coefficients are read
off the backgrounds, normalised by `khat` at the start. -/
theorem fan_step_slow_aux_riccati (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (k : ℕ) (hk : 1 ≤ k) (a' b' : ℝ) (ha' : T.t k < a') (hb' : b' < T.t (k + 1))
    (hms : T.manStart (k + 1) ≤ a') :
    ∀ t ∈ Icc a' b',
      inner ℝ (T.xiN (k + 1) t) (perp (unitVec (T.xiN k t))) < 0 ∧ |T.childC k t| ≤ 7 ∧
      HasDerivWithinAt (T.childC k)
        (T.psi0 (k + 1) *
            ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
              (Reg.siteD T l' t (unitVec (T.xiN k t)))) +
              T.Omega k t +
              inner ℝ (perp (unitVec (T.xiN k t)))
                ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
                  (unitVec (T.xiN k t))) +
              (∑ l' ∈ Finset.range k, inner ℝ (unitVec (T.xiN k t))
                (Reg.siteD T l' t (perp (unitVec (T.xiN k t)))))) -
          (((∑ l' ∈ Finset.range k,
            inner ℝ (unitVec (T.xiN k t)) (Reg.siteD T l' t (unitVec (T.xiN k t)))) +
              inner ℝ (unitVec (T.xiN k t))
                ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
                  (unitVec (T.xiN k t)))) -
            ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
              (Reg.siteD T l' t (perp (unitVec (T.xiN k t))))) +
              inner ℝ (perp (unitVec (T.xiN k t)))
                ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
                  (perp (unitVec (T.xiN k t)))))) *
            T.childC k t -
          (inner ℝ (unitVec (T.xiN k t))
              ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
                (perp (unitVec (T.xiN k t)))) / T.psi0 (k + 1)) *
            T.childC k t ^ 2)
        (Icc a' b') t ∧
      HasDerivWithinAt (fun t ↦ T.khat k t / T.khat k (T.manStart (k + 1)))
        (((inner ℝ (unitVec (T.xiN k t))
              ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
                (perp (unitVec (T.xiN k t)))) / T.psi0 (k + 1)) *
              T.childC k t -
            ((∑ l' ∈ Finset.range k, inner ℝ (perp (unitVec (T.xiN k t)))
              (Reg.siteD T l' t (perp (unitVec (T.xiN k t))))) +
              inner ℝ (perp (unitVec (T.xiN k t)))
                ((Reg.siteD T k t - T.Omega k t • Layer.shearCLM (T.xi k t))
                  (perp (unitVec (T.xiN k t)))))) *
          (T.khat k t / T.khat k (T.manStart (k + 1))))
        (Icc a' b') t := by
  intro t ht
  have hψ : T.psi0 (k + 1) ≠ 0 := ((fan_sched NStar T hT.toCore).pos k).1.ne'
  have hI : t ∈ T.I k := ⟨(ha'.trans_le ht.1).le, (ht.2.trans_lt hb').le⟩
  have hD := hT.drive k t hI
  obtain ⟨-, -, -, hlev, hcap, -, hfl, -, -⟩ := hD
  have hmst : T.manStart (k + 1) ≤ t := hms.trans ht.1
  have hne0 : T.xiN k t ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hlev; exact lt_irrefl _ hlev
  have hkq : ∀ s, T.khat k s = -inner ℝ (T.xiN (k + 1) s) (perp (unitVec (T.xiN k s))) :=
    fan_step_slow_aux_alg_khat T k
  have hq : inner ℝ (T.xiN (k + 1) t) (perp (unitVec (T.xiN k t))) < 0 := by
    have h : 0 < T.khat k t := by
      unfold TowerData.khat; rw [inner_smul_right]; exact mul_pos
          (inv_pos.2 (norm_pos_iff.2 hne0)) hlev
    rw [hkq] at h; linarith
  have hC7 : |T.childC k t| ≤ 7 := abs_le.2 ⟨by linarith [(hfl t ⟨hI.1, le_rfl⟩).2 hmst], hcap hmst⟩
  have hqne : inner ℝ (T.xiN (k + 1) t) (perp (unitVec (T.xiN k t))) ≠ 0 := hq.ne
  obtain ⟨hp, hq'⟩ := fan_step_slow_aux_pq_ode NStar Cg T hT k hk a' b' ha' hb' t ht
  refine ⟨hq, hC7, ?_, ?_⟩
  · have hCfun : T.childC k = fun s ↦
        -(T.psi0 (k + 1) * inner ℝ (T.xiN (k + 1) s) (unitVec (T.xiN k s))) /
        inner ℝ (T.xiN (k + 1) s) (perp (unitVec (T.xiN k s))) :=
          funext (fan_step_slow_aux_alg_childC T k)
    rw [hCfun]
    refine ((hp.neg).div hq' hq.ne).congr_deriv ?_
    simp only [Pi.neg_apply]
    (field_simp; ring)
  · by_cases hkm : T.khat k (T.manStart (k + 1)) = 0
    · have hρ0 : (fun s ↦ T.khat k s / T.khat k (T.manStart (k + 1))) = fun _ ↦ (0 : ℝ) := by
        funext s; rw [hkm, div_zero]
      rw [hρ0, hkm, div_zero, mul_zero]
      exact hasDerivWithinAt_const _ _ _
    · have hρfun : (fun s ↦ T.khat k s / T.khat k (T.manStart (k + 1))) =
          fun s ↦ (-1 / T.khat k (T.manStart (k + 1))) * inner ℝ (T.xiN (k + 1) s)
            (perp (unitVec (T.xiN k s))) := by
        cas
      rw [hρfun, fan_step_slow_aux_alg_childC T k t, hkq t]
      refine (hq'.const_mul _).congr_deriv ?_
      field_simp

/-- The child's coordinates, tilt and normalised `khat` are smooth on the manoeuvre. -/
theorem fan_step_slow_aux_pq_smooth (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (k : ℕ) (hk : 1 ≤ k) (a' b' : ℝ) (ha' : T.t k < a') (hb' : b' < T.t (k + 1))
    (hms : T.manStart (k + 1) ≤ a') :
    ContDiffOn ℝ ∞ (fun t ↦ T.psi0 (k + 1) * inner ℝ (T.xiN (k + 1) t) (unitVec (T.xiN k t)))
      (Icc a' b') ∧
    ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (T.xiN (k + 1) t) (perp (unitVec (T.xiN k t)))) (Icc a' b') ∧
    ContDiffOn ℝ ∞ (T.childC k) (Icc a' b') ∧
    ContDiffOn ℝ ∞ (fun t ↦ T.khat k t / T.khat k (T.manStart (k + 1))) (Icc a' b') := by
  have hSF := staircase_facts NStar Cg T hT
  have hmonoT := hSF.t_strictMono.monotone
  have hk12 : T.t (k + 1) < T.t (k + 2) := by
    have h := (hT.state (k + 2) (by omega)).1.t_mono
    exact h (by simp) (by simp) (by omega)
  have hIk1 : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, hk12.le⟩
  obtain ⟨R1, hK1, hwf1, -, -⟩ :=
    fan_order0_aux_kin2 NStar Cg T hT (k + 1) (k + 1) (by omega) le_rfl _ hIk1
  obtain ⟨hx1, -, -⟩ := fan_order0_aux_xiN_smooth T (k + 1) (by omega) _ R1 hK1 hwf1
      (fan_order0_aux_bgD_smooth _ hwf1)
  obtain ⟨R0, hK0, hwf0, -, -⟩ := fan_order0_aux_kin2 NStar Cg T hT k (k + 1) hk (by omega) _ hIk1
  obtain ⟨hx0, -, hne0⟩ := fan_order0_aux_xiN_smooth T k hk _ R0 hK0 hwf0
      (fan_order0_aux_bgD_smooth _ hwf0)
  have hsub1 : Icc a' b' ⊆ Icc (T.tIn (k + 1)) (T.t (k + 1)) :=
    Icc_subset_Icc (show T.t (k + 1 - 1) ≤ a' by rw [Nat.add_sub_cancel]; exact ha'.le) hb'.le
  have hsub0 : Icc a' b' ⊆ Icc (T.tIn k) (T.t (k + 1)) :=
    Icc_subset_Icc (show T.t (k - 1) ≤ a' from (hmonoT (Nat.sub_le k 1)).trans ha'.le) hb'.le
  have hξ := hx1.mono hsub1
  have hη := hx0.mono hsub0
  have hηne : ∀ t ∈ Icc a' b', T.xiN k t ≠ 0 := fun t ht ↦ hne0 t (hsub0 ht)
  have hu : ContDiffOn ℝ ∞ (fun t ↦ unitVec (T.xiN k t)) (Icc a' b') := by
    have h := ((hη.norm ℝ hηne).inv fun t ht ↦ norm_ne_zero_iff.2 (hηne t ht)).smul hη
    refine h.congr fun t _ ↦ ?_
    change (1 / ‖T.xiN k t‖) • T.xiN k t = ‖T.xiN k t‖⁻¹ • T.xiN k t
    rw [one_div]
  have hup : ContDiffOn ℝ ∞ (fun t ↦ perp (unitVec (T.xiN k t))) (Icc a' b') :=
    fan_order0_aux_perp_smooth.comp_contDiffOn hu
  have hp : ContDiffOn ℝ ∞ (fun t ↦
      T.psi0 (k + 1) * inner ℝ (T.xiN (k + 1) t) (unitVec (T.xiN k t))) (Icc a' b') :=
    contDiffOn_const.mul (hξ.inner ℝ hu)
  have hq : ContDiffOn ℝ ∞ (fun t ↦ inner ℝ (T.xiN (k + 1) t) (perp (unitVec (T.xiN k t))))
      (Icc a' b') := hξ.inner ℝ hup
  have hqne : ∀ t ∈ Icc a' b', inner ℝ (T.xiN (k + 1) t) (perp (unitVec (T.xiN k t))) ≠
      0 := fun t ht ↦
    (fan_step_slow_aux_riccati NStar Cg T hT k hk a' b' ha' hb' hms t ht).1.ne
  refine ⟨hp, hq, ?_, ?_⟩
  · have hCfun : T.childC k = fun s ↦
        -(T.psi0 (k + 1) * inner ℝ (T.xiN (k + 1) s) (unitVec (T.xiN k s))) /
        inner ℝ (T.xiN (k + 1) s) (perp (unitVec (T.xiN k s))) :=
          funext (fan_step_slow_aux_alg_childC T k)
    rw [hCfun]; exact hp.neg.div hq hqne
  · have hρfun : (fun s ↦ T.khat k s / T.khat k (T.manStart (k + 1))) =
        fun s ↦ (-1 / T.khat k (T.manStart (k + 1))) * inner ℝ (T.xiN (k + 1) s)
          (perp (unitVec (T.xiN k s))) := by
      funext s; rw [fan_step_slow_aux_alg_khat T k s]; ring
    rw [hρfun]; exact contDiffOn_const.mul hq

/-- Weighted bounds of order `n + 1` on the parent's normalised vorticity change `Φ`. -/
theorem fan_step_slow_aux_Phi (T : TowerData κ Pr) (k : ℕ) {a' b' : ℝ} (hab : a' < b')
    (n : ℕ) {K M H Φ₀ : ℝ}
    (hκ : 0 < κ) (hW : Kit.Weight.SubMult K (fun i ↦ T.varpiS k ^ i)) (hϖ : 0 < T.varpiS k)
    (hψ : 0 < T.psi0 (k + 1))
    (hψ1 : T.psi0 (k + 1) ≤ 1) (hM : 0 ≤ M) (hH : 0 ≤ H) (hΦ₀ : 0 ≤ Φ₀)
    (hτC : ContDiffOn ℝ ∞ (T.tauTilt k) (Icc a' b'))
    (hAC : ContDiffOn ℝ ∞ (T.Agrad k) (Icc a' b')) (hApos : ∀ t ∈ Icc a' b', 0 < T.Agrad k t)
    (hAms : 0 < T.Agrad k (T.manStart (k + 1)))
    (htorque : ∀ t ∈ Icc a' b',
      HasDerivWithinAt (T.Omega k) (κ * T.Agrad k t * Real.sin (T.tauTilt k t)) (Icc a' b') t)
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
          (M * ((M + 1) * (2 ^ n * K * (M ^ 2 + 1) + 1) ^ n)))
      (fun i ↦ T.varpiS k ^ i) (n + 1)
      (fun t ↦ (T.Omega k t - T.Omega k (T.manStart (k + 1))) /
          Real.sqrt (κ * T.Agrad k (T.manStart (k + 1)))) (Icc a' b') := by
  have h := fan_step_slow_aux_Phi_forced T k hab n (fun _ ↦ 0) (ER := 0)
      (YR := 0) hκ hW hϖ hψ hψ1 hM hH hΦ₀ hτC hAC
    hApos hAms (fun t ht ↦ (htorque t ht).congr_deriv (add_zero _).symm) le_rfl contDiffOn_const
    (fun m _ x _ ↦ by rw [iteratedDerivWithin_const]; simp) (by simp) hlogA hτ hratio hΦ0
  exact ⟨h.1, h.2.mono le_rfl (add_zero _).le hW⟩

/-- `realEps3 = khat / khat (manStart) - 1`. -/
theorem fan_step_slow_aux_alg2_eps3 (T : TowerData κ Pr) (k : ℕ) (s : ℝ)
    (hψ : T.psi0 (k + 1) ≠ 0) (hA : Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))) ≠ 0)
    (hσ : Real.sqrt (κ * T.Aflat4 (k + 1)) ≠ 0) :
    T.realEps3 k s = T.khat k (T.ofSlow k s) / T.khat k (T.manStart (k + 1)) - 1 := by
  unfold TowerData.realEps3 TowerData.levelScale TowerData.varpiS TowerData.khat
  field_simp

/-- `realEps2` in terms of the feed reading normalised at the manoeuvre start. -/
theorem fan_step_slow_aux_alg2_eps2 (T : TowerData κ Pr) (k : ℕ) (s : ℝ) (hκ : 0 < κ)
    (hw : T.xiN k (T.ofSlow k s) ≠ 0) (hkt : T.khat k (T.ofSlow k s) ≠ 0)
    (hkms : T.khat k (T.manStart (k + 1)) ≠ 0)
    (hψ : T.psi0 (k + 1) ≠ 0) (hA4 : 0 < T.Aflat4 (k + 1))
    (hAms : 0 < T.Agrad k (T.manStart (k + 1))) :
    T.realEps2 k s =
      -(inner ℝ (unitVec (T.xiN k (T.ofSlow k s))) (T.Glt (k + 1) (T.ofSlow k s)) +
          T.childC k (T.ofSlow k s) * inner ℝ (perp (unitVec (T.xiN k (T.ofSlow k s))))
            (T.Glt (k + 1) (T.ofSlow k s)) /
            T.psi0 (k + 1)) /
        (T.Agrad k (T.manStart (k + 1)) * (T.khat k (T.ofSlow k s) / T.khat k (T.manStart (k + 1))))
          - 1 := by
  have hq' : inner ℝ (T.xiN (k + 1) (T.ofSlow k s)) (perp (unitVec (T.xiN k (T.ofSlow k s)))) =
      -T.khat k (T.ofSlow k s) := by
    rw [fan_step_slow_aux_alg_khat]; ring
  have hq : inner ℝ (T.xiN (k + 1) (T.ofSlow k s))
      (perp (unitVec (T.xiN k (T.ofSlow k s)))) ≠ 0 := by
    grind
  have hσ : 0 < Real.sqrt (κ * T.Aflat4 (k + 1)) := Real.sqrt_pos.2 (mul_pos hκ hA4)
  have hr : 0 < Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))) := Real.sqrt_pos.2 (mul_pos hκ hAms)
  have hlam : T.levelScale k ≠ 0 := by
    unfold TowerData.levelScale
    exact div_ne_zero hr.ne' (mul_ne_zero hσ.ne' (by unfold TowerData.khat at hkms; exact hkms))
  have hϖ : T.varpiS k ≠ 0 := by unfold TowerData.varpiS; exact mul_ne_zero hψ hr.ne'
  rw [fan_step_slow_aux_alg_eps2 T k s hw hq hA4.ne' hlam hϖ]
  have hC := fan_step_slow_aux_alg_childC T k (T.ofSlow k s)
  have hpa : T.psi0 (k + 1) * inner ℝ (T.xiN (k + 1) (T.ofSlow k s))
      (unitVec (T.xiN k (T.ofSlow k s))) =
      -(T.childC k (T.ofSlow k s) * inner ℝ (T.xiN (k + 1) (T.ofSlow k s))
        (perp (unitVec (T.xiN k (T.ofSlow k s))))) := by
    grind
  rw [hpa, hq']
  unfold TowerData.levelScale TowerData.varpiS
  rw [show inner ℝ (perp (T.xiN (k + 1) (T.manStart (k + 1))))
      ((‖T.xiN k (T.manStart (k + 1))‖)⁻¹ • T.xiN k (T.manStart (k + 1))) =
    T.khat k (T.manStart (k + 1)) from rfl]
  set σc := Real.sqrt (κ * T.Aflat4 (k + 1)) with hσc
  set r := Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))) with hrdef
  have hA4' : T.Aflat4 (k + 1) = σc ^ 2 / κ := by
    rw [hσc, Real.sq_sqrt (mul_pos hκ hA4).le]; field_simp
  have hA' : T.Agrad k (T.manStart (k + 1)) = r ^ 2 / κ := by
    rw [hrdef, Real.sq_sqrt (mul_pos hκ hAms).le]; field_simp
  rw [hA4', hA']
  field_simp
  ring

/-- A constant has weighted bound `|c|`. -/
theorem fan_step_slow_aux_rho_const {W : ℕ → ℝ} {K : ℝ} (hW : Kit.Weight.SubMult K W)
    (hW0 : 1 ≤ W 0) (c : ℝ) (n : ℕ)
    (s : Set ℝ) : Kit.Weight.Bdd |c| W n (fun _ : ℝ ↦ c) s := by
  intro m hm x _
  rw [iteratedDerivWithin_const]
  split_ifs with h
  · subst h; nlinarith [abs_nonneg c]
  · rw [abs_zero]; exact mul_nonneg (abs_nonneg c) (hW.pos m).le

/-- Weighted bounds on a ratio `ρ` near `1` give bounds on `ρ⁻¹` and `ρ - 1`. -/
theorem fan_step_slow_aux_rho (M H RC : ℝ) (n : ℕ) :
    ∃ R₁ R₂ R₃ : ℝ, 0 ≤ R₁ ∧ 0 ≤ R₂ ∧ 0 ≤ R₃ ∧
    ∀ (W : ℕ → ℝ), Kit.Weight.SubMult M W → 1 ≤ W 0 →
    ∀ (a b : ℝ), a < b → ∀ (ψ₀ : ℝ) (ρ C γ δ : ℝ → ℝ),
      ContDiffOn ℝ ∞ ρ (Icc a b) → ContDiffOn ℝ ∞ C (Icc a b) → ContDiffOn ℝ ∞ γ (Icc a b) →
      ContDiffOn ℝ ∞ δ (Icc a b) →
      (∀ t ∈ Icc a b, HasDerivWithinAt ρ ((γ t / ψ₀ * C t - δ t) * ρ t) (Icc a b) t) →
      Kit.Weight.Bdd RC W n C (Icc a b) →
      Kit.Weight.Bdd H (fun i ↦ W (i + 1)) n (fun t ↦ γ t / ψ₀) (Icc a b) →
      Kit.Weight.Bdd H (fun i ↦ W (i + 1)) n δ (Icc a b) →
      (∀ t ∈ Icc a b, |ρ t - 1| ≤ 0.0015) →
      Kit.Weight.Bdd R₁ W (n + 1) ρ (Icc a b) ∧
      Kit.Weight.Bdd R₂ W (n + 1) (fun t ↦ (ρ t)⁻¹) (Icc a b) ∧
      Kit.Weight.Bdd R₃ W (n + 1) (fun t ↦ ρ t - 1) (Icc a b) := by
  set H' : ℝ := 2 ^ n * M * RC * H + H with hH'
  set R₁ : ℝ := 1.0015 * (2 ^ n * |M| * |H'| + 1) ^ (n + 1) with hR₁
  have hR₁0 : 0 ≤ R₁ := by rw [hR₁]; positivity
  have hR₁1 : 1.0015 ≤ R₁ := by
    rw [hR₁]
    have : (1 : ℝ) ≤ (2 ^ n * |M| * |H'| + 1) ^ (n + 1) :=
      one_le_pow₀
          (by nlinarith [abs_nonneg M, abs_nonneg H', pow_pos (two_pos (α := ℝ)) n,
               mul_nonneg (mul_nonneg (pow_pos (two_pos (α := ℝ)) n).le (abs_nonneg M))
               (abs_nonneg H')])
    nlinarith
  obtain ⟨R₂, hR₂0, hinv⟩ := fan_weight_inv M R₁ 0.9985 (by norm_num) (n + 1)
  refine ⟨R₁, R₂, R₁ + 1, hR₁0, hR₂0, by linarith, ?_⟩
  intro W hW hW0 a b hab ψ₀ ρ C γ δ hρC hCC hγC hδC hρ' hCB hγB hδB hρ1
  have hM : 0 < M := hW.K_pos
  have hγψC : ContDiffOn ℝ ∞ (fun t ↦ γ t / ψ₀) (Icc a b) := hγC.div_const _
  have hhC : ContDiffOn ℝ ∞ (fun t ↦ γ t / ψ₀ * C t - δ t) (Icc a b) := (hγψC.mul hCC).sub hδC
  have h1 := Kit.Weight.Bdd.mul_shift hab hW (hCC.of_le (by exact_mod_cast le_top))
      (hγψC.of_le (by exact_mod_cast le_top)) hCB hγB
  have h2 := Kit.Weight.Bdd.const_mul hab (-1) (hδC.of_le (by exact_mod_cast le_top)) hδB
  rw [abs_neg, abs_one, one_mul] at h2
  have h3 := Kit.Weight.Bdd.add hab (((hCC.mul hγψC)).of_le (by exact_mod_cast le_top))
    ((contDiffOn_const.mul hδC).of_le (by exact_mod_cast le_top)) h1 h2
  have e : (fun x ↦ C x * (γ x / ψ₀) + -1 * δ x) = fun t ↦ γ t / ψ₀ * C t - δ t := by funext t; ring
  rw [e] at h3
  have hhB : Kit.Weight.Bdd |H'| (fun i ↦ W (i + 1)) n (fun t ↦ γ t / ψ₀ * C t - δ t)
      (Icc a b) := by
    intro m hm x hx
    refine (h3 m hm x hx).trans (mul_le_mul_of_nonneg_right ?_ (hW.pos _).le)
    rw [hH']; exact le_abs_self _
  have hρ0 : ∀ t ∈ Icc a b, |ρ t| ≤ 1.0015 * W 0 := by
    intro t ht
    have hclose := abs_le.mp (hρ1 t ht)
    have hbound : |ρ t| ≤ 1.0015 :=
      abs_le.mpr ⟨by linarith only [hclose.1], by linarith only [hclose.2]⟩
    exact hbound.trans (by linarith only [hW0])
  have hρB0 := fan_kit_aux_ode1 hab hW hρC hhC hρ' (abs_nonneg H') hρ0 n hhB
  have hρB : Kit.Weight.Bdd R₁ W (n + 1) ρ (Icc a b) := by grind
  have hρlo : ∀ t ∈ Icc a b, 0.9985 ≤ |ρ t| := by
    intro t ht
    have hclose := (abs_le.mp (hρ1 t ht)).1
    exact (show 0.9985 ≤ ρ t by linarith only [hclose]).trans (le_abs_self _)
  have hinvB := hinv W hW hW0 a b hab ρ hρC hρlo hρB
  have hc := fan_step_slow_aux_rho_const hW hW0 (-1) (n + 1) (Icc a b)
  rw [abs_neg, abs_one] at hc
  have h4 := Kit.Weight.Bdd.add hab (hρC.of_le (by exact_mod_cast le_top)) contDiffOn_const hρB hc
  have e2 : (fun x ↦ ρ x + (-1 : ℝ)) = fun t ↦ ρ t - 1 := by funext t; ring
  rw [e2] at h4
  exact ⟨hρB, hinvB, h4⟩

end SolutionConstruction
end BoussinesqBlowup
