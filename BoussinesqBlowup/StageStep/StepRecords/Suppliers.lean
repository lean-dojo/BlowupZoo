/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.PolyFam
import BoussinesqBlowup.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.StageStep.StepRecords.RunFacts.ParkingTime
import CAS.CEGA

/-!
# Uniform step constants and the step facts

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `stepFacts_suppliers_aux_varpi_box`: `θ y^(-1/3) sqrt x ≤ θ x^(-1/3) sqrt y` for `0 < x ≤ y`.
* `stepFacts_suppliers_aux_pd_poly`: On a ball, the partial derivatives of polynomials of degree `M`
  are bounded by a constant times the norm of the polynomial.
* `stepFacts_suppliers_aux_grad_pert`: If `|∇G₀|^2 ≥ 2 c` at `x` and `G` is close enough to `G₀`,
  then `|∇G|^2 ≥ c` at `x`.
* `stepFacts_suppliers_aux_sd_level`: The drive records give a positive cross component of the
  child's wave vector against the parent's.
* `stepFacts_suppliers_aux_sc_window`: The stage conditions keep the parent's gradient size in
  `[e^(-1e-6), e^0.123] Aflat k`.
* `stepFacts_suppliers_aux_sd_win`: The drive records bound every time before the manoeuvre by `t k
  + 1.09 / sigmaFlat (k - 1)`.
* `stepFacts_suppliers_aux_sd_cross`: The drive records put the crossing by slow time `2.1`.
* `varpiS_bounds_of_window`: The manoeuvre rate `T'.varpiS k` of a layer copied from `T`, from its
  gradient window at the start of the manoeuvre.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Tower

open Layer PDE

/-- `θ y^(-1/3) sqrt x ≤ θ x^(-1/3) sqrt y` for `0 < x ≤ y`. -/
theorem stepFacts_suppliers_aux_varpi_box {θ x y : ℝ} (hθ : 0 ≤ θ) (hx : 0 < x) (hxy : x ≤ y) :
    θ * y ^ (-(1 / 3 : ℝ)) * Real.sqrt x ≤ θ * x ^ (-(1 / 3 : ℝ)) * Real.sqrt y := by
  have h1 : y ^ (-(1 / 3 : ℝ)) ≤ x ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)
  have h2 : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have h3 : 0 ≤ y ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (hx.le.trans hxy) _
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hθ) h2 (Real.sqrt_nonneg _)
      (mul_nonneg hθ (h3.trans h1))

/-- `gradSq f x` is the squared length of the gradient vector. -/
private theorem stepFacts_suppliers_aux_gradSq_eq (f : R2 → ℝ) (x : R2) :
    gradSq f x = ‖(pd 0 f x) • e 0 + (pd 1 f x) • e 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [gradSq, e, Real.norm_eq_abs, sq_abs]

/-- On a ball, the partial derivatives of polynomials of degree `M` are bounded by a constant times
the norm of the polynomial. -/
theorem stepFacts_suppliers_aux_pd_poly (M : ℕ) (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Analysis.Poly M) (j : Fin 2), ∀ x ∈ ball (0 : R2) ρ,
      |pd j (Analysis.Poly.eval G) x| ≤ C * ‖G‖ := by
  obtain ⟨C, hC0, hC⟩ := Evolution.cnormOn_polyEval_le M 1 ρ
  refine ⟨C, hC0, fun G j x hx ↦ ?_⟩
  have h := Evolution.abs_iterPartial_le_of_cnormOn (by positivity) (hC G) [j] (by simp) x hx
  have hpd : pd j (Analysis.Poly.eval G) x =
      iteratedPartialDeriv [j] (Analysis.Poly.eval G) x := by rfl
  rw [hpd]; exact h

/-- If `|∇G₀|^2 ≥ 2 c` at `x` and `G` is close enough to `G₀`, then `|∇G|^2 ≥ c` at `x`. -/
theorem stepFacts_suppliers_aux_grad_pert {M : ℕ} {C : ℝ} {ρ : ℝ}
    (hC : ∀ (G : Analysis.Poly M) (j : Fin 2), ∀ x ∈ ball (0 : R2) ρ,
      |pd j (Analysis.Poly.eval G) x| ≤ C * ‖G‖)
    (G G₀ : Analysis.Poly M) (x : R2) (hx : x ∈ ball (0 : R2) ρ) {c : ℝ} (hc : 0 < c)
    (h0 : 2 * c ≤ gradSq (Analysis.Poly.eval G₀) x) (hnear : 5 * (C + 1) * ‖G - G₀‖ ≤ Real.sqrt c) :
    c ≤ gradSq (Analysis.Poly.eval G) x := by
  set v : R2 := (pd 0 (Analysis.Poly.eval G) x) • e 0 +
      (pd 1 (Analysis.Poly.eval G) x) • e 1 with hv
  set v₀ : R2 := (pd 0 (Analysis.Poly.eval G₀) x) • e 0 +
      (pd 1 (Analysis.Poly.eval G₀) x) • e 1 with hv₀
  have hdiff : ∀ j : Fin 2, |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G₀) x| ≤
      C * ‖G - G₀‖ := by
    intro j
    have hlin : pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G₀) x =
        pd j (Analysis.Poly.eval (G - G₀)) x := by
      have hfun : Analysis.Poly.eval (G - G₀) = fun y ↦
          Analysis.Poly.eval G y - Analysis.Poly.eval G₀ y := by
        funext y; exact (Evolution.polyEval_sub G G₀ y).symm
      unfold pd
      rw [hfun]
      have hs :=
        fderiv_sub
          (((Analysis.D3_2_equiv_aux2 G).differentiable (by simp)).differentiableAt (x := x))
        (((Analysis.D3_2_equiv_aux2 G₀).differentiable (by simp)).differentiableAt (x := x))
      rw [show (fun y ↦ Analysis.Poly.eval G y - Analysis.Poly.eval G₀ y) =
          (Analysis.Poly.eval G - Analysis.Poly.eval G₀) from rfl, hs]
      rfl
    rw [hlin]; exact hC _ j x hx
  have hvd : ‖v - v₀‖ ≤ 2 * (C * ‖G - G₀‖) := by
    have hw : v - v₀ = (pd 0 (Analysis.Poly.eval G) x - pd 0 (Analysis.Poly.eval G₀) x) • e 0 +
        (pd 1 (Analysis.Poly.eval G) x - pd 1 (Analysis.Poly.eval G₀) x) • e 1 := by
      rw [hv, hv₀, sub_smul, sub_smul]; abel
    rw [hw]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have he : ∀ j : Fin 2, ‖(e j : R2)‖ = 1 := fun j ↦ by simp [e]
    rw [he, he, mul_one, mul_one]
    linarith [hdiff 0, hdiff 1]
  have h0' : Real.sqrt (2 * c) ≤ ‖v₀‖ := by
    rw [← Real.sqrt_sq (norm_nonneg v₀), ← stepFacts_suppliers_aux_gradSq_eq]
    exact Real.sqrt_le_sqrt h0
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have h2c : Real.sqrt (2 * c) = Real.sqrt 2 * Real.sqrt c := Real.sqrt_mul (by norm_num) c
  have hs2 : (1.4 : ℝ) ≤ Real.sqrt 2 := by cega
  have hGG : C * ‖G - G₀‖ ≤ Real.sqrt c / 5 := by
    have : C * ‖G - G₀‖ ≤ (C + 1) * ‖G - G₀‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    nlinarith
  have hvn : Real.sqrt c ≤ ‖v‖ := by
    have := norm_sub_norm_le v₀ v
    rw [norm_sub_rev] at this
    nlinarith
  rw [stepFacts_suppliers_aux_gradSq_eq, ← hv]
  calc c = Real.sqrt c ^ 2 := (Real.sq_sqrt hc.le).symm
    _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hsc.le hvn 2

/-- The drive records give a positive cross component of the child's wave vector against the
parent's. -/
theorem stepFacts_suppliers_aux_sd_level {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {s : ℝ} (h : StageDrive T T' k s) :
    0 < inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s) := by cas

/-- The stage conditions keep the parent's gradient size in `[e^(-1e-6), e^0.123] Aflat k`. -/
theorem stepFacts_suppliers_aux_sc_window {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {s : ℝ} (h : StageCond T T' k s) :
    ∀ u ∈ Icc (T.t k) s, Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad k u / T'.Aflat k ∧
    T'.Agrad k u / T'.Aflat k ≤ Real.exp 0.123 :=
  h.2.2.2.2.1

/-- The drive records bound every time before the manoeuvre by `t k + 1.09 / sigmaFlat (k - 1)`. -/
theorem stepFacts_suppliers_aux_sd_win {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {s : ℝ} (h : StageDrive T T' k s) :
    1 ≤ k → s < T'.manStart (k + 1) → s ≤ T.t k + 1.09 / T.sigmaFlat (k - 1) := h.1

/-- The drive records put the crossing by slow time `2.1`. -/
theorem stepFacts_suppliers_aux_sd_cross {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {s : ℝ} (h : StageDrive T T' k s) :
    T'.manStart (k + 1) ≤ s →
      (∀ s' ∈ Icc 0 (T'.slow k s),
        overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) < 1) →
      T'.slow k s ≤ 2.1 := h.2.1

/-- The manoeuvre rate `T'.varpiS k` of a layer copied from `T`, from its gradient window at the
start of the manoeuvre. -/
theorem varpiS_bounds_of_window {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ) (hκ : 0 < κ)
    (hsteer : 0 < T.steerSched (k + 1)) (hAflat : 0 < T.Aflat k) (hAf : T'.Aflat k = T.Aflat k)
    (hσf : T'.sigmaFlat k = T.sigmaFlat k) (haP : (T'.P (k + 1)).aPrev = T'.frakAman k)
    (hst : (T'.P (k + 1)).steer = T.steerSched (k + 1))
    (hwin : Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad k (T'.manStart (k + 1)) / T'.Aflat k ∧
      T'.Agrad k (T'.manStart (k + 1)) / T'.Aflat k ≤ Real.exp 0.123) :
    T'.psi0 (k + 1) * T'.sigmaFlat k ≤ Real.exp (5e-7) * T'.varpiS k ∧
      (T.steerSched (k + 1) * (κ * Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ^ (1 / 6 : ℝ)) ≤
        T'.varpiS k ∧ T'.varpiS k ≤
        (T.steerSched (k + 1) * (κ * Real.exp 0.123 * T.Aflat k) ^ (1 / 6 : ℝ)) ∧
        0 < T'.varpiS k := by
  set A := T'.Agrad k (T'.manStart (k + 1)) with hA
  have hAf' : 0 < T'.Aflat k := hAf ▸ hAflat
  rw [hAf] at hwin hAf'
  have hApos : 0 < A := by
    have := hwin.1
    have h1 : 0 < Real.exp (-(1e-6 : ℝ)) := Real.exp_pos _
    by_contra h; push Not at h
    have : A / T.Aflat k ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hAflat.le
    linarith
  have hκA : 0 < κ * A := mul_pos hκ hApos
  have hpsi : T'.psi0 (k + 1) = T.steerSched (k + 1) * (κ * A) ^ (-(1 / 3 : ℝ)) := by
    unfold TowerData.psi0 LayerParams.psi0; rw [hst, haP]; rfl
  have hvarpi : T'.varpiS k = T.steerSched (k + 1) * (κ * A) ^ (1 / 6 : ℝ) := by
    unfold TowerData.varpiS
    rw [hpsi, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hκA]
    norm_num
  have hσ : T'.sigmaFlat k = (κ * T.Aflat k) ^ (1 / 2 : ℝ) := by
    rw [hσf]; unfold TowerData.sigmaFlat; rw [Real.sqrt_eq_rpow]
  have hκAf : 0 < κ * T.Aflat k := mul_pos hκ hAflat
  have w1 : κ * T.Aflat k ≤ Real.exp (1e-6) * (κ * A) := by
    have h := hwin.1
    rw [le_div_iff₀ hAflat] at h
    have : T.Aflat k ≤ Real.exp (1e-6) * A := by
      have he : Real.exp (1e-6) * Real.exp (-(1e-6 : ℝ)) = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1e-6 : ℝ), Real.exp_pos (-(1e-6 : ℝ))]
    nlinarith
  have w2 : κ * A ≤ Real.exp 0.123 * (κ * T.Aflat k) := by
    have h := hwin.2
    rw [div_le_iff₀ hAflat] at h
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpsi, hvarpi, hσ]
    have h1 : (κ * T.Aflat k) ^ (1 / 2 : ℝ) ≤ (Real.exp (1e-6) * (κ * A)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hκAf.le w1 (by norm_num)
    have h2 : (Real.exp (1e-6) * (κ * A)) ^ (1 / 2 : ℝ) =
        Real.exp (5e-7) * (κ * A) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (Real.exp_pos _).le hκA.le, ← Real.exp_mul]; norm_num
    have h3 : (κ * A) ^ (-(1 / 3 : ℝ)) * (κ * A) ^ (1 / 2 : ℝ) = (κ * A) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hκA]; norm_num
    have hp : 0 ≤ T.steerSched (k + 1) * (κ * A) ^ (-(1 / 3 : ℝ)) :=
      mul_nonneg hsteer.le (Real.rpow_nonneg hκA.le _)
    calc T.steerSched (k + 1) * (κ * A) ^ (-(1 / 3 : ℝ)) * (κ * T.Aflat k) ^ (1 / 2 : ℝ)
        ≤ T.steerSched (k + 1) * (κ * A) ^ (-(1 / 3 : ℝ)) *
          (Real.exp (5e-7) * (κ * A) ^ (1 / 2 : ℝ)) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hp
      _ = Real.exp (5e-7) * (T.steerSched (k + 1) * (κ * A) ^ (1 / 6 : ℝ)) := by rw [← h3]; ring
  · rw [hvarpi]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) hsteer.le
    have h := hwin.1
    rw [le_div_iff₀ hAflat] at h
    nlinarith
  · rw [hvarpi]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hκA.le ?_ (by norm_num)) hsteer.le
    nlinarith
  · rw [hvarpi]; exact mul_pos hsteer (Real.rpow_pos_of_pos hκA _)

end Tower
end BoussinesqBlowup
