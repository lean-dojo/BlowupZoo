/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Original.Analysis.PolyFam
import BoussinesqBlowup.Original.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.StepRecords.RunFacts
import CAS.CEGA

/-!
# Uniform step constants and the step facts

Every partial run of the tower supplies the step facts `Evolution.Tower.StepFacts` with step
constants `ΓOf Te` that agree for all era lengths `Te` apart from the box fields `Tera` and
`TcrossHi` (`stepFacts_suppliers`, `StepConstsUniform`), and so does every partial run along a self
run (`stepFacts_along`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Tower

open Layer PDE

/-- A family of step constants indexed by the era length is uniform when its constants agree for all
era lengths apart from the box fields `Tera` and `TcrossHi`, its radius is positive, and for
`0 ≤ Te` the box at `Te` is valid with `Tera = Te`. -/
@[expose] def StepConstsUniform (k : ℕ) (ΓOf : ℝ → Evolution.Tower.StepConsts k) : Prop :=
  (∀ Te Te' : ℝ, (ΓOf Te).r = (ΓOf Te').r ∧ (ΓOf Te).R = (ΓOf Te').R ∧ (ΓOf Te).γ = (ΓOf Te').γ ∧
    (ΓOf Te).c = (ΓOf Te').c ∧ (ΓOf Te).r₀ = (ΓOf Te').r₀ ∧
    (ΓOf Te).box = { (ΓOf Te').box with Tera := Te, TcrossHi := (ΓOf Te).box.TcrossHi }) ∧
  ∀ Te : ℝ, 0 < (ΓOf Te).r ∧ (0 ≤ Te → (ΓOf Te).box.Tera = Te ∧ (ΓOf Te).box.Valid)

/-- The arithmetic that makes the radius `r` small enough for the base torque bound. -/
private theorem stepFacts_suppliers_aux_small {κ θ N B G a r : ℝ} (hκ : 0 < κ) (hθ : 0 < θ)
    (hN : 0 < N) (hB : 0 ≤ B)
    (hG : 0 ≤ G) (hr : r ≤ a / (10 * (κ * (θ * N * (B + 2 + 2 * G))))) :
    κ * (θ * N * (r * (B + 2) + G * (2 * r))) ≤ a / 10 := by
  have hM : 0 < κ * (θ * N * (B + 2 + 2 * G)) := by positivity
  have h1 : κ * (θ * N * (r * (B + 2) + G * (2 * r))) = κ * (θ * N * (B + 2 + 2 * G)) * r := by ring
  rw [h1]
  calc κ * (θ * N * (B + 2 + 2 * G)) * r ≤
        κ * (θ * N * (B + 2 + 2 * G)) * (a / (10 * (κ * (θ * N * (B + 2 + 2 * G))))) :=
        mul_le_mul_of_nonneg_left hr hM.le
    _ = a / 10 := by field_simp

/-- `r ≤ Q / (2 S)` gives `2 r S ≤ Q`. -/
private theorem stepFacts_suppliers_aux_half_le {r Q S : ℝ} (hS : 0 < S) (hr : r ≤ Q / (2 * S)) :
    2 * r * S ≤ Q := by
  have h := mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ 2 * S)
  calc 2 * r * S = r * (2 * S) := by ring
    _ ≤ Q / (2 * S) * (2 * S) := h
    _ = Q := by field_simp

/-- `r ≤ Q / (2 E S)` gives `E (2 r S) ≤ Q`. -/
private theorem stepFacts_suppliers_aux_delta_le {r Q E S : ℝ} (hE : 0 < E) (hS : 0 < S)
    (hr : r ≤ Q / (2 * E * S)) :
    E * (2 * r * S) ≤ Q := by
  have h := mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ 2 * E * S)
  calc E * (2 * r * S) = r * (2 * E * S) := by ring
    _ ≤ Q / (2 * E * S) * (2 * E * S) := h
    _ = Q := by field_simp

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

/-- Some ball around every state of the half region lies in the full region of the tower equation.
-/
theorem stepFacts_suppliers_aux_margin (F : Evolution.Tower.Frame) {R c : ℝ}
    (r₀ : Fin (F.k + 1) → ℝ)
    (hR : 0 < R) (hc : 0 < c)
    (hγL : ∀ i, 0 < Evolution.Tower.γL F r₀ i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ γ : ℝ, (∀ i, Evolution.Tower.γL F r₀ i ≤ γ) →
    ∀ z₀ ∈ RegionHalf F R c r₀, ∀ r,
      0 < r → r ≤ ρ →
      closedBall z₀ r ⊆ Evolution.Tower.Region F R γ c r₀ := by
  classical
  choose Cp hCp0 hCp using fun i : Fin (F.k + 1) ↦
      stepFacts_suppliers_aux_pd_poly (F.P (i.val + 1)).M (r₀ i)
  set ρL : Fin (F.k + 1) → ℝ :=
    fun i ↦ min (Evolution.Tower.γL F r₀ i / 2)
        (min (1 / Evolution.Tower.γL F r₀ i) (Real.sqrt c / (5 * (Cp i + 1))))
    with hρL
  have hρL0 : ∀ i, 0 < ρL i := fun i ↦ by
    rw [hρL]
    exact lt_min (by linarith [hγL i]) (lt_min (by have := hγL i; positivity)
      (by have := hCp0 i; positivity))
  set ρ : ℝ := min (min (R / 2) (min (1 / R) (c / 2)))
      (Finset.univ.inf' Finset.univ_nonempty ρL) with hρ
  have hρ0 : 0 < ρ := by
    rw [hρ]; refine lt_min (lt_min (by linarith) (lt_min (by positivity) (by linarith))) ?_
    exact (Finset.lt_inf'_iff _).2 fun i _ ↦ hρL0 i
  refine ⟨ρ, hρ0, fun γ hγ z₀ hz₀ r hr hrρ z hz ↦ ?_⟩
  have hzr : ‖z - z₀‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hz
  have hρR : ρ ≤ R / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρR' : ρ ≤ 1 / R := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρc : ρ ≤ c / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρi : ∀ i, ρ ≤ ρL i :=
    fun i ↦ (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
  obtain ⟨h1, h2, hl⟩ := hz₀
  have hc1 : |z.1 - z₀.1| ≤ ‖z - z₀‖ := by
    calc |z.1 - z₀.1| = ‖(z - z₀).1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖z - z₀‖ := norm_fst_le _
  have hc2 : |z.2.1 - z₀.2.1| ≤ ‖z - z₀‖ := by
    calc |z.2.1 - z₀.2.1| = ‖(z - z₀).2.1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(z - z₀).2‖ := norm_fst_le _
      _ ≤ ‖z - z₀‖ := norm_snd_le _
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · have := abs_sub_abs_le_abs_sub z.1 z₀.1; linarith
  · have := abs_sub_abs_le_abs_sub z.2.1 z₀.2.1; linarith
  obtain ⟨hX, hYu, hY, hYi, hYRu, hYR, hYRi, hgrad, hlin⟩ := hl i
  have hri : r ≤ ρL i := hrρ.trans (hρi i)
  have hr1 : r ≤ Evolution.Tower.γL F r₀ i / 2 := hri.trans (min_le_left _ _)
  have hr2 : r ≤ 1 / Evolution.Tower.γL F r₀ i :=
    hri.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : r ≤ Real.sqrt c / (5 * (Cp i + 1)) :=
    hri.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdX : ‖(z.2.2 i).1 - (z₀.2.2 i).1‖ ≤ r := by
    calc ‖(z.2.2 i).1 - (z₀.2.2 i).1‖ = ‖((z - z₀).2.2 i).1‖ := rfl
      _ ≤ ‖(z - z₀).2.2 i‖ := norm_fst_le _
      _ ≤ ‖(z - z₀).2.2‖ := norm_le_pi_norm _ i
      _ ≤ ‖(z - z₀).2‖ := norm_snd_le _
      _ ≤ ‖z - z₀‖ := norm_snd_le _
      _ ≤ r := hzr
  have hdY : ‖(z.2.2 i).2.1 - (z₀.2.2 i).2.1‖ ≤ r := by
    calc ‖(z.2.2 i).2.1 - (z₀.2.2 i).2.1‖ = ‖((z - z₀).2.2 i).2.1‖ := rfl
      _ ≤ ‖((z - z₀).2.2 i).2‖ := norm_fst_le _
      _ ≤ ‖(z - z₀).2.2 i‖ := norm_snd_le _
      _ ≤ ‖(z - z₀).2.2‖ := norm_le_pi_norm _ i
      _ ≤ ‖(z - z₀).2‖ := norm_snd_le _
      _ ≤ ‖z - z₀‖ := norm_snd_le _
      _ ≤ r := hzr
  have hdYR : ‖(z.2.2 i).2.2 - (z₀.2.2 i).2.2‖ ≤ r := by
    calc ‖(z.2.2 i).2.2 - (z₀.2.2 i).2.2‖ = ‖((z - z₀).2.2 i).2.2‖ := rfl
      _ ≤ ‖((z - z₀).2.2 i).2‖ := norm_snd_le _
      _ ≤ ‖(z - z₀).2.2 i‖ := norm_snd_le _
      _ ≤ ‖(z - z₀).2.2‖ := norm_le_pi_norm _ i
      _ ≤ ‖(z - z₀).2‖ := norm_snd_le _
      _ ≤ ‖z - z₀‖ := norm_snd_le _
      _ ≤ r := hzr
  have hγi := hγL i
  obtain ⟨hYu', hYi'⟩ := Evolution.inverse_of_near (z₀.2.2 i).2.1 (z.2.2 i).2.1
      (Evolution.Tower.γL F r₀ i / 2)
      (by linarith) hYu hYi
    (hdY.trans
      (by rw [show 1 / (2 * (Evolution.Tower.γL F r₀ i / 2)) =
           1 / Evolution.Tower.γL F r₀ i by ring]; exact hr2))
  obtain ⟨hYRu', hYRi'⟩ := Evolution.inverse_of_near (z₀.2.2 i).2.2 (z.2.2 i).2.2 (R / 2)
      (by linarith) hYRu hYRi
    (hdYR.trans (by rw [show 1 / (2 * (R / 2)) = 1 / R by ring]; exact hrρ.trans hρR'))
  have hnX : ‖(z.2.2 i).1‖ ≤ R := by
    have := norm_sub_norm_le (z.2.2 i).1 (z₀.2.2 i).1; linarith [hrρ.trans hρR]
  have hnY : ‖(z.2.2 i).2.1‖ ≤ Evolution.Tower.γL F r₀ i := by
    have := norm_sub_norm_le (z.2.2 i).2.1 (z₀.2.2 i).2.1; linarith
  have hnYR : ‖(z.2.2 i).2.2‖ ≤ R := by
    have := norm_sub_norm_le (z.2.2 i).2.2 (z₀.2.2 i).2.2; linarith [hrρ.trans hρR]
  refine ⟨hnX, hYu', hnY.trans (hγ i),
      (by linarith [hYi', hγ i] : ‖Ring.inverse (z.2.2 i).2.1‖ ≤ γ), hYRu', hnYR,
    by linarith [hYRi'], fun hik x hx ↦ ?_, ?_, hnY, by linarith [hYi']⟩
  · refine stepFacts_suppliers_aux_grad_pert (hCp i) _ _ x hx hc (hgrad hik x hx) ?_
    calc 5 * (Cp i + 1) * ‖(z.2.2 i).1 - (z₀.2.2 i).1‖ ≤ 5 * (Cp i + 1) * r :=
          mul_le_mul_of_nonneg_left hdX (by have := hCp0 i; positivity)
      _ ≤ Real.sqrt c := by rwa [le_div_iff₀ (by have := hCp0 i; positivity), mul_comm] at hr3
  · have := (Evolution.linVec_sub_le (z.2.2 i).1 (z₀.2.2 i).1).1
    have h2 := norm_sub_norm_le (Analysis.Poly.linVec (z₀.2.2 i).1)
        (Analysis.Poly.linVec (z.2.2 i).1)
    rw [norm_sub_rev] at h2
    linarith [hrρ.trans hρc]

/-- The drive records give a positive cross component of the child's wave vector against the
parent's. -/
theorem stepFacts_suppliers_aux_sd_level {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {s : ℝ} (h : StageDrive T T' k s) :
    0 < inner ℝ (perp (T'.xiN (k + 1) s)) (T'.xiN k s) := by cas

/-- A bound on the stirrer angle and the base vorticity before `t k`, uniform over all partial runs.
-/
private theorem stepFacts_suppliers_aux_b_steer_bound {κ : ℝ} {Pr : Profiles}
    {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k) :
    ∃ Bψ : ℝ, 0 ≤ Bψ ∧ ∀ (c : ControlMember flatScheme) (T' : TowerData κ Pr) (βnext t₁ : ℝ),
      IsPartialRun T T' k c βnext t₁ → ∀ s ∈ Icc 0 (T.t k), |T'.ψ s| ≤ Bψ ∧ |T'.Om0 s| ≤ Bψ := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hSR.S9_smooth.continuousOn)
  have hA0 : 0 < T.base.A0 := lt_of_lt_of_le one_pos T.base.A0_ge
  refine ⟨max (max C 0) (κ * T.base.A0 * T.t k), le_max_of_le_left (le_max_right _ _), ?_⟩
  intro c T' βnext t₁ hrun s hs
  have hag := stepFacts_suppliers_aux_pr_agrees hrun
  constructor
  · rw [hag.control s hs.2]
    have := hC s hs
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  · refine le_trans ?_ (le_max_right _ _)
    unfold TowerData.Om0
    rw [hag.base]
    have hint : |∫ τ in (0 : ℝ)..s, Real.sin (T'.ψ τ)| ≤ s := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s) (C := 1)
        (f := fun τ ↦ Real.sin (T'.ψ τ)) (fun x _ ↦ by
          rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1, one_mul] at h
      exact h
    rw [abs_mul, abs_of_pos (mul_pos hκ hA0)]
    calc κ * T.base.A0 * |∫ τ in (0 : ℝ)..s, Real.sin (T'.ψ τ)| ≤ κ * T.base.A0 * s :=
          mul_le_mul_of_nonneg_left hint (mul_pos hκ hA0).le
      _ ≤ κ * T.base.A0 * T.t k := mul_le_mul_of_nonneg_left hs.2 (mul_pos hκ hA0).le

/-- The state at stage `k` forces `κ > 0`. -/
private theorem stepFacts_suppliers_aux_kappa_pos {κ : ℝ} {Pr : Profiles}
    {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k) :
    0 < κ := by
  by_contra h
  have hκ : κ ≤ 0 := le_of_not_gt h
  have hA0 : 0 ≤ T.base.A0 := by linarith [T.base.A0_ge]
  have h1 : κ * T.base.A0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ hA0
  have h2 := hSR.S7_base
  linarith

/-- A layer with positive tilt has positive park and seed amplitudes, frequency, `γ⋆` and envelope
radius. -/
private theorem stepFacts_suppliers_aux_layer_pos (p : LayerParams) (hψ : 0 < p.psi0) :
    0 < p.thetaPark ∧ 0 < p.thetaSeed ∧ 0 < p.N ∧ 0 < p.gammaStar ∧ 0 < p.ell := by
  have hN : 0 < p.N := p.N_pos
  refine ⟨?_, ?_, hN, ?_, ?_⟩
  · unfold LayerParams.thetaPark; exact Real.rpow_pos_of_pos hN _
  · unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hN _
  · unfold LayerParams.gammaStar; exact div_pos (by norm_num) hψ
  · unfold LayerParams.ell; exact Real.rpow_pos_of_pos hN _

/-- The radii `r₀` of the tower region chosen from `kinr0` and the child's a priori bounds are
positive, and the resulting `γL` is positive, equal to `2 γ⋆` for the built layers and at least
`2 e^(KD Tlen)` for the child. -/
private theorem stepFacts_suppliers_aux_r0_facts {κ : ℝ} {Pr : Profiles}
    {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    (βnext KD Tlen : ℝ) (r₀ : Fin (k + 1) → ℝ)
    (hr₀def : r₀ = fun i : Fin (k + 1) ↦
      if i.val + 1 ≤ k then kinr0 (Evolution.Tower.Pnorm T k βnext (i.val + 1))
      else max (kinr0 (Evolution.Tower.pNorm βnext))
            (2 * (Evolution.Tower.pNorm βnext).ell * (2 * Real.exp (KD * Tlen)) ^ 2)) :
    (∀ i, 0 < r₀ i) ∧
    (∀ i : Fin (k + 1), i.val + 1 ≤ k → r₀ i = kinr0 (T.P (i.val + 1))) ∧
    (∀ Te, ∀ i, 0 < Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i) ∧
    (∀ Te, ∀ i : Fin (k + 1), i.val = k → 2 * Real.exp (KD * Tlen) ≤
      Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i) ∧
    (∀ Te, ∀ i : Fin (k + 1), i.val + 1 ≤ k →
      Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i =
        2 * (T.P (i.val + 1)).gammaStar) := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  have hellN : ∀ p : LayerParams, 0 < p.ell := fun p ↦ by
    unfold LayerParams.ell LayerParams.N; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hPn : ∀ i : Fin (k + 1), i.val + 1 ≤ k → Evolution.Tower.Pnorm T k βnext (i.val + 1) =
      T.P (i.val + 1) := fun i hi ↦ by
    unfold Evolution.Tower.Pnorm; rw [ite_eq_left hi]
  have hPc : ∀ i : Fin (k + 1), ¬ i.val + 1 ≤ k → Evolution.Tower.Pnorm T k βnext (i.val + 1) =
      Evolution.Tower.pNorm βnext := fun i hi ↦ by
    unfold Evolution.Tower.Pnorm; rw [ite_eq_right hi]
  have heq : ∀ i : Fin (k + 1), i.val + 1 ≤ k → r₀ i = kinr0 (T.P (i.val + 1)) := fun i hi ↦ by
    grind
  have hkin_pos : ∀ i : Fin (k + 1), i.val + 1 ≤ k → 0 < kinr0 (T.P (i.val + 1)) := fun i hi ↦ by
    have hψ := stepFacts_suppliers_aux_psi0_prefix_pos hSR (i.val + 1) (by omega) hi
    obtain ⟨-, -, -, hγ, hℓ⟩ := stepFacts_suppliers_aux_layer_pos (T.P (i.val + 1)) hψ
    unfold kinr0; positivity
  have hpos : ∀ i, 0 < r₀ i := by
    intro i
    by_cases hi : i.val + 1 ≤ k
    · rw [heq i hi]; exact hkin_pos i hi
    · rw [hr₀def]; simp only; rw [ite_eq_right hi]
      exact lt_max_of_lt_right (by have := hellN (Evolution.Tower.pNorm βnext); positivity)
  have hγLpos : ∀ Te, ∀ i, 0 < Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i :=
    fun Te i ↦ by
    unfold Evolution.Tower.γL
    exact Real.sqrt_pos.2 (div_pos (hpos i)
        (by have := hellN ((Evolution.Tower.frameOf T k βnext Te).P (i.val + 1)); positivity))
  refine ⟨hpos, heq, hγLpos, fun Te i hi ↦ ?_, fun Te i hi ↦ ?_⟩
  · have hnk : ¬ i.val + 1 ≤ k := by omega
    unfold Evolution.Tower.γL
    change 2 * Real.exp (KD * Tlen) ≤
        Real.sqrt (r₀ i / (2 * (Evolution.Tower.Pnorm T k βnext (i.val + 1)).ell))
    rw [hPc i hnk]
    have hℓ := hellN (Evolution.Tower.pNorm βnext)
    have hsq : (2 * Real.exp (KD * Tlen)) ^ 2 ≤ r₀ i / (2 * (Evolution.Tower.pNorm βnext).ell) := by
      rw [le_div_iff₀ (by positivity), hr₀def]
      simp only
      rw [ite_eq_right hnk]
      calc (2 * Real.exp (KD * Tlen)) ^ 2 * (2 * (Evolution.Tower.pNorm βnext).ell)
          = 2 * (Evolution.Tower.pNorm βnext).ell * (2 * Real.exp (KD * Tlen)) ^ 2 := by ring
        _ ≤ _ := le_max_right _ _
    calc 2 * Real.exp (KD * Tlen) =
          Real.sqrt ((2 * Real.exp (KD * Tlen)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hsq
  · unfold Evolution.Tower.γL
    change Real.sqrt (r₀ i / (2 * (Evolution.Tower.Pnorm T k βnext (i.val + 1)).ell)) = _
    rw [hPn i hi, heq i hi]
    have hψ := stepFacts_suppliers_aux_psi0_prefix_pos hSR (i.val + 1) (by omega) hi
    obtain ⟨-, -, -, hγ, hℓ⟩ := stepFacts_suppliers_aux_layer_pos (T.P (i.val + 1)) hψ
    unfold kinr0
    rw [show 8 * (T.P (i.val + 1)).gammaStar ^ 2 * (T.P (i.val + 1)).ell /
        (2 * (T.P (i.val + 1)).ell) =
      (2 * (T.P (i.val + 1)).gammaStar) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)

/-- With those radii every `γL` is at least `1`. -/
private theorem stepFacts_suppliers_aux_r0_gammaL_one {κ : ℝ} {Pr : Profiles}
    {T : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    (βnext KD Tlen : ℝ) (hKT : 0 ≤ KD * Tlen) (r₀ : Fin (k + 1) → ℝ)
    (hr₀def : r₀ = fun i : Fin (k + 1) ↦
      if i.val + 1 ≤ k then kinr0 (Evolution.Tower.Pnorm T k βnext (i.val + 1))
      else max (kinr0 (Evolution.Tower.pNorm βnext))
            (2 * (Evolution.Tower.pNorm βnext).ell * (2 * Real.exp (KD * Tlen)) ^ 2))
    (hψle : ∀ m, 1 ≤ m → m ≤ k → T.psi0 m ≤ 1 / 100) :
    ∀ Te, ∀ i, 1 ≤ Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  obtain ⟨-, -, -, hch, hbuilt⟩ := stepFacts_suppliers_aux_r0_facts hSR βnext KD Tlen r₀ hr₀def
  intro Te i
  by_cases hi : i.val + 1 ≤ k
  · rw [hbuilt Te i hi]
    have hψ := stepFacts_suppliers_aux_psi0_prefix_pos hSR (i.val + 1) (by omega) hi
    have hle := hψle (i.val + 1) (by omega) hi
    unfold TowerData.psi0 at hψ hle
    unfold LayerParams.gammaStar
    have : 1 ≤ 10 / (T.P (i.val + 1)).psi0 := by rw [le_div_iff₀ hψ]; linarith
    linarith
  · have hik : i.val = k := by have h1 : i.val ≤ k := Nat.lt_succ_iff.1 i.is_lt; omega
    have h := hch Te i hik
    have : 1 ≤ 2 * Real.exp (KD * Tlen) := by have := Real.one_le_exp hKT; linarith
    exact this.trans h

/-- A partial run uses the scheduled steering for the child. -/
theorem stepFacts_suppliers_aux_pr_steer {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t₁ : ℝ}
    (h : IsPartialRun T T' k c βnext t₁) : (T'.P (k + 1)).steer = T.steerSched (k + 1) := h.2.2.1

/-- After its manoeuvre starts, a partial run has the child's units and a reference angle, an
excursion and a tilt path that realise the flat scheme. -/
theorem stepFacts_suppliers_aux_pr_man {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t₁ : ℝ}
    (h : IsPartialRun T T' k c βnext t₁) : T'.manStart (k + 1) ≤ t₁ → (T'.P (k + 1)).aPrev =
      T'.frakAman k ∧
    ∃ ψref pe C : ℝ → ℝ, ∃ SD : ℝ, ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) t₁) t') ∧
      flatScheme.IsExcursion (T'.psi0 (k + 1)) c.D pe C SD ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, C (T'.slow k t') = T'.childC k t' ∧
        T'.ψ t' = ψref t' + pe (T'.slow k t')) := h.2.2.2.2.2.2.2.2.2.2.2.2.1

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

/-- A partial run has the parent's flat value and rate of `T`. -/
theorem stepFacts_suppliers_aux_aflat_eq {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hmono : T.t (k - 1) ≤ T.t k) (hrun : IsPartialRun T T' k c βnext t₁) :
    T'.Aflat k = T.Aflat k ∧ T'.sigmaFlat k = T.sigmaFlat k := by
  have hag := stepFacts_suppliers_aux_pr_agrees hrun
  have hAf : T'.Aflat k = T.Aflat k := by
    unfold TowerData.Aflat TowerData.Agrad TowerData.xi TowerData.xiN TowerData.Theta
        TowerData.growth
      TowerData.ramp TowerData.N TowerData.tIn
    have ht : ∀ m, m ≤ k → T'.t m = T.t m := fun m hm ↦ (hag.times m hm).1
    have hP : ∀ m, m ≤ k → T'.P m = T.P m := fun m hm ↦ (hag.params m hm).1
    have hX : T'.X k (T.t k) = T.X k (T.t k) := (hag.fields k le_rfl (T.t k) le_rfl).2.2.2
    have hR : T'.Rhat k (T.t k) (T.t (k - 1)) = T.Rhat k (T.t k) (T.t (k - 1)) :=
      (hag.kin k le_rfl _ hmono _ le_rfl).2
    have hψ : T'.ψ (T.t k) = T.ψ (T.t k) := hag.control _ le_rfl
    rw [ht k le_rfl, ht (k - 1) (Nat.sub_le k 1), hag.base, hX, hR, hψ, hP k le_rfl]
    split_ifs with h0 h1 <;> first | rfl | (rw [hP (k - 1) (Nat.sub_le k 1)])
  exact ⟨hAf, by unfold TowerData.sigmaFlat; rw [hAf]⟩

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

/-- The slow rate of a partial run compared with `psi0 sigmaFlat` and with the scheduled rates at
the two ends of the gradient window. -/
theorem stepFacts_suppliers_aux_clock_alg {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ) (hκ : 0 < κ)
    (hsteer : 0 < T.steerSched (k + 1)) (hAflat : 0 < T.Aflat k) (hmono : T.t (k - 1) ≤ T.t k)
    (hrun : IsPartialRun T T' k c βnext t₁) (hms : T'.manStart (k + 1) ≤ t₁)
    (hwin : Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad k (T'.manStart (k + 1)) / T'.Aflat k ∧
      T'.Agrad k (T'.manStart (k + 1)) / T'.Aflat k ≤ Real.exp 0.123) :
    T'.psi0 (k + 1) * T'.sigmaFlat k ≤ Real.exp (5e-7) * T'.varpiS k ∧
      (T.steerSched (k + 1) * (κ * Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ^ (1 / 6 : ℝ)) ≤
        T'.varpiS k ∧ T'.varpiS k ≤
        (T.steerSched (k + 1) * (κ * Real.exp 0.123 * T.Aflat k) ^ (1 / 6 : ℝ)) ∧
        0 < T'.varpiS k := by
  obtain ⟨hAf, hσf⟩ := stepFacts_suppliers_aux_aflat_eq T T' k c βnext t₁ hmono hrun
  exact varpiS_bounds_of_window T T' k hκ hsteer hAflat hAf hσf
      ((stepFacts_suppliers_aux_pr_man hrun) hms).1
    (stepFacts_suppliers_aux_pr_steer hrun) hwin

/-- The a priori length of a partial run that has not landed: it ends by
`t k + 1.09 / sigmaFlat (k - 1) + 3.7 / varpi`, and its manoeuvre uses at most slow time `3.7`. -/
theorem stepFacts_suppliers_aux_apriori_core {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T T' : TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (hk : 1 ≤ k) (hmono : T.t (k - 1) ≤ T.t k) (hκ : 0 < κ) (c : ControlMember flatScheme) (t : ℝ)
    (hsteer : 0 < T.steerSched (k + 1)) (hAflat : 0 < T.Aflat k)
    (hkt : T.t k ≤ t) (hrun : IsPartialRun T T' k c βnext t)
    (hrec : ∀ s ∈ Ico (T.t k) t, StageRecords Cg Cε T T' k s)
    (hnl : Evolution.Tower.NotLandedBefore T' k c t)
    (hdich : ∀ t' ∈ Ico (T'.manStart (k + 1)) t, 0 < T'.varpiS k →
      (∀ s' ∈ Icc 0 (T'.slow k t'),
        overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) < 1) ∨
        (∃ sv, Evolution.Tower.Crossed T' k sv ∧ T'.ofSlow k sv ≤ t')) :
    t ≤ T.t k + 1.09 / T.sigmaFlat (k - 1) +
      3.7 / (T.steerSched (k + 1) * (κ * Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ^ (1 / 6 : ℝ)) ∧
      (T'.manStart (k + 1) ≤ t → T'.varpiS k * (t - T'.manStart (k + 1)) ≤ 3.7) := by
  have hlt : T.t k < T'.manStart (k + 1) := stepFacts_suppliers_aux_pr_lt hrun
  have hminpos :
      0 < (T.steerSched (k + 1) * (κ * Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ^ (1 / 6 : ℝ)) := by
    positivity
  set B := T.t k + 1.09 / T.sigmaFlat (k - 1) with hB
  have hBk : T.t k ≤ B := by
    have : 0 ≤ 1.09 / T.sigmaFlat (k - 1) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    linarith
  have hwin : ∀ s ∈ Ico (T.t k) t, s < T'.manStart (k + 1) → s ≤ B :=
    fun s hs hsm ↦ stepFacts_suppliers_aux_sd_win (hrec s hs).2.1 hk hsm
  have hsup : ∀ u, T.t k ≤ u → u ≤ t → u ≤ T'.manStart (k + 1) → u ≤ B := by
    intro u _ hut hum
    by_contra h; push Not at h
    set s := max (T.t k) ((B + u) / 2)
    have hs1 : T.t k ≤ s := le_max_left _ _
    have hs2 : s < u := max_lt (lt_of_le_of_lt hBk h) (by linarith)
    have := hwin s ⟨hs1, lt_of_lt_of_le hs2 hut⟩ (lt_of_lt_of_le hs2 hum)
    have : (B + u) / 2 ≤ s := le_max_right _ _
    linarith
  by_cases hms : T'.manStart (k + 1) ≤ t
  swap
  · push Not at hms
    have h1 := hsup t hkt le_rfl hms.le
    have h2 :
        0 ≤ 3.7 / (T.steerSched (k + 1) * (κ * Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ^ (1 / 6 : ℝ)) :=
      div_nonneg (by norm_num) hminpos.le
    exact ⟨by linarith, fun h ↦ absurd h (not_le.mpr hms)⟩
  have hmsB : T'.manStart (k + 1) ≤ B := hsup _ hlt.le hms le_rfl
  rcases hms.lt_or_eq with hmslt | hmseq
  swap
  · refine ⟨?_, fun _ ↦ by rw [hmseq, sub_self, mul_zero]; norm_num⟩
    have h2 :
        0 ≤ 3.7 / (T.steerSched (k + 1) * (κ * Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ^ (1 / 6 : ℝ)) :=
      div_nonneg (by norm_num) hminpos.le
    rw [← hmseq]; linarith
  set u₀ := (T'.manStart (k + 1) + t) / 2 with hu₀
  have hwinA :=
    stepFacts_suppliers_aux_sc_window (hrec u₀ ⟨by rw [hu₀]; linarith, by rw [hu₀]; linarith⟩).1
        (T'.manStart (k + 1))
    ⟨hlt.le, by rw [hu₀]; linarith⟩
  obtain ⟨-, hϖmin, -, hϖpos⟩ :=
    stepFacts_suppliers_aux_clock_alg T T' k c βnext t hκ hsteer hAflat hmono hrun hms hwinA
  have hslow_eq : ∀ u, T'.slow k u = T'.varpiS k * (u - T'.manStart (k + 1)) := by
    intro u; unfold TowerData.slow TowerData.varpiS; ring
  have hofSlow_slow : ∀ s, T'.slow k (T'.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold TowerData.ofSlow
    rw [show T'.manStart (k + 1) + s / T'.varpiS k - T'.manStart (k + 1) = s / T'.varpiS k by ring,
      mul_div_cancel₀ _ hϖpos.ne']
  have hmon : ∀ s s', s ≤ s' → T'.ofSlow k s ≤ T'.ofSlow k s' := by
    intro s s' hss'; unfold TowerData.ofSlow
    have := div_le_div_of_nonneg_right hss' hϖpos.le; linarith
  have h0 : T'.ofSlow k 0 = T'.manStart (k + 1) := by unfold TowerData.ofSlow; simp
  have hcross : ∀ u ∈ Ico (T.t k) t, T'.manStart (k + 1) ≤ u →
      (∀ s' ∈ Icc 0 (T'.slow k u),
        overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) < 1) →
      T'.slow k u ≤ 2.1 := fun u hu hum hno ↦
        stepFacts_suppliers_aux_sd_cross (hrec u hu).2.1 hum hno
  have hsv21 : ∀ sv, Evolution.Tower.Crossed T' k sv → T'.ofSlow k sv ≤ t → sv ≤ 2.1 := by
    intro sv hsv hsvt
    by_contra h; push Not at h
    set s' := (2.1 + sv) / 2 with hs'
    have hs'lt : s' < sv := by linarith
    have hs'pos : 0 ≤ s' := by linarith [hsv.1]
    have hums : T'.manStart (k + 1) ≤ T'.ofSlow k s' := by
      have := hmon 0 s' hs'pos; rwa [h0] at this
    have hult : T'.ofSlow k s' < t := by
      have : T'.ofSlow k s' < T'.ofSlow k sv := by
        unfold TowerData.ofSlow; have := div_lt_div_of_pos_right hs'lt hϖpos; linarith
      linarith
    have hno : ∀ s'' ∈ Icc 0 (T'.slow k (T'.ofSlow k s')),
        overTilt (T'.psi0 (k + 1)) (flatControl s'') (T'.childC k (T'.ofSlow k s'')) < 1 := by
      intro s'' hs''; rw [hofSlow_slow] at hs''
      exact hsv.2.1 s'' ⟨hs''.1, lt_of_le_of_lt hs''.2 hs'lt⟩
    have := hcross _ ⟨hlt.le.trans hums, hult⟩ hums hno
    rw [hofSlow_slow] at this; linarith
  have hslow : T'.varpiS k * (t - T'.manStart (k + 1)) ≤ 3.7 := by
    have hDhi : c.D ≤ 1.6 := by have := c.le; simp only [flatScheme] at this; linarith
    by_cases hcr : ∃ t' ∈ Ico (T'.manStart (k + 1)) t, ∃ sv, Evolution.Tower.Crossed T' k sv ∧
        T'.ofSlow k sv ≤ t'
    · obtain ⟨t', ht', sv, hsv, hsvt'⟩ := hcr
      have h1 := hsv21 sv hsv (hsvt'.trans ht'.2.le)
      have h2 := hnl sv hsv
      have : T'.varpiS k * (T'.ofSlow k (sv + c.D) - T'.manStart (k + 1)) = sv + c.D := by grind
      nlinarith
    · push Not at hcr
      have hle : ∀ t' ∈ Ico (T'.manStart (k + 1)) t, T'.slow k t' ≤ 2.1 := by
        intro t' ht'
        rcases hdich t' ht' hϖpos with hno | ⟨sv, hsv, hsvt'⟩
        · exact hcross t' ⟨hlt.le.trans ht'.1, ht'.2⟩ ht'.1 hno
        · exact absurd hsvt' (not_le.mpr (hcr t' ht' sv hsv))
      have hcl : IsClosed {t' | T'.slow k t' ≤ 2.1} := by
        have hc : Continuous (T'.slow k) := by
          have : T'.slow k = fun u ↦ T'.varpiS k * (u - T'.manStart (k + 1)) := funext hslow_eq
          rw [this]; fun_prop
        exact isClosed_le hc continuous_const
      have hmem : t ∈ closure (Ico (T'.manStart (k + 1)) t) := by
        rw [closure_Ico hmslt.ne]; exact ⟨hms, le_rfl⟩
      have := (hcl.closure_subset_iff.mpr (fun t' ht' ↦ hle t' ht')) hmem
      rw [Set.mem_ofPred_eq, hslow_eq] at this; linarith
  refine ⟨?_, fun _ ↦ hslow⟩
  have ht_eq : t = T'.manStart (k + 1) + T'.varpiS k * (t - T'.manStart (k + 1)) / T'.varpiS k := by
    cas
  have h1 : T'.varpiS k * (t - T'.manStart (k + 1)) / T'.varpiS k ≤
      3.7 / (T.steerSched (k + 1) * (κ * Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ^ (1 / 6 : ℝ)) :=
    (div_le_div_of_nonneg_right hslow hϖpos.le).trans
      (div_le_div_of_nonneg_left (by norm_num) hminpos hϖmin)
  linarith

/-- The a priori length bound of `stepFacts_suppliers_aux_apriori_core`, stated with
`NotLandedBefore`. -/
private theorem stepFacts_suppliers_aux_apriori {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T T' : TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (hk : 1 ≤ k) (hmono : T.t (k - 1) ≤ T.t k) (hκ : 0 < κ) (c : ControlMember flatScheme) (t : ℝ)
    (hsteer : 0 < T.steerSched (k + 1)) (hAflat : 0 < T.Aflat k)
    (hkt : T.t k ≤ t) (hrun : IsPartialRun T T' k c βnext t)
    (hrec : ∀ s ∈ Icc (T.t k) t, StageRecords Cg Cε T T' k s)
    (hnl : Evolution.Tower.NotLandedBefore T' k c t)
    (hψ : T'.manStart (k + 1) ≤ t → 0 < T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) < Real.pi / 2) :
    t ≤ T.t k + 1.09 / T.sigmaFlat (k - 1) +
      3.7 / (T.steerSched (k + 1) * (κ * Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ^ (1 / 6 : ℝ)) ∧
      (T'.manStart (k + 1) ≤ t → T'.varpiS k * (t - T'.manStart (k + 1)) ≤ 3.7) := by
  refine stepFacts_suppliers_aux_apriori_core Cg Cε T T' k βnext hk hmono hκ c t hsteer hAflat hkt
      hrun (fun s hs ↦ hrec s ⟨hs.1, hs.2.le⟩) hnl ?_
  intro t' ht' hϖ
  have hmst : T'.manStart (k + 1) ≤ t := ht'.1.trans ht'.2.le
  obtain ⟨hψ0, hψ1⟩ := hψ hmst
  exact Evolution.Tower.cross_dichotomy T T' k hk βnext c t hrun hmono hψ0 hψ1 hϖ t'
      ⟨ht'.1, ht'.2.le⟩
    (fun t'' ht'' ↦
      (stepFacts_suppliers_aux_sd_level (hrec t'' ⟨ht''.1, ht''.2.trans ht'.2.le⟩).2.1).ne')

set_option maxHeartbeats 800000 in
-- 543580 heartbeats: 19 `linarith`, 16 `positivity`; 372-line proof, 17-line statement
/-- Every partial run of the tower that starts at `t k` supplies the step facts
`Evolution.Tower.StepFacts` with step constants `ΓOf Te` that are uniform in the era length `Te`. -/
theorem stepFacts_suppliers {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ) (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (βnext : ℝ)
    (Dlo Dhi : ℝ) (hD : flatScheme.u0 ≤ Dlo) (hSR : T.StateRed k)
    (hthr : ∀ m, 1 ≤ m → m ≤ k → AbsExplicit (T.P m).β (Cg (T.P m).β) (T.P m).N) :
    ∃ ΓOf : ℝ → Evolution.Tower.StepConsts k, StepConstsUniform k ΓOf ∧
      (∀ (c : ControlMember flatScheme) (T' : TowerData κ Pr) (t₁ Te : ℝ), Dlo ≤ c.D →
        c.D ≤ Dhi → T.t k < t₁ →
        IsPartialRun T T' k c βnext t₁ → T'.BaseOK → (T'.bg (k + 1) t₁).WellFormed →
        1 ≤ (T'.bg (k + 1) t₁).Aflat →
        (∀ s ∈ Icc (T.t k) t₁, StageRecords Cg Cε T T' k s) →
        Evolution.Tower.NotLandedBefore T' k c t₁ →
        t₁ + (ΓOf Te).r ≤ Te → Evolution.Tower.StepFacts T T' k βnext c t₁ (ΓOf Te)) ∧
      (T.State Cg k → T.SelfRun k → T.BaseOK →
        ∀ (c : ControlMember flatScheme) (T' : TowerData κ Pr) (Te : ℝ), Dlo ≤ c.D → c.D ≤ Dhi →
        IsPartialRun T T' k c βnext (T.t k) → T'.BaseOK → 1 ≤ (T'.bg (k + 1) (T.t k)).Aflat →
        T.t k + (ΓOf Te).r ≤ Te → Evolution.Tower.StepFacts T T' k βnext c (T.t k) (ΓOf Te)) := by
  have hκ : 0 < κ := stepFacts_suppliers_aux_kappa_pos hSR
  have hA : 0 < T.Aflat k := stepFacts_suppliers_aux_Aflat_pos hSR k le_rfl
  have hθ : 0 < T.steerSched (k + 1) :=
    stepFacts_suppliers_aux_steerSched_pos hSR (k + 1) (by omega) le_rfl
  have hψk : 0 < T.psi0 k := stepFacts_suppliers_aux_psi0_prefix_pos hSR k hk le_rfl
  obtain ⟨hΘp, hΘs, hNk, hγs, -⟩ := stepFacts_suppliers_aux_layer_pos (T.P k) hψk
  have hNk' : 0 < T.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T k
  have hσ0 : ∀ i, 0 ≤ T.sigmaFlat i := fun i ↦ by
    unfold TowerData.sigmaFlat; exact Real.sqrt_nonneg _
  set aLo : ℝ := κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k) with haLo
  set aHi : ℝ := κ * (Real.exp 0.123 * T.Aflat k) with haHi
  have haLo0 : 0 < aLo := by positivity
  have haLH : aLo ≤ aHi := by
    have : Real.exp (-(1e-6 : ℝ)) ≤ Real.exp 0.123 := Real.exp_le_exp.2 (by norm_num)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hA.le) hκ.le
  have haHi0 : 0 < aHi := haLo0.trans_le haLH
  set Tlen : ℝ := 1.09 / T.sigmaFlat (k - 1) +
    3.7 / (T.steerSched (k + 1) * (κ * Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ^ (1 / 6 : ℝ)) with hTlen
  have hTlen0 : 0 ≤ Tlen := by
    have h1 : 0 ≤ 1.09 / T.sigmaFlat (k - 1) := div_nonneg (by norm_num) (hσ0 _)
    have h3 :
        0 ≤
        3.7 / (T.steerSched (k + 1) * (κ * Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ^ (1 / 6 : ℝ)) := by
      positivity
    linarith
  set KD : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), (3.3 + |T.epsJ Cε i|) * T.sigmaFlat i with hKD
  set KG : ℝ := ∑ i ∈ Finset.range (k + 1),
      (1 + |T.epsJ Cε i|) * (Real.exp 0.123 * T.Aflat i) with hKG
  have hKD0 : 0 ≤ KD := by
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1), (3.3 + |T.epsJ Cε i|) * T.sigmaFlat i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (hσ0 i)
    linarith
  set cst : ℝ := min (1 / 16) (Real.exp (-(KD * Tlen)) * Real.sqrt 2 / 2) with hcst
  have hcst0 : 0 < cst := lt_min (by norm_num) (by positivity)
  have hc8 : 2 * cst ≤ 1 / 8 := by
    have := min_le_left (1 / 16 : ℝ) (Real.exp (-(KD * Tlen)) * Real.sqrt 2 / 2); linarith
  have hcch : 2 * cst ≤ Real.exp (-(KD * Tlen)) * Real.sqrt 2 := by grind
  have hKG0 : 0 ≤ KG := Finset.sum_nonneg fun i hi ↦
      mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le
    (stepFacts_suppliers_aux_Aflat_pos hSR i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).le)
  obtain ⟨KU, hKU0, hKUall⟩ : ∃ KU : ℝ, 0 ≤ KU ∧
      ∀ (c : ControlMember flatScheme) (T' : TowerData κ Pr) (t₁ : ℝ),
      T.t k < t₁ → IsPartialRun T T' k c βnext t₁ → T'.BaseOK →
      (∀ s ∈ Icc (T.t k) t₁, StageRecords Cg Cε T T' k s) →
      t₁ - T.t k ≤ Tlen → ∀ t ∈ Icc (T.t k) t₁, ∀ (q : Fin 2) (a b : ℕ), a + b ≤ (T'.P (k + 1)).M →
        |Analysis.mixedPartial a b (fun x ↦ (T'.bg (k + 1) t₁).U t x q) 0| ≤ KU := by
    exact stepFacts_suppliers_aux_hKU_a Cg Cε T k hk βnext Tlen hSR hthr
  obtain ⟨Bψ, hBψ0, hBψ⟩ := stepFacts_suppliers_aux_b_steer_bound (k := k) hSR
  set r₀ : Fin (k + 1) → ℝ :=
    fun i ↦ if i.val + 1 ≤ k then kinr0 (Evolution.Tower.Pnorm T k βnext (i.val + 1))
    else max (kinr0 (Evolution.Tower.pNorm βnext))
          (2 * (Evolution.Tower.pNorm βnext).ell * (2 * Real.exp (KD * Tlen)) ^ 2) with hr₀
  set F0 : Evolution.Tower.Frame := Evolution.Tower.frameOf T k βnext 0 with hF0
  obtain ⟨hr₀pos, hr₀eq, hγLpos, hγch, hγLeq⟩ :=
    stepFacts_suppliers_aux_r0_facts hSR βnext KD Tlen r₀ hr₀
  have hKT : 0 ≤ KD * Tlen := mul_nonneg hKD0 hTlen0
  set γ : ℝ := 1 + ∑ i : Fin (k + 1), |Evolution.Tower.γL F0 r₀ i| with hγdef
  have hγL_le : ∀ Te, ∀ i, Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i ≤ γ := by
    intro Te i
    change Evolution.Tower.γL F0 r₀ i ≤ γ
    have h1 : |Evolution.Tower.γL F0 r₀ i| ≤ ∑ j : Fin (k + 1), |Evolution.Tower.γL F0 r₀ j| :=
      Finset.single_le_sum (f := fun j ↦ |Evolution.Tower.γL F0 r₀ j|) (fun j _ ↦ abs_nonneg _)
        (Finset.mem_univ i)
    rw [hγdef]
    linarith [le_abs_self (Evolution.Tower.γL F0 r₀ i)]
  have hγ1 : 1 ≤ γ := by
    have : 0 ≤ ∑ i : Fin (k + 1), |Evolution.Tower.γL F0 r₀ i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  set Rg : ℝ := ∑ n ∈ Finset.range (k + 1), |(T.P n).gauge (Cg (T.P n).β)| with hRg
  set Rch : ℝ := (T.bg (k + 1) (T.t k)).Aflat with hRch
  set Rkin : ℝ := ∑ m ∈ Finset.range (k + 1), |2 * kinR (T.P m) (Cg (T.P m).β)| with hRkin
  set Rψ : ℝ := 2 * (1 / 4 + ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T.psi0Sched j) +
      2 * (3.3 * T.sigmaFlat 0) with hRψ
  set Ra : ℝ :=
    max
        (2 *
          (Real.exp (2 * (((Evolution.Tower.pNorm βnext).M : ℝ) + 1) ^ 2 *
            ((Evolution.Tower.pNorm βnext).M.factorial : ℝ) ^ 2 *
      KU * Tlen) * Real.sqrt 2)) (2 * Real.exp (Real.sqrt (κ * KG) * (KG *
        Real.exp (2 * (KD * Tlen)) / Real.sqrt 2 +
      Real.exp (KD * Tlen) * Real.sqrt 2) * Tlen)) with hRa
  set R : ℝ :=
    max 1
        (max Rg
          (max KG
            (max Rch (max (2 * Bψ) (max (2 * Real.sqrt 2) (max Rkin (max Rψ Ra))))))) with hRdef
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hRg_le : ∀ n, 1 ≤ n → n ≤ k → (T.P n).gauge (Cg (T.P n).β) ≤ R := by
    intro n _ hn
    have h1 : |(T.P n).gauge (Cg (T.P n).β)| ≤ Rg :=
      Finset.single_le_sum (f := fun n ↦ |(T.P n).gauge (Cg (T.P n).β)|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    exact (le_abs_self _).trans (h1.trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hKG_le : KG ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hRch_le : Rch ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hBψ_le : 2 * Bψ ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hR3_le : 2 * Real.sqrt 2 ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))))
  have hRkin_le : Rkin ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
  have hRψ_le : Rψ ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))
  have hRa_le : Ra ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))
  have hRg2_le : ∀ m, 1 ≤ m → m ≤ k → 2 * kinR (T.P m) (Cg (T.P m).β) ≤ R := by
    intro m _ hm
    have h1 : |2 * kinR (T.P m) (Cg (T.P m).β)| ≤ Rkin :=
      Finset.single_le_sum (f := fun m ↦ |2 * kinR (T.P m) (Cg (T.P m).β)|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    exact (le_abs_self _).trans (h1.trans hRkin_le)
  have hRX_le :
      2 *
      (Real.exp (2 * (((Evolution.Tower.pNorm βnext).M : ℝ) + 1) ^ 2 *
        ((Evolution.Tower.pNorm βnext).M.factorial : ℝ) ^ 2 *
      KU * Tlen) * Real.sqrt 2) ≤ R := (le_max_left _ _).trans hRa_le
  have hRR_le : 2 * Real.exp (Real.sqrt (κ * KG) * (KG * Real.exp (2 * (KD * Tlen)) / Real.sqrt 2 +
      Real.exp (KD * Tlen) * Real.sqrt 2) * Tlen) ≤ R := (le_max_right _ _).trans hRa_le
  have hRψ1 : 1 / 4 + ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T.psi0Sched j ≤ R / 2 := by
    rw [hRψ] at hRψ_le
    linarith only [hRψ_le, hσ0 0]
  have hRψ2 : 3.3 * T.sigmaFlat 0 ≤ R / 2 := by
    have : 0 ≤ 1 / 4 + ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T.psi0Sched j := by
      have : 0 ≤ ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T.psi0Sched j := Finset.sum_nonneg fun j hj ↦
        mul_nonneg zero_le_two (le_of_lt (by
          unfold TowerData.psi0Sched
          exact mul_pos (stepFacts_suppliers_aux_steerSched_pos hSR j (Finset.mem_Icc.1 hj).1
              (Finset.mem_Icc.1 hj).2)
            (Real.rpow_pos_of_pos (mul_pos hκ (stepFacts_suppliers_aux_Aflat_pos hSR (j - 1)
              (by have := (Finset.mem_Icc.1 hj).2; omega))) _)))
      linarith
    rw [hRψ] at hRψ_le; linarith
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ > 0, ∀ γ', (∀ i, Evolution.Tower.γL F0 r₀ i ≤ γ') →
      ∀ z₀ ∈ RegionHalf F0 R cst r₀,
      ∀ r, 0 < r → r ≤ ρ → closedBall z₀ r ⊆ Evolution.Tower.Region F0 R γ' cst r₀ := by
    exact stepFacts_suppliers_aux_margin F0 r₀ (lt_of_lt_of_le one_pos hR1) hcst0 (hγLpos 0)
  have hρT : ∀ Te, ∀ γ' : ℝ,
      (∀ i, Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i ≤ γ') →
      ∀ z₀ ∈ RegionHalf (Evolution.Tower.frameOf T k βnext Te) R cst r₀, ∀ r, 0 < r → r ≤ ρ →
        closedBall z₀ r ⊆ Evolution.Tower.Region (Evolution.Tower.frameOf T k βnext Te) R γ' cst
          r₀ := fun _ ↦ hρ
  set ℓa : ℝ := Real.exp (-(KD * Tlen)) * Real.sqrt 2 *
      (Real.exp (-(1e-6 : ℝ)) * T.Aflat k / (2 * (T.P k).thetaPark * T.N k)) /
      Real.sqrt
      (1 +
        (max 1 (7 / (T.steerSched (k + 1) * (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ))))) ^
        2) / 2 with hℓa
  set ℓb : ℝ := Real.sqrt 2 * (3.2 / T.psi0 k) / Real.sqrt (1 + 1 ^ 2) / 2 with hℓb
  have hℓa0 : 0 < ℓa := by positivity
  have hℓb0 : 0 < ℓb := by positivity
  set σH : ℝ :=
    (2 * KD * ((Real.exp (KD * Tlen) * Real.sqrt 2 * (T.P k).gammaStar) /
        (Real.exp (-(KD * Tlen)) * Real.sqrt 2 *
          (Real.exp (-(1e-6 : ℝ)) * T.Aflat k / (2 * (T.P k).thetaPark * T.N k)) /
          Real.sqrt
          (1 +
            (max 1
              (7 / (T.steerSched (k + 1) * (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ))))) ^
            2) / 2)) * (1 + (Real.exp (KD * Tlen) * Real.sqrt 2 * (T.P k).gammaStar) /
        (Real.exp (-(KD * Tlen)) * Real.sqrt 2 *
          (Real.exp (-(1e-6 : ℝ)) * T.Aflat k / (2 * (T.P k).thetaPark * T.N k)) /
          Real.sqrt
          (1 +
            (max 1
              (7 / (T.steerSched (k + 1) * (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ))))) ^
            2) / 2))) / (T.steerSched (k + 1) * (κ * (Real.exp 0.123 * T.Aflat k)) ^
        (-(1 / 3 : ℝ)) * Real.sqrt (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k))) * (4 / 3) +
        7 * (Real.exp (-4) / flatZ) * 2 with hσH
  have hσH0 : 0 ≤ σH := by
    have hZ := ReducedSystem.flatZ_pos
    positivity
  set box : ℝ → Evolution.Tower.PhaseBox := fun Te ↦
    { psiLo := T.steerSched (k + 1) * (2 * (κ * (Real.exp 0.123 * T.Aflat k))) ^ (-(1 / 3 : ℝ)),
       psiHi := T.steerSched (k + 1) * (0.9 * (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k))) ^
       (-(1 / 3 : ℝ)),
      varpiLo := T.steerSched (k + 1) * (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ)) *
          Real.sqrt (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k)),
      varpiHi := T.steerSched (k + 1) * (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k)) ^
          (-(1 / 3 : ℝ)) * Real.sqrt (κ * (Real.exp 0.123 * T.Aflat k)),
      Tera := Te, sigLo := -σH, sigHi := σH, Dlo := Dlo, Dhi := Dhi, Cfloor := 1 / 4, Chi := 9,
      levFloor := min ℓa ℓb / 2,
      TcrossHi :=
        Te + 1 / (T.steerSched (k + 1) * (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ)) *
            Real.sqrt (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k))) } with hboxdef
  have hpsiHi1 : T.steerSched (k + 1) * (0.9 * (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k))) ^
      (-(1 / 3 : ℝ)) ≤ 1 := by
    have h := stepFacts_suppliers_aux_psiHi T k hk hSR (0.9 * Real.exp (-(1e-6 : ℝ)))
      (by have := Real.add_one_le_exp (-(1e-6 : ℝ)); nlinarith)
      (by have := Real.exp_le_one_iff.2
           (show -(1e-6 : ℝ) ≤ 0 by norm_num); nlinarith [Real.exp_pos (-(1e-6 : ℝ))])
    rw [show 0.9 * (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k)) =
        κ * (0.9 * Real.exp (-(1e-6 : ℝ)) * T.Aflat k) by ring]
    exact h.trans (by norm_num)
  have hboxOK : ∀ Te, 0 ≤ Te → (box Te).Valid := by
    intro Te hTe
    have hu0 : flatScheme.u0 = (0.2 : ℝ) := rfl
    exact
      { psi := by
          change 0 < T.steerSched (k + 1) *
              (2 * (κ * (Real.exp 0.123 * T.Aflat k))) ^ (-(1 / 3 : ℝ))
          positivity
        psiHi := hpsiHi1
        varpi := by
          change 0 < T.steerSched (k + 1) * (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ)) *
              Real.sqrt (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k)); positivity
        D := by change 0 < Dlo; rw [hu0] at hD; linarith
        Du0 := by change ReducedSystem.u0 ≤ Dlo; unfold ReducedSystem.u0; rw [hu0] at hD; linarith
        C := by change (0 : ℝ) < 1 / 4; norm_num
        CC := by change (1 / 4 : ℝ) ≤ 9; norm_num
        lev := by change 0 < min ℓa ℓb / 2; positivity
        T := hTe
        sig := by change -σH ≤ σH; linarith
        varpiLoHi := stepFacts_suppliers_aux_varpi_box hθ.le haLo0 haLH
        Tx := le_rfl }
  set ra1 : ℝ := Real.exp (-(KD * Tlen)) * Real.sqrt 2 *
      (Real.exp (-(1e-6 : ℝ)) * T.Aflat k / (2 * (T.P k).thetaPark * T.N k)) /
      Real.sqrt
      (1 +
        (max 1 (7 / (T.steerSched (k + 1) * (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ))))) ^
        2) / (8 * (Real.exp (KD * Tlen) * Real.sqrt 2 + (T.P k).gammaStar + 2))
  set ra2 : ℝ := Real.exp (-(1e-6 : ℝ)) * T.Aflat k /
      ((T.P k).gammaStar * T.N k * (T.P k).thetaSeed) / 2
  set ra3 : ℝ := aLo / (10 * (κ * ((T.P k).thetaSeed * T.N k *
    ((T.P k).gammaStar + 2 + 2 * (2 * (T.P k).thetaPark / (T.P k).thetaSeed)))))
  set ra4 : ℝ := (ℓa / 8) / (2 * (Real.exp (KD * Tlen) * Real.sqrt 2 + (T.P k).gammaStar + 2))
  set ra5 : ℝ :=
    (ℓa ^ 2 / 8) / (2 * (Real.exp (KD * Tlen) * Real.sqrt 2 * (T.P k).gammaStar) *
        (Real.exp (KD * Tlen) * Real.sqrt 2 + (T.P k).gammaStar + 2))
  set rb1 : ℝ := Real.sqrt 2 * (3.2 / T.psi0 k) / Real.sqrt (1 + 1 ^ 2) /
      (8 * (Real.sqrt 2 + 5.7 / T.psi0 k + 2))
  set rb2 : ℝ := Real.exp (T.P k).Λ / 2
  set rb3 : ℝ :=
    aLo / (10 * (κ * ((T.P k).thetaSeed * T.N k * (5.7 / T.psi0 k + 2 + 2 * Real.exp (T.P k).Λ))))
  set r : ℝ :=
    min 1 (min ρ (min ra1 (min ra2 (min ra3 (min ra4 (min ra5 (min rb1 (min rb2 rb3))))))))
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrρ : r ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_a1 : r ≤ ra1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_a2 : r ≤ ra2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_a3 : r ≤ ra3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hr_a4 : r ≤ ra4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hr_a5 : r ≤ ra5 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hr_b1 : r ≤ rb1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))))))
  have hr_b2 : r ≤ rb2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))))))
  have hr_b3 : r ≤ rb3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))))))
  have hSa : 0 < (Real.exp (KD * Tlen) * Real.sqrt 2 + (T.P k).gammaStar + 2) := by positivity
  have hEa : 0 < (Real.exp (KD * Tlen) * Real.sqrt 2 * (T.P k).gammaStar) := by positivity
  refine ⟨fun Te ↦ ⟨R, γ, cst, r₀, r, box Te⟩, ?_, ?_, ?_⟩
  · exact ⟨fun Te Te' ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun Te ↦
        ⟨hr0, fun hTe ↦ ⟨rfl, hboxOK Te hTe⟩⟩⟩
  · intro c T' t₁ Te hD1 hD2 htk hrun hB' hwf hAf1 hrec hnl hroom
    have htk0 : 0 ≤ T.t k := stepFacts_suppliers_aux_t_nonneg hSR k le_rfl
    have hTe : 0 ≤ Te := by linarith
    have hAg := stepFacts_suppliers_aux_pr_agrees hrun
    have hlen : t₁ - T.t k ≤ Tlen := by
      have hap := (stepFacts_suppliers_aux_apriori Cg Cε T T' k βnext hk
        (stepFacts_suppliers_aux_t_mono hSR (k - 1) k (Nat.sub_le k 1) le_rfl) hκ c t₁ hθ hA
          htk.le hrun hrec hnl
        (fun hman ↦ ⟨(stepFacts_suppliers_aux_psi0_pos hSR hk hrun).1,
          lt_of_le_of_lt
            (((stepFacts_suppliers_aux_psi0 Cg Cε T T' k hk c βnext t₁
              hrun hSR hθ hrec hman).1.2).trans
            (stepFacts_suppliers_aux_psiHi_exp T k hk hSR)) (by linarith [Real.pi_gt_three])⟩)).1
      rw [hTlen]; linarith
    have hmemA : ∀ s ∈ Icc 0 t₁, closedBall (Evolution.Tower.historyOf T T' k βnext Te s) r ⊆
        Evolution.Tower.Region (Evolution.Tower.frameOf T k βnext Te) R γ cst r₀ := by
      have hJ1 : ∀ m, 1 ≤ m → m ≤ k →
          ∃ R : RecipeKin κ (T'.P m).M (T'.bg m t₁), T'.IsKinOn m t₁ R ∧ Layer.AmpBound (T'.P m) R ∧
            ∃ K : S4Const, S4Hyp R (T'.P m) K ∧
            GaugeHyp κ (T'.P m) (T'.bg m t₁) K (T'.N (m - 1)) (Cg (T'.P m).β) ∧
              Layer.S4GlobalHyp (T'.bg m t₁) (T'.P m) K :=
                fun m hm1 hm ↦ ((hrec t₁ ⟨htk.le, le_rfl⟩).2.2.1 m hm1 hm).1
      have hKDb : ∀ t ∈ Icc (T.t k) t₁, ‖(T'.bg (k + 1) t₁).D t‖ ≤ KD := fun t ht ↦
        ((stepFacts_suppliers_aux_KDG Cg Cε T T' k hk c βnext t₁ hrun hSR
          hrec (k + 1) le_rfl t ht).1).trans
          (stepFacts_suppliers_aux_KD_dom Cε T k (k + 1) le_rfl)
      have hKGb : ∀ t ∈ Icc (T.t k) t₁, ‖(T'.bg (k + 1) t₁).G t‖ ≤ KG := fun t ht ↦
        (stepFacts_suppliers_aux_KDG Cg Cε T T' k hk c βnext t₁ hrun hSR
          hrec (k + 1) le_rfl t ht).2
      have hψΩa : ∀ u ∈ Icc (T.t k) t₁, |T'.ψ u| ≤ R / 2 ∧ |T'.Om0 u| ≤ R / 2 := fun u hu ↦
        ⟨((stepFacts_suppliers_aux_steer_sizes Cg Cε T T' k hk c βnext t₁
          hrun hSR hrec u hu).1).trans hRψ1,
          ((stepFacts_suppliers_aux_steer_sizes Cg Cε T T' k hk c βnext t₁
            hrun hSR hrec u hu).2).trans hRψ2⟩
      exact stepFacts_suppliers_aux_hmem_a hk hSR hrun htk hJ1 hthr hwf hAf1 hKD0 hKG0
          hKU0 hKDb hKGb hlen
        (hKUall c T' t₁ htk hrun hB' hrec hlen) Te R cst r₀ Bψ ρ γ (hρT Te) (hγL_le Te)
          (hBψ c T' βnext t₁ hrun)
        hψΩa hRg2_le hBψ_le hc8 hr₀eq hRX_le hRR_le (hγch Te) hcch r hr0 hrρ
    have hψle : ∀ m, 1 ≤ m → m ≤ k → T.psi0 m ≤ 1 / 100 := fun m hm1 hm ↦ by
      obtain ⟨R', -, -, K', -, hG', -⟩ := ((hrec t₁ ⟨htk.le, le_rfl⟩).2.2.1 m hm1 hm).1
      have h := hG'.psi0_le
      rw [(hAg.params m hm).1] at h
      change (T.P m).psi0 ≤ 1 / 100
      linarith
    exact stepFacts_suppliers_aux_branch_a hk hSR hthr htk hrun hB' hwf hAf1 hrec ⟨R,
        γ, cst, r₀, r, box Te⟩
      (hboxOK Te hTe) hr0 hr1 hR0 hγ1 hcst0 hr₀pos
        (stepFacts_suppliers_aux_r0_gammaL_one hSR βnext KD Tlen hKT r₀ hr₀ hψle Te)
      (hγL_le Te) hroom ⟨hD1, hD2⟩
      hlen hKD hKG hmemA hRg_le hKG_le
      (by change min ℓa ℓb / 2 < ℓa; have := min_le_left ℓa ℓb; linarith)
      hr_a1 hr_a2 le_rfl le_rfl le_rfl le_rfl
      (stepFacts_suppliers_aux_small hκ hΘs hNk' hγs.le (by positivity) hr_a3)
      (by change (1 / 4 : ℝ) < 1 / 2; norm_num) (by change (8 : ℝ) < 9; norm_num)
      (stepFacts_suppliers_aux_half_le hSa hr_a4)
      (stepFacts_suppliers_aux_delta_le hEa hSa hr_a5)
      (fun σ hσ ↦ by rw [hσ]; exact ⟨le_rfl, le_rfl⟩)
      hKU0 (hKUall c T' t₁ htk hrun hB' hrec hlen)
  · intro hS _ _ c T' Te hD1 hD2 hrun hB' hAf1 hroom
    have htk0 : 0 ≤ T.t k := stepFacts_suppliers_aux_t_nonneg hSR k le_rfl
    have hTe : 0 ≤ Te := by linarith
    have hmemB : ∀ s ∈ Icc 0 (T.t k), closedBall (Evolution.Tower.historyOf T T' k βnext Te s) r ⊆
        Evolution.Tower.Region (Evolution.Tower.frameOf T k βnext Te) R γ cst r₀ := by
      exact stepFacts_suppliers_aux_hmem_b hSR hS.2 hrun hthr Te R cst r₀ Bψ ρ γ
          (hρT Te) (hγL_le Te)
        (hBψ c T' βnext (T.t k) hrun) hRg2_le hBψ_le hR3_le hc8 hr₀eq
        (fun i hi ↦
          le_trans (by have := Real.one_le_exp (mul_nonneg hKD0 hTlen0); linarith) (hγch Te i hi))
          r hr0 hrρ
    have hsmB : ∀ i, i ≤ k → ∀ s ∈ Icc (T'.tIn i) (T.t k), 0 ≤ s →
        ContDiff ℝ ∞ (T'.uL i s) ∧ ContDiff ℝ ∞ (T'.omL i s) := by
      exact stepFacts_suppliers_aux_hsm_b hSR hS.2 hrun hB' hthr
    have hψle : ∀ m, 1 ≤ m → m ≤ k → T.psi0 m ≤ 1 / 100 := fun m hm1 hm ↦ by
      obtain ⟨R', -, -, K', -, hG', -⟩ := stepFacts_suppliers_aux_b_records hSR hS.2 hrun m hm1 hm
      have h := hG'.psi0_le
      rw [((stepFacts_suppliers_aux_pr_agrees hrun).params m hm).1] at h
      change (T.P m).psi0 ≤ 1 / 100
      linarith
    exact stepFacts_suppliers_aux_branch_b hk hS hrun hB' hAf1 ⟨R, γ, cst, r₀, r, box Te⟩
      (hboxOK Te hTe) hr0 hr1 hR0 hγ1 hcst0 hr₀pos
        (stepFacts_suppliers_aux_r0_gammaL_one hSR βnext KD Tlen hKT r₀ hr₀ hψle Te)
      (hγL_le Te) hroom ⟨hD1, hD2⟩
      hRg_le hRch_le
      (by change min ℓa ℓb / 2 < ℓb; have := min_le_right ℓa ℓb; linarith)
      hr_b1 hr_b2 le_rfl le_rfl
      (stepFacts_suppliers_aux_small hκ hΘs hNk' (by positivity) (Real.exp_pos _).le hr_b3)
      hmemB hsmB

/-- A partial run gives the child the parameter `βnext`. -/
theorem stepFacts_along_aux_pr_beta {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t₁ : ℝ}
    (h : IsPartialRun T T' k c βnext t₁) : (T'.P (k + 1)).β = βnext := h.2.1

/-- A partial run starts the child tilt at `-entryXOf (k + 1) * psi0 (k + 1)`. -/
theorem stepFacts_along_aux_pr_pin_in {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t₁ : ℝ}
    (h : IsPartialRun T T' k c βnext t₁) : T'.childC k (T.t k) =
      -(TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) := h.2.2.2.2.2.1

/-- Before the manoeuvre the child tilt of a partial run stays below
`entryXOf (k + 1) * psi0 (k + 1)`. -/
theorem stepFacts_along_aux_pr_pin_first {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t₁ : ℝ}
    (h : IsPartialRun T T' k c βnext t₁) : 1 ≤ k → ∀ t' ∈ Icc (T.t k) t₁, t' < T'.manStart (k + 1) →
    T'.childC k t' < TowerData.entryXOf (k + 1) * T'.psi0 (k + 1) := h.2.2.2.2.2.2.1

/-- At the manoeuvre start the child tilt of a partial run equals
`entryXOf (k + 1) * psi0 (k + 1)`. -/
theorem stepFacts_along_aux_pr_pin_out {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t₁ : ℝ}
    (h : IsPartialRun T T' k c βnext t₁) : T'.manStart (k + 1) ≤ t₁ →
    T'.childC k (T'.manStart (k + 1)) = TowerData.entryXOf (k + 1) * T'.psi0 (k + 1) :=
      h.2.2.2.2.2.2.2.1

/-- A partial run follows the window law until its manoeuvre starts. -/
theorem stepFacts_along_aux_pr_wlaw {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t₁ : ℝ}
    (h : IsPartialRun T T' k c βnext t₁) : ∀ t' ∈ Icc (T.t k) (min t₁ (T'.manStart (k + 1))),
    HasDerivWithinAt T'.ψ (-(T'.Strue k t')) (Icc (T.t k) (min t₁ (T'.manStart (k + 1)))) t' :=
      h.2.2.2.2.2.2.2.2.1

/-- The stirrer angle of a partial run is smooth up to its end. -/
theorem stepFacts_along_aux_pr_smooth {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t₁ : ℝ}
    (h : IsPartialRun T T' k c βnext t₁) : ContDiffOn ℝ ∞ T'.ψ (Icc 0 t₁) := h.2.2.2.2.2.2.2.2.2.1

/-- The stirrer angle of a partial run is differentiable at both ends, with the window law at `t k`.
-/
theorem stepFacts_along_aux_pr_ends {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t₁ : ℝ}
    (h : IsPartialRun T T' k c βnext t₁) : DifferentiableAt ℝ T'.ψ (T.t k) ∧
    DifferentiableAt ℝ T'.ψ t₁ ∧
    deriv T'.ψ (T.t k) = -(T'.Strue k (T.t k)) := h.2.2.2.2.2.2.2.2.2.2.1

/-- The propagators of a partial run are jointly continuous and factor through their one-time
values. -/
theorem stepFacts_along_aux_pr_kincont {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t₁ : ℝ}
    (h : IsPartialRun T T' k c βnext t₁) : ∀ m, 1 ≤ m → m ≤ k + 1 →
    ContinuousOn (fun p : ℝ × ℝ ↦ T'.Phi m p.1 p.2) (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ T'.Rhat m p.1 p.2) (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁) ∧
    (∀ s ∈ Icc (T'.tIn m) t₁, ∀ t' ∈ Icc (T'.tIn m) t₁,
      IsUnit (T'.Phi m s (T'.tIn m)) ∧
      T'.Phi m t' s = (T'.Phi m t' (T'.tIn m)).comp (Ring.inverse (T'.Phi m s (T'.tIn m))) ∧
      IsUnit (T'.Rhat m s (T'.tIn m)) ∧
      T'.Rhat m t' s = (T'.Rhat m t' (T'.tIn m)).comp
        (Ring.inverse (T'.Rhat m s (T'.tIn m)))) := h.2.2.2.2.2.2.2.2.2.2.2.1

/-- Along a self run, one set of step constants serves every partial run that has its records and
has not landed, so each of them supplies the step facts. -/
theorem stepFacts_along {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ) (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (βnext : ℝ)
    (c : ControlMember flatScheme) (hstate : T.State Cg k) (hself : T.SelfRun k) (hB : T.BaseOK)
    (hthr : ∀ m, 1 ≤ m → m ≤ k → AbsExplicit (T.P m).β (Cg (T.P m).β) (T.P m).N) :
    ∃ Γ : Evolution.Tower.StepConsts k, ∀ (T' : TowerData κ Pr) (t₀ : ℝ), T.t k ≤ t₀ →
    IsPartialRun T T' k c βnext t₀ →
      T'.BaseOK → 1 ≤ (T'.bg (k + 1) t₀).Aflat →
      (∀ t' ∈ Ioc (T.t k) t₀, (T'.bg (k + 1) t').WellFormed) →
      (∀ s ∈ Icc (T.t k) t₀, StageRecords Cg Cε T T' k s) →
      Evolution.Tower.NotLandedBefore T' k c t₀ →
      Evolution.Tower.StepFacts T T' k βnext c t₀ Γ := by
  obtain ⟨ΓOf, huni, ha, hb⟩ := stepFacts_suppliers Cg Cε T k hk βnext c.D c.D c.lo hstate.1 hthr
  have hmonoS := hstate.1.t_mono
  have hmono' : MonotoneOn T.t {i | i ≤ k} := hmonoS.monotoneOn
  have hmono : T.t (k - 1) ≤ T.t k := hmono' (by simp) (by simp) (Nat.sub_le k 1)
  have htk : 0 < T.t k := by
    have := hmonoS (show (0 : ℕ) ∈ {i | i ≤ k} by simp) (show k ∈ {i | i ≤ k} by simp) (by omega)
    rwa [hstate.1.t_zero] at this
  have hA : ∀ m, m ≤ k → 0 < T.Aflat m := hstate.1.Aflat_pos
  have hAflat := hA k le_rfl
  have hκ : 0 < κ := by
    have h1 := hB.normalisation
    have h2 : 0 < T.base.A0 := lt_of_lt_of_le one_pos T.base.A0_ge
    have : 0 < κ * T.base.A0 := by rw [h1]; norm_num
    exact (mul_pos_iff_of_pos_right h2).mp this
  have hsteer : 0 < T.steerSched (k + 1) := by
    unfold TowerData.steerSched Schedule.steerR
    split_ifs with h
    · positivity
    · have h1 : 0 < T.frakA (k + 1 - 1) := by
        unfold TowerData.frakA; simp only [add_tsub_cancel_right]; exact mul_pos hκ hAflat
      have h2 : 0 < T.rho (k + 1 - 1) := by
        unfold TowerData.rho; simp only [add_tsub_cancel_right]; exact div_pos hAflat
            (hA (k - 1) (Nat.sub_le k 1))
      exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos h1 _)) (Real.rpow_pos_of_pos h2 _)
  have hminpos :
      0 < (T.steerSched (k + 1) * (κ * Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ^ (1 / 6 : ℝ)) :=
    mul_pos hsteer (Real.rpow_pos_of_pos (by positivity) _)
  set B := 1.09 / T.sigmaFlat (k - 1) +
      3.7 / (T.steerSched (k + 1) *
        (κ * Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ^ (1 / 6 : ℝ)) with hBdef
  have hB0 : 0 ≤ B := add_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (div_nonneg (by norm_num) hminpos.le)
  set r := (ΓOf 0).r
  set Te := T.t k + B + r
  have hrTe : (ΓOf Te).r = r := (huni.1 Te 0).1
  refine ⟨ΓOf Te, fun T' t₀ hkt hrun hB' hA1 hwf hrec hnl ↦ ?_⟩
  have hA1at : ∀ t', T.t k ≤ t' → 1 ≤ (T'.bg (k + 1) t').Aflat := by
    intro t' ht'
    have e : ∀ u, T.t k ≤ u → (T'.bg (k + 1) u).Aflat = ‖(pd 0 (T'.Thlt (k + 1) (T'.t k)) 0) • e 0 +
        (pd 1 (T'.Thlt (k + 1) (T'.t k)) 0) • e 1‖ := by
      intro u hu
      have htk' : T'.t k = T.t k := (stepFacts_suppliers_aux_pr_agrees hrun).times k le_rfl |>.1
      simp only [Layer.Background.Aflat, Layer.Background.G, TowerData.bg, TowerData.tIn,
          Nat.add_sub_cancel,
        min_eq_left (show T'.t k ≤ u by rw [htk']; exact hu)]
    rw [e t' ht', ← e t₀ hkt]; exact hA1
  rcases hkt.eq_or_lt with heq | hlt
  · subst heq
    exact hb hstate hself hB c T' Te le_rfl le_rfl hrun hB' (hA1at _ le_rfl)
        (by rw [hrTe]; linarith)
  have hdiffAt : ∀ u, T.t k < u → u < t₀ → DifferentiableAt ℝ T'.ψ u := fun u hu hut ↦
    ((stepFacts_along_aux_pr_smooth hrun).differentiableOn (by simp)).differentiableAt
      (Icc_mem_nhds (htk.trans hu) hut)
  have hdich : ∀ t' ∈ Ico (T'.manStart (k + 1)) t₀, 0 < T'.varpiS k →
      (∀ s' ∈ Icc 0 (T'.slow k t'),
          overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) < 1) ∨
        (∃ sv, Evolution.Tower.Crossed T' k sv ∧ T'.ofSlow k sv ≤ t') := by
    intro t' ht' hϖ
    have hlt' : T.t k < t' := lt_of_lt_of_le (stepFacts_suppliers_aux_pr_lt hrun) ht'.1
    have hrun' : IsPartialRun T T' k c βnext t' :=
      Evolution.Tower.isPartialRun_restrict T T' k c βnext t₀ t' hrun hmono' ⟨hlt'.le, ht'.2.le⟩
        (hdiffAt t' hlt' ht'.2)
    have hF' := ha c T' t' (t' + (ΓOf 0).r) le_rfl le_rfl hlt' hrun' hB' (hwf t' ⟨hlt', ht'.2.le⟩)
      (hA1at t' hlt'.le) (fun s hs ↦ hrec s ⟨hs.1, hs.2.trans ht'.2.le⟩)
      (fun sv hsv ↦ ht'.2.le.trans (hnl sv hsv)) (by rw [(huni.1 (t' + (ΓOf 0).r) 0).1])
    have hψ : 0 < T'.psi0 (k + 1) := lt_of_lt_of_le hF'.boxOK.psi (hF'.psi0 ht'.1).1
    have hψ' : T'.psi0 (k + 1) < Real.pi / 2 := by
      have h1 := (hF'.psi0 ht'.1).2
      have h2 := hF'.boxOK.psiHi
      have h3 := Real.pi_gt_three
      linarith
    exact Evolution.Tower.cross_dichotomy T T' k hk βnext c t₀ hrun hmono hψ hψ' hϖ t'
        ⟨ht'.1, ht'.2.le⟩
      (fun t'' ht'' ↦
        (stepFacts_suppliers_aux_sd_level
          (hrec t'' ⟨ht''.1, (lt_of_le_of_lt ht''.2 ht'.2).le⟩).2.1).ne')
  have hap :=
    (stepFacts_suppliers_aux_apriori_core Cg Cε T T' k βnext hk hmono hκ c t₀ hsteer hAflat hkt hrun
        (fun s hs ↦ hrec s ⟨hs.1, hs.2.le⟩)
    hnl hdich).1
  exact ha c T' t₀ Te le_rfl le_rfl hlt hrun hB' (hwf t₀ ⟨hlt, le_rfl⟩) (hA1at t₀ hkt) hrec hnl
    (by rw [hrTe]; linarith)

end Tower
end BoussinesqBlowup
