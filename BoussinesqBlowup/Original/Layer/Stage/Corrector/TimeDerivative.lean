/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.PresentationCalculus
import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation
import BoussinesqBlowup.Original.Layer.Strain
import PDE.FDeriv.PartialDeriv.Support

public import BoussinesqBlowup.Original.Layer.Stage.Corrector.NonstationaryPhase

/-!
# The time derivative of the correction coefficient

The advection, torque, truncation remainder and insertion force terms of the vorticity coefficients
have the derivative bounds needed by the oscillatory integral bound (`corrector_small_aux_envB`,
`corrector_small_aux_envC`, `corrector_small_aux_envD`, `corrector_small_aux_envIns`).
Differentiating under the integral sign (`hasDerivWithinAt_integral_realOm`), the time derivative
of the correction coefficient is smaller than any power of `N` (`corrector_small_aux_cprime`), and
with the bound on `c(t)` this gives `corrector_small`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE
variable {κ : ℝ} {M : ℕ} {B : Background}

/-- Every derivative of a coordinate function `x_j` is `x_j` itself or a constant of size at most
1. -/
private theorem corrector_small_aux_envB_coord (j : Fin 2) : ∀ v : List (Fin 2), ∃ c : ℝ, |c| ≤ 1 ∧
    (iteratedPartialDeriv v (fun x : R2 ↦ x j) = (fun x : R2 ↦ x j) ∨
      iteratedPartialDeriv v (fun x : R2 ↦ x j) = fun _ ↦ c)
  | [] => ⟨0, by simp, Or.inl rfl⟩
  | k :: w => by
      obtain ⟨c, _, h | h⟩ := corrector_small_aux_envB_coord j w
      · refine ⟨if j = k then 1 else 0, by split_ifs <;> simp, Or.inr ?_⟩
        change ∂[k] (iteratedPartialDeriv w fun x : R2 ↦ x j) = _
        rw [h, Analysis.partialDeriv_coord]
      · refine ⟨0, by simp, Or.inr ?_⟩
        change ∂[k] (iteratedPartialDeriv w fun x : R2 ↦ x j) = _
        rw [h, Analysis.partialDeriv_const]

/-- On a set where `‖y‖ ≤ A`, `A ≥ 1`, every derivative of `x_j` is at most `A`. -/
private theorem corrector_small_aux_envB_coordPt (j : Fin 2) (v : List (Fin 2)) (y : R2)
    (A : ℝ) (hA : 1 ≤ A)
    (hy : ‖y‖ ≤ A) : |iteratedPartialDeriv v (fun x : R2 ↦ x j) y| ≤ A := by
  obtain ⟨c, hc, h | h⟩ := corrector_small_aux_envB_coord j v
  · rw [h]
    have h1 := PiLp.norm_apply_le y j
    rw [Real.norm_eq_abs] at h1
    exact h1.trans hy
  · rw [h]; exact hc.trans hA

/-- Derivative bounds for `(c₀ y₀ + c₁ y₁) h(y)` on a bounded set. -/
private theorem corrector_small_aux_envB_prod (S : Set R2) (n : ℕ) (c0 c1 : ℝ)
    (h : R2 → ℝ) (A G Bc : ℝ)
    (hA1 : 1 ≤ A) (hS : ∀ y ∈ S, ‖y‖ ≤ A) (hc0 : |c0| ≤ G) (hc1 : |c1| ≤ G)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hB : ∀ v : List (Fin 2), v.length ≤ n →
      ∀ y ∈ S, |iteratedPartialDeriv v h y| ≤ Bc) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 ↦ (c0 * y 0 + c1 * y 1) * h y) ∧
    ∀ w : List (Fin 2), w.length ≤ n → ∀ y ∈ S,
      |iteratedPartialDeriv w (fun y : R2 ↦ (c0 * y 0 + c1 * y 1) * h y) y| ≤
          2 ^ n * (2 * G * A) * Bc := by
  have hcd0 : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 ↦ c0 * y 0) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 ↦ c1 * y 1) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 ↦ c0 * y 0 + c1 * y 1) := hcd0.add hcd1
  refine ⟨hlin.mul hh, ?_⟩
  refine abs_iteratedPartialDeriv_mul_le S n (fun y : R2 ↦ c0 * y 0 + c1 * y 1) h (2 * G * A)
      Bc hlin hh ?_ hB
  intro v _ y hy
  have hG : 0 ≤ G := (abs_nonneg _).trans hc0
  rw [Analysis.iterPartial_add (n := v.length) (contDiff_infty.1 hcd0 _)
      (contDiff_infty.1 hcd1 _) v le_rfl,
    Analysis.iterPartial_const_mul, Analysis.iterPartial_const_mul]
  have h0 := corrector_small_aux_envB_coordPt 0 v y A hA1 (hS y hy)
  have h1 := corrector_small_aux_envB_coordPt 1 v y A hA1 (hS y hy)
  calc |c0 * iteratedPartialDeriv v (fun x : R2 ↦ x 0) y +
        c1 * iteratedPartialDeriv v (fun x : R2 ↦ x 1) y|
      ≤ |c0| * |iteratedPartialDeriv v (fun x : R2 ↦ x 0) y| +
        |c1| * |iteratedPartialDeriv v (fun x : R2 ↦ x 1) y| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ G * A + G * A := add_le_add (mul_le_mul hc0 h0 (abs_nonneg _) hG)
        (mul_le_mul hc1 h1 (abs_nonneg _) hG)
    _ = 2 * G * A := by ring

/-- The degree 1 Taylor polynomial of each velocity component is linear with coefficients
`∂_j U_i(0)` of size at most `K.P²`. -/
private theorem corrector_small_aux_envB_lin {κ : ℝ} (p : LayerParams) {B : Background}
    (R : RecipeKin κ p.M B)
    (K : S4Const) (hH : S4Hyp R p K) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (i : Fin 2) :
    ((fun y ↦ B.PMU 1 t y i) = fun y : R2 ↦
        iteratedPartialDeriv [0] (fun z ↦ B.U t z i) 0 * y 0 +
          iteratedPartialDeriv [1] (fun z ↦ B.U t z i) 0 * y 1) ∧
    ∀ j : Fin 2, |iteratedPartialDeriv [j] (fun z ↦ B.U t z i) 0| ≤ K.P ^ 2 := by
  have hB := hH.wf
  constructor
  · have hj : ∀ j : Fin 2, iteratedPartialDeriv [j] (fun z ↦ B.U t z i) 0 = B.D t (e j) i := by
      intro j
      obtain ⟨-, hDU⟩ := continuousOn_D_hasFDerivAt_U B hB
      have hf := ((EuclideanSpace.proj i).hasFDerivAt.comp (0 : R2) (hDU t ht)).fderiv
      change fderiv ℝ (fun z ↦ B.U t z i) 0 (EuclideanSpace.single j (1 : ℝ)) = _
      rw [show (fun z ↦ B.U t z i) = (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ B.U t) from rfl, hf]
      rfl
    funext y
    rw [PMU_one_eq_D B hB t ht y, Tower.clm_apply_eq_coord, hj 0, hj 1]
    ring
  · intro j
    have h1 : 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by omega
    have hcn := hH.taylorU t ht i 1 h1
    exact Evolution.abs_iterPartial_le_of_cnormOn (by have := K.P_one; positivity) hcn
        [j] (by simp) 0
      (Metric.mem_ball_self (by norm_num))

/-- The bounds on the transport `advect V g` behind the `B` term of the small corrector, for a
linear field `V` with coefficients at most `gauge ^ 2`, from the envelope bound on `g`. -/
theorem corrector_small_aux_envB_core (p : LayerParams) {V : R2 → R2} {g : R2 → ℝ}
    (c : Fin 2 → Fin 2 → ℝ)
    {ν C₀ Cg es g0 : ℝ} {l Kd : ℕ} (hl : 1 ≤ l)
    (hV : ∀ i, (fun y ↦ V y i) = fun y : R2 ↦ c i 0 * y 0 + c i 1 * y 1)
    (hcG : ∀ i k : Fin 2, |c i k| ≤ p.gauge Cg ^ 2) (hsm : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell)) (hν0 : 0 ≤ ν) (hN1 : 1 ≤ p.N)
    (hlog1 : 1 ≤ Real.log p.N) (hgauge1 : 1 ≤ p.gauge Cg) (hγg : p.gammaStar ≤ p.gauge Cg)
    (hcn : Analysis.cnorm (Kd + 1) g ≤
      ENNReal.ofReal (ν * l * (C₀ * Real.log p.N ^ C₀ * es * lamPow p (Kd + 1))))
    (hes0 : 0 ≤ es) (hes : es ≤ g0) :
    ContDiff ℝ ∞ (advect V g) ∧ tsupport (advect V g) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
      ∀ v : List (Fin 2), v.length ≤ Kd →
      ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
        |iteratedPartialDeriv v (advect V g) y| ≤
            ν * (l : ℝ) ^ 2 * ((2 ^ (Kd + 3) * max C₀ 1 + 3 * max Cg 0) *
          Real.log p.N ^ (2 ^ (Kd + 3) * max C₀ 1 + 3 * max Cg 0)) * g0 * p.N ^ (1 +
            6 * p.β * Kd) := by
  have hNpos : 0 < p.N := by linarith
  have hpd : ∀ i : Fin 2, pd i g = iteratedPartialDeriv [i] g := by
    intro i; rfl
  have hpd_sm : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (pd i g) := by
    intro i; rw [hpd i]; exact contDiff_top_iteratedPartialDeriv hsm [i]
  have hadv : advect V g =
      fun x ↦ (fun y : R2 ↦ (c 0 0 * y 0 + c 0 1 * y 1) * pd 0 g y) x +
        (fun y : R2 ↦ (c 1 0 * y 0 + c 1 1 * y 1) * pd 1 g y) x := by
    funext x
    have h0 := congrFun (hV 0) x
    have h1 := congrFun (hV 1) x
    simp only [advect] at h0 h1 ⊢
    rw [h0, h1]
  have hell1 : p.ell ≤ 1 := by
    unfold LayerParams.ell
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by have := p.β_pos; linarith)
  set S := Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)) with hS
  have hSA : ∀ y ∈ S, ‖y‖ ≤ 2 * p.gauge Cg := by
    intro y hy
    rw [hS, Metric.mem_ball, dist_zero_right] at hy
    have : p.gammaStar * p.ell ≤ p.gauge Cg * 1 := mul_le_mul hγg hell1 (by
      unfold LayerParams.ell; exact Real.rpow_nonneg hNpos.le _) (by linarith)
    linarith
  set Bc := ν * l * (max C₀ 1 * Real.log p.N ^ max C₀ 1 * es * lamPow p (Kd + 1)) with hBc
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := by linarith
  have hll : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hg0 : 0 ≤ g0 := hes0.trans hes
  obtain ⟨hCL, _⟩ := corrector_small_aux_clog (C := C₀) hlog1
  have hlam0 : 0 ≤ lamPow p (Kd + 1) := by unfold lamPow; exact Real.rpow_nonneg hNpos.le _
  have hBc0 : 0 ≤ Bc := by rw [hBc]; positivity
  have hrB : max (ν * l * (C₀ * Real.log p.N ^ C₀ * es * lamPow p (Kd + 1))) 0 ≤ Bc := by
    refine max_le ?_ hBc0
    rw [hBc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hν0 hl0)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL hes0) hlam0
  have hgB : ∀ i : Fin 2, ∀ v : List (Fin 2), v.length ≤ Kd →
      ∀ y ∈ S, |iteratedPartialDeriv v (pd i g) y| ≤ Bc := by
    intro i v hv y _
    rw [hpd i, ← Analysis.iterPartial_append]
    exact (abs_iteratedPartialDeriv_le_of_cnorm_le hcn (v ++ [i]) (by simp; omega) y).trans hrB
  have hprod := fun i : Fin 2 ↦
      corrector_small_aux_envB_prod S Kd (c i 0) (c i 1) (pd i g) (2 * p.gauge Cg)
    (p.gauge Cg ^ 2) Bc (by linarith) hSA (hcG i 0) (hcG i 1) (hpd_sm i) (hgB i)
  refine ⟨?_, ?_, ?_⟩
  · rw [hadv]; exact (hprod 0).1.add (hprod 1).1
  · rw [hadv]
    refine (tsupport_add (fun y : R2 ↦ (c 0 0 * y 0 + c 0 1 * y 1) * pd 0 g y)
      (fun y : R2 ↦ (c 1 0 * y 0 + c 1 1 * y 1) * pd 1 g y)).trans (Set.union_subset ?_ ?_)
    · exact tsupport_mul_subset_right.trans ((PDE.tsupport_partialDeriv_subset 0).trans hsupp)
    · exact tsupport_mul_subset_right.trans ((PDE.tsupport_partialDeriv_subset 1).trans hsupp)
  intro v hv y hy
  rw [hadv, Analysis.iterPartial_add (n := v.length) (contDiff_infty.1 (hprod 0).1 _)
    (contDiff_infty.1 (hprod 1).1 _) v le_rfl]
  have hb0 := (hprod 0).2 v hv y hy
  have hb1 := (hprod 1).2 v hv y hy
  have hsum : |iteratedPartialDeriv v (fun y : R2 ↦ (c 0 0 * y 0 + c 0 1 * y 1) * pd 0 g y) y +
      iteratedPartialDeriv v (fun y : R2 ↦ (c 1 0 * y 0 + c 1 1 * y 1) * pd 1 g y) y| ≤
      2 * (2 ^ Kd * (2 * p.gauge Cg ^ 2 * (2 * p.gauge Cg)) * Bc) := by
    have :=
      abs_add_le (iteratedPartialDeriv v (fun y : R2 ↦ (c 0 0 * y 0 + c 0 1 * y 1) * pd 0 g y) y)
      (iteratedPartialDeriv v (fun y : R2 ↦ (c 1 0 * y 0 + c 1 1 * y 1) * pd 1 g y) y)
    linarith
  refine hsum.trans ?_
  have hlam : lamPow p (Kd + 1) ≤ p.N ^ (1 + 6 * p.β * Kd) := by
    unfold lamPow
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hβ0 := p.β_pos
    have hβ1 := p.β_le
    push_cast
    nlinarith
  have hGpow : p.gauge Cg ^ 3 * Real.log p.N ^ max C₀ 1 ≤
      Real.log p.N ^ (2 ^ (Kd + 3) * max C₀ 1 + 3 * max Cg 0) := by
    unfold LayerParams.gauge
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hlog1
    have := le_max_left Cg 0
    have h1 : (1 : ℝ) ≤ 2 ^ (Kd + 3) := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ max C₀ 1 := le_trans zero_le_one (le_max_right C₀ 1)
    push_cast
    nlinarith
  have hCle : 2 ^ (Kd + 3) * max C₀ 1 ≤ 2 ^ (Kd + 3) * max C₀ 1 + 3 * max Cg 0 := by norm_num
  calc 2 * (2 ^ Kd * (2 * p.gauge Cg ^ 2 * (2 * p.gauge Cg)) * Bc)
      = ν * l * ((2 ^ (Kd + 3) * max C₀ 1) * (p.gauge Cg ^ 3 * Real.log p.N ^ max C₀ 1)) *
          es * lamPow p (Kd + 1) := by rw [hBc]; ring
    _ ≤ ν * (l : ℝ) ^ 2 * ((2 ^ (Kd + 3) * max C₀ 1 + 3 * max Cg 0) *
          Real.log p.N ^ (2 ^ (Kd + 3) * max C₀ 1 + 3 * max Cg 0)) * g0 * p.N ^ (1 +
            6 * p.β * Kd) := by
        gcongr

/-- Above a threshold, the advection `(jet₁ U) · ∇g` of the vorticity coefficients of piece `j` by
the linear part of the background velocity satisfies the derivative bounds needed by the oscillatory
integral bound. -/
private theorem corrector_small_aux_envB (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (Kd j : ℕ), 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) (advect (B.PMU 1 t) ((piece Pr p R Nprev j).om.g l q t)) ∧
        tsupport (advect (B.PMU 1 t) ((piece Pr p R Nprev j).om.g l q t)) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v (advect (B.PMU 1 t) ((piece Pr p R Nprev j).om.g l q t)) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd) := by
  obtain ⟨Ne, he⟩ := exists_envBoundAt Pr β Cg
  obtain ⟨Ns, hs⟩ := piece_smooth Pr β Cg
  refine ⟨max Ne Ns, fun Kd j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := he (Kd + 1) j hj
  refine ⟨2 ^ (Kd + 3) * max C₀ 1 + 3 * max Cg 0, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ 2 ^ (Kd + 3) := one_le_pow₀ (by norm_num)
    have h2 := le_max_right C₀ 1
    have h3 := le_max_right Cg 0
    nlinarith
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht l q hl
  have hNe : Ne ≤ p.N := (le_max_left _ _).trans hpN
  have hNs : Ns ≤ p.N := (le_max_right _ _).trans hpN
  obtain ⟨-, ⟨hsm, -⟩, -⟩ := hs p hpβ hNs R K Nprev hG hH j hj t ht l q
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
  have hlin := fun i ↦ corrector_small_aux_envB_lin p R K hH t ht i
  obtain ⟨_, hlog1, hν0, -⟩ := env_basic_pos p R hG hA j t ht
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  obtain ⟨hes0, hes⟩ := envScale_le_envScale_one p R t hgr hN1 j hj
  have hes1 : envScale p R 1 t = R.growth t * p.thetaSeed := by simp [envScale]
  exact corrector_small_aux_envB_core p (fun i k ↦
      iteratedPartialDeriv [k] (fun z ↦ B.U t z i) 0) hl
    (fun i ↦ (hlin i).1) (fun i k ↦
      ((hlin i).2 k).trans (pow_le_pow_left₀ (by linarith [K.P_one]) hG.P 2))
    hsm (((hsp j hj l q).2.1).trans hball) hν0 hN1 hlog1 (le_trans K.P_one hG.P) hG.gammaStar
    (hC₀ p hpβ hNe R K Nprev hG hH hA t ht l q).2 hes0 (hes.trans_eq hes1)

/-- Under the gauge hypothesis the gauge is at least 1 and `N ≤ ν gauge`. -/
theorem corrector_small_aux_envC_nu {κ : ℝ} (p : LayerParams) (B : Background)
    (K : S4Const) (Nprev Cg : ℝ)
    (hG : GaugeHyp κ p B K Nprev Cg) : 1 ≤ p.gauge Cg ∧ p.N ≤ B.nu κ p.N * p.gauge Cg := by
  have hNpos : 0 < p.N := p.N_pos
  obtain ⟨hκ0, -, hκ⟩ := hG.kappa
  obtain ⟨hA1, hA⟩ := hG.Aflat
  have hg1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hg0 : 0 < p.gauge Cg := by linarith
  have hA0 : 0 < B.Aflat := by linarith
  refine ⟨hg1, ?_⟩
  have h1 : 1 ≤ κ * p.gauge Cg := by
    have := mul_le_mul_of_nonneg_right hκ hg0.le
    rwa [inv_mul_cancel₀ hg0.ne'] at this
  have h2 : 1 ≤ κ / B.Aflat * p.gauge Cg ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hA0, one_mul]
    nlinarith
  have h3 : 1 ≤ Real.sqrt (κ / B.Aflat) * p.gauge Cg := by
    have h4 : Real.sqrt (κ / B.Aflat * p.gauge Cg ^ 2) = Real.sqrt (κ / B.Aflat) * p.gauge Cg := by
      rw [Real.sqrt_mul (div_nonneg hκ0.le hA0.le), Real.sqrt_sq hg0.le]
    rw [← h4]
    exact Real.one_le_sqrt.2 h2
  change p.N ≤ p.N * Real.sqrt (κ / B.Aflat) * p.gauge Cg
  rw [mul_assoc]
  exact le_mul_of_one_le_right hNpos.le h3

/-- `|κ l ξ₀| ≤ l N gauge²`. -/
private theorem corrector_small_aux_envC_scalar {κ : ℝ} (p : LayerParams) {B : Background}
    (R : RecipeKin κ p.M B)
    (K : S4Const) (Nprev Cg : ℝ) (hG : GaugeHyp κ p B K Nprev Cg) (hH : S4Hyp R p K)
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (l : ℕ) :
    |κ * ((l : ℝ) * (R.xi p.N t) 0)| ≤ (l : ℝ) * (p.N * p.gauge Cg ^ 2) := by
  have hNpos : 0 < p.N := p.N_pos
  obtain ⟨hκ0, hκ, -⟩ := hG.kappa
  have hψ := hG.psi0_pos
  have hξ : |(R.xi p.N t) 0| ≤ p.N * p.gauge Cg := by
    have h1 := PiLp.norm_apply_le (R.xi p.N t) 0
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖R.xi p.N t‖ = p.N * ‖R.xiN t‖ := by
      change ‖p.N • R.xiN t‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
    have h3 : ‖R.xiN t‖ ≤ p.gauge Cg := by
      refine ((hH.stretch t ht).2).trans (le_trans ?_ hG.gammaStar)
      unfold LayerParams.gammaStar
      rw [div_le_div_iff_of_pos_right hψ]
      norm_num
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h3 hNpos.le)
  rw [abs_mul, abs_mul, abs_of_pos hκ0, Nat.abs_cast]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  calc κ * ((l : ℝ) * |(R.xi p.N t) 0|) ≤ p.gauge Cg * ((l : ℝ) * (p.N * p.gauge Cg)) :=
        mul_le_mul hκ (mul_le_mul_of_nonneg_left hξ hl0) (by positivity) (by linarith)
    _ = (l : ℝ) * (p.N * p.gauge Cg ^ 2) := by ring

/-- Above a threshold, the torque term `κ l ξ₀ gθ` of piece `j` satisfies the derivative bounds
needed by the oscillatory integral bound. -/
private theorem corrector_small_aux_envC (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (Kd j : ℕ), 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) (fun y ↦
          κ * ((l : ℝ) * (R.xi p.N t) 0) * (piece Pr p R Nprev j).th.g l q t y) ∧
        tsupport (fun y ↦ κ * ((l : ℝ) * (R.xi p.N t) 0) * (piece Pr p R Nprev j).th.g l q t y) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v (fun y ↦
              κ * ((l : ℝ) * (R.xi p.N t) 0) * (piece Pr p R Nprev j).th.g l q t y) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd) := by
  obtain ⟨Ne, he⟩ := exists_envBoundAt Pr β Cg
  obtain ⟨Ns, hs⟩ := piece_smooth Pr β Cg
  refine ⟨max Ne Ns, fun Kd j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := he Kd j hj
  refine ⟨max C₀ 1 + 3 * max Cg 0,
      by have := le_max_right C₀ 1; have := le_max_right Cg 0; linarith, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht l q hl
  have hNe : Ne ≤ p.N := (le_max_left _ _).trans hpN
  have hNs : Ns ≤ p.N := (le_max_right _ _).trans hpN
  obtain ⟨⟨hsm, -⟩, -, -, -⟩ := hs p hpβ hNs R K Nprev hG hH j hj t ht l q
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
  refine ⟨contDiff_const.mul hsm,
      tsupport_mul_subset_right.trans (((hsp j hj l q).1).trans hball), ?_⟩
  intro v hv y _
  obtain ⟨hNpos, hlog1, hν0, -⟩ := env_basic_pos p R hG hA j t ht
  have hcn := (hC₀ p hpβ hNe R K Nprev hG hH hA t ht l q).1
  have hpt := abs_iteratedPartialDeriv_le_of_cnorm_le hcn v hv y
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  obtain ⟨hes0, hes⟩ := envScale_le_envScale_one p R t hgr hN1 j hj
  have hes1 : envScale p R 1 t = R.growth t * p.thetaSeed := by simp [envScale]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hll : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  obtain ⟨hCL, hCpos⟩ := corrector_small_aux_clog (C := C₀) hlog1
  have hlam0 : 0 ≤ lamPow p Kd := by unfold lamPow; exact Real.rpow_nonneg hNpos.le _
  have hlam : lamPow p Kd ≤ p.N ^ (1 + 6 * p.β * Kd) := by
    unfold lamPow
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have hβ0 := p.β_pos
    nlinarith
  obtain ⟨hg1, hNν⟩ := corrector_small_aux_envC_nu p B K Nprev Cg hG
  have hsc := corrector_small_aux_envC_scalar p R K Nprev Cg hG hH t ht l
  have hGpow : p.gauge Cg ^ 3 * Real.log p.N ^ max C₀ 1 ≤
      Real.log p.N ^ (max C₀ 1 + 3 * max Cg 0) := by
    unfold LayerParams.gauge
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hlog1
    have := le_max_left Cg 0
    push_cast
    linarith
  have hmax : max C₀ 1 ≤ max C₀ 1 + 3 * max Cg 0 := by have := le_max_right Cg 0; linarith
  rw [Analysis.iterPartial_const_mul, abs_mul]
  have hr : max (C₀ * Real.log p.N ^ C₀ * envScale p R j t * lamPow p Kd) 0 ≤
      max C₀ 1 * Real.log p.N ^ max C₀ 1 * (R.growth t * p.thetaSeed) * p.N ^
        (1 + 6 * p.β * Kd) := by
    refine max_le ?_ (by positivity)
    calc C₀ * Real.log p.N ^ C₀ * envScale p R j t * lamPow p Kd
        = C₀ * Real.log p.N ^ C₀ * envScale p R j t * lamPow p Kd := rfl
      _ ≤ max C₀ 1 * Real.log p.N ^ max C₀ 1 * (R.growth t * p.thetaSeed) * p.N ^
          (1 + 6 * p.β * Kd) :=
          corrector_small_aux_mul3 hCL hCpos hes0 (hes1 ▸ hes) hlam0 hlam
  calc |κ * ((l : ℝ) * (R.xi p.N t) 0)| * |iteratedPartialDeriv v
        ((piece Pr p R Nprev j).th.g l q t) y|
      ≤ ((l : ℝ) * (p.N * p.gauge Cg ^ 2)) *
          (max C₀ 1 * Real.log p.N ^ max C₀ 1 * (R.growth t * p.thetaSeed) *
            p.N ^ (1 + 6 * p.β * Kd)) :=
        mul_le_mul hsc (hpt.trans hr) (abs_nonneg _) (by positivity)
    _ ≤ ((l : ℝ) ^ 2 * (B.nu κ p.N * p.gauge Cg * p.gauge Cg ^ 2)) *
          (max C₀ 1 * Real.log p.N ^ max C₀ 1 * (R.growth t * p.thetaSeed) *
            p.N ^ (1 + 6 * p.β * Kd)) := by
        gcongr
    _ = B.nu κ p.N * (l : ℝ) ^ 2 * (max C₀ 1 * (p.gauge Cg ^ 3 * Real.log p.N ^ max C₀ 1)) *
          (R.growth t * p.thetaSeed) * p.N ^ (1 + 6 * p.β * Kd) := by ring
    _ ≤ B.nu κ p.N * (l : ℝ) ^ 2 * ((max C₀ 1 + 3 * max Cg 0) *
          Real.log p.N ^ (max C₀ 1 + 3 * max Cg 0)) * (R.growth t * p.thetaSeed) * p.N ^ (1 +
            6 * p.β * Kd) := by
        gcongr

/-- `ℓ' ^ z ≤ x ^ Kd` when `0 < ℓ' ≤ 1`, `x ℓ' ≥ 1` and `z ≥ -Kd`. -/
private theorem corrector_small_aux_envD_zpow {ℓ' x : ℝ} (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1) (hx : 1 ≤ x)
    (hxl : 1 ≤ x * ℓ') (Kd : ℕ) (z : ℤ) (hz : -(Kd : ℤ) ≤ z) : ℓ' ^ z ≤ x ^ Kd := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · rw [zpow_natCast]
    exact (pow_le_one₀ hℓ.le hℓ1).trans (one_le_pow₀ hx)
  · have hn : n ≤ Kd := by omega
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    have hinv : ℓ'⁻¹ ≤ x := by rw [inv_le_iff_one_le_mul₀ hℓ]; linarith [mul_comm x ℓ']
    exact (pow_le_pow_left₀ (inv_nonneg.2 hℓ.le) hinv n).trans (pow_le_pow_right₀ hx hn)

/-- `(γ (1 + T) (M + 1) P ^ (M + 1)) ^ e ≤ (2(M + 1)) ^ e L ^ (Cg (M + 3) e)` when `γ`, `T`, `P` are
below `L ^ Cg`. -/
theorem corrector_small_aux_envD_gauge {γ T P L Cg : ℝ} {M e : ℕ} (hP1 : 1 ≤ P) (hP : P ≤ L ^ Cg)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ L ^ Cg) (hT0 : 0 ≤ T) (hT : T ≤ L ^ Cg) (hL : 1 ≤ L) :
    (γ * (1 + T) * (((M : ℝ) + 1) * P ^ (M + 1))) ^ e ≤
      (2 * ((M : ℝ) + 1)) ^ e * L ^ (Cg * (((M + 3) * e : ℕ) : ℝ)) := by
  set y := L ^ Cg with hy
  have hy1 : 1 ≤ y := hP1.trans hP
  have hy0 : 0 ≤ y := zero_le_one.trans hy1
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have h1 : γ * (1 + T) * (((M : ℝ) + 1) * P ^ (M + 1)) ≤ 2 * ((M : ℝ) + 1) * y ^ (M + 3) := by
    have hT' : 1 + T ≤ 2 * y := by linarith
    have hP' : P ^ (M + 1) ≤ y ^ (M + 1) := pow_le_pow_left₀ (zero_le_one.trans hP1) hP _
    calc γ * (1 + T) * (((M : ℝ) + 1) * P ^ (M + 1))
        ≤ y * (2 * y) * (((M : ℝ) + 1) * y ^ (M + 1)) := by
          apply mul_le_mul (mul_le_mul hγ hT' (by positivity) hy0) (mul_le_mul_of_nonneg_left hP'
            (by positivity)) (by positivity) (by positivity)
      _ = 2 * ((M : ℝ) + 1) * y ^ (M + 3) := by ring
  have h0 : 0 ≤ γ * (1 + T) * (((M : ℝ) + 1) * P ^ (M + 1)) := by positivity
  calc (γ * (1 + T) * (((M : ℝ) + 1) * P ^ (M + 1))) ^ e ≤ (2 * ((M : ℝ) + 1) * y ^ (M + 3)) ^ e :=
        pow_le_pow_left₀ h0 h1 e
    _ = (2 * ((M : ℝ) + 1)) ^ e * L ^ (Cg * (((M + 3) * e : ℕ) : ℝ)) := by
        rw [mul_pow, ← pow_mul, hy, Real.rpow_mul_natCast hL0]

/-- Arithmetic for `corrector_small_aux_envD`: the product of the piece bound and the remainder
bound collects into `ν l² C L ^ C G Z`. -/
private theorem corrector_small_aux_envD_arith {ν l G L N C₀ CR E b K X Z C : ℝ}
    (hν : 0 ≤ ν) (hG : 0 ≤ G) (hL : 1 ≤ L) (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀) (hCR : 0 ≤ CR)
    (hE : 0 ≤ E) (hX : 0 ≤ X) (hN : 0 ≤ N) (hcoef : K * C₀ * CR * E ≤ C) (hexp : C₀ + b ≤ C)
    (hNXX : N * X * X ≤ Z) :
    K * (ν * l * (C₀ * L ^ C₀) * G * X) * (N * l * (CR * (E * L ^ b) * X)) ≤
      ν * l ^ 2 * (C * L ^ C) * G * Z := by
  have hL0 : 0 < L := by linarith
  have hC : 0 ≤ C := le_trans (by positivity) hcoef
  have hLe : L ^ C₀ * L ^ b ≤ L ^ C := by
    rw [← Real.rpow_add hL0]; exact Real.rpow_le_rpow_of_exponent_le hL hexp
  have hmid : K * C₀ * CR * E * (L ^ C₀ * L ^ b) * (N * X * X) ≤ C * L ^ C * Z :=
    mul_le_mul (mul_le_mul hcoef hLe (by positivity) hC) hNXX (by positivity) (by positivity)
  calc K * (ν * l * (C₀ * L ^ C₀) * G * X) * (N * l * (CR * (E * L ^ b) * X))
      = ν * l ^ 2 * G * (K * C₀ * CR * E * (L ^ C₀ * L ^ b) * (N * X * X)) := by ring
    _ ≤ ν * l ^ 2 * G * (C * L ^ C * Z) := mul_le_mul_of_nonneg_left hmid (by positivity)
    _ = ν * l ^ 2 * (C * L ^ C) * G * Z := by ring

/-- The derivative bound on `f * (N * l * RX)` behind the `D` term of the small corrector, from the
envelope bound on `f` and the `C^k` bound on `RX` over the ball of radius `2 * γ* ℓ`. -/
theorem corrector_small_aux_envD_core (p : LayerParams) {f RX : R2 → ℝ} {ν C₀ C CR E b es g0 Γ : ℝ}
    {l Kd e : ℕ} (hsm : ContDiff ℝ ∞ f) (hRXs : ContDiff ℝ ∞ RX) (hν0 : 0 ≤ ν)
    (hN1 : 1 ≤ p.N) (hlog1 : 1 ≤ Real.log p.N) (hγ1 : 1 ≤ p.gammaStar)
    (hℓ1 : p.gammaStar * p.ell ≤ 1)
    (hCR0 : 0 ≤ CR) (hE0 : 0 ≤ E) (hΓ0 : 0 ≤ Γ ^ e) (hΓ : Γ ^ e ≤ E * Real.log p.N ^ b)
    (hcnRX : Analysis.cnormOn (Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell))) Kd RX ≤
      ENNReal.ofReal (CR * Γ ^ e * (p.gammaStar * p.ell) ^ ((p.M : ℤ) + 1 - Kd)))
    (hcn : Analysis.cnorm Kd f ≤
      ENNReal.ofReal (ν * l * (C₀ * Real.log p.N ^ C₀ * es * lamPow p Kd)))
    (hes0 : 0 ≤ es) (hes : es ≤ g0) (hcoef : 2 ^ Kd * max C₀ 1 * CR * E ≤ C)
    (hexp : max C₀ 1 + b ≤ C) :
    ∀ v : List (Fin 2), v.length ≤ Kd → ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv v (fun y ↦ f y * ((p.N * l) * RX y)) y| ≤
        ν * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * g0 * p.N ^ (1 + 6 * p.β * Kd) := by
  have hg0 : 0 ≤ g0 := by linarith
  intro v hv y hy
  have hNpos : 0 < p.N := by linarith
  have hℓpos : 0 < p.gammaStar * p.ell :=
    mul_pos (by linarith) (by unfold LayerParams.ell; exact Real.rpow_pos_of_pos hNpos _)
  have hgs : ContDiff ℝ ∞ (fun y ↦ (p.N * l) * RX y) := contDiff_const.mul hRXs
  set C₀' : ℝ := max C₀ 1
  have hC₀'0 : 0 ≤ C₀' := zero_le_one.trans (le_max_right _ _)
  have hX : (p.N ^ (2 * p.β)) ^ Kd = lamPow p Kd := by
    unfold lamPow; exact (Real.rpow_mul_natCast hNpos.le _ _).symm
  have hx1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by have := p.β_pos; positivity)
  have hxl : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell) := by
    have : p.N ^ (2 * p.β) * (p.gammaStar * p.ell) = p.gammaStar := by
      unfold LayerParams.ell
      rw [Real.rpow_neg hNpos.le]
      have : p.N ^ (2 * p.β) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
      field_simp
    rw [this]; exact hγ1
  have hzp : (p.gammaStar * p.ell) ^ ((p.M : ℤ) + 1 - Kd) ≤ lamPow p Kd := by
    rw [← hX]; exact corrector_small_aux_envD_zpow hℓpos hℓ1 hx1 hxl Kd _ (by omega)
  have hlam0 : 0 ≤ lamPow p Kd := by unfold lamPow; exact Real.rpow_nonneg hNpos.le _
  have hNXX : p.N * lamPow p Kd * lamPow p Kd ≤ p.N ^ (1 + 6 * p.β * Kd) := by
    have h1 : p.N ^ (1 + 4 * p.β * Kd) = p.N * lamPow p Kd * lamPow p Kd := by
      unfold lamPow
      rw [show (1 + 4 * p.β * Kd : ℝ) = 1 + 2 * p.β * Kd + 2 * p.β * Kd by ring,
        Real.rpow_add hNpos, Real.rpow_add hNpos, Real.rpow_one]
    rw [← h1]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have := p.β_pos; have : (0 : ℝ) ≤ Kd := Nat.cast_nonneg Kd
    nlinarith
  have hCL : C₀ * Real.log p.N ^ C₀ ≤ C₀' * Real.log p.N ^ C₀' := by
    have hL0 : 0 ≤ Real.log p.N := by linarith
    rcases le_or_gt C₀ 0 with h | _
    · exact (mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg hL0 _)).trans (by positivity)
    · exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _))
        (Real.rpow_nonneg hL0 _) hC₀'0
  have hAf : ∀ w : List (Fin 2), w.length ≤ Kd →
      ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv w f z| ≤ ν * l * (C₀' * Real.log p.N ^ C₀') * g0 * lamPow p Kd := by
    intro w hw z _
    refine (abs_iteratedPartialDeriv_le_of_cnorm_le hcn w hw z).trans (max_le ?_ (by positivity))
    calc ν * l * (C₀ * Real.log p.N ^ C₀ * es * lamPow p Kd)
        = (C₀ * Real.log p.N ^ C₀) * (ν * l * (es * lamPow p Kd)) := by ring
      _ ≤ (C₀' * Real.log p.N ^ C₀') * (ν * l * (es * lamPow p Kd)) :=
          mul_le_mul_of_nonneg_right hCL (by positivity)
      _ ≤ (C₀' * Real.log p.N ^ C₀') * (ν * l * (g0 * lamPow p Kd)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hes hlam0) (by positivity)) (by positivity)
      _ = _ := by ring
  have hBf : ∀ w : List (Fin 2), w.length ≤ Kd →
      ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv w (fun y ↦ (p.N * l) * RX y) z| ≤
        p.N * l * (CR * (E * Real.log p.N ^ b) * lamPow p Kd) := by
    intro w hw z hz
    have hz2 : z ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) :=
      Metric.ball_subset_ball (by linarith) hz
    have hr : 0 ≤ CR * Γ ^ e * (p.gammaStar * p.ell) ^ ((p.M : ℤ) + 1 - Kd) :=
      mul_nonneg (mul_nonneg hCR0 hΓ0) (zpow_nonneg hℓpos.le _)
    have hpt := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hr hcnRX w hw z hz2
    rw [congrFun (Analysis.iterPartial_const_mul (p.N * l) RX w) z, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ p.N * l)]
    refine mul_le_mul_of_nonneg_left (hpt.trans ?_) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ hCR0) hzp (by positivity) (by positivity)
  have hprod :=
    abs_iteratedPartialDeriv_mul_le (Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell))) Kd
    f (fun y ↦ (p.N * l) * RX y) _ _ hsm hgs hAf hBf v hv y hy
  exact hprod.trans (corrector_small_aux_envD_arith hν0 hg0 hlog1 (by positivity) hC₀'0 hCR0
    hE0 hlam0 hNpos.le hcoef hexp hNXX)

/-- Above a threshold, the truncation remainder term `g N l RX` of the vorticity coefficients of
piece `j` satisfies the derivative bounds needed by the oscillatory integral bound. -/
private theorem corrector_small_aux_envD (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (Kd j : ℕ), 1 ≤ j → ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (piece Pr p R Nprev j).om.g l q t y * ((p.N * l) * R.RX t y)) ∧
        tsupport (fun y ↦ (piece Pr p R Nprev j).om.g l q t y * ((p.N * l) * R.RX t y)) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v (fun y ↦
              (piece Pr p R Nprev j).om.g l q t y * ((p.N * l) * R.RX t y)) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd) := by
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun Kd j _ ↦ ⟨1, le_rfl, fun p hβ _ ↦ absurd (hβ ▸ p.β_pos) hβ0⟩⟩
  obtain ⟨Ne, he⟩ := exists_envBoundAt Pr β Cg
  obtain ⟨Ns, hs⟩ := piece_smooth Pr β Cg
  obtain ⟨Nph, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2) with hM₀
  obtain ⟨CR, hCR1, e, hRXb⟩ := exists_cnormOn_RX_le M₀
  have hCR0 : 0 ≤ CR := zero_le_one.trans hCR1
  refine ⟨max Ne (max Ns Nph), fun Kd j hj ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := he Kd j hj
  set C₀' : ℝ := max C₀ 1
  set E : ℝ := (2 * ((M₀ : ℝ) + 1)) ^ e
  set b : ℝ := Cg * (((M₀ + 3) * e : ℕ) : ℝ)
  set C : ℝ := 2 ^ Kd * C₀' * CR * E + C₀' + |Cg| * (((M₀ + 3) * e : ℕ) : ℝ)
  have hC₀'1 : 1 ≤ C₀' := le_max_right _ _
  have hE0 : 0 ≤ E := by positivity
  have hcoefpos : 0 ≤ 2 ^ Kd * C₀' * CR * E := by positivity
  have habs : 0 ≤ |Cg| * (((M₀ + 3) * e : ℕ) : ℝ) := by positivity
  have hC1 : 1 ≤ C := by linarith
  have hcoef : 2 ^ Kd * C₀' * CR * E ≤ C := by linarith
  have hexp : C₀' + b ≤ C := by
    have : b ≤ |Cg| * (((M₀ + 3) * e : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self Cg) (Nat.cast_nonneg _)
    linarith
  refine ⟨C, hC1, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht l q _
  have hNe : Ne ≤ p.N := (le_max_left _ _).trans hpN
  have hNs : Ns ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hpN
  have hNph : Nph ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hpN
  have hwf := hH.wf
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold LayerParams.M; rw [hpβ]
  have hM1 : 1 ≤ p.M := by
    unfold LayerParams.M
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by have := p.β_pos; positivity)).ne'
  obtain ⟨hNpos, hlog1, hν0, -⟩ := env_basic_pos p R hG hA j t ht
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hPH := hph p hpβ hNph R K Nprev hG hH t ht
  have hℓpos : 0 < p.gammaStar * p.ell := hPH.ℓ'_pos
  have hℓ1 : p.gammaStar * p.ell ≤ 1 := hPH.ℓ'_le.trans (min_le_left _ _)
  obtain ⟨-, ⟨hsm, -⟩, -⟩ := hs p hpβ hNs R K Nprev hG hH j hj t ht l q
  obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
  obtain ⟨-, G, -, hGRX⟩ := RX_odd_poly R hwf t ht
  have hRXs : ContDiff ℝ (⊤ : ℕ∞) (R.RX t) := by
    have : R.RX t = Analysis.Poly.eval G := funext hGRX
    rw [this]; exact (poly_eval_high_deriv_eq_zero G).1
  have hgs : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (p.N * l) * R.RX t y) := contDiff_const.mul hRXs
  refine ⟨hsm.mul hgs, tsupport_mul_subset_left.trans (((hsp j hj l q).2.1).trans hball), ?_⟩
  have hL43 := hH.kinBoundsHyp
  have hγ1 : 1 ≤ p.gammaStar := hL43.one_le_γ
  have hRXp : ∀ (κ' : ℝ) (B' : Background) (R' : RecipeKin κ' p.M B') (γ P T : ℝ),
      KinBoundsHyp R' γ P T →
      ∀ t ∈ Icc B'.tIn B'.τ, ∀ ℓ' : ℝ, 0 < ℓ' → ℓ' ≤ 1 → ∀ i : ℕ,
        Analysis.cnormOn (Metric.ball (0 : R2) (2 * ℓ')) i (R'.RX t) ≤
          ENNReal.ofReal (CR * (γ * (1 + T) * P) ^ e * ℓ' ^ ((p.M : ℤ) + 1 - i)) := by
    rw [hMeq]; exact hRXb
  have hcnRX := hRXp κ B R _ _ _ hL43 t ht (p.gammaStar * p.ell) hℓpos hℓ1 Kd
  have hΓ : (p.gammaStar * (1 + K.Tera) * (((p.M : ℝ) + 1) * K.P ^ (p.M + 1))) ^ e ≤
      E * Real.log p.N ^ b := by
    have h := corrector_small_aux_envD_gauge (M := p.M)
        (e := e) K.P_one hG.P (zero_le_one.trans hγ1)
      hG.gammaStar K.Tera_pos.le hG.Tera hlog1
    rw [hMeq] at h ⊢
    exact h
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hΘ : 0 < p.thetaSeed := by unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hNpos _
  obtain ⟨hes0, hes⟩ := envScale_le_envScale_one p R t hgr hN1 j hj
  have hes1 : envScale p R 1 t = R.growth t * p.thetaSeed := by simp [envScale]
  exact corrector_small_aux_envD_core p hsm hRXs hν0 hN1 hlog1 hγ1 hℓ1 hCR0 hE0
    (by have := K.Tera_pos; have := K.P_one; positivity) hΓ hcnRX
      (hC₀ p hpβ hNe R K Nprev hG hH hA t ht l q).2
    hes0 (hes.trans_eq hes1) hcoef hexp

/-- Above a threshold, the vorticity coefficients of the insertion force satisfy the derivative
bounds needed by the oscillatory integral bound. -/
private theorem corrector_small_aux_envIns (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (Kd : ℕ), ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) ((insertionForce Pr p R Nprev).om.g l q t) ∧
        tsupport ((insertionForce Pr p R Nprev).om.g l q t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        ∀ v : List (Fin 2), v.length ≤ Kd →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * (p.gammaStar * p.ell)),
          |iteratedPartialDeriv v ((insertionForce Pr p R Nprev).om.g l q t) y| ≤
            B.nu κ p.N * (l : ℝ) ^ 2 * (C * Real.log p.N ^ C) * (R.growth t * p.thetaSeed) *
              p.N ^ (1 + 6 * p.β * Kd) := by
  refine ⟨0, fun Kd ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := LayerKin.insertionForce_env Pr Cg Kd
  exact ⟨C, hC1, fun p _ _ κ B R K Nprev hG hH hA ↦
    hC p R.layerKin K Nprev (hH.recipeBounds hG) (fun s hs ↦ (hA s hs).1)⟩

/-- Above a threshold, the time derivative of the realised vorticity of piece `j ≥ 1` is the
insertion force (for `j = 1`) or minus the error of the earlier pieces, plus the linearised operator
`LmodeOm` on its coefficients. -/
private theorem corrector_small_aux_deriv (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ j, 1 ≤ j → ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
        HasDerivWithinAt (fun τ ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev j) τ x)
          ((if j = 1 then Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
            else -Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x) +
            ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2,
              LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
                ((piece Pr p R Nprev j).om.g l q t) t x)
          (Icc B.tIn B.τ) t := by
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun p hβ _ ↦ absurd (hβ ▸ p.β_pos) hβ0⟩
  obtain ⟨N2, hJs⟩ := piece_jointSmooth Pr β Cg
  refine ⟨N2, fun p hβ hN κ B R K Nprev hG hS j hj t ht x ↦ ?_⟩
  have hwf := hS.wf
  have hM1 : 1 ≤ p.M := by
    unfold LayerParams.M
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by have := p.β_pos; positivity)).ne'
  have hL43 := firstOrderHyp_of_gaugeHyp p R K hG hS hM1
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  rcases Nat.lt_or_ge 1 j with hj2 | hj1
  · obtain ⟨J₀, rfl⟩ : ∃ J₀, j = J₀ + 1 := ⟨j - 1, by omega⟩
    have hJ₀ : 1 ≤ J₀ := by omega
    obtain ⟨H, hHdef⟩ : ∃ H : Pres2, H = Pres2.neg (Ftilde Pr p R Nprev J₀) := ⟨_, rfl⟩
    have hpiece : piece Pr p R Nprev (J₀ + 1) = duhamel R p.N H := by
      rw [hHdef]; exact (piece_succ Pr p R Nprev).2.2 J₀ hJ₀
    have hsm : ∀ l q, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.coef l q z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.coef l q z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) := by
      intro l q
      obtain ⟨-, -, hjθ, hjω⟩ := hJs p hβ hN R K Nprev hG hS J₀ hJ₀ l q
      rw [hHdef]
      constructor
      · by_cases hl : l ≤ (Ftilde Pr p R Nprev J₀).th.L
        · have e : (fun z : ℝ × R2 ↦ (Pres2.neg (Ftilde Pr p R Nprev J₀)).th.coef l q z.1 z.2) =
              fun z ↦ -((Ftilde Pr p R Nprev J₀).th.g l q z.1 z.2) := by
            funext z; simp [Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
          rw [e]; exact hjθ.neg
        · have e : (fun z : ℝ × R2 ↦ (Pres2.neg (Ftilde Pr p R Nprev J₀)).th.coef l q z.1 z.2) =
              fun _ ↦ 0 := by
            funext z; simp [Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
          rw [e]; exact contDiffOn_const
      · by_cases hl : l ≤ (Ftilde Pr p R Nprev J₀).om.L
        · have e : (fun z : ℝ × R2 ↦ (Pres2.neg (Ftilde Pr p R Nprev J₀)).om.coef l q z.1 z.2) =
              fun z ↦ -((Ftilde Pr p R Nprev J₀).om.g l q z.1 z.2) := by
            funext z; simp [Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
          rw [e]; exact hjω.neg
        · have e : (fun z : ℝ × R2 ↦ (Pres2.neg (Ftilde Pr p R Nprev J₀)).om.coef l q z.1 z.2) =
              fun _ ↦ 0 := by
            funext z; simp [Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
          rw [e]; exact contDiffOn_const
    have h0 : ∀ q, ∀ s ∈ Icc B.tIn B.τ, H.th.coef 0 q s = 0 ∧ H.om.coef 0 q s = 0 := by
      intro q s _
      obtain ⟨-, -, -, -, -, -, hb1, hb2⟩ := piece_bands Pr p R Nprev J₀ hJ₀
      rw [hHdef]
      constructor
      · funext y
        rcases Analysis.coef_eq_g_or_eq_zero (Pres2.neg (Ftilde Pr p R Nprev J₀)).th 0
            q s with hc | hc
        · rw [hc]; simp [Pres2.neg, Analysis.Pres.neg, hb1 q s]
        · rw [hc]; rfl
      · funext y
        rcases Analysis.coef_eq_g_or_eq_zero (Pres2.neg (Ftilde Pr p R Nprev J₀)).om 0
            q s with hc | hc
        · rw [hc]; simp [Pres2.neg, Analysis.Pres.neg, hb2 q s]
        · rw [hc]; rfl
    obtain ⟨-, hDω⟩ := duhamel_hasDerivWithinAt R p.N hL43 H hsm h0 t ht x
    have hHom : Pres2.realOm R.X p.N H t x =
        -Pres2.realOm R.X p.N (Ftilde Pr p R Nprev J₀) t x := by
      rw [hHdef]; exact (realPres2_linear R.X p.N (Ftilde Pr p R Nprev J₀) Pres2.zero
          (fun _ ↦ Pres2.zero) 0
        (fun _ ↦ 0) t x).2.2.2.1
    have hLH : max H.th.L H.om.L + 1 = (duhamel R p.N H).om.L + 1 := rfl
    rw [hLH, hHom] at hDω
    rw [ite_eq_right (by omega : J₀ + 1 ≠ 1), show J₀ + 1 - 1 = J₀ from rfl, hpiece]
    exact hDω
  · have hj1 : j = 1 := le_antisymm hj1 hj
    subst hj1
    set Q₀ : Pres2 := solOp R p.N B.tIn (seedMode Pr p)
    set w : ℝ → ℝ := ramp Pr B Nprev
    have hpiece1 : piece Pr p R Nprev 1 = Pres2.smulTime w Q₀ := (piece_succ Pr p R Nprev).2.1
    have hsm : ∀ l q, ContDiff ℝ ∞ ((seedMode Pr p).th.coef l q B.tIn) ∧
        ContDiff ℝ ∞ ((seedMode Pr p).om.coef l q B.tIn) := by
      intro l q
      have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦ -(p.thetaSeed * Pr.f (p.ell⁻¹ • x))) :=
        (contDiff_const.mul (Pr.hf.smooth.smooth.comp (contDiff_const_smul _))).neg
      constructor
      · rcases Analysis.coef_eq_g_or_eq_zero (seedMode Pr p).th l q
            B.tIn with hc | hc <;> rw [hc]
        · by_cases h : l = 1 ∧ q = 0
          · have : (seedMode Pr p).th.g l q B.tIn = fun x ↦
                -(p.thetaSeed * Pr.f (p.ell⁻¹ • x)) := by
              funext y; simp [seedMode, h]
            rw [this]; exact hf
          · have : (seedMode Pr p).th.g l q B.tIn = fun _ ↦ 0 := by funext y; simp [seedMode, h]
            rw [this]; exact contDiff_const
        · exact contDiff_const
      · rcases Analysis.coef_eq_g_or_eq_zero (seedMode Pr p).om l q
            B.tIn with hc | hc <;> rw [hc]
        · exact contDiff_const
        · exact contDiff_const
    have h0 : ∀ q, (seedMode Pr p).th.coef 0 q B.tIn = 0 ∧
        (seedMode Pr p).om.coef 0 q B.tIn = 0 := by
      intro q
      constructor
      · funext y; simp [Analysis.Pres.coef, seedMode]
      · funext y; simp [Analysis.Pres.coef, seedMode, Analysis.Pres.zero]
    obtain ⟨-, hDω⟩ := solOp_hasDerivWithinAt R p.N hL43 (seedMode Pr p) B.tIn htIn hsm h0 t ht x
    have hLseed : max (seedMode Pr p).th.L (seedMode Pr p).om.L + 1 =
        (piece Pr p R Nprev 1).om.L + 1 := by
      rfl
    rw [hLseed] at hDω
    have hramp := (ramp_hasDerivAt Pr B Nprev t).2.hasDerivWithinAt (s := Icc B.tIn B.τ)
    have hgθ : ∀ l q, (piece Pr p R Nprev 1).th.g l q t = fun y ↦ w t * (Q₀).th.g l q t y := by
      intro l q; rw [hpiece1]; rfl
    have hgω : ∀ l q, (piece Pr p R Nprev 1).om.g l q t = fun y ↦ w t * (Q₀).om.g l q t y := by
      intro l q; rw [hpiece1]; rfl
    have hscaleOm : ∑ l ∈ Finset.range ((piece Pr p R Nprev 1).om.L + 1), ∑ q : Fin 2,
        LmodeOm R p.N l q ((piece Pr p R Nprev 1).th.g l q t)
          ((piece Pr p R Nprev 1).om.g l q t) t x =
        w t * ∑ l ∈ Finset.range ((piece Pr p R Nprev 1).om.L + 1), ∑ q : Fin 2,
          LmodeOm R p.N l q (Q₀.th.g l q t) (Q₀.om.g l q t) t x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hgθ, hgω, (lmode_const_mul R p.N l q _ _ (w t) t x).2]
    have hF0om : Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x =
        rampDeriv Pr B Nprev t * Pres2.realOm R.X p.N Q₀ t x := by
      simp only [insertionForce]
      exact (realPres2_linear R.X p.N Q₀ Q₀ (fun _ ↦ Pres2.zero) 1
          (rampDeriv Pr B Nprev) t x).2.2.2.2.2.2.2
    have hωfun : (fun s ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev 1) s x) =
        fun s ↦ w s * Pres2.realOm R.X p.N Q₀ s x := by
      funext s
      rw [hpiece1]
      exact (realPres2_linear R.X p.N Q₀ Q₀ (fun _ ↦ Pres2.zero) 1 w s x).2.2.2.2.2.2.2
    rw [hωfun]
    have hd := hramp.mul hDω
    refine hd.congr_deriv ?_
    rw [ite_eq_left rfl, hF0om, hscaleOm]

/-- Differentiation under the integral sign for a vorticity mode `g τ x * cos (phase τ x)` whose
phase and coefficient are jointly `C^1` on `[a, b] × ℝ²` and whose coefficient vanishes off a fixed
ball. -/
theorem hasDerivWithinAt_integral_mul_cos_phase {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ)
    (hXj : ContDiffOn ℝ 1 (fun z : ℝ × R2 ↦ X z.1 z.2) (Icc a b ×ˢ univ)) (N : ℝ)
    (l : ℕ) (q : Fin 2) (g : ℝ → R2 → ℝ) (r : ℝ)
    (hgj : ContDiffOn ℝ 1 (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc a b ×ˢ univ))
    (hgz : ∀ τ ∈ Icc a b, ∀ x ∉ Metric.closedBall (0 : R2) r, g τ x = 0) :
    ∃ F' : ℝ → R2 → ℝ,
      (∀ x, ∀ τ ∈ Icc a b, HasDerivWithinAt (fun σ ↦ g σ x * Real.cos (Pres2.phase X N l q σ x))
        (F' τ x) (Icc a b) τ) ∧
      (∀ τ ∈ Icc a b, Integrable (fun x ↦ g τ x * Real.cos (Pres2.phase X N l q τ x)) volume) ∧
      (∀ τ ∈ Icc a b, Integrable (F' τ) volume) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ ↦ ∫ x, g τ x * Real.cos (Pres2.phase X N l q τ x))
        (∫ x, F' t x) (Icc a b) t := by
  have hK : IsCompact (Metric.closedBall (0 : R2) r) := isCompact_closedBall _ _
  set F : ℝ × R2 → ℝ := fun z ↦ g z.1 z.2 * Real.cos (Pres2.phase X N l q z.1 z.2) with hFdef
  have hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ univ) := by
    have hph : ContDiffOn ℝ 1 (fun z : ℝ × R2 ↦ Pres2.phase X N l q z.1 z.2) (Icc a b ×ˢ univ) := by
      unfold Pres2.phase
      exact (contDiffOn_const.mul hXj).add contDiffOn_const
    exact hgj.mul (Real.contDiff_cos.comp_contDiffOn hph)
  obtain ⟨hd, hc⟩ := corrector_small_aux_slice hab hF
  set F' : ℝ → R2 → ℝ := fun τ x ↦
    fderivWithin ℝ F (Icc a b ×ˢ univ) (τ, x) ((1 : ℝ), (0 : R2))
  have hz : ∀ τ ∈ Icc a b, ∀ x ∉ Metric.closedBall (0 : R2) r, F (τ, x) = 0 :=
    fun τ hτ x hx ↦ by simp only [hFdef, hgz τ hτ x hx, zero_mul]
  have hz' : ∀ τ ∈ Icc a b, ∀ x ∉ Metric.closedBall (0 : R2) r, F' τ x = 0 := by
    intro τ hτ x hx
    have h1 : HasDerivWithinAt (fun σ ↦ F (σ, x)) (F' τ x) (Icc a b) τ := hd x τ hτ
    have h2 : HasDerivWithinAt (fun σ ↦ F (σ, x)) 0 (Icc a b) τ :=
      (hasDerivWithinAt_const τ _ (0 : ℝ)).congr_of_mem (fun σ hσ ↦ hz σ hσ x hx) hτ
    exact (uniqueDiffOn_Icc hab τ hτ).eq_deriv _ h1 h2
  have hgc : ∀ τ ∈ Icc a b, Continuous (fun x ↦ F (τ, x)) := fun τ hτ ↦ by
    have h2 := hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x (_ : x ∈ (univ : Set R2)) ↦ Set.mk_mem_prod hτ (mem_univ x))
    exact continuousOn_univ.1 h2
  have hsuppF : ∀ τ ∈ Icc a b, HasCompactSupport (fun x ↦ F (τ, x)) := fun τ hτ ↦
    IsCompact.of_isClosed_subset hK (isClosed_tsupport _)
      (closure_minimal (fun x hx ↦ by_contra fun h' ↦ (Function.mem_support.mp hx) (hz τ hτ x h'))
        Metric.isClosed_closedBall)
  have hint : ∀ τ ∈ Icc a b, Integrable (fun x ↦ F (τ, x)) volume := fun τ hτ ↦
    (hgc τ hτ).integrable_of_hasCompactSupport (hsuppF τ hτ)
  have hint' : ∀ τ ∈ Icc a b, Integrable (F' τ) volume := by
    intro τ hτ
    have hcτ : Continuous (F' τ) := by
      have h2 := hc.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x (_ : x ∈ (univ : Set R2)) ↦ Set.mk_mem_prod hτ (mem_univ x))
      exact continuousOn_univ.1 h2
    refine hcτ.integrable_of_hasCompactSupport ?_
    exact IsCompact.of_isClosed_subset hK (isClosed_tsupport _)
      (closure_minimal (fun x hx ↦ by_contra fun h' ↦ (Function.mem_support.mp hx) (hz' τ hτ x h'))
        Metric.isClosed_closedBall)
  refine ⟨F', fun x τ hτ ↦ hd x τ hτ, fun τ hτ ↦ hint τ hτ, hint', ?_⟩
  exact corrector_small_aux_paramInt (fun τ x ↦ F (τ, x)) F' _ hK
      (hc.mono (Set.prod_mono le_rfl (subset_univ _)))
    hd hz hz' hint hint'

/-- Differentiation under the integral sign for the vorticity part of a presentation whose phase and
coefficients are jointly `C^1` on `[a, b] × ℝ²` and vanish off a fixed ball: if the vorticity has
time derivative `D x` at every point, then it is integrable, `D` is integrable, and the integral has
time derivative `∫ D`. -/
theorem hasDerivWithinAt_integral_realOm {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ)
    (hXj : ContDiffOn ℝ 1 (fun z : ℝ × R2 ↦ X z.1 z.2) (Icc a b ×ˢ univ)) (N : ℝ)
    (P : Pres2) (r : ℝ)
    (hgj : ∀ (l : ℕ) (q : Fin 2),
      ContDiffOn ℝ 1 (fun z : ℝ × R2 ↦ P.om.g l q z.1 z.2) (Icc a b ×ˢ univ))
    (hgz : ∀ (l : ℕ) (q : Fin 2), ∀ τ ∈ Icc a b,
      ∀ x ∉ Metric.closedBall (0 : R2) r, P.om.g l q τ x = 0)
    {t : ℝ} (ht : t ∈ Icc a b) {D : R2 → ℝ}
    (hD : ∀ x, HasDerivWithinAt (fun τ ↦ Pres2.realOm X N P τ x) (D x) (Icc a b) t) :
    Integrable (fun x ↦ Pres2.realOm X N P t x) volume ∧ Integrable D volume ∧
      HasDerivWithinAt (fun τ ↦ ∫ x, Pres2.realOm X N P τ x) (∫ x, D x) (Icc a b) t := by
  have hkey := fun (l : ℕ) (q : Fin 2) ↦
    hasDerivWithinAt_integral_mul_cos_phase hab X hXj N l q (P.om.g l q) r (hgj l q) (hgz l q)
  choose F' hd hint hint' hder using hkey
  have hre : ∀ τ ∈ Icc a b, (∫ x, Pres2.realOm X N P τ x) =
      ∑ l ∈ Finset.range (P.om.L + 1), ∑ q : Fin 2, ∫ x,
        P.om.g l q τ x * Real.cos (Pres2.phase X N l q τ x) := by
    intro τ hτ
    unfold Pres2.realOm
    rw [integral_finsetSum _ fun l _ ↦ ?_]
    · exact Finset.sum_congr rfl fun l _ ↦ integral_finsetSum _ fun q _ ↦ hint l q τ hτ
    · exact integrable_finsetSum _ fun q _ ↦ hint l q τ hτ
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.range (P.om.L + 1)) fun l _ ↦
    HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun q _ ↦ hder l q t ht
  have hpt : ∀ x, (∑ l ∈ Finset.range (P.om.L + 1), ∑ q : Fin 2, F' l q t x) = D x := fun x ↦
    (uniqueDiffOn_Icc hab t ht).eq_deriv _
      (HasDerivWithinAt.fun_sum (u := Finset.range (P.om.L + 1))
      fun l _ ↦ HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun q _ ↦
        hd l q x t ht) (hD x)
  have hintS : Integrable (fun x ↦ ∑ l ∈ Finset.range (P.om.L + 1),
      ∑ q : Fin 2, F' l q t x) volume :=
    integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun q _ ↦ hint' l q t ht
  refine ⟨integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun q _ ↦ hint l q t ht,
    hintS.congr (ae_of_all _ hpt), ?_⟩
  have hval : (∑ l ∈ Finset.range (P.om.L + 1), ∑ q : Fin 2, ∫ x, F' l q t x) = ∫ x, D x := by
    have e1 : ∀ l, (∑ q : Fin 2, ∫ x, F' l q t x) = ∫ x, ∑ q : Fin 2, F' l q t x := fun l ↦
      (integral_finsetSum _ fun q _ ↦ hint' l q t ht).symm
    simp_rw [e1]
    rw [← integral_finsetSum _ fun l _ ↦ (integrable_finsetSum _ fun q _ ↦ hint' l q t ht)]
    exact integral_congr_ae (ae_of_all _ hpt)
  exact (hsum.congr_of_mem (fun τ hτ ↦ hre τ hτ) ht).congr_deriv hval

/-- Above a threshold, the realised vorticity of piece `j ≥ 1` and its time derivative are
integrable, and the integral can be differentiated in time. -/
private theorem corrector_small_aux_dint (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ j, 1 ≤ j → ∀ t ∈ Icc B.tIn B.τ,
        Integrable (fun x ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev j) t x) volume ∧
        Integrable (fun x ↦ ((if j = 1 then Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
            else -Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x) +
            ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2,
              LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
                ((piece Pr p R Nprev j).om.g l q t) t x)) volume ∧
        HasDerivWithinAt (fun τ ↦ ∫ x, Pres2.realOm R.X p.N (piece Pr p R Nprev j) τ x)
          (∫ x, ((if j = 1 then Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
            else -Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x) +
            ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2,
              LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
                ((piece Pr p R Nprev j).om.g l q t) t x)) (Icc B.tIn B.τ) t := by
  obtain ⟨N1, h1⟩ := piece_jointSmooth Pr β Cg
  obtain ⟨N2, h2⟩ := corrector_small_aux_deriv Pr β Cg
  refine ⟨max N1 N2, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH j hj t ht
  have hN1 : N1 ≤ p.N := (le_max_left _ _).trans hpN
  have hN2 : N2 ≤ p.N := (le_max_right _ _).trans hpN
  have hjs := h1 p hpβ hN1 R K Nprev hG hH j hj
  have hD := h2 p hpβ hN2 R K Nprev hG hH j hj t ht
  have hwf := hH.wf
  have hab := hwf.tIn_lt
  have hsuppg : ∀ (l : ℕ) (q : Fin 2), ∀ τ ∈ Icc B.tIn B.τ,
      ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
        (piece Pr p R Nprev j).om.g l q τ x = 0 := by
    intro l q τ hτ x hx
    obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH τ hτ
    exact image_eq_zero_of_notMem_tsupport fun h ↦
      hx (Metric.ball_subset_closedBall (hball ((hsp j hj l q).2.1 h)))
  exact hasDerivWithinAt_integral_realOm hab R.X (corrector_small_aux_Xjoint R hwf) p.N _ _
    (fun l q ↦ ((hjs l q).2.1).of_le (by exact_mod_cast le_top)) hsuppg ht hD

/-- Above a threshold depending on `j`, the integral of the time derivative of the vorticity of
piece `j ≤ M` is at most `ν growth θ_seed N ^ (-Kexp)/T`, by the oscillatory integral bound applied
to each of its terms. -/
private theorem corrector_small_aux_dj (Pr : Profiles) (β Cg : ℝ) (Kexp : ℕ) (T : ℝ) (hT : 0 < T) :
    ∃ Nthr : ℝ, ∀ j : ℕ, 1 ≤ j → ∃ Nj : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N → Nj ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, j ≤ p.M →
        |∫ x, ((if j = 1 then Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
            else -Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x) +
            ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2,
              LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
                ((piece Pr p R Nprev j).om.g l q t) t x)| ≤ ((2 : ℝ) ^ p.M + 1) * 10 * (B.nu κ p.N *
                (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) / T) := by
  classical
  obtain ⟨Na, ha⟩ := corrector_small_aux_gterm β Cg Kexp T hT
    (fun p κ B R Nprev j l q t ↦ fun y ↦ (piece Pr p R Nprev j).om.g l q t y *
      ((p.N * l) * ∑ i : Fin 2, B.PMU p.M t y i * pd i (R.X t) y))
        (corrector_small_aux_envA Pr β Cg)
  obtain ⟨Nb, hb⟩ := corrector_small_aux_gterm β Cg Kexp T hT
    (fun p κ B R Nprev j l q t ↦ advect (B.PMU 1 t) ((piece Pr p R Nprev j).om.g l q t))
    (corrector_small_aux_envB Pr β Cg)
  obtain ⟨Nc, hc⟩ := corrector_small_aux_gterm β Cg Kexp T hT
    (fun p κ B R Nprev j l q t ↦ fun y ↦
      κ * ((l : ℝ) * (R.xi p.N t) 0) * (piece Pr p R Nprev j).th.g l q t y)
    (corrector_small_aux_envC Pr β Cg)
  obtain ⟨Nd, hd⟩ := corrector_small_aux_gterm β Cg Kexp T hT
    (fun p κ B R Nprev j l q t ↦ fun y ↦
      (piece Pr p R Nprev j).om.g l q t y * ((p.N * l) * R.RX t y))
    (corrector_small_aux_envD Pr β Cg)
  obtain ⟨Nf, hf⟩ := corrector_small_aux_gterm β Cg Kexp T hT
    (fun p κ B R Nprev j l q t ↦ (Ftilde Pr p R Nprev j).om.g l q t)
      (corrector_small_aux_envFt Pr β Cg)
  obtain ⟨Ni, hi⟩ := corrector_small_aux_gterm β Cg Kexp T hT
    (fun p κ B R Nprev _ l q t ↦ (insertionForce Pr p R Nprev).om.g l q t)
    (by obtain ⟨N, h⟩ := corrector_small_aux_envIns Pr β Cg; exact ⟨N, fun Kd j _ ↦ h Kd⟩)
  obtain ⟨Ma, ka⟩ := corrector_small_aux_envA Pr β Cg
  obtain ⟨Mb, kb⟩ := corrector_small_aux_envB Pr β Cg
  obtain ⟨Mc, kc⟩ := corrector_small_aux_envC Pr β Cg
  obtain ⟨Md, kd⟩ := corrector_small_aux_envD Pr β Cg
  obtain ⟨Mf, kf⟩ := corrector_small_aux_envFt Pr β Cg
  obtain ⟨Mi, ki⟩ := corrector_small_aux_envIns Pr β Cg
  refine ⟨max (max (max Na Nb) (max Nc Nd))
      (max (max Nf Ni) (max (max Ma Mb) (max (max Mc Md) (max Mf Mi)))),
    fun j hj ↦ ?_⟩
  obtain ⟨Nja, ha⟩ := ha j hj
  obtain ⟨Njb, hb⟩ := hb j hj
  obtain ⟨Njc, hc⟩ := hc j hj
  obtain ⟨Njd, hd⟩ := hd j hj
  obtain ⟨Nji, hi⟩ := hi j hj
  obtain ⟨Ca0, -, ka'⟩ := ka 0 j hj
  obtain ⟨Cb0, -, kb'⟩ := kb 0 j hj
  obtain ⟨Cc0, -, kc'⟩ := kc 0 j hj
  obtain ⟨Cd0, -, kd'⟩ := kd 0 j hj
  obtain ⟨Ci0, -, ki'⟩ := ki 0
  obtain ⟨Njf, hf'⟩ : ∃ Njf : ℝ, 2 ≤ j → ∀ (p : LayerParams), p.β = β → Nf ≤ p.N → Njf ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        |∫ x, (Ftilde Pr p R Nprev (j - 1)).om.g l q t x * Real.cos (Pres2.phase R.X p.N l q t x)| ≤
          B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) / T := by
    by_cases hj2 : 2 ≤ j
    · obtain ⟨Njf, h⟩ := hf (j - 1) (by omega)
      exact ⟨Njf, fun _ p hpβ hpN hpNj κ B R K Nprev hG hH hA t ht l q hl ↦
        (h p hpβ hpN hpNj R K Nprev hG hH hA t ht l q hl).1⟩
    · exact ⟨0, fun h ↦ absurd h hj2⟩
  obtain ⟨_, kf'⟩ : ∃ _ : ℝ, 2 ≤ j → ∀ (p : LayerParams), p.β = β → Mf ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
        ContDiff ℝ (⊤ : ℕ∞) ((Ftilde Pr p R Nprev (j - 1)).om.g l q t) ∧
        tsupport ((Ftilde Pr p R Nprev (j - 1)).om.g l q t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    by_cases hj2 : 2 ≤ j
    · obtain ⟨C, -, h⟩ := kf 0 (j - 1) (by omega)
      exact ⟨C, fun _ p hpβ hpN κ B R K Nprev hG hH hA t ht l q hl ↦
        ⟨(h p hpβ hpN R K Nprev hG hH hA t ht l q hl).1,
          (h p hpβ hpN R K Nprev hG hH hA t ht l q hl).2.1⟩⟩
    · exact ⟨0, fun h ↦ absurd h hj2⟩
  refine ⟨max (max (max Nja Njb) (max Njc Njd)) (max Nji Njf), ?_⟩
  intro p hpβ hpN hpNj κ B R K Nprev hG hH hA t ht hjM
  have hNa : Na ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hpN
  have hNb : Nb ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hpN
  have hNc : Nc ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hpN
  have hNd : Nd ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hpN
  have hR := le_trans (le_max_right _ _) hpN
  have hNf : Nf ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hNi : Ni ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hR2 := le_trans (le_max_right _ _) hR
  have hMa : Ma ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR2
  have hMb : Mb ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR2
  have hR3 := le_trans (le_max_right _ _) hR2
  have hMc : Mc ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR3
  have hMd : Md ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR3
  have hMf : Mf ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR3
  have hMi : Mi ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR3
  have hNja : Nja ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hpNj
  have hNjb : Njb ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hpNj
  have hNjc : Njc ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hpNj
  have hNjd : Njd ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hpNj
  have hNji : Nji ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpNj
  have hNjf : Njf ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpNj
  set Xb : ℝ := B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ))
  obtain ⟨hNpos, -, hν0, -⟩ := env_basic_pos p R hG hA 1 t ht
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hΘ : 0 < p.thetaSeed := by unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hNpos _
  have hXb0 : 0 ≤ Xb := by positivity
  have hXT : 0 ≤ Xb / T := div_nonneg hXb0 hT.le
  have hX : Differentiable ℝ (R.X t) := Analysis.R10_propagator_aux1 (R.Xt t)
  have hXc : Continuous (R.X t) := hX.continuous
  have hphc : ∀ (l : ℕ) (q : Fin 2), Continuous (fun x ↦ Real.cos (Pres2.phase R.X p.N l q t x)) :=
    fun l q ↦ by
    unfold Pres2.phase; exact Real.continuous_cos.comp
        ((continuous_const.mul hXc).add continuous_const)
  have hcpt : ∀ {g : R2 → ℝ}, tsupport g ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      HasCompactSupport g :=
    fun hg ↦ IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (p.gammaStar * p.ell))
      (isClosed_tsupport _) (hg.trans Metric.ball_subset_closedBall)
  have hcc : ∀ {g : R2 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      tsupport g ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) →
      Continuous g ∧ HasCompactSupport g := fun hs hsup ↦ ⟨hs.continuous, hcpt hsup⟩
  have h2M : (2 : ℝ) ≤ (2 : ℝ) ^ p.M + 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ p.M := one_le_pow₀ (by norm_num)
    linarith
  have hLm : ∀ (l : ℕ) (q : Fin 2),
      Integrable (fun x ↦ LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
        ((piece Pr p R Nprev j).om.g l q t) t x) volume ∧
      |∫ x, LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
        ((piece Pr p R Nprev j).om.g l q t) t x| ≤
        4 * (Xb / T) := by
    intro l q
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · obtain ⟨-, -, -, -, hbθ, hbω, -, -⟩ := piece_bands Pr p R Nprev j hj
      have e : (fun x ↦ LmodeOm R p.N 0 q ((piece Pr p R Nprev j).th.g 0 q t)
          ((piece Pr p R Nprev j).om.g 0 q t) t x) = fun _ ↦ 0 := by
        funext x; rw [hbθ q t, hbω q t]; exact corrector_small_aux_lm0 R p.N 0 q t x
      rw [e, integral_zero, abs_zero]
      exact ⟨integrable_zero _ _ _, by positivity⟩
    · have sa := ka' p hpβ hMa R K Nprev hG hH hA t ht l q hl
      have sb := kb' p hpβ hMb R K Nprev hG hH hA t ht l q hl
      have sc := kc' p hpβ hMc R K Nprev hG hH hA t ht l q hl
      have sd := kd' p hpβ hMd R K Nprev hG hH hA t ht l q hl
      obtain ⟨iL, bL⟩ := corrector_small_aux_lmInt R p.N l q ((piece Pr p R Nprev j).th.g l q t)
        ((piece Pr p R Nprev j).om.g l q t) t hX (hcc sa.1 sa.2.1) (hcc sb.1 sb.2.1)
          (hcc sc.1 sc.2.1)
        (hcc sd.1 sd.2.1)
      have ba := (ha p hpβ hNa hNja R K Nprev hG hH hA t ht l q hl).2
      have bb := (hb p hpβ hNb hNjb R K Nprev hG hH hA t ht l q hl).1
      have bc := (hc p hpβ hNc hNjc R K Nprev hG hH hA t ht l q hl).1
      have bd := (hd p hpβ hNd hNjd R K Nprev hG hH hA t ht l q hl).2
      refine ⟨iL, bL.trans ?_⟩
      linarith
  have hS : Integrable (fun x ↦
      (if j = 1 then Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
        else -Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x)) volume ∧
      |∫ x, (if j = 1 then Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
        else -Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x)| ≤
          ((2 : ℝ) ^ p.M + 1) * 2 * (Xb / T) := by
    rcases eq_or_ne j 1 with rfl | hj1
    · simp only [ite_true]
      have hcoef := fun x ↦ insertionForce_coef Pr p R Nprev t x
      have hL1 : (insertionForce Pr p R Nprev).om.L = 1 := (hcoef 0).2.2.2.2
      have hmode : ∀ (l : ℕ) (q : Fin 2),
          Integrable (fun x ↦ (insertionForce Pr p R Nprev).om.g l q t x *
            Real.cos (Pres2.phase R.X p.N l q t x)) volume ∧
          |∫ x, (insertionForce Pr p R Nprev).om.g l q t x *
            Real.cos (Pres2.phase R.X p.N l q t x)| ≤ Xb / T := by
        intro l q
        by_cases h10 : (l, q) = (1, (0 : Fin 2))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h10
          have si := ki' p hpβ hMi R K Nprev hG hH hA t ht 1 0 le_rfl
          exact ⟨((hcc si.1 si.2.1).1.mul (hphc 1 0)).integrable_of_hasCompactSupport
              (hcc si.1 si.2.1).2.mul_right,
            (hi p hpβ hNi hNji R K Nprev hG hH hA t ht 1 0 le_rfl).1⟩
        · have e :
              (fun x ↦ (insertionForce Pr p R Nprev).om.g l q t x *
                Real.cos (Pres2.phase R.X p.N l q t x)) =
              fun _ ↦ 0 := by cas
          rw [e, integral_zero, abs_zero]
          exact ⟨integrable_zero _ _ _, hXT⟩
      have e : (fun x ↦ Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x) = fun x ↦
          ∑ l ∈ Finset.range 2, ∑ q : Fin 2,
            (insertionForce Pr p R Nprev).om.g l q t x *
              Real.cos (Pres2.phase R.X p.N l q t x) := by
        rfl
      rw [e]
      refine ⟨integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun q _ ↦ (hmode l q).1, ?_⟩
      rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun q _ ↦ (hmode l q).1]
      calc |∑ l ∈ Finset.range 2, ∫ x, ∑ q : Fin 2,
              (insertionForce Pr p R Nprev).om.g l q t x * Real.cos (Pres2.phase R.X p.N l q t x)|
          ≤ ∑ l ∈ Finset.range 2, |∫ x, ∑ q : Fin 2,
              (insertionForce Pr p R Nprev).om.g l q t x *
                Real.cos (Pres2.phase R.X p.N l q t x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range 2, ∑ _ : Fin 2, (Xb / T) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [integral_finsetSum _ fun q _ ↦ (hmode l q).1]
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ (hmode l q).2)
        _ = 2 * 2 * (Xb / T) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                Finset.card_range, nsmul_eq_mul]
            push_cast; ring
        _ ≤ ((2 : ℝ) ^ p.M + 1) * 2 * (Xb / T) := by gcongr
    · simp only [ite_eq_right hj1]
      have hj2 : 2 ≤ j := by omega
      obtain ⟨-, -, -, hLF, -, -, -, hbF⟩ := piece_bands Pr p R Nprev (j - 1) (by omega)
      have hmode : ∀ (l : ℕ) (q : Fin 2),
          Integrable (fun x ↦ (Ftilde Pr p R Nprev (j - 1)).om.g l q t x *
            Real.cos (Pres2.phase R.X p.N l q t x)) volume ∧
          |∫ x, (Ftilde Pr p R Nprev (j - 1)).om.g l q t x *
            Real.cos (Pres2.phase R.X p.N l q t x)| ≤ Xb / T := by
        intro l q
        rcases Nat.eq_zero_or_pos l with rfl | hl
        · have e :
              (fun x ↦ (Ftilde Pr p R Nprev (j - 1)).om.g 0 q t x *
                Real.cos (Pres2.phase R.X p.N 0 q t x)) =
              fun _ ↦ 0 := by cas
          rw [e, integral_zero, abs_zero]
          exact ⟨integrable_zero _ _ _, hXT⟩
        · have sf := kf' hj2 p hpβ hMf R K Nprev hG hH hA t ht l q hl
          exact ⟨((hcc sf.1 sf.2).1.mul (hphc l q)).integrable_of_hasCompactSupport
              (hcc sf.1 sf.2).2.mul_right,
            hf' hj2 p hpβ hNf hNjf R K Nprev hG hH hA t ht l q hl⟩
      have e : (fun x ↦ -Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x) = fun x ↦
          -(∑ l ∈ Finset.range ((Ftilde Pr p R Nprev (j - 1)).om.L + 1), ∑ q : Fin 2,
            (Ftilde Pr p R Nprev (j - 1)).om.g l q t x *
              Real.cos (Pres2.phase R.X p.N l q t x)) := by
        rfl
      rw [e]
      have iS : Integrable (fun x ↦
          ∑ l ∈ Finset.range ((Ftilde Pr p R Nprev (j - 1)).om.L + 1), ∑ q : Fin 2,
          (Ftilde Pr p R Nprev (j - 1)).om.g l q t x *
            Real.cos (Pres2.phase R.X p.N l q t x)) volume :=
        integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun q _ ↦ (hmode l q).1
      refine ⟨iS.neg, ?_⟩
      rw [integral_neg, abs_neg, integral_finsetSum _ fun l _ ↦
          integrable_finsetSum _ fun q _ ↦ (hmode l q).1]
      have hcard : (((Ftilde Pr p R Nprev (j - 1)).om.L + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ p.M + 1 := by
        have h2 : 2 ^ (j - 1 + 1) ≤ 2 ^ p.M := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : ((Ftilde Pr p R Nprev (j - 1)).om.L : ℝ) ≤ (2 : ℝ) ^ p.M := by
          exact_mod_cast hLF.trans h2
        push_cast; linarith
      calc |∑ l ∈ Finset.range ((Ftilde Pr p R Nprev (j - 1)).om.L + 1), ∫ x, ∑ q : Fin 2,
              (Ftilde Pr p R Nprev (j - 1)).om.g l q t x * Real.cos (Pres2.phase R.X p.N l q t x)|
          ≤ ∑ l ∈ Finset.range ((Ftilde Pr p R Nprev (j - 1)).om.L + 1), |∫ x, ∑ q : Fin 2,
              (Ftilde Pr p R Nprev (j - 1)).om.g l q t x *
                Real.cos (Pres2.phase R.X p.N l q t x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range ((Ftilde Pr p R Nprev (j - 1)).om.L + 1), ∑ _ : Fin 2, (Xb / T) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [integral_finsetSum _ fun q _ ↦ (hmode l q).1]
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ (hmode l q).2)
        _ = (((Ftilde Pr p R Nprev (j - 1)).om.L + 1 : ℕ) : ℝ) * 2 * (Xb / T) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                Finset.card_range, nsmul_eq_mul]
            push_cast; ring
        _ ≤ ((2 : ℝ) ^ p.M + 1) * 2 * (Xb / T) := by gcongr
  obtain ⟨-, hL, -⟩ := piece_bands Pr p R Nprev j hj
  have hcardL : (((piece Pr p R Nprev j).om.L + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ p.M + 1 := by
    have h2 : 2 ^ j ≤ 2 ^ p.M := Nat.pow_le_pow_right (by norm_num) hjM
    have : ((piece Pr p R Nprev j).om.L : ℝ) ≤ (2 : ℝ) ^ p.M := by exact_mod_cast hL.trans h2
    push_cast; linarith
  have iLsum : Integrable (fun x ↦
      ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2,
      LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
        ((piece Pr p R Nprev j).om.g l q t) t x) volume :=
    integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun q _ ↦ (hLm l q).1
  rw [integral_add hS.1 iLsum, integral_finsetSum _ fun l _ ↦
      integrable_finsetSum _ fun q _ ↦ (hLm l q).1]
  calc |(∫ x, (if j = 1 then Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
          else -Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x)) +
          ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∫ x, ∑ q : Fin 2,
            LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
              ((piece Pr p R Nprev j).om.g l q t) t x|
      ≤ |∫ x, (if j = 1 then Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
          else -Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x)| +
          |∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∫ x, ∑ q : Fin 2,
            LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
              ((piece Pr p R Nprev j).om.g l q t) t x| :=
        abs_add_le _ _
    _ ≤ ((2 : ℝ) ^ p.M + 1) * 2 * (Xb / T) +
          ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2, 4 * (Xb / T) := by
        refine add_le_add hS.2 ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun l _ ↦ ?_))
        rw [integral_finsetSum _ fun q _ ↦ (hLm l q).1]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ (hLm l q).2)
    _ = ((2 : ℝ) ^ p.M + 1) * 2 * (Xb / T) + (((piece Pr p R Nprev j).om.L + 1 : ℕ) : ℝ) *
        8 * (Xb / T) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ ((2 : ℝ) ^ p.M + 1) * 2 * (Xb / T) + ((2 : ℝ) ^ p.M + 1) * 8 * (Xb / T) := by gcongr
    _ = ((2 : ℝ) ^ p.M + 1) * 10 * (Xb / T) := by ring

/-- The time derivative of the correction coefficient is tiny: above a threshold,
`|c'(t)| ≤ ν growth θ_seed N ^ (-Kexp)` on the stage. -/
private theorem corrector_small_aux_cprime (Pr : Profiles) (β Cg : ℝ) (Kexp : ℕ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        |derivWithin (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) t| ≤
            B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) := by
  classical
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set T : ℝ := ((Mβ : ℝ) + 1) * (((2 : ℝ) ^ Mβ + 1) * 10) with hTdef
  have hT : 0 < T := by positivity
  obtain ⟨N1, hdj⟩ := corrector_small_aux_dj Pr β Cg Kexp T hT
  obtain ⟨N2, hdi⟩ := corrector_small_aux_dint Pr β Cg
  have hdj' : ∀ j : ℕ, ∃ Nj : ℝ, 1 ≤ j → ∀ (p : LayerParams), p.β = β → N1 ≤ p.N → Nj ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, j ≤ p.M →
        |∫ x, ((if j = 1 then Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
            else -Pres2.realOm R.X p.N (Ftilde Pr p R Nprev (j - 1)) t x) +
            ∑ l ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∑ q : Fin 2,
              LmodeOm R p.N l q ((piece Pr p R Nprev j).th.g l q t)
                ((piece Pr p R Nprev j).om.g l q t) t x)| ≤ ((2 : ℝ) ^ p.M + 1) * 10 * (B.nu κ p.N *
                (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) / T) := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨Nj, h⟩ := hdj j hj
      exact ⟨Nj, fun _ ↦ h⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose Nj hNj using hdj'
  obtain ⟨N3, hN3⟩ := corrector_small_aux_unifN Nj (Mβ + 1)
  refine ⟨max N1 (max N2 N3), ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht
  have hN1 : N1 ≤ p.N := (le_max_left _ _).trans hpN
  have hN2 : N2 ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hpN
  have hN3' : N3 ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hpN
  have hM : p.M = Mβ := by simp [LayerParams.M, hMβ, hpβ]
  have hwf := hH.wf
  have hab := hwf.tIn_lt
  have hD := fun (j : ℕ) (hj : 1 ≤ j) ↦ hdi p hpβ hN2 R K Nprev hG hH j hj
  have heq : ∀ τ ∈ Icc B.tIn B.τ, corrCoeff Pr p R Nprev τ =
      -(∑ j ∈ Finset.range p.M, ∫ x, Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) τ x) := by
    intro τ hτ
    unfold corrCoeff
    congr 1
    have h1 : (fun x ↦ omegaPieces Pr p R Nprev τ x) =
        fun x ↦ ∑ j ∈ Finset.range p.M, Pres2.realOm R.X p.N (piece Pr p R Nprev (j + 1)) τ x := by
      funext x
      unfold omegaPieces
      rw [Finset.sum_range_succ']
      have hz : Pres2.realOm R.X p.N (piece Pr p R Nprev 0) τ x = 0 := by
        simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
      rw [hz, add_zero]
    rw [show (∫ x, omegaPieces Pr p R Nprev τ x) = ∫ x,
        (fun x ↦ omegaPieces Pr p R Nprev τ x) x from rfl, h1]
    exact integral_finsetSum _ fun j _ ↦ (hD (j + 1) (Nat.succ_pos j) τ hτ).1
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.range p.M) fun j _ ↦
    (hD (j + 1) (Nat.succ_pos j) t ht).2.2
  have hder := hsum.neg.congr_of_mem (fun τ hτ ↦ heq τ hτ) ht
  rw [hder.derivWithin (uniqueDiffOn_Icc hab t ht), abs_neg]
  set Xb : ℝ := B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ))
  obtain ⟨hNpos, -, hν0, -⟩ := env_basic_pos p R hG hA 1 t ht
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hΘ : 0 < p.thetaSeed := by unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hNpos _
  calc |∑ j ∈ Finset.range p.M, ∫ x,
        ((if (j + 1) = 1 then Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
            else -Pres2.realOm R.X p.N (Ftilde Pr p R Nprev ((j + 1) - 1)) t x) +
            ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
              LmodeOm R p.N l q ((piece Pr p R Nprev (j + 1)).th.g l q t)
                ((piece Pr p R Nprev (j + 1)).om.g l q t) t x)|
      ≤ ∑ j ∈ Finset.range p.M, |∫ x,
        ((if (j + 1) = 1 then Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t x
            else -Pres2.realOm R.X p.N (Ftilde Pr p R Nprev ((j + 1) - 1)) t x) +
            ∑ l ∈ Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1), ∑ q : Fin 2,
              LmodeOm R p.N l q ((piece Pr p R Nprev (j + 1)).th.g l q t)
                ((piece Pr p R Nprev (j + 1)).om.g l q t) t x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range p.M, ((2 : ℝ) ^ p.M + 1) * 10 * (Xb / T) :=
        Finset.sum_le_sum fun j hj ↦ hNj (j + 1) (by omega) p hpβ hN1
          ((hN3 (j + 1) (by have := Finset.mem_range.mp hj; omega)).trans hN3') R K
            Nprev hG hH hA t ht
          (by have := Finset.mem_range.mp hj; omega)
    _ = (p.M : ℝ) * (((2 : ℝ) ^ p.M + 1) * 10 * (Xb / T)) := by norm_num
    _ ≤ ((Mβ : ℝ) + 1) * (((2 : ℝ) ^ Mβ + 1) * 10 * (Xb / T)) := by
        rw [hM]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Xb := by rw [hTdef]; field_simp

/-- The correction is smaller than any power of `N`. For every `Kexp`, above a threshold, `|c(t)|`
and `|c'(t)|` are at most `ν growth θ_seed N ^ (-Kexp)` on the stage. The pieces oscillate on
harmonics `l ≥ 1` with nonvanishing phase gradient, so their mean is beaten by nonstationary
phase. -/
theorem corrector_small (Pr : Profiles) (β Cg : ℝ) (Kexp : ℕ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        |corrCoeff Pr p R Nprev t| ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) ∧
        |derivWithin (corrCoeff Pr p R Nprev) (Icc B.tIn B.τ) t| ≤
          B.nu κ p.N * (R.growth t * p.thetaSeed) * p.N ^ (-(Kexp : ℝ)) := by
  obtain ⟨N1, h1⟩ := corrector_small_aux_c Pr β Cg Kexp
  obtain ⟨N2, h2⟩ := corrector_small_aux_cprime Pr β Cg Kexp
  refine ⟨max N1 N2, fun p hpβ hpN κ B R K Nprev hG hH hA t ht ↦ ⟨?_, ?_⟩⟩
  · exact h1 p hpβ ((le_max_left _ _).trans hpN) R K Nprev hG hH hA t ht
  · exact h2 p hpβ ((le_max_right _ _).trans hpN) R K Nprev hG hH hA t ht

/-- The phase of the layer is smooth at each time. -/
theorem uLayer_decay_X_aux {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (t : ℝ) :
    ContDiff ℝ ∞ (R.X t) := by
  have hE : R.X t = Analysis.taylorTrunc M (Analysis.Poly.eval (R.Xt t)) := by
    funext y
    change Analysis.Poly.eval (R.Xt t) y = _
    conv_lhs => rw [← Analysis.D3_1_jet_eval M (R.Xt t)]
    rw [Analysis.D3_1_eval_jet]
  rw [hE, Analysis.taylorTrunc_eq_sum_monom]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ Analysis.const_mul_monom_contDiff _ _ _

end Layer
end BoussinesqBlowup
