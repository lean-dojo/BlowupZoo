/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic

import BoussinesqBlowup.Original.Layer.Objects
import BoussinesqBlowup.Original.Layer.Strain
public import BoussinesqBlowup.Original.TowerData.Extension
import BoussinesqBlowup.Original.TowerData.Increments
public import BoussinesqBlowup.Original.TowerData.Base
import BoussinesqBlowup.Original.Layer.Propagator
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The reduced equations read off a tower

Facts that connect the stored data of a tower with the reduced system of chapter 03. The site
gradients of the layers differ from the model gradients `DM` and `GM`, built from the amplitudes and
unit wave vectors, by at most the sum of the jet errors (`site_coefficients_perturbed`). The stirrer
contributes `ψ' J` to the velocity gradient at the site (`steering_site_gradient`). Once the ramp is
over, the amplitudes of a layer solve the reduced equations `Θ' = -(ξ^⊥ · G) Ω / |ξ|^2` and
`Ω' = κ ξ₀ Θ` (`reduced_amplitude_exact`).

`ClassFacts` collects the quantitative facts about stage `k` up to time `t` that the run class
needs: excursion and window lengths, the lever clock and the stirrer rate.
-/

public section

noncomputable section
open Real Set MeasureTheory Finset

namespace BoussinesqBlowup
namespace TowerEstimates

open Layer Tower

/-- The total jet error of the layers below `i`, divided by `1.84`. -/
@[expose] def epsUpTo (eps : ℕ → ℝ) (i : ℕ) : ℝ := ∑ i' ∈ range i, eps i' / 1.84

/-- Under `Abs10UpTo`, the total jet error below `i ≤ kmax` is nonnegative, at most the total up to
`kmax`, and at most `1e-8`. -/
theorem epsUpTo_le (eps ψ₀ : ℕ → ℝ) (kmax : ℕ) (h : Abs10UpTo kmax eps ψ₀) (i : ℕ) (hi : i ≤ kmax) :
    0 ≤ epsUpTo eps i ∧ epsUpTo eps i ≤ (∑ j ∈ range kmax, eps j) / 1.84 ∧
      (∑ j ∈ range kmax, eps j) / 1.84 ≤ 1e-8 := by
  obtain ⟨_, hnn, hsum⟩ := h
  have hnn' : ∀ j : ℕ, j ∈ Finset.range kmax → 0 ≤ eps j := fun j hj ↦
    (hnn j (Finset.mem_range.mp hj)).1
  refine ⟨?_, ?_, hsum⟩
  · unfold epsUpTo
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have : j ∈ Finset.range kmax := by grind
    exact div_nonneg (hnn' j this) (by norm_num)
  · unfold epsUpTo
    rw [Finset.sum_div]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) fun j hj _ ↦ ?_
    exact div_nonneg (hnn' j hj) (by norm_num)

namespace TowerData
open Tower.TowerData

variable {κ : ℝ} {Pr : Profiles} (T : Tower.TowerData κ Pr)

/-- The temperature amplitude of layer `i` at time `t'`. -/
@[expose] def ThetaS (i : ℕ) (t' : ℝ) : ℝ := T.Theta i t'

/-- The vorticity amplitude of layer `i` at time `t'`. -/
@[expose] def OmegaS (i : ℕ) (t' : ℝ) : ℝ := T.Omega i t'

/-- The model velocity gradient at the site seen by layer `i`: the class `M` gradient built from the
stirrer rate, the vorticity amplitudes and the unit wave vectors of the layers below. -/
@[expose] def DM (i : ℕ) (t' : ℝ) : R2 →L[ℝ] R2 :=
  classMGradient (deriv T.ψ t') (fun i' ↦ OmegaS T i' t') (fun i' ↦ unitVec (T.xi i' t')) i

/-- The model temperature gradient at the site seen by layer `i`, the sum of `Θ ξ` over the layers
below. -/
@[expose] def GM (i : ℕ) (t' : ℝ) : R2 := ∑ i' ∈ range i, ThetaS T i' t' • T.xi i' t'

/-- For `|x| < 2` the derivative of a steering profile at `x` is the functional `v ↦ x · v`. -/
private theorem steering_site_gradient_aux1 (H : R2 → ℝ) (hH : IsSteeringProfile H) (x : R2)
    (hx : ‖x‖ < 2) :
    fderiv ℝ H x = innerSL ℝ x := by
  have hev : H =ᶠ[nhds x] fun y ↦ (2 : ℝ)⁻¹ • ‖y‖ ^ 2 := by
    have hxB : x ∈ Metric.ball (0 : R2) 2 := by simpa using hx
    filter_upwards [Metric.isOpen_ball.mem_nhds hxB] with y hy
    rw [hH.core y (le_of_lt (by simpa using hy)), smul_eq_mul]
    ring
  rw [hev.fderiv_eq]
  have hd : HasFDerivAt (fun y : R2 ↦ (2 : ℝ)⁻¹ • ‖y‖ ^ 2) ((2 : ℝ)⁻¹ • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (2 : ℝ)⁻¹
  rw [hd.fderiv, two_smul, smul_add, ← add_smul]
  norm_num

/-- Near the origin `∇^⊥H` is the rotation `J x`. -/
theorem steering_site_gradient_aux2 (H : R2 → ℝ) (hH : IsSteeringProfile H) (x : R2)
    (hx : ‖x‖ < 2) :
    perpGrad H x = Jop x := by
  have hin : ∀ (i : Fin 2) (v : R2), inner ℝ (e i) v = v i := by
    intro i v; simp [e, EuclideanSpace.inner_single_left]
  have hin' : ∀ (i : Fin 2) (v : R2), inner ℝ v (e i) = v i := by
    intro i v; rw [real_inner_comm]; exact hin i v
  unfold perpGrad pd
  rw [steering_site_gradient_aux1 H hH x hx]
  simp only [innerSL_apply_apply, Jop, sub_apply, ContinuousLinearMap.smulRight_apply, hin, hin']
  module

/-- The velocity gradient of the stirrer at the site is `ψ'(t) J`. -/
theorem steering_site_gradient (t' : ℝ) : fderiv ℝ (T.uSt t') 0 = (deriv T.ψ t') • Jop := by
  have hev : T.uSt t' =ᶠ[nhds 0] ⇑((deriv T.ψ t') • Jop) := by
    filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
    rw [smul_apply, Tower.TowerData.uSt,
      steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
  rw [hev.fderiv_eq, ContinuousLinearMap.fderiv]

/-- The site gradients are close to the model ones. If the layers below `i` satisfy the jet bounds
with errors `eps`, then `‖Dlt - DM‖ ≤ ∑ eps i' σ_{i'}` and `‖Glt - GM‖ ≤ ∑ eps i' A_{i'}`. -/
theorem site_coefficients_perturbed (eps : ℕ → ℝ) (i : ℕ) (t' : ℝ)
    (h : ∀ i' < i, Tower.SiteJetBounds T eps i' t') :
    ‖T.Dlt i t' - DM T i t'‖ ≤ ∑ i' ∈ range i, eps i' * T.sigmaFlat i' ∧
      ‖T.Glt i t' - GM T i t'‖ ≤ ∑ i' ∈ range i, eps i' * T.Agrad i' t' := by
  have hmem : ∀ i' ∈ Finset.range i, i' < i := fun i' hi' ↦ Finset.mem_range.mp hi'
  have hev : T.uSt t' =ᶠ[nhds 0] ⇑((deriv T.ψ t') • Jop) := by
    filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
    rw [smul_apply, Tower.TowerData.uSt,
      steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
  have hdSt : DifferentiableAt ℝ (T.uSt t') 0 :=
    ((deriv T.ψ t') • Jop).differentiableAt.congr_of_eventuallyEq hev
  have hfSt : fderiv ℝ (T.uSt t') 0 = (deriv T.ψ t') • Jop := steering_site_gradient T t'
  have hdu : ∀ i' ∈ Finset.range i, DifferentiableAt ℝ (T.uL i' t') 0 :=
    fun i' hi' ↦ (h i' (hmem i' hi')).diffu
  have hdθ : ∀ i' ∈ Finset.range i, DifferentiableAt ℝ (T.θL i' t') 0 :=
    fun i' hi' ↦ (h i' (hmem i' hi')).diffθ
  constructor
  · have hU : (T.bg i t').U t' = fun x ↦ T.uSt t' x + ∑ i' ∈ Finset.range i, T.uL i' t' x := by
      funext x; simp [Tower.TowerData.bg, Tower.TowerData.Ult]
    have hD : T.Dlt i t' = fderiv ℝ (T.uSt t') 0 + ∑ i' ∈ Finset.range i,
        fderiv ℝ (T.uL i' t') 0 := by
      rw [Tower.TowerData.Dlt, Background.D, hU, fderiv_fun_add hdSt (DifferentiableAt.fun_sum hdu),
        fderiv_fun_sum hdu]
    rw [hD, hfSt, DM, classMGradient]
    simp only [OmegaS]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' hi' ↦ ?_)
    have := (h i' (hmem i' hi')).vel
    simpa [unitVec, one_div] using this
  · have hTh : (T.bg i t').Th t' = fun x ↦ ∑ i' ∈ Finset.range i, T.θL i' t' x := by
      funext x; simp [Tower.TowerData.bg, Tower.TowerData.Thlt]
    have hpd : ∀ j : Fin 2, pd j ((T.bg i t').Th t') 0 = ∑ i' ∈ Finset.range i,
        pd j (T.θL i' t') 0 := by
      intro j
      simp only [pd, hTh]
      rw [fderiv_fun_sum hdθ, _root_.sum_apply]
    have hG : T.Glt i t' =
        ∑ i' ∈ Finset.range i, ((pd 0 (T.θL i' t') 0) • e 0 + (pd 1 (T.θL i' t') 0) • e 1) := by
      rw [Tower.TowerData.Glt, Background.G, hpd 0, hpd 1, Finset.sum_smul, Finset.sum_smul,
        ← Finset.sum_add_distrib]
    rw [hG, GM]
    simp only [ThetaS]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' hi' ↦ ?_)
    exact (h i' (hmem i' hi')).theta

/-- A constant function has zero partial derivatives at the origin. -/
private theorem reduced_amplitude_exact_aux_pd_const (c : ℝ) (i : Fin 2) :
    pd i (fun _ : R2 ↦ c) 0 = 0 := by
  simp [pd]

/-- The linear part of a polynomial is its gradient at the origin. -/
theorem reduced_amplitude_exact_aux_linVec {M : ℕ} (G : Analysis.Poly M) :
    Analysis.Poly.linVec G = (pd 0 (Analysis.Poly.eval G) 0) • e 0 +
      (pd 1 (Analysis.Poly.eval G) 0) • e 1 := by
  have h10 : G.coeff 1 0 = pd 0 (Analysis.Poly.eval G) 0 := by
    by_cases hM : 1 ≤ M
    · have hc : G.coeff 1 0 =
          (Analysis.jet M (Analysis.Poly.eval G)).coeff 1 0 := by rw [Analysis.D3_1_jet_eval]
      rw [hc]
      simp only [Analysis.Poly.coeff, dite_eq_left (show 1 + 0 ≤ M by omega)]
      rfl
    · obtain rfl : M = 0 := by omega
      have hconst : Analysis.Poly.eval G = fun _ ↦ ∑ ij : Analysis.Idx 0, G ij := by
        funext x; unfold Analysis.Poly.eval; refine Finset.sum_congr rfl fun ij _ ↦ ?_
        have h1 : (ij.1.1 : ℕ) = 0 := by have := ij.1.1.isLt; omega
        have h2 : (ij.1.2 : ℕ) = 0 := by have := ij.1.2.isLt; omega
        rw [h1, h2]; simp
      rw [hconst, reduced_amplitude_exact_aux_pd_const]
      simp [Analysis.Poly.coeff]
  have h01 : G.coeff 0 1 = pd 1 (Analysis.Poly.eval G) 0 := by
    by_cases hM : 1 ≤ M
    · have hc : G.coeff 0 1 =
          (Analysis.jet M (Analysis.Poly.eval G)).coeff 0 1 := by rw [Analysis.D3_1_jet_eval]
      rw [hc]
      simp only [Analysis.Poly.coeff, dite_eq_left (show 0 + 1 ≤ M by omega)]
      rfl
    · obtain rfl : M = 0 := by omega
      have hconst : Analysis.Poly.eval G = fun _ ↦ ∑ ij : Analysis.Idx 0, G ij := by
        funext x; unfold Analysis.Poly.eval; refine Finset.sum_congr rfl fun ij _ ↦ ?_
        have h1 : (ij.1.1 : ℕ) = 0 := by have := ij.1.1.isLt; omega
        have h2 : (ij.1.2 : ℕ) = 0 := by have := ij.1.2.isLt; omega
        rw [h1, h2]; simp
      rw [hconst, reduced_amplitude_exact_aux_pd_const]
      simp [Analysis.Poly.coeff]
  rw [← h10, ← h01]
  ext j
  fin_cases j <;> simp [Analysis.Poly.linVec, e]

/-- The square root identities `N sqrt(κ'/A) sqrt(κ' A) = κ' N` and `sqrt(κ' A)/A = sqrt(κ'/A)`. -/
private theorem reduced_amplitude_exact_aux_sqrt (κ' A N : ℝ) (hκ : 0 < κ') (hA : 0 < A) :
    N * Real.sqrt (κ' / A) * Real.sqrt (κ' * A) = κ' * N ∧
      Real.sqrt (κ' * A) / A = Real.sqrt (κ' / A) := by
  have hsA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
  have hsκ : Real.sqrt κ' * Real.sqrt κ' = κ' := Real.mul_self_sqrt hκ.le
  rw [Real.sqrt_div hκ.le, Real.sqrt_mul hκ.le]
  constructor
  · field_simp
    linear_combination N * hsκ
  · field_simp
    linear_combination hsA

/-- Once the start-up ramp is over the layer amplitudes solve the reduced equations, the one for
`Theta` wherever the wave vector is nonzero. -/
theorem reduced_amplitude_hasDerivAt (m : ℕ) (hm : 1 ≤ m) (hκ : 0 < κ)
    (hA4 : 0 < T.Aflat4 m) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hK : T.IsKinOn m τ' R) (hN : 0 < T.N (m - 1)) :
    ∀ t' ∈ Ioo (T.tIn m + (T.N (m - 1))⁻¹) τ',
      (T.xi m t' ≠ 0 → HasDerivAt (T.Theta m)
        (-(inner ℝ (perp (T.xi m t')) (T.Glt m t')) / ‖T.xi m t'‖ ^ 2 * T.Omega m t') t') ∧
      HasDerivAt (T.Omega m) (κ * (T.xi m t') 0 * T.Theta m t') t' := by
  intro t' ht'
  obtain ⟨ht1, ht2⟩ := ht'
  have hm0 : m ≠ 0 := by omega
  have hNinv : 0 < (T.N (m - 1))⁻¹ := inv_pos.2 hN
  have hst : T.tIn m < t' := by linarith
  have hsτ : T.tIn m ≤ τ' := by linarith
  have ht'J : t' ∈ Icc (T.tIn m) τ' := ⟨hst.le, ht2.le⟩
  have hsJ : T.tIn m ∈ Icc (T.tIn m) τ' := ⟨le_rfl, hsτ⟩
  have hJ : Icc (T.tIn m) τ' ∈ nhds t' := Icc_mem_nhds hst ht2
  have hG : (T.bg m τ').G t' = T.Glt m t' := by
    simp only [Tower.TowerData.Glt, Background.G, Tower.TowerData.bg, min_self, min_eq_left ht2.le]
  have hAf : (T.bg m τ').Aflat = T.Aflat4 m := by
    simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
        Tower.TowerData.bg,
      min_self, min_eq_left hsτ]
  have hX : Analysis.Poly.eval (R.Xt t') = T.X m t' := by
    funext x; exact hK.X_eq t' ht'J x
  have hxiN : Layer.xiN R.Xt t' = T.xiN m t' := by
    rw [Tower.TowerData.xiN, ite_eq_right hm0, Layer.xiN, reduced_amplitude_exact_aux_linVec, hX]
  have hxi_def : T.xi m t' = T.N m • T.xiN m t' := rfl
  have hramp : ∀ᶠ τ in nhds t', T.ramp m τ = 1 := by
    filter_upwards [Ioi_mem_nhds ht1] with τ hτ
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    have h1 : (T.N (m - 1))⁻¹ < τ - T.tIn m := by grind
    have h2 := mul_lt_mul_of_pos_left h1 hN
    rw [mul_inv_cancel₀ hN.ne'] at h2
    exact h2.le
  have hprop := R.prop.eqn (T.tIn m) hsJ t' ht'J
  have hRT : HasDerivWithinAt (fun τ ↦ T.Rhat m τ (T.tIn m))
      (((T.bg m τ').sigma κ • ampGen (R.a t') (R.b t')).comp (R.Rhat t' (T.tIn m)))
        (Icc (T.tIn m) τ') t' :=
    hprop.congr_of_mem (fun τ hτ ↦ (hK.Rhat_eq (T.tIn m) hsJ τ hτ).symm) ht'J
  have hRY : T.Rhat m t' (T.tIn m) = R.Rhat t' (T.tIn m) := (hK.Rhat_eq _ hsJ _ ht'J).symm
  have hvec : HasDerivWithinAt (fun τ ↦ T.Rhat m τ (T.tIn m) (e 0))
      ((((T.bg m τ').sigma κ • ampGen (R.a t') (R.b t')).comp (R.Rhat t' (T.tIn m))) (e 0))
      (Icc (T.tIn m) τ') t' := by
    simpa using hRT.clm_apply (hasDerivWithinAt_const t' (Icc (T.tIn m) τ') (e 0))
  have hgrowth : HasDerivWithinAt (T.growth m)
      ((T.bg m τ').sigma κ * (R.a t' * T.whatD m t')) (Icc (T.tIn m) τ') t' := by
    have hg := Tower.hasDerivWithinAt_apply_coord hvec 0
    have hfun : T.growth m = fun τ ↦ T.Rhat m τ (T.tIn m) (e 0) 0 := rfl
    rw [hfun]
    refine hg.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).1, ← hRY]
    rfl
  have hwhat : HasDerivWithinAt (T.whatD m)
      ((T.bg m τ').sigma κ * (R.b t' * T.growth m t')) (Icc (T.tIn m) τ') t' := by
    have hg := Tower.hasDerivWithinAt_apply_coord hvec 1
    have hfun : T.whatD m = fun τ ↦ T.Rhat m τ (T.tIn m) (e 0) 1 := rfl
    rw [hfun]
    refine hg.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (ampGen_opNorm_apply_aux _ _ _).2, ← hRY]
    rfl
  have hTheta_ev : T.Theta m =ᶠ[nhds t'] fun τ ↦
      sgnAmp * (1 * (T.P m).thetaSeed * T.growth m τ) := by
    filter_upwards [hramp] with τ hτ
    rw [Tower.TowerData.Theta, ite_eq_right hm0, hτ]
  have hOmega_ev : T.Omega m =ᶠ[nhds t']
      fun τ ↦ sgnAmp * (T.nu m * (1 * (T.P m).thetaSeed * T.whatD m τ)) := by
    filter_upwards [hramp] with τ hτ
    rw [Tower.TowerData.Omega, ite_eq_right hm0, hτ]
  have hThAt : HasDerivAt (T.Theta m)
      (sgnAmp * (1 * (T.P m).thetaSeed * ((T.bg m τ').sigma κ * (R.a t' * T.whatD m t')))) t' :=
    (((hgrowth.hasDerivAt hJ).const_mul (1 * (T.P m).thetaSeed)).const_mul
      sgnAmp).congr_of_eventuallyEq
      hTheta_ev
  have hOmAt : HasDerivAt (T.Omega m)
      (sgnAmp *
        (T.nu m * (1 * (T.P m).thetaSeed * ((T.bg m τ').sigma κ * (R.b t' * T.growth m t'))))) t' :=
    ((((hwhat.hasDerivAt hJ).const_mul (1 * (T.P m).thetaSeed)).const_mul (T.nu m)).const_mul
      sgnAmp).congr_of_eventuallyEq hOmega_ev
  have hsq := reduced_amplitude_exact_aux_sqrt κ (T.Aflat4 m) (T.N m) hκ hA4
  have hΘt : T.Theta m t' = sgnAmp * (1 * (T.P m).thetaSeed * T.growth m t') :=
    hTheta_ev.self_of_nhds
  have hΩt : T.Omega m t' = sgnAmp * (T.nu m * (1 * (T.P m).thetaSeed * T.whatD m t')) :=
    hOmega_ev.self_of_nhds
  have ha : R.a t' = -(inner ℝ (perp (T.xiN m t')) (T.Glt m t')) /
      (‖T.xiN m t'‖ ^ 2 * T.Aflat4 m) := by
    change aCoef (T.bg m τ') R.Xt t' = _
    rw [aCoef, hxiN, hG, hAf]
  have hb : R.b t' = T.xiN m t' 0 := by
    change bCoef R.Xt t' = _
    rw [bCoef, hxiN]
  have hσ : (T.bg m τ').sigma κ = Real.sqrt (κ * T.Aflat4 m) := by
    rw [Background.sigma, hAf]
  have hν : T.nu m = T.N m * Real.sqrt (κ / T.Aflat4 m) := rfl
  have hperp : perp (T.xi m t') = T.N m • perp (T.xiN m t') := by
    rw [hxi_def, Tower.frame2D_facts_aux_perp_smul]
  have hnorm : ‖T.xi m t'‖ ^ 2 = T.N m ^ 2 * ‖T.xiN m t'‖ ^ 2 := by
    rw [hxi_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hxi0c : T.xi m t' 0 = T.N m * T.xiN m t' 0 := by rfl
  refine ⟨fun hxi0 ↦ hThAt.congr_deriv ?_, hOmAt.congr_deriv ?_⟩
  · have hNm : T.N m ≠ 0 := by
      intro h; apply hxi0; rw [hxi_def, h, zero_smul]
    have hxiN0 : T.xiN m t' ≠ 0 := by
      intro h; apply hxi0; rw [hxi_def, h, smul_zero]
    have hnξ : ‖T.xiN m t'‖ ≠ 0 := norm_ne_zero_iff.2 hxiN0
    rw [hΩt, ha, hσ, hν, hperp, hnorm, real_inner_smul_left, ← hsq.2]
    field_simp
  · rw [hΘt, hb, hσ, hν, hxi0c]
    linear_combination (sgnAmp * (T.P m).thetaSeed * T.xiN m t' 0 * T.growth m t') * hsq.1

/-- After the ramp the amplitudes of layer `m` solve the reduced equations. For
`t' ∈ (tIn + 1/N_{m-1}, τ')`, `Θ' = -(ξ^⊥ · G) Ω / |ξ|^2` and `Ω' = κ ξ₀ Θ`, where the wave vector
does not vanish. -/
theorem reduced_amplitude_exact (m : ℕ) (hm : 1 ≤ m) (hκ : 0 < κ) (hA4 : 0 < T.Aflat4 m) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hK : T.IsKinOn m τ' R)
    (hN : 0 < T.N (m - 1)) (hxi : ∀ t' ∈ Icc (T.tIn m) τ', T.xi m t' ≠ 0) :
    ∀ t' ∈ Ioo (T.tIn m + (T.N (m - 1))⁻¹) τ',
      HasDerivAt (T.Theta m)
        (-(inner ℝ (perp (T.xi m t')) (T.Glt m t')) / ‖T.xi m t'‖ ^ 2 * T.Omega m t') t' ∧
      HasDerivAt (T.Omega m) (κ * (T.xi m t') 0 * T.Theta m t') t' := by
  intro t' ht'
  have hNinv : 0 < (T.N (m - 1))⁻¹ := inv_pos.2 hN
  have h := reduced_amplitude_hasDerivAt T m hm hκ hA4 τ' R hK hN t' ht'
  exact ⟨h.1 (hxi t' ⟨by linarith [ht'.1], ht'.2.le⟩), h.2⟩

/-- Rotations keep the norm. -/
theorem siteJets_base_aux_norm_rot (b : ℝ) (x : R2) : ‖rot b x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, rot, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, e,
    PiLp.single_apply]
  simp
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq b

/-- The frame vector `e₂(b)` has norm `1`. -/
theorem siteJets_base_aux_norm_frameE2 (b : ℝ) : ‖frameE2 b‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, frameE2, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul,
    e, PiLp.single_apply]
  simp

/-- The derivative of `c sin(ξ · y)` is `c cos(ξ · x) ξ`. -/
private theorem siteJets_base_aux_sin (c : ℝ) (ξ x : R2) :
    HasFDerivAt (fun y : R2 ↦ c * Real.sin (inner ℝ ξ y))
      ((c * Real.cos (inner ℝ ξ x)) • innerSL ℝ ξ) x := by
  have h1 : HasFDerivAt (fun y : R2 ↦ inner ℝ ξ y) (innerSL ℝ ξ) x := (innerSL ℝ ξ).hasFDerivAt
  have h2 := ((Real.hasDerivAt_sin _).comp_hasFDerivAt x h1).const_mul c
  refine h2.congr_fderiv ?_
  rw [smul_smul]

/-- The derivative of `c cos(ξ · y)` is `-c sin(ξ · x) ξ`. -/
private theorem siteJets_base_aux_cos (c : ℝ) (ξ x : R2) :
    HasFDerivAt (fun y : R2 ↦ c * Real.cos (inner ℝ ξ y))
      ((-(c * Real.sin (inner ℝ ξ x))) • innerSL ℝ ξ) x := by
  have h1 : HasFDerivAt (fun y : R2 ↦ inner ℝ ξ y) (innerSL ℝ ξ) x := (innerSL ℝ ξ).hasFDerivAt
  have h2 := ((Real.hasDerivAt_cos _).comp_hasFDerivAt x h1).const_mul c
  refine h2.congr_fderiv ?_
  rw [smul_smul, mul_neg]

/-- `∂ᵢ (c sin(ξ · x)) = c cos(ξ · x) ξᵢ`. -/
private theorem siteJets_base_aux_pd_sin (c : ℝ) (ξ x : R2) (i : Fin 2) :
    pd i (fun y : R2 ↦ c * Real.sin (inner ℝ ξ y)) x = c * Real.cos (inner ℝ ξ x) * ξ i := by
  rw [pd, (siteJets_base_aux_sin c ξ x).fderiv, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply,
    inner_e_right, smul_eq_mul]

/-- `∂ᵢ (c cos(ξ · x)) = -c sin(ξ · x) ξᵢ`. -/
private theorem siteJets_base_aux_pd_cos (c : ℝ) (ξ x : R2) (i : Fin 2) :
    pd i (fun y : R2 ↦ c * Real.cos (inner ℝ ξ y)) x = -(c * Real.sin (inner ℝ ξ x)) * ξ i := by
  rw [pd, (siteJets_base_aux_cos c ξ x).fderiv, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply,
    inner_e_right, smul_eq_mul]

/-- On the ball of radius `2`, the partials of the stream function `c cos(ξ · x)` are
`-c sin(ξ · x) ξᵢ`. -/
private theorem siteJets_base_aux_psi (c : ℝ) (ξ : R2) (Ψ : R2 → ℝ)
    (hΨ : ∀ x ∈ Metric.ball (0 : R2) 2, Ψ x = c * Real.cos (inner ℝ ξ x)) :
    ∀ x ∈ Metric.ball (0 : R2) 2, ∀ i, pd i Ψ x = -(c * Real.sin (inner ℝ ξ x)) * ξ i := by
  intro x hx i
  have hev : Ψ =ᶠ[nhds x] fun y ↦ c * Real.cos (inner ℝ ξ y) :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) hΨ
  rw [← siteJets_base_aux_pd_cos c ξ x i, pd, pd, hev.fderiv_eq]

/-- On the ball of radius `2`, the velocity `∇^⊥` of the stream function `c cos(ξ · x)` is
`c sin(ξ · x) (ξ₁, -ξ₀)`. -/
private theorem siteJets_base_aux_u (c : ℝ) (ξ : R2) (Ψ : R2 → ℝ) (u : R2 → R2)
    (hΨ : ∀ x ∈ Metric.ball (0 : R2) 2, Ψ x = c * Real.cos (inner ℝ ξ x))
    (hu : ∀ x ∈ Metric.ball (0 : R2) 2, u x = perpGrad Ψ x) :
    ∀ x ∈ Metric.ball (0 : R2) 2,
      u x = (c * ξ 1 * Real.sin (inner ℝ ξ x)) • e 0 +
        (-(c * ξ 0) * Real.sin (inner ℝ ξ x)) • e 1 := by
  intro x hx
  rw [hu x hx, perpGrad, siteJets_base_aux_psi c ξ Ψ hΨ x hx 1,
      siteJets_base_aux_psi c ξ Ψ hΨ x hx 0]
  ext j
  fin_cases j <;> simp [e] <;> ring

/-- The derivative of the base velocity field `c sin(ξ · y) (ξ₁, -ξ₀)`. -/
private theorem siteJets_base_aux_U_deriv (c : ℝ) (ξ x : R2) :
    HasFDerivAt (fun y : R2 ↦ (c * ξ 1 * Real.sin (inner ℝ ξ y)) • e 0 +
      (-(c * ξ 0) * Real.sin (inner ℝ ξ y)) • e 1)
      (((c * ξ 1 * Real.cos (inner ℝ ξ x)) • innerSL ℝ ξ).smulRight (e 0) +
        ((-(c * ξ 0) * Real.cos (inner ℝ ξ x)) • innerSL ℝ ξ).smulRight (e 1)) x :=
  ((siteJets_base_aux_sin (c * ξ 1) ξ x).smul_const (e 0)).add
    ((siteJets_base_aux_sin (-(c * ξ 0)) ξ x).smul_const (e 1))

/-- At the origin the derivative of the base velocity, with `c = -Ω / |ξ|^2`, is `Ω` times the shear
`x ↦ (ξ̂ · x) ξ̂^⊥`. -/
private theorem siteJets_base_aux_vel (c Ω : ℝ) (ξ : R2) (hξ : ‖ξ‖ ≠ 0) (hc : c = -(Ω / ‖ξ‖ ^ 2)) :
    ((c * ξ 1 * Real.cos (inner ℝ ξ (0 : R2))) • innerSL ℝ ξ).smulRight (e 0) +
        ((-(c * ξ 0) * Real.cos (inner ℝ ξ (0 : R2))) • innerSL ℝ ξ).smulRight (e 1) =
      Ω • (innerSL ℝ (‖ξ‖⁻¹ • ξ)).smulRight (perp (‖ξ‖⁻¹ • ξ)) := by
  subst hc
  refine ContinuousLinearMap.ext fun h ↦ ?_
  ext j
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_zero_right,
      Real.cos_zero, mul_one,
    real_inner_smul_left, perp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases j <;> simp [e] <;> field_simp

/-- On the ball of radius `2`, the vorticity of the base velocity is `-c |ξ|^2 cos(ξ · x)`. -/
private theorem siteJets_base_aux_om (c : ℝ) (ξ : R2) (u : R2 → R2) (om : R2 → ℝ)
    (hu : ∀ x ∈ Metric.ball (0 : R2) 2,
      u x = (c * ξ 1 * Real.sin (inner ℝ ξ x)) • e 0 + (-(c * ξ 0) * Real.sin (inner ℝ ξ x)) • e 1)
    (hom : ∀ x ∈ Metric.ball (0 : R2) 2, om x = curl2 u x) :
    ∀ x ∈ Metric.ball (0 : R2) 2, om x = -(c * (ξ 0 ^ 2 + ξ 1 ^ 2)) * Real.cos (inner ℝ ξ x) := by
  intro x hx
  have h1 : (fun y ↦ u y 1) =ᶠ[nhds x] fun y ↦ -(c * ξ 0) * Real.sin (inner ℝ ξ y) :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦ by
      rw [hu y hy]; exact (e_comb_apply _ _).2
  have h0 : (fun y ↦ u y 0) =ᶠ[nhds x] fun y ↦ (c * ξ 1) * Real.sin (inner ℝ ξ y) :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦ by
      rw [hu y hy]; exact (e_comb_apply _ _).1
  have e0 : pd 0 (fun y ↦ u y 1) x = -(c * ξ 0) * Real.cos (inner ℝ ξ x) * ξ 0 := by
    rw [← siteJets_base_aux_pd_sin, pd, pd, h1.fderiv_eq]
  have e1 : pd 1 (fun y ↦ u y 0) x = (c * ξ 1) * Real.cos (inner ℝ ξ x) * ξ 1 := by
    rw [← siteJets_base_aux_pd_sin, pd, pd, h0.fderiv_eq]
  rw [hom x hx, curl2, e0, e1]
  ring

/-- The base layer satisfies the site jet bounds with zero error at every time `t' ≥ 0`. -/
theorem siteJets_base (hB : T.BaseOK) (eps : ℕ → ℝ) (h0 : eps 0 = 0) :
    ∀ t', 0 ≤ t' → Tower.SiteJetBounds T eps 0 t' := by
  intro t' ht'
  have hN0 : 0 < T.base.N0 := T.base.N0_pos
  have hξeq : T.xi 0 t' = T.base.N0 • frameE2 (T.ψ t') := by rfl
  have hξn : ‖T.xi 0 t'‖ = T.base.N0 := by
    rw [hξeq, norm_smul, siteJets_base_aux_norm_frameE2, mul_one, Real.norm_of_nonneg hN0.le]
  have hξne : ‖T.xi 0 t'‖ ≠ 0 := by rw [hξn]; exact hN0.ne'
  have hTh : T.Theta 0 t' = T.base.Theta0 := by simp [Tower.TowerData.Theta]
  have hOm : T.Omega 0 t' = T.Om0 t' := by simp [Tower.TowerData.Omega]
  have hball : Metric.ball (0 : R2) 2 ∈ nhds (0 : R2) := Metric.ball_mem_nhds 0 two_pos
  have hmem : (0 : R2) ∈ Metric.ball (0 : R2) 2 := Metric.mem_ball_self two_pos
  have hcut : ∀ x ∈ Metric.ball (0 : R2) 2, Pr.χ0 (rot (-(T.ψ t')) x) = 1 := fun x hx ↦
    Pr.hχ.one_on_core _ (by rw [siteJets_base_aux_norm_rot]; exact (mem_ball_zero_iff.mp hx).le)
  have hθ : ∀ x ∈ Metric.ball (0 : R2) 2,
      T.θL 0 t' x = T.base.Theta0 * Real.sin (inner ℝ (T.xi 0 t') x) := fun x hx ↦ by
    rw [hB.theta0 t' ht' x, hcut x hx, mul_one]
  have hθev : T.θL 0 t' =ᶠ[nhds (0 : R2)] fun x ↦
      T.base.Theta0 * Real.sin (inner ℝ (T.xi 0 t') x) :=
    Filter.eventuallyEq_of_mem hball hθ
  have hΨ : ∀ x ∈ Metric.ball (0 : R2) 2,
      T.basePsi t' x = -(T.Om0 t' / T.base.N0 ^ 2) * Real.cos (inner ℝ (T.xi 0 t') x) :=
        fun x hx ↦ by
    rw [Tower.TowerData.basePsi, hcut x hx, mul_one]
  have hu := siteJets_base_aux_u _ _ _ (T.uL 0 t') hΨ (fun x _ ↦ hB.u0 t' ht' x)
  have huev : T.uL 0 t' =ᶠ[nhds (0 : R2)] fun x ↦ (-(T.Om0 t' / T.base.N0 ^ 2) * (T.xi 0 t') 1 *
      Real.sin (inner ℝ (T.xi 0 t') x)) • e 0 +
        (-(-(T.Om0 t' / T.base.N0 ^ 2) * (T.xi 0 t') 0) * Real.sin (inner ℝ (T.xi 0 t') x)) • e 1 :=
    Filter.eventuallyEq_of_mem hball hu
  have hom := siteJets_base_aux_om _ _ (T.uL 0 t') (T.omL 0 t') hu (fun x _ ↦ hB.om0 t' ht' x)
  have homev : T.omL 0 t' =ᶠ[nhds (0 : R2)] fun x ↦
      -(-(T.Om0 t' / T.base.N0 ^ 2) * ((T.xi 0 t') 0 ^ 2 + (T.xi 0 t') 1 ^ 2)) *
      Real.cos (inner ℝ (T.xi 0 t') x) :=
    Filter.eventuallyEq_of_mem hball hom
  have hUd := siteJets_base_aux_U_deriv (-(T.Om0 t' / T.base.N0 ^ 2)) (T.xi 0 t') 0
  have hpd : ∀ i, pd i (T.θL 0 t') 0 = T.base.Theta0 * (T.xi 0 t') i := fun i ↦ by
    rw [pd, hθev.fderiv_eq, (siteJets_base_aux_sin _ _ _).fderiv, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, inner_e_right, inner_zero_right, Real.cos_zero,
        mul_one, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((siteJets_base_aux_sin _ _ _).congr_of_eventuallyEq hθev).differentiableAt
  · exact (hUd.congr_of_eventuallyEq huev).differentiableAt
  · rw [hpd 0, hpd 1, hTh, h0, zero_mul]
    have : ((T.base.Theta0 * (T.xi 0 t') 0) • e 0 + (T.base.Theta0 * (T.xi 0 t') 1) • e 1
        - T.base.Theta0 • T.xi 0 t' : R2) = 0 := by
      ext j
      fin_cases j <;> simp [e]
    rw [this, norm_zero]
  · rw [h0, zero_mul, hOm, (hUd.congr_of_eventuallyEq huev).fderiv,
      siteJets_base_aux_vel _ (T.Om0 t') (T.xi 0 t') hξne (by rw [hξn]), sub_self, norm_zero]
  · refine ⟨?_, ?_, ?_⟩
    · rw [hθ 0 hmem, inner_zero_right, Real.sin_zero, mul_zero]
    · rw [hu 0 hmem, inner_zero_right, Real.sin_zero, mul_zero, mul_zero,
          zero_smul, zero_smul, add_zero]
    · rw [homev.fderiv_eq, (siteJets_base_aux_cos _ _ _).fderiv, inner_zero_right,
          Real.sin_zero, mul_zero,
        neg_zero, zero_smul]

end TowerData

/-- For an antisymmetric map `A`, the rate `w · A w^⊥` is the same for all unit vectors `w`. -/
theorem rotation_rate_antisym (A : R2 →L[ℝ] R2)
    (hA : ∀ u v : R2, inner ℝ (A u) v = -inner ℝ u (A v))
    (w w' : R2) (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) :
    inner ℝ w (A (perp w)) = inner ℝ w' (A (perp w')) := by
  have hc := BoussinesqBlowup.inner_coord
  have hp : ∀ v : R2, (perp v) 0 = -(v 1) ∧ (perp v) 1 = v 0 := by
    intro v; simp [perp, e]
  have he00 : (e 0 : R2) 0 = 1 := by simp [e]
  have he01 : (e 0 : R2) 1 = 0 := by simp [e]
  have he10 : (e 1 : R2) 0 = 0 := by simp [e]
  have he11 : (e 1 : R2) 1 = 1 := by simp [e]
  have h00 : A (e 0) 0 = 0 := by
    have := hA (e 0) (e 0); rw [hc, hc, he00, he01] at this; linarith
  have h11 : A (e 1) 1 = 0 := by
    have := hA (e 1) (e 1); rw [hc, hc, he10, he11] at this; linarith
  have h01 : A (e 0) 1 + A (e 1) 0 = 0 := by
    have := hA (e 0) (e 1); rw [hc, hc, he00, he01, he10, he11] at this; linarith
  have hn := BoussinesqBlowup.normSq_coord w
  have hn' := BoussinesqBlowup.normSq_coord w'
  rw [hw] at hn
  rw [hw'] at hn'
  rw [hc, hc, Tower.clm_apply_eq_coord A (perp w) 0, Tower.clm_apply_eq_coord A (perp w) 1,
    Tower.clm_apply_eq_coord A (perp w') 0, Tower.clm_apply_eq_coord A (perp w') 1,
      (hp w).1, (hp w).2,
    (hp w').1, (hp w').2]
  linear_combination (-(w 0) * w 1 + w' 0 * w' 1) * h00 + (w 0 * w 1 - w' 0 * w' 1) * h11 +
    (-(w 1) ^ 2 + (w' 1) ^ 2) * h01 + A (e 1) 0 * (hn' - hn)

/-- For a symmetric map `S`, the rate `w(φ) · S w(φ)^⊥` of the unit vector at angle `φ` is
`2 ‖S‖`-Lipschitz in `φ`. -/
theorem rotation_rate_sym_lipschitz (S : R2 →L[ℝ] R2)
    (hS : ∀ u v : R2, inner ℝ (S u) v = inner ℝ u (S v))
    (φ φ' : ℝ) :
    |inner ℝ (S (Real.cos φ • e 0 + Real.sin φ • e 1))
        (perp (Real.cos φ • e 0 + Real.sin φ • e 1)) -
        inner ℝ (S (Real.cos φ' • e 0 + Real.sin φ' • e 1))
          (perp (Real.cos φ' • e 0 + Real.sin φ' • e 1))| ≤
      2 * ‖S‖ * |φ - φ'| := by
  have hp : ∀ ψ : ℝ, perp (Real.cos ψ • e 0 + Real.sin ψ • e 1) = (-Real.sin ψ) • e 0 +
      Real.cos ψ • e 1 := by
    intro ψ; ext j; fin_cases j <;> simp [perp, e]
  have hb : inner ℝ (S (e 1)) (e 0) = inner ℝ (S (e 0)) (e 1) := by
    rw [hS, real_inner_comm]
  have hnsq : ∀ ψ : ℝ, ‖Real.cos ψ • e 0 + Real.sin ψ • e 1‖ ^ 2 = 1 := by
    intro ψ
    rw [BoussinesqBlowup.normSq_coord]
    simp [e]
  have hnsq' : ∀ ψ : ℝ, ‖(-Real.sin ψ) • e 0 + Real.cos ψ • e 1‖ ^ 2 = 1 := by
    intro ψ
    rw [BoussinesqBlowup.normSq_coord]
    simp [e]
  have hquad : ∀ u : R2, ‖u‖ ^ 2 = 1 → |inner ℝ (S u) u| ≤ ‖S‖ := by
    intro u hu
    calc |inner ℝ (S u) u| ≤ ‖S u‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖S‖ * ‖u‖ * ‖u‖ := by
          exact mul_le_mul_of_nonneg_right (S.le_opNorm u) (norm_nonneg u)
      _ = ‖S‖ := by rw [mul_assoc, ← sq, hu, mul_one]
  set a := inner ℝ (S (e 0)) (e 0)
  set b := inner ℝ (S (e 0)) (e 1)
  set d := inner ℝ (S (e 1)) (e 1)
  have hf : ∀ ψ : ℝ, inner ℝ (S (Real.cos ψ • e 0 + Real.sin ψ • e 1))
      (perp (Real.cos ψ • e 0 + Real.sin ψ • e 1)) =
      Real.sin ψ * Real.cos ψ * (d - a) +
        (Real.cos ψ * Real.cos ψ - Real.sin ψ * Real.sin ψ) * b := by
    intro ψ
    rw [hp]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hb]
    ring
  have hf' : ∀ ψ : ℝ, (Real.cos ψ * Real.cos ψ - Real.sin ψ * Real.sin ψ) * (d - a) -
      4 * Real.sin ψ * Real.cos ψ * b =
      inner ℝ (S ((-Real.sin ψ) • e 0 + Real.cos ψ • e 1))
        ((-Real.sin ψ) • e 0 + Real.cos ψ • e 1) -
        inner ℝ (S (Real.cos ψ • e 0 + Real.sin ψ • e 1))
          (Real.cos ψ • e 0 + Real.sin ψ • e 1) := by
    intro ψ
    simp only [map_add, map_smul, map_neg, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, inner_neg_left, inner_neg_right, neg_smul, hb]
    ring
  have hderiv : ∀ ψ : ℝ, HasDerivAt (fun ψ ↦
      Real.sin ψ * Real.cos ψ * (d - a) + (Real.cos ψ * Real.cos ψ - Real.sin ψ * Real.sin ψ) * b)
      ((Real.cos ψ * Real.cos ψ - Real.sin ψ * Real.sin ψ) * (d - a) -
        4 * Real.sin ψ * Real.cos ψ * b) ψ := by
    intro ψ
    have h1 := ((Real.hasDerivAt_sin ψ).mul (Real.hasDerivAt_cos ψ)).mul_const (d - a)
    have h2 := (((Real.hasDerivAt_cos ψ).mul (Real.hasDerivAt_cos ψ)).sub
      ((Real.hasDerivAt_sin ψ).mul (Real.hasDerivAt_sin ψ))).mul_const b
    convert h1.add h2 using 1; ring
  have hbound : ∀ ψ : ℝ, ‖(Real.cos ψ * Real.cos ψ - Real.sin ψ * Real.sin ψ) * (d - a) -
      4 * Real.sin ψ * Real.cos ψ * b‖ ≤ 2 * ‖S‖ := by
    intro ψ
    rw [Real.norm_eq_abs, hf']
    have h1 := hquad _ (hnsq' ψ)
    have h2 := hquad _ (hnsq ψ)
    calc _ ≤ |inner ℝ (S ((-Real.sin ψ) • e 0 + Real.cos ψ • e 1))
          ((-Real.sin ψ) • e 0 + Real.cos ψ • e 1)| +
          |inner ℝ (S (Real.cos ψ • e 0 + Real.sin ψ • e 1))
              (Real.cos ψ • e 0 + Real.sin ψ • e 1)| :=
          abs_sub _ _
      _ ≤ ‖S‖ + ‖S‖ := add_le_add h1 h2
      _ = 2 * ‖S‖ := by ring
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun ψ ↦ Real.sin ψ * Real.cos ψ * (d - a) +
      (Real.cos ψ * Real.cos ψ - Real.sin ψ * Real.sin ψ) * b)
    (fun x _ ↦ (hderiv x).hasDerivWithinAt) (fun x _ ↦ hbound x) (Set.mem_univ φ') (Set.mem_univ φ)
  rw [hf, hf]
  simpa [Real.norm_eq_abs] using hmvt

/-- The numerical checks for the perturbed Hypothesis H1: with `k₁ ≤ 5e-4` and `k₂ ≤ 1.81e-4`, the
combined error `(k₁ + k₂ + k₁ k₂) / (1 - k₁ k₂)` is at most `7.1e-4 ≤ 0.05`. -/
theorem H1_perturbed_arith (k₁ k₂ : ℝ) (h1 : 0 ≤ k₁ ∧ k₁ ≤ 5e-4) (h2 : 0 ≤ k₂ ∧ k₂ ≤ 1.81e-4) :
    0.018 * (1 + 1e-5) ≤ (0.01801 : ℝ) ∧ 0.01801 * 0.01 ≤ (1.81e-4 : ℝ) ∧
      (k₁ + k₂ + k₁ * k₂) / (1 - k₁ * k₂) ≤ 7.1e-4 ∧ (7.1e-4 : ℝ) ≤ 0.05 := by
  have hk : k₁ * k₂ ≤ 5e-4 * 1.81e-4 := mul_le_mul h1.2 h2.2 h2.1 (by norm_num)
  have hk0 : 0 ≤ k₁ * k₂ := mul_nonneg h1.1 h2.1
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  rw [div_le_iff₀ (by nlinarith : (0 : ℝ) < 1 - k₁ * k₂)]
  nlinarith [h1.2, h2.2, hk, hk0]

namespace TowerData
open Tower.TowerData

variable {κ : ℝ} {Pr : Profiles}

/-- Quantitative facts about stage `k` up to time `t`: the tilt excursion, the elapsed slow time
after the manoeuvre, the length of the window, the lever clock, the stirrer rate and
differentiability of the stirrer angle at the ends. -/
structure ClassFacts (T : Tower.TowerData κ Pr) (k : ℕ) (t : ℝ) : Prop where
  /-- The tilt is zero before the manoeuvre and at most `1.35 ψ₀` after it. -/
  excursion : ∀ t' ∈ Icc (T.t k) t, (t' ≤ T.manStart (k + 1) → T.tauTilt k t' = 0) ∧
    (T.manStart (k + 1) ≤ t' → |T.tauTilt k t'| ≤ 1.35 * T.psi0 (k + 1))
  /-- The time is past `T.t k`, and the slow time since the manoeuvre start is at most `3.8`. -/
  elapsed : T.t k ≤ t ∧
    (T.manStart (k + 1) ≤ t → (t - T.manStart (k + 1)) * (T.psi0 (k + 1) * T.sigmaFlat k) ≤ 3.8)
  /-- The window before the manoeuvre lasts at most `1.09 / σ_{k-1}`. -/
  window : min t (T.manStart (k + 1)) - T.t k ≤ 1.09 / T.sigmaFlat (k - 1)
  /-- The lever clock `Ω_k` stays in `[0, 3 σ_k]`. -/
  leverClock : ∀ t' ∈ Icc (T.t k) t, 0 ≤ T.Omega k t' ∧ T.Omega k t' ≤ 3.0 * T.sigmaFlat k
  /-- The stirrer rate is at most `1` in absolute value. -/
  steerRate : ∀ t' ∈ Icc (T.t k) t, |deriv T.ψ t'| ≤ 1
  /-- The stirrer angle is differentiable at `T.t k` and at `t`. -/
  steerDiff : DifferentiableAt ℝ T.ψ (T.t k) ∧ DifferentiableAt ℝ T.ψ t

end TowerData

end TowerEstimates
end BoussinesqBlowup
