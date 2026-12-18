/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic

import BoussinesqBlowup.Layer.Objects
import BoussinesqBlowup.Layer.Strain
public import BoussinesqBlowup.TowerData.Extension
import BoussinesqBlowup.TowerData.Increments
public import BoussinesqBlowup.TowerData.Base
import BoussinesqBlowup.Layer.Propagator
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

Facts that connect the stored data of a tower with the reduced system of chapter 03. Defines the
model gradients `DM` and `GM`, built from the amplitudes and unit wave vectors. The stirrer
contributes `ψ' J` to the velocity gradient at the site (`steering_site_gradient`).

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
        have h1 : (ij.val.1 : ℕ) = 0 := by have := ij.val.1.isLt; omega
        have h2 : (ij.val.2 : ℕ) = 0 := by have := ij.val.2.isLt; omega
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
        have h1 : (ij.val.1 : ℕ) = 0 := by have := ij.val.1.isLt; omega
        have h2 : (ij.val.2 : ℕ) = 0 := by have := ij.val.2.isLt; omega
        rw [h1, h2]; simp
      rw [hconst, reduced_amplitude_exact_aux_pd_const]
      simp [Analysis.Poly.coeff]
  rw [← h10, ← h01]
  ext j
  fin_cases j <;> simp [Analysis.Poly.linVec, e]

/-- The frame vector `e₂(b)` has norm `1`. -/
theorem siteJets_base_aux_norm_frameE2 (b : ℝ) : ‖frameE2 b‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, frameE2, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul,
    e, PiLp.single_apply]
  simp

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
