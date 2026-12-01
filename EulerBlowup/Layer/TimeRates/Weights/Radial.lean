/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit

public import EulerBlowup.Layer.TimeRatesNodes
public import EulerBlowup.Layer.Stage.Causal
public import BoussinesqBlowup.Layer.TimeRates.NodesA
public import BoussinesqBlowup.Layer.TimeRates.Pieces.PieceRows.Coefficients
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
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
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Time rows of the radial weights

Derivative bounds for inverse powers of the node radius `rc` and of its clamped version
(`rc_add_pow_inv_contDiffOn_and_deriv_le`, `rc_add_clamp_pow_inv_iterPartial_le`), the time rows of
the radial weights and of their polynomial models (`timeRows_weights_ring`,
`timeRows_PMweights_ring`), the envelope and source time bounds `EnvTimeBoundAtR` and
`SrcTimeBoundAtR`, the vorticity time rows `TimeRowHoldsOmega`, and envelope rows from envelope
time bounds (`envTimeRows_of_envTimeBound_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {g : RingGeom}

/-- Background time data of order `j'` give background time data of every lower order `j ≤ j'`. -/
theorem bgTimeDataRing_mono {κ : ℝ} {p : Layer.LayerParams} {B : NodeBackground g}
    {K : Layer.S4Const}
    {j j' : ℕ} {L : ℝ}
    (h : BgTimeDataRing κ p B K j' L) (hj : j ≤ j') : BgTimeDataRing κ p B K j L := by
  exact ⟨bgTimeDataR_mono h.planar hj, fun i hi ↦ h.dtOm' i (hi.trans hj), fun i hi ↦
      h.dtOmG i (hi.trans hj),
    h.smoothMu, fun i hi ↦ h.dtMu i (hi.trans hj), h.smoothKappaC, fun i hi ↦
      h.dtKappaC i (hi.trans hj),
    h.smoothXc, fun i hi ↦ h.dtXc i (hi.trans hj)⟩

/-- A smooth function that is the identity on `[-a, a]`, is bounded by `b`, and agrees with the
identity near every point of `(-a, a)`. -/
theorem exists_contDiff_clamp (a b : ℝ) (ha : 0 < a) (hab : a < b) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
    (∀ y, |y| ≤ a → ψ y = y) ∧ (∀ y, |ψ y| ≤ b) ∧ (∀ y, |y| < a → ψ =ᶠ[𝓝 y] fun z ↦ z) := by
  let f : ContDiffBump (0 : ℝ) := ⟨a, b, ha, hab⟩
  refine ⟨fun y ↦ y * f y, contDiff_id.mul f.contDiff, fun y hy ↦ ?_, fun y ↦ ?_, fun y hy ↦ ?_⟩
  · have : f y = 1 := f.one_of_mem_closedBall (by simpa [Real.dist_eq] using hy)
    simp [this]
  · rcases le_or_gt b |y| with h | h
    · have : f y = 0 := f.zero_of_le_dist (by simpa [Real.dist_eq] using h)
      simp [this]; linarith
    · rw [abs_mul, abs_of_nonneg f.nonneg]
      calc |y| * f y ≤ |y| * 1 := by gcongr; exact f.le_one
        _ ≤ b := by linarith
  · have hopen : IsOpen {z : ℝ | |z| < a} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hy] with z hz
    have : f z = 1 :=
      f.one_of_mem_closedBall
          (by simp only [Metric.mem_closedBall, dist_zero_right, norm_eq_abs]; exact le_of_lt hz)
    simp [this]

/-- A smooth clamp that is the identity on `[-a, a]`, is bounded by `2 a`, and agrees with the
identity near every point of `(-a, a)`. -/
theorem timeRows_weights_ring_s_asm_1_aux_clamp (a : ℝ) (ha : 0 < a) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧
    (∀ y, |y| ≤ a → ψ y = y) ∧ (∀ y, |ψ y| ≤ 2 * a) ∧ (∀ y, |y| < a → ψ =ᶠ[𝓝 y] fun z ↦ z) :=
  exists_contDiff_clamp a (2 * a) ha (by linarith)

/-- The node radius is `r_c(s) = r₀ + xc(s)_1`. -/
private theorem timeRows_weights_ring_s_asm_1_aux_rc_eq {g : RingGeom}
    (B : NodeBackground g) (s : ℝ) :
    B.rc s = g.r₀ + (B.xc s) 1 := rfl

/-- On the stage interval of a well-formed node background, `r_c ≥ 7 r₀ / 8`. -/
theorem timeRows_weights_ring_s_asm_1_aux_rc_lb {g : RingGeom} (B : NodeBackground g)
    (hwf : B.WellFormed)
    (s : ℝ) (hs : s ∈ Icc B.tIn B.τ) :
    7 * g.r₀ / 8 ≤ B.rc s := by
  have h := hwf.node_ok s hs
  have h1 : |(B.xc s) 1| ≤ ‖B.xc s‖ := by
    have := PiLp.norm_apply_le (B.xc s) 1; rwa [Real.norm_eq_abs] at this
  have h2 : ‖B.xc s‖ ≤ g.R₀ / 2 := h
  have h3 := g.R₀_le
  have h4 := neg_abs_le ((B.xc s) 1)
  rw [timeRows_weights_ring_s_asm_1_aux_rc_eq]; linarith

/-- The node radius is smooth on the stage interval when the node path is. -/
private theorem timeRows_weights_ring_s_asm_1_aux_rc_smooth {g : RingGeom} (B : NodeBackground g)
    (hxc : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ)) :
    ContDiffOn ℝ ∞ B.rc (Icc B.tIn B.τ) := by
  have : B.rc = fun s ↦ g.r₀ + (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) (B.xc s) := by rfl
  rw [this]
  exact contDiffOn_const.add
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp_contDiffOn hxc)

/-- For `b ≥ 1` the `b`-th time derivative of `r_c` is at most that of the node path in norm. -/
private theorem timeRows_weights_ring_s_asm_1_aux_rc_deriv {g : RingGeom} (B : NodeBackground g)
    (hab : B.tIn < B.τ)
    (hxc : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ)) (b : ℕ) (hb : 1 ≤ b) (s : ℝ)
    (hs : s ∈ Icc B.tIn B.τ) :
    |iteratedDerivWithin b B.rc (Icc B.tIn B.τ) s| ≤
        ‖iteratedDerivWithin b B.xc (Icc B.tIn B.τ) s‖ := by
  have hU := uniqueDiffOn_Icc hab
  have hrc : B.rc = fun s ↦ g.r₀ + (fun s ↦ (B.xc s) 1) s := funext fun s ↦ rfl
  have e1 : iteratedDerivWithin b B.rc (Icc B.tIn B.τ) s =
      iteratedDerivWithin b (fun s ↦ (B.xc s) 1) (Icc B.tIn B.τ) s := by
    rw [hrc, iteratedDerivWithin_const_add hb]
  have e2 : iteratedDerivWithin b (fun s ↦ (B.xc s) 1) (Icc B.tIn B.τ) s =
      (iteratedDerivWithin b B.xc (Icc B.tIn B.τ) s) 1 := by
    have hcomp : (fun s ↦ (B.xc s) 1) = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) ∘ B.xc := rfl
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, hcomp,
      ContinuousLinearMap.iteratedFDerivWithin_comp_left _ (hxc s hs) hU hs
        (by exact_mod_cast le_top)]
    rfl
  rw [e1, e2]
  have := PiLp.norm_apply_le (iteratedDerivWithin b B.xc (Icc B.tIn B.τ) s) 1
  rwa [Real.norm_eq_abs] at this

/-- Derivatives of `y ↦ (y ^ m)⁻¹` at a point `r` with `r₀ / d ≤ r` are bounded through
`1 + d / r₀`. -/
private theorem abs_iteratedDeriv_inv_pow_le_of_div_le (r₀ d : ℝ) (hr₀ : 0 < r₀) (hd : 0 < d)
    (m a : ℕ) (r : ℝ)
    (hr : r₀ / d ≤ r) :
    |iteratedDeriv a (fun y : ℝ ↦ (y ^ m)⁻¹) r| ≤ ((m : ℝ) + a) ^ a * (1 + d / r₀) ^ (m + a) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hfun : (fun y : ℝ ↦ (y ^ m)⁻¹) = fun y : ℝ ↦ y ^ (-(m : ℤ)) := by norm_num
  rw [hfun, iteratedDeriv_eq_iterate, iter_deriv_zpow]
  rw [abs_mul]
  have h1 : |(∏ l ∈ Finset.range a, ((((-(m : ℤ) : ℤ) : ℝ) - l)))| ≤ ((m : ℝ) + a) ^ a := by
    rw [Finset.abs_prod]
    calc ∏ l ∈ Finset.range a, |((((-(m : ℤ) : ℤ) : ℝ) - l))| ≤ ∏ _l ∈ Finset.range a,
          ((m : ℝ) + a) := by
          apply Finset.prod_le_prod₀
          · intro l _; exact abs_nonneg _
          · intro l hl
            have hl' : (l : ℝ) < a := by exact_mod_cast Finset.mem_range.mp hl
            rw [show ((-(m : ℤ) : ℤ) : ℝ) - l = -((m : ℝ) + l) by push_cast; ring, abs_neg,
              abs_of_nonneg (by positivity)]
            linarith
      _ = ((m : ℝ) + a) ^ a := by rw [Finset.prod_const, Finset.card_range]
  have h2 : |r ^ (-(m : ℤ) - a)| ≤ (1 + d / r₀) ^ (m + a) := by
    rw [show (-(m : ℤ) - a : ℤ) = -((m + a : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        abs_inv, abs_pow,
      abs_of_pos hr0, ← inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [inv_le_iff_one_le_mul₀ hr0]
    have : 1 ≤ (d / r₀) * r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr₀]; linarith [(div_le_iff₀ hd).1 hr]
    nlinarith
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

/-- `s ↦ ((B.rc s + c) ^ m)⁻¹` is smooth with derivative bounds when `g.r₀ / d ≤ B.rc s + c`. -/
private theorem rc_add_pow_inv_contDiffOn_and_deriv_le {g : RingGeom} (B : NodeBackground g)
    (hab : B.tIn < B.τ)
    (hxc : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ)) (L : ℝ) (i : ℕ)
    (hD : ∀ b, 1 ≤ b → b ≤ i → ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin b B.xc (Icc B.tIn B.τ) s‖ ≤ L ^ b)
    (m : ℕ) {d : ℝ} (hd : 0 < d) (c : ℝ)
    (hc : ∀ s ∈ Icc B.tIn B.τ, g.r₀ / d ≤ B.rc s + c) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    ContDiffOn ℝ ∞ (fun s ↦ ((B.rc s + c) ^ m)⁻¹) (Icc B.tIn B.τ) ∧
    |iteratedDerivWithin i (fun s ↦ ((B.rc s + c) ^ m)⁻¹) (Icc B.tIn B.τ) t| ≤
      (Nat.factorial i : ℝ) * (((m : ℝ) + i) ^ i * (1 + d / g.r₀) ^ (m + i)) * L ^ i := by
  have hr₀ := g.r₀_pos
  have hU := uniqueDiffOn_Icc hab
  set T : Set ℝ := Ioi 0
  have hTo : IsOpen T := isOpen_Ioi
  have hUT : UniqueDiffOn ℝ T := hTo.uniqueDiffOn
  set u : ℝ → ℝ := fun y ↦ (y ^ m)⁻¹
  have hug : ContDiffOn ℝ ∞ u T :=
    (contDiffOn_id.pow m).inv fun y hy ↦ pow_ne_zero _ (ne_of_gt hy)
  set f : ℝ → ℝ := fun s ↦ B.rc s + c
  have hfs : ContDiffOn ℝ ∞ f (Icc B.tIn B.τ) :=
    (timeRows_weights_ring_s_asm_1_aux_rc_smooth B hxc).add contDiffOn_const
  have hmaps : MapsTo f (Icc B.tIn B.τ) T := fun s hs ↦ by
    change 0 < B.rc s + c
    exact lt_of_lt_of_le (by positivity) (hc s hs)
  have hcomp : (fun s ↦ ((B.rc s + c) ^ m)⁻¹) = u ∘ f := rfl
  refine ⟨by rw [hcomp]; exact hug.comp hfs hmaps, ?_⟩
  rw [hcomp]
  have hfD : ∀ b, 1 ≤ b → b ≤ i → ‖iteratedFDerivWithin ℝ b f (Icc B.tIn B.τ) t‖ ≤ L ^ b := by
    intro b hb1 hbi
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
    have e : iteratedDerivWithin b f (Icc B.tIn B.τ) t =
        iteratedDerivWithin b B.rc (Icc B.tIn B.τ) t := by
      have : f = fun s ↦ c + B.rc s := funext fun s ↦ add_comm _ _
      rw [this, iteratedDerivWithin_const_add hb1]
    rw [e, Real.norm_eq_abs]
    exact (timeRows_weights_ring_s_asm_1_aux_rc_deriv B hab hxc b hb1 t ht).trans
        (hD b hb1 hbi t ht)
  have hgC : ∀ b, b ≤ i → ‖iteratedFDerivWithin ℝ b u T (f t)‖ ≤
      ((m : ℝ) + i) ^ i * (1 + d / g.r₀) ^ (m + i) := by
    intro b hbi
    have hft : f t ∈ T := hmaps ht
    rw [iteratedFDerivWithin_of_isOpen b hTo hft,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    refine (abs_iteratedDeriv_inv_pow_le_of_div_le g.r₀ d hr₀ hd m b (f t) (hc t ht)).trans ?_
    have h20 : (0 : ℝ) ≤ d / g.r₀ := by positivity
    have h12 : (1 : ℝ) ≤ 1 + d / g.r₀ := by linarith
    have hb' : (b : ℝ) ≤ i := by exact_mod_cast hbi
    calc ((m : ℝ) + b) ^ b * (1 + d / g.r₀) ^ (m + b)
        ≤ ((m : ℝ) + i) ^ b * (1 + d / g.r₀) ^ (m + i) := by
          apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
            (pow_le_pow_right₀ h12 (by omega)) (by positivity) (by positivity)
      _ ≤ ((m : ℝ) + i) ^ i * (1 + d / g.r₀) ^ (m + i) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rcases Nat.eq_zero_or_pos i with hi0 | hi0
          · subst hi0
            have hb0 : b = 0 := by omega
            subst hb0
            simp
          · have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi0
            exact pow_le_pow_right₀ (by linarith) hbi
  have key := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := i)
      (N := (⊤ : ℕ∞)) hug hfs (by exact_mod_cast le_top) hUT hU hmaps ht hgC hfD
  rw [← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  exact key

/-- Partial derivatives of `y ↦ q (y 1)`: zero if the word contains a derivative in direction `0`,
and `q^(|w|) (y 1)` otherwise. -/
theorem timeRows_weights_ring_s_asm_1_aux_depx2 (q : ℝ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    ∀ w : List (Fin 2), iteratedPartialDeriv w (fun y : R2 ↦ q (y 1)) =
      if (0 : Fin 2) ∈ w then (fun _ ↦ 0) else fun y : R2 ↦ iteratedDeriv w.length q (y 1)
  | [] => by funext y; simp [iteratedPartialDeriv_word]
  | d :: w => by
      have ih := timeRows_weights_ring_s_asm_1_aux_depx2 q hq w
      change ∂[d] (iteratedPartialDeriv w (fun y : R2 ↦ q (y 1))) = _
      rw [ih]
      by_cases h0 : (0 : Fin 2) ∈ w
      · have : (0 : Fin 2) ∈ d :: w := List.mem_cons_of_mem d h0
        simp only [ite_eq_left h0, ite_eq_left this]
        funext y
        change fderiv ℝ (fun _ : R2 ↦ (0 : ℝ)) y (e d) = 0
        simp
      · simp only [ite_eq_right h0]
        have hdq : Differentiable ℝ (iteratedDeriv w.length q) :=
          hq.differentiable_iteratedDeriv w.length (by exact_mod_cast WithTop.coe_lt_top _)
        funext y
        have hc : HasFDerivAt (fun y : R2 ↦ iteratedDeriv w.length q (y 1))
            ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (iteratedDeriv w.length q) (y 1))).comp
              (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 : R2 →L[ℝ] ℝ)) y := by
          have h1 : HasFDerivAt (fun y : R2 ↦ y 1) (EuclideanSpace.proj (𝕜 := ℝ)
              (ι := Fin 2) 1 : R2 →L[ℝ] ℝ) y :=
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
          have h2 := (hdq (y 1)).hasDerivAt.hasFDerivAt
          exact h2.comp y h1
        change fderiv ℝ (fun y : R2 ↦ iteratedDeriv w.length q (y 1)) y (e d) = _
        rw [hc.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
        obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
        · have hm : (0 : Fin 2) ∈ (0 : Fin 2) :: w := List.mem_cons_self
          rw [ite_eq_left hm]
          simp [e]
        · have hm : (0 : Fin 2) ∉ (1 : Fin 2) :: w := by simp [h0]
          rw [ite_eq_right hm]
          simp [e, iteratedDeriv_succ]

/-- The `n`-th derivative of `y ↦ y ^ (-m)` is `∏_{l < n} (-m - l)` times `r ^ (-(m + n))`. -/
private theorem timeRows_weights_ring_s_asm_1_aux_zpow_explicit (m n : ℕ) (r : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ (y ^ m)⁻¹) r =
      (∏ l ∈ Finset.range n, (((-(m : ℤ) : ℤ) : ℝ) - l)) * (r ^ (m + n))⁻¹ := by
  have hfun : (fun y : ℝ ↦ (y ^ m)⁻¹) = fun y : ℝ ↦ y ^ (-(m : ℤ)) := by norm_num
  rw [hfun, iteratedDeriv_eq_iterate, iter_deriv_zpow]
  congr 1
  rw [show (-(m : ℤ) - n : ℤ) = -((m + n : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

/-- `|∏_{l < n} (-m - l)| ≤ (m + n) ^ n`. -/
theorem timeRows_weights_ring_s_asm_1_aux_prod_bound (m n : ℕ) : |(∏ l ∈ Finset.range n,
    ((((-(m : ℤ) : ℤ) : ℝ) - l)))| ≤ ((m : ℝ) + n) ^ n := by
  rw [Finset.abs_prod]
  calc ∏ l ∈ Finset.range n, |((((-(m : ℤ) : ℤ) : ℝ) - l))| ≤ ∏ _l ∈ Finset.range n,
        ((m : ℝ) + n) := by
        apply Finset.prod_le_prod₀
        · intro l _; exact abs_nonneg _
        · intro l hl
          have hl' : (l : ℝ) < n := by exact_mod_cast Finset.mem_range.mp hl
          rw [show ((-(m : ℤ) : ℤ) : ℝ) - l = -((m : ℝ) + l) by push_cast; ring, abs_neg,
            abs_of_nonneg (by positivity)]
          linarith
    _ = ((m : ℝ) + n) ^ n := by rw [Finset.prod_const, Finset.card_range]

/-- Where the clamp `ψ` is the identity, the `n`-th derivative of `z ↦ (r_c + ψ z) ^ (-m)` is the
derivative of `(r_c + y) ^ (-m)` given by `timeRows_weights_ring_s_asm_1_aux_zpow_explicit`. -/
theorem timeRows_weights_ring_s_asm_1_aux_clamp_deriv {ψ : ℝ → ℝ} {a : ℝ}
    (hψ : ∀ y, |y| < a → ψ =ᶠ[𝓝 y] fun z ↦ z)
    (rc : ℝ) (m n : ℕ) (y : ℝ) (hy : |y| < a) :
    iteratedDeriv n (fun z : ℝ ↦ ((rc + ψ z) ^ m)⁻¹) y =
      (∏ l ∈ Finset.range n, (((-(m : ℤ) : ℤ) : ℝ) - l)) * ((rc + y) ^ (m + n))⁻¹ := by
  have hev : (fun z : ℝ ↦ ((rc + ψ z) ^ m)⁻¹) =ᶠ[𝓝 y] fun z ↦ ((rc + z) ^ m)⁻¹ :=
    (hψ y hy).mono fun z hz ↦ by simp only [hz]
  rw [Filter.EventuallyEq.iteratedDeriv_eq n hev]
  have hc := iteratedDeriv_comp_const_add n (fun r : ℝ ↦ (r ^ m)⁻¹) rc
  rw [show (fun z : ℝ ↦ ((rc + z) ^ m)⁻¹) = fun z ↦ (fun r : ℝ ↦ (r ^ m)⁻¹) (rc + z) from rfl, hc]
  exact timeRows_weights_ring_s_asm_1_aux_zpow_explicit m n (rc + y)

/-- With a smooth clamp `ψ` keeping `r_c + ψ` positive, `(r_c + ψ(y 1)) ^ (-m)` and
`r_c (r_c + ψ(y 1)) ^ (-m)` are jointly smooth on the stage interval times `ℝ²`. -/
theorem timeRows_weights_ring_s_asm_1_aux_H_smooth {g : RingGeom} (B : NodeBackground g)
    (hxc : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ))
    {ψ : ℝ → ℝ} (hψs : ContDiff ℝ ∞ ψ)
    (hden : ∀ s ∈ Icc B.tIn B.τ, ∀ y : ℝ, 0 < B.rc s + ψ y) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((B.rc z.1 + ψ (z.2 1)) ^ m)⁻¹) (Icc B.tIn B.τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.rc z.1 * ((B.rc z.1 + ψ (z.2 1)) ^ m)⁻¹)
      (Icc B.tIn B.τ ×ˢ univ) := by
  have hrc : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.rc z.1) (Icc B.tIn B.τ ×ˢ univ) :=
    (timeRows_weights_ring_s_asm_1_aux_rc_smooth B hxc).comp contDiff_fst.contDiffOn fun z hz ↦ hz.1
  have hψ2 : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ ψ (z.2 1)) :=
    hψs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp contDiff_snd)
  have hsum : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.rc z.1 + ψ (z.2 1)) (Icc B.tIn B.τ ×ˢ univ) :=
    hrc.add hψ2.contDiffOn
  have hinv : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((B.rc z.1 + ψ (z.2 1)) ^ m)⁻¹)
      (Icc B.tIn B.τ ×ˢ univ) :=
    (hsum.pow m).inv fun z hz ↦ pow_ne_zero _ (ne_of_gt (hden z.1 hz.1 (z.2 1)))
  exact ⟨hinv, hrc.mul hinv⟩

/-- Bounds on the derivatives of `((B.rc s + ψ (y 1)) ^ m)⁻¹` on a ball where the clamp `ψ` is the
identity. -/
theorem rc_add_clamp_pow_inv_iterPartial_le {g : RingGeom} (B : NodeBackground g)
    (hwf : B.WellFormed)
    (hxc : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ)) (L : ℝ) (hL : 1 ≤ L) (jm : ℕ)
    (hD : ∀ b, 1 ≤ b → b ≤ jm → ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin b B.xc (Icc B.tIn B.τ) s‖ ≤ L ^ b)
    {ψ : ℝ → ℝ} (hψs : ContDiff ℝ ∞ ψ) {d a' : ℝ} (hd : 0 < d) (ha' : g.r₀ / d + a' ≤ 7 * g.r₀ / 8)
    (hψid : ∀ y, |y| < a' → ψ =ᶠ[𝓝 y] fun z ↦ z)
    (hden : ∀ s ∈ Icc B.tIn B.τ, ∀ y : ℝ, g.r₀ / d ≤ B.rc s + ψ y)
    (m : ℕ) (hm : m ≤ 3) (kTop : ℕ) (i : ℕ) (hi : i ≤ jm) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ)
    (w : List (Fin 2)) (hw : w.length ≤ kTop) (x : R2) (hx : x ∈ Metric.ball (0 : R2) a') :
    |iteratedPartialDeriv w (fun y ↦
        iteratedDerivWithin i (fun s ↦ ((B.rc s + ψ (y 1)) ^ m)⁻¹) (Icc B.tIn B.τ) t) x| ≤
      ((3 + (kTop : ℝ)) ^ kTop *
        ((Nat.factorial jm : ℝ) *
          ((3 + (kTop : ℝ) + jm) ^ jm * (1 + d / g.r₀) ^ (3 + kTop + jm)))) * L ^ i ∧
    |iteratedPartialDeriv w (fun y ↦
        iteratedDerivWithin i (fun s ↦ B.rc s * ((B.rc s + ψ (y 1)) ^ m)⁻¹) (Icc B.tIn B.τ) t) x| ≤
      (2 ^ jm * (2 * g.r₀ + 1)) *
        ((3 + (kTop : ℝ)) ^ kTop *
          ((Nat.factorial jm : ℝ) *
            ((3 + (kTop : ℝ) + jm) ^ jm * (1 + d / g.r₀) ^ (3 + kTop + jm)))) * L ^ i := by
  have hr₀ := g.r₀_pos
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hU := uniqueDiffOn_Icc hab
  set n := w.length with hn
  set Cc : ℝ := (3 + (kTop : ℝ)) ^ kTop with hCc
  set Cd : ℝ := (Nat.factorial jm : ℝ) *
      ((3 + (kTop : ℝ) + jm) ^ jm * (1 + d / g.r₀) ^ (3 + kTop + jm)) with hCd
  have hCc0 : 0 ≤ Cc := by positivity
  have hCd0 : 0 ≤ Cd := by positivity
  have hLi : 0 ≤ L ^ i := by positivity
  have hden' : ∀ s ∈ Icc B.tIn B.τ, ∀ y : ℝ, 0 < B.rc s + ψ y :=
    fun s hs y ↦ lt_of_lt_of_le (by positivity) (hden s hs y)
  obtain ⟨hH, hH'⟩ := timeRows_weights_ring_s_asm_1_aux_H_smooth B hxc hψs hden' m
  have hx1 : |x 1| < a' := by
    have h1 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at this
    rw [Metric.mem_ball, dist_zero_right] at hx
    linarith
  have hcx : ∀ s ∈ Icc B.tIn B.τ, g.r₀ / d ≤ B.rc s + x 1 := by
    intro s hs
    have := timeRows_weights_ring_s_asm_1_aux_rc_lb B hwf s hs
    have h2 := neg_abs_le (x 1)
    have h3 := ha'
    linarith
  set c : ℝ := ∏ l ∈ Finset.range n, (((-(m : ℤ) : ℤ) : ℝ) - l)
  have hcb : |c| ≤ Cc := by
    refine (timeRows_weights_ring_s_asm_1_aux_prod_bound m n).trans ?_
    rw [hCc]
    calc ((m : ℝ) + n) ^ n ≤ (3 + (kTop : ℝ)) ^ n := by
          apply pow_le_pow_left₀ (by positivity)
          have : (m : ℝ) ≤ 3 := by exact_mod_cast hm
          have : (n : ℝ) ≤ kTop := by exact_mod_cast hw
          linarith
      _ ≤ (3 + (kTop : ℝ)) ^ kTop :=
        pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg kTop : (0 : ℝ) ≤ kTop)]) hw
  set G : ℝ → ℝ := fun s ↦ ((B.rc s + x 1) ^ (m + n))⁻¹
  have hGb : ∀ b ≤ jm, ContDiffOn ℝ ∞ G (Icc B.tIn B.τ) ∧
      |iteratedDerivWithin b G (Icc B.tIn B.τ) t| ≤ Cd * L ^ b := by
    intro b hb
    obtain ⟨h1, h2⟩ := rc_add_pow_inv_contDiffOn_and_deriv_le B hab hxc L b (fun b' hb1 hb' s hs ↦
        hD b' hb1 (hb'.trans hb) s hs)
      (m + n) hd (x 1) hcx t ht
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    rw [hCd]
    have h20 : (0 : ℝ) ≤ d / g.r₀ := by positivity
    have h12 : (1 : ℝ) ≤ 1 + d / g.r₀ := by linarith
    have hm3 : (m : ℝ) ≤ 3 := by exact_mod_cast hm
    have hnk : (n : ℝ) ≤ kTop := by exact_mod_cast hw
    have hbj : (b : ℝ) ≤ jm := by exact_mod_cast hb
    have hmn : ((m + n : ℕ) : ℝ) + b ≤ 3 + kTop + jm := by push_cast; linarith
    apply mul_le_mul (by exact_mod_cast Nat.factorial_le hb) _ (by positivity) (by positivity)
    apply mul_le_mul _ (pow_le_pow_right₀ h12 (by omega)) (by positivity) (by positivity)
    calc (((m + n : ℕ) : ℝ) + b) ^ b ≤
          (3 + (kTop : ℝ) + jm) ^ b := pow_le_pow_left₀ (by positivity) hmn _
      _ ≤ (3 + (kTop : ℝ) + jm) ^ jm :=
        pow_le_pow_right₀
            (by linarith [(Nat.cast_nonneg kTop : (0 : ℝ) ≤ kTop),
                 (Nat.cast_nonneg jm : (0 : ℝ) ≤ jm)]) hb
  have hEq : Set.EqOn (fun s ↦ iteratedPartialDeriv w (fun y : R2 ↦ ((B.rc s + ψ (y 1)) ^ m)⁻¹) x)
      (fun s ↦ if (0 : Fin 2) ∈ w then 0 else c * G s) (Icc B.tIn B.τ) := by
    intro s hs
    have hq : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦ ((B.rc s + ψ z) ^ m)⁻¹) :=
      ((contDiff_const.add (hψs.of_le (by exact_mod_cast le_top))).pow m).inv
        fun z ↦ pow_ne_zero _ (ne_of_gt (hden' s hs z))
    change iteratedPartialDeriv w (fun y : R2 ↦ ((B.rc s + ψ (y 1)) ^ m)⁻¹) x = _
    rw [timeRows_weights_ring_s_asm_1_aux_depx2 _ hq w]
    by_cases h0 : (0 : Fin 2) ∈ w
    · simp [h0]
    · simp only [ite_eq_right h0]
      rw [timeRows_weights_ring_s_asm_1_aux_clamp_deriv hψid (B.rc s) m n (x 1) hx1]
  have hswap :=
    (Layer.timeRows_Xt_aux_comm hab w (fun s y ↦ ((B.rc s + ψ (y 1)) ^ m)⁻¹) hH i t ht x).symm
  have hswap' :=
    (Layer.timeRows_Xt_aux_comm hab w (fun s y ↦
        B.rc s * ((B.rc s + ψ (y 1)) ^ m)⁻¹) hH' i t ht x).symm
  have hEq' : Set.EqOn (fun s ↦
      iteratedPartialDeriv w (fun y : R2 ↦ B.rc s * ((B.rc s + ψ (y 1)) ^ m)⁻¹) x)
      (fun s ↦ if (0 : Fin 2) ∈ w then 0 else B.rc s * (c * G s)) (Icc B.tIn B.τ) := by
    intro s hs
    change iteratedPartialDeriv w (fun y : R2 ↦ B.rc s * ((B.rc s + ψ (y 1)) ^ m)⁻¹) x = _
    rw [Analysis.iterPartial_const_mul]
    change B.rc s * iteratedPartialDeriv w (fun y : R2 ↦ ((B.rc s + ψ (y 1)) ^ m)⁻¹) x = _
    have h1 := hEq hs
    simp only at h1
    rw [h1]
    by_cases h0 : (0 : Fin 2) ∈ w <;> simp [h0]
  constructor
  · rw [hswap, iteratedDerivWithin_congr hEq ht]
    by_cases h0 : (0 : Fin 2) ∈ w
    · simp only [ite_eq_left h0, iteratedDerivWithin_const]
      split_ifs <;> simp only [abs_zero] <;> positivity
    · simp only [ite_eq_right h0]
      rw [iteratedDerivWithin_const_mul ht hU c
          (((hGb i hi).1 t ht).of_le (by exact_mod_cast le_top))]
      rw [abs_mul]
      calc |c| * |iteratedDerivWithin i G (Icc B.tIn B.τ) t| ≤ Cc * (Cd * L ^ i) :=
            mul_le_mul hcb (hGb i hi).2 (abs_nonneg _) hCc0
        _ = Cc * Cd * L ^ i := by ring
  · rw [hswap', iteratedDerivWithin_congr hEq' ht]
    by_cases h0 : (0 : Fin 2) ∈ w
    · simp only [ite_eq_left h0, iteratedDerivWithin_const]
      split_ifs <;> simp only [abs_zero] <;> positivity
    · simp only [ite_eq_right h0]
      have hrcS := timeRows_weights_ring_s_asm_1_aux_rc_smooth B hxc
      have hcG : ContDiffOn ℝ ∞ (fun s ↦ c * G s) (Icc B.tIn B.τ) :=
        contDiffOn_const.mul (hGb jm le_rfl).1
      have hleib := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := i)
          (N := (⊤ : ℕ∞)) hrcS hcG hU ht
        (by exact_mod_cast le_top)
      rw [← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      refine hleib.trans ?_
      have hrcb : ∀ j ≤ i, ‖iteratedFDerivWithin ℝ j B.rc (Icc B.tIn B.τ) t‖ ≤
          (2 * g.r₀ + 1) * L ^ j := by
        intro j hj
        rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs]
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · rw [iteratedDerivWithin_zero, pow_zero, mul_one]
          have h1 := timeRows_weights_ring_s_asm_1_aux_rc_lb B hwf t ht
          have h2 : B.rc t ≤ g.r₀ + g.R₀ / 2 := by
            have := hwf.node_ok t ht
            have h3 : (B.xc t) 1 ≤ ‖B.xc t‖ := by
              have := PiLp.norm_apply_le (B.xc t) 1
              rw [Real.norm_eq_abs] at this
              exact (le_abs_self _).trans this
            have h4 : ‖B.xc t‖ ≤ g.R₀ / 2 := this
            rw [timeRows_weights_ring_s_asm_1_aux_rc_eq]; linarith
          have h5 := g.R₀_le
          rw [abs_of_pos (by linarith)]
          linarith
        · calc |iteratedDerivWithin j B.rc (Icc B.tIn B.τ) t| ≤ L ^ j :=
                (timeRows_weights_ring_s_asm_1_aux_rc_deriv B hab hxc j hj1 t ht).trans
                  (hD j hj1 (hj.trans hi) t ht)
            _ ≤ (2 * g.r₀ + 1) * L ^ j := le_mul_of_one_le_left (by positivity) (by linarith)
      have hGb' : ∀ j ≤ i, ‖iteratedFDerivWithin ℝ (i - j) (fun s ↦ c * G s) (Icc B.tIn B.τ) t‖ ≤
          Cc * Cd * L ^ (i - j) := by
        intro j hj
        rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs,
          iteratedDerivWithin_const_mul ht hU c
            (((hGb (i - j) (by omega)).1 t ht).of_le
              (by generalize i - j = q; exact_mod_cast le_top)), abs_mul]
        calc |c| * |iteratedDerivWithin (i - j) G (Icc B.tIn B.τ) t| ≤ Cc * (Cd * L ^ (i - j)) :=
              mul_le_mul hcb (hGb (i - j) (by omega)).2 (abs_nonneg _) hCc0
          _ = _ := by ring
      calc ∑ j ∈ Finset.range (i + 1),
            (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j B.rc (Icc B.tIn B.τ) t‖ *
              ‖iteratedFDerivWithin ℝ (i - j) (fun s ↦ c * G s) (Icc B.tIn B.τ) t‖
          ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ((2 * g.r₀ + 1) * L ^ j) *
            (Cc * Cd * L ^ (i - j)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            apply mul_le_mul (mul_le_mul_of_nonneg_left (hrcb j hj') (by positivity)) (hGb' j hj')
                (by positivity)
              (by positivity)
        _ = (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ)) *
            ((2 * g.r₀ + 1) * (Cc * Cd) * L ^ i) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have : L ^ j * L ^ (i - j) = L ^ i := by rw [← pow_add, Nat.add_sub_cancel' hj']
            rw [← this]; ring
        _ = 2 ^ i * ((2 * g.r₀ + 1) * (Cc * Cd) * L ^ i) := by
            congr 1
            have := Nat.sum_range_choose i
            exact_mod_cast this
        _ ≤ 2 ^ jm * ((2 * g.r₀ + 1) * (Cc * Cd) * L ^ i) := by
            apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
        _ = _ := by ring

/-- Time rows of the radial weights. For each `jm` and `kTop` one constant `Cw` works for every
well-formed node background with `1 ≤ L` and `P ≤ L`: `1 / r` and `r_c / r` are jointly smooth on
the stage interval times the ball of radius `R₀ / 2`, and the `i`-th time derivatives of `1 / r`,
`1 / r ^ 3` and `r_c / r` have `C^k` norms on that ball at most `Cw L ^ i` for `i ≤ jm` and
`k ≤ kTop`. -/
theorem timeRows_weights_ring (g : RingGeom) : ∀ (jm kTop : ℕ), ∃ Cw : ℝ, 0 ≤ Cw ∧
    ∀ {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g} (K : Layer.S4Const) (L : ℝ),
      B.WellFormed → BgTimeDataRing κ p B K jm L → 1 ≤ L → K.P ≤ L →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (B.rad z.1 z.2)⁻¹)
        (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.R₀ / 2)) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.rc z.1 / B.rad z.1 z.2)
        (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.R₀ / 2)) ∧
      ∀ i ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ kTop,
        Analysis.cnormOn (Metric.ball (0 : R2) (g.R₀ / 2)) k
            (fun x ↦ iteratedDerivWithin i (fun s ↦ (B.rad s x)⁻¹) (Icc B.tIn B.τ) t) ≤
              ENNReal.ofReal (Cw * L ^ i) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) (g.R₀ / 2)) k
            (fun x ↦ iteratedDerivWithin i (fun s ↦ (B.rad s x ^ 3)⁻¹) (Icc B.tIn B.τ) t) ≤
              ENNReal.ofReal (Cw * L ^ i) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) (g.R₀ / 2)) k
            (fun x ↦ iteratedDerivWithin i (fun s ↦ B.rc s / B.rad s x) (Icc B.tIn B.τ) t) ≤
              ENNReal.ofReal (Cw * L ^ i) := by
  intro jm kTop
  have hr₀ := g.r₀_pos
  have hR₀ := g.R₀_pos
  set C0 : ℝ := (3 + (kTop : ℝ)) ^ kTop *
    ((Nat.factorial jm : ℝ) * ((3 + (kTop : ℝ) + jm) ^ jm * (1 + 2 / g.r₀) ^ (3 + kTop + jm)))
  set Cw : ℝ := (2 ^ jm * (2 * g.r₀ + 1)) * C0 with hCw
  have hC00 : 0 ≤ C0 := by positivity
  have hCw0 : 0 ≤ Cw := by positivity
  have hC0le : C0 ≤ Cw := by
    rw [hCw]
    refine le_mul_of_one_le_left hC00 ?_
    have : (1 : ℝ) ≤ 2 ^ jm := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨Cw, hCw0, ?_⟩
  intro κ p B K L hwf hBT hL hPL
  have hxc := hBT.smoothXc
  obtain ⟨ψ, hψs, hψeq, hψb, hψid⟩ :=
    timeRows_weights_ring_s_asm_1_aux_clamp (g.R₀ / 2) (by positivity)
  have hden : ∀ s ∈ Icc B.tIn B.τ, ∀ y : ℝ, g.r₀ / 2 ≤ B.rc s + ψ y := by
    intro s hs y
    have h1 := timeRows_weights_ring_s_asm_1_aux_rc_lb B hwf s hs
    have h2 : |ψ y| ≤ 2 * (g.R₀ / 2) := hψb y
    have h3 := neg_abs_le (ψ y)
    have h4 := g.R₀_le
    linarith
  have hden' : ∀ s ∈ Icc B.tIn B.τ, ∀ y : ℝ, 0 < B.rc s + ψ y :=
    fun s hs y ↦ lt_of_lt_of_le (by positivity) (hden s hs y)
  have hD : ∀ b, 1 ≤ b → b ≤ jm → ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin b B.xc (Icc B.tIn B.τ) s‖ ≤ L ^ b := by
    intro b hb1 hbj s hs
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have h1 := hBT.dtXc b' (by omega) s hs
    calc ‖iteratedDerivWithin (b' + 1) B.xc (Icc B.tIn B.τ) s‖ ≤ K.P * L ^ b' := h1
      _ ≤ L * L ^ b' := mul_le_mul_of_nonneg_right hPL (by positivity)
      _ = L ^ (b' + 1) := by ring
  have hagree : ∀ (s : ℝ), ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2), B.rad s y = B.rc s + ψ (y 1) := by
    intro s y hy
    have h1 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at this
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [row_O4_s_asm_4_aux_p6Rad, hψeq (y 1) (by linarith)]
  obtain ⟨hH1, hH1'⟩ := timeRows_weights_ring_s_asm_1_aux_H_smooth B hxc hψs hden' 1
  have hsub : Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.R₀ / 2) ⊆ Icc B.tIn B.τ ×ˢ (univ : Set R2) :=
    prod_mono le_rfl (subset_univ _)
  refine ⟨(hH1.mono hsub).congr fun z hz ↦ ?_, (hH1'.mono hsub).congr fun z hz ↦ ?_, ?_⟩
  · show (B.rad z.1 z.2)⁻¹ = ((B.rc z.1 + ψ (z.2 1)) ^ 1)⁻¹
    rw [pow_one, hagree z.1 z.2 hz.2]
  · show B.rc z.1 / B.rad z.1 z.2 = B.rc z.1 * ((B.rc z.1 + ψ (z.2 1)) ^ 1)⁻¹
    rw [pow_one, hagree z.1 z.2 hz.2, div_eq_mul_inv]
  intro i hi t ht k hk
  have hV : IsOpen (Metric.ball (0 : R2) (g.R₀ / 2)) := Metric.isOpen_ball
  have hcore := fun (m : ℕ) (hm : m ≤ 3) (w : List (Fin 2)) (hw : w.length ≤ kTop) (x : R2)
      (hx : x ∈ Metric.ball (0 : R2) (g.R₀ / 2)) ↦
    rc_add_clamp_pow_inv_iterPartial_le B hwf hxc L hL jm hD hψs (by norm_num)
      (by linarith [g.R₀_le, g.r₀_pos]) hψid hden m hm kTop i hi t ht w hw x hx
  have hLi : 0 ≤ L ^ i := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
    have heq : ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2),
        (fun y ↦ iteratedDerivWithin i (fun s ↦ (B.rad s y)⁻¹) (Icc B.tIn B.τ) t) y =
        (fun y ↦ iteratedDerivWithin i (fun s ↦
          ((B.rc s + ψ (y 1)) ^ 1)⁻¹) (Icc B.tIn B.τ) t) y := by
      grind
    rw [Layer.iteratedPartialDeriv_congr_of_eqOn hV heq w x hx]
    exact ((hcore 1 (by norm_num) w (hw.trans hk) x hx).1).trans
        (mul_le_mul_of_nonneg_right hC0le hLi)
  · refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
    have heq : ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2),
        (fun y ↦ iteratedDerivWithin i (fun s ↦ (B.rad s y ^ 3)⁻¹) (Icc B.tIn B.τ) t) y =
        (fun y ↦ iteratedDerivWithin i (fun s ↦
          ((B.rc s + ψ (y 1)) ^ 3)⁻¹) (Icc B.tIn B.τ) t) y := by
      grind
    rw [Layer.iteratedPartialDeriv_congr_of_eqOn hV heq w x hx]
    exact ((hcore 3 le_rfl w (hw.trans hk) x hx).1).trans (mul_le_mul_of_nonneg_right hC0le hLi)
  · refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
    have heq : ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2),
        (fun y ↦ iteratedDerivWithin i (fun s ↦ B.rc s / B.rad s y) (Icc B.tIn B.τ) t) y =
        (fun y ↦ iteratedDerivWithin i (fun s ↦
          B.rc s * ((B.rc s + ψ (y 1)) ^ 1)⁻¹) (Icc B.tIn B.τ) t) y := by
      grind
    rw [Layer.iteratedPartialDeriv_congr_of_eqOn hV heq w x hx]
    exact (hcore 1 (by norm_num) w (hw.trans hk) x hx).2

/-- The mixed partials at the node of `r ^ (-m)`: zero with any derivative in direction `0`, and
`∏_{l < q} (-m - l) r_c ^ (-(m + q))` for `q` radial derivatives. -/
private theorem timeRows_PMweights_ring_s_asm_1_aux_jet0 {g : RingGeom}
    (B : NodeBackground g) {ψ : ℝ → ℝ}
    (hψs : ContDiff ℝ ∞ ψ)
    (hψeq : ∀ y, |y| ≤ g.R₀ / 2 → ψ y = y) (hψid : ∀ y, |y| < g.R₀ / 2 → ψ =ᶠ[𝓝 y] fun z ↦ z)
    (s : ℝ) (hden : ∀ y : ℝ, 0 < B.rc s + ψ y) (m j q : ℕ) :
    Analysis.mixedPartial j q (fun y : R2 ↦ ((B.rad s y) ^ m)⁻¹) 0 =
      if j =
        0 then (∏ l ∈ Finset.range q,
                (((-(m : ℤ) : ℤ) : ℝ) - l)) * ((B.rc s) ^ (m + q))⁻¹ else 0 := by
  have hR₀ := g.R₀_pos
  have hV : IsOpen (Metric.ball (0 : R2) (g.R₀ / 2)) := Metric.isOpen_ball
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) (g.R₀ / 2) := Metric.mem_ball_self (by positivity)
  have heq : ∀ y ∈ Metric.ball (0 : R2) (g.R₀ / 2),
      (fun y : R2 ↦ ((B.rad s y) ^ m)⁻¹) y = (fun y : R2 ↦ ((B.rc s + ψ (y 1)) ^ m)⁻¹) y := by
    intro y hy
    have h1 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at this
    rw [Metric.mem_ball, dist_zero_right] at hy
    change ((B.rad s y) ^ m)⁻¹ = ((B.rc s + ψ (y 1)) ^ m)⁻¹
    rw [row_O4_s_asm_4_aux_p6Rad, hψeq (y 1) (by linarith)]
  unfold Analysis.mixedPartial
  rw [Layer.iteratedPartialDeriv_congr_of_eqOn hV heq _ 0 h0]
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦ ((B.rc s + ψ z) ^ m)⁻¹) :=
    ((contDiff_const.add (hψs.of_le (by exact_mod_cast le_top))).pow m).inv fun z ↦
      pow_ne_zero _ (ne_of_gt (hden z))
  rw [timeRows_weights_ring_s_asm_1_aux_depx2 _ hq]
  have hmem : ((0 : Fin 2) ∈ List.replicate j (0 : Fin 2) ++ List.replicate q (1 : Fin 2)) ↔
      j ≠ 0 := by
    norm_num
  by_cases hj : j = 0
  · subst hj
    have : (0 : Fin 2) ∉ List.replicate 0 (0 : Fin 2) ++ List.replicate q (1 : Fin 2) := by
      simp [List.mem_replicate]
    rw [ite_eq_right this, ite_eq_left rfl]
    simp only [List.length_append, List.length_replicate, zero_add]
    change iteratedDeriv q (fun z : ℝ ↦ ((B.rc s + ψ z) ^ m)⁻¹) ((0 : R2) 1) = _
    rw [show ((0 : R2) 1) = (0 : ℝ) from rfl,
        timeRows_weights_ring_s_asm_1_aux_clamp_deriv hψid (B.rc s) m q 0
        (by simp only [abs_zero, Nat.ofNat_pos, div_pos_iff_of_pos_right]; positivity), add_zero]
  · rw [ite_eq_left (hmem.mpr hj), ite_eq_right hj]

/-- The Taylor polynomial of degree `M` of `r ^ (-m)` at the node is
`∑_{i ≤ M} (∏_{l < i} (-m - l) / i!) r_c ^ (-(m + i)) (x 1) ^ i`. -/
private theorem timeRows_PMweights_ring_s_asm_1_aux_PM_eq {g : RingGeom}
    (B : NodeBackground g) {ψ : ℝ → ℝ}
    (hψs : ContDiff ℝ ∞ ψ)
    (hψeq : ∀ y, |y| ≤ g.R₀ / 2 → ψ y = y) (hψid : ∀ y, |y| < g.R₀ / 2 → ψ =ᶠ[𝓝 y] fun z ↦ z)
    (s : ℝ) (hden : ∀ y : ℝ, 0 < B.rc s + ψ y) (m M : ℕ) (x : R2) :
    Analysis.taylorTrunc M (fun y : R2 ↦ ((B.rad s y) ^ m)⁻¹) x =
      ∑ i ∈ Finset.range (M + 1),
        ((∏ l ∈ Finset.range i, (((-(m : ℤ) : ℤ) : ℝ) - l)) / (Nat.factorial i : ℝ)) *
        ((B.rc s) ^ (m + i))⁻¹ * (x 1) ^ i := by
  unfold Analysis.taylorTrunc
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single 0]
  · rw [timeRows_PMweights_ring_s_asm_1_aux_jet0 B hψs hψeq hψid s hden m 0
        (i - 0), ite_eq_left rfl]
    simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    ring
  · intro j _ hj0
    rw [timeRows_PMweights_ring_s_asm_1_aux_jet0 B hψs hψeq hψid s hden m j (i - j),
        ite_eq_right hj0, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos i)) h

/-- For `|z| ≤ 2`, the `n`-th derivative of `y ↦ y ^ i` is at most `(i + n) ^ n 2 ^ i`. -/
private theorem timeRows_PMweights_ring_s_asm_1_aux_pow_deriv_bound (i n : ℕ) (z : ℝ)
    (hz : |z| ≤ 2) :
    |iteratedDeriv n (fun y : ℝ ↦ y ^ i) z| ≤ ((i : ℝ) + n) ^ n * 2 ^ i := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_pow, abs_mul]
  have h1 : |(∏ l ∈ Finset.range n, (((i : ℝ)) - l))| ≤ ((i : ℝ) + n) ^ n := by
    rw [Finset.abs_prod]
    calc ∏ l ∈ Finset.range n, |((i : ℝ) - l)| ≤ ∏ _l ∈ Finset.range n, ((i : ℝ) + n) := by
          apply Finset.prod_le_prod₀
          · intro l _; exact abs_nonneg _
          · intro l hl
            have hl' : (l : ℝ) < n := by exact_mod_cast Finset.mem_range.mp hl
            rw [abs_le]
            constructor <;> linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l),
              (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  have h2 : |z ^ (i - n)| ≤ 2 ^ i := by
    rw [abs_pow]
    calc |z| ^ (i - n) ≤ 2 ^ (i - n) := pow_le_pow_left₀ (abs_nonneg _) hz _
      _ ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

/-- A polynomial `∑_{i ≤ M} κ i r_c ^ (-(m₀ + i)) (x 1) ^ i` with `|κ i| ≤ Kκ` and `m₀ ≤ 3` is
jointly smooth, and when the node path has time rows `L ^ b`, every space derivative up to order
`kTop` of its `a`-th time derivative on the ball of radius `2` is at most an explicit constant times
`L ^ a`. -/
private theorem timeRows_PMweights_ring_s_asm_1_aux_PMcore {g : RingGeom}
    (B : NodeBackground g) (hwf : B.WellFormed)
    (hxc : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ)) (L : ℝ) (hL : 1 ≤ L) (jm : ℕ)
    (hD : ∀ b, 1 ≤ b → b ≤ jm → ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin b B.xc (Icc B.tIn B.τ) s‖ ≤ L ^ b)
    (M kTop m₀ : ℕ) (hm₀ : m₀ ≤ 3) (κ : ℕ → ℝ) (Kκ : ℝ) (hKκ : 0 ≤ Kκ) (hκ : ∀ i ≤ M, |κ i| ≤ Kκ) :
    Layer.EnvSmooth (Icc B.tIn B.τ)
      (fun s x ↦ ∑ i ∈ Finset.range (M + 1), κ i * ((B.rc s) ^ (m₀ + i))⁻¹ * (x 1) ^ i) ∧
    ∀ a ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ (w : List (Fin 2)), w.length ≤ kTop →
    ∀ y ∈ Metric.ball (0 : R2) 2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin a
          (fun s ↦ ∑ i ∈ Finset.range (M + 1), κ i * ((B.rc s) ^ (m₀ + i))⁻¹ * (x 1) ^ i)
            (Icc B.tIn B.τ) t) y| ≤
        (((M : ℝ) + 1) * Kκ * ((Nat.factorial jm : ℝ) *
          ((3 + (M : ℝ) + jm) ^ jm * (1 + 2 / g.r₀) ^ (3 + M + jm))) *
          (((M : ℝ) + kTop + 1) ^ kTop * 2 ^ M)) * L ^ a := by
  have hr₀ := g.r₀_pos
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hU := uniqueDiffOn_Icc hab
  set Cd : ℝ := (Nat.factorial jm : ℝ) *
      ((3 + (M : ℝ) + jm) ^ jm * (1 + 2 / g.r₀) ^ (3 + M + jm)) with hCd
  have hc0 : ∀ s ∈ Icc B.tIn B.τ, g.r₀ / 2 ≤ B.rc s + 0 := fun s hs ↦ by
    have := timeRows_weights_ring_s_asm_1_aux_rc_lb B hwf s hs; linarith
  have hcoef : ∀ i ≤ M, ∀ b ≤ jm, ∀ t ∈ Icc B.tIn B.τ,
      ContDiffOn ℝ ∞ (fun s ↦ ((B.rc s) ^ (m₀ + i))⁻¹) (Icc B.tIn B.τ) ∧
      |iteratedDerivWithin b (fun s ↦ ((B.rc s) ^ (m₀ + i))⁻¹) (Icc B.tIn B.τ) t| ≤ Cd * L ^ b := by
    intro i hi b hb t ht
    obtain ⟨h1, h2⟩ := rc_add_pow_inv_contDiffOn_and_deriv_le B hab hxc L b (fun b' hb1 hb' s hs ↦
        hD b' hb1 (hb'.trans hb) s hs)
      (m₀ + i) (by norm_num) 0 hc0 t ht
    simp only [add_zero] at h1 h2
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    rw [hCd]
    have h20 : (0 : ℝ) ≤ 2 / g.r₀ := by positivity
    have h12 : (1 : ℝ) ≤ 1 + 2 / g.r₀ := by linarith
    have hm3 : (m₀ : ℝ) ≤ 3 := by exact_mod_cast hm₀
    have hiM : (i : ℝ) ≤ M := by exact_mod_cast hi
    have hbj : (b : ℝ) ≤ jm := by exact_mod_cast hb
    have hmn : ((m₀ + i : ℕ) : ℝ) + b ≤ 3 + M + jm := by push_cast; linarith
    apply mul_le_mul (by exact_mod_cast Nat.factorial_le hb) _ (by positivity) (by positivity)
    apply mul_le_mul _ (pow_le_pow_right₀ h12 (by omega)) (by positivity) (by positivity)
    calc (((m₀ + i : ℕ) : ℝ) + b) ^ b ≤
          (3 + (M : ℝ) + jm) ^ b := pow_le_pow_left₀ (by positivity) hmn _
      _ ≤ (3 + (M : ℝ) + jm) ^ jm :=
        pow_le_pow_right₀
            (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M),
                 (Nat.cast_nonneg jm : (0 : ℝ) ≤ jm)]) hb
  constructor
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ i ∈ Finset.range (M + 1),
        κ i * ((B.rc z.1) ^ (m₀ + i))⁻¹ * (z.2 1) ^ i)
      (Icc B.tIn B.τ ×ˢ univ)
    refine ContDiffOn.sum fun i hi ↦ ?_
    have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((B.rc z.1) ^ (m₀ + i))⁻¹) (Icc B.tIn B.τ ×ˢ univ) :=
      ((hcoef i hi' 0 (Nat.zero_le _) B.tIn (left_mem_Icc.mpr hab.le)).1).comp
        contDiff_fst.contDiffOn fun z hz ↦ hz.1
    have h2 : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ (z.2 1) ^ i) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp contDiff_snd).pow i
    exact (contDiffOn_const.mul h1).mul h2.contDiffOn
  · intro a ha t ht w hw y hy
    set d : ℕ → ℝ := fun i ↦ iteratedDerivWithin a (fun s ↦ ((B.rc s) ^ (m₀ + i))⁻¹)
        (Icc B.tIn B.τ) t with hd
    have hdb : ∀ i ≤ M, |d i| ≤ Cd * L ^ a := fun i hi ↦ (hcoef i hi a ha t ht).2
    have hlin : (fun x : R2 ↦ iteratedDerivWithin a
        (fun s ↦ ∑ i ∈ Finset.range (M + 1), κ i * ((B.rc s) ^ (m₀ + i))⁻¹ * (x 1) ^ i)
          (Icc B.tIn B.τ) t) =
        fun x : R2 ↦ (fun z : ℝ ↦ ∑ i ∈ Finset.range (M + 1), (κ i * d i) * z ^ i) (x 1) := by
      funext x
      have hterm : ∀ i ∈ Finset.range (M + 1), ContDiffWithinAt ℝ a
          (fun s ↦ κ i * ((B.rc s) ^ (m₀ + i))⁻¹ * (x 1) ^ i) (Icc B.tIn B.τ) t := by
        intro i hi
        have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := (((hcoef i hi' 0 (Nat.zero_le _) t ht).1 t ht).of_le (by exact_mod_cast le_top) :
          ContDiffWithinAt ℝ a (fun s ↦ ((B.rc s) ^ (m₀ + i))⁻¹) (Icc B.tIn B.τ) t)
        exact (contDiffWithinAt_const.mul h1).mul contDiffWithinAt_const
      rw [iteratedDerivWithin_fun_sum ht hU hterm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : ContDiffWithinAt ℝ a (fun s ↦ ((B.rc s) ^ (m₀ + i))⁻¹) (Icc B.tIn B.τ) t :=
        (((hcoef i hi' 0 (Nat.zero_le _) t ht).1 t ht).of_le (by exact_mod_cast le_top))
      have e1 : (fun s ↦ κ i * ((B.rc s) ^ (m₀ + i))⁻¹ * (x 1) ^ i) = fun s ↦
          (κ i * (x 1) ^ i) * ((B.rc s) ^ (m₀ + i))⁻¹ := by
        grind
      rw [e1, iteratedDerivWithin_const_mul ht hU _ h1, hd]
      ring
    rw [hlin]
    have hQ : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦ ∑ i ∈ Finset.range (M + 1), (κ i * d i) * z ^ i) :=
      ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
    rw [timeRows_weights_ring_s_asm_1_aux_depx2 _ hQ]
    have hB0 : 0 ≤ (((M : ℝ) + 1) * Kκ * Cd * (((M : ℝ) + kTop + 1) ^ kTop * 2 ^ M)) * L ^ a := by
      positivity
    by_cases h0 : (0 : Fin 2) ∈ w
    · rw [ite_eq_left h0]; simpa using hB0
    · rw [ite_eq_right h0]
      have hy1 : |y 1| ≤ 2 := by
        have h1 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at this
        rw [Metric.mem_ball, dist_zero_right] at hy
        linarith
      change |iteratedDeriv w.length (fun z : ℝ ↦
          ∑ i ∈ Finset.range (M + 1), (κ i * d i) * z ^ i) (y 1)| ≤ _
      rw [iteratedDeriv_fun_sum fun i _ ↦ (contDiff_const.mul (contDiff_id.pow i)).contDiffAt]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i ∈ Finset.range (M + 1),
          |iteratedDeriv w.length (fun z : ℝ ↦ (κ i * d i) * z ^ i) (y 1)| ≤
          Kκ * (Cd * L ^ a) * (((M : ℝ) + kTop + 1) ^ kTop * 2 ^ M) := by
        intro i hi
        have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [iteratedDeriv_const_mul _ ((contDiff_id.pow i).contDiffAt), abs_mul, abs_mul]
        have hp := timeRows_PMweights_ring_s_asm_1_aux_pow_deriv_bound i w.length (y 1) hy1
        have hp' : |iteratedDeriv w.length (fun z : ℝ ↦ z ^ i) (y 1)| ≤
            ((M : ℝ) + kTop + 1) ^ kTop * 2 ^ M := by
          refine hp.trans ?_
          have hiM : (i : ℝ) ≤ M := by exact_mod_cast hi'
          have hwk : (w.length : ℝ) ≤ kTop := by exact_mod_cast hw
          have hi1 : (i : ℝ) + w.length ≤ (M : ℝ) + kTop + 1 := by linarith
          apply mul_le_mul _ (pow_le_pow_right₀ (by norm_num) hi') (by positivity) (by positivity)
          calc ((i : ℝ) + w.length) ^ w.length ≤
                ((M : ℝ) + kTop + 1) ^ w.length := pow_le_pow_left₀ (by positivity) hi1 _
            _ ≤ ((M : ℝ) + kTop + 1) ^ kTop :=
                pow_le_pow_right₀
                  (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M),
                       (Nat.cast_nonneg kTop : (0 : ℝ) ≤ kTop)]) hw
        exact mul_le_mul (mul_le_mul (hκ i hi') (hdb i hi') (abs_nonneg _) hKκ) hp' (abs_nonneg _)
            (by positivity)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      have : (0 : ℝ) ≤ Kκ * (Cd * L ^ a) * (((M : ℝ) + kTop + 1) ^ kTop * 2 ^ M) := by positivity
      nlinarith

/-- Time rows of the polynomial models of the radial weights. For each `jm`, `kTop` and `M` one
constant `Cw` works for every well-formed node background with `1 ≤ L` and `P ≤ L`: the Taylor
polynomials of degree `M` of `1 / r`, `1 / r ^ 3` and `r_c / r` are jointly smooth, the last one
equals `1` at the node, and on the ball of radius `2` every space derivative up to order `kTop` of
their `a`-th time derivatives is at most `Cw L ^ a`. -/
theorem timeRows_PMweights_ring (g : RingGeom) : ∀ (jm kTop M : ℕ), ∃ Cw : ℝ, 0 ≤ Cw ∧
    ∀ {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g} (K : Layer.S4Const) (L : ℝ),
      B.WellFormed → BgTimeDataRing κ p B K jm L → 1 ≤ L → K.P ≤ L →
      (Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ B.PMinvR M s x) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ B.PMinvR3 M s x) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ B.PMrcOverR M s x)) ∧
      (∀ s ∈ Icc B.tIn B.τ, B.PMrcOverR M s 0 = 1) ∧
      ∀ a ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ (w : List (Fin 2)), w.length ≤ kTop →
      ∀ y ∈ Metric.ball (0 : R2) 2,
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin a (fun s ↦ B.PMinvR M s x) (Icc B.tIn B.τ) t) y| ≤ Cw * L ^ a ∧
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin a (fun s ↦ B.PMinvR3 M s x) (Icc B.tIn B.τ) t) y| ≤ Cw * L ^ a ∧
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin a (fun s ↦ B.PMrcOverR M s x) (Icc B.tIn B.τ) t) y| ≤
            Cw * L ^ a := by
  intro jm kTop M
  have hr₀ := g.r₀_pos
  have hR₀ := g.R₀_pos
  set Kκ : ℝ := (3 + (M : ℝ)) ^ M with hKκ
  set Cw : ℝ := ((M : ℝ) + 1) * Kκ *
      ((Nat.factorial jm : ℝ) * ((3 + (M : ℝ) + jm) ^ jm * (1 + 2 / g.r₀) ^ (3 + M + jm))) *
    (((M : ℝ) + kTop + 1) ^ kTop * 2 ^ M)
  refine ⟨Cw, by positivity, ?_⟩
  intro κ p B K L hwf hBT hL hPL
  have hxc := hBT.smoothXc
  obtain ⟨ψ, hψs, hψeq, hψb, hψid⟩ :=
    timeRows_weights_ring_s_asm_1_aux_clamp (g.R₀ / 2) (by positivity)
  have hden' : ∀ s ∈ Icc B.tIn B.τ, ∀ y : ℝ, 0 < B.rc s + ψ y := by
    intro s hs y
    have h1 := timeRows_weights_ring_s_asm_1_aux_rc_lb B hwf s hs
    have h2 : |ψ y| ≤ 2 * (g.R₀ / 2) := hψb y
    have h3 := neg_abs_le (ψ y)
    have h4 := g.R₀_le
    linarith
  have hrc0 : ∀ s ∈ Icc B.tIn B.τ, B.rc s ≠ 0 := fun s hs ↦ by
    have := timeRows_weights_ring_s_asm_1_aux_rc_lb B hwf s hs
    exact ne_of_gt (by linarith)
  have hD : ∀ b, 1 ≤ b → b ≤ jm → ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin b B.xc (Icc B.tIn B.τ) s‖ ≤ L ^ b := by
    intro b hb1 hbj s hs
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have h1 := hBT.dtXc b' (by omega) s hs
    calc ‖iteratedDerivWithin (b' + 1) B.xc (Icc B.tIn B.τ) s‖ ≤ K.P * L ^ b' := h1
      _ ≤ L * L ^ b' := mul_le_mul_of_nonneg_right hPL (by positivity)
      _ = L ^ (b' + 1) := by ring
  set κf : ℕ → ℕ → ℝ := fun m i ↦
      (∏ l ∈ Finset.range i, (((-(m : ℤ) : ℤ) : ℝ) - l)) / (Nat.factorial i : ℝ) with hκf
  have hκb : ∀ m ≤ 3, ∀ i ≤ M, |κf m i| ≤ Kκ := by
    intro m hm i hi
    rw [hκf]; dsimp only
    rw [abs_div, Nat.abs_cast]
    have hf1 : (1 : ℝ) ≤ Nat.factorial i := by exact_mod_cast Nat.factorial_pos i
    refine (div_le_self (abs_nonneg _) hf1).trans
        ((timeRows_weights_ring_s_asm_1_aux_prod_bound m i).trans ?_)
    rw [hKκ]
    have hm3 : (m : ℝ) ≤ 3 := by exact_mod_cast hm
    have hiM : (i : ℝ) ≤ M := by exact_mod_cast hi
    calc ((m : ℝ) + i) ^ i ≤ (3 + (M : ℝ)) ^ i := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ (3 + (M : ℝ)) ^ M := pow_le_pow_right₀ (by linarith) hi
  have hE1 : ∀ s ∈ Icc B.tIn B.τ, ∀ x : R2, B.PMinvR M s x =
      ∑ i ∈ Finset.range (M + 1), κf 1 i * ((B.rc s) ^ (1 + i))⁻¹ * (x 1) ^ i := by
    intro s hs x
    change Analysis.taylorTrunc M (fun y ↦ (B.rad s y)⁻¹) x = _
    rw [show (fun y : R2 ↦ (B.rad s y)⁻¹) = fun y ↦ ((B.rad s y) ^ 1)⁻¹ by funext y; rw [pow_one]]
    rw [timeRows_PMweights_ring_s_asm_1_aux_PM_eq B hψs hψeq hψid s (hden' s hs) 1 M x]
  have hE3 : ∀ s ∈ Icc B.tIn B.τ, ∀ x : R2, B.PMinvR3 M s x =
      ∑ i ∈ Finset.range (M + 1), κf 3 i * ((B.rc s) ^ (3 + i))⁻¹ * (x 1) ^ i := by
    intro s hs x
    change Analysis.taylorTrunc M (fun y ↦ (B.rad s y ^ 3)⁻¹) x = _
    rw [timeRows_PMweights_ring_s_asm_1_aux_PM_eq B hψs hψeq hψid s (hden' s hs) 3 M x]
  have hEr : ∀ s ∈ Icc B.tIn B.τ, ∀ x : R2, B.PMrcOverR M s x =
      ∑ i ∈ Finset.range (M + 1), κf 1 i * ((B.rc s) ^ (0 + i))⁻¹ * (x 1) ^ i := by
    intro s hs x
    change Analysis.taylorTrunc M (fun y ↦ B.rc s / B.rad s y) x = _
    rw [show (fun y : R2 ↦ B.rc s / B.rad s y) = fun y ↦ B.rc s * ((B.rad s y) ^ 1)⁻¹ by
      funext y; rw [pow_one, div_eq_mul_inv]]
    rw [Layer.timeRows_rowTh_taylor_aux_tayLin,
        timeRows_PMweights_ring_s_asm_1_aux_PM_eq B hψs hψeq hψid s (hden' s hs)
        1 M x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h : B.rc s * ((B.rc s) ^ (1 + i))⁻¹ = ((B.rc s) ^ (0 + i))⁻¹ := by grind
    rw [← h]; ring
  obtain ⟨hS1, hR1⟩ := timeRows_PMweights_ring_s_asm_1_aux_PMcore B hwf hxc L hL jm hD M kTop 1
      (by norm_num) (κf 1) Kκ (by positivity) (hκb 1 (by norm_num))
  obtain ⟨hS3, hR3⟩ := timeRows_PMweights_ring_s_asm_1_aux_PMcore B hwf hxc L hL jm hD M kTop 3
      le_rfl (κf 3) Kκ (by positivity) (hκb 3 le_rfl)
  obtain ⟨hS0, hR0⟩ := timeRows_PMweights_ring_s_asm_1_aux_PMcore B hwf hxc L hL jm hD M kTop 0
      (by norm_num) (κf 1) Kκ (by positivity) (hκb 1 (by norm_num))
  refine ⟨⟨hS1.congr fun z hz ↦ hE1 z.1 hz.1 z.2, hS3.congr fun z hz ↦ hE3 z.1 hz.1 z.2,
    hS0.congr fun z hz ↦ hEr z.1 hz.1 z.2⟩, fun s hs ↦ ?_, fun a ha t ht w hw y hy ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [hEr s hs 0, Finset.sum_eq_single 0]
    · simp [hκf]
    · intro i _ hi0
      have : ((0 : R2) 1) ^ i = 0 := by
        rw [show ((0 : R2) 1) = (0 : ℝ) from rfl]; exact zero_pow hi0
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos M)) h
  · have e : (fun x ↦ iteratedDerivWithin a (fun s ↦ B.PMinvR M s x) (Icc B.tIn B.τ) t) =
        fun x ↦ iteratedDerivWithin a (fun s ↦ ∑ i ∈ Finset.range (M + 1),
          κf 1 i * ((B.rc s) ^ (1 + i))⁻¹ * (x 1) ^ i)
          (Icc B.tIn B.τ) t := by
      funext x; exact iteratedDerivWithin_congr (fun s hs ↦ hE1 s hs x) ht
    rw [e]; exact hR1 a ha t ht w hw y hy
  · have e : (fun x ↦ iteratedDerivWithin a (fun s ↦ B.PMinvR3 M s x) (Icc B.tIn B.τ) t) =
        fun x ↦ iteratedDerivWithin a (fun s ↦ ∑ i ∈ Finset.range (M + 1),
          κf 3 i * ((B.rc s) ^ (3 + i))⁻¹ * (x 1) ^ i)
          (Icc B.tIn B.τ) t := by
      funext x; exact iteratedDerivWithin_congr (fun s hs ↦ hE3 s hs x) ht
    rw [e]; exact hR3 a ha t ht w hw y hy
  · have e : (fun x ↦ iteratedDerivWithin a (fun s ↦ B.PMrcOverR M s x) (Icc B.tIn B.τ) t) =
        fun x ↦ iteratedDerivWithin a (fun s ↦ ∑ i ∈ Finset.range (M + 1),
          κf 1 i * ((B.rc s) ^ (0 + i))⁻¹ * (x 1) ^ i)
          (Icc B.tIn B.τ) t := by
      funext x; exact iteratedDerivWithin_congr (fun s hs ↦ hEr s hs x) ht
    rw [e]; exact hR0 a ha t ht w hw y hy

/-- The time version of the envelope bound of Lemma 4.7 for piece `i` at time `t`, in order `j'` in
time and `k` in space: the `j'`-th time derivative of each swirl coefficient is at most
`Cp (j' + k) (log N) ^ Cp (j' + k) L ^ j' envScale_i(t) N ^ (2β(k + j'))` in `C^k`, and that of each
vorticity coefficient of harmonic `l` at most `ν l` times that. -/
@[expose] def EnvTimeBoundAtR (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B)
    (Z : ℕ → Layer.Pres2) (Cp : ℕ → ℝ) (L : ℝ) (i j' k : ℕ) (t : ℝ) : Prop :=
  ∀ (l : ℕ) (q : Fin 2),
    Analysis.cnorm k (fun x ↦
      iteratedDerivWithin j' (fun s ↦ (Z i).th.g l q s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * L ^ j' * envScale p R i t *
        Layer.lamPow p (k + j')) ∧
    Analysis.cnorm k (fun x ↦
      iteratedDerivWithin j' (fun s ↦ (Z i).om.g l q s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (B.nu κ p.N * l *
        (Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * L ^ j' * envScale p R i t *
          Layer.lamPow p (k + j')))

/-- The time version of the source bound for the sources `H i` of piece `i` at time `t`, in order
`j'` in time and `k` in space: the `j'`-th time derivative of each swirl coefficient is at most
`Cp (j' + k) (log N) ^ Cp (j' + k) L ^ j' σ envScale_i(t) N ^ (2β(k + j')) N ^ (-3β/2)` in `C^k`,
and that of each vorticity coefficient of harmonic `l` at most `ν l` times that. -/
@[expose] def SrcTimeBoundAtR (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B)
    (H : ℕ → Layer.Pres2) (Cp : ℕ → ℝ) (L : ℝ) (i j' k : ℕ) (t : ℝ) : Prop :=
  ∀ (l : ℕ) (q : Fin 2),
    Analysis.cnorm k (fun x ↦
      iteratedDerivWithin j' (fun s ↦ (H i).th.g l q s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * L ^ j' * B.sigma κ *
        envScale p R i t *
        Layer.lamPow p (k + j') * p.N ^ (-(3 * p.β / 2))) ∧
    Analysis.cnorm k (fun x ↦
      iteratedDerivWithin j' (fun s ↦ (H i).om.g l q s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (B.nu κ p.N * l *
        (Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * L ^ j' * B.sigma κ *
        envScale p R i t * Layer.lamPow p (k + j') * p.N ^ (-(3 * p.β / 2))))

/-- Envelope time bounds for all pieces `1 ≤ i' ≤ i`, time orders up to `n`, space orders up to
`ktop` and all times of the stage. -/
@[expose] def EnvTimeBoundUpToR (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B)
    (Z : ℕ → Layer.Pres2) (Cp : ℕ → ℝ) (L : ℝ) (i n ktop : ℕ) : Prop :=
  ∀ i', 1 ≤ i' → i' ≤ i → ∀ n' ≤ n, ∀ k' ≤ ktop, ∀ t ∈ Icc B.tIn B.τ,
    EnvTimeBoundAtR p R Z Cp L i' n' k' t

/-- The right side of a vorticity time row:
`ν l' C (log N) ^ C σ Ltot ^ n envScale_j(t) N ^ (2β(m + n)) N ^ a`. -/
@[expose] def trowRhsOm (p : Layer.LayerParams) (κ : ℝ) (B : NodeBackground g)
    (R : NodeRecipeKin κ p.M B) (C Ltot : ℝ)
    (j n m : ℕ) (t : ℝ) (l' : ℕ) (a : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (B.nu κ p.N * l' *
    (C * Real.log p.N ^ C * B.sigma κ * Ltot ^ n * envScale p R j t *
      Layer.lamPow p (m + n) * p.N ^ a))

/-- Vorticity time row `r` holds: for every mode the row source is jointly smooth and the `n`-th
time derivative of it has `C^m` norm at most `trowRhsOm` at every time of the stage. -/
@[expose] def TimeRowHoldsOmega (srcΩ : RowOmega → Analysis.Pres) (p : Layer.LayerParams) (κ : ℝ)
    (B : NodeBackground g)
    (R : NodeRecipeKin κ p.M B) (C Ltot : ℝ) (j n m : ℕ) (r : RowOmega) (a : ℝ) : Prop :=
  ∀ (l' : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) ((srcΩ r).g l' q) ∧
    ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm m (fun x ↦
        iteratedDerivWithin n (fun s ↦ (srcΩ r).g l' q s x) (Icc B.tIn B.τ) t) ≤
        trowRhsOm p κ B R C Ltot j n m t l' a

/-- Under the recipe hypotheses the seed support stays in one closed ball of radius `ρ' < γ* ℓ` for
the whole stage. -/
theorem seedSupp_closedBall_ring (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hRH : RecipeHyp p R K Nprev Cg) :
    ∃ ρ' : ℝ, ρ' < p.gammaStar * p.ell ∧ ∀ t ∈ Icc B.tIn B.τ, seedSupp Pr p R t ⊆
      Metric.closedBall (0 : R2) ρ' := by
  have hwf := hRH.wf
  have hDc := NodeBackground.WellFormed.continuousOn_D hwf
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hell : 0 < p.ell := by
    unfold Layer.LayerParams.ell Layer.LayerParams.N
    exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hγ : 0 < p.gammaStar := by
    have h1 := hRH.deform B.tIn htIn B.tIn htIn
    rw [R.flow.init B.tIn htIn, ContinuousLinearMap.norm_id] at h1
    linarith
  obtain ⟨r', hr'1, hr'⟩ :=
    exists_lt_subset_ball (isClosed_tsupport Pr.f) Pr.hf.smooth.support_subset
  refine ⟨p.gammaStar * (p.ell * r'), by nlinarith [mul_pos hγ hell], fun t ht x hx ↦ ?_⟩
  have hy : R.Phi B.tIn t x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) := hx
  have hy' : p.ell⁻¹ • R.Phi B.tIn t x ∈ tsupport Pr.f := by
    have hsub : tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) ⊆
        (fun y : R2 ↦ p.ell⁻¹ • y) ⁻¹' tsupport Pr.f :=
      closure_minimal (fun y hy ↦ subset_closure (by simpa using hy))
        ((isClosed_tsupport _).preimage (continuous_const_smul _))
    exact hsub hy
  have hlt : ‖R.Phi B.tIn t x‖ < p.ell * r' := by
    have h1 := hr' hy'
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hell] at h1
    rwa [inv_mul_lt_iff₀ hell] at h1
  have hinv : R.Phi t B.tIn (R.Phi B.tIn t x) = x := by
    have h := Layer.linPropagator_inv (fun t ↦ B.D t) B.tIn B.τ hDc R.Phi R.flow B.tIn htIn t ht
    simpa using DFunLike.congr_fun h x
  rw [Metric.mem_closedBall, dist_zero_right, ← hinv]
  calc ‖R.Phi t B.tIn (R.Phi B.tIn t x)‖ ≤ ‖R.Phi t B.tIn‖ * ‖R.Phi B.tIn t x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ p.gammaStar * ‖R.Phi B.tIn t x‖ :=
        mul_le_mul_of_nonneg_right (hRH.deform B.tIn htIn t ht) (norm_nonneg _)
    _ ≤ p.gammaStar * (p.ell * r') := mul_le_mul_of_nonneg_left hlt.le hγ.le

/-- Envelope rows from envelope time bounds. Above a threshold, for a piece `i ≥ 1` of any profile
family with jointly smooth envelopes supported in a closed ball of radius `ρ' < γ* ℓ`, envelope time
bounds for orders `n ≤ jtop` and `k ≤ imax` give envelope time rows on the ball of radius `γ* ℓ`
with the summed constant `∑_{k ≤ imax} Cp (n + k)`, scale `N ^ (2β)` and frequency `N l`. -/
theorem envTimeRows_of_envTimeBound_ring (g : RingGeom) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (Z : ℕ → Layer.Pres2) (Cp : ℕ → ℝ) (Lr : ℝ) (i jtop imax : ℕ), 1 ≤ i →
      (∀ n, 0 ≤ Cp n) → 0 ≤ Lr →
      (∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) ((Z i).th.g l q) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ) ((Z i).om.g l q)) →
      ∀ (ρ' : ℝ), ρ' < p.gammaStar * p.ell →
      (∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn B.τ,
        tsupport ((Z i).th.g l q t) ⊆ Metric.closedBall 0 ρ' ∧
          tsupport ((Z i).om.g l q t) ⊆ Metric.closedBall 0 ρ') →
      (∀ n ≤ jtop, ∀ k ≤ imax, ∀ t ∈ Icc B.tIn B.τ, EnvTimeBoundAtR p R Z Cp Lr i n k t) →
      ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        Layer.EnvTimeRows (Icc B.tIn B.τ) ((Z i).th.g l q) (p.gammaStar * p.ell)
          (fun n t ↦ (∑ k ∈ Finset.range (imax + 1), Cp (n + k)) *
            Real.log p.N ^ (∑ k ∈ Finset.range (imax + 1), Cp (n + k)) * Lr ^ n *
              envScale p R i t * Layer.lamPow p n)
          (p.N ^ (2 * p.β)) (p.N * l) jtop imax ∧
        Layer.EnvTimeRows (Icc B.tIn B.τ) ((Z i).om.g l q) (p.gammaStar * p.ell)
          (fun n t ↦ B.nu κ p.N * l * ((∑ k ∈ Finset.range (imax + 1), Cp (n + k)) *
            Real.log p.N ^ (∑ k ∈ Finset.range (imax + 1), Cp (n + k)) * Lr ^ n * envScale p R i t *
              Layer.lamPow p n))
          (p.N ^ (2 * p.β)) (p.N * l) jtop imax := by
  refine ⟨0, ?_⟩
  intro p _ _ κ B R K Nprev hH hA Z Cp Lr i jtop imax _ hCp hLr hsm ρ' hρ' hsuppZ hB l hl q
  have hab : B.tIn < B.τ := hH.wf.tIn_lt
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hab.le
  have hNpos : 0 < p.N := p.N_pos
  have hγ1 : 1 ≤ p.gammaStar := by
    have h1 := hH.deform B.tIn htIn B.tIn htIn
    rwa [R.flow.init B.tIn htIn, ContinuousLinearMap.norm_id] at h1
  have hν : 0 ≤ B.nu κ p.N := mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have henv : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i t := fun t ht ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le)
        (Real.rpow_pos_of_pos hNpos _).le
  exact Layer.envTimeRows_of_timeBound hab p hH.gauge.N_ge hγ1 hν henv (hsm l q).1 (hsm l q).2
    (fun _ ↦ Metric.closedBall 0 ρ') (fun _ _ ↦ Metric.isClosed_closedBall)
    (fun _ _ ↦ Metric.closedBall_subset_ball hρ') (fun _ _ _ hx ↦
      Filter.Eventually.of_forall fun _ ↦ hx)
    (fun s hs ↦ (hsuppZ l q s hs).1) (fun s hs ↦ (hsuppZ l q s hs).2) hCp hLr jtop imax hl
    (fun n hn k hk t ht ↦ hB n hn k hk t ht l q)

/-- A function jointly smooth on `[a, b] × V` for an open `V` around the origin agrees, on some ball
around the origin inside `V`, with a function jointly smooth on `[a, b] × ℝ²`. -/
theorem trow_O7_aux_d_ext {a b : ℝ} {V : Set R2} (hV : IsOpen V) (h0 : (0 : R2) ∈ V)
    (H : ℝ → R2 → ℝ)
    (hH : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H z.1 z.2) (Icc a b ×ˢ V)) :
    ∃ (Ht : ℝ → R2 → ℝ) (ρ : ℝ), 0 < ρ ∧ Metric.ball (0 : R2) ρ ⊆ V ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ht z.1 z.2) (Icc a b ×ˢ univ) ∧
      ∀ s, ∀ y ∈ Metric.ball (0 : R2) ρ, Ht s y = H s y := by
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 h0
  set ρ : ℝ := ε / 3 with hρ
  have hρ0 : 0 < ρ := by positivity
  let χ : ContDiffBump (0 : R2) := ⟨ρ, 2 * ρ, hρ0, by linarith⟩
  have hχs : ContDiff ℝ ∞ (χ : R2 → ℝ) := χ.contDiff
  refine ⟨fun s y ↦ χ y * H s y, ρ, hρ0, (Metric.ball_subset_ball (by linarith)).trans hεV, ?_, ?_⟩
  · rintro ⟨t, y⟩ hz
    by_cases hy : y ∈ Metric.ball (0 : R2) ε
    · have hzV : ((t, y) : ℝ × R2) ∈ Icc a b ×ˢ V := ⟨hz.1, hεV hy⟩
      have h1 : ContDiffWithinAt ℝ ∞ (fun z : ℝ × R2 ↦ H z.1 z.2) (Icc a b ×ˢ univ) (t, y) := by
        refine (hH (t, y) hzV).mono_of_mem_nhdsWithin ?_
        have hVn : V ∈ 𝓝 y := hV.mem_nhds (hεV hy)
        rw [nhdsWithin_prod_eq]
        exact Filter.prod_mem_prod self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hVn)
      exact ((hχs.comp contDiff_snd).contDiffWithinAt).mul h1
    · have hdist : 2 * ρ < dist y 0 := by
        have : ¬ dist y 0 < ε := hy
        push Not at this; rw [hρ]; linarith
      have hnb : ∀ᶠ w in 𝓝 ((t, y) : ℝ × R2), (fun w : ℝ × R2 ↦ χ w.2 * H w.1 w.2) w = 0 := by
        have hopen : IsOpen {w : ℝ × R2 | 2 * ρ < dist w.2 0} :=
          isOpen_lt continuous_const (continuous_snd.dist continuous_const)
        filter_upwards [hopen.mem_nhds hdist] with w hw
        have : χ w.2 = 0 := χ.zero_of_le_dist (le_of_lt hw)
        simp [this]
      exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hnb.filter_mono nhdsWithin_le_nhds) (by
          have : χ y = 0 := χ.zero_of_le_dist hdist.le
          simp [this])
  · intro s y hy
    have : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [this]

/-- Node time rows from `C^k` bounds on the ball of radius `2`: if `h` is jointly smooth on
`[a, b] × V` and its `i`-th time derivatives have `C^k` norms at most `B i k` there, then `h` has
node time rows `B j m`. -/
theorem trow_O7_aux_d_bgRowsV {a b : ℝ} (hab : a < b) {V : Set R2} (hV : IsOpen V)
    (h0 : (0 : R2) ∈ V)
    {h : ℝ → R2 → ℝ} (hh : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ h z.1 z.2) (Icc a b ×ˢ V)) {jm mt : ℕ}
    {B : ℕ → ℕ → ℝ}
    (hB0 : ∀ j k, 0 ≤ B j k)
    (hb : ∀ i ≤ jm, ∀ t ∈ Icc a b, ∀ k ≤ mt,
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun x ↦
        iteratedDerivWithin i (fun s ↦ h s x) (Icc a b) t) ≤
        ENNReal.ofReal (B i k)) :
    Layer.NodeTimeRows (Icc a b) h jm mt (fun j m _ ↦ B j m) := by
  obtain ⟨Ht, ρ, hρ, hball, hHt, heq⟩ := trow_O7_aux_d_ext hV h0 h hh
  refine ⟨⟨ρ, hρ, hh.mono (Set.prod_mono le_rfl hball)⟩, fun w hw j' hj' t ht ↦ ?_⟩
  have h1 : (fun s ↦ iteratedPartialDeriv w (h s) 0) = fun s ↦ iteratedPartialDeriv w (Ht s) 0 := by
    funext s
    exact (BoussinesqBlowup.Evolution.iterPartial_congr Metric.isOpen_ball
        (fun y hy ↦ (heq s y hy).symm) w
      (Metric.mem_ball_self hρ))
  rw [h1, BoussinesqBlowup.Layer.timeRows_Xt_aux_comm hab w _ hHt j' t ht 0]
  have h2 : EqOn (fun y ↦ iteratedDerivWithin j' (fun s ↦ Ht s y) (Icc a b) t)
      (fun y ↦ iteratedDerivWithin j' (fun s ↦ h s y) (Icc a b) t) (Metric.ball 0 ρ) := by
    intro y hy
    change iteratedDerivWithin j' (fun s ↦ Ht s y) (Icc a b) t =
        iteratedDerivWithin j' (fun s ↦ h s y) (Icc a b) t
    have : (fun s ↦ Ht s y) = fun s ↦ h s y := funext fun s ↦ heq s y hy
    rw [this]
  rw [BoussinesqBlowup.Evolution.iterPartial_congr Metric.isOpen_ball h2 w
      (Metric.mem_ball_self hρ)]
  exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (hB0 _ _)
      (hb j' hj' t ht w.length hw) w le_rfl 0
    (Metric.mem_ball_self (by norm_num))

/-- At an admissible node, the ball of radius `r₀ / 2` around the origin lies in the half plane of
offsets from the node. -/
theorem trow_O7_aux_d_ballHalf {g : RingGeom} {xc : R2} (hxc : g.NodeOK xc) :
    Metric.ball (0 : R2) (g.r₀ / 2) ⊆ halfPlaneN g xc := by
  intro y hy
  have hr0 := g.r₀_pos
  have h1 : |xc 1| ≤ ‖xc‖ := by have := PiLp.norm_apply_le xc 1; simpa using this
  have h2 : ‖xc‖ ≤ g.R₀ / 2 := hxc
  have h3 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; simpa using this
  have h4 : ‖y‖ < g.r₀ / 2 := by simpa using hy
  have := g.R₀_le; have := (abs_le.mp h1).1; have := (abs_le.mp h3).1
  change 0 < g.radN xc y
  simp only [RingGeom.radN]
  change 0 < Ring3D.rr g.r₀ (xc + y)
  simp [Ring3D.rr]
  linarith

end Layer
end Ring
end EulerBlowup
