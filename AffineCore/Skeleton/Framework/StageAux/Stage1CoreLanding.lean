/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Framework.ODE.HittingWindow
import BoussinesqBlowup.Kit.ODE
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
import Mathlib.Topology.Sheaves.Init

/-!
# The core of Lemma 4.11 for the first stage

On the kick clock `y ∈ [0, 1]` the normalised slope of the first stage obeys
`f' = -(p / Λ) η₂ - f^2 / Λ` with kick parameter `p` and bump `η₂` of mass `1`. The solution
decreases, satisfies `Λ (f 0 - f 1) = p + ∫ f^2` (`integral_identity`) and depends monotonically and
Lipschitz continuously on `p` (`le_of_param_le`, `final_sub_ge`, `final_sub_le`). With no kick it is
`v₁ / (1 + v₁ y / Λ)` (`explicit_traj`). `firstKickChoice_core` uses these to find, for the
landing condition `f 1 = 0`, a unique kick `μ ∈ [Λ v₁ - v₁^2, Λ v₁]`, with the slope in `[0, v₁]`.
-/

public section

noncomputable section

open Set MeasureTheory

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1CoreLanding

/-- The right side `-(p/Λ) η₂ - f^2 / Λ` is continuous on `[0, 1]`. -/
private theorem rhs_continuousOn {η₂ f : ℝ → ℝ} {Λ p : ℝ} (hη : ContinuousOn η₂ (Icc 0 1))
    (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (fun y ↦ -(p / Λ * η₂ y) - f y ^ 2 / Λ) (Icc 0 1) :=
  (continuousOn_const.mul hη).neg.sub ((hf.pow 2).div_const Λ)

/-- For `p ≥ 0` and `η₂ ≥ 0`, solutions are nonincreasing. -/
private theorem antitoneOn_traj {η₂ f : ℝ → ℝ} {Λ p : ℝ} (hΛ : 0 < Λ) (hp : 0 ≤ p)
    (hηnn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ η₂ y) (hf : ContinuousOn f (Icc 0 1))
    (hfd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (-(p / Λ * η₂ y) - f y ^ 2 / Λ) y) :
    AntitoneOn f (Icc 0 1) :=
  BoussinesqBlowup.ReducedSystem.antitoneOn_of_hasDerivAt_nonpos hf hfd fun y hy ↦ by
    have h1 : 0 ≤ p / Λ * η₂ y := mul_nonneg (div_nonneg hp hΛ.le) (hηnn y (Ioo_subset_Icc_self hy))
    have h2 : 0 ≤ f y ^ 2 / Λ := div_nonneg (sq_nonneg _) hΛ.le
    linarith

/-- For a bump of mass `1`, `Λ (f 0 - f 1) = p + ∫_0^1 f^2`. -/
private theorem integral_identity {η₂ f : ℝ → ℝ} {Λ p : ℝ} (hΛ : 0 < Λ)
    (hη : ContinuousOn η₂ (Icc 0 1)) (hη1 : (∫ y in (0 : ℝ)..1, η₂ y) = 1)
    (hf : ContinuousOn f (Icc 0 1))
    (hfd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (-(p / Λ * η₂ y) - f y ^ 2 / Λ) y) :
    Λ * (f 0 - f 1) = p + ∫ y in (0 : ℝ)..1, f y ^ 2 := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hi1 : IntervalIntegrable (fun y ↦ -(p / Λ * η₂ y)) volume 0 1 :=
    (continuousOn_const.mul hη).neg.intervalIntegrable_of_Icc h01
  have hi2 : IntervalIntegrable (fun y ↦ f y ^ 2 / Λ) volume 0 1 :=
    ((hf.pow 2).div_const Λ).intervalIntegrable_of_Icc h01
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h01 hf hfd
    ((rhs_continuousOn hη hf).intervalIntegrable_of_Icc h01)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div, hη1, mul_one] at hftc
  have h2 : Λ * (-(p / Λ) - (∫ y in (0 : ℝ)..1, f y ^ 2) / Λ) =
      -p - ∫ y in (0 : ℝ)..1, f y ^ 2 := by grind
  have h3 := congrArg (fun z ↦ Λ * z) hftc
  rw [h2] at h3
  linarith

/-- `f 1 ≤ f 0 - p / Λ`. -/
private theorem final_le {η₂ f : ℝ → ℝ} {Λ p : ℝ} (hΛ : 0 < Λ)
    (hη : ContinuousOn η₂ (Icc 0 1)) (hη1 : (∫ y in (0 : ℝ)..1, η₂ y) = 1)
    (hf : ContinuousOn f (Icc 0 1))
    (hfd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (-(p / Λ * η₂ y) - f y ^ 2 / Λ) y) :
    f 1 ≤ f 0 - p / Λ := by
  have hid := integral_identity hΛ hη hη1 hf hfd
  have hI : 0 ≤ ∫ y in (0 : ℝ)..1, f y ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ sq_nonneg _
  have : p / Λ ≤ f 0 - f 1 := by
    rw [div_le_iff₀ hΛ]
    linarith
  linarith

/-- Product rule for `D (s) e^{c s}`. -/
private theorem hasDerivAt_mul_exp {D : ℝ → ℝ} {D' c y : ℝ} (h : HasDerivAt D D' y) :
    HasDerivAt (fun s ↦ D s * Real.exp (c * s)) ((D' + c * D y) * Real.exp (c * y)) y := by
  have he : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * y) * (c * 1)) y :=
    ((hasDerivAt_id' y).const_mul c).exp
  exact (h.mul he).congr_deriv (by ring)

/-- Comparison in the kick parameter: from the same start, a larger kick `q ≥ p` gives a smaller
solution. -/
private theorem le_of_param_le {η₂ f g : ℝ → ℝ} {Λ p q B : ℝ} (hΛ : 0 < Λ) (hpq : p ≤ q)
    (hηnn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ η₂ y)
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (h0 : f 0 = g 0)
    (hfd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (-(p / Λ * η₂ y) - f y ^ 2 / Λ) y)
    (hgd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt g (-(q / Λ * η₂ y) - g y ^ 2 / Λ) y)
    (hfB : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ B) :
    ∀ y ∈ Icc (0 : ℝ) 1, g y ≤ f y := by
  set K : ℝ := (B + B) / Λ
  have hFc : ContinuousOn (fun y ↦ (g y - f y) * Real.exp (-K * y)) (Icc 0 1) :=
    (hg.sub hf).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have key := BoussinesqBlowup.Kit.scalar_comparison_barrier_aux
    (P := fun y ↦ (g y - f y) * Real.exp (-K * y))
    (P' := fun y ↦ ((-(q / Λ * η₂ y) - g y ^ 2 / Λ - (-(p / Λ * η₂ y) - f y ^ 2 / Λ)) +
      -K * (g y - f y)) * Real.exp (-K * y))
    zero_lt_one hFc (by simp [h0]) ?_
  · intro y hy
    have h1 := key y hy
    have hexp : 0 < Real.exp (-K * y) := Real.exp_pos _
    have : g y - f y ≤ 0 := by nlinarith
    linarith
  · intro y hy hpos _
    refine ⟨hasDerivAt_mul_exp ((hgd y hy).sub (hfd y hy)), ?_⟩
    have hexp : 0 < Real.exp (-K * y) := Real.exp_pos _
    have hD : 0 < g y - f y := by nlinarith
    have hyI : y ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hy
    have hfy := abs_le.mp (hfB y hyI)
    have hη := hηnn y hyI
    have hrw : (-(q / Λ * η₂ y) - g y ^ 2 / Λ - (-(p / Λ * η₂ y) - f y ^ 2 / Λ)) +
        -K * (g y - f y) =
        -((q - p) * η₂ y / Λ) - (g y - f y) * (g y + f y + (B + B)) / Λ := by ring
    rw [hrw]
    have ha : 0 ≤ (q - p) * η₂ y / Λ := div_nonneg (mul_nonneg (by linarith) hη) hΛ.le
    have hb : 0 ≤ (g y - f y) * (g y + f y + (B + B)) / Λ :=
      div_nonneg (mul_nonneg hD.le (by linarith)) hΛ.le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hexp.le

/-- Lower Lipschitz bound in the kick: `g 1 - f 1 ≥ -(q - p) e^{2B/Λ} / Λ`. -/
private theorem final_sub_ge {η₂ f g : ℝ → ℝ} {Λ p q B : ℝ} (hΛ : 0 < Λ) (hpq : p ≤ q)
    (hη : ContinuousOn η₂ (Icc 0 1)) (hηnn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ η₂ y)
    (hη1 : (∫ y in (0 : ℝ)..1, η₂ y) = 1)
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (h0 : f 0 = g 0)
    (hfd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (-(p / Λ * η₂ y) - f y ^ 2 / Λ) y)
    (hgd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt g (-(q / Λ * η₂ y) - g y ^ 2 / Λ) y)
    (hfB : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ B) (hgB : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ B) :
    -((q - p) * Real.exp ((B + B) / Λ) / Λ) ≤ g 1 - f 1 := by
  set K : ℝ := (B + B) / Λ with hK
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hB : 0 ≤ B := (abs_nonneg _).trans (hfB 0 ⟨le_rfl, h01⟩)
  have hK0 : 0 ≤ K := div_nonneg (by linarith) hΛ.le
  have hD := le_of_param_le hΛ hpq hηnn hf hg h0 hfd hgd hfB
  have hec : Continuous fun y : ℝ ↦ Real.exp (-K * y) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hFc : ContinuousOn (fun y ↦ (g y - f y) * Real.exp (-K * y)) (Icc 0 1) :=
    (hg.sub hf).mul hec.continuousOn
  have hF'c : ContinuousOn (fun y ↦ ((-(q / Λ * η₂ y) - g y ^ 2 / Λ -
      (-(p / Λ * η₂ y) - f y ^ 2 / Λ)) + -K * (g y - f y)) * Real.exp (-K * y)) (Icc 0 1) :=
    (((rhs_continuousOn hη hg).sub (rhs_continuousOn hη hf)).add
      (continuousOn_const.mul (hg.sub hf))).mul hec.continuousOn
  have hFd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y ↦ (g y - f y) * Real.exp (-K * y))
      (((-(q / Λ * η₂ y) - g y ^ 2 / Λ - (-(p / Λ * η₂ y) - f y ^ 2 / Λ)) + -K * (g y - f y)) *
        Real.exp (-K * y)) y :=
    fun y hy ↦ hasDerivAt_mul_exp ((hgd y hy).sub (hfd y hy))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h01 hFc hFd
    (hF'c.intervalIntegrable_of_Icc h01)
  have hlc : ContinuousOn (fun y ↦ -((q - p) / Λ * η₂ y)) (Icc 0 1) :=
    (continuousOn_const.mul hη).neg
  have hmono : (∫ y in (0 : ℝ)..1, -((q - p) / Λ * η₂ y)) ≤
      ∫ y in (0 : ℝ)..1, ((-(q / Λ * η₂ y) - g y ^ 2 / Λ - (-(p / Λ * η₂ y) - f y ^ 2 / Λ)) +
        -K * (g y - f y)) * Real.exp (-K * y) := by
    apply intervalIntegral.integral_mono_on h01 (hlc.intervalIntegrable_of_Icc h01)
      (hF'c.intervalIntegrable_of_Icc h01)
    intro y hy
    have hfy := abs_le.mp (hfB y hy)
    have hgy := abs_le.mp (hgB y hy)
    have hη := hηnn y hy
    have hDy : g y - f y ≤ 0 := by linarith [hD y hy]
    have hrw : (-(q / Λ * η₂ y) - g y ^ 2 / Λ - (-(p / Λ * η₂ y) - f y ^ 2 / Λ)) +
        -K * (g y - f y) =
        -((q - p) / Λ * η₂ y) + -((g y - f y) * (g y + f y + (B + B)) / Λ) := by ring
    rw [hrw]
    have ha : 0 ≤ (q - p) / Λ * η₂ y := mul_nonneg (div_nonneg (by linarith) hΛ.le) hη
    have hb : 0 ≤ -((g y - f y) * (g y + f y + (B + B)) / Λ) := by
      rw [neg_nonneg]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hDy (by linarith)) hΛ.le
    have he1 : Real.exp (-K * y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hy.1]
    have he0 : 0 < Real.exp (-K * y) := Real.exp_pos _
    nlinarith
  rw [hftc, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hη1] at hmono
  simp only [mul_zero, Real.exp_zero, mul_one, h0, sub_self, sub_zero] at hmono
  have heK : Real.exp (-K) * Real.exp K = 1 := by cas
  have hpos : 0 < Real.exp K := Real.exp_pos K
  have h2 : -((q - p) / Λ) * Real.exp K ≤ (g 1 - f 1) * Real.exp (-K) * Real.exp K :=
    mul_le_mul_of_nonneg_right hmono hpos.le
  rw [mul_assoc, heK, mul_one] at h2
  have h3 : -((q - p) * Real.exp K / Λ) = -((q - p) / Λ) * Real.exp K := by ring
  rw [h3]
  exact h2

/-- Upper Lipschitz bound in the kick: `g 1 - f 1 ≤ -(q - p) e^{-2B/Λ} / Λ`. -/
private theorem final_sub_le {η₂ f g : ℝ → ℝ} {Λ p q B : ℝ} (hΛ : 0 < Λ) (hpq : p ≤ q)
    (hη : ContinuousOn η₂ (Icc 0 1)) (hηnn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ η₂ y)
    (hη1 : (∫ y in (0 : ℝ)..1, η₂ y) = 1)
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (h0 : f 0 = g 0)
    (hfd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (-(p / Λ * η₂ y) - f y ^ 2 / Λ) y)
    (hgd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt g (-(q / Λ * η₂ y) - g y ^ 2 / Λ) y)
    (hfB : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ B) (hgB : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ B) :
    g 1 - f 1 ≤ -((q - p) * Real.exp (-((B + B) / Λ)) / Λ) := by
  set K : ℝ := (B + B) / Λ with hK
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hB : 0 ≤ B := (abs_nonneg _).trans (hfB 0 ⟨le_rfl, h01⟩)
  have hK0 : 0 ≤ K := div_nonneg (by linarith) hΛ.le
  have hD := le_of_param_le hΛ hpq hηnn hf hg h0 hfd hgd hfB
  have hec : Continuous fun y : ℝ ↦ Real.exp (K * y) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hGc : ContinuousOn (fun y ↦ (g y - f y) * Real.exp (K * y)) (Icc 0 1) :=
    (hg.sub hf).mul hec.continuousOn
  have hG'c : ContinuousOn (fun y ↦ ((-(q / Λ * η₂ y) - g y ^ 2 / Λ -
      (-(p / Λ * η₂ y) - f y ^ 2 / Λ)) + K * (g y - f y)) * Real.exp (K * y)) (Icc 0 1) :=
    (((rhs_continuousOn hη hg).sub (rhs_continuousOn hη hf)).add
      (continuousOn_const.mul (hg.sub hf))).mul hec.continuousOn
  have hGd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y ↦ (g y - f y) * Real.exp (K * y))
      (((-(q / Λ * η₂ y) - g y ^ 2 / Λ - (-(p / Λ * η₂ y) - f y ^ 2 / Λ)) + K * (g y - f y)) *
        Real.exp (K * y)) y :=
    fun y hy ↦ hasDerivAt_mul_exp ((hgd y hy).sub (hfd y hy))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h01 hGc hGd
    (hG'c.intervalIntegrable_of_Icc h01)
  have hlc : ContinuousOn (fun y ↦ -((q - p) / Λ * η₂ y)) (Icc 0 1) :=
    (continuousOn_const.mul hη).neg
  have hmono : (∫ y in (0 : ℝ)..1, ((-(q / Λ * η₂ y) - g y ^ 2 / Λ -
      (-(p / Λ * η₂ y) - f y ^ 2 / Λ)) + K * (g y - f y)) * Real.exp (K * y)) ≤
      ∫ y in (0 : ℝ)..1, -((q - p) / Λ * η₂ y) := by
    apply intervalIntegral.integral_mono_on h01 (hG'c.intervalIntegrable_of_Icc h01)
      (hlc.intervalIntegrable_of_Icc h01)
    intro y hy
    have hfy := abs_le.mp (hfB y hy)
    have hgy := abs_le.mp (hgB y hy)
    have hη := hηnn y hy
    have hDy : g y - f y ≤ 0 := by linarith [hD y hy]
    have hrw : (-(q / Λ * η₂ y) - g y ^ 2 / Λ - (-(p / Λ * η₂ y) - f y ^ 2 / Λ)) +
        K * (g y - f y) =
        -((q - p) / Λ * η₂ y) - (g y - f y) * (g y + f y - (B + B)) / Λ := by ring
    rw [hrw]
    have ha : 0 ≤ (q - p) / Λ * η₂ y := mul_nonneg (div_nonneg (by linarith) hΛ.le) hη
    have hb : 0 ≤ (g y - f y) * (g y + f y - (B + B)) / Λ :=
      div_nonneg (mul_nonneg_of_nonpos_of_nonpos hDy (by linarith)) hΛ.le
    have he1 : 1 ≤ Real.exp (K * y) := by
      rw [Real.one_le_exp_iff]
      nlinarith [hy.1]
    nlinarith
  rw [hftc, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hη1] at hmono
  simp only [mul_zero, Real.exp_zero, mul_one, h0, sub_self, sub_zero] at hmono
  have heK : Real.exp K * Real.exp (-K) = 1 := by cas
  have hpos : 0 < Real.exp (-K) := Real.exp_pos _
  have h2 : (g 1 - f 1) * Real.exp K * Real.exp (-K) ≤ -((q - p) / Λ) * Real.exp (-K) :=
    mul_le_mul_of_nonneg_right hmono hpos.le
  rw [mul_assoc, heK, mul_one] at h2
  have h3 : -((q - p) * Real.exp (-K) / Λ) = -((q - p) / Λ) * Real.exp (-K) := by ring
  rw [h3]
  exact h2

/-- A strictly larger kick gives a strictly smaller final value. -/
private theorem final_lt_of_param_lt {η₂ f g : ℝ → ℝ} {Λ p q B : ℝ} (hΛ : 0 < Λ) (hpq : p < q)
    (hη : ContinuousOn η₂ (Icc 0 1)) (hηnn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ η₂ y)
    (hη1 : (∫ y in (0 : ℝ)..1, η₂ y) = 1)
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (h0 : f 0 = g 0)
    (hfd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (-(p / Λ * η₂ y) - f y ^ 2 / Λ) y)
    (hgd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt g (-(q / Λ * η₂ y) - g y ^ 2 / Λ) y)
    (hfB : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ B) (hgB : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ B) :
    g 1 < f 1 := by
  have h := final_sub_le hΛ hpq.le hη hηnn hη1 hf hg h0 hfd hgd hfB hgB
  have hpos : 0 < (q - p) * Real.exp (-((B + B) / Λ)) / Λ :=
    div_pos (mul_pos (sub_pos.mpr hpq) (Real.exp_pos _)) hΛ
  linarith

/-- With no kick, `v₁ / (1 + v₁ y / Λ)` solves the equation from `v₁` and stays in `(0, v₁]`. -/
private theorem explicit_traj {Λ v₁ : ℝ} (hΛ : 0 < Λ) (hv₁ : 0 < v₁) (η₂ : ℝ → ℝ) :
    ContinuousOn (fun y ↦ v₁ / (1 + v₁ / Λ * y)) (Icc 0 1) ∧
    (fun y ↦ v₁ / (1 + v₁ / Λ * y)) 0 = v₁ ∧
    (∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y ↦ v₁ / (1 + v₁ / Λ * y))
        (-(0 / Λ * η₂ y) - (fun y ↦ v₁ / (1 + v₁ / Λ * y)) y ^ 2 / Λ) y) ∧
    ∀ y ∈ Icc (0 : ℝ) 1, 0 < v₁ / (1 + v₁ / Λ * y) ∧ v₁ / (1 + v₁ / Λ * y) ≤ v₁ := by
  have hc : 0 ≤ v₁ / Λ := div_nonneg hv₁.le hΛ.le
  have hden : ∀ y : ℝ, 0 ≤ y → 1 ≤ 1 + v₁ / Λ * y := fun y hy ↦
    le_add_of_nonneg_right (mul_nonneg hc hy)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun y hy ↦ (zero_lt_one.trans_le (hden y hy.1)).ne'
  · simp
  · intro y hy
    have hne : 1 + v₁ / Λ * y ≠ 0 := (zero_lt_one.trans_le (hden y hy.1.le)).ne'
    have hd : HasDerivAt (fun y ↦ 1 + v₁ / Λ * y) (v₁ / Λ * 1) y :=
      ((hasDerivAt_id' y).const_mul (v₁ / Λ)).const_add 1
    refine ((hasDerivAt_const y v₁).div hd hne).congr_deriv ?_
    field_simp
    ring
  · intro y hy
    have h1 := hden y hy.1
    exact ⟨div_pos hv₁ (zero_lt_one.trans_le h1), div_le_self hv₁.le h1⟩

/-- With no kick, the final value is `v₁ / (1 + v₁ / Λ)`. -/
private theorem final_at_zero {η₂ f : ℝ → ℝ} {Λ v₁ B : ℝ} (hΛ : 0 < Λ) (hv₁ : 0 < v₁)
    (hηnn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ η₂ y)
    (hf : ContinuousOn f (Icc 0 1)) (hf0 : f 0 = v₁)
    (hfd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (-(0 / Λ * η₂ y) - f y ^ 2 / Λ) y)
    (hfB : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ B) :
    f 1 = v₁ / (1 + v₁ / Λ) := by
  obtain ⟨hwc, hw0, hwd, hwb⟩ := explicit_traj hΛ hv₁ η₂
  have hB : v₁ ≤ B := by grind
  have hwB : ∀ y ∈ Icc (0 : ℝ) 1, |v₁ / (1 + v₁ / Λ * y)| ≤ B := fun y hy ↦ by grind
  have h0 : f 0 = (fun y ↦ v₁ / (1 + v₁ / Λ * y)) 0 := by rw [hw0, hf0]
  have h1 := le_of_param_le hΛ le_rfl hηnn hf hwc h0 hfd hwd hfB 1 ⟨zero_le_one, le_rfl⟩
  have h2 := le_of_param_le hΛ le_rfl hηnn hwc hf h0.symm hwd hfd hwB 1 ⟨zero_le_one, le_rfl⟩
  have h3 : f 1 = v₁ / (1 + v₁ / Λ * 1) := le_antisymm h2 h1
  rw [h3, mul_one]

/-- The core of Lemma 4.11 for the first stage. For the family of solutions `v μ` with kick
`μ ∈ [0, μmax]`, the final value `v μ 1` is continuous and strictly decreasing in `μ`, equals
`v₁ / (1 + v₁ / Λ) > 0` at `μ = 0`, is at most `v₁ - μ / Λ`, and has a root in `(0, μmax)` when
`Λ v₁ < μmax`. At any root the slope stays in `[0, v₁]`, `μ = Λ v₁ - ∫ v^2` lies in
`[Λ v₁ - v₁^2, Λ v₁]` and `∫ v ∈ [0, v₁]`. -/
theorem firstKickChoice_core :
  ∀ (Λ μmax v₁ B : ℝ) (η₂ : ℝ → ℝ) (v : ℝ → ℝ → ℝ),
    0 < Λ → 0 ≤ μmax → 0 < v₁ →
    ContinuousOn η₂ (Icc 0 1) → (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ η₂ y) →
    (∫ y in (0 : ℝ)..1, η₂ y) = 1 →
    (∀ μ ∈ Icc 0 μmax,
      ContinuousOn (v μ) (Icc 0 1) ∧ v μ 0 = v₁ ∧
        (∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (v μ) (-(μ / Λ * η₂ y) - v μ y ^ 2 / Λ) y) ∧
        ∀ y ∈ Icc (0 : ℝ) 1, |v μ y| ≤ B) →
    ContinuousOn (fun μ ↦ v μ 1) (Icc 0 μmax) ∧
      StrictAntiOn (fun μ ↦ v μ 1) (Icc 0 μmax) ∧
      v 0 1 = v₁ / (1 + v₁ / Λ) ∧ 0 < v 0 1 ∧
      (∀ μ ∈ Icc 0 μmax, v μ 1 ≤ v₁ - μ / Λ) ∧
      (Λ * v₁ < μmax → v μmax 1 < 0 ∧ ∃ μ ∈ Ioo 0 μmax, v μ 1 = 0) ∧
      (∀ μ ∈ Icc 0 μmax, AntitoneOn (v μ) (Icc 0 1)) ∧
      (∀ μ ∈ Icc 0 μmax, v μ 1 = 0 →
        (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ v μ y ∧ v μ y ≤ v₁) ∧
          μ = Λ * v₁ - (∫ y in (0 : ℝ)..1, v μ y ^ 2) ∧
          Λ * v₁ - v₁ ^ 2 ≤ μ ∧ μ ≤ Λ * v₁ ∧
          0 ≤ (∫ y in (0 : ℝ)..1, v μ y) ∧ (∫ y in (0 : ℝ)..1, v μ y) ≤ v₁) := by
  intro Λ μmax v₁ B η₂ v hΛ hμmax hv₁ hη hηnn hη1 hfam
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have h0mem : (0 : ℝ) ∈ Icc 0 μmax := ⟨le_rfl, hμmax⟩
  have hanti : ∀ μ ∈ Icc 0 μmax, AntitoneOn (v μ) (Icc 0 1) := fun μ hμ ↦
    antitoneOn_traj hΛ hμ.1 hηnn (hfam μ hμ).1 (hfam μ hμ).2.2.1
  have hfin : ∀ μ ∈ Icc 0 μmax, v μ 1 ≤ v₁ - μ / Λ := fun μ hμ ↦ by
    have := final_le hΛ hη hη1 (hfam μ hμ).1 (hfam μ hμ).2.2.1
    rwa [(hfam μ hμ).2.1] at this
  have hstart : ∀ μ ∈ Icc 0 μmax, ∀ μ' ∈ Icc 0 μmax, v μ 0 = v μ' 0 := fun μ hμ μ' hμ' ↦ by grind
  have hmono : ∀ μ ∈ Icc 0 μmax, ∀ μ' ∈ Icc 0 μmax, μ ≤ μ' → v μ' 1 ≤ v μ 1 :=
    fun μ hμ μ' hμ' hle ↦
    le_of_param_le hΛ hle hηnn (hfam μ hμ).1 (hfam μ' hμ').1 (hstart μ hμ μ' hμ')
      (hfam μ hμ).2.2.1 (hfam μ' hμ').2.2.1 (hfam μ hμ).2.2.2 1 ⟨h01, le_rfl⟩
  have hlow : ∀ μ ∈ Icc 0 μmax, ∀ μ' ∈ Icc 0 μmax, μ ≤ μ' →
      -((μ' - μ) * Real.exp ((B + B) / Λ) / Λ) ≤ v μ' 1 - v μ 1 :=
    fun μ hμ μ' hμ' hle ↦
    final_sub_ge hΛ hle hη hηnn hη1 (hfam μ hμ).1 (hfam μ' hμ').1 (hstart μ hμ μ' hμ')
      (hfam μ hμ).2.2.1 (hfam μ' hμ').2.2.1 (hfam μ hμ).2.2.2 (hfam μ' hμ').2.2.2
  have hstrict : ∀ μ ∈ Icc 0 μmax, ∀ μ' ∈ Icc 0 μmax, μ < μ' → v μ' 1 < v μ 1 :=
    fun μ hμ μ' hμ' hlt ↦
    final_lt_of_param_lt hΛ hlt hη hηnn hη1 (hfam μ hμ).1 (hfam μ' hμ').1 (hstart μ hμ μ' hμ')
      (hfam μ hμ).2.2.1 (hfam μ' hμ').2.2.1 (hfam μ hμ).2.2.2 (hfam μ' hμ').2.2.2
  have hC : 0 ≤ Real.exp ((B + B) / Λ) / Λ := div_nonneg (Real.exp_pos _).le hΛ.le
  have hlip : LipschitzOnWith (Real.toNNReal (Real.exp ((B + B) / Λ) / Λ)) (fun μ ↦ v μ 1)
      (Icc 0 μmax) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro μ hμ μ' hμ'
    rw [Real.coe_toNNReal _ hC, Real.dist_eq, Real.dist_eq]
    rcases le_total μ μ' with hle | hle
    · have h1 := hmono μ hμ μ' hμ' hle
      have h2 := hlow μ hμ μ' hμ' hle
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      have : (μ' - μ) * Real.exp ((B + B) / Λ) / Λ = Real.exp ((B + B) / Λ) / Λ * -(μ - μ') := by
        ring
      linarith
    · have h1 := hmono μ' hμ' μ hμ hle
      have h2 := hlow μ' hμ' μ hμ hle
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      have : (μ - μ') * Real.exp ((B + B) / Λ) / Λ = Real.exp ((B + B) / Λ) / Λ * (μ - μ') := by
        ring
      linarith
  have hcont : ContinuousOn (fun μ ↦ v μ 1) (Icc 0 μmax) := hlip.continuousOn
  have hsa : StrictAntiOn (fun μ ↦ v μ 1) (Icc 0 μmax) :=
    fun μ hμ μ' hμ' hlt ↦ hstrict μ hμ μ' hμ' hlt
  have hc0 : v 0 1 = v₁ / (1 + v₁ / Λ) :=
    final_at_zero hΛ hv₁ hηnn (hfam 0 h0mem).1 (hfam 0 h0mem).2.1 (hfam 0 h0mem).2.2.1
      (hfam 0 h0mem).2.2.2
  have hcpos : 0 < v 0 1 := by
    rw [hc0]
    positivity
  refine ⟨hcont, hsa, hc0, hcpos, hfin, ?_, hanti, ?_⟩
  · intro hlt
    have hneg : v μmax 1 < 0 := by
      have h1 := hfin μmax ⟨hμmax, le_rfl⟩
      have h2 : v₁ < μmax / Λ := by
        rw [lt_div_iff₀ hΛ]
        linarith
      linarith
    refine ⟨hneg, ?_⟩
    obtain ⟨μ, hμ, hμ0⟩ := intermediate_value_Ioo' hμmax hcont ⟨hneg, hcpos⟩
    exact ⟨μ, hμ, hμ0⟩
  · intro μ hμ hroot
    obtain ⟨hvc, hv0, hvd, _⟩ := hfam μ hμ
    have hwin : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ v μ y ∧ v μ y ≤ v₁ := fun y hy ↦
      ⟨by
        have := hanti μ hμ hy ⟨h01, le_rfl⟩ hy.2
        rwa [hroot] at this,
       by
        have := hanti μ hμ ⟨le_rfl, h01⟩ hy hy.1
        rwa [hv0] at this⟩
    have hid := integral_identity hΛ hη hη1 hvc hvd
    rw [hv0, hroot, sub_zero] at hid
    have hi1 : IntervalIntegrable (v μ) volume 0 1 := hvc.intervalIntegrable_of_Icc h01
    have hi2 : IntervalIntegrable (fun y ↦ v μ y ^ 2) volume 0 1 :=
      (hvc.pow 2).intervalIntegrable_of_Icc h01
    have hI2lo : 0 ≤ ∫ y in (0 : ℝ)..1, v μ y ^ 2 :=
      intervalIntegral.integral_nonneg h01 fun y _ ↦ sq_nonneg _
    have hI2hi : (∫ y in (0 : ℝ)..1, v μ y ^ 2) ≤ v₁ ^ 2 := by
      have h := intervalIntegral.integral_mono_on h01 hi2 intervalIntegrable_const
        (fun y hy ↦ pow_le_pow_left₀ (hwin y hy).1 (hwin y hy).2 2)
      rwa [intervalIntegral.integral_const, sub_zero, one_smul] at h
    have hI1lo : 0 ≤ ∫ y in (0 : ℝ)..1, v μ y :=
      intervalIntegral.integral_nonneg h01 fun y hy ↦ (hwin y hy).1
    have hI1hi : (∫ y in (0 : ℝ)..1, v μ y) ≤ v₁ := by
      have h := intervalIntegral.integral_mono_on h01 hi1 intervalIntegrable_const
        (fun y hy ↦ (hwin y hy).2)
      rwa [intervalIntegral.integral_const, sub_zero, one_smul] at h
    exact ⟨hwin, by linarith, by linarith, by linarith, hI1lo, hI1hi⟩

end Stage1CoreLanding
end StageAux
end Skeleton
end AffineCore
