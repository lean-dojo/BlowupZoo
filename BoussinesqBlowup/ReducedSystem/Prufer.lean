/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Reduced
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.ODE.ExistUnique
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The sign of the torque and the Prüfer angle

Two tools for one stage of the reduced system. The first is the sign of the torque: it is positive
when the tilt `ψ₀ q` lies in `[0, π / 2)` and the over-tilt is below one (`torque_pos`), with
monotonicity from the sign of a derivative (`monotoneOn_of_hasDerivAt_nonneg`,
`strictMonoOn_of_hasDerivAt_pos`, `antitoneOn_of_hasDerivAt_nonpos`).

The second is the Prüfer angle of a linear system `x' = α y`, `y' = -γ x` (`PruferSystem`), the form
the window equations take for `(Θ, V)` under the over-tilt hump. The angle solves
`ϑ' = -(γ cos^2 ϑ + α sin^2 ϑ)`. It exists (`prufer_exists`), writes `(x, y)` as a positive radius
times `(cos ϑ, sin ϑ)` when it starts at `arctan(y / x)` (`prufer_polar`), and never increases when
`α, γ ≥ 0` (`prufer_antitone`). The shooting angle that defines the landing root is built on it.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup.ReducedSystem

/-- A function continuous on `[a, b]` with a nonnegative derivative on `(a, b)` is monotone on
`[a, b]`. -/
theorem monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hnn : ∀ s ∈ Ioo a b, 0 ≤ f' s) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc
    (by rw [interior_Icc]; exact fun s hs ↦ (hd s hs).hasDerivWithinAt) (by rwa [interior_Icc])

/-- A function continuous on `[a, b]` with a positive derivative on `(a, b)` is strictly monotone on
`[a, b]`. -/
theorem strictMonoOn_of_hasDerivAt_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hpos : ∀ s ∈ Ioo a b, 0 < f' s) : StrictMonoOn f (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc
  rw [interior_Icc]; intro s hs; rw [(hd s hs).deriv]; exact hpos s hs

/-- The torque is positive when the tilt `ψ₀ q` lies in `[0, π / 2)` and the over-tilt is below
one. -/
theorem torque_pos {ψ₀ q C : ℝ} (hψ : 0 < ψ₀) (h0 : 0 ≤ ψ₀ * q)
    (h1 : ψ₀ * q < π / 2) (hβ : overTilt ψ₀ q C < 1) : 0 < torque ψ₀ q C := by
  have hcos : 0 < cos (ψ₀ * q) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have key : torque ψ₀ q C = cos (ψ₀ * q) * (1 - overTilt ψ₀ q C) := by
    unfold torque overTilt
    rw [tan_eq_sin_div_cos]
    field_simp
  rw [key]
  exact mul_pos hcos (by linarith)

/-- A function continuous on `[a, b]` with a nonpositive derivative on `(a, b)` is antitone on
`[a, b]`. -/
theorem antitoneOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hnp : ∀ s ∈ Ioo a b, f' s ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hc
    (by rw [interior_Icc]; exact fun s hs ↦ (hd s hs).hasDerivWithinAt) (by rwa [interior_Icc])

/-- A linear system `x' = α y`, `y' = -γ x` on `[a, b]` with continuous coefficients and continuous
solution, differentiable on the open interval. -/
structure PruferSystem (a b : ℝ) (α γ x y : ℝ → ℝ) : Prop where
  /-- The coefficient `α` is continuous on `[a, b]`. -/
  α_cont : ContinuousOn α (Icc a b)
  /-- The coefficient `γ` is continuous on `[a, b]`. -/
  γ_cont : ContinuousOn γ (Icc a b)
  /-- The first component `x` is continuous on `[a, b]`. -/
  x_cont : ContinuousOn x (Icc a b)
  /-- The second component `y` is continuous on `[a, b]`. -/
  y_cont : ContinuousOn y (Icc a b)
  /-- On `(a, b)`, `x' = α y`. -/
  x_deriv : ∀ s ∈ Ioo a b, HasDerivAt x (α s * y s) s
  /-- On `(a, b)`, `y' = -γ x`. -/
  y_deriv : ∀ s ∈ Ioo a b, HasDerivAt y (-(γ s * x s)) s

/-- `ϑ` is a Prüfer angle on `[a, b]` with initial value `θ₀`: it starts at `θ₀`, is continuous, and
solves `ϑ' = -(γ cos^2 ϑ + α sin^2 ϑ)` on `(a, b)`. -/
@[expose] def IsPruferAngleAbs (a b : ℝ) (α γ : ℝ → ℝ) (θ₀ : ℝ) (ϑ : ℝ → ℝ) : Prop :=
  ϑ a = θ₀ ∧ ContinuousOn ϑ (Icc a b) ∧
    ∀ s ∈ Ioo a b, HasDerivAt ϑ (-(γ s * cos (ϑ s) ^ 2 + α s * sin (ϑ s) ^ 2)) s

/-- For continuous `α` and `γ` on `[a, b]`, a Prüfer angle with any initial value exists, by
Picard–Lindelöf for the globally Lipschitz right side. -/
theorem prufer_exists {a b : ℝ} (hab : a ≤ b) {α γ : ℝ → ℝ} (hα : ContinuousOn α (Icc a b))
    (hγ : ContinuousOn γ (Icc a b)) (θ₀ : ℝ) :
    ∃ ϑ : ℝ → ℝ, IsPruferAngleAbs a b α γ θ₀ ϑ := by
  obtain ⟨Kα, hKα⟩ := isCompact_Icc.exists_bound_of_continuousOn hα
  obtain ⟨Kγ, hKγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  have hK0 : 0 ≤ |Kα| + |Kγ| := by positivity
  have hPL : IsPicardLindelof (fun t θ ↦ -(γ t * cos θ ^ 2 + α t * sin θ ^ 2))
      (⟨a, left_mem_Icc.2 hab⟩ : Icc a b) θ₀ ⟨(|Kα| + |Kγ|) * (b - a),
        mul_nonneg hK0 (sub_nonneg.2 hab)⟩
      0 ⟨|Kα| + |Kγ|, hK0⟩ ⟨2 * (|Kα| + |Kγ|), by positivity⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      have h1 := hKα t ht
      have h2 := hKγ t ht
      rw [Real.norm_eq_abs] at h1 h2
      apply (convex_closedBall _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun θ ↦ 2 * (γ t - α t) * sin θ * cos θ)
      · intro θ _
        have h := ((((Real.hasDerivAt_cos θ).pow 2).const_mul (γ t)).add
          (((Real.hasDerivAt_sin θ).pow 2).const_mul (α t))).neg
        refine (h.congr_deriv ?_).hasDerivWithinAt
        push_cast
        ring
      · intro θ _
        refine NNReal.coe_le_coe.1 ?_
        rw [coe_nnNorm, Real.norm_eq_abs]
        change |2 * (γ t - α t) * sin θ * cos θ| ≤ 2 * (|Kα| + |Kγ|)
        have hs := abs_sin_le_one θ
        have hc := abs_cos_le_one θ
        have h3 : |γ t - α t| ≤ |Kα| + |Kγ| := by
          rw [abs_le] at h1 h2 ⊢
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, le_abs_self Kα, le_abs_self Kγ]
        rw [abs_mul, abs_mul, abs_mul, abs_two]
        calc 2 * |γ t - α t| * |sin θ| * |cos θ| ≤ 2 * |γ t - α t| :=
              (mul_le_of_le_one_right (by positivity) hc).trans
                (mul_le_of_le_one_right (by positivity) hs)
          _ ≤ 2 * (|Kα| + |Kγ|) := by linarith
    · intro θ _
      exact ((hγ.mul continuousOn_const).add (hα.mul continuousOn_const)).neg
    · intro t ht θ _
      have h1 := hKα t ht
      have h2 := hKγ t ht
      rw [Real.norm_eq_abs] at h1 h2
      change |-(γ t * cos θ ^ 2 + α t * sin θ ^ 2)| ≤ |Kα| + |Kγ|
      rw [abs_neg]
      have hs : sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (cos θ)]
      have hc : cos θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (sin θ)]
      calc |γ t * cos θ ^ 2 + α t * sin θ ^ 2| ≤ |γ t * cos θ ^ 2| + |α t * sin θ ^ 2| :=
            abs_add_le _ _
        _ = |γ t| * cos θ ^ 2 + |α t| * sin θ ^ 2 := by norm_num
        _ ≤ |γ t| + |α t| := add_le_add (mul_le_of_le_one_right (abs_nonneg _) hc)
            (mul_le_of_le_one_right (abs_nonneg _) hs)
        _ ≤ |Kα| + |Kγ| := by linarith [le_abs_self Kα, le_abs_self Kγ]
    · change (|Kα| + |Kγ|) * max (b - a) (a - a) ≤ (|Kα| + |Kγ|) * (b - a) - 0
      rw [sub_self, sub_zero, max_eq_left (sub_nonneg.2 hab)]
  obtain ⟨ϑ, hϑ0, hϑd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨ϑ, hϑ0, fun t ht ↦ (hϑd t ht).continuousWithinAt, fun s hs ↦ ?_⟩
  exact (hϑd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

/-- If `f' = c f` on `(a, b)` with `|c| ≤ K`, then `f^2 e^(2 K s)` is monotone and `f^2 e^(-2 K s)`
is antitone on `[a, b]`. -/
private theorem prufer_polar_aux1 {a b K : ℝ} {f c : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f (c s * f s) s) (hK : ∀ s ∈ Ioo a b, |c s| ≤ K) :
    MonotoneOn (fun s ↦ f s * f s * Real.exp (2 * K * s)) (Icc a b) ∧
      AntitoneOn (fun s ↦ f s * f s * Real.exp (-(2 * K * s))) (Icc a b) := by
  constructor
  · apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    · exact (hf.mul hf).mul (by fun_prop)
    · intro s hs
      rw [interior_Icc] at hs
      exact (((hd s hs).mul (hd s hs)).mul
        ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id' s).const_mul (2 * K)))).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hc := abs_le.mp (hK s hs)
      have h1 : 0 ≤ (c s + K) * (f s * f s) * Real.exp (2 * K * s) :=
        mul_nonneg (mul_nonneg (by linarith [hc.1]) (mul_self_nonneg _)) (Real.exp_pos _).le
      change 0 ≤ (c s * f s * f s + f s * (c s * f s)) * Real.exp (2 * K * s) +
        f s * f s * (Real.exp (2 * K * s) * (2 * K * 1))
      nlinarith [h1]
  · apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    · exact (hf.mul hf).mul (by fun_prop)
    · intro s hs
      rw [interior_Icc] at hs
      exact (((hd s hs).mul (hd s hs)).mul
        ((Real.hasDerivAt_exp _).comp s
          ((hasDerivAt_id' s).const_mul (2 * K)).neg)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hc := abs_le.mp (hK s hs)
      have h1 : 0 ≤ (K - c s) * (f s * f s) * Real.exp (-(2 * K * s)) :=
        mul_nonneg (mul_nonneg (by linarith [hc.2]) (mul_self_nonneg _)) (Real.exp_pos _).le
      change (c s * f s * f s + f s * (c s * f s)) * Real.exp (-(2 * K * s)) +
        f s * f s * (Real.exp (-(2 * K * s)) * -(2 * K * 1)) ≤ 0
      nlinarith [h1]

/-- If `f' = c f` on `(a, b)` with `|c| ≤ K` and `f` vanishes at one point of `[a, b]`, then `f`
vanishes on all of `[a, b]`. This is the Grönwall step behind `prufer_polar`. -/
private theorem prufer_polar_aux2 {a b K : ℝ} {f c : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f (c s * f s) s) (hK : ∀ s ∈ Ioo a b, |c s| ≤ K)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc a b) (h0 : f s₀ = 0) : ∀ s ∈ Icc a b, f s = 0 := by
  intro s hs
  obtain ⟨hmono, hanti⟩ := prufer_polar_aux1 hf hd hK
  rcases le_total s s₀ with hle | hle
  · have h := hmono hs hs₀ hle
    simp only [h0, mul_zero, zero_mul] at h
    have he := Real.exp_pos (2 * K * s)
    have h2 : f s * f s ≤ 0 := by nlinarith [he, h]
    exact mul_self_eq_zero.mp (le_antisymm h2 (mul_self_nonneg _))
  · have h := hanti hs₀ hs hle
    simp only [h0, mul_zero, zero_mul] at h
    have he := Real.exp_pos (-(2 * K * s))
    have h2 : f s * f s ≤ 0 := by nlinarith [he, h]
    exact mul_self_eq_zero.mp (le_antisymm h2 (mul_self_nonneg _))

/-- The identity `sin^2 x - sin^2 y = sin(x + y) sin(x - y)`. -/
theorem prufer_unique_aux2 (x y : ℝ) : sin x ^ 2 - sin y ^ 2 = sin (x + y) * sin (x - y) := by
  rw [Real.sin_add, Real.sin_sub]
  linear_combination (sin y ^ 2) * Real.sin_sq_add_cos_sq x +
      (-(sin x ^ 2)) * Real.sin_sq_add_cos_sq y

/-- Along a Prüfer system and its angle, `P = x sin ϑ - y cos ϑ` satisfies the linear equation
`P' = (γ - α) sin ϑ cos ϑ P`. It is the step of `prufer_polar` that keeps `P` at zero. -/
private theorem prufer_polar_aux3 {α γ x y ϑ : ℝ → ℝ} {s : ℝ} (hx : HasDerivAt x (α s * y s) s)
    (hy : HasDerivAt y (-(γ s * x s)) s)
    (hϑ : HasDerivAt ϑ (-(γ s * cos (ϑ s) ^ 2 + α s * sin (ϑ s) ^ 2)) s) :
    HasDerivAt (fun s ↦ x s * sin (ϑ s) - y s * cos (ϑ s))
      (((γ s - α s) * sin (ϑ s) * cos (ϑ s)) * (x s * sin (ϑ s) - y s * cos (ϑ s))) s := by
  have h := (hx.mul ((Real.hasDerivAt_sin _).comp s hϑ)).sub
    (hy.mul ((Real.hasDerivAt_cos _).comp s hϑ))
  refine h.congr_deriv ?_
  simp only [Function.comp]
  linear_combination (-(α s * y s * sin (ϑ s) + γ s * x s * cos (ϑ s))) *
      Real.sin_sq_add_cos_sq (ϑ s)

/-- Where `x sin ϑ = y cos ϑ`, the radius `Q = x cos ϑ + y sin ϑ` satisfies
`Q' = (α - γ) sin ϑ cos ϑ Q`. It is the step of `prufer_polar` that keeps the radius positive. -/
private theorem prufer_polar_aux4 {α γ x y ϑ : ℝ → ℝ} {s : ℝ} (hx : HasDerivAt x (α s * y s) s)
    (hy : HasDerivAt y (-(γ s * x s)) s)
    (hϑ : HasDerivAt ϑ (-(γ s * cos (ϑ s) ^ 2 + α s * sin (ϑ s) ^ 2)) s)
    (hP : x s * sin (ϑ s) - y s * cos (ϑ s) = 0) :
    HasDerivAt (fun s ↦ x s * cos (ϑ s) + y s * sin (ϑ s))
      (((α s - γ s) * sin (ϑ s) * cos (ϑ s)) * (x s * cos (ϑ s) + y s * sin (ϑ s))) s := by
  have h := (hx.mul ((Real.hasDerivAt_cos _).comp s hϑ)).add
    (hy.mul ((Real.hasDerivAt_sin _).comp s hϑ))
  refine h.congr_deriv ?_
  simp only [Function.comp]
  linear_combination ((γ s - α s) * (cos (ϑ s) ^ 2 - sin (ϑ s) ^ 2)) * hP +
    (γ s * x s * sin (ϑ s) - α s * y s * cos (ϑ s)) * Real.sin_sq_add_cos_sq (ϑ s)

/-- Polar form of a Prüfer system. If `x(a) > 0` and the angle starts at `arctan(y(a) / x(a))`, then
on `[a, b]` the radius `sqrt(x^2 + y^2)` is positive and `x`, `y` are the radius times `cos ϑ` and
`sin ϑ`. -/
theorem prufer_polar {a b : ℝ} {α γ x y ϑ : ℝ → ℝ} (P : PruferSystem a b α γ x y) (hxa : 0 < x a)
    (hϑ : IsPruferAngleAbs a b α γ (arctan (y a / x a)) ϑ) :
    ∀ s ∈ Icc a b, x s = Real.sqrt (x s ^ 2 + y s ^ 2) * cos (ϑ s) ∧
      y s = Real.sqrt (x s ^ 2 + y s ^ 2) * sin (ϑ s) ∧ 0 < Real.sqrt (x s ^ 2 + y s ^ 2) := by
  intro s hs
  have hab : a ≤ b := hs.1.trans hs.2
  obtain ⟨hϑa, hϑc, hϑd⟩ := hϑ
  obtain ⟨Kα, hKα⟩ := isCompact_Icc.exists_bound_of_continuousOn P.α_cont
  obtain ⟨Kγ, hKγ⟩ := isCompact_Icc.exists_bound_of_continuousOn P.γ_cont
  have hsin : ContinuousOn (fun s ↦ sin (ϑ s)) (Icc a b) := continuous_sin.comp_continuousOn hϑc
  have hcos : ContinuousOn (fun s ↦ cos (ϑ s)) (Icc a b) := continuous_cos.comp_continuousOn hϑc
  have hbd : ∀ s ∈ Ioo a b, |(γ s - α s) * sin (ϑ s) * cos (ϑ s)| ≤ Kα + Kγ ∧
      |(α s - γ s) * sin (ϑ s) * cos (ϑ s)| ≤ Kα + Kγ := by
    intro s hs
    have h1 := hKα s (Ioo_subset_Icc_self hs)
    have h2 := hKγ s (Ioo_subset_Icc_self hs)
    rw [Real.norm_eq_abs] at h1 h2
    have h3 : |sin (ϑ s)| ≤ 1 := abs_sin_le_one _
    have h4 : |cos (ϑ s)| ≤ 1 := abs_cos_le_one _
    have h5 : |γ s - α s| ≤ Kα + Kγ := by grind
    have hKnn : 0 ≤ Kα + Kγ := (abs_nonneg _).trans h5
    have h6 : |γ s - α s| * |sin (ϑ s)| ≤ Kα + Kγ :=
      (mul_le_mul h5 h3 (abs_nonneg _) hKnn).trans_eq (mul_one _)
    have h7 : |(γ s - α s) * sin (ϑ s) * cos (ϑ s)| ≤ Kα + Kγ := by
      rw [abs_mul, abs_mul]
      exact (mul_le_mul h6 h4 (abs_nonneg _) hKnn).trans_eq (mul_one _)
    refine ⟨h7, ?_⟩
    rwa [show (α s - γ s) * sin (ϑ s) * cos (ϑ s) = -((γ s - α s) * sin (ϑ s) * cos (ϑ s)) by ring,
      abs_neg]
  have hPc : ContinuousOn (fun s ↦ x s * sin (ϑ s) - y s * cos (ϑ s)) (Icc a b) :=
    (P.x_cont.mul hsin).sub (P.y_cont.mul hcos)
  have hPa : x a * sin (ϑ a) - y a * cos (ϑ a) = 0 := by
    rw [hϑa, Real.sin_arctan, Real.cos_arctan]
    field_simp
    ring
  have hP0 : ∀ s ∈ Icc a b, x s * sin (ϑ s) - y s * cos (ϑ s) = 0 :=
    prufer_polar_aux2 hPc (fun s hs ↦
      prufer_polar_aux3 (P.x_deriv s hs) (P.y_deriv s hs) (hϑd s hs))
      (fun s hs ↦ (hbd s hs).1) (left_mem_Icc.2 hab) hPa
  have hxQ : ∀ s ∈ Icc a b, x s = (x s * cos (ϑ s) + y s * sin (ϑ s)) * cos (ϑ s) := by
    intro s hs
    linear_combination sin (ϑ s) * hP0 s hs + (-x s) * Real.sin_sq_add_cos_sq (ϑ s)
  have hyQ : ∀ s ∈ Icc a b, y s = (x s * cos (ϑ s) + y s * sin (ϑ s)) * sin (ϑ s) := by
    intro s hs
    linear_combination (-cos (ϑ s)) * hP0 s hs + (-y s) * Real.sin_sq_add_cos_sq (ϑ s)
  have hQc : ContinuousOn (fun s ↦ x s * cos (ϑ s) + y s * sin (ϑ s)) (Icc a b) :=
    (P.x_cont.mul hcos).add (P.y_cont.mul hsin)
  have hQa : 0 < x a * cos (ϑ a) + y a * sin (ϑ a) := by
    have hc : 0 < cos (ϑ a) := by rw [hϑa]; exact Real.cos_arctan_pos _
    have h := hxQ a (left_mem_Icc.2 hab)
    by_contra hle
    push Not at hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hc.le]
  have hQpos : 0 < x s * cos (ϑ s) + y s * sin (ϑ s) := by
    by_contra hle
    push Not at hle
    obtain ⟨s₀, hs₀, hQ0⟩ := intermediate_value_Icc' hs.1 (hQc.mono (Icc_subset_Icc_right hs.2))
      ⟨hle, hQa.le⟩
    have h := prufer_polar_aux2 hQc
      (fun s hs ↦ prufer_polar_aux4 (P.x_deriv s hs) (P.y_deriv s hs) (hϑd s hs)
        (hP0 s (Ioo_subset_Icc_self hs)))
      (fun s hs ↦ (hbd s hs).2) ⟨hs₀.1, hs₀.2.trans hs.2⟩ hQ0 a (left_mem_Icc.2 hab)
    linarith
  have hR : x s ^ 2 + y s ^ 2 = (x s * cos (ϑ s) + y s * sin (ϑ s)) ^ 2 := by grind
  have hsqrt : Real.sqrt (x s ^ 2 + y s ^ 2) = x s * cos (ϑ s) + y s * sin (ϑ s) := by
    rw [hR, Real.sqrt_sq hQpos.le]
  rw [hsqrt]
  exact ⟨hxQ s hs, hyQ s hs, hQpos⟩

/-- A Prüfer angle never increases where `α ≥ 0` and `γ ≥ 0`. -/
theorem prufer_antitone {a b : ℝ} {α γ : ℝ → ℝ} {θ₀ : ℝ} {ϑ : ℝ → ℝ}
    (hϑ : IsPruferAngleAbs a b α γ θ₀ ϑ) (hα : ∀ s ∈ Ioo a b, 0 ≤ α s)
    (hγ : ∀ s ∈ Ioo a b, 0 ≤ γ s) :
    AntitoneOn ϑ (Icc a b) := by
  obtain ⟨-, hϑc, hϑd⟩ := hϑ
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hϑc
  · intro s hs
    rw [interior_Icc] at hs
    exact (hϑd s hs).hasDerivWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have h1 := mul_nonneg (hγ s hs) (sq_nonneg (cos (ϑ s)))
    have h2 := mul_nonneg (hα s hs) (sq_nonneg (sin (ϑ s)))
    linarith

end BoussinesqBlowup.ReducedSystem
