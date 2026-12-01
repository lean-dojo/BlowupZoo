/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Framework.Ladder.Planar

import AffineCore.Framework.ODE.HittingWindow
public import AffineCore.Framework.ODE.Solution
public import AffineCore.Design.Statement.Protocol.StageField
import AffineCore.Framework.ODE.Propagator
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
# Tools for the growth recovery

Elementary estimates used to recover the growth boxes. `Scalar` holds mean value bounds for a
function with a bounded derivative and a Grönwall bound `‖x t‖ ≤ ‖x a‖ e^{K (t - a)}` for a linear
growth rate. `Growth` holds the window of the relative tilt of the newest layer, which only
decreases at rate at most `e₁`, and the lower bound `ℓ₀ cos φ₀` on a vertical covector component.
The remaining lemmas bound the strain `Dbelow` and the rate of each flow map, and express covector
lengths and components through `rho` and the tilt.
-/

public section

noncomputable section

open Set Filter Topology
open BoussinesqBlowup

namespace AffineCore.Skeleton.StageAux
namespace RecoverG

open AffineCore.ODE
namespace Scalar

/-- A function with derivative at most `C` on `(a, b)` satisfies `f t - f a ≤ C (t - a)` on
`[a, b]`. -/
theorem sub_le_mul_of_deriv_le_left {f f' : ℝ → ℝ} {a b C : ℝ} (hfc : ContinuousOn f (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hle : ∀ t ∈ Ioo a b, f' t ≤ C) :
    ∀ t ∈ Icc a b, f t - f a ≤ C * (t - a) := fun _ ht ↦
  sub_le_mul_of_deriv_le hfc hf hle ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

/-- A function with derivative at least `C` on `(a, b)` satisfies `C (t - a) ≤ f t - f a` on
`[a, b]`. -/
private theorem mul_le_sub_of_le_deriv_left {f f' : ℝ → ℝ} {a b C : ℝ}
    (hfc : ContinuousOn f (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hge : ∀ t ∈ Ioo a b, C ≤ f' t) :
    ∀ t ∈ Icc a b, C * (t - a) ≤ f t - f a := fun _ ht ↦
  mul_le_sub_of_le_deriv hfc hf hge ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

/-- A function with `|f'| ≤ C` on `(a, b)` satisfies `|f t - f a| ≤ C (t - a)` on `[a, b]`. -/
theorem abs_sub_le_mul_of_abs_deriv_le {f f' : ℝ → ℝ} {a b C : ℝ} (hfc : ContinuousOn f (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (habs : ∀ t ∈ Ioo a b, |f' t| ≤ C) :
    ∀ t ∈ Icc a b, |f t - f a| ≤ C * (t - a) := by
  intro t ht
  have h1 := sub_le_mul_of_deriv_le_left hfc hf (fun s hs ↦ (abs_le.1 (habs s hs)).2) t ht
  have h2 := mul_le_sub_of_le_deriv_left hfc hf (fun s hs ↦ (abs_le.1 (habs s hs)).1) t ht
  rw [abs_le]
  constructor <;> linarith

/-- Grönwall: if `‖x'‖ ≤ K ‖x‖` on `(a, b)`, then `‖x t‖ ≤ ‖x a‖ e^{K (t - a)}` on `[a, b]`. -/
theorem norm_le_mul_exp_of_norm_deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x x' : ℝ → E} {a b K : ℝ} (hxc : ContinuousOn x (Icc a b))
    (hx : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t) (hK : ∀ t ∈ Ioo a b, ‖x' t‖ ≤ K * ‖x t‖) :
    ∀ t ∈ Icc a b, ‖x t‖ ≤ ‖x a‖ * Real.exp (K * (t - a)) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hat | hat
  · subst hat; simp
  have key : ∀ a' ∈ Ioc a t, ‖x t‖ ≤ ‖x a'‖ * Real.exp (K * (t - a')) := by
    intro a' ha'
    have hsub : Icc a' t ⊆ Icc a b := Icc_subset_Icc ha'.1.le ht.2
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := x) (f' := x') (δ := ‖x a'‖)
      (K := K)
      (ε := 0) (a := a') (b := t) (hxc.mono hsub) ?_ le_rfl ?_ t ⟨ha'.2, le_rfl⟩
    · simpa [gronwallBound_ε0] using h
    · intro s hs
      exact (hx s ⟨ha'.1.trans_le hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt
    · intro s hs
      simpa using hK s ⟨ha'.1.trans_le hs.1, hs.2.trans_le ht.2⟩
  have hlim : Tendsto (fun a' ↦ ‖x a'‖ * Real.exp (K * (t - a'))) (𝓝[Ioc a t] a)
      (𝓝 (‖x a‖ * Real.exp (K * (t - a)))) := by
    have hxa : Tendsto x (𝓝[Ioc a t] a) (𝓝 (x a)) :=
      ((hxc a ⟨le_rfl, ht.1.trans ht.2⟩).mono
        (fun s hs ↦ ⟨(And.left hs).le, (And.right hs).trans ht.2⟩)).tendsto
    refine hxa.norm.mul ?_
    exact ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).tendsto
      a).mono_left nhdsWithin_le_nhds
  have : (𝓝[Ioc a t] a).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hat.ne, ]
    exact ⟨le_rfl, hat.le⟩
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

end Scalar

namespace Growth

open AffineCore.ODE Scalar

/-- If `ϑ` starts at `s` and decreases at a rate `E₁ ∈ [0, e₁]`, then `s - e₁ (t - a) ≤ ϑ t ≤ s`. -/
theorem varthetaTop_window {ϑ E₁ : ℝ → ℝ} {a b s e₁ : ℝ} (hϑc : ContinuousOn ϑ (Icc a b))
    (hϑ : ∀ t ∈ Ioo a b, HasDerivAt ϑ (-E₁ t) t) (hE : ∀ t ∈ Ioo a b, 0 ≤ E₁ t ∧ E₁ t ≤ e₁)
    (h0 : ϑ a = s) : ∀ t ∈ Icc a b, s - e₁ * (t - a) ≤ ϑ t ∧ ϑ t ≤ s := by
  intro t ht
  have h1 := sub_le_mul_of_deriv_le_left (f' := fun t ↦ -E₁ t) (C := 0) hϑc hϑ
    (fun r hr ↦ by have := (hE r hr).1; linarith) t ht
  have h2 := mul_le_sub_of_le_deriv_left (f' := fun t ↦ -E₁ t) (C := -e₁) hϑc hϑ
    (fun r hr ↦ by have := (hE r hr).2; linarith) t ht
  constructor <;> nlinarith [h1, h2, h0]

/-- `ℓ₀ cos φ₀ ≤ ℓ cos φ` when `ℓ₀ ≤ ℓ`, `ℓ₀ ≥ 0` and `|φ| ≤ φ₀ ≤ π/2`. -/
theorem zeta2 {ℓ φ ℓ₀ φ₀ : ℝ} (hℓ : ℓ₀ ≤ ℓ) (hℓ₀ : 0 ≤ ℓ₀) (hφ : |φ| ≤ φ₀)
    (hφ₀ : φ₀ ≤ Real.pi / 2) : ℓ₀ * Real.cos φ₀ ≤ ℓ * Real.cos φ := by
  have hcos : Real.cos φ₀ ≤ Real.cos φ := by
    rw [← Real.cos_abs φ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ) (by linarith [Real.pi_pos]) hφ
  have hcos0 : 0 ≤ Real.cos φ₀ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_nonneg φ).trans hφ], hφ₀⟩
  exact mul_le_mul hℓ hcos hcos0 (hℓ₀.trans hℓ)

end Growth

/-- A unit vector, or zero, has norm at most `1`. -/
theorem Mat2.norm_unitVec_le (v : R2) : ‖Mat2.unitVec v‖ ≤ 1 := by
  unfold Mat2.unitVec
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases eq_or_ne (‖v‖) 0 with h | h
  · rw [h]; simp
  · rw [one_div_mul_cancel h]

/-- The strain below layer `j` has norm at most `|psidot|` plus the sum of `|ramp · Omega|` of the
layers below. -/
private theorem Readings.norm_Dbelow_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (x : StageState m) (psidot : ℝ) (j : ℕ) :
    ‖Readings.Dbelow eta P t x psidot j‖ ≤
      |psidot| +
        ∑ i : Fin m, if i.val + 1 < j then |Readings.ramp eta P t i * x.Omega i| else 0 := by
  unfold Readings.Dbelow
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_smul_le psidot Mat2.rotGen).trans ?_
    rw [Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left AffineCore.Planar.norm_rotGen.le (abs_nonneg _)).trans_eq
        (mul_one _)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ ↦ ?_))
    split_ifs with h
    · refine (norm_smul_le (Readings.ramp eta P t i * x.Omega i)
        (Mat2.outer (Mat2.perp (Readings.ehat P x i)) (Readings.ehat P x i))).trans ?_
      rw [Real.norm_eq_abs]
      have h1 : ‖Mat2.outer (Mat2.perp (Readings.ehat P x i)) (Readings.ehat P x i)‖ ≤ 1 := by
        refine (Planar.norm_outer _ _).le.trans ?_
        rw [Mat2.norm_perp_eq]
        have := Mat2.norm_unitVec_le (Readings.zeta P x i)
        unfold Readings.ehat
        nlinarith [norm_nonneg (Mat2.unitVec (Readings.zeta P x i))]
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (mul_one _)
    · rw [norm_zero]

/-- Along a solution, the flow map of layer `j` has derivative given by the stage field, of norm at
most `(|u| + Σ |ramp · Omega|) ‖M j‖`. -/
theorem Along.norm_deriv_M_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (u : ℝ → StageState m → ℝ)
    (U : Set (StageState m)) (a b : ℝ) (x : ℝ → StageState m)
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (t : ℝ) (ht : t ∈ Ioo a b)
    (j : Fin m) :
    HasDerivAt (fun s ↦ (x s).M j) ((StageField.fieldWith eta P u t (x t)).M j) t ∧
    ‖(StageField.fieldWith eta P u t (x t)).M j‖ ≤
      (|u t (x t)| + ∑ i : Fin m, if i.val + 1 < j.val + 1 then
        |Readings.ramp eta P t i * (x t).Omega i| else 0) * ‖(x t).M j‖ := by
  refine ⟨StageState.hasDerivAt_M (hx.derivAt t ht) j, ?_⟩
  rw [StageField.fieldWith_M]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (Readings.norm_Dbelow_le eta P t (x t) _ _) (norm_nonneg _))

/-- A nonzero covector has length `e^rho`. -/
theorem Readings.norm_zeta_eq_exp_rho {m : ℕ} (P : Planting m) (x : StageState m) (j : Fin m)
    (hz : Readings.zeta P x j ≠ 0) : ‖Readings.zeta P x j‖ = Real.exp (Readings.rho P x j) := by
  unfold Readings.rho
  rw [Real.exp_log (norm_pos_iff.2 hz)]

/-- A covector longer than some `lo ≥ 0` is nonzero. -/
theorem Readings.zeta_ne_zero_of_lt {m : ℕ} (P : Planting m) (x : StageState m) (j : Fin m) {lo : ℝ}
    (hlo : 0 ≤ lo) (h : lo < ‖Readings.zeta P x j‖) : Readings.zeta P x j ≠ 0 :=
  norm_pos_iff.1 (hlo.trans_lt h)

/-- An upward covector has vertical component `‖ζ‖ cos` of its tilt. -/
theorem Readings.zeta_two_eq_norm_mul_cos {m : ℕ} (P : Planting m) (x : StageState m) (j : Fin m)
    (h2 : 0 < (Readings.zeta P x j) 1) :
    (Readings.zeta P x j) 1 =
      ‖Readings.zeta P x j‖ * Real.cos (Real.arcsin ((Readings.ehat P x j) 0)) := by
  set z := Readings.zeta P x j
  have hn : 0 < ‖z‖ := by
    have h := normSq_coord z
    have : 0 < ‖z‖ ^ 2 := by rw [h]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 ↦ by rw [← h0] at this; simp at this)
  have he : (Readings.ehat P x j) 0 = z 0 / ‖z‖ := by
    unfold Readings.ehat Mat2.unitVec
    rw [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [he, Real.cos_arcsin]
  have hsq : 1 - (z 0 / ‖z‖) ^ 2 = (z 1 / ‖z‖) ^ 2 := by
    have h := normSq_coord z
    field_simp
    linarith
  rw [hsq, Real.sqrt_sq (div_nonneg h2.le hn.le)]
  field_simp

/-- A nonzero covector has horizontal component `‖ζ‖ sin` of its tilt. -/
theorem Readings.zeta_one_eq_norm_mul_sin {m : ℕ} (P : Planting m) (x : StageState m) (j : Fin m)
    (hz : Readings.zeta P x j ≠ 0) :
    (Readings.zeta P x j) 0 =
      ‖Readings.zeta P x j‖ * Real.sin (Real.arcsin ((Readings.ehat P x j) 0)) := by
  have hn : 0 < ‖Readings.zeta P x j‖ := norm_pos_iff.2 hz
  have he : (Readings.ehat P x j) 0 = (Readings.zeta P x j) 0 / ‖Readings.zeta P x j‖ := by
    unfold Readings.ehat Mat2.unitVec
    rw [PiLp.smul_apply, smul_eq_mul]
    ring
  have hb : |(Readings.zeta P x j) 0 / ‖Readings.zeta P x j‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hn, div_le_one hn]
    have h := normSq_coord (Readings.zeta P x j)
    have : (Readings.zeta P x j) 0 ^ 2 ≤ ‖Readings.zeta P x j‖ ^ 2 := by rw [h]; nlinarith
    exact abs_le_of_sq_le_sq' this (norm_nonneg _) |>.2 |> fun h' ↦ by
      rcases le_or_gt 0 ((Readings.zeta P x j) 0) with hp | hp
      · rw [abs_of_nonneg hp]; exact h'
      · rw [abs_of_neg hp]; linarith [(abs_le_of_sq_le_sq' this (norm_nonneg _)).1]
  rw [he, Real.sin_arcsin (abs_le.1 hb).1 (abs_le.1 hb).2]
  field_simp

namespace OldStrain

/-- `|log (u / v)| ≤ p` for positive `u, v` gives `e^{-p} ≤ u / v ≤ e^p`. -/
theorem ratio_window_of_abs_log_le {u v p : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : |Real.log (u / v)| ≤ p) : Real.exp (-p) ≤ u / v ∧ u / v ≤ Real.exp p := by
  have huv : 0 < u / v := div_pos hu hv
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · have := Real.exp_le_exp.2 h1
    rwa [Real.exp_log huv] at this
  · have := Real.exp_le_exp.2 h2
    rwa [Real.exp_log huv] at this

end OldStrain

end RecoverG
end AffineCore.Skeleton.StageAux
