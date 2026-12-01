/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Comparison
public import AffineCore.Design.Statement.Protocol.StageField
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Comparison lemmas for the reduced steer model

The steer of a later stage is analysed on the reduced model of Lemma 4.14, with the covector length
`χ`, the normalised shear `W`, the normalised slope `v` and the log amplitude `p` on the clock `τ`:
`χ' = c₁ W + d₁` (M1), `W' = c₂ (η + d₃ (1 - η)) / χ + d₂` (M2), `v' = src - k v^2` (M3) and
`p' = k v` (M4). One-sided comparison bounds hold for these equations: linear bounds from derivative
bounds, a barrier argument, the windows of `W` and `χ` during the ramp and the dip of the kick
(`W_lower_ramp`, `chi_upper_ramp`, `W_monotone_dip`, `W_upper_dip`), positivity and an upper barrier
for `v`, and upper and lower bounds on the gain `p`. The lower gain bound `gain_lower_floor` uses
the explicit primitive `gainFloorPrim` of `1 / ((1 + τ²/2)² (1 + τ))`, whose value at `1` is the
integral `I0` of the windows.

`steer_chiW_chain` and its time-domain form `steer_chiW_chain_t` combine the ramp and dip estimates
into the windows `-wT ≤ W ≤ Whid` and `χlod ≤ χ ≤ χThi + ...` over the whole steer. The middle part
rescales time to the clock `τ = Γ (t - t₁)` and records the algebra of the model coefficients.
-/

public section

noncomputable section

open Set Filter Topology

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RecoverS

/-- A function with derivative at least `m` on `(a, b)` satisfies `f a + m (t - a) ≤ f t`. -/
theorem linear_le_of_le_deriv {f f' : ℝ → ℝ} {a b m : ℝ} (hfc : ContinuousOn f (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hm : ∀ t ∈ Ioo a b, m ≤ f' t) :
    ∀ t ∈ Icc a b, f a + m * (t - a) ≤ f t := by
  intro t ht
  rcases lt_or_ge a b with hab | hab
  · have hd : DifferentiableOn ℝ f (interior (Icc a b)) := by
      rw [interior_Icc]; exact fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt
    have hge : ∀ s ∈ interior (Icc a b), m ≤ deriv f s := by
      rw [interior_Icc]; intro s hs; rw [(hf s hs).deriv]; exact hm s hs
    have := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hfc hd hge a ⟨le_rfl, hab.le⟩ t ht
      ht.1
    linarith
  · have : t = a := le_antisymm (ht.2.trans hab) ht.1
    subst this; simp

/-- A function with derivative at most `M` on `(a, b)` satisfies `f t ≤ f a + M (t - a)`. -/
theorem le_linear_of_deriv_le {f f' : ℝ → ℝ} {a b M : ℝ} (hfc : ContinuousOn f (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hM : ∀ t ∈ Ioo a b, f' t ≤ M) :
    ∀ t ∈ Icc a b, f t ≤ f a + M * (t - a) := by
  intro t ht
  have := linear_le_of_le_deriv (f := fun s ↦ -f s) (f' := fun s ↦ -f' s) (m := -M) hfc.neg
    (fun s hs ↦ (hf s hs).neg) (fun s hs ↦ by linarith [hM s hs]) t ht
  linarith

/-- If `f' ≤ g'` on `(a, b)`, then `f t - f a ≤ g t - g a`. -/
private theorem sub_le_sub_of_deriv_le {f g f' g' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b))
    (hgc : ContinuousOn g (Icc a b)) (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t) (hle : ∀ t ∈ Ioo a b, f' t ≤ g' t) :
    ∀ t ∈ Icc a b, f t - f a ≤ g t - g a := by
  intro t ht
  have := linear_le_of_le_deriv (f := fun s ↦ g s - f s) (f' := fun s ↦ g' s - f' s) (m := 0)
    (hgc.sub hfc) (fun s hs ↦ (hg s hs).sub (hf s hs)) (fun s hs ↦ by linarith [hle s hs]) t ht
  linarith

/-- Barrier argument: if `f a ≤ β` and `f' ≤ 0` whenever `f` lies in the shell `(β, β + ε)`, then
`f ≤ β` on `[a, b]`. -/
private theorem le_of_barrier {f f' : ℝ → ℝ} {a b β ε : ℝ} (hε : 0 < ε)
    (hfc : ContinuousOn f (Icc a b)) (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (h0 : f a ≤ β)
    (hshell : ∀ t ∈ Ioo a b, β < f t → f t < β + ε → f' t ≤ 0) :
    ∀ t ∈ Icc a b, f t ≤ β := by
  have := BoussinesqBlowup.Kit.scalar_comparison_barrier_aux (P := fun t ↦ f t - β)
    (P' := f') hε (hfc.sub continuousOn_const) (by linarith) ?_
  · intro t ht; linarith [this t ht]
  · intro t ht h1 h2
    exact ⟨(hf t ht).sub_const β, hshell t ht (by linarith) (by linarith)⟩

/-- For `η ∈ [0, 1]` and `|d₃| ≤ δ₃`, `η + d₃ (1 - η) ≥ -δ₃`. -/
private theorem gRamp_lower {η d₃ δ₃ : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (hd₃ : |d₃| ≤ δ₃) :
    -δ₃ ≤ η + d₃ * (1 - η) := by
  have h1 : 0 ≤ 1 - η := by linarith [hη.2]
  have h2 : -δ₃ * (1 - η) ≤ d₃ * (1 - η) := mul_le_mul_of_nonneg_right (abs_le.1 hd₃).1 h1
  have hδ : 0 ≤ δ₃ := (abs_nonneg _).trans hd₃
  nlinarith [hη.1]

/-- For `η ∈ [0, 1]` and `|d₃| ≤ δ₃`, `η + d₃ (1 - η) ≤ 1 + δ₃`. -/
private theorem gRamp_upper {η d₃ δ₃ : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (hd₃ : |d₃| ≤ δ₃) :
    η + d₃ * (1 - η) ≤ 1 + δ₃ := by
  have h1 : 0 ≤ 1 - η := by linarith [hη.2]
  have h2 : d₃ * (1 - η) ≤ δ₃ * (1 - η) := mul_le_mul_of_nonneg_right (abs_le.1 hd₃).2 h1
  have hδ : 0 ≤ δ₃ := (abs_nonneg _).trans hd₃
  nlinarith [hη.1]

/-- Lower bound on the right side of M2: at least `-(C₂ δ₃ / χlo + δ₂)`. -/
private theorem M2_rhs_lower {c₂ η d₃ χ d₂ C₂ δ₂ δ₃ χlo : ℝ} (hη : η ∈ Icc (0 : ℝ) 1)
    (hd₃ : |d₃| ≤ δ₃) (hc₂ : c₂ ∈ Icc 0 C₂) (hd₂ : |d₂| ≤ δ₂) (hχlo : 0 < χlo) (hχ : χlo ≤ χ) :
    -(C₂ * δ₃ / χlo + δ₂) ≤ c₂ * (η + d₃ * (1 - η)) / χ + d₂ := by
  have hg := gRamp_lower hη hd₃
  have hχpos : 0 < χ := hχlo.trans_le hχ
  have hδ₃ : 0 ≤ δ₃ := (abs_nonneg _).trans hd₃
  have h1 : -(c₂ * δ₃) / χ ≤ c₂ * (η + d₃ * (1 - η)) / χ := by
    apply div_le_div_of_nonneg_right _ hχpos.le
    nlinarith [hc₂.1]
  have h2 : c₂ * δ₃ / χ ≤ C₂ * δ₃ / χlo := by
    calc c₂ * δ₃ / χ ≤ C₂ * δ₃ / χ := by
          apply div_le_div_of_nonneg_right _ hχpos.le; nlinarith [hc₂.2]
      _ ≤ C₂ * δ₃ / χlo := by
          apply div_le_div_of_nonneg_left _ hχlo hχ; nlinarith [hc₂.1, hc₂.2]
  have h3 := (abs_le.1 hd₂).1
  rw [neg_div] at h1
  linarith

/-- Upper bound on the right side of M2: at most `C₂ (1 + δ₃) / χlo + δ₂`. -/
private theorem M2_rhs_upper {c₂ η d₃ χ d₂ C₂ δ₂ δ₃ χlo : ℝ} (hη : η ∈ Icc (0 : ℝ) 1)
    (hd₃ : |d₃| ≤ δ₃) (hc₂ : c₂ ∈ Icc 0 C₂) (hd₂ : |d₂| ≤ δ₂) (hχlo : 0 < χlo) (hχ : χlo ≤ χ) :
    c₂ * (η + d₃ * (1 - η)) / χ + d₂ ≤ C₂ * (1 + δ₃) / χlo + δ₂ := by
  have hg := gRamp_upper hη hd₃
  have hχpos : 0 < χ := hχlo.trans_le hχ
  have hδ₃ : 0 ≤ δ₃ := (abs_nonneg _).trans hd₃
  have h1 : c₂ * (η + d₃ * (1 - η)) / χ ≤ C₂ * (1 + δ₃) / χ := by
    apply div_le_div_of_nonneg_right _ hχpos.le
    have : c₂ * (η + d₃ * (1 - η)) ≤ c₂ * (1 + δ₃) := mul_le_mul_of_nonneg_left hg hc₂.1
    nlinarith [hc₂.2]
  have h2 : C₂ * (1 + δ₃) / χ ≤ C₂ * (1 + δ₃) / χlo := by
    apply div_le_div_of_nonneg_left _ hχlo hχ; nlinarith [hc₂.1, hc₂.2]
  have h3 := (abs_le.1 hd₂).2
  linarith

/-- Under M2, `W` falls at most at rate `C₂ δ₃ / χlo + δ₂`. -/
theorem W_lower_ramp {W W' χ c₂ d₂ d₃ η : ℝ → ℝ} {a b C₂ δ₂ δ₃ χlo : ℝ}
    (hWc : ContinuousOn W (Icc a b)) (hW : ∀ τ ∈ Ioo a b, HasDerivAt W (W' τ) τ)
    (hM2 : ∀ τ ∈ Ioo a b, W' τ = c₂ τ * (η τ + d₃ τ * (1 - η τ)) / χ τ + d₂ τ)
    (hη : ∀ τ ∈ Ioo a b, η τ ∈ Icc (0 : ℝ) 1) (hd₃ : ∀ τ ∈ Ioo a b, |d₃ τ| ≤ δ₃)
    (hc₂ : ∀ τ ∈ Ioo a b, c₂ τ ∈ Icc 0 C₂) (hd₂ : ∀ τ ∈ Ioo a b, |d₂ τ| ≤ δ₂)
    (hχlo : 0 < χlo) (hχ : ∀ τ ∈ Ioo a b, χlo ≤ χ τ) :
    ∀ τ ∈ Icc a b, W a - (C₂ * δ₃ / χlo + δ₂) * (τ - a) ≤ W τ := by
  intro τ hτ
  have := linear_le_of_le_deriv hWc hW (m := -(C₂ * δ₃ / χlo + δ₂)) (fun s hs ↦ by
    rw [hM2 s hs]
    exact M2_rhs_lower (hη s hs) (hd₃ s hs) (hc₂ s hs) (hd₂ s hs) hχlo (hχ s hs)) τ hτ
  linarith

/-- Under M2, `W` rises at most at rate `C₂ (1 + δ₃) / χlo + δ₂`. -/
theorem W_upper_ramp {W W' χ c₂ d₂ d₃ η : ℝ → ℝ} {a b C₂ δ₂ δ₃ χlo : ℝ}
    (hWc : ContinuousOn W (Icc a b)) (hW : ∀ τ ∈ Ioo a b, HasDerivAt W (W' τ) τ)
    (hM2 : ∀ τ ∈ Ioo a b, W' τ = c₂ τ * (η τ + d₃ τ * (1 - η τ)) / χ τ + d₂ τ)
    (hη : ∀ τ ∈ Ioo a b, η τ ∈ Icc (0 : ℝ) 1) (hd₃ : ∀ τ ∈ Ioo a b, |d₃ τ| ≤ δ₃)
    (hc₂ : ∀ τ ∈ Ioo a b, c₂ τ ∈ Icc 0 C₂) (hd₂ : ∀ τ ∈ Ioo a b, |d₂ τ| ≤ δ₂)
    (hχlo : 0 < χlo) (hχ : ∀ τ ∈ Ioo a b, χlo ≤ χ τ) :
    ∀ τ ∈ Icc a b, W τ ≤ W a + (C₂ * (1 + δ₃) / χlo + δ₂) * (τ - a) := by
  intro τ hτ
  exact le_linear_of_deriv_le hWc hW (fun s hs ↦ by
    rw [hM2 s hs]
    exact M2_rhs_upper (hη s hs) (hd₃ s hs) (hc₂ s hs) (hd₂ s hs) hχlo (hχ s hs)) τ hτ

/-- Under M1 with `W ≥ -wlo`, `χ` falls at most at rate `C₁ wlo + δ₁`. -/
theorem chi_lower {χ χ' W c₁ d₁ : ℝ → ℝ} {a b C₁ δ₁ wlo : ℝ}
    (hχc : ContinuousOn χ (Icc a b)) (hχd : ∀ τ ∈ Ioo a b, HasDerivAt χ (χ' τ) τ)
    (hM1 : ∀ τ ∈ Ioo a b, χ' τ = c₁ τ * W τ + d₁ τ)
    (hc₁ : ∀ τ ∈ Ioo a b, c₁ τ ∈ Icc 0 C₁) (hd₁ : ∀ τ ∈ Ioo a b, |d₁ τ| ≤ δ₁)
    (hwlo : 0 ≤ wlo) (hW : ∀ τ ∈ Ioo a b, -wlo ≤ W τ) :
    ∀ τ ∈ Icc a b, χ a - (C₁ * wlo + δ₁) * (τ - a) ≤ χ τ := by
  intro τ hτ
  have := linear_le_of_le_deriv hχc hχd (m := -(C₁ * wlo + δ₁)) (fun s hs ↦ by
    rw [hM1 s hs]
    have h1 : -(C₁ * wlo) ≤ c₁ s * W s := by
      have : c₁ s * (-wlo) ≤ c₁ s * W s := mul_le_mul_of_nonneg_left (hW s hs) (hc₁ s hs).1
      nlinarith [(hc₁ s hs).2, (hc₁ s hs).1]
    have h2 := (abs_le.1 (hd₁ s hs)).1
    linarith) τ hτ
  linarith

/-- Under M1 with `W ≤ Whi`, `χ` rises at most at rate `C₁ Whi + δ₁`. -/
theorem chi_upper_linear {χ χ' W c₁ d₁ : ℝ → ℝ} {a b C₁ δ₁ Whi : ℝ}
    (hχc : ContinuousOn χ (Icc a b)) (hχd : ∀ τ ∈ Ioo a b, HasDerivAt χ (χ' τ) τ)
    (hM1 : ∀ τ ∈ Ioo a b, χ' τ = c₁ τ * W τ + d₁ τ)
    (hc₁ : ∀ τ ∈ Ioo a b, c₁ τ ∈ Icc 0 C₁) (hd₁ : ∀ τ ∈ Ioo a b, |d₁ τ| ≤ δ₁)
    (hWhi : 0 ≤ Whi) (hW : ∀ τ ∈ Ioo a b, W τ ≤ Whi) :
    ∀ τ ∈ Icc a b, χ τ ≤ χ a + (C₁ * Whi + δ₁) * (τ - a) := by
  intro τ hτ
  exact le_linear_of_deriv_le hχc hχd (fun s hs ↦ by
    rw [hM1 s hs]
    have h1 : c₁ s * W s ≤ C₁ * Whi := by
      have : c₁ s * W s ≤ c₁ s * Whi := mul_le_mul_of_nonneg_left (hW s hs) (hc₁ s hs).1
      nlinarith [(hc₁ s hs).2, (hc₁ s hs).1]
    have h2 := (abs_le.1 (hd₁ s hs)).2
    linarith) τ hτ

/-- Under M1 with `W ≤ w₀ + A (τ - a)`, `χ ≤ χ a + (C₁ w₀ + δ₁)(τ - a) + C₁ A (τ - a)^2 / 2`. -/
theorem chi_upper_ramp {χ χ' W c₁ d₁ : ℝ → ℝ} {a b C₁ δ₁ w₀ A : ℝ}
    (hχc : ContinuousOn χ (Icc a b)) (hχd : ∀ τ ∈ Ioo a b, HasDerivAt χ (χ' τ) τ)
    (hM1 : ∀ τ ∈ Ioo a b, χ' τ = c₁ τ * W τ + d₁ τ)
    (hc₁ : ∀ τ ∈ Ioo a b, c₁ τ ∈ Icc 0 C₁) (hd₁ : ∀ τ ∈ Ioo a b, |d₁ τ| ≤ δ₁)
    (hw₀ : 0 ≤ w₀) (hA : 0 ≤ A) (hW : ∀ τ ∈ Ioo a b, W τ ≤ w₀ + A * (τ - a)) :
    ∀ τ ∈ Icc a b, χ τ ≤ χ a + (C₁ * w₀ + δ₁) * (τ - a) + C₁ * A * (τ - a) ^ 2 / 2 := by
  intro τ hτ
  set g : ℝ → ℝ := fun s ↦ (C₁ * w₀ + δ₁) * (s - a) + C₁ * A * (s - a) ^ 2 / 2 with hg
  have hgd : ∀ s ∈ Ioo a b, HasDerivAt g ((C₁ * w₀ + δ₁) + C₁ * A * (s - a)) s := by
    intro s _
    have hsa : HasDerivAt (fun s : ℝ ↦ s - a) 1 s := (hasDerivAt_id s).sub_const a
    exact ((hsa.const_mul (C₁ * w₀ + δ₁)).add
      (((hsa.pow 2).const_mul (C₁ * A)).div_const 2)).congr_deriv (by ring)
  have hgc : ContinuousOn g (Icc a b) := by fun_prop
  have := sub_le_sub_of_deriv_le hχc hgc hχd hgd (fun s hs ↦ by
    rw [hM1 s hs]
    have hc := hc₁ s hs
    have hWs := hW s hs
    have hsa : 0 ≤ s - a := by linarith [hs.1]
    have h1 : c₁ s * W s ≤ C₁ * (w₀ + A * (s - a)) := by
      have hnn : 0 ≤ w₀ + A * (s - a) := by positivity
      have : c₁ s * W s ≤ c₁ s * (w₀ + A * (s - a)) := mul_le_mul_of_nonneg_left hWs hc.1
      nlinarith [hc.2]
    have h2 := (abs_le.1 (hd₁ s hs)).2
    linarith) τ hτ
  simp only [hg] at this ⊢
  linarith

/-- The source term `c₄ (1 - η) / χ₁` of M3 is nonnegative. -/
theorem srcRamp_nonneg {c₄ η χ₁ : ℝ} (hc₄ : 0 ≤ c₄) (hη : η ∈ Icc (0 : ℝ) 1) (hχ₁ : 0 < χ₁) :
    0 ≤ c₄ * (1 - η) / χ₁ := by
  apply div_nonneg _ hχ₁.le
  nlinarith [hη.2]

/-- Upper bound on the coefficient `k = c₅ χ₁ / χ^2 + d₄` of M3 from `χ ≥ χlo`. -/
theorem ktilde_upper {c₅ χ₁ χ d₄ C₅ δ₄ χlo : ℝ} (hc₅ : c₅ ∈ Icc 0 C₅) (hχ₁ : 0 ≤ χ₁)
    (hχlo : 0 < χlo) (hχ : χlo ≤ χ) (hd₄ : |d₄| ≤ δ₄) :
    c₅ * χ₁ / χ ^ 2 + d₄ ≤ C₅ * χ₁ / χlo ^ 2 + δ₄ := by
  have hχpos : 0 < χ := hχlo.trans_le hχ
  have h1 : c₅ * χ₁ / χ ^ 2 ≤ C₅ * χ₁ / χ ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity); nlinarith [hc₅.2]
  have h2 : C₅ * χ₁ / χ ^ 2 ≤ C₅ * χ₁ / χlo ^ 2 := by
    apply div_le_div_of_nonneg_left _ (by positivity) (pow_le_pow_left₀ hχlo.le hχ 2)
    nlinarith [hc₅.1, hc₅.2]
  linarith [(abs_le.1 hd₄).2]

/-- Lower bound on the coefficient `k` of M3 from `χ ≤ χhi`. -/
private theorem ktilde_lower {c₅ χ₁ χ d₄ c₅lo δ₄ χhi : ℝ} (hc₅ : c₅lo ≤ c₅) (hc₅lo : 0 ≤ c₅lo)
    (hχ₁ : 0 ≤ χ₁) (hχpos : 0 < χ) (hχ : χ ≤ χhi) (hd₄ : |d₄| ≤ δ₄) :
    c₅lo * χ₁ / χhi ^ 2 - δ₄ ≤ c₅ * χ₁ / χ ^ 2 + d₄ := by
  have h1 : c₅lo * χ₁ / χ ^ 2 ≤ c₅ * χ₁ / χ ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
  have h2 : c₅lo * χ₁ / χhi ^ 2 ≤ c₅lo * χ₁ / χ ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hχpos.le hχ 2)
  linarith [(abs_le.1 hd₄).1]

/-- Under M3 with a nonnegative source and `k ≤ khi`, a positive `v` stays positive with
`1/v ≤ 1/v a + khi (τ - a)`. -/
theorem v_pos_lower_ramp {v v' k src : ℝ → ℝ} {a b khi : ℝ}
    (hvc : ContinuousOn v (Icc a b)) (hv : ∀ τ ∈ Ioo a b, HasDerivAt v (v' τ) τ)
    (hM3 : ∀ τ ∈ Ioo a b, v' τ = src τ - k τ * v τ ^ 2)
    (hsrc : ∀ τ ∈ Ioo a b, 0 ≤ src τ) (hkhi : 0 ≤ khi) (hk : ∀ τ ∈ Ioo a b, k τ ≤ khi)
    (h0 : 0 < v a) :
    ∀ τ ∈ Icc a b, 0 < v τ ∧ (v τ)⁻¹ ≤ (v a)⁻¹ + khi * (τ - a) ∧
      v a / (1 + khi * v a * (τ - a)) ≤ v τ := by
  intro τ hτ
  obtain ⟨hpos, hinv⟩ := ODE.inv_le_of_deriv_ge_neg_sq hkhi hvc hv (fun s hs _ ↦ by
    rw [hM3 s hs]
    have : k s * v s ^ 2 ≤ khi * v s ^ 2 := mul_le_mul_of_nonneg_right (hk s hs) (sq_nonneg _)
    linarith [hsrc s hs]) h0 τ hτ
  refine ⟨hpos, hinv, ?_⟩
  have hden : 0 < 1 + khi * v a * (τ - a) := by
    have : 0 ≤ khi * v a * (τ - a) := by
      have := hτ.1; positivity
    linarith
  rw [div_le_iff₀ hden]
  have := mul_le_mul_of_nonneg_left hinv (mul_nonneg hpos.le h0.le)
  have hva : v a ≠ 0 := h0.ne'
  have hvτ : v τ ≠ 0 := hpos.ne'
  calc v a = v τ * v a * (v τ)⁻¹ := by field_simp
    _ ≤ v τ * v a * ((v a)⁻¹ + khi * (τ - a)) := this
    _ = v τ * (1 + khi * v a * (τ - a)) := by field_simp

/-- Under M3 with source at most `S < klo β^2`, a `v` that starts at most `β` stays at most `β`. -/
theorem v_upper_barrier {v v' k src : ℝ → ℝ} {a b β S klo : ℝ}
    (hvc : ContinuousOn v (Icc a b)) (hv : ∀ τ ∈ Ioo a b, HasDerivAt v (v' τ) τ)
    (hM3 : ∀ τ ∈ Ioo a b, v' τ = src τ - k τ * v τ ^ 2)
    (hsrc : ∀ τ ∈ Ioo a b, src τ ≤ S) (hklo : 0 ≤ klo) (hk : ∀ τ ∈ Ioo a b, klo ≤ k τ)
    (hβ : 0 ≤ β) (hbar : S < klo * β ^ 2) (h0 : v a ≤ β) :
    ∀ τ ∈ Icc a b, v τ ≤ β := by
  refine le_of_barrier one_pos hvc hv h0 ?_
  intro τ hτ h1 _
  rw [hM3 τ hτ]
  have hv2 : β ^ 2 ≤ v τ ^ 2 := pow_le_pow_left₀ hβ h1.le 2
  have : klo * β ^ 2 ≤ k τ * v τ ^ 2 :=
    mul_le_mul (hk τ hτ) hv2 (by positivity) (hklo.trans (hk τ hτ))
  linarith [hsrc τ hτ]

/-- Under M4 with `k ∈ [0, khi]` and `v ∈ [0, β]`, the gain `p` grows by at most `khi β (τ - a)`. -/
theorem gain_upper {p p' k v : ℝ → ℝ} {a b khi β : ℝ}
    (hpc : ContinuousOn p (Icc a b)) (hp : ∀ τ ∈ Ioo a b, HasDerivAt p (p' τ) τ)
    (hM4 : ∀ τ ∈ Ioo a b, p' τ = k τ * v τ)
    (hk : ∀ τ ∈ Ioo a b, k τ ∈ Icc 0 khi) (hvb : ∀ τ ∈ Ioo a b, v τ ∈ Icc 0 β) :
    ∀ τ ∈ Icc a b, p τ - p a ≤ khi * β * (τ - a) := by
  intro τ hτ
  have := le_linear_of_deriv_le hpc hp (M := khi * β) (fun s hs ↦ by
    rw [hM4 s hs]
    exact mul_le_mul (hk s hs).2 (hvb s hs).2 (hvb s hs).1 ((hk s hs).1.trans (hk s hs).2)) τ hτ
  linarith

/-- Under M4, the gain `p` grows at least as much as any `I` with `I' = kl vl`, `0 ≤ kl ≤ k` and
`0 ≤ vl ≤ v`. -/
private theorem gain_lower {p p' k v kl vl I : ℝ → ℝ} {a b : ℝ}
    (hpc : ContinuousOn p (Icc a b)) (hp : ∀ τ ∈ Ioo a b, HasDerivAt p (p' τ) τ)
    (hM4 : ∀ τ ∈ Ioo a b, p' τ = k τ * v τ)
    (hIc : ContinuousOn I (Icc a b)) (hI : ∀ τ ∈ Ioo a b, HasDerivAt I (kl τ * vl τ) τ)
    (hkl : ∀ τ ∈ Ioo a b, 0 ≤ kl τ ∧ kl τ ≤ k τ) (hvl : ∀ τ ∈ Ioo a b, 0 ≤ vl τ ∧ vl τ ≤ v τ) :
    ∀ τ ∈ Icc a b, I τ - I a ≤ p τ - p a :=
  sub_le_sub_of_deriv_le hIc hpc hI hp (fun s hs ↦ by
    rw [hM4 s hs]
    exact mul_le_mul (hkl s hs).2 (hvl s hs).2 (hvl s hs).1 ((hkl s hs).1.trans (hkl s hs).2))

/-- The change of variables `σ ↦ t₁ + σ / Γ` has derivative `1 / Γ`. -/
private theorem hasDerivAt_timeOf (t₁ Γ τ : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ t₁ + σ / Γ) (1 / Γ) τ := by cas

/-- Chain rule for the rescaled time `t₁ + σ / Γ`. -/
theorem hasDerivAt_rescale {f : ℝ → ℝ} {f' t₁ Γ τ : ℝ} (hf : HasDerivAt f f' (t₁ + τ / Γ)) :
    HasDerivAt (fun σ : ℝ ↦ f (t₁ + σ / Γ)) (f' / Γ) τ := by
  have h := hf.comp τ (hasDerivAt_timeOf t₁ Γ τ)
  have heq : f' * (1 / Γ) = f' / Γ := by ring
  rw [heq] at h
  exact h

/-- For `Γ > 0`, a clock time in `[0, Γ (c - t₁)]` is a time in `[t₁, c]`. -/
theorem timeOf_mem_Icc {t₁ c Γ τ : ℝ} (hΓ : 0 < Γ) (hτ : τ ∈ Icc 0 (Γ * (c - t₁))) :
    t₁ + τ / Γ ∈ Icc t₁ c := by
  have h0 : 0 ≤ τ / Γ := div_nonneg hτ.1 hΓ.le
  refine ⟨by linarith, ?_⟩
  have : τ / Γ ≤ c - t₁ := by rw [div_le_iff₀ hΓ]; linarith [hτ.2]
  linarith

/-- For `Γ > 0`, a clock time in `(0, Γ (c - t₁))` is a time in `(t₁, c)`. -/
theorem timeOf_mem_Ioo {t₁ c Γ τ : ℝ} (hΓ : 0 < Γ) (hτ : τ ∈ Ioo 0 (Γ * (c - t₁))) :
    t₁ + τ / Γ ∈ Ioo t₁ c := by
  refine ⟨by have := div_pos hτ.1 hΓ; linarith, ?_⟩
  have : τ / Γ < c - t₁ := by rw [div_lt_iff₀ hΓ]; linarith [hτ.2]
  linarith

/-- A function continuous on `[t₁, c]` is continuous in the clock time on `[0, Γ (c - t₁)]`. -/
theorem continuousOn_rescale {f : ℝ → ℝ} {t₁ c Γ : ℝ} (hΓ : 0 < Γ)
    (hf : ContinuousOn f (Icc t₁ c)) :
    ContinuousOn (fun σ : ℝ ↦ f (t₁ + σ / Γ)) (Icc 0 (Γ * (c - t₁))) :=
  hf.comp (by fun_prop) (fun τ hτ ↦ timeOf_mem_Icc hΓ hτ)

/-- The algebra that puts the covector length rate into the form `c₁ W + d₁` of M1. -/
theorem M1_coefficients {χ E₂ κ ϑc Ωp σ κ₀ Γ : ℝ} (hσ : σ ≠ 0) (hκ₀ : κ₀ ≠ 0) (hΓ : Γ = σ * κ₀) :
    (χ * E₂ + κ * ϑc * Ωp) / Γ = (κ / κ₀ * ϑc) * (Ωp / σ) + χ * E₂ / Γ := by grind

/-- `sin (ϑ - φ) = (κ cos φ - Z cos ϑ) / χ` when `sin φ = Z / χ` and `sin ϑ = κ / χ`. -/
theorem sin_sub_of_readings {φ ϑ Z κ χ : ℝ} (hχ : χ ≠ 0) (hφ : Real.sin φ = Z / χ)
    (hϑ : Real.sin ϑ = κ / χ) :
    Real.sin (ϑ - φ) = (κ * Real.cos φ - Z * Real.cos ϑ) / χ := by
  rw [Real.sin_sub, hφ, hϑ]; field_simp

/-- Splits `(κ cos φ - Z cos ϑ) / χ` into `(κ - Z) / χ` and a remainder in `1 - cos`. -/
theorem angle_remainder_split (φ ϑ Z κ χ : ℝ) :
    (κ * Real.cos φ - Z * Real.cos ϑ) / χ =
      (κ - Z) / χ + (Z * (1 - Real.cos ϑ) - κ * (1 - Real.cos φ)) / χ := by ring

/-- The algebra that puts the shear rate into the form of M2. -/
theorem M2_coefficients {A εA σ κ₀ Γ κ Z χ R : ℝ} (hσ : σ ≠ 0) (hκ₀ : κ₀ ≠ 0) (hκ : κ ≠ 0)
    (hΓ : Γ = σ * κ₀) (hA : A = (1 + εA) * σ ^ 2) :
    A * ((κ - Z) / χ + R) / Γ / σ =
      ((1 + εA) * κ / κ₀) * ((κ - Z) / κ) / χ + (1 + εA) * R / κ₀ := by grind

/-- For `φ ∈ [-π/2, π/2]` with `|sin φ| ≤ r`, `|φ| ≤ arcsin r`. -/
theorem abs_le_arcsin_of_abs_sin_le {φ r : ℝ} (hφ : φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (h : |Real.sin φ| ≤ r) : |φ| ≤ Real.arcsin r := by
  have h1 : Real.arcsin (Real.sin φ) = φ := Real.arcsin_sin hφ.1 hφ.2
  rw [abs_le]
  constructor
  · have : Real.arcsin (-r) ≤ Real.arcsin (Real.sin φ) :=
      Real.arcsin_le_arcsin (by linarith [(abs_le.1 h).1])
    rw [Real.arcsin_neg, h1] at this; linarith
  · have : Real.arcsin (Real.sin φ) ≤ Real.arcsin r := Real.arcsin_le_arcsin (abs_le.1 h).2
    rwa [h1] at this

/-- If `sin φ = Z / χ`, `|Z| ≤ Zb` and `χ ≥ χlo > 0`, then `|sin φ| ≤ Zb / χlo`. -/
theorem abs_sin_le_of_design {φ Z χ Zb χlo : ℝ} (hφ : Real.sin φ = Z / χ) (hZ : |Z| ≤ Zb)
    (hχlo : 0 < χlo) (hχ : χlo ≤ χ) : |Real.sin φ| ≤ Zb / χlo := by
  have hχpos : 0 < χ := hχlo.trans_le hχ
  rw [hφ, abs_div, abs_of_pos hχpos]
  calc |Z| / χ ≤ Zb / χ := div_le_div_of_nonneg_right hZ hχpos.le
    _ ≤ Zb / χlo := div_le_div_of_nonneg_left ((abs_nonneg _).trans hZ) hχlo hχ

/-- The gain floor integrand `1 / ((1 + τ^2/2)^2 (1 + |τ|))`. -/
@[expose]
def gainFloorFun (τ : ℝ) : ℝ := 1 / ((1 + τ ^ 2 / 2) ^ 2 * (1 + |τ|))

/-- The denominator of the gain floor integrand is positive. -/
private theorem gainFloorFun_den_pos (τ : ℝ) : 0 < (1 + τ ^ 2 / 2) ^ 2 * (1 + |τ|) := by positivity

/-- The gain floor integrand is continuous. -/
private theorem continuous_gainFloorFun : Continuous gainFloorFun := by
  unfold gainFloorFun
  exact continuous_const.div (by fun_prop) (fun τ ↦ (gainFloorFun_den_pos τ).ne')

/-- The gain floor integrand is positive. -/
private theorem gainFloorFun_pos (τ : ℝ) :
    0 < gainFloorFun τ := one_div_pos.2 (gainFloorFun_den_pos τ)

/-- The primitive `∫_0^τ gainFloorFun` of the gain floor. -/
@[expose] def gainFloorPrim (τ : ℝ) : ℝ := ∫ s in (0 : ℝ)..τ, gainFloorFun s

/-- The gain floor primitive has derivative `gainFloorFun`. -/
private theorem hasDerivAt_gainFloorPrim (τ : ℝ) : HasDerivAt gainFloorPrim (gainFloorFun τ) τ :=
  (continuous_gainFloorFun.integral_hasStrictDerivAt 0 τ).hasDerivAt

/-- The gain floor primitive vanishes at `0`. -/
private theorem gainFloorPrim_zero : gainFloorPrim 0 = 0 := by simp [gainFloorPrim]

/-- The gain floor primitive is continuous. -/
private theorem continuous_gainFloorPrim : Continuous gainFloorPrim :=
  continuous_iff_continuousAt.2 fun τ ↦ (hasDerivAt_gainFloorPrim τ).continuousAt

/-- The gain floor primitive is positive for `τ > 0`. -/
theorem gainFloorPrim_pos {τ : ℝ} (hτ : 0 < τ) : 0 < gainFloorPrim τ :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (continuous_gainFloorFun.intervalIntegrable 0 τ)
    (fun s _ ↦ gainFloorFun_pos s) hτ

/-- Under M4 with `k ≥ cK / (1 + τ^2/2)^2` and `v ≥ cV / (1 + τ)`, the gain grows by at least
`cK cV gainFloorPrim τ`. -/
theorem gain_lower_floor {p p' k v : ℝ → ℝ} {b cK cV : ℝ}
    (hpc : ContinuousOn p (Icc 0 b)) (hp : ∀ τ ∈ Ioo 0 b, HasDerivAt p (p' τ) τ)
    (hM4 : ∀ τ ∈ Ioo 0 b, p' τ = k τ * v τ) (hcK : 0 ≤ cK) (hcV : 0 ≤ cV)
    (hk : ∀ τ ∈ Ioo 0 b, cK / (1 + τ ^ 2 / 2) ^ 2 ≤ k τ)
    (hv : ∀ τ ∈ Ioo 0 b, cV / (1 + τ) ≤ v τ) :
    ∀ τ ∈ Icc 0 b, cK * cV * gainFloorPrim τ ≤ p τ - p 0 := by
  intro τ hτ
  have h := gain_lower hpc hp hM4 (kl := fun s ↦ cK / (1 + s ^ 2 / 2) ^ 2)
    (vl := fun s ↦ cV / (1 + s)) (I := fun s ↦ cK * cV * gainFloorPrim s)
    ((continuous_const.mul continuous_gainFloorPrim).continuousOn)
    ?_ ?_ ?_ τ hτ
  · simpa [gainFloorPrim_zero] using h
  · intro s hs
    have hd := (hasDerivAt_gainFloorPrim s).const_mul (cK * cV)
    refine hd.congr_deriv ?_
    rw [gainFloorFun, abs_of_nonneg hs.1.le]
    have : (1 + s ^ 2 / 2) ^ 2 ≠ 0 := by positivity
    have : 1 + s ≠ 0 := by linarith [hs.1]
    field_simp
  · intro s hs
    exact ⟨by positivity, hk s hs⟩
  · intro s hs
    exact ⟨div_nonneg hcV (by linarith [hs.1]), hv s hs⟩

/-- `τ ≤ 1 + τ^2 / 2`. -/
private theorem le_one_add_sq_half (τ : ℝ) : τ ≤ 1 + τ ^ 2 / 2 := by nlinarith [sq_nonneg (τ - 1)]

/-- `χ₁ + B τ + M τ^2 / 2 ≤ X (1 + τ^2 / 2)` when `B ≥ 0`, `χ₁ + B ≤ X` and `B + M ≤ X`. -/
theorem quadratic_under_model {χ₁ B M X τ : ℝ} (hB : 0 ≤ B) (hX1 : χ₁ + B ≤ X)
    (hX2 : B + M ≤ X) : χ₁ + B * τ + M * τ ^ 2 / 2 ≤ X * (1 + τ ^ 2 / 2) := by
  have h1 : B * τ ≤ B * (1 + τ ^ 2 / 2) := mul_le_mul_of_nonneg_left (le_one_add_sq_half τ) hB
  nlinarith [sq_nonneg τ]

/-- With `χ ≤ X (1 + τ^2/2)`, the coefficient `k` of M3 is at least
`c₅lo χ₁ / X^2 / (1 + τ^2/2)^2 - δ₄`. -/
theorem ktilde_floor_model {c₅ χ₁ χ d₄ c₅lo δ₄ X τ : ℝ} (hc₅ : c₅lo ≤ c₅) (hc₅lo : 0 ≤ c₅lo)
    (hχ₁ : 0 ≤ χ₁) (hχpos : 0 < χ) (hχ : χ ≤ X * (1 + τ ^ 2 / 2)) (hd₄ : |d₄| ≤ δ₄) :
    c₅lo * χ₁ / X ^ 2 / (1 + τ ^ 2 / 2) ^ 2 - δ₄ ≤ c₅ * χ₁ / χ ^ 2 + d₄ := by
  have h := ktilde_lower hc₅ hc₅lo hχ₁ hχpos hχ hd₄
  have heq : c₅lo * χ₁ / (X * (1 + τ ^ 2 / 2)) ^ 2 = c₅lo * χ₁ / X ^ 2 / (1 + τ ^ 2 / 2) ^ 2 := by
    grind
  linarith [heq ▸ h]

/-- The dip factor `1 + μ c₃ L χ₁ e` is at least `1`. -/
private theorem gDip_ge_one {μ c₃ L χ₁ e : ℝ} (hμ : 0 ≤ μ) (hc₃ : 0 ≤ c₃) (hL : 0 ≤ L)
    (hχ₁ : 0 ≤ χ₁) (he : 0 ≤ e) : 1 ≤ 1 + μ * c₃ * L * χ₁ * e := by
  have : 0 ≤ μ * c₃ * L * χ₁ * e := by positivity
  linarith

/-- During the dip the right side of M2 is at least `c₂lo / χhi - δ₂`. -/
private theorem M2dip_rhs_lower {c₂ g χ d₂ c₂lo χhi δ₂ : ℝ} (hc₂lo : 0 ≤ c₂lo) (hc₂ : c₂lo ≤ c₂)
    (hg : 1 ≤ g) (hχ : 0 < χ) (hχhi : χ ≤ χhi) (hd₂ : |d₂| ≤ δ₂) :
    c₂lo / χhi - δ₂ ≤ c₂ * g / χ + d₂ := by
  have h1 : c₂lo / χhi ≤ c₂lo / χ := div_le_div_of_nonneg_left hc₂lo hχ hχhi
  have h2 : c₂lo / χ ≤ c₂ * g / χ := by
    apply div_le_div_of_nonneg_right _ hχ.le
    nlinarith
  have h3 := (abs_le.1 hd₂).1
  linarith

/-- During the dip, `W' ≥ c₂lo / χhi - δ₂`. -/
private theorem W_deriv_lower_dip {W' χ c₂ c₃ d₂ e : ℝ → ℝ} {a b μ L χ₁ c₂lo χhi δ₂ : ℝ}
    (hM2 : ∀ τ ∈ Ioo a b, W' τ = c₂ τ * (1 + μ * c₃ τ * L * χ₁ * e τ) / χ τ + d₂ τ)
    (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hχ₁ : 0 ≤ χ₁) (hc₃ : ∀ τ ∈ Ioo a b, 0 ≤ c₃ τ)
    (he : ∀ τ ∈ Ioo a b, 0 ≤ e τ) (hc₂lo : 0 ≤ c₂lo) (hc₂ : ∀ τ ∈ Ioo a b, c₂lo ≤ c₂ τ)
    (hχ : ∀ τ ∈ Ioo a b, 0 < χ τ ∧ χ τ ≤ χhi) (hd₂ : ∀ τ ∈ Ioo a b, |d₂ τ| ≤ δ₂) :
    ∀ τ ∈ Ioo a b, c₂lo / χhi - δ₂ ≤ W' τ := by
  intro τ hτ
  rw [hM2 τ hτ]
  exact M2dip_rhs_lower hc₂lo (hc₂ τ hτ) (gDip_ge_one hμ (hc₃ τ hτ) hL hχ₁ (he τ hτ)) (hχ τ hτ).1
    (hχ τ hτ).2 (hd₂ τ hτ)

/-- During the dip with `δ₂ ≤ c₂lo / χhi`, `W` is nondecreasing. -/
theorem W_monotone_dip {W W' χ c₂ c₃ d₂ e : ℝ → ℝ} {a b μ L χ₁ c₂lo χhi δ₂ : ℝ}
    (hWc : ContinuousOn W (Icc a b)) (hW : ∀ τ ∈ Ioo a b, HasDerivAt W (W' τ) τ)
    (hM2 : ∀ τ ∈ Ioo a b, W' τ = c₂ τ * (1 + μ * c₃ τ * L * χ₁ * e τ) / χ τ + d₂ τ)
    (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hχ₁ : 0 ≤ χ₁) (hc₃ : ∀ τ ∈ Ioo a b, 0 ≤ c₃ τ)
    (he : ∀ τ ∈ Ioo a b, 0 ≤ e τ) (hc₂lo : 0 ≤ c₂lo) (hc₂ : ∀ τ ∈ Ioo a b, c₂lo ≤ c₂ τ)
    (hχ : ∀ τ ∈ Ioo a b, 0 < χ τ ∧ χ τ ≤ χhi) (hd₂ : ∀ τ ∈ Ioo a b, |d₂ τ| ≤ δ₂)
    (hrel : δ₂ ≤ c₂lo / χhi) :
    MonotoneOn W (Icc a b) ∧ ∀ τ ∈ Icc a b, W a ≤ W τ := by
  have hrate := W_deriv_lower_dip hM2 hμ hL hχ₁ hc₃ he hc₂lo hc₂ hχ hd₂
  have hmono : MonotoneOn W (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hWc
    · rw [interior_Icc]
      exact fun τ hτ ↦ (hW τ hτ).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro τ hτ
      rw [(hW τ hτ).deriv]
      linarith [hrate τ hτ]
  exact ⟨hmono, fun τ hτ ↦ hmono ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ hτ.1⟩

/-- During the dip, `W` rises at most by `(C₂ / χlo + δ₂)(τ - a)` plus `C₂ C₃ μ χ₁ / χlo` times the
increase of `E`. -/
theorem W_upper_dip {W W' χ c₂ c₃ d₂ e E : ℝ → ℝ} {a b μ L χ₁ C₂ C₃ χlo δ₂ : ℝ}
    (hWc : ContinuousOn W (Icc a b)) (hW : ∀ τ ∈ Ioo a b, HasDerivAt W (W' τ) τ)
    (hM2 : ∀ τ ∈ Ioo a b, W' τ = c₂ τ * (1 + μ * c₃ τ * L * χ₁ * e τ) / χ τ + d₂ τ)
    (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hχ₁ : 0 ≤ χ₁)
    (hc₂ : ∀ τ ∈ Ioo a b, c₂ τ ∈ Icc 0 C₂) (hc₃ : ∀ τ ∈ Ioo a b, c₃ τ ∈ Icc 0 C₃)
    (he : ∀ τ ∈ Ioo a b, 0 ≤ e τ)
    (hEc : ContinuousOn E (Icc a b)) (hE : ∀ τ ∈ Ioo a b, HasDerivAt E (L * e τ) τ)
    (hχlo : 0 < χlo) (hχ : ∀ τ ∈ Ioo a b, χlo ≤ χ τ) (hd₂ : ∀ τ ∈ Ioo a b, |d₂ τ| ≤ δ₂) :
    ∀ τ ∈ Icc a b,
      W τ ≤ W a + (C₂ / χlo + δ₂) * (τ - a) + C₂ * C₃ * μ * χ₁ / χlo * (E τ - E a) := by
  set G : ℝ → ℝ := fun τ ↦ (C₂ / χlo + δ₂) * τ + C₂ * C₃ * μ * χ₁ / χlo * E τ with hG
  have hGc : ContinuousOn G (Icc a b) := by fun_prop
  have hGd : ∀ τ ∈ Ioo a b, HasDerivAt G ((C₂ / χlo + δ₂) * 1 + C₂ * C₃ * μ * χ₁ / χlo * (L * e τ))
      τ := by
    intro τ hτ
    exact ((hasDerivAt_id τ).const_mul (C₂ / χlo + δ₂)).add ((hE τ hτ).const_mul _)
  have hle : ∀ τ ∈ Ioo a b, W' τ ≤ (C₂ / χlo + δ₂) * 1 + C₂ * C₃ * μ * χ₁ / χlo * (L * e τ) := by
    intro τ hτ
    rw [hM2 τ hτ]
    obtain ⟨hc₂0, hc₂C⟩ := hc₂ τ hτ
    obtain ⟨hc₃0, hc₃C⟩ := hc₃ τ hτ
    have hχτ : 0 < χ τ := hχlo.trans_le (hχ τ hτ)
    have heτ := he τ hτ
    have hg0 : 0 ≤ 1 + μ * c₃ τ * L * χ₁ * e τ := by positivity
    have h1 : c₂ τ * (1 + μ * c₃ τ * L * χ₁ * e τ) / χ τ ≤ C₂ * (1 + μ * c₃ τ * L * χ₁ * e τ) / χlo
        := by
      calc c₂ τ * (1 + μ * c₃ τ * L * χ₁ * e τ) / χ τ
          ≤ C₂ * (1 + μ * c₃ τ * L * χ₁ * e τ) / χ τ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂C hg0) hχτ.le
        _ ≤ C₂ * (1 + μ * c₃ τ * L * χ₁ * e τ) / χlo :=
            div_le_div_of_nonneg_left (mul_nonneg (hc₂0.trans hc₂C) hg0) hχlo (hχ τ hτ)
    have h2 : C₂ * (1 + μ * c₃ τ * L * χ₁ * e τ) / χlo ≤ C₂ * (1 + μ * C₃ * L * χ₁ * e τ) / χlo :=
        by
      apply div_le_div_of_nonneg_right _ hχlo.le
      apply mul_le_mul_of_nonneg_left _ (hc₂0.trans hc₂C)
      have : μ * c₃ τ * L * χ₁ * e τ ≤ μ * C₃ * L * χ₁ * e τ := by
        have : 0 ≤ μ * L * χ₁ * e τ := by positivity
        nlinarith
      linarith
    have h3 := (abs_le.1 (hd₂ τ hτ)).2
    have h4 : C₂ * (1 + μ * C₃ * L * χ₁ * e τ) / χlo =
        C₂ / χlo + C₂ * C₃ * μ * χ₁ / χlo * (L * e τ) := by ring
    linarith
  intro τ hτ
  have := sub_le_sub_of_deriv_le hWc hGc hW hGd hle τ hτ
  simp only [hG] at this
  linarith

/-- The dip bound on `W` with the total increase of `E` bounded by `Etot`. -/
private theorem W_upper_dip_const {W W' χ c₂ c₃ d₂ e E : ℝ → ℝ} {a b μ L χ₁ C₂ C₃ χlo δ₂ Etot : ℝ}
    (hWc : ContinuousOn W (Icc a b)) (hW : ∀ τ ∈ Ioo a b, HasDerivAt W (W' τ) τ)
    (hM2 : ∀ τ ∈ Ioo a b, W' τ = c₂ τ * (1 + μ * c₃ τ * L * χ₁ * e τ) / χ τ + d₂ τ)
    (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hχ₁ : 0 ≤ χ₁)
    (hc₂ : ∀ τ ∈ Ioo a b, c₂ τ ∈ Icc 0 C₂) (hc₃ : ∀ τ ∈ Ioo a b, c₃ τ ∈ Icc 0 C₃)
    (he : ∀ τ ∈ Ioo a b, 0 ≤ e τ)
    (hEc : ContinuousOn E (Icc a b)) (hE : ∀ τ ∈ Ioo a b, HasDerivAt E (L * e τ) τ)
    (hEtot : ∀ τ ∈ Icc a b, E τ - E a ≤ Etot)
    (hχlo : 0 < χlo) (hχ : ∀ τ ∈ Ioo a b, χlo ≤ χ τ) (hd₂ : ∀ τ ∈ Ioo a b, |d₂ τ| ≤ δ₂)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hδ₂ : 0 ≤ δ₂) :
    ∀ τ ∈ Icc a b, W τ ≤ W a + (C₂ / χlo + δ₂) * (b - a) + C₂ * C₃ * μ * χ₁ / χlo * Etot := by
  intro τ hτ
  have h1 := W_upper_dip hWc hW hM2 hμ hL hχ₁ hc₂ hc₃ he hEc hE hχlo hχ hd₂ τ hτ
  have hA : 0 ≤ C₂ / χlo + δ₂ := by positivity
  have hB : 0 ≤ C₂ * C₃ * μ * χ₁ / χlo := by positivity
  have h2 : (C₂ / χlo + δ₂) * (τ - a) ≤ (C₂ / χlo + δ₂) * (b - a) :=
    mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hA
  have h3 : C₂ * C₃ * μ * χ₁ / χlo * (E τ - E a) ≤ C₂ * C₃ * μ * χ₁ / χlo * Etot :=
    mul_le_mul_of_nonneg_left (hEtot τ hτ) hB
  linarith

/-- During the dip, `W` stays between `W a` and `Whid`, `χ` stays above `χlod` and rises at most
linearly. -/
private theorem dip_chain {χ χ' W W' c₁ c₂ c₃ d₁ d₂ e E : ℝ → ℝ}
    {a b ℓ μ L χ₁ C₁ C₂ C₃ c₂lo δ₁ δ₂ χhi Etot wT WT χTlo χlod Whid : ℝ}
    (hab : b - a ≤ ℓ)
    (hχc : ContinuousOn χ (Icc a b)) (hχd : ∀ τ ∈ Ioo a b, HasDerivAt χ (χ' τ) τ)
    (hWc : ContinuousOn W (Icc a b)) (hWd : ∀ τ ∈ Ioo a b, HasDerivAt W (W' τ) τ)
    (hM1 : ∀ τ ∈ Ioo a b, χ' τ = c₁ τ * W τ + d₁ τ)
    (hM2 : ∀ τ ∈ Ioo a b, W' τ = c₂ τ * (1 + μ * c₃ τ * L * χ₁ * e τ) / χ τ + d₂ τ)
    (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hχ₁ : 0 ≤ χ₁)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hc₂lo : 0 ≤ c₂lo)
    (hc₁ : ∀ τ ∈ Ioo a b, c₁ τ ∈ Icc 0 C₁) (hd₁ : ∀ τ ∈ Ioo a b, |d₁ τ| ≤ δ₁)
    (hc₂ : ∀ τ ∈ Ioo a b, c₂ τ ∈ Icc c₂lo C₂) (hd₂ : ∀ τ ∈ Ioo a b, |d₂ τ| ≤ δ₂)
    (hc₃ : ∀ τ ∈ Ioo a b, c₃ τ ∈ Icc 0 C₃) (he : ∀ τ ∈ Ioo a b, 0 ≤ e τ)
    (hEc : ContinuousOn E (Icc a b)) (hE : ∀ τ ∈ Ioo a b, HasDerivAt E (L * e τ) τ)
    (hEtot : ∀ τ ∈ Icc a b, E τ - E a ≤ Etot)
    (hχas : ∀ τ ∈ Ioo a b, 0 < χ τ ∧ χ τ ≤ χhi) (hrel : δ₂ ≤ c₂lo / χhi)
    (hwT : 0 ≤ wT) (hWTlo : -wT ≤ W a) (hWThi : W a ≤ WT) (hχT : χTlo ≤ χ a)
    (hχlod : 0 < χlod) (hχlod_le : χlod ≤ χTlo - (C₁ * wT + δ₁) * ℓ)
    (hWhid : WT + (C₂ / χlod + δ₂) * ℓ + C₂ * C₃ * μ * χ₁ / χlod * Etot ≤ Whid)
    (hWhid0 : 0 ≤ Whid) :
    ∀ τ ∈ Icc a b,
      W a ≤ W τ ∧ χlod ≤ χ τ ∧ W τ ≤ Whid ∧ χ τ ≤ χ a + (C₁ * Whid + δ₁) * (τ - a) := by
  have hc₂lo' : ∀ τ ∈ Ioo a b, c₂lo ≤ c₂ τ := fun τ hτ ↦ (hc₂ τ hτ).1
  have hc₂' : ∀ τ ∈ Ioo a b, c₂ τ ∈ Icc 0 C₂ := fun τ hτ ↦ ⟨hc₂lo.trans (hc₂ τ hτ).1, (hc₂ τ hτ).2⟩
  have hc₃' : ∀ τ ∈ Ioo a b, 0 ≤ c₃ τ := fun τ hτ ↦ (hc₃ τ hτ).1
  obtain ⟨_, hC10⟩ := W_monotone_dip hWc hWd hM2 hμ hL hχ₁ hc₃' he hc₂lo hc₂lo' hχas hd₂ hrel
  have hC12lo : ∀ τ ∈ Icc a b, χlod ≤ χ τ := by
    intro τ hτ
    have h := chi_lower hχc hχd hM1 hc₁ hd₁ hwT
      (fun s hs ↦ hWTlo.trans (hC10 s (Ioo_subset_Icc_self hs))) τ hτ
    have h1 : (C₁ * wT + δ₁) * (τ - a) ≤ (C₁ * wT + δ₁) * ℓ :=
      mul_le_mul_of_nonneg_left (by linarith [hτ.2]) (by positivity)
    linarith
  have hC11 : ∀ τ ∈ Icc a b, W τ ≤ Whid := by
    intro τ hτ
    have h := W_upper_dip_const hWc hWd hM2 hμ hL hχ₁ hc₂' hc₃ he hEc hE hEtot hχlod
      (fun s hs ↦ hC12lo s (Ioo_subset_Icc_self hs)) hd₂ hC₂ hC₃ hδ₂ τ hτ
    have hcoef : 0 ≤ C₂ / χlod + δ₂ := by positivity
    have h1 : (C₂ / χlod + δ₂) * (b - a) ≤ (C₂ / χlod + δ₂) * ℓ := mul_le_mul_of_nonneg_left hab
        hcoef
    linarith
  have hC12hi : ∀ τ ∈ Icc a b, χ τ ≤ χ a + (C₁ * Whid + δ₁) * (τ - a) :=
    chi_upper_linear hχc hχd hM1 hc₁ hd₁ hWhid0 (fun s hs ↦ hC11 s (Ioo_subset_Icc_self hs))
  intro τ hτ
  exact ⟨hC10 τ hτ, hC12lo τ hτ, hC11 τ hτ, hC12hi τ hτ⟩

/-- Over the whole steer on the clock, the ramp and dip estimates give `-wT ≤ W ≤ Whid`, `χ ≥ χlod`
and `χ ≤ χThi + (C₁ Whid + δ₁) ℓ`. -/
theorem steer_chiW_chain {χ χ' W W' c₁ c₂ c₃ d₁ d₂ d₃ η e E : ℝ → ℝ}
    {a T c ℓ μ L χ₁ C₁ C₂ C₃ c₂lo δ₁ δ₂ δ₃ χloA χhiA Etot w₀ wT WT χTlo χThi χlod Whid : ℝ}
    (haT : a ≤ T) (hc : c ≤ T + ℓ)
    (hχc : ContinuousOn χ (Icc a c)) (hχd : ∀ τ ∈ Ioo a c, HasDerivAt χ (χ' τ) τ)
    (hWc : ContinuousOn W (Icc a c)) (hWd : ∀ τ ∈ Ioo a c, HasDerivAt W (W' τ) τ)
    (hM1 : ∀ τ ∈ Ioo a c, χ' τ = c₁ τ * W τ + d₁ τ)
    (hM2r : ∀ τ ∈ Ioo a c, τ < T → W' τ = c₂ τ * (η τ + d₃ τ * (1 - η τ)) / χ τ + d₂ τ)
    (hM2d : ∀ τ ∈ Ioo a c, T < τ → W' τ = c₂ τ * (1 + μ * c₃ τ * L * χ₁ * e τ) / χ τ + d₂ τ)
    (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hχ₁ : 0 ≤ χ₁)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ₃ : 0 ≤ δ₃)
    (hc₂lo : 0 ≤ c₂lo)
    (hc₁ : ∀ τ ∈ Ioo a c, c₁ τ ∈ Icc 0 C₁) (hd₁ : ∀ τ ∈ Ioo a c, |d₁ τ| ≤ δ₁)
    (hc₂ : ∀ τ ∈ Ioo a c, c₂ τ ∈ Icc 0 C₂) (hc₂d : ∀ τ ∈ Ioo a c, T < τ → c₂lo ≤ c₂ τ)
    (hd₂ : ∀ τ ∈ Ioo a c, |d₂ τ| ≤ δ₂)
    (hη : ∀ τ ∈ Ioo a c, τ < T → η τ ∈ Icc (0 : ℝ) 1) (hd₃ : ∀ τ ∈ Ioo a c, τ < T → |d₃ τ| ≤ δ₃)
    (hc₃ : ∀ τ ∈ Ioo a c, T < τ → c₃ τ ∈ Icc 0 C₃) (he : ∀ τ ∈ Ioo a c, T < τ → 0 ≤ e τ)
    (hEc : ContinuousOn E (Icc T c)) (hE : ∀ τ ∈ Ioo T c, HasDerivAt E (L * e τ) τ)
    (hEtot : ∀ τ ∈ Icc T c, E τ - E T ≤ Etot) (hEtot0 : 0 ≤ Etot)
    (hχloA : 0 < χloA) (hχas : ∀ τ ∈ Ioo a c, χloA ≤ χ τ ∧ χ τ ≤ χhiA) (hrel : δ₂ ≤ c₂lo / χhiA)
    (hχa : χ a = χ₁) (hWa : |W a| ≤ w₀)
    (hwT : w₀ + (C₂ * δ₃ / χloA + δ₂) * (T - a) ≤ wT)
    (hWT : w₀ + (C₂ * (1 + δ₃) / χTlo + δ₂) * (T - a) ≤ WT)
    (hχTlo : χTlo ≤ χ₁ - (C₁ * wT + δ₁) * (T - a)) (hχTlo0 : 0 < χTlo)
    (hχThi : χ₁ + (C₁ * w₀ + δ₁) * (T - a) + C₁ * (C₂ * (1 + δ₃) / χTlo + δ₂) * (T - a) ^ 2 / 2 ≤
        χThi)
    (hχlod : 0 < χlod) (hℓ : 0 ≤ ℓ) (hχlod_le : χlod ≤ χTlo - (C₁ * wT + δ₁) * ℓ)
    (hWhid : WT + (C₂ / χlod + δ₂) * ℓ + C₂ * C₃ * μ * χ₁ / χlod * Etot ≤ Whid) :
    ∀ τ ∈ Icc a c,
      -wT ≤ W τ ∧ χlod ≤ χ τ ∧ W τ ≤ Whid ∧ χ τ ≤ χThi + (C₁ * Whid + δ₁) * ℓ := by
  have hw₀ : 0 ≤ w₀ := (abs_nonneg _).trans hWa
  obtain ⟨hWalo, hWahi⟩ := abs_le.1 hWa
  set e₁ : ℝ := C₂ * δ₃ / χloA + δ₂ with he₁
  have he₁0 : 0 ≤ e₁ := by positivity
  set A : ℝ := C₂ * (1 + δ₃) / χTlo + δ₂ with hA
  have hA0 : 0 ≤ A := by positivity
  have hwT0 : 0 ≤ wT := le_trans (by positivity) hwT
  have hWT0 : 0 ≤ WT := le_trans (by positivity) hWT
  have hχlod_leT : χlod ≤ χTlo := by
    have : 0 ≤ (C₁ * wT + δ₁) * ℓ := by positivity
    linarith
  have hWhid0 : 0 ≤ Whid := by
    have : 0 ≤ (C₂ / χlod + δ₂) * ℓ + C₂ * C₃ * μ * χ₁ / χlod * Etot := by positivity
    linarith
  have hWT_le_Whid : WT ≤ Whid := by
    have : 0 ≤ (C₂ / χlod + δ₂) * ℓ + C₂ * C₃ * μ * χ₁ / χlod * Etot := by positivity
    linarith
  have htail0 : 0 ≤ (C₁ * Whid + δ₁) * ℓ := by positivity
  set r : ℝ := min T c
  have hrT : r ≤ T := min_le_left _ _
  have hrc : r ≤ c := min_le_right _ _
  have hsubI : Icc a r ⊆ Icc a c := Icc_subset_Icc le_rfl hrc
  have hsubO : Ioo a r ⊆ Ioo a c := Ioo_subset_Ioo le_rfl hrc
  have hltT : ∀ τ ∈ Ioo a r, τ < T := fun τ hτ ↦ lt_of_lt_of_le hτ.2 hrT
  have hχas_r : ∀ τ ∈ Ioo a r, χloA ≤ χ τ := fun τ hτ ↦ (hχas τ (hsubO hτ)).1
  have hM2_r : ∀ τ ∈ Ioo a r, W' τ = c₂ τ * (η τ + d₃ τ * (1 - η τ)) / χ τ + d₂ τ :=
    fun τ hτ ↦ hM2r τ (hsubO hτ) (hltT τ hτ)
  have hη_r : ∀ τ ∈ Ioo a r, η τ ∈ Icc (0 : ℝ) 1 := fun τ hτ ↦ hη τ (hsubO hτ) (hltT τ hτ)
  have hd₃_r : ∀ τ ∈ Ioo a r, |d₃ τ| ≤ δ₃ := fun τ hτ ↦ hd₃ τ (hsubO hτ) (hltT τ hτ)
  have hc₂_r : ∀ τ ∈ Ioo a r, c₂ τ ∈ Icc 0 C₂ := fun τ hτ ↦ hc₂ τ (hsubO hτ)
  have hd₂_r : ∀ τ ∈ Ioo a r, |d₂ τ| ≤ δ₂ := fun τ hτ ↦ hd₂ τ (hsubO hτ)
  have hc₁_r : ∀ τ ∈ Ioo a r, c₁ τ ∈ Icc 0 C₁ := fun τ hτ ↦ hc₁ τ (hsubO hτ)
  have hd₁_r : ∀ τ ∈ Ioo a r, |d₁ τ| ≤ δ₁ := fun τ hτ ↦ hd₁ τ (hsubO hτ)
  have hM1_r : ∀ τ ∈ Ioo a r, χ' τ = c₁ τ * W τ + d₁ τ := fun τ hτ ↦ hM1 τ (hsubO hτ)
  have hχd_r : ∀ τ ∈ Ioo a r, HasDerivAt χ (χ' τ) τ := fun τ hτ ↦ hχd τ (hsubO hτ)
  have hWd_r : ∀ τ ∈ Ioo a r, HasDerivAt W (W' τ) τ := fun τ hτ ↦ hWd τ (hsubO hτ)
  have hR1 : ∀ τ ∈ Icc a r, -wT ≤ W τ := by
    intro τ hτ
    have h := W_lower_ramp (hWc.mono hsubI) hWd_r hM2_r hη_r hd₃_r hc₂_r hd₂_r hχloA hχas_r τ hτ
    rw [← he₁] at h
    have hτT : τ - a ≤ T - a := by linarith only [hτ.2, hrT]
    have h1 : e₁ * (τ - a) ≤ e₁ * (T - a) := mul_le_mul_of_nonneg_left hτT he₁0
    linarith only [h, h1, hwT, hWalo]
  have hR2 : ∀ τ ∈ Icc a r, χTlo ≤ χ τ := by
    intro τ hτ
    have h := chi_lower (hχc.mono hsubI) hχd_r hM1_r hc₁_r hd₁_r hwT0
      (fun s hs ↦ hR1 s (Ioo_subset_Icc_self hs)) τ hτ
    have hτT : τ - a ≤ T - a := by linarith only [hτ.2, hrT]
    have hco : 0 ≤ C₁ * wT + δ₁ := by positivity
    have h1 : (C₁ * wT + δ₁) * (τ - a) ≤ (C₁ * wT + δ₁) * (T - a) :=
      mul_le_mul_of_nonneg_left hτT hco
    rw [hχa] at h
    linarith only [h, h1, hχTlo]
  have hR3 : ∀ τ ∈ Icc a r, W τ ≤ w₀ + A * (τ - a) := by
    intro τ hτ
    have h := W_upper_ramp (hWc.mono hsubI) hWd_r hM2_r hη_r hd₃_r hc₂_r hd₂_r hχTlo0
      (fun s hs ↦ hR2 s (Ioo_subset_Icc_self hs)) τ hτ
    rw [← hA] at h
    linarith only [h, hWahi]
  have hR3' : ∀ τ ∈ Icc a r, W τ ≤ WT := by
    intro τ hτ
    have hτT : τ - a ≤ T - a := by linarith only [hτ.2, hrT]
    have h1 : A * (τ - a) ≤ A * (T - a) := mul_le_mul_of_nonneg_left hτT hA0
    linarith only [hR3 τ hτ, h1, hWT]
  have hR4 : ∀ τ ∈ Icc a r, χ τ ≤ χThi := by
    intro τ hτ
    have h := chi_upper_ramp (hχc.mono hsubI) hχd_r hM1_r hc₁_r hd₁_r hw₀ hA0
      (fun s hs ↦ hR3 s (Ioo_subset_Icc_self hs)) τ hτ
    rw [hχa] at h
    have hτa : 0 ≤ τ - a := by linarith only [hτ.1]
    have hτT : τ - a ≤ T - a := by linarith only [hτ.2, hrT]
    have hco : 0 ≤ C₁ * w₀ + δ₁ := by positivity
    have h1 : (C₁ * w₀ + δ₁) * (τ - a) ≤ (C₁ * w₀ + δ₁) * (T - a) :=
      mul_le_mul_of_nonneg_left hτT hco
    have h2 : C₁ * A * (τ - a) ^ 2 / 2 ≤ C₁ * A * (T - a) ^ 2 / 2 := by
      have hsq : (τ - a) ^ 2 ≤ (T - a) ^ 2 := pow_le_pow_left₀ hτa hτT 2
      have hCA : 0 ≤ C₁ * A := mul_nonneg hC₁ hA0
      have h3 := mul_le_mul_of_nonneg_left hsq hCA
      linarith only [h3]
    linarith only [h, h1, h2, hχThi]
  intro τ hτ
  rcases le_or_gt τ T with hτT | hτT
  · have hτr : τ ∈ Icc a r := ⟨hτ.1, le_min hτT hτ.2⟩
    refine ⟨hR1 τ hτr, hχlod_leT.trans (hR2 τ hτr), (hR3' τ hτr).trans hWT_le_Whid, ?_⟩
    linarith only [hR4 τ hτr, htail0]
  · have hTc : T < c := lt_of_lt_of_le hτT hτ.2
    have hrT' : r = T := min_eq_left hTc.le
    have hTmem : T ∈ Icc a r := ⟨haT, hrT'.ge⟩
    have hsubI' : Icc T c ⊆ Icc a c := Icc_subset_Icc haT le_rfl
    have hsubO' : Ioo T c ⊆ Ioo a c := Ioo_subset_Ioo haT le_rfl
    have hgtT : ∀ s ∈ Ioo T c, T < s := fun s hs ↦ hs.1
    have hD := dip_chain (a := T) (b := c) (ℓ := ℓ) (by linarith only [hc])
      (hχc.mono hsubI') (fun s hs ↦ hχd s (hsubO' hs))
      (hWc.mono hsubI') (fun s hs ↦ hWd s (hsubO' hs))
      (fun s hs ↦ hM1 s (hsubO' hs)) (fun s hs ↦ hM2d s (hsubO' hs) (hgtT s hs))
      hμ hL hχ₁ hC₁ hC₂ hC₃ hδ₁ hδ₂ hc₂lo
      (fun s hs ↦ hc₁ s (hsubO' hs)) (fun s hs ↦ hd₁ s (hsubO' hs))
      (fun s hs ↦ ⟨hc₂d s (hsubO' hs) (hgtT s hs), (hc₂ s (hsubO' hs)).2⟩)
      (fun s hs ↦ hd₂ s (hsubO' hs))
      (fun s hs ↦ hc₃ s (hsubO' hs) (hgtT s hs)) (fun s hs ↦ he s (hsubO' hs) (hgtT s hs))
      hEc hE hEtot
      (fun s hs ↦ ⟨hχloA.trans_le (hχas s (hsubO' hs)).1, (hχas s (hsubO' hs)).2⟩) hrel
      hwT0 (hR1 T hTmem) (hR3' T hTmem) (hR2 T hTmem) hχlod hχlod_le hWhid hWhid0
      τ ⟨hτT.le, hτ.2⟩
    obtain ⟨h10, h12lo, h11, h12hi⟩ := hD
    refine ⟨(hR1 T hTmem).trans h10, h12lo, h11, ?_⟩
    have hco : 0 ≤ C₁ * Whid + δ₁ := by positivity
    have h1 : (C₁ * Whid + δ₁) * (τ - T) ≤ (C₁ * Whid + δ₁) * ℓ :=
      mul_le_mul_of_nonneg_left (by linarith only [hτ.2, hc]) hco
    linarith only [hR4 T hTmem, h12hi, h1]

/-- The same windows for `W` and `χ` in the original time on `[t₁, c]`. -/
theorem steer_chiW_chain_t {χ χ' W W' c₁ c₂ c₃ d₁ d₂ d₃ η e E : ℝ → ℝ}
    {t₁ c Γ T ℓ μ L χ₁ C₁ C₂ C₃ c₂lo δ₁ δ₂ δ₃ χloA χhiA Etot w₀ wT WT χTlo χThi χlod Whid : ℝ}
    (hΓ : 0 < Γ) (hT : 0 ≤ T) (hcℓ : Γ * (c - t₁) ≤ T + ℓ)
    (hχc : ContinuousOn χ (Icc t₁ c)) (hχd : ∀ t ∈ Ioo t₁ c, HasDerivAt χ (χ' t) t)
    (hWc : ContinuousOn W (Icc t₁ c)) (hWd : ∀ t ∈ Ioo t₁ c, HasDerivAt W (W' t) t)
    (hM1 : ∀ t ∈ Ioo t₁ c, χ' t = Γ * (c₁ t * W t + d₁ t))
    (hM2r : ∀ t ∈ Ioo t₁ c, t < t₁ + T / Γ →
      W' t = Γ * (c₂ t * (η t + d₃ t * (1 - η t)) / χ t + d₂ t))
    (hM2d : ∀ t ∈ Ioo t₁ c, t₁ + T / Γ < t →
      W' t = Γ * (c₂ t * (1 + μ * c₃ t * L * χ₁ * e t) / χ t + d₂ t))
    (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hχ₁ : 0 ≤ χ₁)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ₃ : 0 ≤ δ₃)
    (hc₂lo : 0 ≤ c₂lo)
    (hc₁ : ∀ t ∈ Ioo t₁ c, c₁ t ∈ Icc 0 C₁) (hd₁ : ∀ t ∈ Ioo t₁ c, |d₁ t| ≤ δ₁)
    (hc₂ : ∀ t ∈ Ioo t₁ c, c₂ t ∈ Icc 0 C₂) (hc₂d : ∀ t ∈ Ioo t₁ c, t₁ + T / Γ < t → c₂lo ≤ c₂ t)
    (hd₂ : ∀ t ∈ Ioo t₁ c, |d₂ t| ≤ δ₂)
    (hη : ∀ t ∈ Ioo t₁ c, t < t₁ + T / Γ → η t ∈ Icc (0 : ℝ) 1)
    (hd₃ : ∀ t ∈ Ioo t₁ c, t < t₁ + T / Γ → |d₃ t| ≤ δ₃)
    (hc₃ : ∀ t ∈ Ioo t₁ c, t₁ + T / Γ < t → c₃ t ∈ Icc 0 C₃)
    (he : ∀ t ∈ Ioo t₁ c, t₁ + T / Γ < t → 0 ≤ e t)
    (hEc : ContinuousOn E (Icc (t₁ + T / Γ) c))
    (hE : ∀ t ∈ Ioo (t₁ + T / Γ) c, HasDerivAt E (Γ * (L * e t)) t)
    (hEtot : ∀ t ∈ Icc (t₁ + T / Γ) c, E t - E (t₁ + T / Γ) ≤ Etot) (hEtot0 : 0 ≤ Etot)
    (hχloA : 0 < χloA) (hχas : ∀ t ∈ Ioo t₁ c, χloA ≤ χ t ∧ χ t ≤ χhiA) (hrel : δ₂ ≤ c₂lo / χhiA)
    (hχa : χ t₁ = χ₁) (hWa : |W t₁| ≤ w₀)
    (hwT : w₀ + (C₂ * δ₃ / χloA + δ₂) * T ≤ wT)
    (hWT : w₀ + (C₂ * (1 + δ₃) / χTlo + δ₂) * T ≤ WT)
    (hχTlo : χTlo ≤ χ₁ - (C₁ * wT + δ₁) * T) (hχTlo0 : 0 < χTlo)
    (hχThi : χ₁ + (C₁ * w₀ + δ₁) * T + C₁ * (C₂ * (1 + δ₃) / χTlo + δ₂) * T ^ 2 / 2 ≤ χThi)
    (hχlod : 0 < χlod) (hℓ : 0 ≤ ℓ) (hχlod_le : χlod ≤ χTlo - (C₁ * wT + δ₁) * ℓ)
    (hWhid : WT + (C₂ / χlod + δ₂) * ℓ + C₂ * C₃ * μ * χ₁ / χlod * Etot ≤ Whid) :
    ∀ t ∈ Icc t₁ c, -wT ≤ W t ∧ χlod ≤ χ t ∧ W t ≤ Whid ∧ χ t ≤ χThi + (C₁ * Whid + δ₁) * ℓ := by
  set b : ℝ := Γ * (c - t₁) with hb
  have hI : ∀ σ ∈ Ioo 0 b, t₁ + σ / Γ ∈ Ioo t₁ c := fun σ hσ ↦ timeOf_mem_Ioo hΓ hσ
  have hlt : ∀ σ : ℝ, σ < T → t₁ + σ / Γ < t₁ + T / Γ := fun σ h ↦ by
    have := div_lt_div_of_pos_right h hΓ; linarith
  have hgt : ∀ σ : ℝ, T < σ → t₁ + T / Γ < t₁ + σ / Γ := fun σ h ↦ by
    have := div_lt_div_of_pos_right h hΓ; linarith
  have hTmap : ∀ σ ∈ Icc T b, t₁ + σ / Γ ∈ Icc (t₁ + T / Γ) c := by
    intro σ hσ
    refine ⟨by have := div_le_div_of_nonneg_right hσ.1 hΓ.le; linarith, ?_⟩
    have : σ / Γ ≤ c - t₁ := by rw [div_le_iff₀ hΓ]; linarith [hσ.2]
    linarith
  have hTmapo : ∀ σ ∈ Ioo T b, t₁ + σ / Γ ∈ Ioo (t₁ + T / Γ) c := by grind
  have key := steer_chiW_chain (a := 0) (T := T) (c := b) (ℓ := ℓ)
    (χ := fun σ ↦ χ (t₁ + σ / Γ))
    (χ' := fun σ ↦ c₁ (t₁ + σ / Γ) * W (t₁ + σ / Γ) + d₁ (t₁ + σ / Γ))
    (W := fun σ ↦ W (t₁ + σ / Γ))
    (W' := fun σ ↦ W' (t₁ + σ / Γ) / Γ)
    (c₁ := fun σ ↦ c₁ (t₁ + σ / Γ)) (c₂ := fun σ ↦ c₂ (t₁ + σ / Γ))
    (c₃ := fun σ ↦ c₃ (t₁ + σ / Γ))
    (d₁ := fun σ ↦ d₁ (t₁ + σ / Γ)) (d₂ := fun σ ↦ d₂ (t₁ + σ / Γ))
    (d₃ := fun σ ↦ d₃ (t₁ + σ / Γ)) (η := fun σ ↦ η (t₁ + σ / Γ))
    (e := fun σ ↦ e (t₁ + σ / Γ)) (E := fun σ ↦ E (t₁ + σ / Γ))
    (μ := μ) (L := L) (χ₁ := χ₁) (C₁ := C₁) (C₂ := C₂) (C₃ := C₃) (c₂lo := c₂lo)
    (δ₁ := δ₁) (δ₂ := δ₂) (δ₃ := δ₃) (χloA := χloA) (χhiA := χhiA) (Etot := Etot) (w₀ := w₀)
    (wT := wT) (WT := WT) (χTlo := χTlo) (χThi := χThi) (χlod := χlod) (Whid := Whid)
    hT (by simp only [hb]; linarith) (continuousOn_rescale hΓ hχc) ?_ (continuousOn_rescale hΓ hWc)
    ?_ (fun _ _ ↦ rfl) ?_ ?_ hμ hL hχ₁ hC₁ hC₂ hC₃ hδ₁ hδ₂ hδ₃ hc₂lo
    (fun σ hσ ↦ hc₁ _ (hI σ hσ)) (fun σ hσ ↦ hd₁ _ (hI σ hσ)) (fun σ hσ ↦ hc₂ _ (hI σ hσ))
    (fun σ hσ h ↦ hc₂d _ (hI σ hσ) (hgt σ h)) (fun σ hσ ↦ hd₂ _ (hI σ hσ))
    (fun σ hσ h ↦ hη _ (hI σ hσ) (hlt σ h)) (fun σ hσ h ↦ hd₃ _ (hI σ hσ) (hlt σ h))
    (fun σ hσ h ↦ hc₃ _ (hI σ hσ) (hgt σ h)) (fun σ hσ h ↦ he _ (hI σ hσ) (hgt σ h))
    (hEc.comp (by fun_prop) hTmap) ?_ (fun σ hσ ↦ hEtot _ (hTmap σ hσ)) hEtot0
    hχloA (fun σ hσ ↦ hχas _ (hI σ hσ)) hrel (by simpa using hχa) (by simpa using hWa)
    (by simpa using hwT) (by simpa using hWT) (by simpa using hχTlo) hχTlo0
    (by simpa using hχThi)
    hχlod hℓ hχlod_le hWhid
  · intro t ht
    have hmem : Γ * (t - t₁) ∈ Icc 0 b :=
      ⟨mul_nonneg hΓ.le (by linarith [ht.1]), mul_le_mul_of_nonneg_left (by linarith [ht.2]) hΓ.le⟩
    have heq : t₁ + Γ * (t - t₁) / Γ = t := by field_simp; ring
    have := key _ hmem
    simp only [heq] at this
    exact this
  · intro σ hσ
    have h := hasDerivAt_rescale (t₁ := t₁) (Γ := Γ) (τ := σ) (hχd _ (hI σ hσ))
    rw [hM1 _ (hI σ hσ), mul_div_cancel_left₀ _ hΓ.ne'] at h
    exact h
  · intro σ hσ
    exact hasDerivAt_rescale (t₁ := t₁) (Γ := Γ) (τ := σ) (hWd _ (hI σ hσ))
  · intro σ hσ h
    show W' (t₁ + σ / Γ) / Γ = _
    rw [hM2r _ (hI σ hσ) (hlt σ h), mul_div_cancel_left₀ _ hΓ.ne']
  · intro σ hσ h
    show W' (t₁ + σ / Γ) / Γ = _
    rw [hM2d _ (hI σ hσ) (hgt σ h), mul_div_cancel_left₀ _ hΓ.ne']
  · intro σ hσ
    have h := hasDerivAt_rescale (t₁ := t₁) (Γ := Γ) (τ := σ) (hE _ (hTmapo σ hσ))
    rw [mul_div_cancel_left₀ _ hΓ.ne'] at h
    exact h

end RecoverS
end StageAux
end Skeleton
end AffineCore
