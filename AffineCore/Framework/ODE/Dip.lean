/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Framework.ODE.HittingWindow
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
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Comparison lemmas for the dip of the steer

Elementary integral comparisons used in the steer model of Lemma S, where the kick enters as the dip
`-μ L η₂(L (τ - 1))` of the forcing (`SteerSystem.fsteerDip`). They feed
`StageAnalysis.ReducedKickSlopeAntitoneStatement.proof`, part C13 of Lemma 4.15 of the manuscript.

`sub_le_sub_of_deriv_le` compares increments of two functions through their derivatives,
`sub_mul_sub_sub_mul_le_of_le_deriv` turns a lower bound `v' ≥ -μ w - K` into a lower bound on `v`,
and `dip_weight_mem_Icc` says that the partial mass of a probability density supported in `(0, 1)`
lies in `[0, 1]`.
-/

public section

noncomputable section

open Set MeasureTheory intervalIntegral

namespace AffineCore
namespace ODE

/-- If `f' ≤ g'` on `(a, b)` for continuous `f`, `g` with these derivatives, then the increment of
`f` over `[s, t] ⊆ [a, b]` is at most that of `g`. -/
private theorem sub_le_sub_of_deriv_le {f g f' g' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hg : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hle : ∀ t ∈ Ioo a b, f' t ≤ g' t) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) : f t - f s ≤ g t - g s := by
  have hmono : MonotoneOn (fun r ↦ g r - f r) (Icc a b) :=
    BoussinesqBlowup.ReducedSystem.monotoneOn_of_hasDerivAt_nonneg (hgc.sub hfc) (fun r hr ↦
      (hg r hr).sub (hf r hr))
      (fun r hr ↦ by grind)
  have h := hmono hs ht hst
  simp only at h
  linarith

/-- If `v' ≥ -(μ w) - K` on `(a, b)`, where `w` is the derivative of `W`, then
`v t ≥ v s - μ (W t - W s) - K (t - s)` for `a ≤ s ≤ t ≤ b`. -/
theorem sub_mul_sub_sub_mul_le_of_le_deriv {v v' W w : ℝ → ℝ} {a b μ K : ℝ}
    (hvc : ContinuousOn v (Icc a b)) (hWc : ContinuousOn W (Icc a b))
    (hv : ∀ t ∈ Ioo a b, HasDerivAt v (v' t) t) (hW : ∀ t ∈ Ioo a b, HasDerivAt W (w t) t)
    (hge : ∀ t ∈ Ioo a b, -(μ * w t) - K ≤ v' t) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hst : s ≤ t) : v s - μ * (W t - W s) - K * (t - s) ≤ v t := by
  have h := sub_le_sub_of_deriv_le (f := fun r ↦ -(μ * W r) - K * r)
    (f' := fun r ↦ -(μ * w r) - K * 1) (g := v) (g' := v')
    ((continuousOn_const.mul hWc).neg.sub (continuousOn_const.mul continuousOn_id))
    hvc (fun r hr ↦ (((hW r hr).const_mul μ).neg).sub ((hasDerivAt_id r).const_mul K)) hv
    (fun r hr ↦ by
      show -(μ * w r) - K * 1 ≤ v' r
      rw [mul_one]
      exact hge r hr)
    hs ht hst
  linarith

/-- Chain rule for the moving upper limit: `s ↦ ∫_0^{L (s - c)} f` has derivative `L f (L (τ - c))`
at `τ` for continuous `f`. -/
theorem hasDerivAt_integral_comp_affine {f : ℝ → ℝ} (hf : Continuous f) (L c τ : ℝ) :
    HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..(L * (s - c)), f y) (L * f (L * (τ - c))) τ := by
  have h1 : HasDerivAt (fun r ↦ ∫ y in (0 : ℝ)..r, f y) (f (L * (τ - c))) (L * (τ - c)) :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have h2 : HasDerivAt (fun s ↦ L * (s - c)) L τ := by cas
  have h3 := h1.comp τ h2
  have hfun : ((fun r ↦ ∫ y in (0 : ℝ)..r, f y) ∘ fun s ↦ L * (s - c)) =
      fun s ↦ ∫ y in (0 : ℝ)..(L * (s - c)), f y := rfl
  rw [hfun] at h3
  refine h3.congr_deriv ?_
  ring

/-- For a nonnegative continuous `f` supported in `(0, 1)` with total integral `1`, the partial mass
`∫_0^r f` lies in `[0, 1]` for every `r ≥ 0`. -/
theorem dip_weight_mem_Icc {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ y, 0 ≤ f y)
    (hsupp : Function.support f ⊆ Ioo 0 1) (hint : ∫ y, f y = 1) {r : ℝ} (hr : 0 ≤ r) :
    (∫ y in (0 : ℝ)..r, f y) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨intervalIntegral.integral_nonneg hr (fun y _ ↦ hnn y), ?_⟩
  have hcs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (hsupp.trans Ioo_subset_Icc_self)
  have hint' : Integrable f := hf.integrable_of_hasCompactSupport hcs
  rw [← hint, intervalIntegral.integral_of_le hr]
  exact setIntegral_le_integral hint' (Filter.Eventually.of_forall hnn)

end ODE
end AffineCore
