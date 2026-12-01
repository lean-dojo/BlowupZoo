/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import PDE.Analysis.Integration.ParametricIntervalSmooth.Local
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Differentiating under the integral in a parameter

For `Φ(u, x)` of class `C^1` on an open `J × U`, the integral `∫_α^β Φ(u, x) du` has derivative
`∫_α^β ∂_x Φ(u, x) du` (`hasFDerivAt_integral_param`), and it is smooth when `Φ` is
(`contDiffOn_integral_param`). The phase operators `smean` and `sAnti` are such integrals.
-/

public section

noncomputable section
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff Topology

namespace AffineCore.Framework.Cascade

section ParamKernel

/-- Restriction of a linear map on `ℝ × Z` to the second factor. -/
def precompInr (Z E : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E]
    [NormedSpace ℝ E] : ((ℝ × Z) →L[ℝ] E) →L[ℝ] (Z →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ Z (ℝ × Z) E).flip (ContinuousLinearMap.inr ℝ ℝ Z)

/-- `precompInr L v = L (0, v)`. -/
@[simp]
private theorem precompInr_apply {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (ℝ × Z) →L[ℝ] E) (v : Z) : precompInr Z E L v = L ((0 : ℝ), v) := by rfl

/-- `precompInr L` is `L` composed with the inclusion of the second factor. -/
private theorem precompInr_eq_comp {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (ℝ × Z) →L[ℝ] E) : precompInr Z E L = L.comp (ContinuousLinearMap.inr ℝ ℝ Z) := by rfl

/-- Derivative under the integral: `x ↦ ∫_α^β Φ(u, x) du` has derivative the integral of the partial
derivative in `x`. -/
theorem hasFDerivAt_integral_param {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {U : Set Z} (hJ : IsOpen J) (hU : IsOpen U) {α β : ℝ}
    (hαβ : uIcc α β ⊆ J) {Φ : ℝ × Z → E} (hΦ : ContDiffOn ℝ 1 Φ (J ×ˢ U)) {x₀ : Z} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x ↦ ∫ u in α..β, Φ (u, x))
      (∫ u in α..β, precompInr Z E (fderiv ℝ Φ (u, x₀))) x₀ := by
  have hJU : IsOpen (J ×ˢ U) := hJ.prod hU
  have hswap : MapsTo (fun p : Z × ℝ ↦ (p.2, p.1)) (U ×ˢ uIcc α β) (J ×ˢ U) :=
    fun _ hp ↦ ⟨hαβ hp.2, hp.1⟩
  refine PDE.Analysis.hasFDerivAt_intervalIntegral_of_continuousOn hU
    (F := fun x u ↦ Φ (u, x)) (D := fun x u ↦ precompInr Z E (fderiv ℝ Φ (u, x)))
    (hΦ.continuousOn.comp continuous_swap.continuousOn hswap)
    (((precompInr Z E).continuous.comp_continuousOn
      (hΦ.continuousOn_fderiv_of_isOpen hJU le_rfl)).comp continuous_swap.continuousOn hswap)
    (fun x hx u hu ↦ ?_) hx₀
  rw [precompInr_eq_comp]
  exact ((hΦ.contDiffAt (hJU.mem_nhds ⟨hαβ hu, hx⟩)).differentiableAt one_ne_zero).hasFDerivAt.comp
    x ((hasFDerivAt_const u x).prodMk (hasFDerivAt_id x))

/-- Derivative under the integral, as an equality of Fréchet derivatives. -/
private theorem fderiv_integral_param {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {U : Set Z} (hJ : IsOpen J) (hU : IsOpen U) {α β : ℝ}
    (hαβ : uIcc α β ⊆ J) {Φ : ℝ × Z → E} (hΦ : ContDiffOn ℝ 1 Φ (J ×ˢ U)) {x₀ : Z} (hx₀ : x₀ ∈ U) :
    fderiv ℝ (fun x ↦ ∫ u in α..β, Φ (u, x)) x₀ = ∫ u in α..β,
      precompInr Z E (fderiv ℝ Φ (u, x₀)) :=
  (hasFDerivAt_integral_param hJ hU hαβ hΦ hx₀).fderiv

/-- Derivative under the integral applied to a vector `v`: the integral of `∂Φ(u, x₀) (0, v)`. -/
theorem fderiv_integral_param_apply {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {U : Set Z} (hJ : IsOpen J) (hU : IsOpen U) {α β : ℝ}
    (hαβ : uIcc α β ⊆ J) {Φ : ℝ × Z → E} (hΦ : ContDiffOn ℝ 1 Φ (J ×ˢ U)) {x₀ : Z} (hx₀ : x₀ ∈ U)
    (v : Z) :
    fderiv ℝ (fun x ↦ ∫ u in α..β, Φ (u, x)) x₀ v = ∫ u in α..β,
      fderiv ℝ Φ (u, x₀) ((0 : ℝ), v) := by
  rw [fderiv_integral_param hJ hU hαβ hΦ hx₀]
  have hJU : IsOpen (J ×ˢ U) := hJ.prod hU
  have hFc : ContinuousOn (fun z ↦ precompInr Z E (fderiv ℝ Φ z)) (J ×ˢ U) :=
    (precompInr Z E).continuous.comp_continuousOn (hΦ.continuousOn_fderiv_of_isOpen hJU (le_refl _))
  have hslice' : ContinuousOn (fun u ↦ precompInr Z E (fderiv ℝ Φ (u, x₀))) (uIcc α β) :=
    hFc.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu ↦ ⟨hαβ hu, hx₀⟩)
  rw [ContinuousLinearMap.intervalIntegral_apply hslice'.intervalIntegrable]
  simp

/-- The parametric integral of a smooth `Φ` is smooth in the parameter. -/
theorem contDiffOn_integral_param {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {J : Set ℝ} {U : Set Z} (hU : IsOpen U) {α β : ℝ}
    (hαβ : uIcc α β ⊆ J) {Φ : ℝ × Z → E} (hΦ : ContDiffOn ℝ ∞ Φ (J ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ u in α..β, Φ (u, x)) U :=
  PDE.Analysis.contDiffOn_intervalIntegral hU (H := fun p : Z × ℝ ↦ Φ (p.2, p.1))
    (hΦ.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hp ↦ ⟨hαβ hp.2, hp.1⟩)

end ParamKernel

end AffineCore.Framework.Cascade
