/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Framework.ODE.Mat2Bridge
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
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Conserved quantities of linear matrix flows

Facts about `M' = D M` and `ξ' = -Dᵀ ξ` for 2×2 matrices with trace-free `D`, the flow maps and
covectors of the stage equations. The determinant of `M` is constant (`det_const_of_traceFree`), so
flow maps stay invertible, the wedge product of two transported covectors is constant
(`wedge_const`), and `⟨ξ, M w⟩` is constant (`transpose_apply_transported_const`), which is how
`ζ = M⁻ᵀ p` is recognised along a solution.
-/

public section

noncomputable section

open Set Filter Topology
open BoussinesqBlowup BoussinesqBlowup.Layer BoussinesqBlowup.Tower

namespace AffineCore
namespace ODE

/-- A function with zero derivative on `(a, b)` and continuous on `[a, b]` is constant there. -/
theorem eq_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hfc : ContinuousOn f (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) : ∀ t ∈ Icc a b, f t = f a := by
  intro t ht
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := by
    rw [interior_Icc]; exact fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt
  have hder : ∀ s ∈ interior (Icc a b), deriv f s = 0 := by
    rw [interior_Icc]; exact fun s hs ↦ (hf s hs).deriv
  have h1 := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le (C := 0) hfc hdiff
    (fun s hs ↦ (hder s hs).le) a ⟨le_rfl, ht.1.trans ht.2⟩ t ht ht.1
  have h2 := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (C := 0) hfc hdiff
    (fun s hs ↦ (hder s hs).ge) a ⟨le_rfl, ht.1.trans ht.2⟩ t ht ht.1
  linarith

open Mat2

/-- Columns of a differentiable matrix curve: if `M` has derivative `M'` at `t`, then `s ↦ M s w`
has derivative `M' w`. -/
private theorem hasDerivAt_column {M : ℝ → Mat2} {M' : Mat2} {t : ℝ} (h : HasDerivAt M M' t)
    (w : R2) :
    HasDerivAt (fun s ↦ M s w) (M' w) t := by
  have := h.clm_apply (hasDerivAt_const t w)
  simpa using this

/-- Jacobi's formula in dimension two: if `M' = D M` at `t`, then `det M` has derivative
`tr D · det M`. -/
private theorem hasDerivAt_det {M : ℝ → Mat2} {D : Mat2} {t : ℝ}
    (h : HasDerivAt M (D.comp (M t)) t) :
    HasDerivAt (fun s ↦ Mat2.det (M s)) (Mat2.tr D * Mat2.det (M t)) t := by
  simp only [Mat2.det_eq_det2, Mat2.tr_eq_tr2]
  have h0 := (hasDerivAt_column h (e 0)).hasDerivWithinAt (s := univ)
  have h1 := (hasDerivAt_column h (e 1)).hasDerivWithinAt (s := univ)
  have hd := hasDerivWithinAt_det2 h0 h1
  rw [hasDerivWithinAt_univ] at hd
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at hd
  rw [det2_apply_add_det2_apply] at hd
  exact hd

/-- For `M' = D M` with `tr D = 0` on `(a, b)`, the determinant of `M` is constant on `[a, b]`. -/
theorem det_const_of_traceFree {M : ℝ → Mat2} {D : ℝ → Mat2} {a b : ℝ}
    (hMc : ContinuousOn M (Icc a b)) (hM : ∀ t ∈ Ioo a b, HasDerivAt M ((D t).comp (M t)) t)
    (htr : ∀ t ∈ Ioo a b, Mat2.tr (D t) = 0) : ∀ t ∈ Icc a b, Mat2.det (M t) = Mat2.det (M a) := by
  apply eq_of_hasDerivAt_zero
  · have hcont : Continuous (fun N : Mat2 ↦ Mat2.det N) := by
      unfold Mat2.det Mat2.entry
      fun_prop
    exact hcont.comp_continuousOn hMc
  · intro t ht
    have := hasDerivAt_det (hM t ht)
    rwa [htr t ht, zero_mul] at this

/-- For two covectors transported by `ξ' = -Dᵀ ξ` with trace-free `D`, the wedge `det2 ξ η` is
constant on `[a, b]`. -/
theorem wedge_const {ξ η : ℝ → R2} {D : ℝ → Mat2} {a b : ℝ}
    (hξc : ContinuousOn ξ (Icc a b)) (hηc : ContinuousOn η (Icc a b))
    (hξ : ∀ t ∈ Ioo a b, HasDerivAt ξ (-(Mat2.transpose (D t) (ξ t))) t)
    (hη : ∀ t ∈ Ioo a b, HasDerivAt η (-(Mat2.transpose (D t) (η t))) t)
    (htr : ∀ t ∈ Ioo a b, Mat2.tr (D t) = 0) : ∀ t ∈ Icc a b, det2 (ξ t) (η t) =
      det2 (ξ a) (η a) := by
  apply eq_of_hasDerivAt_zero
  · have hcont : Continuous (fun p : R2 × R2 ↦ det2 p.1 p.2) := by
      unfold det2; fun_prop
    exact hcont.comp_continuousOn (hξc.prodMk hηc)
  · intro t ht
    have hd := hasDerivWithinAt_det2 ((hξ t ht).hasDerivWithinAt (s := univ))
      ((hη t ht).hasDerivWithinAt (s := univ))
    rw [hasDerivWithinAt_univ] at hd
    have key : det2 (-(Mat2.transpose (D t) (ξ t))) (η t) +
        det2 (ξ t) (-(Mat2.transpose (D t) (η t))) = 0 := by
      have h1 := det2_apply_add_det2_apply (-(Mat2.transpose (D t))) (ξ t) (η t)
      have h2 : tr2 (-(Mat2.transpose (D t))) = - tr2 (Mat2.transpose (D t)) := by
        unfold tr2; simp; ring
      have h3 : tr2 (Mat2.transpose (D t)) = tr2 (D t) := tr2_adjoint (D t)
      simp only [neg_apply] at h1
      rw [h1, h2, h3]
      have : tr2 (D t) = 0 := by rw [← Mat2.tr_eq_tr2]; exact htr t ht
      rw [this]; ring
    rwa [key] at hd

/-- For `M' = D M` and `ξ' = -Dᵀ ξ`, the pairing `⟨ξ, M w⟩` is constant on `[a, b]` for every fixed
vector `w`. -/
theorem transpose_apply_transported_const {M : ℝ → Mat2} {D : ℝ → Mat2} {ξ : ℝ → R2} {a b : ℝ}
    (hMc : ContinuousOn M (Icc a b)) (hξc : ContinuousOn ξ (Icc a b))
    (hM : ∀ t ∈ Ioo a b, HasDerivAt M ((D t).comp (M t)) t)
    (hξ : ∀ t ∈ Ioo a b, HasDerivAt ξ (-(Mat2.transpose (D t) (ξ t))) t) (w : R2) :
    ∀ t ∈ Icc a b, inner ℝ (ξ t) (M t w) = inner ℝ (ξ a) (M a w) := by
  apply eq_of_hasDerivAt_zero
  · exact (hξc.inner (hMc.clm_apply continuousOn_const))
  · intro t ht
    have h1 := (hξ t ht).inner ℝ (hasDerivAt_column (hM t ht) w)
    refine h1.congr_deriv ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, Mat2.transpose, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left]
    ring

end ODE
end AffineCore
