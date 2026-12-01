/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Regularity.RawCongr

public import BoussinesqBlowup.Layer.Regularity.RecipeTimeSmooth
public import BoussinesqBlowup.Evolution.Tower
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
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
# Time smoothness of the tower field

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `tower_timeSmooth_aux_kinN`: If `Y` is `C^n` on `I` with invertible values, then
  `(s, t) ↦ Y s ∘ (Y t)⁻¹` is `C^n` on `I × I`.
* `tower_timeSmooth_aux_coeff`: Reading off one coefficient of a polynomial in `Analysis.Poly M` is
  a smooth map.
* `tower_timeSmooth_aux_ampGen`: The amplification generator `ampGen a b` written with coordinate
  projections: it sends `x` to `a x₁ e₀ + b x₀ e₁`.
* `stage_path_smooth_aux_glue`: A function that is `C^n` on `[a, b]` and on `[c, d]` with `c < b` is
  `C^n` on `[a, d]`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution
namespace Tower

open Layer PDE

variable (κ : ℝ) (Pr : Profiles)

/-- If `Y` is `C^n` on `I` with invertible values, then `(s, t) ↦ Y s ∘ (Y t)⁻¹` is `C^n` on
`I × I`. This is the two-time kinematic factor that appears in the layer recipes. -/
theorem tower_timeSmooth_aux_kinN {n : ℕ∞} (Y : ℝ → (R2 →L[ℝ] R2)) (I : Set ℝ)
    (hY : ContDiffOn ℝ n Y I)
    (hU : ∀ t ∈ I, IsUnit (Y t)) :
    ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ (Y z.1).comp (Ring.inverse (Y z.2))) (I ×ˢ I) := by
  have h1 : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ Y z.1) (I ×ˢ I) :=
    hY.comp contDiffOn_fst fun z hz ↦ hz.1
  have h2 : ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ Ring.inverse (Y z.2)) (I ×ˢ I) := by
    intro z hz
    obtain ⟨u, hu⟩ := hU z.2 hz.2
    have hA : ContDiffAt ℝ n Ring.inverse (Y z.2) := by rw [← hu]; exact contDiffAt_ringInverse ℝ u
    exact hA.comp_contDiffWithinAt z ((hY.comp contDiffOn_snd fun _ ↦ And.right) z hz)
  exact h1.clm_comp h2

/-- Reading off one coefficient of a polynomial in `Analysis.Poly M` is a smooth map. -/
theorem tower_timeSmooth_aux_coeff (M a b : ℕ) :
    ContDiff ℝ ∞ (fun G : Analysis.Poly M ↦ G.coeff a b) := by
  unfold Analysis.Poly.coeff
  split_ifs with hab
  · exact contDiff_apply ℝ (fun _ ↦ ℝ) _
  · exact contDiff_const

/-- The amplification generator `ampGen a b` written with coordinate projections: it sends `x` to
`a x₁ e₀ + b x₀ e₁`. -/
theorem tower_timeSmooth_aux_ampGen (a b : ℝ) :
    ampGen a b = a • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      b • (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ampGen, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_smul, mul_comm a, mul_comm b]

/-- A function that is `C^n` on `[a, b]` and on `[c, d]` with `c < b` is `C^n` on `[a, d]`. -/
theorem stage_path_smooth_aux_glue {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : WithTop ℕ∞}
    {f : ℝ → V} {a b c d : ℝ} (hcb : c < b) (h1 : ContDiffOn ℝ n f (Icc a b))
    (h2 : ContDiffOn ℝ n f (Icc c d)) :
    ContDiffOn ℝ n f (Icc a d) := by
  intro x hx
  by_cases hxb : x < b
  · have hx1 : x ∈ Icc a b := ⟨hx.1, hxb.le⟩
    have hmem : Icc a b ∈ 𝓝[Icc a d] x :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a d) (Iio_mem_nhds hxb)) fun y hy ↦
        ⟨hy.1.1, hy.2.le⟩
    exact (h1 x hx1).mono_of_mem_nhdsWithin hmem
  · have hxc : c < x := hcb.trans_le (le_of_not_gt hxb)
    have hx2 : x ∈ Icc c d := ⟨hxc.le, hx.2⟩
    have hmem : Icc c d ∈ 𝓝[Icc a d] x :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a d) (Ioi_mem_nhds hxc)) fun y hy ↦
        ⟨hy.2.le, hy.1.2⟩
    exact (h2 x hx2).mono_of_mem_nhdsWithin hmem

end Tower
end Evolution
end BoussinesqBlowup
