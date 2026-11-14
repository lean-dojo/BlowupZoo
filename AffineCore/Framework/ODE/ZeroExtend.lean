/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Kit.Bootstrap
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Smooth extension by zero before a flat cutoff

A smooth function `w` that vanishes on `(-∞, t0]` has all its derivatives zero there, so a product
`w • g` with `g` smooth on `[t0, T]` extends by zero to a smooth function on `(-∞, T]`
(`contDiffOn_smul_of_flat`). The ramps that switch a layer on are such cutoffs, and the extension
lets quantities defined from the planting time on be treated as smooth from the start.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace AffineCore
namespace ODE

/-- A smooth function that vanishes on `(-∞, t0]` has every iterated derivative zero there. -/
theorem iteratedDeriv_eq_zero_of_flat (w : ℝ → ℝ) (t0 : ℝ) (hw : ContDiff ℝ ∞ w)
    (hflat : ∀ t ∈ Iic t0, w t = 0) (k : ℕ) : ∀ t ∈ Iic t0, iteratedDeriv k w t = 0 := by
  have hopen : EqOn (iteratedDeriv k w) (iteratedDeriv k fun _ : ℝ ↦ (0 : ℝ)) (Iio t0) :=
    EqOn.iteratedDeriv_of_isOpen (fun t ht ↦ hflat t (le_of_lt ht)) isOpen_Iio k
  have hzero : Iio t0 ⊆ {t | iteratedDeriv k w t = 0} := by
    intro t ht
    have e := hopen ht
    rw [iteratedDeriv_fun_const_zero] at e
    exact e
  have hcont : Continuous (iteratedDeriv k w) :=
    hw.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  have hclosed : IsClosed {t | iteratedDeriv k w t = 0} := isClosed_eq hcont continuous_const
  have hsub : Iic t0 ⊆ {t | iteratedDeriv k w t = 0} := by
    rw [← closure_Iio]
    exact closure_minimal hzero hclosed
  exact fun t ht ↦ hsub ht

/-- For `w` smooth and zero on `(-∞, t0]` and `g` smooth on `[t0, T]`, every iterated derivative of
`w • g` within `[t0, T]` vanishes at `t0`. -/
private theorem iteratedDerivWithin_smul_eq_zero_of_flat {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (t0 T : ℝ) (hT : t0 < T) (g : ℝ → F) (w : ℝ → ℝ) (hg : ContDiffOn ℝ ∞ g (Icc t0 T))
    (hw : ContDiff ℝ ∞ w) (hflat : ∀ t ∈ Iic t0, w t = 0) (k : ℕ) :
    iteratedDerivWithin k (fun t ↦ w t • g t) (Icc t0 T) t0 = 0 := by
  have hx : t0 ∈ Icc t0 T := ⟨le_rfl, hT.le⟩
  have hU : UniqueDiffOn ℝ (Icc t0 T) := uniqueDiffOn_Icc hT
  have hwk : ContDiff ℝ k w := hw.of_le (by exact_mod_cast le_top)
  have hgk : ContDiffWithinAt ℝ k g (Icc t0 T) t0 := (hg t0 hx).of_le (by exact_mod_cast le_top)
  have hz : ∀ i : ℕ, iteratedDerivWithin i w (Icc t0 T) t0 = 0 := by
    intro i
    have hwi : ContDiff ℝ i w := hw.of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_eq_iteratedDeriv hU hwi.contDiffAt hx]
    exact iteratedDeriv_eq_zero_of_flat w t0 hw hflat i t0 self_mem_Iic
  have hL := iteratedDerivWithin_smul hx hU hwk.contDiffAt.contDiffWithinAt hgk
  change iteratedDerivWithin k (w • g) (Icc t0 T) t0 = 0
  rw [hL]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hz i, zero_smul, smul_zero]

/-- For `w` smooth and zero on `(-∞, t0]` and `g` smooth on `[t0, T]`, the product `w • g` is smooth
on all of `(-∞, T]`. -/
theorem contDiffOn_smul_of_flat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (t0 T : ℝ) (g : ℝ → F) (w : ℝ → ℝ) (hg : ContDiffOn ℝ ∞ g (Icc t0 T))
    (hw : ContDiff ℝ ∞ w) (hflat : ∀ t ∈ Iic t0, w t = 0) :
    ContDiffOn ℝ ∞ (fun t ↦ w t • g t) (Iic T) := by
  rcases le_or_gt T t0 with hT | hT
  · exact (contDiffOn_const (c := (0 : F))).congr fun t ht ↦ by
      show w t • g t = 0
      rw [hflat t (le_trans ht hT), zero_smul]
  · have hglue : ∀ a : ℝ, a < t0 → ContDiffOn ℝ ∞ (fun t ↦ w t • g t) (Icc a T) := by
      intro a ha
      refine BoussinesqBlowup.Kit.contDiffOn_Icc_union_of_jets a t0 T ha hT _ ?_ ?_ ?_
      · exact (contDiffOn_const (c := (0 : F))).congr fun t ht ↦ by
          show w t • g t = 0
          rw [hflat t ht.2, zero_smul]
      · exact hw.contDiffOn.smul hg
      · intro n
        have h0 : EqOn (fun t ↦ w t • g t) (fun _ ↦ (0 : F)) (Icc a t0) := fun t ht ↦ by
          change w t • g t = 0
          rw [hflat t ht.2, zero_smul]
        rw [iteratedDerivWithin_congr h0 ⟨ha.le, le_rfl⟩, iteratedDerivWithin_fun_const_zero,
          iteratedDerivWithin_smul_eq_zero_of_flat t0 T hT g w hg hw hflat n]
    intro t ht
    obtain ⟨a, ha⟩ := exists_lt (min t t0)
    obtain ⟨hat, hat0⟩ := lt_min_iff.mp ha
    exact (hglue a hat0 t ⟨hat.le, ht⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hat, fun z hz ↦ ⟨le_of_lt hz.1, hz.2⟩⟩)

end ODE
end AffineCore
