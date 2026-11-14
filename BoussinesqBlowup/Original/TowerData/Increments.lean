/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic

public import BoussinesqBlowup.Original.Layer.Strain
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
import Mathlib.Topology.Sheaves.Init

/-!
# The class M velocity gradient

`classMGradient` is the model of a background velocity gradient at the origin: a rigid rotation at
rate `a` plus one shear term `Ω_i v_i ⊗ v_i^⊥` per layer below, as in chapter 03. Its strain rate
along any unit vector is at most half the summed shear rates (`strain_rate_sym`), the bound that
controls how fast wave vectors stretch.
-/

public section

noncomputable section
open Real Set Finset

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The rotation of the plane by a right angle, as a linear map. -/
@[expose] def Jop : R2 →L[ℝ] R2 :=
  ContinuousLinearMap.smulRight (innerSL ℝ (e 0)) (e 1) -
    ContinuousLinearMap.smulRight (innerSL ℝ (e 1)) (e 0)

/-- The model gradient `a J + ∑_{i<m} Ω_i v_i ⊗ v_i^⊥` of a rigid rotation and `m` shears. -/
@[expose] def classMGradient (a : ℝ) (Ωv : ℕ → ℝ) (v : ℕ → R2) (m : ℕ) : R2 →L[ℝ] R2 :=
  a • Jop + ∑ i ∈ range m, (Ωv i) • ContinuousLinearMap.smulRight (innerSL ℝ (v i)) (perp (v i))

/-- The symmetric part is additive in the matrix. -/
theorem strain_rate_sym_add_aux (B₁ B₂ : R2 →L[ℝ] R2) (u v : R2) :
    symPart (B₁ + B₂) u v = symPart B₁ u v + symPart B₂ u v := by
  unfold symPart
  rw [add_apply, add_apply, inner_add_left, inner_add_right]
  ring

/-- The symmetric part is homogeneous in the matrix. -/
theorem strain_rate_sym_smul_aux (c : ℝ) (B : R2 →L[ℝ] R2) (u v : R2) :
    symPart (c • B) u v = c * symPart B u v := by
  unfold symPart
  rw [smul_apply, smul_apply, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- The symmetric part of a finite sum is the sum of the symmetric parts. -/
private theorem strain_rate_sym_sum_aux (B : ℕ → (R2 →L[ℝ] R2)) (s : Finset ℕ) (u v : R2) :
    symPart (∑ i ∈ s, B i) u v = ∑ i ∈ s, symPart (B i) u v := by
  unfold symPart
  rw [_root_.sum_apply, _root_.sum_apply, sum_inner, inner_sum,
    ← Finset.sum_add_distrib, Finset.sum_div]

/-- A rigid rotation has no strain: `symPart J w w^⊥ = 0`. -/
private theorem strain_rate_sym_J_aux (w : R2) : symPart Jop w (perp w) = 0 := by
  have hJ : ∀ x : R2, Jop x = perp x := by
    intro x
    unfold Jop
    ext j
    fin_cases j <;>
      simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_coord, e, (frame2D_facts_aux_perp_coord x).1,
        (frame2D_facts_aux_perp_coord x).2]
  unfold symPart
  rw [hJ, hJ, inner_coord, inner_coord]
  simp only [frame2D_facts_aux_perp_coord]
  ring

/-- One unit shear `v ⊗ v^⊥` has strain at most `1/2` along any unit vector. -/
theorem strain_rate_sym_term_aux (v w : R2) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |symPart (ContinuousLinearMap.smulRight (innerSL ℝ v) (perp v)) w (perp w)| ≤ 1 / 2 := by
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← normSq_coord, hv]; norm_num
  have hw2 : w 0 ^ 2 + w 1 ^ 2 = 1 := by rw [← normSq_coord, hw]; norm_num
  have hval : symPart (ContinuousLinearMap.smulRight (innerSL ℝ v) (perp v)) w (perp w) =
      ((v 0 * w 0 + v 1 * w 1) ^ 2 - (v 0 * w 1 - v 1 * w 0) ^ 2) / 2 := by
    unfold symPart
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply,
      innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right]
    simp only [inner_coord, frame2D_facts_aux_perp_coord]
    ring
  have hlag : (v 0 * w 0 + v 1 * w 1) ^ 2 + (v 0 * w 1 - v 1 * w 0) ^ 2 = 1 := by
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * hv2 + hw2
  rw [hval, abs_le]
  constructor <;> nlinarith [sq_nonneg (v 0 * w 0 + v 1 * w 1), sq_nonneg (v 0 * w 1 - v 1 * w 0)]

/-- For unit vectors `v_i` and `w`, the strain of `classMGradient` along `w` is at most
`(1/2) ∑_{i<m} |Ω_i|`, whatever the rotation rate. -/
theorem strain_rate_sym (a : ℝ) (Ωv : ℕ → ℝ) (v : ℕ → R2) (m : ℕ) (hv : ∀ i < m, ‖v i‖ = 1) (w : R2)
    (hw : ‖w‖ = 1) :
    |symPart (classMGradient a Ωv v m) w (perp w)| ≤ (1 / 2) * ∑ i ∈ range m, |Ωv i| := by
  unfold classMGradient
  rw [strain_rate_sym_add_aux, strain_rate_sym_smul_aux, strain_rate_sym_J_aux, mul_zero, zero_add,
    strain_rate_sym_sum_aux]
  calc |∑ i ∈ range m, symPart (Ωv i • ContinuousLinearMap.smulRight (innerSL ℝ (v i)) (perp (v i)))
          w (perp w)|
      ≤ ∑ i ∈ range m, |symPart
        (Ωv i • ContinuousLinearMap.smulRight (innerSL ℝ (v i)) (perp (v i)))
          w (perp w)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range m, |Ωv i| * (1 / 2) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [strain_rate_sym_smul_aux, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (strain_rate_sym_term_aux (v i) w (hv i (Finset.mem_range.mp hi)) hw) (abs_nonneg _)
    _ = (1 / 2) * ∑ i ∈ range m, |Ωv i| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ ↦ by ring)

end Tower
end BoussinesqBlowup
