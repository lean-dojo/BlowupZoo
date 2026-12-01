/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.Stage1Angles
import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.StageAux.Stage1Rigidity
import AffineCore.Skeleton.Framework.StageAux.Stage1SteerSet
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
import Mathlib.RingTheory.WittVector.IsPoly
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
# Rotations are isometries

Rotations preserve lengths and have operator norm `1`, compose by adding angles, and their transpose
and transposed inverse transpose are the rotation by `-θ`. So a layer whose flow map is a rotation,
as in the first stage, has flow map and inverse of norm `1` (`of_rot`).
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Isometry

/-- Rotations preserve the norm. -/
theorem norm_rot_apply (θ : ℝ) (v : R2) : ‖Mat2.rot θ v‖ = ‖v‖ := by
  have hsq : ‖Mat2.rot θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    obtain ⟨h0, h1⟩ := Stage1SteerSet.rot_apply_coord θ v
    rw [normSq_coord, normSq_coord, h0, h1]
    have := Real.sin_sq_add_cos_sq θ
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * this
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

/-- A rotation has operator norm `1`. -/
theorem opNorm_rot (θ : ℝ) : ‖Mat2.rot θ‖ = 1 := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [norm_rot_apply, one_mul]
  · have h := (Mat2.rot θ).le_opNorm (Mat2.unitAt 0)
    rw [norm_rot_apply, Stage1Basics.norm_unitAt, mul_one] at h
    exact h

/-- `rot a ∘ rot b = rot (a + b)`. -/
theorem rot_comp (a b : ℝ) : (Mat2.rot a).comp (Mat2.rot b) = Mat2.rot (a + b) := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨hb0, hb1⟩ := Stage1SteerSet.rot_apply_coord b v
  obtain ⟨ha0, ha1⟩ := Stage1SteerSet.rot_apply_coord a (Mat2.rot b v)
  obtain ⟨hc0, hc1⟩ := Stage1SteerSet.rot_apply_coord (a + b) v
  rw [ContinuousLinearMap.coe_comp, Function.comp_apply]
  apply Mat2.ext_coord
  · rw [ha0, hb0, hb1, hc0, Real.cos_add, Real.sin_add]; ring
  · rw [ha1, hb0, hb1, hc1, Real.cos_add, Real.sin_add]; ring

/-- The transpose of `rot θ` is `rot (-θ)`. -/
theorem transpose_rot (θ : ℝ) : Mat2.transpose (Mat2.rot θ) = Mat2.rot (-θ) := by
  obtain ⟨e00, e01, e10, e11⟩ := Stage1Rigidity.entry_rot θ
  obtain ⟨f00, f01, f10, f11⟩ := Stage1Rigidity.entry_rot (-θ)
  apply Mat2.ext_entry
  intro i k
  fin_cases i <;> fin_cases k
  · change Mat2.entry (Mat2.transpose (Mat2.rot θ)) 0 0 = Mat2.entry (Mat2.rot (-θ)) 0 0
    rw [Mat2.entry_transpose, e00, f00, Real.cos_neg]
  · change Mat2.entry (Mat2.transpose (Mat2.rot θ)) 0 1 = Mat2.entry (Mat2.rot (-θ)) 0 1
    rw [Mat2.entry_transpose, e10, f01, Real.sin_neg, neg_neg]
  · change Mat2.entry (Mat2.transpose (Mat2.rot θ)) 1 0 = Mat2.entry (Mat2.rot (-θ)) 1 0
    rw [Mat2.entry_transpose, e01, f10, Real.sin_neg]
  · change Mat2.entry (Mat2.transpose (Mat2.rot θ)) 1 1 = Mat2.entry (Mat2.rot (-θ)) 1 1
    rw [Mat2.entry_transpose, e11, f11, Real.cos_neg]

/-- The transposed inverse transpose of `rot θ` is `rot (-θ)`. -/
theorem transpose_cotrans_rot (θ : ℝ) :
    Mat2.transpose (Mat2.cotrans (Mat2.rot θ)) = Mat2.rot (-θ) := by
  rw [Stage1Basics.cotrans_rot, transpose_rot]

/-- `rot (-θ)`, as the transposed inverse transpose, is a two-sided inverse of `rot θ` of norm
`1`. -/
private theorem rot_inverse (θ : ℝ) :
    (Mat2.transpose (Mat2.cotrans (Mat2.rot θ))).comp (Mat2.rot θ) = ContinuousLinearMap.id ℝ R2 ∧
      (Mat2.rot θ).comp (Mat2.transpose (Mat2.cotrans (Mat2.rot θ))) = ContinuousLinearMap.id ℝ R2 ∧
      ‖Mat2.transpose (Mat2.cotrans (Mat2.rot θ))‖ = 1 := by
  rw [transpose_cotrans_rot]
  refine ⟨?_, ?_, opNorm_rot (-θ)⟩
  · rw [rot_comp, neg_add_cancel, Stage1Basics.rot_zero]
  · rw [rot_comp, add_neg_cancel, Stage1Basics.rot_zero]

/-- A layer with flow map `rot θ` has flow map and inverse of norm `1`, and the inverse is
two-sided. -/
theorem of_rot {x : StageState 1} {θ : ℝ} (hM : x.M 0 = Mat2.rot θ) :
    ‖x.M 0‖ = 1 ∧ ‖Mat2.transpose (Mat2.cotrans (x.M 0))‖ = 1 ∧
      (Mat2.transpose (Mat2.cotrans (x.M 0))).comp (x.M 0) = ContinuousLinearMap.id ℝ R2 ∧
      (x.M 0).comp (Mat2.transpose (Mat2.cotrans (x.M 0))) = ContinuousLinearMap.id ℝ R2 := by
  obtain ⟨h1, h2, h3⟩ := rot_inverse θ
  rw [hM]
  exact ⟨opNorm_rot θ, h3, h1, h2⟩

end Stage1Isometry
end StageAux
end Skeleton
end AffineCore
