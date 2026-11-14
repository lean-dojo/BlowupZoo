/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Framework.ODE.Linear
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
# Rotations and matrix calculus for the first stage

Basic facts about the rotations `rot θ`: they send `unitAt α` to `unitAt (α - θ)`, are their own
inverse transpose and `rot 0` is the identity. Derivatives pass to coordinates and matrix entries,
and a matrix-valued function with zero derivative on an interval is constant.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Basics

/-- `unitAt φ` has norm `1`. -/
theorem norm_unitAt (φ : ℝ) : ‖Mat2.unitAt φ‖ = 1 := by
  have hsq : ‖Mat2.unitAt φ‖ ^ 2 = 1 := by
    rw [normSq_coord, (Mat2.unitAt_coord φ).1, (Mat2.unitAt_coord φ).2, Real.sin_sq_add_cos_sq]
  have hnn : 0 ≤ ‖Mat2.unitAt φ‖ := norm_nonneg _
  nlinarith [hsq, hnn]

/-- `rot θ (unitAt α) = unitAt (α - θ)`. -/
theorem rot_unitAt (θ α : ℝ) : Mat2.rot θ (Mat2.unitAt α) = Mat2.unitAt (α - θ) := by
  obtain ⟨h0, h1⟩ := Mat2.ofEntries_apply (Real.cos θ) (-(Real.sin θ)) (Real.sin θ) (Real.cos θ)
    (Mat2.unitAt α)
  obtain ⟨u0, u1⟩ := Mat2.unitAt_coord α
  obtain ⟨v0, v1⟩ := Mat2.unitAt_coord (α - θ)
  apply Mat2.ext_coord
  · rw [Mat2.rot, h0, u0, u1, v0, Real.sin_sub]; ring
  · rw [Mat2.rot, h1, u0, u1, v1, Real.cos_sub]; ring

/-- A rotation is its own inverse transpose. -/
theorem cotrans_rot (θ : ℝ) : Mat2.cotrans (Mat2.rot θ) = Mat2.rot θ := by
  obtain ⟨h00, h01, h10, h11⟩ :=
    Mat2.entry_ofEntries (Real.cos θ) (-(Real.sin θ)) (Real.sin θ) (Real.cos θ)
  rw [Mat2.cotrans, Mat2.det_rot, inv_one, one_smul]
  unfold Mat2.rot
  rw [h00, h01, h10, h11, neg_neg]

/-- `rot 0` is the identity. -/
theorem rot_zero : Mat2.rot 0 = ContinuousLinearMap.id ℝ R2 := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨h0, h1⟩ := Mat2.ofEntries_apply (Real.cos 0) (-(Real.sin 0)) (Real.sin 0) (Real.cos 0) v
  apply Mat2.ext_coord
  · rw [Mat2.rot, h0]; simp
  · rw [Mat2.rot, h1]; simp

/-- The derivative of a vector-valued function passes to each coordinate. -/
theorem hasDerivAt_coord {f : ℝ → R2} {f' : R2} {t : ℝ} (h : HasDerivAt f f' t) (i : Fin 2) :
    HasDerivAt (fun s ↦ f s i) (f' i) t := by
  have := (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h
  simpa [Function.comp_def] using this

/-- The derivative of a matrix-valued function passes to each entry. -/
theorem hasDerivAt_entry {M : ℝ → Mat2} {M' : Mat2} {t : ℝ} (h : HasDerivAt M M' t)
    (i k : Fin 2) : HasDerivAt (fun s ↦ Mat2.entry (M s) i k) (Mat2.entry M' i k) t := by
  unfold Mat2.entry
  have hc : HasDerivAt (fun s ↦ M s (e k)) (M' (e k)) t := by
    simpa using h.clm_apply (hasDerivAt_const t (e k))
  exact hasDerivAt_coord hc i

/-- Each matrix entry is continuous. -/
theorem continuous_entry (i k : Fin 2) : Continuous (fun N : Mat2 ↦ Mat2.entry N i k) := by
  unfold Mat2.entry
  fun_prop

/-- The entries of the zero matrix are `0`. -/
theorem entry_zero (i k : Fin 2) : Mat2.entry (0 : Mat2) i k = 0 := by rfl

/-- A matrix-valued function continuous on `[a, b]` with zero derivative inside is constant. -/
theorem mat_eq_of_hasDerivAt_zero {M : ℝ → Mat2} {a b : ℝ} (hc : ContinuousOn M (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt M 0 t) : ∀ t ∈ Icc a b, M t = M a := by
  intro t ht
  apply Mat2.ext_entry
  intro i k
  refine ODE.eq_of_hasDerivAt_zero (f := fun s ↦ Mat2.entry (M s) i k)
    ((continuous_entry i k).comp_continuousOn hc) ?_ t ht
  intro s hs
  have := hasDerivAt_entry (hd s hs) i k
  rwa [entry_zero] at this

end Stage1Basics
end StageAux
end Skeleton
end AffineCore
