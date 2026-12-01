/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.StageAux.Stage1Rigidity

import AffineCore.Skeleton.Framework.StageAux.Stage1Isometry
public import AffineCore.Skeleton.Framework.StageAux.Stage2Growth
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
import Mathlib.Topology.Sheaves.Init

/-!
# The first layer turns rigidly

The first layer feels only the stirring: along any solution of a stage field its flow map moves by
`M' = u R M` with `R` the rotation generator, so `M` is the rotation by `psi t - psi a` applied to
its initial value (`M_first_eq_rot_comp`). Its covector is rotated by the same angle and keeps its
length (`zeta_first`, `norm_zeta_first`).
-/

public section

noncomputable section

open Set BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace RigidBase

/-- Composing with a rotation keeps the determinant. -/
private theorem det_rot_comp (δ : ℝ) (N : Mat2) : Mat2.det ((Mat2.rot δ).comp N) = Mat2.det N := by
  obtain ⟨a0, a1⟩ := Stage1Rigidity.entry_rot_comp δ N 0
  obtain ⟨b0, b1⟩ := Stage1Rigidity.entry_rot_comp δ N 1
  have hsc := Real.sin_sq_add_cos_sq δ
  unfold Mat2.det
  rw [a0, a1, b0, b1]
  linear_combination
    (Mat2.entry N 0 0 * Mat2.entry N 1 1 - Mat2.entry N 0 1 * Mat2.entry N 1 0) * hsc

/-- `(A B)^T = B^T A^T`. -/
private theorem transpose_comp (A B : Mat2) :
    Mat2.transpose (A.comp B) = (Mat2.transpose B).comp (Mat2.transpose A) :=
  ContinuousLinearMap.adjoint_comp A B

/-- For invertible `N`, the inverse transpose of `rot δ ∘ N` is `rot δ ∘ cotrans N`. -/
private theorem cotrans_rot_comp (δ : ℝ) (N : Mat2) (hN : Mat2.det N ≠ 0) :
    Mat2.cotrans ((Mat2.rot δ).comp N) = (Mat2.rot δ).comp (Mat2.cotrans N) := by
  set M : Mat2 := (Mat2.rot δ).comp N with hM
  have hdet : Mat2.det M ≠ 0 := by rw [hM, det_rot_comp]; exact hN
  have hT : Mat2.transpose M = (Mat2.transpose N).comp (Mat2.rot (-δ)) := by
    rw [hM, transpose_comp, Stage1Isometry.transpose_rot]
  have hX : (Mat2.transpose M).comp ((Mat2.rot δ).comp (Mat2.cotrans N)) =
      ContinuousLinearMap.id ℝ R2 := by
    rw [hT, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (Mat2.rot (-δ)),
      Stage1Isometry.rot_comp, neg_add_cancel, Stage1Basics.rot_zero, ContinuousLinearMap.id_comp,
      Mat2.transpose_comp_cotrans N hN]
  calc Mat2.cotrans M = (Mat2.cotrans M).comp (ContinuousLinearMap.id ℝ R2) := by rfl
    _ = ((Mat2.cotrans M).comp (Mat2.transpose M)).comp ((Mat2.rot δ).comp (Mat2.cotrans N)) := by
        rw [← hX, ContinuousLinearMap.comp_assoc]
    _ = (Mat2.rot δ).comp (Mat2.cotrans N) := by
        rw [Mat2.cotrans_comp_transpose M hdet, ContinuousLinearMap.id_comp]

/-- Along a solution, the first flow map has derivative `(u R) M`. -/
private theorem hasDerivAt_M_first {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a c : ℝ} {x : ℝ → StageState m}
    (hsol : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x)
    (hm : 0 < m) {t : ℝ} (ht : t ∈ Ioo a c) :
    HasDerivAt (fun s ↦ (x s).M ⟨0, hm⟩) ((u t (x t) • Mat2.rotGen).comp ((x t).M ⟨0, hm⟩)) t := by
  have h := StageState.hasDerivAt_M (hsol.derivAt t ht) ⟨0, hm⟩
  rwa [StageField.fieldWith_M, show ((⟨0, hm⟩ : Fin m) : ℕ) + 1 = 1 from rfl,
      Stage2Growth.Dbelow_one_allStages] at h

/-- Along a solution, the first flow map is the rotation by `psi t - psi a` composed with its
initial value. -/
private theorem M_first_eq_rot_comp {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a c : ℝ} {x : ℝ → StageState m}
    (hsol : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x)
    (hm : 0 < m) :
    ∀ t ∈ Icc a c, (x t).M ⟨0, hm⟩ = (Mat2.rot ((x t).psi - (x a).psi)).comp ((x a).M ⟨0, hm⟩) :=
  Stage1Rigidity.transport_of_hasDerivAt (ψ := fun s ↦ (x s).psi) (u := fun s ↦ u s (x s))
    (M := fun s ↦ (x s).M ⟨0, hm⟩) (StageState.continuous_psi.comp_continuousOn hsol.cont)
    ((StageState.continuous_M _).comp_continuousOn hsol.cont)
    (fun t ht ↦ by
      have h := StageState.hasDerivAt_psi (hsol.derivAt t ht)
      rwa [StageField.fieldWith_psi] at h)
    (fun t ht ↦ hasDerivAt_M_first hsol hm ht)

/-- Along a solution with invertible initial first flow map, its inverse transpose is rotated by
`psi t - psi a`. -/
private theorem cotrans_M_first {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a c : ℝ} {x : ℝ → StageState m}
    (hsol : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x) (hm : 0 < m)
    (hdet : Mat2.det ((x a).M ⟨0, hm⟩) ≠ 0) {t : ℝ} (ht : t ∈ Icc a c) :
    Mat2.cotrans ((x t).M ⟨0, hm⟩) =
      (Mat2.rot ((x t).psi - (x a).psi)).comp (Mat2.cotrans ((x a).M ⟨0, hm⟩)) := by
  rw [M_first_eq_rot_comp hsol hm t ht, cotrans_rot_comp _ _ hdet]

/-- Along a solution, the first covector is its initial value rotated by `psi t - psi a`. -/
theorem zeta_first {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a c : ℝ} {x : ℝ → StageState m}
    (hsol : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x) (hm : 0 < m)
    (hdet : Mat2.det ((x a).M ⟨0, hm⟩) ≠ 0) {t : ℝ} (ht : t ∈ Icc a c) :
    Readings.zeta P (x t) ⟨0, hm⟩ =
      Mat2.rot ((x t).psi - (x a).psi) (Readings.zeta P (x a) ⟨0, hm⟩) := by
  unfold Readings.zeta
  rw [cotrans_M_first hsol hm hdet ht, ContinuousLinearMap.coe_comp, Function.comp_apply]

/-- Along a solution, the first covector keeps its length. -/
theorem norm_zeta_first {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a c : ℝ} {x : ℝ → StageState m}
    (hsol : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x)
    (hm : 0 < m) (hdet : Mat2.det ((x a).M ⟨0, hm⟩) ≠ 0) {t : ℝ} (ht : t ∈ Icc a c) :
    ‖Readings.zeta P (x t) ⟨0, hm⟩‖ = ‖Readings.zeta P (x a) ⟨0, hm⟩‖ := by
  rw [zeta_first hsol hm hdet ht, Stage1Isometry.norm_rot_apply]

end RigidBase
end StageAux
end Skeleton
end AffineCore
