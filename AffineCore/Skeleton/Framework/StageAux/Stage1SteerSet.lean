/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.Stage1Angles
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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
# The steer box of the first stage

The steer box `box` is the image of a product of intervals for `psi`, `Theta` and `Omega` under
`steerState`, the one-layer state with angle `psi` and flow map `rot psi`. It is compact, contains
every state with flow map `rot psi` and components in the intervals, and lies in the admissible
states when the angle stays within `B ≤ π` of `s` with `z2Lo < cos B`.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1SteerSet

open Skeleton.StageAux

/-- The coordinates of `rot θ v`. -/
theorem rot_apply_coord (θ : ℝ) (v : R2) :
    Mat2.rot θ v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 ∧
      Mat2.rot θ v 1 = Real.sin θ * v 0 + Real.cos θ * v 1 := by
  obtain ⟨h0, h1⟩ := Mat2.ofEntries_apply (Real.cos θ) (-(Real.sin θ)) (Real.sin θ) (Real.cos θ) v
  unfold Mat2.rot
  rw [h0, h1]
  constructor <;> ring

/-- `rot θ v` in the standard basis. -/
theorem rot_apply_eq (θ : ℝ) (v : R2) :
    Mat2.rot θ v = (Real.cos θ * v 0 - Real.sin θ * v 1) • e 0 +
      (Real.sin θ * v 0 + Real.cos θ * v 1) • e 1 := by
  obtain ⟨h0, h1⟩ := rot_apply_coord θ v
  rw [eq_smul_e_add_smul_e (Mat2.rot θ v), h0, h1]

/-- `rot` is continuous in the angle. -/
private theorem continuous_rot : Continuous Mat2.rot := by
  rw [continuous_clm_apply]
  intro v
  have h : (fun θ ↦ Mat2.rot θ v) = fun θ ↦
      (Real.cos θ * v 0 - Real.sin θ * v 1) • e 0 + (Real.sin θ * v 0 + Real.cos θ * v 1) • e 1 :=
    funext fun θ ↦ rot_apply_eq θ v
  rw [h]
  fun_prop

/-- The one-layer state with angle `psi`, flow map `rot psi` and amplitudes `Theta`, `Omega`. -/
def steerState (q : ℝ × ℝ × ℝ) : StageState 1 :=
  StageState.mk q.1 (fun _ ↦ Layer.mk (Mat2.rot q.1) q.2.1 q.2.2)

/-- The steer box: `steerState` of `[ψlo, ψhi] × [θlo, θhi] × [ωlo, ωhi]`. -/
def box (ψlo ψhi θlo θhi ωlo ωhi : ℝ) : Set (StageState 1) :=
  steerState '' (Icc ψlo ψhi ×ˢ (Icc θlo θhi ×ˢ Icc ωlo ωhi))

/-- `steerState` is continuous. -/
private theorem continuous_steerState : Continuous steerState := by
  unfold steerState StageState.mk Layer.mk
  have := continuous_rot
  fun_prop

/-- The steer box is compact. -/
theorem isCompact_box (ψlo ψhi θlo θhi ωlo ωhi : ℝ) : IsCompact (box ψlo ψhi θlo θhi ωlo ωhi) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image continuous_steerState

/-- A one-layer state with flow map `rot psi` is the `steerState` of its components. -/
private theorem eq_steerState {x : StageState 1} (hM : x.M 0 = Mat2.rot x.psi) :
    x = steerState (x.psi, x.Theta 0, x.Omega 0) := by
  refine Prod.ext rfl (funext fun i ↦ ?_)
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  exact Prod.ext hM (Prod.ext rfl rfl)

/-- A state with flow map `rot psi` and components in the intervals lies in the box. -/
theorem mem_box_of_components {x : StageState 1} {ψlo ψhi θlo θhi ωlo ωhi : ℝ}
    (hM : x.M 0 = Mat2.rot x.psi) (hψ : x.psi ∈ Icc ψlo ψhi) (hΘ : x.Theta 0 ∈ Icc θlo θhi)
    (hΩ : x.Omega 0 ∈ Icc ωlo ωhi) : x ∈ box ψlo ψhi θlo θhi ωlo ωhi := by
  rw [eq_steerState hM]
  exact mem_image_of_mem _ ⟨hψ, hΘ, hΩ⟩

/-- A state in the box has flow map `rot psi` and components in the intervals. -/
theorem components_of_mem_box {x : StageState 1} {ψlo ψhi θlo θhi ωlo ωhi : ℝ}
    (hx : x ∈ box ψlo ψhi θlo θhi ωlo ωhi) :
    x.M 0 = Mat2.rot x.psi ∧ x.psi ∈ Icc ψlo ψhi ∧ x.Theta 0 ∈ Icc θlo θhi ∧
    x.Omega 0 ∈ Icc ωlo ωhi := by
  obtain ⟨q, ⟨hψ, hΘ, hΩ⟩, rfl⟩ := hx
  exact ⟨rfl, hψ, hΘ, hΩ⟩

/-- If every angle in `[ψlo, ψhi]` is within `B ≤ π` of `s` and `z2Lo < cos B`, the box lies in the
admissible states. -/
theorem box_subset_Uopen {th : StageField.Thresholds} {P : Planting 1} {s B ψlo ψhi : ℝ}
    (hp : P.p 0 = Mat2.unitAt s) (hdet : th.detLo < 1) (hlen : th.lenLo < 1)
    (hBπ : B ≤ Real.pi) (hB : ∀ ψ ∈ Icc ψlo ψhi, |s - ψ| ≤ B) (hz2 : th.z2Lo < Real.cos B)
    (θlo θhi ωlo ωhi : ℝ) :
    box ψlo ψhi θlo θhi ωlo ωhi ⊆ StageField.Uopen th P := by
  rintro x ⟨q, ⟨hψ, _, _⟩, rfl⟩
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hM : (steerState q).M 0 = Mat2.rot q.1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hM, Mat2.det_rot]; exact hdet
  · rw [Stage1Angles.norm_zeta hp hM]; exact hlen
  · intro _
    rw [(Stage1Angles.zeta_coord hp hM).2, ← Real.cos_abs]
    exact hz2.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hBπ (hB q.1 hψ))

/-- For `0 ≤ s ≤ ψhi` and `ψ ∈ [0, ψhi]`, `|s - ψ| ≤ ψhi`. -/
theorem abs_sub_le_of_mem_Icc {s ψ ψhi : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ ψhi) (hψ : ψ ∈ Icc 0 ψhi) :
    |s - ψ| ≤ ψhi := by grind

end Stage1SteerSet
end StageAux
end Skeleton
end AffineCore
