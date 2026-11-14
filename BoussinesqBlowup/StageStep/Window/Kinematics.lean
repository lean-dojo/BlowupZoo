/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Propagator

public import BoussinesqBlowup.TowerData.RunClass
import BoussinesqBlowup.TowerData.Base
import BoussinesqBlowup.TowerEstimates.Reduced
import CAS.CEGA
import BoussinesqBlowup.StageStep.Landing.Prefix.LeverTilt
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
import Mathlib.Data.Rat.Cast.OfScientific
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Kinematics on the free window

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `childZ`: The normalised child tilt `childC k / psi0 (k + 1)`.
* `steerSched_pos`: With positive `frakA k` and `rho k`, the scheduled steering constant of layer `k
  + 1` and the tilt of any parameters that use it are positive.
* `child_sweep_band_aux_childZ`: When the parent's wave vector is vertical and upward, the
  normalised child tilt is the slope `ξ_1 / ξ_0` of the child's unit frequency wave vector.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

namespace TowerData

variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- The normalised child tilt `childC k / psi0 (k + 1)`. -/
@[expose] def childZ (k : ℕ) (t' : ℝ) : ℝ := T.childC k t' / T.psi0 (k + 1)

end TowerData

/-- With positive `frakA k` and `rho k`, the scheduled steering constant of layer `k + 1` and the
tilt of any parameters that use it are positive. -/
theorem steerSched_pos {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ) (hA : 0 < T.frakA k)
    (hρ : 0 < T.rho k) (P : LayerParams) (hP : P.steer = T.steerSched (k + 1)) :
    0 < T.steerSched (k + 1) ∧ 0 < P.psi0 := by
  have hst : 0 < T.steerSched (k + 1) := by
    unfold TowerData.steerSched Schedule.steerR
    split_ifs with h
    · positivity
    · rw [Nat.add_sub_cancel]; positivity
  refine ⟨hst, ?_⟩
  unfold LayerParams.psi0
  rw [hP]
  exact mul_pos hst (Real.rpow_pos_of_pos P.aPrev_pos _)

/-- When the parent's wave vector is vertical and upward, the normalised child tilt is the slope
`ξ_1 / ξ_0` of the child's unit frequency wave vector. -/
theorem child_sweep_band_aux_childZ {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ) (t' y : ℝ)
    (hy : 0 < y) (hxi : T.xiN k t' = y • e 1) (hψ : T.psi0 (k + 1) ≠ 0) :
    T.childZ k t' = (T.xiN (k + 1) t') 1 / (T.xiN (k + 1) t') 0 := by
  obtain ⟨h1, h2, -, -, -⟩ := WindowKit.child_sweep_band_aux_frame (T.xiN (k + 1) t')
  have hne : ‖e 1‖ = 1 := by simp [e]
  have hnorm : ‖T.xiN k t'‖ = y := by
    rw [hxi, norm_smul, Real.norm_eq_abs, abs_of_pos hy, hne, mul_one]
  have hunit : (‖T.xiN k t'‖)⁻¹ • T.xiN k t' = e 1 := by
    rw [hnorm, hxi, smul_smul, inv_mul_cancel₀ hy.ne', one_smul]
  unfold TowerData.childZ TowerData.childC
  rw [hunit, h1, h2]
  field_simp

end Tower
end BoussinesqBlowup
