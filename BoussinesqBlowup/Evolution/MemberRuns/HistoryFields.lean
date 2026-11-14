/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Evolution.StageLaws.StageLaw
import CAS.CEGA
import BoussinesqBlowup.Layer.Regularity.RawCongr
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The tower field on the history of a stage run

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `CrossSlope`: `σv` is the left derivative at the slow time `sv` of the over-tilt of child `k`, the
  slope with which the over-tilt reaches the crossing.
* `run_solvesStage_aux_Om0`: The base vorticity of a tower obeys `Ω₀' = κ A₀ sin ψ` at every `s ∈
  (0, b)` when the stirrer angle is continuous on `[0, b]`.
* `run_solvesStage_aux_castSolves`: A solution of the truncated phase equation of degree `M` stays a
  solution after transport along `M = M'`.
-/

public section

noncomputable section
open Real Set Filter Topology Metric
open scoped ContDiff

namespace BoussinesqBlowup
namespace Evolution
namespace Tower

open Layer PDE

/-- `σv` is the left derivative at the slow time `sv` of the over-tilt of child `k`, the slope with
which the over-tilt reaches the crossing. -/
@[expose]
def CrossSlope {κ : ℝ} {Pr : Profiles} (T' : Tower.TowerData κ Pr) (k : ℕ) (sv σv : ℝ) : Prop :=
  HasDerivWithinAt (fun s ↦
    overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s))) σv (Iic sv) sv

/-- The base vorticity of a tower obeys `Ω₀' = κ A₀ sin ψ` at every `s ∈ (0, b)` when the stirrer
angle is continuous on `[0, b]`. -/
theorem run_solvesStage_aux_Om0 {κ : ℝ} {Pr : Profiles} (T' : Tower.TowerData κ Pr) (b s : ℝ)
    (hψ : ContinuousOn T'.ψ (Icc 0 b)) (hs : s ∈ Ioo 0 b) :
    HasDerivAt T'.Om0 (κ * T'.base.A0 * Real.sin (T'.ψ s)) s := by
  unfold Tower.TowerData.Om0
  have hc : ContinuousOn (fun τ ↦ Real.sin (T'.ψ τ)) (Icc 0 b) :=
    Real.continuous_sin.comp_continuousOn hψ
  have h := intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hs)
    ((hc.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hs))
  exact h.const_mul _

/-- A solution of the truncated phase equation of degree `M` stays a solution after transport along
`M = M'`. -/
theorem run_solvesStage_aux_castSolves {M M' : ℕ} (h : M = M') (u : ℝ → R2 → R2) (J : Set ℝ)
    (Xt : ℝ → Analysis.Poly M) (hX : Analysis.SolvesTrunc M M u J Xt) :
    Analysis.SolvesTrunc M' M' u J (fun t ↦ h ▸ Xt t) := by
  subst h; exact hX

end Tower
end Evolution
end BoussinesqBlowup
