/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.StageField
import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.PlantFacts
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
# The arc of growth states of the first stage

`arcState u θ` is the one-layer state with zero angle, identity flow map, `Theta = θ` and
`Omega = u θ`, a point of the growing mode. `arc u seed G h` is its image of the interval
`[seed e^{G h}, seed]`, a compact set of admissible states that holds the whole growth run of the
first stage. It is the compact set `C_G1` of the growth boxes of that stage.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1GrowthSet

/-- The one-layer state with zero angle, identity flow map, `Theta = θ` and `Omega = u θ`. -/
@[expose] def arcState (u θ : ℝ) : StageState 1 :=
  StageState.mk 0 (fun _ ↦ Layer.mk (ContinuousLinearMap.id ℝ R2) θ (u * θ))

/-- The arc states with `Theta` between `seed e^{G h}` and `seed`. -/
@[expose] def arc (u seed G h : ℝ) : Set (StageState 1) :=
  arcState u '' Icc (seed * Real.exp (G * h)) seed

/-- An arc state has angle `0`. -/
@[simp] theorem psi_arcState (u θ : ℝ) : (arcState u θ).psi = 0 := by rfl

/-- An arc state has the identity flow map. -/
@[simp] theorem M_arcState (u θ : ℝ) (i : Fin 1) :
    (arcState u θ).M i = ContinuousLinearMap.id ℝ R2 := by rfl

/-- An arc state `arcState u θ` has `Theta = θ`. -/
@[simp] theorem Theta_arcState (u θ : ℝ) (i : Fin 1) : (arcState u θ).Theta i = θ := by rfl

/-- An arc state `arcState u θ` has `Omega = u θ`. -/
@[simp] theorem Omega_arcState (u θ : ℝ) (i : Fin 1) : (arcState u θ).Omega i = u * θ := by rfl

/-- `arcState u` is continuous in `θ`. -/
theorem continuous_arcState (u : ℝ) : Continuous (arcState u) := by
  unfold arcState StageState.mk Layer.mk
  fun_prop

/-- The arc is compact. -/
theorem isCompact_arc (u seed G h : ℝ) : IsCompact (arc u seed G h) :=
  isCompact_Icc.image (continuous_arcState u)

/-- The covector of an arc state is the planting direction. -/
theorem zeta_arcState (P : Planting 1) (u θ : ℝ) (i : Fin 1) :
    Readings.zeta P (arcState u θ) i = P.p i := by
  rw [Readings.zeta, M_arcState, Mat2.cotrans_id_apply]

/-- With thresholds `detLo < 1`, `lenLo < 1`, `z2Lo < cos s`, the arc lies in the admissible
states. -/
theorem arc_subset_Uopen {th : StageField.Thresholds} {P : Planting 1} {s : ℝ}
    (hp : P.p 0 = Mat2.unitAt s) (hdet : th.detLo < 1) (hlen : th.lenLo < 1)
    (hz2 : th.z2Lo < Real.cos s) (u seed G h : ℝ) :
    arc u seed G h ⊆ StageField.Uopen th P := by
  rintro x ⟨θ, _, rfl⟩
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  refine ⟨?_, ?_, ?_⟩
  · rw [M_arcState, Mat2.det_id]; exact hdet
  · rw [zeta_arcState, hp, Stage1Basics.norm_unitAt]; exact hlen
  · intro _
    rw [zeta_arcState, hp, (Mat2.unitAt_coord s).2]; exact hz2

/-- For `seed ≤ 0`, `G ≥ 0` and `t ∈ [tin, tin + h]`, `seed e^{G (t - tin)}` lies in
`[seed e^{G h}, seed]`. -/
private theorem exp_mem_Icc {seed G h tin t : ℝ} (hseed : seed ≤ 0) (hG : 0 ≤ G)
    (ht : t ∈ Icc tin (tin + h)) :
    seed * Real.exp (G * (t - tin)) ∈ Icc (seed * Real.exp (G * h)) seed := by
  have h1 : 1 ≤ Real.exp (G * (t - tin)) :=
    Real.one_le_exp (mul_nonneg hG (by linarith [ht.1]))
  have h2 : Real.exp (G * (t - tin)) ≤ Real.exp (G * h) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hG)
  constructor
  · nlinarith
  · nlinarith

/-- An arc state with `θ` in the interval lies on the arc. -/
theorem arcState_mem_arc {u seed G h θ : ℝ} (hθ : θ ∈ Icc (seed * Real.exp (G * h)) seed) :
    arcState u θ ∈ arc u seed G h :=
  mem_image_of_mem _ hθ

/-- The planted arc state lies on the arc. -/
theorem plant_mem_arc {u seed G h : ℝ} (hseed : seed ≤ 0) (hG : 0 ≤ G) (hh : 0 ≤ h) :
    arcState u seed ∈ arc u seed G h := by
  have := exp_mem_Icc (tin := 0) (t := 0) hseed hG ⟨le_rfl, by linarith⟩
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at this
  exact arcState_mem_arc this

/-- Every state of the exponential growth up to time `tin + h` lies on the arc. -/
theorem exponential_mem_arc {u seed G h tin t : ℝ} (hseed : seed ≤ 0) (hG : 0 ≤ G)
    (ht : t ∈ Icc tin (tin + h)) :
    arcState u (seed * Real.exp (G * (t - tin))) ∈ arc u seed G h :=
  arcState_mem_arc (exp_mem_Icc hseed hG ht)

end Stage1GrowthSet
end StageAux
end Skeleton
end AffineCore
