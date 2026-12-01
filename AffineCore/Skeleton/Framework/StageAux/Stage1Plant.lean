/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.Stage1Explicit
public import AffineCore.Skeleton.Framework.StageAux.Stage1GrowthSet
import AffineCore.Skeleton.Framework.StageAux.Stage2GrowthExists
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
# Planting the first layer

The first layer is planted on the initial history with zero angle: its planted state is the arc
state with `Theta = seed` and `Omega = (N / sqrt A0) seed` (`plantState_initial_eq_arcState`). A
growth run from an arc state stays an arc state with `Theta` growing like `e^{γ t}`, so `Pamp`
increases strictly and the run stays on the arc.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Plant

open Skeleton.StageAux

/-- Planting a layer on the empty planting records its direction, frequency, time and rate and keeps
`A0`. -/
theorem planting_plant_zero (Q : Planting 0) (p : R2) (N tin Gam : ℝ) :
    (Q.plant p N tin Gam).p 0 = p ∧ (Q.plant p N tin Gam).Nlay 0 = N ∧
      (Q.plant p N tin Gam).tin 0 = tin ∧ (Q.plant p N tin Gam).Gam 0 = Gam ∧
      (Q.plant p N tin Gam).A0 = Q.A0 :=
  ⟨Fin.snoc_last (α := fun _ : Fin 1 ↦ R2) p Q.p, Fin.snoc_last (α := fun _ : Fin 1 ↦ ℝ) N Q.Nlay,
    Fin.snoc_last (α := fun _ : Fin 1 ↦ ℝ) tin Q.tin,
      Fin.snoc_last (α := fun _ : Fin 1 ↦ ℝ) Gam Q.Gam,
    rfl⟩

/-- Planting on the empty state with zero angle gives the one-layer state of that layer. -/
private theorem plant_of_psi_zero {x : StageState 0} (hψ : x.psi = 0) (ℓ : Layer) :
    x.plant ℓ = StageState.mk 0 (fun _ ↦ ℓ) := by
  refine Prod.ext hψ (funext fun i ↦ ?_)
  have hi : i = Fin.last 0 := Fin.eq_zero i
  subst hi
  exact Fin.snoc_last (α := fun _ : Fin 1 ↦ Layer) ℓ x.2

/-- With zero angle and direction `unitAt s`, the planted state is the identity flow map with
`Theta = seed` and `Omega = (N / sqrt A0) seed`. -/
theorem plantState_eq (pr : SteerProfiles) (inp : StageInputs) {P : Planting 1} {s : ℝ} (tin : ℝ)
    {x : StageState 0} (hψ : x.psi = 0) (hp : P.p 0 = Mat2.unitAt s) (hA : 0 < P.A0)
    (hN : 0 ≤ P.Nlay 0) (hs : Real.sin s ≠ 0) :
    Protocol.plantState pr inp P tin x =
      StageState.mk 0 (fun _ ↦ Layer.mk (ContinuousLinearMap.id ℝ R2) inp.seed
        (P.Nlay 0 / Real.sqrt P.A0 * inp.seed)) := by
  have hpre := plant_of_psi_zero hψ (Layer.mk (ContinuousLinearMap.id ℝ R2) inp.seed 0)
  have hus : Readings.ustar pr.eta P tin
      (x.plant (Layer.mk (ContinuousLinearMap.id ℝ R2) inp.seed 0))
      (Fin.last 0) = P.Nlay 0 / Real.sqrt P.A0 := by
    rw [hpre]
    exact Stage1Controls.ustar_eq tin hp rfl rfl hA hN hs
  unfold Protocol.plantState
  simp only []
  rw [hus, plant_of_psi_zero hψ]

/-- The planted state on the initial history. -/
private theorem plantState_initial_eq (pr : SteerProfiles) (inp : StageInputs) {P : Planting 1}
    {s : ℝ}
    (tin tOne A0 sigma0 : ℝ) (hp : P.p 0 = Mat2.unitAt s) (hA : 0 < P.A0) (hN : 0 ≤ P.Nlay 0)
    (hs : Real.sin s ≠ 0) :
    Protocol.plantState pr inp P tin (Protocol.initialHistory tOne A0 sigma0).state =
      StageState.mk 0 (fun _ ↦ Layer.mk (ContinuousLinearMap.id ℝ R2) inp.seed
        (P.Nlay 0 / Real.sqrt P.A0 * inp.seed)) :=
  plantState_eq pr inp tin rfl hp hA hN hs

/-- The planted state on the initial history is the arc state with slope `N / sqrt A0` and the
seed. -/
theorem plantState_initial_eq_arcState (pr : SteerProfiles) (inp : StageInputs) {P : Planting 1}
    {s : ℝ} (tin tOne A0 sigma0 : ℝ) (hp : P.p 0 = Mat2.unitAt s) (hA : 0 < P.A0)
    (hN : 0 ≤ P.Nlay 0) (hs : Real.sin s ≠ 0) :
    Protocol.plantState pr inp P tin (Protocol.initialHistory tOne A0 sigma0).state =
      Stage1GrowthSet.arcState (P.Nlay 0 / Real.sqrt P.A0) inp.seed :=
  plantState_initial_eq pr inp tin tOne A0 sigma0 hp hA hN hs

/-- A growth run from an arc state is the arc state with `Theta = seed e^{γ (t - a)}`. -/
theorem run_eq_arcState (pr : SteerProfiles) (P : Planting 1) {s γ u0 : ℝ}
    (hp : P.p 0 = Mat2.unitAt s) (hA : 0 < P.A0) (hN : P.Nlay 0 ≠ 0)
    (hγ : Real.sqrt P.A0 * Real.sin s = γ) (hu : P.Nlay 0 / Real.sqrt P.A0 = u0)
    {U : Set (StageState 1)} {a c : ℝ} {x : ℝ → StageState 1}
    (hsol : ODE.SolvesOn (StageField.growthField pr P) U a c x) (seed : ℝ)
    (h0 : x a = Stage1GrowthSet.arcState u0 seed) :
    ∀ t ∈ Icc a c, x t = Stage1GrowthSet.arcState u0 (seed * Real.exp (γ * (t - a))) := by
  subst hγ hu
  exact Stage1Explicit.growthRun_eq pr P hp hA hN hsol seed h0

/-- Along such a run, `Pamp = -seed e^{γ (t - a)}`. -/
theorem run_Pamp_eq (pr : SteerProfiles) (P : Planting 1) {s γ u0 : ℝ}
    (hp : P.p 0 = Mat2.unitAt s) (hA : 0 < P.A0) (hN : P.Nlay 0 ≠ 0)
    (hγ : Real.sqrt P.A0 * Real.sin s = γ) (hu : P.Nlay 0 / Real.sqrt P.A0 = u0)
    {U : Set (StageState 1)} {a c : ℝ} {x : ℝ → StageState 1}
    (hsol : ODE.SolvesOn (StageField.growthField pr P) U a c x) (seed : ℝ)
    (h0 : x a = Stage1GrowthSet.arcState u0 seed) :
    ∀ t ∈ Icc a c, Readings.Pamp (x t) 0 = -seed * Real.exp (γ * (t - a)) := by
  intro t ht
  rw [Readings.Pamp, run_eq_arcState pr P hp hA hN hγ hu hsol seed h0 t ht,
    Stage1GrowthSet.Theta_arcState, neg_mul]

/-- For a negative seed, `Pamp` increases strictly along the run. -/
theorem run_Pamp_strictMonoOn (pr : SteerProfiles) (P : Planting 1) {s γ u0 : ℝ}
    (hp : P.p 0 = Mat2.unitAt s) (hA : 0 < P.A0) (hN : P.Nlay 0 ≠ 0)
    (hγ : Real.sqrt P.A0 * Real.sin s = γ) (hu : P.Nlay 0 / Real.sqrt P.A0 = u0) (hγpos : 0 < γ)
    {U : Set (StageState 1)} {a c : ℝ} {x : ℝ → StageState 1}
    (hsol : ODE.SolvesOn (StageField.growthField pr P) U a c x) {seed : ℝ} (hseed : seed < 0)
    (h0 : x a = Stage1GrowthSet.arcState u0 seed) :
    StrictMonoOn (fun t ↦ Readings.Pamp (x t) 0) (Icc a c) := by
  refine ((Stage2GrowthExists.strictMono_neg_mul_exp (a := a) hseed hγpos).strictMonoOn
      (Icc a c)).congr
    fun t ht ↦ ?_
  change -(seed * Real.exp (γ * (t - a))) = Readings.Pamp (x t) 0
  rw [Readings.Pamp, run_eq_arcState pr P hp hA hN hγ hu hsol seed h0 t ht,
    Stage1GrowthSet.Theta_arcState]

/-- For a nonpositive seed, the run up to `a + h` stays on the arc. -/
theorem run_mem_arc (pr : SteerProfiles) (P : Planting 1) {s γ u0 : ℝ}
    (hp : P.p 0 = Mat2.unitAt s) (hA : 0 < P.A0) (hN : P.Nlay 0 ≠ 0)
    (hγ : Real.sqrt P.A0 * Real.sin s = γ) (hu : P.Nlay 0 / Real.sqrt P.A0 = u0) (hγ0 : 0 ≤ γ)
    {U : Set (StageState 1)} {a c h : ℝ} {x : ℝ → StageState 1}
    (hsol : ODE.SolvesOn (StageField.growthField pr P) U a c x) {seed : ℝ} (hseed : seed ≤ 0)
    (h0 : x a = Stage1GrowthSet.arcState u0 seed) (hc : c ≤ a + h) :
    ∀ t ∈ Icc a c, x t ∈ Stage1GrowthSet.arc u0 seed γ h := by
  intro t ht
  rw [run_eq_arcState pr P hp hA hN hγ hu hsol seed h0 t ht]
  exact Stage1GrowthSet.exponential_mem_arc hseed hγ0 ⟨ht.1, ht.2.trans hc⟩

end Stage1Plant
end StageAux
end Skeleton
end AffineCore
