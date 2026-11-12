/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along
import AffineCore.Framework.ODE.Flow
import AffineCore.Framework.ODE.HittingWindow
import AffineCore.Design.Statement.Protocol.StageField
public import AffineCore.Design.Statement.Protocol.Protocol
import BoussinesqBlowup.ReducedSystem.Prufer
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
# Signs and monotonicity of the growing amplitude

The amplitude `Pamp = -Θ` is positive exactly when `Θ < 0`, and then `Ω < 0` exactly when the slope
is positive. Along a solution of the stage field `Pamp' = -a Ω` and `(log Pamp)' = a · slope`, so a
positive coefficient and slope make the amplitude strictly increasing and give exponential bounds
from rate bounds. The `growthAmp` versions apply this to the growth flow and give the hit of the
target (`target_le_growthAmp`).
-/

public section

noncomputable section

open Set Filter Topology
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux

/-- `Pamp > 0` exactly when `Θ < 0`. -/
theorem Pamp_pos_iff {m : ℕ} (x : StageState m) (i : Fin m) :
    0 < Readings.Pamp x i ↔ x.Theta i < 0 := by
  unfold Readings.Pamp
  exact neg_pos

/-- For `Θ < 0`, `Ω < 0` exactly when the slope `Ω/Θ` is positive. -/
private theorem Omega_neg_iff_slope_pos {m : ℕ} (x : StageState m) (i : Fin m)
    (hΘ : x.Theta i < 0) :
    x.Omega i < 0 ↔ 0 < Readings.slope x i := by
  unfold Readings.slope
  rw [div_pos_iff]
  constructor
  · intro h
    exact Or.inr ⟨h, hΘ⟩
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact absurd h (not_lt.2 hΘ.le)
    · exact h

/-- For `Θ < 0`, `Ω ≥ 0` exactly when the slope is nonpositive. -/
private theorem Omega_nonneg_iff_slope_nonpos {m : ℕ} (x : StageState m) (i : Fin m)
    (hΘ : x.Theta i < 0) :
    0 ≤ x.Omega i ↔ Readings.slope x i ≤ 0 := by
  rw [← not_lt, Omega_neg_iff_slope_pos x i hΘ, not_lt]

/-- For `Θ < 0` at `tb`, the landing value is nonnegative exactly when the top slope is
nonpositive. -/
theorem landing_nonneg_iff (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : Protocol.StageSetup m) (l : ℝ)
    (hΘ : (S.family pr th l (S.tb pr th)).Theta (Fin.last m) < 0) :
    0 ≤ S.landing pr th l ↔ Readings.slope (S.family pr th l (S.tb pr th)) (Fin.last m) ≤ 0 :=
  Omega_nonneg_iff_slope_nonpos _ _ hΘ

/-- Along a solution the amplitude is continuous. -/
theorem continuousOn_Pamp_of_solvesOn {m : ℕ} {v : ℝ → StageState m → StageState m}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn v U a b x) (i : Fin m) :
    ContinuousOn (fun s ↦ Readings.Pamp (x s) i) (Icc a b) :=
  ((StageState.continuous_Theta i).comp_continuousOn hx.cont).neg

/-- Along a solution of the stage field with `Pamp > 0`, `(log Pamp)' = acoef · slope`. -/
theorem hasDerivAt_log_Pamp_of_solvesOn {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m) {t : ℝ}
    (ht : t ∈ Ioo a b) (hpos : 0 < Readings.Pamp (x t) i) :
    HasDerivAt (fun s ↦ Real.log (Readings.Pamp (x s) i))
      (Readings.acoef eta P t (x t) i * Readings.slope (x t) i) t := by
  have h := Along.hasDerivAt_logP hx ht i ((Pamp_pos_iff (x t) i).1 hpos)
  rw [Readings.slope, ← mul_div_assoc]
  exact h

/-- Along a solution with `acoef > 0` and `Ω < 0`, the amplitude is strictly increasing. -/
theorem strictMonoOn_Pamp_of_solvesOn {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (ha : ∀ t ∈ Ioo a b, 0 < Readings.acoef eta P t (x t) i)
    (hOm : ∀ t ∈ Ioo a b, (x t).Omega i < 0) :
    StrictMonoOn (fun s ↦ Readings.Pamp (x s) i) (Icc a b) :=
  ReducedSystem.strictMonoOn_of_hasDerivAt_pos (continuousOn_Pamp_of_solvesOn hx i)
    (fun t ht ↦ Along.hasDerivAt_Pamp hx ht i)
    (fun t ht ↦ by
      show 0 < -(Readings.acoef eta P t (x t) i * (x t).Omega i)
      have hneg := mul_neg_of_pos_of_neg (ha t ht) (hOm t ht)
      linarith)

/-- Along a solution with positive amplitude, `acoef > 0` and positive slope, the amplitude is
strictly increasing. -/
private theorem strictMonoOn_Pamp_of_slope_pos {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hP : ∀ t ∈ Ioo a b, 0 < Readings.Pamp (x t) i)
    (ha : ∀ t ∈ Ioo a b, 0 < Readings.acoef eta P t (x t) i)
    (hu : ∀ t ∈ Ioo a b, 0 < Readings.slope (x t) i) :
    StrictMonoOn (fun s ↦ Readings.Pamp (x s) i) (Icc a b) :=
  strictMonoOn_Pamp_of_solvesOn hx i ha (fun t ht ↦
    (Omega_neg_iff_slope_pos (x t) i ((Pamp_pos_iff (x t) i).1 (hP t ht))).2 (hu t ht))

/-- Along a solution with `acoef · slope ≥ lo`, `Pamp (a) e^{lo (t - a)} ≤ Pamp (t)`. -/
theorem mul_exp_le_Pamp_of_solvesOn {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hP : ∀ t ∈ Icc a b, 0 < Readings.Pamp (x t) i) {lo : ℝ}
    (hrate : ∀ t ∈ Ioo a b, lo ≤ Readings.acoef eta P t (x t) i * Readings.slope (x t) i)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Readings.Pamp (x a) i * Real.exp (lo * (t - a)) ≤ Readings.Pamp (x t) i :=
  ODE.mul_exp_le_of_le_deriv_log (P := fun s ↦ Readings.Pamp (x s) i)
    (L' := fun s ↦ Readings.acoef eta P s (x s) i * Readings.slope (x s) i)
    (continuousOn_Pamp_of_solvesOn hx i) hP
    (fun s hs ↦ hasDerivAt_log_Pamp_of_solvesOn hx i hs (hP s (Ioo_subset_Icc_self hs))) hrate ht

/-- Along a solution with `acoef · slope ≤ hi`, `Pamp (t) ≤ Pamp (a) e^{hi (t - a)}`. -/
theorem Pamp_le_mul_exp_of_solvesOn {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hP : ∀ t ∈ Icc a b, 0 < Readings.Pamp (x t) i) {hi : ℝ}
    (hrate : ∀ t ∈ Ioo a b, Readings.acoef eta P t (x t) i * Readings.slope (x t) i ≤ hi)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Readings.Pamp (x t) i ≤ Readings.Pamp (x a) i * Real.exp (hi * (t - a)) :=
  ODE.le_mul_exp_of_deriv_log_le (P := fun s ↦ Readings.Pamp (x s) i)
    (L' := fun s ↦ Readings.acoef eta P s (x s) i * Readings.slope (x s) i)
    (continuousOn_Pamp_of_solvesOn hx i) hP
    (fun s hs ↦ hasDerivAt_log_Pamp_of_solvesOn hx i hs (hP s (Ioo_subset_Icc_self hs))) hrate ht

/-- The growth amplitude at the planting time is the planted amplitude. -/
theorem growthAmp_tin (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : Protocol.StageSetup m) :
    S.growthAmp pr th S.tin = Readings.Pamp S.x0 (Fin.last m) := by
  unfold Protocol.StageSetup.growthAmp Protocol.StageSetup.virtualGrowth
  rw [ODE.flow_self]

/-- Along the growth flow with `acoef > 0` and `Ω < 0`, the growth amplitude is strictly
increasing. -/
theorem strictMonoOn_growthAmp (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : Protocol.StageSetup m) {c : ℝ}
    (hx : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin c (S.virtualGrowth pr th))
    (ha : ∀ t ∈ Ioo S.tin c,
      0 < Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m))
    (hOm : ∀ t ∈ Ioo S.tin c, (S.virtualGrowth pr th t).Omega (Fin.last m) < 0) :
    StrictMonoOn (S.growthAmp pr th) (Icc S.tin c) :=
  strictMonoOn_Pamp_of_solvesOn hx (Fin.last m) ha hOm

/-- Along the growth flow with positive amplitude, coefficient and slope, the growth amplitude is
strictly increasing. -/
theorem strictMonoOn_growthAmp_of_slope_pos (pr : SteerProfiles) (th : StageField.Thresholds)
    {m : ℕ} (S : Protocol.StageSetup m) {c : ℝ}
    (hx : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin c (S.virtualGrowth pr th))
    (hP : ∀ t ∈ Ioo S.tin c, 0 < S.growthAmp pr th t)
    (ha : ∀ t ∈ Ioo S.tin c,
      0 < Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t) (Fin.last m))
    (hu : ∀ t ∈ Ioo S.tin c, 0 < Readings.slope (S.virtualGrowth pr th t) (Fin.last m)) :
    StrictMonoOn (S.growthAmp pr th) (Icc S.tin c) :=
  strictMonoOn_Pamp_of_slope_pos hx (Fin.last m) hP ha hu

/-- Along the growth flow with `acoef · slope ≥ lo`, the growth amplitude is at least its planted
value times `e^{lo (t - tin)}`. -/
private theorem mul_exp_le_growthAmp (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : Protocol.StageSetup m) {c : ℝ}
    (hx : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin c (S.virtualGrowth pr th))
    (hP : ∀ t ∈ Icc S.tin c, 0 < S.growthAmp pr th t) {lo : ℝ}
    (hrate : ∀ t ∈ Ioo S.tin c, lo ≤ Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t)
      (Fin.last m) * Readings.slope (S.virtualGrowth pr th t) (Fin.last m))
    {t : ℝ} (ht : t ∈ Icc S.tin c) :
    S.growthAmp pr th S.tin * Real.exp (lo * (t - S.tin)) ≤ S.growthAmp pr th t :=
  mul_exp_le_Pamp_of_solvesOn hx (Fin.last m) hP hrate ht

/-- If the planted amplitude times `e^{lo τ}` reaches the target, the growth amplitude at `tin + τ`
does. -/
theorem target_le_growthAmp (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : Protocol.StageSetup m) {c lo τ : ℝ}
    (hx : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin c (S.virtualGrowth pr th))
    (hP : ∀ t ∈ Icc S.tin c, 0 < S.growthAmp pr th t)
    (hrate : ∀ t ∈ Ioo S.tin c, lo ≤ Readings.acoef pr.eta S.P t (S.virtualGrowth pr th t)
      (Fin.last m) * Readings.slope (S.virtualGrowth pr th t) (Fin.last m))
    (hτ : 0 ≤ τ) (hfit : S.tin + τ ≤ c)
    (htarget : S.inp.target ≤ S.growthAmp pr th S.tin * Real.exp (lo * τ)) :
    S.inp.target ≤ S.growthAmp pr th (S.tin + τ) := by
  have h := mul_exp_le_growthAmp pr th S hx hP hrate (t := S.tin + τ) ⟨by linarith, hfit⟩
  rw [show S.tin + τ - S.tin = τ by ring] at h
  exact htarget.trans h

end StageAux
end Skeleton
end AffineCore
