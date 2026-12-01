/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along

public import AffineCore.Skeleton.Framework.StageAux.HitsSigns
import AffineCore.Framework.ODE.Comparison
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
# Signs and growth of a pair with positive coefficients

When `a > 0` and `b ≥ 0` the quadrant `Theta < 0`, `Omega < 0` is invariant for the pair
`Theta' = a Omega`, `Omega' = b Theta` (`pair_neg_of_solvesOn`), so the amplitude `Pamp = -Theta` is
positive and nondecreasing and the slope positive. `Pamp_div_ge_of_left` and `Pamp_div_le_of_rate`
turn this into lower and upper bounds on `Pamp` measured against a level.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace TopPairSign

/-- Along a solution on `[a, b]` with `a_i > 0` and `b_i ≥ 0` inside, starting with `Theta_i < 0`
and `Omega_i < 0`, both stay negative, `Pamp_i > 0` and the slope is positive on `[a, b]`. -/
theorem pair_neg_of_solvesOn {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hac : ∀ t ∈ Ioo a b, 0 < Readings.acoef eta P t (x t) i)
    (hbc : ∀ t ∈ Ioo a b, 0 ≤ Readings.bcoef P (x t) i)
    (hΘ0 : (x a).Theta i < 0) (hΩ0 : (x a).Omega i < 0) :
    ∀ t ∈ Icc a b, (x t).Theta i < 0 ∧ (x t).Omega i < 0 ∧
      0 < Readings.Pamp (x t) i ∧ 0 < Readings.slope (x t) i := by
  have h := ODE.quadrant_invariant_neg
    (Θ := fun t ↦ (x t).Theta i) (Ω := fun t ↦ (x t).Omega i)
    (ac := fun t ↦ Readings.acoef eta P t (x t) i) (bc := fun t ↦ Readings.bcoef P (x t) i)
    ((StageState.continuous_Theta _).comp_continuousOn hx.cont)
    ((StageState.continuous_Omega _).comp_continuousOn hx.cont)
    (fun t ht ↦ Along.hasDerivAt_Theta hx ht i) (fun t ht ↦ Along.hasDerivAt_Omega hx ht i)
    hac hbc hΘ0 hΩ0
  intro t ht
  obtain ⟨ hΘ, hΩ ⟩ := h t ht
  refine ⟨hΘ, hΩ, ?_, ?_⟩
  · unfold Readings.Pamp; linarith
  · unfold Readings.slope; exact div_pos_of_neg_of_neg hΩ hΘ

/-- If `Theta_i < 0` and the slope is positive, then `Omega_i < 0`. -/
theorem Omega_neg_of_slope_pos {m : ℕ} (x : StageState m) (i : Fin m) (hΘ : x.Theta i < 0)
    (hu : 0 < Readings.slope x i) : x.Omega i < 0 := by
  have hs : Readings.slope x i * x.Theta i = x.Omega i := by
    unfold Readings.slope; field_simp [hΘ.ne]
  rw [← hs]
  exact mul_neg_of_pos_of_neg hu hΘ

/-- Under the hypotheses of `pair_neg_of_solvesOn`, `Pamp_i` is monotone on `[a, b]`. -/
theorem Pamp_monotoneOn {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hac : ∀ t ∈ Ioo a b, 0 < Readings.acoef eta P t (x t) i)
    (hbc : ∀ t ∈ Ioo a b, 0 ≤ Readings.bcoef P (x t) i)
    (hΘ0 : (x a).Theta i < 0) (hΩ0 : (x a).Omega i < 0) :
    MonotoneOn (fun s ↦ Readings.Pamp (x s) i) (Icc a b) :=
  (strictMonoOn_Pamp_of_solvesOn hx i hac
    (fun t ht ↦
      (pair_neg_of_solvesOn hx i hac hbc hΘ0 hΩ0 t (Ioo_subset_Icc_self ht)).2.1)).monotoneOn

/-- Under the same hypotheses, if `Pamp_i(a) ≥ lo · level`, then `Pamp_i / level ≥ lo` on
`[a, b]`. -/
theorem Pamp_div_ge_of_left {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hac : ∀ t ∈ Ioo a b, 0 < Readings.acoef eta P t (x t) i)
    (hbc : ∀ t ∈ Ioo a b, 0 ≤ Readings.bcoef P (x t) i)
    (hΘ0 : (x a).Theta i < 0) (hΩ0 : (x a).Omega i < 0) {level lo : ℝ} (hlevel : 0 < level)
    (hleft : lo * level ≤ Readings.Pamp (x a) i) :
    ∀ t ∈ Icc a b, lo ≤ Readings.Pamp (x t) i / level := by
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hmono := Pamp_monotoneOn hx i hac hbc hΘ0 hΩ0 ha ht ht.1
  rw [le_div_iff₀ hlevel]
  exact hleft.trans hmono

/-- If `Pamp_i > 0` on `[a, b]`, its log rate `a_i · slope` is at most `hi ≥ 0`, and
`Pamp_i(a) / level · e^{hi (b - a)} ≤ cap`, then `Pamp_i / level ≤ cap` on `[a, b]`. -/
theorem Pamp_div_le_of_rate {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hP : ∀ t ∈ Icc a b, 0 < Readings.Pamp (x t) i) {hi level cap : ℝ} (hhi : 0 ≤ hi)
    (hlevel : 0 < level)
    (hrate : ∀ t ∈ Ioo a b, Readings.acoef eta P t (x t) i * Readings.slope (x t) i ≤ hi)
    (hcap : Readings.Pamp (x a) i / level * Real.exp (hi * (b - a)) ≤ cap) :
    ∀ t ∈ Icc a b, Readings.Pamp (x t) i / level ≤ cap := by
  intro t ht
  have h := Pamp_le_mul_exp_of_solvesOn hx i hP hrate ht
  have hexp : Real.exp (hi * (t - a)) ≤ Real.exp (hi * (b - a)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hhi)
  have hPa : 0 ≤ Readings.Pamp (x a) i := (hP a ⟨le_rfl, ht.1.trans ht.2⟩).le
  calc Readings.Pamp (x t) i / level ≤ Readings.Pamp (x a) i * Real.exp (hi * (t - a)) / level := by
        gcongr
    _ ≤ Readings.Pamp (x a) i * Real.exp (hi * (b - a)) / level := by gcongr
    _ = Readings.Pamp (x a) i / level * Real.exp (hi * (b - a)) := by ring
    _ ≤ cap := hcap

end TopPairSign
end StageAux
end Skeleton
end AffineCore
