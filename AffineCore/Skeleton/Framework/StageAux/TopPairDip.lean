/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Along

import AffineCore.Framework.ODE.Sturm
public import AffineCore.Skeleton.Framework.StageAux.TopPairSign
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
import Mathlib.Topology.Sheaves.Init

/-!
# The top pair through a dip

During a dip the coefficient `b` of a layer may turn negative, so the slope `Omega / Theta` can drop
below zero. As long as `a > 0`, `c₀ a ≤ k`, `|b| ≤ c₀ k` and `k (b - a) < π/2`, the Sturm comparison
of `ODE.no_overturning` keeps `Theta < 0` and the slope above `-c₀ tan(k (t - a))`
(`pair_dip_of_solvesOn`), and the amplitude shrinks at most by the factor
`e^{-k tan(k (b - a)) (t - a)}` (`Pamp_ge_mul_exp_dip`).
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace TopPairDip

/-- Along a solution on `[a, b]` with `0 < a_i`, `c₀ a_i ≤ k`, `|b_i| ≤ c₀ k`, `k (b - a) < π/2`,
and `Theta_i < 0`, `Omega_i ≤ 0` at the start, `Theta_i` stays negative and the slope stays at least
`-c₀ tan(k (t - a))`. -/
theorem pair_dip_of_solvesOn {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m) {k c₀ : ℝ}
    (hk : 0 < k) (hc₀ : 0 < c₀) (hlen : k * (b - a) < Real.pi / 2)
    (hac : ∀ t ∈ Ioo a b, 0 < Readings.acoef eta P t (x t) i)
    (hak : ∀ t ∈ Ioo a b, c₀ * Readings.acoef eta P t (x t) i ≤ k)
    (hbk : ∀ t ∈ Ioo a b, |Readings.bcoef P (x t) i| ≤ c₀ * k)
    (hΘ0 : (x a).Theta i < 0) (hΩ0 : (x a).Omega i ≤ 0) :
    ∀ t ∈ Icc a b, (x t).Theta i < 0 ∧
      -(c₀ * Real.tan (k * (t - a))) ≤ Readings.slope (x t) i := by
  have h := ODE.no_overturning (Θ := fun t ↦ (x t).Theta i) (Ω := fun t ↦ (x t).Omega i) hk hc₀
    hlen ((StageState.continuous_Theta _).comp_continuousOn hx.cont)
    ((StageState.continuous_Omega _).comp_continuousOn hx.cont)
    (fun t ht ↦ Along.hasDerivAt_Theta hx ht i) (fun t ht ↦ Along.hasDerivAt_Omega hx ht i)
    hac hak hbk hΘ0 hΩ0
  intro t ht
  exact ⟨(h t ht).1, (h t ht).2.1⟩

/-- Under the same hypotheses, `Pamp_i(t) ≥ Pamp_i(a) e^{-k tan(k (b - a)) (t - a)}` on `[a, b]`. -/
theorem Pamp_ge_mul_exp_dip {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m) {k c₀ : ℝ}
    (hk : 0 < k) (hc₀ : 0 < c₀) (hlen : k * (b - a) < Real.pi / 2)
    (hac : ∀ t ∈ Ioo a b, 0 < Readings.acoef eta P t (x t) i)
    (hak : ∀ t ∈ Ioo a b, c₀ * Readings.acoef eta P t (x t) i ≤ k)
    (hbk : ∀ t ∈ Ioo a b, |Readings.bcoef P (x t) i| ≤ c₀ * k)
    (hΘ0 : (x a).Theta i < 0) (hΩ0 : (x a).Omega i ≤ 0) :
    ∀ t ∈ Icc a b, Readings.Pamp (x a) i * Real.exp (-(k * Real.tan (k * (b - a))) * (t - a)) ≤
      Readings.Pamp (x t) i := by
  have h := pair_dip_of_solvesOn hx i hk hc₀ hlen hac hak hbk hΘ0 hΩ0
  have hP : ∀ t ∈ Icc a b, 0 < Readings.Pamp (x t) i := fun t ht ↦
    (Pamp_pos_iff (x t) i).2 (h t ht).1
  have hrate : ∀ t ∈ Ioo a b,
      -(k * Real.tan (k * (b - a))) ≤ Readings.acoef eta P t (x t) i * Readings.slope (x t) i := by
    intro t ht
    have hsl := (h t (Ioo_subset_Icc_self ht)).2
    have ha := hac t ht
    have hθ0 : 0 ≤ k * (t - a) := mul_nonneg hk.le (by linarith [ht.1])
    have hθ1 : k * (t - a) ≤ k * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hk.le
    have htan : Real.tan (k * (t - a)) ≤ Real.tan (k * (b - a)) := by
      apply Real.strictMonoOn_tan.monotoneOn
      · exact ⟨by linarith [hθ0, Real.pi_pos], by linarith [hθ1, hlen]⟩
      · exact ⟨by linarith [hθ0, hθ1, Real.pi_pos], hlen⟩
      · exact hθ1
    have h1 : Readings.acoef eta P t (x t) i * -(c₀ * Real.tan (k * (t - a))) ≤
        Readings.acoef eta P t (x t) i * Readings.slope (x t) i :=
      mul_le_mul_of_nonneg_left hsl ha.le
    have h2 : c₀ * Readings.acoef eta P t (x t) i * Real.tan (k * (t - a)) ≤
        k * Real.tan (k * (b - a)) :=
      mul_le_mul (hak t ht) htan (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ0
        (by linarith [hθ1, hlen])) hk.le
    nlinarith [h1, h2]
  intro t ht
  exact mul_exp_le_Pamp_of_solvesOn hx i hP hrate ht

end TopPairDip
end StageAux
end Skeleton
end AffineCore
