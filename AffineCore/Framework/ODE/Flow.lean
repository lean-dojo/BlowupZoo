/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Framework.ODE.Solution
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
import Mathlib.Order.CompletePartialOrder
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
# The flow and uniqueness of solutions

`ODE.flow v U t0 x0 t` picks a solution of `x' = v t x` in `U` on `[t0, t]` from `x0` when one
exists and returns `x0` otherwise. With uniqueness (`UniqueSolutions`) the flow agrees with every
solution (`flow_eqOn`) and is itself a solution (`flow_solvesOn`).

Uniqueness follows from a local Lipschitz condition uniform in time (`LocLipschitzOn`,
`uniqueSolutions_of_locLipschitzOn`). The stage skeleton reads every trajectory off this flow.
-/

public section

noncomputable section

open Set Filter Topology Metric

namespace AffineCore
namespace ODE

/-- Solutions in `U` from `t0` are unique: any two solutions on `[t0, b]` with `b ≤ T` and the same
initial value agree on `[t0, b]`. -/
@[expose]
def UniqueSolutions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℝ → E → E) (U : Set E)
    (t0 T : ℝ) : Prop :=
  ∀ b, b ≤ T → ∀ x y : ℝ → E, SolvesOn v U t0 b x → SolvesOn v U t0 b y → x t0 = y t0 →
    EqOn x y (Icc t0 b)

/-- When the equation has no solution on `[t0, t]` from `x0`, the flow at `t` is `x0` by
convention. -/
private theorem flow_of_not_solvable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E}
    {U : Set E} {t0 : ℝ} {t : ℝ} {x0 : E} (h : ¬ Solvable v U t0 x0 t) : flow v U t0 x0 t = x0 := by
  rw [flow, dite_eq_right h]

/-- The flow starts at its initial value: `flow v U t0 x0 t0 = x0`. -/
theorem flow_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E} {U : Set E}
    {t0 : ℝ} {x0 : E} : flow v U t0 x0 t0 = x0 := by
  by_cases h : Solvable v U t0 x0 t0
  · rw [flow, dite_eq_left h]; exact h.2.choose_spec.2
  · exact flow_of_not_solvable h

/-- Under uniqueness, the flow from `x0` agrees on `[t0, T]` with any solution that starts at
`x0`. -/
theorem flow_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E} {U : Set E}
    {t0 : ℝ} {T : ℝ} {x0 : E} {x : ℝ → E} (hu : UniqueSolutions v U t0 T) (hx : SolvesOn v U t0 T x)
    (h0 : x t0 = x0) :
    EqOn (flow v U t0 x0) x (Icc t0 T) := by
  intro s hs
  have hsol : Solvable v U t0 x0 s := ⟨hs.1, x, hx.mono le_rfl hs.2, h0⟩
  rw [flow, dite_eq_left hsol]
  have h1 := hsol.2.choose_spec
  exact hu s hs.2 _ _ h1.1 (hx.mono le_rfl hs.2) (h1.2.trans h0.symm) ⟨hs.1, le_rfl⟩

/-- Under uniqueness and solvability on `[t0, T]`, the flow itself solves the equation on
`[t0, T]`. -/
theorem flow_solvesOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E}
    {U : Set E} {t0 T : ℝ} {x0 : E} (hu : UniqueSolutions v U t0 T) (h : Solvable v U t0 x0 T) :
    SolvesOn v U t0 T (flow v U t0 x0) := by
  obtain ⟨_, x, hx, h0⟩ := h
  exact hx.congr (flow_eqOn hu hx h0).symm

/-- Local Lipschitz condition uniform in time: every point of `U` has a ball inside `U` on which
`v t` is Lipschitz with one constant for all `t ∈ [t0, T]`. -/
@[expose] def LocLipschitzOn {E : Type*} [NormedAddCommGroup E] (v : ℝ → E → E) (U : Set E)
    (t0 T : ℝ) : Prop :=
  ∀ p ∈ U, ∃ K : NNReal, ∃ r > 0, ball p r ⊆ U ∧ ∀ t ∈ Icc t0 T, LipschitzOnWith K (v t) (ball p r)

/-- A field that is locally Lipschitz on `U` uniformly in time has unique solutions in `U`. -/
theorem uniqueSolutions_of_locLipschitzOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {U : Set E} {t0 T : ℝ} (hv : LocLipschitzOn v U t0 T) :
    UniqueSolutions v U t0 T := by
  intro b hb x y hx hy h0
  rcases lt_or_ge b t0 with hbt | hbt
  · intro s hs; exact absurd (hs.1.trans hs.2) (not_le.2 hbt)
  have key := induction_Icc hbt (fun s ↦ x s = y s) h0 ?_ ?_
  · exact fun s hs ↦ key s hs
  · intro s hs hprev
    have hsb : s ∈ Icc t0 b := ⟨hs.1.le, hs.2⟩
    have : (𝓝[Ico t0 s] s).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hs.1.ne]
      exact ⟨hs.1.le, le_rfl⟩
    have hsub : Ico t0 s ⊆ Icc t0 b := Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2)
    have hlx : Tendsto x (𝓝[Ico t0 s] s) (𝓝 (x s)) := ((hx.cont s hsb).mono hsub).tendsto
    have hly : Tendsto y (𝓝[Ico t0 s] s) (𝓝 (y s)) := ((hy.cont s hsb).mono hsub).tendsto
    exact tendsto_nhds_unique (hlx.congr' (eventually_nhdsWithin_of_forall hprev)) hly
  · intro s hs hupto
    have hsb : s ∈ Icc t0 b := ⟨hs.1, hs.2.le⟩
    have hxs : x s ∈ U := hx.mem s hsb
    obtain ⟨K, r, hr, _, hlip⟩ := hv (x s) hxs
    have heq : x s = y s := hupto s ⟨hs.1, le_rfl⟩
    have hevx : ∀ᶠ u in 𝓝[Icc t0 b] s, x u ∈ ball (x s) r :=
      (hx.cont s hsb).tendsto (isOpen_ball.mem_nhds (mem_ball_self hr))
    have hevy : ∀ᶠ u in 𝓝[Icc t0 b] s, y u ∈ ball (x s) r := by
      have := (hy.cont s hsb).tendsto (isOpen_ball.mem_nhds (mem_ball_self hr))
      rw [← heq] at this
      exact this
    obtain ⟨ε, hε, hballxy⟩ : ∃ ε > 0, ∀ u ∈ Icc t0 b, dist u s < ε →
        x u ∈ ball (x s) r ∧ y u ∈ ball (x s) r := by
      have := hevx.and hevy
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
      obtain ⟨ε, hε, h⟩ := this
      exact ⟨ε, hε, fun u hu hd ↦ h hd hu⟩
    refine ⟨ε / 2, half_pos hε, fun u hu hub ↦ ?_⟩
    have hsub : Icc s u ⊆ Icc t0 b := Icc_subset_Icc hs.1 hub
    have hin : ∀ w ∈ Ioo s u, x w ∈ ball (x s) r ∧ y w ∈ ball (x s) r := by
      intro w hw
      have hwb : w ∈ Icc t0 b := hsub (Ioo_subset_Icc_self hw)
      have hd : dist w s < ε := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hw.1)]
        linarith [hw.2, hu.2]
      exact hballxy w hwb hd
    have hxu : SolvesOn v U s u x := hx.mono hs.1 hub
    have hyu : SolvesOn v U s u y := hy.mono hs.1 hub
    have := SolvesOn.unique (fun w hw ↦ hlip w (hsub (Ioo_subset_Icc_self hw) |>.elim
      (fun h1 h2 ↦ ⟨h1, h2.trans hb⟩))) hxu hyu (fun w hw ↦ (hin w hw).1) (fun w hw ↦
        (hin w hw).2) heq
    exact this ⟨hu.1.le, le_rfl⟩

end ODE
end AffineCore
