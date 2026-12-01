/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.AngleForm
import AffineCore.Gauge.Proofs.TimeRegularity.PairAngleSizes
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
# Lemma 4.17 (i): angles are sums of gaps

The angle from the base to layer `k` is `s_*` plus the gaps `ϑ_q` for `2 ≤ q ≤ k`, and the angle
between layers `i < k` is the sum of the gaps from `i + 1` to `k` (`AngleFormSumsStatement.proof`).
The gaps telescope, since `ϑ_q` is the difference of consecutive tilts.
-/

public section

noncomputable section

namespace AffineCore

namespace TimeRegularity

open StageAnalysis

namespace AngleFormSumsStatement

/-- The gaps telescope: `∑_{i < q ≤ k} ϑ_q = tilt_k - tilt_i`. -/
theorem sum_vartheta_Ioc_417i (S : SkeletonReadout) (t : ℝ) (i k : ℕ) (hik : i ≤ k) :
    ∑ q ∈ Finset.Ioc i k, S.vartheta q t = S.tilt k t - S.tilt i t := by
  have h := TimeRegularity.SizesZ7Closed.sum_Ioc_sub (fun j ↦ S.tilt j t) i k hik
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl ?_
  intro q _
  rfl

/-- The angle from the base to layer `m ≥ 1` is the angle to layer `1` plus the gaps `ϑ_q` for
`2 ≤ q ≤ m`. -/
private theorem theta0k_split_417i (S : SkeletonReadout) (t : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    S.thetaPair 0 m t = S.thetaPair 0 1 t + ∑ q ∈ Finset.Icc 2 m, S.vartheta q t := by
  have hIcc : Finset.Icc 2 m = Finset.Ioc 1 m := by rfl
  rw [hIcc, sum_vartheta_Ioc_417i S t 1 m hm]
  change S.tilt m t - S.tilt 0 t = (S.tilt 1 t - S.tilt 0 t) + (S.tilt m t - S.tilt 1 t)
  ring

/-- Under Lemma S (b), every planting time is at least the first one. -/
theorem tIn_one_le (W : StageWindows) (P : DesignParams) (ε N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (hb : Timeline W P ε N1 k S) (m : ℕ) (hm : 1 ≤ m) :
    S.tIn 1 ≤ S.tIn m := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hb.2.2.1 n hn
    rw [← h₄]
    linarith

/-- Under Lemma S (b), the window of every stage lies in the window of the first stage. -/
private theorem Wwin_subset_Iwin_one (W : StageWindows) (P : DesignParams)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (hb : Timeline W P ε N1 k S) (l : ℕ)
    (hl : 1 ≤ l) : S.Wwin l ⊆ S.Iwin 1 := by
  intro t ht
  obtain ⟨ht₁, ht₂⟩ := ht
  obtain ⟨-, -, -, -, h₅, -⟩ := hb.2.2.1 l hl
  exact ⟨(tIn_one_le W P ε N1 k S hb l hl).trans ht₁, lt_of_le_of_lt ht₂ h₅⟩

end AngleFormSumsStatement

/-- Lemma 4.17 (i) for every readout in standing. -/
theorem AngleFormSumsStatement.proof : AngleFormSumsStatement := by
  unfold AngleFormSumsStatement
  intro W P B ε N1 kk S hS l hl
  unfold AngleFormSums
  intro t ht
  have h01 : S.thetaPair 0 1 t = P.sStar :=
    hS.facts.e.1 t
      (TimeRegularity.AngleFormSumsStatement.Wwin_subset_Iwin_one W P ε N1 kk S hS.facts.b l hl
        ht)
  refine ⟨?_, ?_⟩
  · intro m hm _
    rw [TimeRegularity.AngleFormSumsStatement.theta0k_split_417i S t m hm, h01]
  · intro i m _ him _
    exact (TimeRegularity.AngleFormSumsStatement.sum_vartheta_Ioc_417i S t i m him.le).symm

end TimeRegularity

end AffineCore
