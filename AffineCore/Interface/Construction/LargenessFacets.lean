/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Interface.Statement.Threshold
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
# Named clauses of the largeness hypothesis

`Interface.Largeness W P ε N1 K` lists everything the proof asks of the first frequency `N_1` (book
chapter 18, "Thresholds without values"): `e < N_1` and the clauses `LargenessN1` to `LargenessN9`
and `LargenessLetters`. Each clause and each fact inside it has a name, so that users can write
`h.n7` or `h.n7.gauge.at hm` instead of projections.

The stage facts at the end unfold the tower conditions at a single stage: the gauge bound
`Π_m ≤ N_m^(5/Q_m)`, the core bound `ℓ_m⁻¹ ≤ Π_m` and the landing condition of the cascade.
-/

public section

noncomputable section
open Real Set

namespace AffineCore

namespace Interface

/-- The largeness hypothesis gives `e < N_1`. -/
theorem Largeness.exp_one_lt {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ} {K : ℕ → ℝ}
    (h : Largeness W P ε N1 K) : Real.exp 1 < N1 :=
  h.1

/-- The clause `LargenessN2`: `max (ε⁻¹, C_K, 2) ≤ (5 + β) log N_1`. -/
theorem Largeness.n2 {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ} {K : ℕ → ℝ}
    (h : Largeness W P ε N1 K) : LargenessN2 W ε N1 :=
  h.2.2.1

/-- The clause `LargenessN5`: core sizes and the first gauge against the letters. -/
theorem Largeness.n5 {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ} {K : ℕ → ℝ}
    (h : Largeness W P ε N1 K) : LargenessN5 W P N1 :=
  h.2.2.2.2.2.1

/-- The clause `LargenessN6`: the first gauge `Π_1` bounds the length of the first stage in clock
units, with the largest admissible `k_1`, plus `C_T / σ_0`. -/
theorem Largeness.n6 {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ} {K : ℕ → ℝ}
    (h : Largeness W P ε N1 K) : LargenessN6 W P N1 :=
  h.2.2.2.2.2.2.1

/-- The clause `LargenessN7`: the gauge and log bounds along the tower. -/
theorem Largeness.n7 {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ} {K : ℕ → ℝ}
    (h : Largeness W P ε N1 K) : LargenessN7 P N1 :=
  h.2.2.2.2.2.2.2.1

/-- The clause `LargenessN8`: the master thresholds `K` against `log N_1` and the level gains. -/
theorem Largeness.n8 {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ} {K : ℕ → ℝ}
    (h : Largeness W P ε N1 K) : LargenessN8 P N1 K :=
  h.2.2.2.2.2.2.2.2.1

/-- The clause `LargenessN9`: the datum against the first clock, the nesting of cores, and growth
of `log N_m`. -/
theorem Largeness.n9 {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ} {K : ℕ → ℝ}
    (h : Largeness W P ε N1 K) : LargenessN9 W P ε N1 :=
  h.2.2.2.2.2.2.2.2.2.1

/-- The clause `LargenessLetters`: the gauge dominates the letters and clock envelopes, and the
cascade's landing condition holds. -/
theorem Largeness.letters {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ} {K : ℕ → ℝ}
    (h : Largeness W P ε N1 K) : LargenessLetters W P ε N1 :=
  h.2.2.2.2.2.2.2.2.2.2

/-- From `LargenessN5`: no core is smaller than the gauge allows, `ℓ_m⁻¹ ≤ Π_m` at every stage. -/
theorem LargenessN5.cell {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ}
    (h : LargenessN5 W P N1) :
    StagesCell P N1 :=
  h.1

/-- From `LargenessN5`: `C_T ≤ Π_m` at every stage `m ≥ 1`. -/
theorem LargenessN5.CT_le_gauge {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ}
    (h : LargenessN5 W P N1) {m : ℕ} (hm : 1 ≤ m) :
    W.CT ≤ gaugePi P N1 m :=
  h.2.1 m hm

/-- From `LargenessN7`: the gauge bound `Π_m ≤ N_m^(5/Q_m)` along the tower. -/
theorem LargenessN7.gauge {P : DesignParams} {N1 : ℝ}
    (h : LargenessN7 P N1) :
    StagesGauge P N1 :=
  h.1

/-- From `LargenessN7`: the log bound `(log N_m)^10 ≤ N_{m-1}` from the second stage on. -/
theorem LargenessN7.log {P : DesignParams} {N1 : ℝ}
    (h : LargenessN7 P N1) :
    StagesLog P N1 :=
  h.2

/-- From `LargenessN8`: the master threshold `K 0` is at most `log N_1`. -/
theorem LargenessN8.master_zero {P : DesignParams} {N1 : ℝ} {K : ℕ → ℝ}
    (h : LargenessN8 P N1 K) :
    K 0 ≤ Real.log N1 :=
  h.1

/-- From `LargenessN8`: `7 K 0 levelGain_m ≤ s_0 / 2` at every stage. -/
theorem LargenessN8.master_levelGain {P : DesignParams} {N1 : ℝ} {K : ℕ → ℝ}
    (h : LargenessN8 P N1 K) {m : ℕ} (hm : 1 ≤ m) :
    7 * K 0 * levelGain P N1 m ≤ P.s0 / 2 :=
  h.2.1 m hm

/-- From `LargenessN8`: `3 (log N_m)² ≤ N_m^(7/10)` at every stage. -/
theorem LargenessN8.three_log_sq {P : DesignParams} {N1 : ℝ} {K : ℕ → ℝ}
    (h : LargenessN8 P N1 K) {m : ℕ} (hm : 1 ≤ m) :
    3 * Real.log (N P N1 m) ^ 2 ≤ N P N1 m ^ ((7 : ℝ) / 10) :=
  h.2.2 m hm

/-- From `LargenessN9`: the nesting condition `TwoScale.NestingLarge` of the cores. -/
theorem LargenessN9.nesting {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ}
    (h : LargenessN9 W P ε N1) :
    TwoScale.NestingLarge W P N1 :=
  h.2.1

/-- From `LargenessLetters`: `C_Σ N_{m-1}^β ≤ Π_m`. -/
theorem LargenessLetters.CSig_le_gauge {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ}
    (h : LargenessLetters W P ε N1) {m : ℕ} (hm : 1 ≤ m) :
    W.CSig * N P N1 (m - 1) ^ beta ≤ gaugePi P N1 m :=
  (h.1 m hm).1

/-- From `LargenessLetters`: the clock envelope of stage `m - 1` is at most `Π_m`. -/
theorem LargenessLetters.cascadeClockEnv_le_gauge {W : LemmaSWindows} {P : DesignParams}
    {ε N1 : ℝ} (h : LargenessLetters W P ε N1) {m : ℕ} (hm : 1 ≤ m) :
    Cascade.cascadeClockEnv W P N1 (m - 1) ≤ gaugePi P N1 m :=
  (h.1 m hm).2.1

/-- From `LargenessLetters`: every gauge `Π_m` with `m ≥ 1` is at least one. -/
theorem LargenessLetters.one_le_gauge {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ}
    (h : LargenessLetters W P ε N1) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ gaugePi P N1 m :=
  (h.1 m hm).2.2

/-- From `LargenessLetters`: the landing condition `Cascade.LargenessAfterLanding`. -/
theorem LargenessLetters.afterLanding {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ}
    (h : LargenessLetters W P ε N1) :
    Cascade.LargenessAfterLanding W P ε N1 :=
  h.2.2.2.2.1

/-- The gauge bound at one stage: `Π_m ≤ N_m^(5/Q_m)`. -/
theorem StagesGauge.at {P : DesignParams} {N1 : ℝ}
    (h : StagesGauge P N1) {m : ℕ} (hm : 1 ≤ m) :
    gaugePi P N1 m ≤ N P N1 m ^ ((5 : ℝ) / (Q P m : ℝ)) :=
  h m hm

/-- The core bound at one stage: `ℓ_m⁻¹ ≤ Π_m`. -/
theorem StagesCell.at {P : DesignParams} {N1 : ℝ}
    (h : StagesCell P N1) {m : ℕ} (hm : 1 ≤ m) :
    (ell P N1 m)⁻¹ ≤ gaugePi P N1 m :=
  h m hm

end Interface

end AffineCore
