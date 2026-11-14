/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Design.Statement.Windows
public import AffineCore.Design.Statement.TwoScale
public import AffineCore.Cascade.Statement.Envelopes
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
# Largeness of the first frequency

`Largeness` lists every condition the proof puts on `N₁`, in eleven clauses `LargenessN1` to
`LargenessN9`, `LargenessLetters` and `e < N₁`. Each compares an expression in the letters with a
function of `N₁` or of the tower `N_m` that tends to infinity, so each holds for all large `N₁`.
`ThresholdExists` states that one threshold `N_*` makes all of them hold at once. The book computes
the floors for the witness: `log N₁ ≥ 203^3` from `LargenessN1`, and far more from `LargenessN2`
once `ε` is small against the letters.
-/

public section

noncomputable section
open Real Set

namespace AffineCore

namespace Interface

/-- Every stage `m ≥ 1` has `m^2 ≤ log N_m`. -/
@[expose] def StagesSq (P : DesignParams) (N1 : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ 2 ≤ Real.log (N P N1 m)

/-- Every stage `m ≥ 2` has `(log N_m)^10 ≤ N_{m-1}`. -/
@[expose] def StagesLog (P : DesignParams) (N1 : ℝ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → Real.log (N P N1 m) ^ 10 ≤ N P N1 (m - 1)

/-- Every stage `m ≥ 1` has gauge `Π_m ≤ N_m^{5/Q_m}`. -/
@[expose] def StagesGauge (P : DesignParams) (N1 : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → gaugePi P N1 m ≤ N P N1 m ^ ((5 : ℝ) / (Q P m : ℝ))

/-- Every stage `m ≥ 1` has inverse core size `ℓ_m⁻¹ ≤ Π_m`. -/
@[expose] def StagesCell (P : DesignParams) (N1 : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → (ell P N1 m)⁻¹ ≤ gaugePi P N1 m

/-- The constant `2 (1 + C_W)(1 + ζ_hi + ζ_lo⁻¹)` in the first-stage gauge condition. -/
def CPi (W : LemmaSWindows) : ℝ := 2 * (1 + W.CW) * (1 + W.zetaHi + W.zetaLo⁻¹)

/-- The tower floor `Q_3^3 ≤ log N₁`. -/
@[expose] def LargenessN1 (P : DesignParams) (N1 : ℝ) : Prop :=
  (Q P 3 : ℝ) ^ 3 ≤ Real.log N1

/-- `log N₁` beats the error size and the frame letter: `max(ε⁻¹, C_K, 2) ≤ (5 + β) log N₁`. -/
@[expose] def LargenessN2 (W : LemmaSWindows) (ε N1 : ℝ) : Prop :=
  max (max ε⁻¹ W.CK) 2 ≤ (5 + beta) * Real.log N1

/-- For every stage `l ≥ 3`, `160 Q_{l-1} log log N_{l-2} ≤ log N_{l-2}`, and `4 log C_Σ ≤ log log
N₁`. -/
@[expose] def LargenessN3 (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) : Prop :=
  (∀ l : ℕ, 3 ≤ l →
    160 * (Q P (l - 1) : ℝ) * Real.log (Real.log (N P N1 (l - 2))) ≤ Real.log (N P N1 (l - 2))) ∧
  4 * Real.log W.CSig ≤ Real.log (Real.log N1)

/-- The first gauge `Π_1` is at least `2 C_ψ` and at least `C_ψ + 2 C_W σ₀`. -/
@[expose] def LargenessN4 (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) : Prop :=
  2 * P.Cpsi ≤ gaugePi P N1 1 ∧ P.Cpsi + 2 * W.CW * P.sigma0 ≤ gaugePi P N1 1

/-- The cores are not smaller than the gauge allows (`StagesCell`), `C_T ≤ Π_m` at every stage, and
the first gauge dominates `1 / (σ₀ sin s_*)` and `C_Π σ₀^2`. -/
@[expose] def LargenessN5 (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) : Prop :=
  StagesCell P N1 ∧ (∀ m : ℕ, 1 ≤ m → W.CT ≤ gaugePi P N1 m) ∧
  1 ≤ gaugePi P N1 1 * P.sigma0 * Real.sin P.sStar ∧
  CPi W * P.sigma0 ^ 2 ≤ gaugePi P N1 1

/-- The first gauge `Π_1` bounds the duration `(L₁ + 2 + 1/Λ₁)/(σ₀ sin s_*)` of the first stage,
computed with the largest admissible `k₁`, plus `C_T / σ₀`. -/
@[expose] def LargenessN6 (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) : Prop :=
  (logGain P N1 (fun j ↦ Q P j / 120) 1 + 2 + P.Lambda1⁻¹) / (P.sigma0 * Real.sin P.sStar) +
      W.CT / P.sigma0 ≤ gaugePi P N1 1

/-- The gauge bound `StagesGauge` and the log bound `StagesLog` hold along the tower. -/
@[expose] def LargenessN7 (P : DesignParams) (N1 : ℝ) : Prop :=
  StagesGauge P N1 ∧ StagesLog P N1

/-- The master threshold `K 0` is below `log N₁`, `7 K 0` times the level gain of every stage is at
most `s₀ / 2`, and `3 (log N_m)^2 ≤ N_m^{7/10}` at every stage. -/
@[expose] def LargenessN8 (P : DesignParams) (N1 : ℝ) (K : ℕ → ℝ) : Prop :=
  K 0 ≤ Real.log N1 ∧
  (∀ m : ℕ, 1 ≤ m → 7 * K 0 * levelGain P N1 m ≤ P.s0 / 2) ∧
  (∀ m : ℕ, 1 ≤ m → 3 * Real.log (N P N1 m) ^ 2 ≤ N P N1 m ^ ((7 : ℝ) / 10))

/-- `max(A₀^3, A₀/ε^2) ≤ c_Σ N₁^β`, the cores nest (`TwoScale.NestingLarge`), `m^2 ≤ log N_m`, and
`Q_m ≤ log N_{m-1}` from the second stage on. -/
@[expose] def LargenessN9 (W : LemmaSWindows) (P : DesignParams) (ε N1 : ℝ) : Prop :=
  max (P.A0 ^ 3) (P.A0 / ε ^ 2) ≤ W.cSig * N1 ^ beta ∧ TwoScale.NestingLarge W P N1 ∧
  StagesSq P N1 ∧ (∀ m : ℕ, 2 ≤ m → (Q P m : ℝ) ≤ Real.log (N P N1 (m - 1)))

/-- The gauge `Π_m` dominates the letters and clock envelopes that the cascade and Theorem A feed
into it, `N_m^β` exceeds `N_{m-1}^β` by the factor `4 C_Σ / (ε c_Σ)`, the landing condition holds,
and the log gain times the envelope of stage `m - 2` stays below `√c_Σ N_{m-1}^{β/2}`. -/
@[expose] def LargenessLetters (W : LemmaSWindows) (P : DesignParams) (ε N1 : ℝ) : Prop :=
  (∀ m : ℕ, 1 ≤ m →
    W.CSig * N P N1 (m - 1) ^ beta ≤ gaugePi P N1 m ∧
    Cascade.cascadeClockEnv W P N1 (m - 1) ≤ gaugePi P N1 m ∧ 1 ≤ gaugePi P N1 m) ∧
  (∀ m : ℕ, 2 ≤ m → 4 * W.CSig * N P N1 (m - 1) ^ beta ≤ ε * W.cSig * N P N1 m ^ beta) ∧
  (∀ m : ℕ, 2 ≤ m →
    P.Cpsi + 2 * W.CW * Cascade.cascadeClockEnv W P N1 (m - 1) ≤ gaugePi P N1 m) ∧
  (∀ m : ℕ, 1 ≤ m → max W.zetaHi ((1 + ε) * W.zetaLo⁻¹) *
    Cascade.cascadeClockEnv W P N1 (m - 1) ≤ gaugePi P N1 m) ∧
  Cascade.LargenessAfterLanding W P ε N1 ∧
  (∀ m : ℕ, 2 ≤ m →
    logGain P N1 (fun j ↦ Q P j / 120) m * Cascade.cascadeClockEnv W P N1 (m - 2) ≤
      Real.sqrt W.cSig * N P N1 (m - 1) ^ (beta / 2))

/-- Everything the proof asks of `N₁`: `e < N₁` and the clauses `LargenessN1` to `LargenessN9` and
`LargenessLetters`, for windows `W`, design `P`, error size `ε` and master thresholds `K`. -/
@[expose] def Largeness (W : LemmaSWindows) (P : DesignParams) (ε N1 : ℝ) (K : ℕ → ℝ) : Prop :=
  Real.exp 1 < N1 ∧ LargenessN1 P N1 ∧ LargenessN2 W ε N1 ∧ LargenessN3 W P N1 ∧
  LargenessN4 W P N1 ∧ LargenessN5 W P N1 ∧ LargenessN6 W P N1 ∧ LargenessN7 P N1 ∧
  LargenessN8 P N1 K ∧ LargenessN9 W P ε N1 ∧ LargenessLetters W P ε N1

/-- For valid windows, an admissible design, every `ε > 0` and every master sequence `K` there is a
threshold `N_*` such that `Largeness` holds for every `N₁ ≥ N_*`. -/
@[expose] def ThresholdExists : Prop :=
  ∀ W : LemmaSWindows, W.Valid → ∀ P : DesignParams, P.Admissible →
    ∀ ε : ℝ, 0 < ε → ∀ K : ℕ → ℝ, ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → Largeness W P ε N1 K

end Interface

end AffineCore
