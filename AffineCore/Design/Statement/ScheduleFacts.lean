/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Windows
public import AffineCore.Design.Statement.Schedule
public import AffineCore.Design.Statement.Rates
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
# The schedule facts

We state the inequalities that the schedule satisfies along any sequence of gradient scales `σ` that
obeys the clock law `SchedClockLaw`. The fifteen families `SchedS1` to `sched_S15` are the
separation of the gradient scales, the smallness of the tilts and tilt amplitudes, the size and
growth of the log gains, and the comparisons between the rates `Γ_j`, the steered rates
`X_j = Λ_j Γ_j`, the gauge `Π_j` and the frequency tower. `ScheduleFacts` collects them at every
stage, with the tilts, rates and amplitudes computed along `σ` by `tiltAlong`, `rateAlong`,
`steerRateAlong` and `tiltAmpAlong`.

The threshold forms `SchedS*Closed` and `ScheduleFactsClosed` say that for an admissible design and
`0 < εs ≤ 1/2` there is a threshold `Nstar` beyond which the facts hold for every `N1`, every
admissible `k` and every `σ` that obeys the clock law. The steps of Lemma S take `ScheduleFacts` of
the gradient scales of the readout as a hypothesis.
-/

public section

noncomputable section
open scoped BigOperators

namespace AffineCore

open TheoremA

/-- The clock law of the gradient scales up to stage `n`: `σ₀ = √A₀`, and `σ_j > 0` with
`c_Σ N_j ^ β ≤ σ_j² ≤ C_Σ N_j ^ β` for `1 ≤ j ≤ n`. -/
@[expose] def SchedClockLaw (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (sig : ℕ → ℝ) (n : ℕ) :
    Prop :=
  sig 0 = P.sigma0 ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ n →
      0 < sig j ∧ W.cSig * N P N1 j ^ beta ≤ sig j ^ 2 ∧ sig j ^ 2 ≤ W.CSig * N P N1 j ^ beta

/-- Separation of the gradient scales below stage `m`. Each `σ_j` satisfies `σ_{j-1}³ ≤ σ_j` and
`σ_{j-1} ≤ εs σ_j`, all `σ_q ≥ 1`, and the clock quotients satisfy
`σ_p / σ_{j-1} ≤ εs ^ (j - 1 - p)`. The sums of `σ_p`, of `σ_p²` and of the clock quotients are
dominated by their largest term, up to the factors `1 - εs` and `1 - εs²`. -/
@[expose] def SchedS1 (εs : ℝ) (sig : ℕ → ℝ) (m : ℕ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → sig (j - 1) ^ 3 ≤ sig j ∧ sig (j - 1) ≤ εs * sig j) ∧
  (∀ q : ℕ, q + 1 ≤ m → 1 ≤ sig q) ∧
  (∀ p j : ℕ, p + 1 ≤ j → j ≤ m → clockQuot sig p j ≤ εs ^ (j - 1 - p)) ∧
  (∀ p n : ℕ, n ≤ m → (1 - εs) * (∑ j ∈ Finset.Ioc p n, clockQuot sig p j) ≤ 1) ∧
  (∀ q : ℕ, q + 1 ≤ m →
    (1 - εs) * (∑ p ∈ Finset.range (q + 1), sig p) ≤ sig q ∧
    (1 - εs ^ 2) * (∑ p ∈ Finset.range (q + 1), sig p ^ 2) ≤ sig q ^ 2) ∧
  (∀ q : ℕ, 2 ≤ q → q ≤ m →
    (1 - εs) * (∑ p ∈ Finset.range (q - 1), clockQuot sig p q) ≤ εs)

/-- The square root form of the clock law below stage `m`:
`√c_Σ N_j ^ (β/2) ≤ σ_j ≤ √C_Σ N_j ^ (β/2)` with `σ_j > 0`. -/
@[expose]
def SchedS2 (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (sig : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
    0 < sig j ∧ Real.sqrt W.cSig * N P N1 j ^ (beta / 2) ≤ sig j ∧
      sig j ≤ Real.sqrt W.CSig * N P N1 j ^ (beta / 2)

/-- Smallness of the tilts `s_j` and tilt amplitudes `ϖ_j` from stage `2` to `m`: `0 < s_j ≤ εs`,
`ϖ_j = L_j s_j ≤ εs`, `C_S s_j ≤ εs`, `2 C_ϑ s_j` and `(C_φ + 2 C_ϑ) ϖ_j` are at most `εs s_*`, and
`ϖ_j ≤ εs s_{j-1}` from stage `3` on. The log gains satisfy `L_l ≤ Q_l log N_l` and
`L_l ≤ (log N_l)²`, and from stage `2` on `Q_l ≤ log N_{l-1}` and `L_l ≤ Q_l² log N_{l-1}`. -/
@[expose] def SchedS3 (W : LemmaSWindows) (P : DesignParams) (εs : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (s varpi : ℕ → ℝ) (m : ℕ) : Prop :=
  (∀ j : ℕ, 2 ≤ j → j ≤ m →
    0 < s j ∧ s j ≤ εs ∧ varpi j = logGain P N1 k j * s j ∧ varpi j ≤ εs ∧ W.CS * s j ≤ εs ∧
    2 * W.Cvth * s j ≤ εs * P.sStar ∧ (W.Cphi + 2 * W.Cvth) * varpi j ≤ εs * P.sStar) ∧
  (∀ j : ℕ, 3 ≤ j → j ≤ m → varpi j ≤ εs * s (j - 1)) ∧
  (∀ l : ℕ, 1 ≤ l → l ≤ m →
    logGain P N1 k l ≤ (Q P l : ℝ) * Real.log (N P N1 l) ∧
    logGain P N1 k l ≤ Real.log (N P N1 l) ^ 2 ∧
    (2 ≤ l →
      (Q P l : ℝ) ≤ Real.log (N P N1 (l - 1)) ∧
      logGain P N1 k l ≤ (Q P l : ℝ) ^ 2 * Real.log (N P N1 (l - 1))))

/-- The tails of the tilts are small: `Σ_{j < l ≤ n} s_l ≤ εs s_j` for `1 ≤ j ≤ n ≤ m`. -/
@[expose] def SchedS4 (εs : ℝ) (s : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ j n : ℕ, 1 ≤ j → j ≤ n → n ≤ m → (∑ l ∈ Finset.Ioc j n, s l) ≤ εs * s j

/-- Size and growth of the log gains up to stage `m`. Each `L_l` is positive with `1 ≤ εs L_l`,
`5 log N_l ≤ L_l`, `C_K ≤ L_l` and `c_Λ H₂ ≤ εs L_l`. From stage `2` on the log gains increase,
`(5 + β) Q_l L_{l-1} ≤ (Q_{l-1} / 120 + 5 + β) L_l`, and `L_l ≤ Q_l² L_{l-1}`. -/
@[expose] def SchedS5 (W : LemmaSWindows) (P : DesignParams) (εs : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) :
    Prop :=
  (∀ l : ℕ, 1 ≤ l → l ≤ m →
    0 < logGain P N1 k l ∧ 1 ≤ εs * logGain P N1 k l ∧
      5 * Real.log (N P N1 l) ≤ logGain P N1 k l ∧
      W.CK ≤ logGain P N1 k l ∧ P.cLam * P.H2 ≤ logGain P N1 k l ∧
      P.cLam * P.H2 ≤ εs * logGain P N1 k l) ∧
  (∀ l : ℕ, 2 ≤ l → l ≤ m →
    logGain P N1 k (l - 1) ≤ logGain P N1 k l ∧
    (5 + beta) * (Q P l : ℝ) * logGain P N1 k (l - 1) ≤
      ((Q P (l - 1) : ℝ) / 120 + 5 + beta) * logGain P N1 k l ∧
    logGain P N1 k l ≤ (Q P l : ℝ) ^ 2 * logGain P N1 k (l - 1))

/-- The log gain is small against the growth of the gradient scales: `L_j⁴ σ_{j-2}² ≤ εs σ_{j-1}`
for `2 ≤ j ≤ m`. -/
@[expose]
def SchedS6 (P : DesignParams) (εs : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (sig : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j ≤ m → logGain P N1 k j ^ 4 * sig (j - 2) ^ 2 ≤ εs * sig (j - 1)

/-- The clock law windows of consecutive stages are far apart, `C_Σ N_{j-1} ^ β ≤ εs² c_Σ N_j ^ β`,
and the amplitude `A₀` of the datum is small against the stages: `A₀ ≤ εs² σ₁²`,
`A₀ ≤ εs σ_{l-1} Γ_l` from stage `2` on, `A₀ ≤ εs² c_Σ N₁ ^ β` and `A₀³ ≤ c_Σ N₁ ^ β`. -/
@[expose] def SchedS7 (W : LemmaSWindows) (P : DesignParams) (εs : ℝ) (N1 : ℝ) (sig Gam : ℕ → ℝ)
    (m : ℕ) : Prop :=
  (∀ j : ℕ, 2 ≤ j → j ≤ m →
    W.CSig * N P N1 (j - 1) ^ beta ≤ εs ^ 2 * (W.cSig * N P N1 j ^ beta)) ∧
  (2 ≤ m → P.A0 ≤ εs ^ 2 * sig 1 ^ 2) ∧
  (∀ l : ℕ, 2 ≤ l → l ≤ m → P.A0 ≤ εs * unitU sig Gam l) ∧
  (1 ≤ m → P.A0 ≤ εs ^ 2 * (W.cSig * N P N1 1 ^ beta) ∧ P.A0 ^ 3 ≤ W.cSig * N P N1 1 ^ beta)

/-- The gauge `Π_j` of Theorem A dominates the sizes of the stages up to `m`. From stage `2` on it
bounds `σ_{j-1}` and `C_ψ + 2 C_W σ_{j-1}`, and with a factor `εs` the quantities `σ_{j-1}²`,
`C_Σ N_{j-1} ^ β`, `C_W σ_{j-1}` and `ζ_hi σ_{j-1}`, while `1 ≤ εs s_j σ_{j-1}`, `C_K ≤ s_j σ_{j-1}`
and `σ_{j-1} ℓ_j ≤ 1/4`. The steered rates `X_j = Λ_j Γ_j` increase, dominate `Γ_j` (at `j = 1` when
`Λ₁ ≥ 1`), and satisfy `X_i ≤ εs ^ (j + 1 - i) Π_j` and `Σ_{i ≤ j+1} X_i ^ n ≤ Π_j ^ n`. The first
gauge `Π₁` bounds the base quantities `A₀`, `C_ψ`, `C_W σ₀`, `ζ_hi σ₀` and `σ₀²` with a factor `εs`,
and the gauges increase. -/
@[expose]
def SchedS8 (W : LemmaSWindows) (P : DesignParams) (εs : ℝ) (N1 : ℝ) (sig s Gam Lam : ℕ → ℝ)
    (m : ℕ) : Prop :=
  (∀ j : ℕ, 2 ≤ j → j ≤ m →
    1 ≤ εs * (s j * sig (j - 1)) ∧
    sig (j - 1) ≤ gaugePi P N1 j ∧
    sig (j - 1) ^ 2 ≤ εs * gaugePi P N1 j ∧
    W.CSig * N P N1 (j - 1) ^ beta ≤ εs * gaugePi P N1 j ∧
    P.Cpsi + 2 * W.CW * sig (j - 1) ≤ gaugePi P N1 j ∧
    sig (j - 1) * ell P N1 j ≤ 1 / 4 ∧
    W.CW * sig (j - 1) ≤ εs * gaugePi P N1 j ∧
    W.zetaHi * sig (j - 1) ≤ εs * gaugePi P N1 j ∧
    W.CK ≤ s j * sig (j - 1) ∧
    W.CK ^ 2 ≤ s j ^ 2 * gaugePi P N1 j ∧
    W.zetaHi * W.CK ≤ s j * gaugePi P N1 j) ∧
  (∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → W.CW * sig (j - 1) * sig j ≤ εs * N P N1 j ^ beta) ∧
  (1 ≤ m →
    P.A0 ≤ εs * gaugePi P N1 1 ∧ P.Cpsi + 2 * W.CW * P.sigma0 ≤ gaugePi P N1 1 ∧
      1 ≤ gaugePi P N1 1 ∧ W.zetaHi ≤ gaugePi P N1 1 ∧
      W.CW * P.sigma0 ≤ εs * gaugePi P N1 1 ∧ P.Cpsi ≤ εs * gaugePi P N1 1) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ m → gaugePi P N1 1 ≤ gaugePi P N1 j) ∧
  (∀ j : ℕ, 2 ≤ j → j ≤ m → Gam j ≤ rateX Gam Lam j) ∧
  (1 ≤ m → 1 ≤ P.Lambda1 → Gam 1 ≤ rateX Gam Lam 1) ∧
  (∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
    rateX Gam Lam j ≤ rateX Gam Lam (j + 1) ∧
    rateX Gam Lam (j + 1) ≤ εs * gaugePi P N1 j ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ j + 1 → rateX Gam Lam i ≤ εs ^ (j + 1 - i) * gaugePi P N1 j) ∧
    ∀ n : ℕ, 1 ≤ n → (∑ i ∈ Finset.Icc 1 (j + 1), rateX Gam Lam i ^ n) ≤ gaugePi P N1 j ^ n) ∧
  ((1 ≤ m → W.zetaHi * sig 0 ≤ εs * gaugePi P N1 1 ∧ sig 0 ^ 2 ≤ εs * gaugePi P N1 1) ∧
    (∀ j : ℕ, j ≤ m → 0 < N P N1 j) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ m → Gam j ≤ gaugePi P N1 j) ∧
    (∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → gaugePi P N1 j ≤ gaugePi P N1 (j + 1)))

/-- Identities and two-sided bounds between the tilts, the rates and the tilt amplitudes. From stage
`2` on, `s_j σ_{j-1} = L_j σ_{j-2}`, the rate `Γ_j` lies between `(1 - εs) L_j σ_{j-2}` and
`L_j σ_{j-2}`, the steered rate `X_j = L_j Γ_j` lies between `(1 - εs) L_j² σ_{j-2}` and
`L_j² σ_{j-2}`, and the tilt amplitude is `ϖ_j = L_j s_j`, with `Γ_j ≤ εs X_j`, `s_j ≤ εs ϖ_j` and
`ϖ_j Γ_j = s_j X_j`. At stage `1`, `Γ₁ = σ₀ sin s_*` lies between `(s_* - s_*³/6) σ₀` and `s_* σ₀`,
and `X₁ = Λ₁ Γ₁`. -/
@[expose] def SchedS9 (P : DesignParams) (εs : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (sig s Gam Lam varpi : ℕ → ℝ)
    (m : ℕ) : Prop :=
  (∀ j : ℕ, 2 ≤ j → j ≤ m →
    s j * sig (j - 1) = logGain P N1 k j * sig (j - 2) ∧
    Gam j ≤ logGain P N1 k j * sig (j - 2) ∧
    (1 - εs) * (logGain P N1 k j * sig (j - 2)) ≤ Gam j ∧
    Gam j ≤ s j * sig (j - 1) ∧
    s j * sig (j - 1) ≤ (1 + εs) * Gam j ∧
    rateX Gam Lam j = logGain P N1 k j * Gam j ∧
    rateX Gam Lam j ≤ logGain P N1 k j ^ 2 * sig (j - 2) ∧
    (1 - εs) * (logGain P N1 k j ^ 2 * sig (j - 2)) ≤ rateX Gam Lam j ∧
    Gam j ≤ εs * rateX Gam Lam j ∧
    steerWeight P.cLam P.sStar varpi j = logGain P N1 k j * s j ∧
    rateX Gam Lam j ≤ steerWeight P.cLam P.sStar varpi j * sig (j - 1) ∧
    steerWeight P.cLam P.sStar varpi j * sig (j - 1) ≤ (1 + εs) * rateX Gam Lam j ∧
    s j ≤ steerWeight P.cLam P.sStar varpi j ∧
    s j ≤ εs * steerWeight P.cLam P.sStar varpi j ∧
    steerWeight P.cLam P.sStar varpi j * Gam j = s j * rateX Gam Lam j) ∧
  (1 ≤ m →
    Gam 1 = P.sigma0 * Real.sin P.sStar ∧
    (P.sStar - P.sStar ^ 3 / 6) * P.sigma0 ≤ Gam 1 ∧
    Gam 1 ≤ P.sStar * P.sigma0 ∧
    rateX Gam Lam 1 = P.Lambda1 * Gam 1 ∧
    rateX Gam Lam 1 ≤ P.Lambda1 * (P.sStar * P.sigma0))

/-- The rates grow geometrically: `Γ_j ≤ εs Γ_{j+1}` and `X_j ≤ εs X_{j+1}` below stage `m`. Both
are positive, `(1 - εs) Σ_{i ≤ j} Γ_i ≤ Γ_j` and
`(1 - εs) Σ_{2 ≤ i ≤ j} s_i σ_{i-1} ≤ (1 + εs) Γ_j`. -/
@[expose] def sched_S10 (εs : ℝ) (sig s Gam Lam : ℕ → ℝ) (m : ℕ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
    Gam j ≤ εs * Gam (j + 1) ∧ rateX Gam Lam j ≤ εs * rateX Gam Lam (j + 1)) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ m →
    0 < Gam j ∧ 0 < rateX Gam Lam j ∧
    (1 - εs) * (∑ i ∈ Finset.Icc 1 j, Gam i) ≤ Gam j ∧
    (1 - εs) * (∑ i ∈ Finset.Icc 2 j, s i * sig (i - 1)) ≤ (1 + εs) * Gam j)

/-- The tilt amplitudes and their products with the steered rates decrease geometrically:
`ϖ_{j+1} ≤ εs ϖ_j`, `0 < ϖ_j ≤ εs` from stage `2` on, `(1 - εs) Σ_{l ≤ n} ϖ_l ≤ ϖ₁`,
`ϖ₁ X₁ ≤ ϖ₁ Λ₁ s_* σ₀`, and from stage `2` on the products `ϖ_l X_l` shrink by the factor `εs` from
one stage to the next and are at most `εs ^ (l - 1)`. -/
@[expose] def sched_S11 (P : DesignParams) (εs : ℝ) (Gam Lam varpi : ℕ → ℝ) (m : ℕ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
    steerWeight P.cLam P.sStar varpi (j + 1) ≤ εs * steerWeight P.cLam P.sStar varpi j) ∧
  (∀ j : ℕ, 2 ≤ j → j ≤ m →
    0 < steerWeight P.cLam P.sStar varpi j ∧ steerWeight P.cLam P.sStar varpi j ≤ εs) ∧
  (∀ n : ℕ, n ≤ m →
    (1 - εs) * (∑ l ∈ Finset.Icc 1 n, steerWeight P.cLam P.sStar varpi l) ≤
      steerWeight P.cLam P.sStar varpi 1) ∧
  (1 ≤ m →
    steerWeight P.cLam P.sStar varpi 1 * rateX Gam Lam 1 ≤
      steerWeight P.cLam P.sStar varpi 1 * (P.Lambda1 * (P.sStar * P.sigma0))) ∧
  (2 ≤ m → steerWeight P.cLam P.sStar varpi 2 * rateX Gam Lam 2 ≤ εs) ∧
  (∀ l : ℕ, 2 ≤ l → l + 1 ≤ m →
    steerWeight P.cLam P.sStar varpi (l + 1) * rateX Gam Lam (l + 1) ≤
      εs * (steerWeight P.cLam P.sStar varpi l * rateX Gam Lam l)) ∧
  (∀ l : ℕ, 2 ≤ l → l ≤ m →
    steerWeight P.cLam P.sStar varpi l * rateX Gam Lam l ≤ εs ^ (l - 1))

/-- The steered rates weighted by the clock quotients decay:
`(σ_p / σ_{l-1}) X_l ≤ (1 + εs) εs ^ (l - p - 1) X_{p+1}` for `p + 2 ≤ l ≤ m`, and their sums over
`l ≥ p + 2`, times `1 - εs`, are at most `(1 + εs) εs X_{p+1}`. -/
@[expose] def sched_S12 (εs : ℝ) (sig Gam Lam : ℕ → ℝ) (m : ℕ) : Prop :=
  (∀ p l : ℕ, p + 2 ≤ l → l ≤ m →
    clockQuot sig p l * rateX Gam Lam l ≤ (1 + εs) * εs ^ (l - p - 1) * rateX Gam Lam (p + 1)) ∧
  (∀ p n : ℕ, p + 1 ≤ m → n ≤ m →
    (1 - εs) * (∑ l ∈ Finset.Icc (p + 2) n, clockQuot sig p l * rateX Gam Lam l) ≤
      (1 + εs) * εs * rateX Gam Lam (p + 1))

/-- From stage `2` to `m`, `ϖ_j σ_{j-1} = L_j² σ_{j-2}`, and every clock quotient `σ_p / σ_{j-1}`
with `p + 2 ≤ j` is at most `εs ϖ_j`. -/
@[expose]
def sched_S13 (P : DesignParams) (εs : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (sig varpi : ℕ → ℝ) (m : ℕ) :
    Prop :=
  ∀ j : ℕ, 2 ≤ j → j ≤ m →
    steerWeight P.cLam P.sStar varpi j * sig (j - 1) = logGain P N1 k j ^ 2 * sig (j - 2) ∧
    ∀ p : ℕ, p + 2 ≤ j → clockQuot sig p j ≤ εs * steerWeight P.cLam P.sStar varpi j

/-- Bounds on the products of tilts and gradient scales. From stage `3` on, `s_{l-1} σ_{l-2}` lies
between `Γ_{l-1}` and `(1 + εs) Γ_{l-1}`, with `L_l s_{l-1} σ_{l-2} ≤ εs Γ_l` and
`L_l² s_{l-1} σ_{l-2} ≤ εs X_l`, and it bounds `1 - εs` times the sum of the products
`σ_i s_{i+1}` for `i ≤ l - 2`. Moreover `σ_{i-1} s_i ≤ εs σ_i s_{i+1}`,
`σ_{i+1} s_{i+2}² ≤ εs σ_i s_{i+1}²`, the sums of `s_{i+1} σ_i²` are dominated by their last term,
`A₀ ≤ εs σ_{l-1}² s_l`, and `L_m Σ_{i < j} σ_i s_{i+1}² ≤ εs Γ_m`. -/
@[expose] def sched_S14 (P : DesignParams) (εs : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (sig s Gam Lam : ℕ → ℝ)
    (m : ℕ) : Prop :=
  (∀ l : ℕ, 3 ≤ l → l ≤ m →
    Gam (l - 1) ≤ s (l - 1) * sig (l - 2) ∧
    s (l - 1) * sig (l - 2) ≤ (1 + εs) * Gam (l - 1) ∧
    logGain P N1 k l * (s (l - 1) * sig (l - 2)) ≤ εs * Gam l ∧
    logGain P N1 k l ^ 2 * (s (l - 1) * sig (l - 2)) ≤ εs * rateX Gam Lam l ∧
    (1 - εs) * (∑ i ∈ Finset.Icc 1 (l - 2), sig i * s (i + 1)) ≤ s (l - 1) * sig (l - 2) ∧
    Gam l * s l ≤ εs * (logGain P N1 k l * (s (l - 1) * sig (l - 2)))) ∧
  (∀ i : ℕ, 2 ≤ i → i + 1 ≤ m → sig (i - 1) * s i ≤ εs * (sig i * s (i + 1))) ∧
  (∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
    (1 - εs) * (∑ i ∈ Finset.Icc 1 j, s (i + 1) * sig i ^ 2) ≤ s (j + 1) * sig j ^ 2) ∧
  (∀ l : ℕ, 2 ≤ l → l ≤ m → P.A0 ≤ εs * (sig (l - 1) ^ 2 * s l)) ∧
  (∀ i : ℕ, 1 ≤ i → i + 2 ≤ m → sig (i + 1) * s (i + 2) ^ 2 ≤ εs * (sig i * s (i + 1) ^ 2)) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ m →
    logGain P N1 k m * (∑ i ∈ Finset.Ico 1 j, sig i * s (i + 1) ^ 2) ≤ εs * Gam m)

/-- Facts about the tower up to stage `m`: `N_j > 1`, `1 ≤ εs log N_j`, `j² ≤ log N_j`,
`Q₁ ^ (j - 1) log N₁ ≤ log N_j` and `Π_j ≤ N_j ^ (5 / Q_j)`, and from stage `2` on
`log N_j = Q_j log N_{j-1}` and `(log N_j) ^ 10 ≤ N_{j-1}`. -/
@[expose] def sched_S15 (P : DesignParams) (εs : ℝ) (N1 : ℝ) (m : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ m →
    1 < N P N1 j ∧ 1 ≤ εs * Real.log (N P N1 j) ∧
    (j : ℝ) ^ 2 ≤ Real.log (N P N1 j) ∧
    (Q P 1 : ℝ) ^ (j - 1) * Real.log N1 ≤ Real.log (N P N1 j) ∧
    gaugePi P N1 j ≤ N P N1 j ^ ((5 : ℝ) / (Q P j : ℝ)) ∧
    (2 ≤ j →
      Real.log (N P N1 j) = (Q P j : ℝ) * Real.log (N P N1 (j - 1)) ∧
      Real.log (N P N1 j) ^ 10 ≤ N P N1 (j - 1))

/-- The planting tilts `s_j` along a sequence `σ` of gradient scales, `stageTilt` with the log gain
`L_j` and the scales `σ_{j-2}` and `σ_{j-1}`. -/
@[expose] def tiltAlong (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (sig : ℕ → ℝ) : ℕ → ℝ :=
  fun j ↦ stageTilt P j (logGain P N1 k j) (sig (j - 2)) (sig (j - 1))

/-- The growth rates `Γ_j = σ_{j-1} sin s_j` along `σ`. -/
@[expose] def rateAlong (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (sig : ℕ → ℝ) : ℕ → ℝ :=
  fun j ↦ stageRate P j (logGain P N1 k j) (sig (j - 2)) (sig (j - 1))

/-- The steering rates `Λ_j` of the schedule, which do not depend on `σ`. -/
@[expose] def steerRateAlong (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) : ℕ → ℝ :=
  fun j ↦ steerRate P j (logGain P N1 k j)

/-- The tilt amplitudes `ϖ_j` along `σ`. -/
@[expose] def tiltAmpAlong (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (sig : ℕ → ℝ) : ℕ → ℝ :=
  fun j ↦ tiltAmplitude P j (logGain P N1 k j) (sig (j - 2)) (sig (j - 1))

/-- The schedule facts along a sequence `σ` of gradient scales: at every stage `m` at which `σ`
obeys the clock law up to `m - 1`, the fifteen families `SchedS1` to `sched_S15` hold, with the
tilts, rates, steering rates and tilt amplitudes computed along `σ`. -/
@[expose] def ScheduleFacts (W : LemmaSWindows) (P : DesignParams) (εs : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (sig : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, SchedClockLaw W P N1 sig (m - 1) →
    SchedS1 εs sig m ∧
    SchedS2 W P N1 sig m ∧
    SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m ∧
    SchedS4 εs (tiltAlong P N1 k sig) m ∧
    SchedS5 W P εs N1 k m ∧
    SchedS6 P εs N1 k sig m ∧
    SchedS7 W P εs N1 sig (rateAlong P N1 k sig) m ∧
    SchedS8 W P εs N1 sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig)
      (steerRateAlong P N1 k) m ∧
    SchedS9 P εs N1 k sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig) (steerRateAlong P N1 k)
      (tiltAmpAlong P N1 k sig) m ∧
    sched_S10 εs sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig) (steerRateAlong P N1 k) m ∧
    sched_S11 P εs (rateAlong P N1 k sig) (steerRateAlong P N1 k) (tiltAmpAlong P N1 k sig) m ∧
    sched_S12 εs sig (rateAlong P N1 k sig) (steerRateAlong P N1 k) m ∧
    sched_S13 P εs N1 k sig (tiltAmpAlong P N1 k sig) m ∧
    sched_S14 P εs N1 k sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig)
      (steerRateAlong P N1 k) m ∧
    sched_S15 P εs N1 m

/-- Threshold form of `SchedS1`: for any windows, an admissible design and `0 < εs ≤ 1/2` there is
`Nstar` such that the separation facts hold at stage `m` for every `N1 ≥ Nstar`, every admissible
`k` and every `σ` that obeys the clock law up to `m - 1`. -/
@[expose] def SchedS1Closed : Prop :=
  ∀ W : LemmaSWindows, ∀ P : DesignParams, P.Admissible →
    ∀ εs : ℝ, 0 < εs → εs ≤ 1 / 2 →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k →
        ∀ sig : ℕ → ℝ, ∀ m : ℕ, SchedClockLaw W P N1 sig (m - 1) →
          SchedS1 εs sig m

/-- Threshold form of `SchedS3`: for valid windows, an admissible design and `0 < εs ≤ 1/2` there
is `Nstar` such that the tilt facts hold at stage `m` for every `N1 ≥ Nstar`, every admissible `k`
and every `σ` that obeys the clock law up to `m - 1`. -/
@[expose] def SchedS3Closed : Prop :=
  ∀ W : LemmaSWindows, W.Valid → ∀ P : DesignParams, P.Admissible →
    ∀ εs : ℝ, 0 < εs → εs ≤ 1 / 2 →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k →
        ∀ sig : ℕ → ℝ, ∀ m : ℕ, SchedClockLaw W P N1 sig (m - 1) →
          SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m

/-- Threshold form of `SchedS5`: for any windows, an admissible design and `0 < εs ≤ 1/2` there is
`Nstar` such that the log gain facts hold at stage `m` for every `N1 ≥ Nstar`, every admissible `k`
and every `σ` that obeys the clock law up to `m - 1`. -/
@[expose] def SchedS5Closed : Prop :=
  ∀ W : LemmaSWindows, ∀ P : DesignParams, P.Admissible →
    ∀ εs : ℝ, 0 < εs → εs ≤ 1 / 2 →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k →
        ∀ sig : ℕ → ℝ, ∀ m : ℕ, SchedClockLaw W P N1 sig (m - 1) →
          SchedS5 W P εs N1 k m

/-- Threshold form of `SchedS8`: for valid windows, an admissible design and `0 < εs ≤ 1/2` there
is `Nstar` such that the gauge facts hold at stage `m` for every `N1 ≥ Nstar`, every admissible `k`
and every `σ` that obeys the clock law up to `m - 1`. -/
@[expose] def SchedS8Closed : Prop :=
  ∀ W : LemmaSWindows, W.Valid → ∀ P : DesignParams, P.Admissible →
    ∀ εs : ℝ, 0 < εs → εs ≤ 1 / 2 →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k →
        ∀ sig : ℕ → ℝ, ∀ m : ℕ, SchedClockLaw W P N1 sig (m - 1) →
          SchedS8 W P εs N1 sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig)
            (steerRateAlong P N1 k) m

/-- Threshold form of `SchedS9`: for valid windows, an admissible design and `0 < εs ≤ 1/2` there
is `Nstar` such that the rate identities hold at stage `m` for every `N1 ≥ Nstar`, every admissible
`k` and every `σ` that obeys the clock law up to `m - 1`. -/
@[expose] def SchedS9Closed : Prop :=
  ∀ W : LemmaSWindows, W.Valid → ∀ P : DesignParams, P.Admissible →
    ∀ εs : ℝ, 0 < εs → εs ≤ 1 / 2 →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k →
        ∀ sig : ℕ → ℝ, ∀ m : ℕ, SchedClockLaw W P N1 sig (m - 1) →
          SchedS9 P εs N1 k sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig)
            (steerRateAlong P N1 k) (tiltAmpAlong P N1 k sig) m

/-- Threshold form of `sched_S10`: for valid windows, an admissible design and `0 < εs ≤ 1/2` there
is `Nstar` such that the rates grow geometrically up to stage `m` for every `N1 ≥ Nstar`, every
admissible `k` and every `σ` that obeys the clock law up to `m - 1`. -/
@[expose] def SchedS10Closed : Prop :=
  ∀ W : LemmaSWindows, W.Valid → ∀ P : DesignParams, P.Admissible →
    ∀ εs : ℝ, 0 < εs → εs ≤ 1 / 2 →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k →
        ∀ sig : ℕ → ℝ, ∀ m : ℕ, SchedClockLaw W P N1 sig (m - 1) →
          sched_S10 εs sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig) (steerRateAlong P N1 k) m

/-- Threshold form of `sched_S11`: for valid windows, an admissible design and `0 < εs ≤ 1/2` there
is `Nstar` such that the tilt amplitudes decrease geometrically up to stage `m` for every
`N1 ≥ Nstar`, every admissible `k` and every `σ` that obeys the clock law up to `m - 1`. -/
@[expose] def SchedS11Closed : Prop :=
  ∀ W : LemmaSWindows, W.Valid → ∀ P : DesignParams, P.Admissible →
    ∀ εs : ℝ, 0 < εs → εs ≤ 1 / 2 →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k →
        ∀ sig : ℕ → ℝ, ∀ m : ℕ, SchedClockLaw W P N1 sig (m - 1) →
          sched_S11 P εs (rateAlong P N1 k sig) (steerRateAlong P N1 k) (tiltAmpAlong P N1 k sig) m

/-- Threshold form of `sched_S13`: for valid windows, an admissible design and `0 < εs ≤ 1/2` there
is `Nstar` such that its identity and clock quotient bounds hold at stage `m` for every
`N1 ≥ Nstar`, every admissible `k` and every `σ` that obeys the clock law up to `m - 1`. -/
@[expose] def SchedS13Closed : Prop :=
  ∀ W : LemmaSWindows, W.Valid → ∀ P : DesignParams, P.Admissible →
    ∀ εs : ℝ, 0 < εs → εs ≤ 1 / 2 →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k →
        ∀ sig : ℕ → ℝ, ∀ m : ℕ, SchedClockLaw W P N1 sig (m - 1) →
          sched_S13 P εs N1 k sig (tiltAmpAlong P N1 k sig) m

/-- The schedule facts hold beyond a threshold: for valid windows, an admissible design and
`0 < εs ≤ 1/2` there is `Nstar` such that `ScheduleFacts` holds for every `N1 ≥ Nstar`, every
admissible `k` and every sequence `σ` of gradient scales. -/
@[expose] def ScheduleFactsClosed : Prop :=
  ∀ W : LemmaSWindows, W.Valid → ∀ P : DesignParams, P.Admissible →
    ∀ εs : ℝ, 0 < εs → εs ≤ 1 / 2 →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k →
        ∀ sig : ℕ → ℝ, ScheduleFacts W P εs N1 k sig

end AffineCore
