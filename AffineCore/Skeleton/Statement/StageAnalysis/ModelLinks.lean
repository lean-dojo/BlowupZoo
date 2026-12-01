/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Letters
public import AffineCore.Skeleton.Statement.StageAnalysis.ReducedAnalysis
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
# The links between the steer model and the stage letters

`ModelLinks` ties each estimate of Lemma 4.15 on the reduced steer model to the stage letters.
The model error of a stage is `δ = (1 + kRed + kChi1 + kW0 + kV0) εs`, and each link gives a
constant `K` and a range `δ₀` for the estimate, letters large enough to absorb `K δ`, and `εs`
small enough that `δ ≤ δ₀`. `ModelLinksInhabited` says that the parts of Lemma 4.15 produce
valid stage letters that dominate the windows and the design and satisfy all the links for every
small `εs`.
-/

public section

noncomputable section
open Real Set MeasureTheory

namespace AffineCore

namespace StageAnalysis

/-- The links between the reduced model and the letters at error size `εs`. Each field is one
estimate of Lemma 4.15 with its constant `K` and range `δ₀`, the letter inequalities that absorb `K`
times the model error `(1 + kRed + kChi1 + kW0 + kV0)`, and the bound `δ ≤ δ₀` on that error at
`εs`. -/
structure ModelLinks (W : StageWindows) (L : StageLetters) (P : DesignParams) (εs : ℝ) : Prop where

  /-- The landed vorticity in `[1/3 - K δ, 1 + v̄ + K δ]`, absorbed by `kOmegaLand`, `kWitness` and
  `kDsym`. -/
  landingW : ∃ K δ₀ : ℝ, 0 ≤ K ∧ 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
        M.tauEnd = M.steerEnd → M.v M.steerEnd = 0 →
      1 / 3 - K * δ ≤ M.W M.steerEnd ∧ M.W M.steerEnd ≤ 1 + W.vbar + K * δ) ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) + L.kBlendPrev ≤ L.kOmegaLand ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) + L.kSigmaEps ≤ L.kWitness ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kDsym / 3 ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

  /-- The covector length in the steer, `log χ ∈ [-K δ, log(3/2) + K δ]`, absorbed by `kRhoLand`. -/
  rhoSteer : ∃ K δ₀ : ℝ, 0 ≤ K ∧ 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
      ∀ τ ∈ Icc 0 M.tauEnd, -(K * δ) ≤ Real.log (M.chi τ) ∧
      Real.log (M.chi τ) ≤ Real.log (3 / 2) + K * δ) ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kRhoLand ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

  /-- The gain of the steer, absorbed by `kGain`, `kGainAll` and `kAmpLand`. -/
  landingGain : ∃ K δ₀ : ℝ, 0 ≤ K ∧ 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
      (∀ τ ∈ Icc 0 M.tauEnd,
      -(K * δ) ≤ M.logP τ - M.logP 0 ∧ M.logP τ - M.logP 0 ≤ W.vbar + K * δ) ∧
      (∀ τ ∈ Icc 1 M.tauEnd, I0 - K * δ ≤ M.logP τ - M.logP 0)) ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) + L.kBlendGain ≤ L.kGain ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) + L.kBlendGain ≤ L.kGainAll ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) + L.kBlendGain + L.kChi1 ≤ L.kAmpLand / 2 ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

  /-- The kick window at the landing, absorbed by `kMu`. -/
  mu : ∃ K δ₀ : ℝ, 0 ≤ K ∧ 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
        M.tauEnd = M.steerEnd → M.v M.steerEnd = 0 →
      (1 / 2 - K * δ ≤ M.v 1 ∧ M.v 1 ≤ W.vbar) ∧
      M.mu = M.v 1 - (∫ τ in (1 : ℝ)..M.steerEnd, M.ksteer τ * M.v τ ^ 2) ∧
      (1 / 2 - K * δ ≤ M.mu ∧ M.mu ≤ W.vbar)) ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kMu ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

  /-- The signs of the landing function at no kick and at the largest kick, with `K δ` below `1/2`
  and below `cLam - v̄`. -/
  endSign : ∃ K δ₀ : ℝ, 0 ≤ K ∧ 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
        M.tauEnd = M.steerEnd →
      (M.mu = 0 → 1 / 2 - K * δ ≤ M.v M.steerEnd ∧ 0 < M.v M.steerEnd) ∧
      (M.mu = P.cLam → M.v M.steerEnd ≤ W.vbar - P.cLam + K * δ ∧ M.v M.steerEnd < 0)) ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs < 1 / 2 ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs < P.cLam - W.vbar ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

  /-- (C1), `W ≥ -K δ` before the kick, absorbed by `kOmegaPrev`. -/
  C1 : ∃ K δ₀ : ℝ, 0 ≤ K ∧ 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
      ∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 → -(K * δ) ≤ M.W τ) ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) + L.kBlendPrev ≤ L.kOmegaPrev / 3 ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

  /-- (C2), `χ/χ₁ ≥ 1 - K δ` before the kick, absorbed by `kChi` and `kPhiSteer`. -/
  C2 : ∃ K δ₀ : ℝ, 0 ≤ K ∧ 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
      ∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 → 1 - K * δ ≤ M.chi τ / M.chi1) ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kChi / 3 ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) + L.kE4 + L.kKappa ≤ L.kPhiSteer ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

  /-- (C3), the upper bounds on `W` before the kick, absorbed by `kOmegaLand`. -/
  C3 : ∃ K δ₀ : ℝ, 0 ≤ K ∧ 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
        ∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 →
          M.W τ ≤ (1 + K * δ) * τ + K * δ ∧ M.W τ ≤ 1 + K * δ) ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) + L.kBlendPrev ≤ L.kOmegaLand ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

  /-- (C5), the bounds on `ksteer`, absorbed by `kSteerMass`. -/
  C5 : ∃ K δ₀ : ℝ, 0 ≤ K ∧ 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
      (∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 →
      M.ksteer τ ≤ 1 + K * δ ∧ (1 - K * δ) / (1 + τ ^ 2 / 2) ^ 2 ≤ M.ksteer τ) ∧
      (∀ τ ∈ Icc 1 M.tauEnd, M.ksteer τ ≤ 1 + K * δ)) ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) + 1 ≤ L.kSteerMass ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

  /-- (C7), `v ≤ v̄` before the kick. -/
  C7 : ∃ δ₀ : ℝ, 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
      (∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 →
      M.c4 * (1 - P.eta τ) / M.chi1 - M.ksteer τ * W.vbar ^ 2 < 0) ∧
      (∀ τ ∈ Icc 0 M.tauEnd, τ ≤ 1 → M.v τ ≤ W.vbar)) ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

  /-- (C10), `W` strictly increasing during the kick. -/
  C10 : ∃ δ₀ : ℝ, 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
      (∀ τ ∈ Ioo 1 M.tauEnd,
          0 < M.c2 τ * M.gsteerDip (⟨P.eta, P.eta2⟩ : SteerProfiles) τ / M.chi τ + M.d2 τ) ∧
      StrictMonoOn M.W (Icc 1 M.tauEnd)) ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

  /-- (C11), the upper bounds on `W` during the kick, absorbed by `kOmegaPrev` and `kDsym`. -/
  C11 : ∃ K δ₀ : ℝ, 0 ≤ K ∧ 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
      ∀ τ ∈ Icc 1 M.tauEnd,
      M.W τ ≤ 1 + K * δ + (1 + K * δ) * M.mu * (∫ y in (0 : ℝ)..(M.Lm * (τ - 1)), P.eta2 y) ∧
      M.W τ ≤ 1 + P.cLam + K * δ) ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kOmegaPrev / 3 ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kDsym / 3 ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

  /-- (C12), `χ/χ₁ ∈ [1 - K δ, 3/2 + K δ]` during the kick, absorbed by `kChi`, the tilt letters
  `kVarthetaLand`, `kVarthetaHi`, `kVarthetaFloor` and `kAmpLand`. -/
  C12 : ∃ K δ₀ : ℝ, 0 ≤ K ∧ 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
      ∀ τ ∈ Icc 1 M.tauEnd, 1 - K * δ ≤ M.chi τ / M.chi1 ∧ M.chi τ / M.chi1 ≤ 3 / 2 + K * δ) ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kChi / 3 ∧
    L.kKappa + L.kChi1 + 1 + K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kVarthetaLand ∧
    L.kKappa + 1 + K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kVarthetaHi ∧
    L.kKappa + 1 + K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kVarthetaFloor ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) + L.kChi1 ≤ L.kAmpLand / 2 ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

  /-- (C13), the monotone decrease and bounds of `v` during the kick, absorbed by `kOmegaPrev`,
  `kVsteer` and `kDsym`. -/
  C13 : ∃ K δ₀ : ℝ, 0 ≤ K ∧ 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
      (∀ τ ∈ Ioo 1 M.tauEnd, M.fsteerDip (⟨P.eta, P.eta2⟩ : SteerProfiles) τ -
        M.ksteer τ * M.v τ ^ 2 ≤ 0) ∧
      AntitoneOn M.v (Icc 1 M.tauEnd) ∧
      ∀ τ ∈ Icc 1 M.tauEnd,
      M.v 1 - M.mu * (∫ y in (0 : ℝ)..(M.Lm * (τ - 1)), P.eta2 y) - K * δ ≤ M.v τ ∧
      |M.v τ| ≤ max W.vbar (P.cLam - 1 / 2) + K * δ ∧ |M.v τ| < W.cv) ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kOmegaPrev / 3 ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kVsteer ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kDsym / 3 ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

  /-- (C14), `log P` within `K δ` of its value at clock `1` during the kick, absorbed by `kGainAll`.
  -/
  C14 : ∃ K δ₀ : ℝ, 0 ≤ K ∧ 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
      ∀ τ ∈ Icc 1 M.tauEnd, |M.logP τ - M.logP 1| ≤ K * δ) ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kGainAll ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

  /-- The steer masses, absorbed by `kSteerMass` and `kDsym`, with the smallness of the growth and
  blend drifts that the steer mass needs. -/
  steerMass : ∃ K δ₀ : ℝ, 0 ≤ K ∧ 0 < δ₀ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ M : SteerSystem, M.ModelHyp (⟨P.eta, P.eta2⟩ : SteerProfiles) P.cLam δ →
      (∫ τ in (0 : ℝ)..M.tauEnd, |M.ksteer τ|) ≤ 1 + K * δ ∧
      (∫ τ in (0 : ℝ)..M.tauEnd, |M.W τ|) ≤ 1 / 2 + K * δ) ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) + 2 * L.kEpsA +
        9 * (2 * L.kGrowthDrift + L.kBlendDrift) + 3 * L.kOldGrad + 2 * L.kBlendPrev + L.kE4 +
        4 * L.kChi1 + L.kGamma + 2 ≤ L.kSteerMass ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) ≤ L.kDsym ∧
    K * (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ 1 ∧
    (L.kEpsA + 2 * L.kGrowthDrift + L.kBlendDrift) * εs ≤ 1 / 2 ∧ L.kChi1 * εs ≤ 1 / 2 ∧
    (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ δ₀

/-- The parts of Lemma 4.15 give letters. Assuming the landed vorticity, covector length, gain, kick
window and end sign estimates, the parts (C1) to (C3), (C5), (C7) and (C10) to (C14) and the steer
masses, every valid window and admissible design compatible with them have valid stage letters that
dominate them and an `εs₀ > 0` with `ModelLinks` for every `0 < εs ≤ εs₀`. -/
@[expose] def ModelLinksInhabited : Prop :=
  ∀ (W : StageWindows) (P : DesignParams), W.Valid → P.Admissible → P.Compatible W →
    ReducedLandedVorticityStatement → ReducedLogLengthStatement → ReducedSteerGainStatement →
    ReducedKickStrengthStatement →
    ReducedLandingSignsStatement → ReducedRampVorticityLowerStatement →
    ReducedRampLengthLowerStatement → ReducedRampVorticityUpperStatement →
    ReducedSteerCoeffBoundsStatement → ReducedRampSlopeUpperStatement →
    ReducedKickVorticityMonoStatement →
    ReducedKickVorticityUpperStatement → ReducedKickLengthBoundsStatement →
    ReducedKickSlopeAntitoneStatement → ReducedKickGainStatement → ReducedSteerMassStatement →
    ∃ L : StageLetters, L.Valid ∧ L.Dominates W P ∧
      ∃ εs₀ : ℝ, 0 < εs₀ ∧ ∀ εs : ℝ, 0 < εs → εs ≤ εs₀ → ModelLinks W L P εs

end StageAnalysis

end AffineCore
