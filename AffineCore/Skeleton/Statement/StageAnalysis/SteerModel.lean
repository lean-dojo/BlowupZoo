/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.StageField
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
# The reduced model of the steer

On the steer clock `τ = Γ (t - t₁)` a later stage reduces to four scalar equations for the length
`χ` of the newest covector, the normalized vorticity `W` of the layer below, the normalized slope
`v` of the newest layer and its log amplitude `log P`. `SteerSystem` holds these unknowns with
their coefficients, `ReducedEqs` states the equations (M1) to (M4), and `ModelHyp` adds the
coefficient boxes, the initial data and the envelope under which Lemma 4.15 analyses the model.
`ProfileConditions` lists what the model needs of the step `η` and the kick bump `η₂`.
`SteerSystem.ksteer_nonneg` gives the sign of `ksteer` inside the coefficient boxes.
-/

public section

noncomputable section
open Real Set MeasureTheory
open scoped ContDiff

namespace AffineCore

namespace StageAnalysis

/-- The conditions on the steer profiles: `η` is a smooth monotone step from `0` on `τ ≤ 0` to `1`
on `τ ≥ 1`, and `η₂` is a smooth nonnegative bump supported in `(0, 1)` with mass one. -/
structure ProfileConditions (pr : SteerProfiles) : Prop where

  /-- `η` is smooth. -/
  eta_smooth : ContDiff ℝ ∞ pr.eta

  /-- `η` is monotone. -/
  eta_mono : Monotone pr.eta

  /-- `η` vanishes on `τ ≤ 0`. -/
  eta_zero : ∀ t : ℝ, t ≤ 0 → pr.eta t = 0

  /-- `η` equals one on `τ ≥ 1`. -/
  eta_one : ∀ t : ℝ, 1 ≤ t → pr.eta t = 1

  /-- `η₂` is smooth. -/
  eta2_smooth : ContDiff ℝ ∞ pr.eta2

  /-- `η₂` is nonnegative. -/
  eta2_nonneg : ∀ y : ℝ, 0 ≤ pr.eta2 y

  /-- `η₂` is supported in `(0, 1)`. -/
  eta2_support : tsupport pr.eta2 ⊆ Ioo 0 1

  /-- `η₂` has mass one. -/
  eta2_integral : ∫ y : ℝ, pr.eta2 y = 1

/-- A steer system: the unknowns of the reduced model of the steer as functions of the clock `τ`,
the steering rate, the kick, the initial length and eight coefficients. In the protocol `c1` to `c4`
are close to one and `d1` to `d4` close to zero. -/
structure SteerSystem where

  /-- The steering rate `Λ`, the kick acts in the last `1/Λ` of the clock. -/
  Lm : ℝ

  /-- The normalized kick strength `μ = λ / (Λ sin s)`. -/
  mu : ℝ

  /-- The length `χ₁` of the newest covector at the start of the steer. -/
  chi1 : ℝ

  /-- The end of the clock interval on which the system is considered. -/
  tauEnd : ℝ

  /-- The length `χ` of the newest covector. -/
  chi : ℝ → ℝ

  /-- The normalized vorticity `W = Ω_{m-1} / σ_{m-1}` of the layer below. -/
  W : ℝ → ℝ

  /-- The normalized slope `v` of the newest layer. -/
  v : ℝ → ℝ

  /-- The log amplitude `log P` of the newest layer. -/
  logP : ℝ → ℝ

  /-- Coefficient of `W` in the rate of `χ`. -/
  c1 : ℝ → ℝ

  /-- Coefficient of the forcing in the rate of `W`. -/
  c2 : ℝ → ℝ

  /-- Coefficient of the kick in the forcing of `W`. -/
  c3 : ℝ → ℝ

  /-- Coefficient of the source of `v` in the first unit of clock. -/
  c4 : ℝ

  /-- Error term in the rate of `χ`. -/
  d1 : ℝ → ℝ

  /-- Error term in the rate of `W`. -/
  d2 : ℝ → ℝ

  /-- Error term in the forcing of `W` before the kick. -/
  d3 : ℝ → ℝ

  /-- Error term in the Riccati coefficient `ksteer`. -/
  d4 : ℝ → ℝ

namespace SteerSystem

/-- The clock time `1 + 1/Λ` of the landing. -/
@[expose] def steerEnd (M : SteerSystem) : ℝ := 1 + M.Lm⁻¹

/-- The forcing factor of `W` in the first unit of clock, `η + d3 (1 - η)`. -/
@[expose] def gsteerFirst (M : SteerSystem) (pr : SteerProfiles) (τ : ℝ) : ℝ :=
  pr.eta τ + M.d3 τ * (1 - pr.eta τ)

/-- The forcing factor of `W` during the kick, `1 + μ c3 Λ χ₁ η₂(Λ (τ - 1))`. -/
@[expose] def gsteerDip (M : SteerSystem) (pr : SteerProfiles) (τ : ℝ) : ℝ :=
  1 + M.mu * M.c3 τ * M.Lm * M.chi1 * pr.eta2 (M.Lm * (τ - 1))

/-- The coefficient `c2 χ₁ / χ² + d4` of the Riccati law for `v` and of the rate of `log P`. -/
@[expose] def ksteer (M : SteerSystem) (τ : ℝ) : ℝ := M.c2 τ * M.chi1 / M.chi τ ^ 2 + M.d4 τ

/-- `ksteer ≥ 0` at `τ` when `δ ≤ 1/8`, `c2(τ)` and `χ₁` lie within `δ` of one, `d4(τ)` lies
within `δ` of zero and `χ(τ)/χ₁ ∈ [1/2, 2]`. -/
theorem ksteer_nonneg (M : SteerSystem) {δ τ : ℝ} (hδ : 0 < δ) (hδ₀ : δ ≤ 1 / 8)
    (hc₂ : |M.c2 τ - 1| ≤ δ) (hd₄ : |M.d4 τ| ≤ δ) (hχ₁ : |M.chi1 - 1| ≤ δ)
    (hlo : 1 / 2 ≤ M.chi τ / M.chi1) (hhi : M.chi τ / M.chi1 ≤ 2) : 0 ≤ M.ksteer τ := by
  obtain ⟨hc₂lo, -⟩ := abs_le.1 hc₂
  obtain ⟨hd₄lo, -⟩ := abs_le.1 hd₄
  obtain ⟨hχ₁lo, hχ₁hi⟩ := abs_le.1 hχ₁
  have hχ₁pos : 0 < M.chi1 := by linarith
  rw [le_div_iff₀ hχ₁pos] at hlo
  rw [div_le_iff₀ hχ₁pos] at hhi
  have hχpos : 0 < M.chi τ := by linarith
  have hkey : δ ≤ M.c2 τ * M.chi1 / M.chi τ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : δ * M.chi τ ^ 2 ≤ δ * (2 * M.chi1) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hχpos.le hhi 2) hδ.le
    have h3 : (1 - δ) * M.chi1 ≤ M.c2 τ * M.chi1 :=
      mul_le_mul_of_nonneg_right (by linarith) hχ₁pos.le
    nlinarith
  change 0 ≤ M.c2 τ * M.chi1 / M.chi τ ^ 2 + M.d4 τ
  linarith

/-- The source of `v` in the first unit of clock, `c4 (1 - η) / χ₁`. -/
@[expose] def fsteerFirst (M : SteerSystem) (pr : SteerProfiles) (τ : ℝ) : ℝ :=
  M.c4 * (1 - pr.eta τ) / M.chi1

/-- The source of `v` during the kick, `-μ Λ η₂(Λ (τ - 1))`. -/
@[expose] def fsteerDip (M : SteerSystem) (pr : SteerProfiles) (τ : ℝ) : ℝ :=
  -(M.mu * M.Lm * pr.eta2 (M.Lm * (τ - 1)))

/-- The reduced equations (M1) to (M4) on `[0, τ_end]`: `χ' = c1 W + d1`, `W' = c2 g / χ + d2` with
`g` the forcing factor before or during the kick, `v' = f - k v²` with `f` the source and
`k = ksteer`, and `(log P)' = k v`, together with the continuity of the unknowns and coefficients.
-/
structure ReducedEqs (M : SteerSystem) (pr : SteerProfiles) : Prop where

  /-- `χ` is continuous. -/
  chi_cont : ContinuousOn M.chi (Icc 0 M.tauEnd)

  /-- `W` is continuous. -/
  W_cont : ContinuousOn M.W (Icc 0 M.tauEnd)

  /-- `v` is continuous. -/
  v_cont : ContinuousOn M.v (Icc 0 M.tauEnd)

  /-- `log P` is continuous. -/
  logP_cont : ContinuousOn M.logP (Icc 0 M.tauEnd)

  /-- `c1` and `d1` are continuous. -/
  c1_cont : ContinuousOn M.c1 (Icc 0 M.tauEnd) ∧ ContinuousOn M.d1 (Icc 0 M.tauEnd)

  /-- `c2`, `c3`, `d2` and `d3` are continuous. -/
  c2_cont : ContinuousOn M.c2 (Icc 0 M.tauEnd) ∧ ContinuousOn M.c3 (Icc 0 M.tauEnd) ∧
    ContinuousOn M.d2 (Icc 0 M.tauEnd) ∧ ContinuousOn M.d3 (Icc 0 M.tauEnd)

  /-- `d4` is continuous. -/
  d4_cont : ContinuousOn M.d4 (Icc 0 M.tauEnd)

  /-- (M1), `χ' = c1 W + d1`. -/
  eqM1 : ∀ τ ∈ Ioo 0 M.tauEnd, HasDerivAt M.chi (M.c1 τ * M.W τ + M.d1 τ) τ

  /-- (M2) before the kick, `W' = c2 (η + d3 (1 - η)) / χ + d2`. -/
  eqM2a : ∀ τ ∈ Ioo 0 (min 1 M.tauEnd),
    HasDerivAt M.W (M.c2 τ * M.gsteerFirst pr τ / M.chi τ + M.d2 τ) τ

  /-- (M2) during the kick, with the kick forcing factor. -/
  eqM2b : ∀ τ ∈ Ioo 1 M.tauEnd,
    HasDerivAt M.W (M.c2 τ * M.gsteerDip pr τ / M.chi τ + M.d2 τ) τ

  /-- (M3) before the kick, `v' = c4 (1 - η) / χ₁ - k v²`. -/
  eqM3a : ∀ τ ∈ Ioo 0 (min 1 M.tauEnd),
    HasDerivAt M.v (M.fsteerFirst pr τ - M.ksteer τ * M.v τ ^ 2) τ

  /-- (M3) during the kick, `v' = -μ Λ η₂(Λ (τ - 1)) - k v²`. -/
  eqM3b : ∀ τ ∈ Ioo 1 M.tauEnd,
    HasDerivAt M.v (M.fsteerDip pr τ - M.ksteer τ * M.v τ ^ 2) τ

  /-- (M4), `(log P)' = k v`. -/
  eqM4 : ∀ τ ∈ Ioo 0 M.tauEnd, HasDerivAt M.logP (M.ksteer τ * M.v τ) τ

/-- The coefficient boxes: `c1` to `c4` lie within `δ` of one and `d1` to `d4` within `δ` of zero on
the whole clock interval. -/
@[expose] def CoeffBoxes (M : SteerSystem) (δ : ℝ) : Prop :=
  |M.c4 - 1| ≤ δ ∧
    ∀ τ ∈ Icc 0 M.tauEnd,
      |M.c1 τ - 1| ≤ δ ∧ |M.c2 τ - 1| ≤ δ ∧ |M.c3 τ - 1| ≤ δ ∧
        |M.d1 τ| ≤ δ ∧ |M.d2 τ| ≤ δ ∧ |M.d3 τ| ≤ δ ∧ |M.d4 τ| ≤ δ

/-- The initial data of the model: `χ(0) = χ₁` within `δ` of one, `|W(0)| ≤ δ`, `v(0)` within `δ` of
one, `Λ > 0` with `1/Λ ≤ δ`, `μ ≥ 0` and `0 ≤ τ_end ≤ 1 + 1/Λ`. -/
@[expose] def SteerData (M : SteerSystem) (δ : ℝ) : Prop :=
  M.chi 0 = M.chi1 ∧ |M.chi1 - 1| ≤ δ ∧ |M.W 0| ≤ δ ∧ |M.v 0 - 1| ≤ δ ∧
    0 < M.Lm ∧ M.Lm⁻¹ ≤ δ ∧ 0 ≤ M.mu ∧ 0 ≤ M.tauEnd ∧ M.tauEnd ≤ M.steerEnd

/-- The envelope of the model: `χ/χ₁ ∈ [1/2, 2]` and `W ∈ [-1, 2 + cLam]` on the clock interval. -/
@[expose] def SteerEnvelope (M : SteerSystem) (cLam : ℝ) : Prop :=
  ∀ τ ∈ Icc 0 M.tauEnd,
    1 / 2 ≤ M.chi τ / M.chi1 ∧ M.chi τ / M.chi1 ≤ 2 ∧ -1 ≤ M.W τ ∧ M.W τ ≤ 2 + cLam

/-- The model hypothesis with error `δ`: the reduced equations, the coefficient boxes, the initial
data, a kick `μ ≤ cLam` and the envelope. -/
@[expose] def ModelHyp (M : SteerSystem) (pr : SteerProfiles) (cLam δ : ℝ) : Prop :=
  M.ReducedEqs pr ∧ M.CoeffBoxes δ ∧ M.SteerData δ ∧ M.mu ≤ cLam ∧ M.SteerEnvelope cLam

end SteerSystem

end StageAnalysis

end AffineCore
