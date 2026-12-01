/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.Instance
public import AffineCore.Design.Statement.ScheduleFacts
public import AffineCore.Skeleton.Statement.StageAnalysis.Letters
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
# The first stage, Propositions 4.6 to 4.8

We state the exact description of the first stage. The first flow map is the rotation by `ψ` and the
first covector the unit vector at angle `s* - ψ` (Proposition 4.6, `FirstStageFrame`). In growth and
blend `ψ` stays zero and the pair `Θ₁, Ω₁` grows exactly like `e^{Γ₁ (t - t_in)}`, hitting the
target at `t_a = t_in + L₁/Γ₁` (Proposition 4.7). In the steer the prescription `ZsteerAt` fixes `ψ`
through `ψ = s* - arcsin Z`, and the amplitudes obey reduced equations, among them the Riccati law
`V' = Γ₁ (Z - V²)` for the normalized slope `V = stage1V`, with `Z` given on the clock
`firstStageClock` (Proposition 4.8, with the elementary arcsine facts in `SteerArcsinStatement`).
-/

public section

noncomputable section
open Real Set MeasureTheory

namespace AffineCore



namespace StageAnalysis

/-- The steer clock `Γ₁ (t - t₁)` of the first stage. -/
@[expose]
def firstStageClock (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (R : SkeletonReadout) (t : ℝ) : ℝ :=
  R.Gam P N1 k 1 * (t - R.tOne 1)

/-- The normalized slope `σ₀ (Ω₁/Θ₁) / N₁` of the first layer. -/
@[expose] def firstStageSlope (P : DesignParams) (N1 : ℝ) (R : SkeletonReadout) (t : ℝ) : ℝ :=
  R.sigma 0 * R.slope 1 t / N P N1 1

/-- The steer prescription of the first stage with kick `λ`, divided by `sin s*`. -/
@[expose] def firstStagePrescription (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (R : SkeletonReadout)
    (lam t : ℝ) : ℝ :=
  R.ZsteerAt P N1 k 1 lam t / Real.sin P.sStar

/-- Proposition 4.6 at time `t`. The first flow map is the rotation by `ψ`, of norm one with its
inverse, the covector is the unit vector at angle `s* - ψ` with `ρ₁ = 0`, the tilt from the base is
`s*`, `𝒢₁ = A₀ sin s*`, `a₁ = A₀ sin s* / N₁`, `b₁ = N₁ sin φ₁`, `â₁ = Γ₁` and `b̂₁ = σ₀ sin φ₁`. -/
@[expose]
def FirstStageFrame (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (R : SkeletonReadout) (t : ℝ) : Prop :=
  R.M 1 t = Mat2.rot (R.psi t) ∧ R.Minv 1 t = Mat2.rot (-(R.psi t)) ∧
    ‖R.M 1 t‖ = 1 ∧ ‖R.Minv 1 t‖ = 1 ∧
    R.zeta 1 t = Mat2.rot (R.psi t) (R.p 1) ∧ R.zeta 1 t = Mat2.unitAt (P.sStar - R.psi t) ∧
    ‖R.zeta 1 t‖ = 1 ∧ R.rho 1 t = 0 ∧
    R.phi 1 t = P.sStar - R.psi t ∧ R.thetaPair 0 1 t = P.sStar ∧
    R.calG P N1 k 1 t = P.A0 * Real.sin P.sStar ∧
    R.acoef P N1 k 1 t = P.A0 * Real.sin P.sStar / N P N1 1 ∧
    R.bcoef P N1 1 t = N P N1 1 * Real.sin (R.phi 1 t) ∧
    R.ahat P N1 k 1 t = R.Gam P N1 k 1 ∧
    R.bhat 1 t = R.sigma 0 * Real.sin (R.phi 1 t)

/-- Proposition 4.7, growth and blend of the first stage. Up to `t₁` the feedbacks and `ψ` vanish,
`φ₁ = s*`, `ab = Γ₁²`, `√(b/a) = N₁/σ₀`, `Θ₁`, `Ω₁` and the amplitude grow exactly by
`e^{Γ₁ (t - t_in)}` from the seed with slope `N₁/σ₀`, the target is hit at `t_a = t_in + L₁/Γ₁`, the
amplitude at `t₁` is `e` times the target, the ramp is done before `t_a` and stays one afterwards.
-/
@[expose]
def FirstStageGrowth (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (R : SkeletonReadout) : Prop :=
  (∀ t ∈ Icc (R.tIn 1) (R.tOne 1),
    R.feedback P N1 k 0 t = 0 ∧ R.feedback P N1 k 1 t = 0 ∧ R.psidot t = 0 ∧ R.psi t = 0 ∧
    R.phi 1 t = P.sStar ∧
    R.acoef P N1 k 1 t * R.bcoef P N1 1 t = R.Gam P N1 k 1 ^ 2 ∧
    Real.sqrt (R.bcoef P N1 1 t / R.acoef P N1 k 1 t) = N P N1 1 / R.sigma 0 ∧
    R.Theta 1 t = Real.exp (R.Gam P N1 k 1 * (t - R.tIn 1)) * R.Theta 1 (R.tIn 1) ∧
    R.Omega 1 t = Real.exp (R.Gam P N1 k 1 * (t - R.tIn 1)) * R.Omega 1 (R.tIn 1) ∧
    R.Pamp 1 t = -thetaSeed P N1 k 1 * Real.exp (R.Gam P N1 k 1 * (t - R.tIn 1)) ∧
    R.slope 1 t = N P N1 1 / R.sigma 0) ∧
  R.tA 1 = R.tIn 1 + logGain P N1 k 1 / R.Gam P N1 k 1 ∧
  R.Pamp 1 (R.tA 1) = N P N1 1 ^ (-1 + beta) ∧
  R.Pamp 1 (R.tOne 1) = Real.exp 1 * N P N1 1 ^ (-1 + beta) ∧
  R.tIn 1 + (R.Gam P N1 k 1)⁻¹ ≤ R.tA 1 ∧
  (∀ t ∈ Ico (R.tIn 1 + (R.Gam P N1 k 1)⁻¹) R.Tstar, R.ramp P N1 k 1 t = 1)

/-- The arcsine facts behind Proposition 4.8. For a continuous `Z` with `|Z| ≤ z₊ < 1` and
`Z(t₁) = sin s`, the angle `ψ = s - arcsin Z` starts at zero, `s - ψ` has sine `Z` and cosine
`√(1 - Z²) ≥ √(1 - z₊²) > 0`, `ψ ≤ s + arcsin z₊`, `ψ' = -Z' / cos(s - ψ)`, `ψ ≥ 0` when
`Z ≤ sin s`, and `ψ` is the only solution of this equation with `ψ(t₁) = 0`. -/
@[expose] def SteerArcsinStatement : Prop :=
  ∀ (t₁ t₂ s zp : ℝ) (Z Z' : ℝ → ℝ),
    t₁ ≤ t₂ → -(π / 2) < s → s < π / 2 → 0 ≤ zp → zp < 1 →
    ContinuousOn Z (Icc t₁ t₂) → (∀ t ∈ Ioo t₁ t₂, HasDerivAt Z (Z' t) t) →
    (∀ t ∈ Icc t₁ t₂, |Z t| ≤ zp) → Z t₁ = Real.sin s →
    (s - Real.arcsin (Z t₁) = 0 ∧
      (∀ t ∈ Icc t₁ t₂,
        Real.sin (s - (s - Real.arcsin (Z t))) = Z t ∧
          Real.cos (s - (s - Real.arcsin (Z t))) = Real.sqrt (1 - Z t ^ 2) ∧
          Real.sqrt (1 - zp ^ 2) ≤ Real.sqrt (1 - Z t ^ 2) ∧
          0 < Real.sqrt (1 - zp ^ 2) ∧
          s - Real.arcsin (Z t) ≤ s + Real.arcsin zp) ∧
      (∀ t ∈ Ioo t₁ t₂,
        HasDerivAt (fun r ↦ s - Real.arcsin (Z r))
          (-(Z' t) / Real.cos (s - (s - Real.arcsin (Z t)))) t) ∧
      Real.arcsin zp ≤ zp / Real.sqrt (1 - zp ^ 2)) ∧
    ((∀ t ∈ Icc t₁ t₂, Z t ≤ Real.sin s) → ∀ t ∈ Icc t₁ t₂, 0 ≤ s - Real.arcsin (Z t)) ∧
    (∀ ψ : ℝ → ℝ, ContinuousOn ψ (Icc t₁ t₂) → ψ t₁ = 0 →
      (∀ t ∈ Ioo t₁ t₂,
        Real.cos (s - ψ t) ≠ 0 ∧ HasDerivAt ψ (-(Z' t) / Real.cos (s - ψ t)) t) →
      ∀ t ∈ Icc t₁ t₂, ψ t = s - Real.arcsin (Z t))

/-- Proposition 4.8 for the readout `R` with kick `λ`. The prescription equals `sin s*` up to `t₁`
and vanishes near `t_b`, its normalized form is `1 - η` in the first clock unit and the scaled kick
bump after it, along the steer `|Z| ≤ z₊`, `ψ = s* - arcsin Z` stays in `[0, ψ₊]`, `|φ₁| ≤ 6 z₊ / 5`
and `ζ₁ = (Z, √(1 - Z²))`, and the amplitudes obey the reduced equations of the first stage on the
clock. -/
@[expose] def FirstStageSteerAt (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (R : SkeletonReadout)
    (lam : ℝ) : Prop :=
  (∀ t : ℝ, t ≤ R.tOne 1 → R.ZsteerAt P N1 k 1 lam t = Real.sin P.sStar) ∧
  (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, R.tB 1 - δ ≤ t → R.ZsteerAt P N1 k 1 lam t = 0) ∧
  (∀ t ∈ Icc (R.tOne 1) (R.tOne 1 + (R.Gam P N1 k 1)⁻¹),
    firstStagePrescription P N1 k R lam t = 1 - P.eta (firstStageClock P N1 k R t) ∧
      0 ≤ firstStagePrescription P N1 k R lam t ∧ firstStagePrescription P N1 k R lam t ≤ 1) ∧
  (∀ t ∈ Icc (R.tOne 1 + (R.Gam P N1 k 1)⁻¹) (R.tB 1),
    firstStagePrescription P N1 k R lam t =
      -(lam / Real.sin P.sStar *
        P.eta2 (SkeletonReadout.Lam P N1 k 1 * (firstStageClock P N1 k R t - 1)))) ∧
  (∀ t ∈ Icc (R.tOne 1) (R.tB 1),
    |R.ZsteerAt P N1 k 1 lam t| ≤ P.zPlus ∧ R.ZsteerAt P N1 k 1 lam t ≤ Real.sin P.sStar ∧
    R.psi t = P.sStar - Real.arcsin (R.ZsteerAt P N1 k 1 lam t) ∧
    0 ≤ R.psi t ∧ R.psi t ≤ P.psiPlus ∧
    R.phi 1 t = Real.arcsin (R.ZsteerAt P N1 k 1 lam t) ∧ |R.phi 1 t| ≤ 6 / 5 * P.zPlus ∧
    (R.zeta 1 t) 0 = Real.sin (R.phi 1 t) ∧ (R.zeta 1 t) 0 = R.ZsteerAt P N1 k 1 lam t ∧
    (R.zeta 1 t) 1 = Real.sqrt (1 - R.ZsteerAt P N1 k 1 lam t ^ 2) ∧ W.zeta2Lo ≤ (R.zeta 1 t) 1 ∧
    R.bcoef P N1 1 t = N P N1 1 * R.ZsteerAt P N1 k 1 lam t) ∧
  R.psi (R.tOne 1) = 0 ∧ firstStageSlope P N1 R (R.tOne 1) = 1 ∧
  (∀ t ∈ Ioo (R.tOne 1) (R.tB 1),
    R.psidot t = -(R.ZdotAt P N1 k 1 lam t) / Real.cos (P.sStar - R.psi t) ∧
    (R.Theta 1 t ≠ 0 →
      HasDerivAt (R.Pamp 1) (R.Gam P N1 k 1 * firstStageSlope P N1 R t * R.Pamp 1 t) t) ∧
    HasDerivAt (R.Theta 1) (R.Gam P N1 k 1 * (R.sigma 0 / N P N1 1) * R.Omega 1 t) t ∧
    HasDerivAt (fun r ↦ R.Gam P N1 k 1 * (R.sigma 0 / N P N1 1) * R.Omega 1 r)
      (R.Gam P N1 k 1 ^ 2 * firstStagePrescription P N1 k R lam t * R.Theta 1 t) t ∧
    (R.Theta 1 t ≠ 0 →
      HasDerivAt (firstStageSlope P N1 R)
        (R.Gam P N1 k 1 * (firstStagePrescription P N1 k R lam t -
          firstStageSlope P N1 R t ^ 2)) t))

/-- Proposition 4.8 together with its arcsine facts, for the protocol readout at the chosen kick and
for every member of the kick family. -/
@[expose] def FirstStageSteer (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) :
    Prop :=
  SteerArcsinStatement ∧ FirstStageSteerAt W P N1 k S (S.lam 1) ∧
    ∀ lam ∈ Icc 0 (S.lamMax P N1 k 1),
      FirstStageSteerAt W P N1 k (Protocol.familyReadout W P N1 k 1 lam) lam

/-- Proposition 4.6 holds for the protocol readout on `[t_in(1), t_a(2)]` under the standing
hypotheses, when the first stage has no default. -/
@[expose] def FirstStageFrameStatement : Prop :=
  ForallStanding fun W _ P _ εs N1 k ↦
    KAdmissible P k →
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
      ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn 1) ((Protocol.readout W P N1 k).tA 2),
        FirstStageFrame P N1 k (Protocol.readout W P N1 k) t

/-- Proposition 4.7 holds for the protocol readout under the standing hypotheses, when the first
stage has no default. -/
@[expose] def FirstStageGrowthStatement : Prop :=
  ForallStanding fun W _ P _ εs N1 k ↦
    KAdmissible P k →
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
      (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
      FirstStageGrowth P N1 k (Protocol.readout W P N1 k)

end StageAnalysis

end AffineCore
