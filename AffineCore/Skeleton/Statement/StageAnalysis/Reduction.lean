/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Steps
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
# Lemma 4.14, the reduction of the steer to the model

We read the steer phase of a later stage `m` with kick `λ`, up to a time `t'`, off a skeleton
readout as a `SteerSystem` on the clock `τ = Γ (t - t₁)` (`steerSystemOf`), with coefficients
`coefC1` to `coefD4` made of `κ`, `epsA`, the error terms and the steer prescription.
`SteerReductionHyp` collects the hypotheses of Lemma 4.14. Under them part `R0` recovers the angles
and lengths of the steer, parts `M1` to `M4` say that the read-off system obeys the reduced
equations with coefficients within `kRed εs` of their model values, `SteerReductionModel` concludes
the model hypothesis with error `(1 + kRed + kChi1 + kW0 + kV0) εs`, and `SteerReductionSigns` gives
the signs of the amplitude and slope. The closed forms `SteerReduction*Statement` state each part
along every member of the kick family (`ClosedOnKicks`).
-/

public section

noncomputable section
open Real Set MeasureTheory
open scoped ContDiff

namespace AffineCore

namespace StageAnalysis

/-- The time of stage `m` at clock `τ` of the steer, `t₁ + τ/Γ`. -/
@[expose]
def steerTime (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (τ : ℝ) :
    ℝ :=
  S.tOne m + τ / S.Gam P N1 k m

/-- The coefficient `c1` of the read-off model, `(κ / sin s_m) cos ϑ_m`. -/
@[expose]
def coefC1 (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  kappa S m t / sinTilt P N1 k S m * Real.cos (S.vartheta m t)

/-- The error `d1` of the read-off model, `χ E2 / Γ`. -/
@[expose]
def coefD1 (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  chi S m t * S.E2 m t / S.Gam P N1 k m

/-- The coefficient `c2` of the read-off model, `(1 + epsA) κ / sin s_m`. -/
@[expose]
def coefC2 (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  (1 + epsA P N1 S m t) * kappa S m t / sinTilt P N1 k S m

/-- The coefficient `c3` of the read-off model, `sin s_m / κ`. -/
@[expose]
def coefC3 (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  sinTilt P N1 k S m / kappa S m t

/-- The coefficient `c4` of the read-off model, `κ(t₁) (1 + e4) / sin s_m`. -/
@[expose] def coefC4 (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : ℝ :=
  kappa S m (S.tOne m) / sinTilt P N1 k S m * (1 + e4 S m)

/-- The error `d3` of the read-off model, `1 - κ(t₁) (1 + e4) / κ`. -/
@[expose] def coefD3 (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  1 - kappa S m (S.tOne m) / kappa S m t * (1 + e4 S m)

/-- The error `d2` of the read-off model with kick `λ`, made of `epsA`, `κ`, the steer prescription
`ZsteerAt` and the cosines of `φ_m` and `ϑ_m`. -/
@[expose]
def coefD2 (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (lam t : ℝ) :
    ℝ :=
  (1 + epsA P N1 S m t) *
      (kappa S m t * (Real.cos (S.phi m t) - 1) -
        S.ZsteerAt P N1 k m lam t * (Real.cos (S.vartheta m t) - 1)) /
    (sinTilt P N1 k S m * chi S m t)

/-- The normalized growth coefficient `a N χ₁ / (σ_{m-1} Γ)` of the newest layer, the coefficient of
the Riccati law for the slope. -/
@[expose]
def kLoop (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  S.acoef P N1 k m t * N P N1 m * chiOne S m / (S.sigma (m - 1) * S.Gam P N1 k m)

/-- The error `d4` of the read-off model, `kLoop - c2 χ₁ / χ²`, so that `ksteer` equals `kLoop`. -/
@[expose]
def coefD4 (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  kLoop P N1 k S m t - coefC2 P N1 k S m t * chiOne S m / chi S m t ^ 2

/-- The steer system read off stage `m` of `S` with kick `λ` on the clock interval up to `t'`: the
steering rate `Λ`, the normalized kick `μ`, the initial length `χ₁`, the unknowns `χ`, `W`, `v`,
`log P` along `steerTime`, and the coefficients `coefC1` to `coefD4`. -/
@[expose] def steerSystemOf (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (lam t' : ℝ) : SteerSystem where
  Lm := SkeletonReadout.Lam P N1 k m
  mu := muSteer P N1 k S m lam
  chi1 := chiOne S m
  tauEnd := S.Gam P N1 k m * (t' - S.tOne m)
  chi := fun τ ↦ chi S m (steerTime P N1 k S m τ)
  W := fun τ ↦ Wsh S m (steerTime P N1 k S m τ)
  v := fun τ ↦ vsh P N1 S m (steerTime P N1 k S m τ)
  logP := fun τ ↦ Real.log (S.Pamp m (steerTime P N1 k S m τ))
  c1 := fun τ ↦ coefC1 P N1 k S m (steerTime P N1 k S m τ)
  c2 := fun τ ↦ coefC2 P N1 k S m (steerTime P N1 k S m τ)
  c3 := fun τ ↦ coefC3 P N1 k S m (steerTime P N1 k S m τ)
  c4 := coefC4 P N1 k S m
  d1 := fun τ ↦ coefD1 P N1 k S m (steerTime P N1 k S m τ)
  d2 := fun τ ↦ coefD2 P N1 k S m lam (steerTime P N1 k S m τ)
  d3 := fun τ ↦ coefD3 S m (steerTime P N1 k S m τ)
  d4 := fun τ ↦ coefD4 P N1 k S m (steerTime P N1 k S m τ)

/-- The hypotheses of Lemma 4.14 at stage `m ≥ 2` with kick `λ ∈ [0, λmax]` up to `t' ∈ [t₁, t_b]`:
smallness, (H), the bootstrap boxes, the steer bootstrap `bootBS`, the steer prescription for
`ζ_{m,0}`, the values at `t₁` within `kChi1 εs`, `kW0 εs`, `kV0 εs` and `kE4 εs` of the model data,
negative amplitudes at `t₁`, and `κ` and `epsA` in their bands up to `t'`. -/
@[expose] def SteerReductionHyp (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (lam t' : ℝ) : Prop :=
  SmallEnough W L P ε εs ∧ 2 ≤ m ∧ hypH W L P ε εs N1 k S m ∧ BootB W P ε N1 k S m t' ∧
    BootBJ W S m t' ∧
    S.tOne m ≤ t' ∧ t' ≤ S.tB m ∧ bootBS P S m t' ∧
    0 ≤ lam ∧ lam ≤ S.lamMax P N1 k m ∧
    (∀ t ∈ Icc (S.tOne m) t', (S.zeta m t) 0 = S.ZsteerAt P N1 k m lam t) ∧
    (Window.relTol (L.kChi1 * εs)).Mem (chiOne S m) ∧ |Wsh S m (S.tOne m)| ≤ L.kW0 * εs ∧
    (Window.relTol (L.kV0 * εs)).Mem (vsh P N1 S m (S.tOne m)) ∧
    0 < kappa S m (S.tOne m) ∧ (S.zeta m (S.tOne m)) 0 = kappa S m (S.tOne m) * (1 + e4 S m) ∧
    |e4 S m| ≤ L.kE4 * εs ∧
    S.Theta m (S.tOne m) < 0 ∧ S.Omega m (S.tOne m) < 0 ∧
    ∀ t ∈ Icc (S.tIn m) t',
      (1 - L.kKappa * εs) * sinTilt P N1 k S m ≤ kappa S m t ∧ kappa S m t ≤ sinTilt P N1 k S m ∧
      |epsA P N1 S m t| ≤ L.kEpsA * εs

/-- Lemma 4.14 (R0). Under the hypotheses and the narrow steer bootstrap `bootBS_rec`, during the
steer `|φ_m|` and `|φ_{m-1}|` stay below `(1 + kPhiSteer εs)` times multiples of `ϖ_m`, the relative
tilt stays in `(0, (1 + kVarthetaHi εs) s_m]`, the vertical component of `ζ_m` stays above
`1 - kZeta2 εs` and `log |ζ_m|` in `[-kRhoSteer εs, log(3/2) + kRhoSteer εs]`. -/
@[expose]
def SteerReductionAngles (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (lam t' : ℝ) : Prop :=
  SteerReductionHyp W L P ε εs N1 k S m lam t' → bootBS_rec L εs S m t' →
    ∀ t ∈ Icc (S.tOne m) t',
      |S.phi m t| ≤ P.cLam * P.H2 * (1 + L.kPhiSteer * εs) * S.varpi P N1 k m ∧
      0 < S.vartheta m t ∧
      S.vartheta m t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k m ∧
      |S.phi (m - 1) t| ≤ (P.cLam * P.H2 + 1) * (1 + L.kPhiSteer * εs) * S.varpi P N1 k m ∧
      1 - L.kZeta2 * εs ≤ (S.zeta m t) 1 ∧
      -(L.kRhoSteer * εs) ≤ S.rho m t ∧
      S.rho m t ≤ Real.log (3 / 2) + L.kRhoSteer * εs

/-- Lemma 4.14 (M1). Under the hypotheses the read-off `χ`, `c1` and `d1` are continuous,
`χ' = c1 W + d1`, and `|c1 - 1|`, `|d1|` are at most `kRed εs`. -/
@[expose]
def SteerReductionLength (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (lam t' : ℝ) : Prop :=
  SteerReductionHyp W L P ε εs N1 k S m lam t' →
    ContinuousOn (steerSystemOf P N1 k S m lam t').chi
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    ContinuousOn (steerSystemOf P N1 k S m lam t').c1
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    ContinuousOn (steerSystemOf P N1 k S m lam t').d1
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    (∀ τ ∈ Ioo 0 (steerSystemOf P N1 k S m lam t').tauEnd,
      HasDerivAt (steerSystemOf P N1 k S m lam t').chi
        ((steerSystemOf P N1 k S m lam t').c1 τ * (steerSystemOf P N1 k S m lam t').W τ +
          (steerSystemOf P N1 k S m lam t').d1 τ) τ) ∧
    ∀ τ ∈ Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd,
      |(steerSystemOf P N1 k S m lam t').c1 τ - 1| ≤ L.kRed * εs ∧
        |(steerSystemOf P N1 k S m lam t').d1 τ| ≤ L.kRed * εs

/-- Lemma 4.14 (M2). Under the hypotheses the read-off `W`, `c2`, `c3`, `d2`, `d3` are continuous,
`W` obeys (M2) before and during the kick, and `|c2 - 1|`, `|c3 - 1|`, `|d2|`, `|d3|` are at most
`kRed εs`. -/
@[expose]
def SteerReductionVorticity (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (lam t' : ℝ) : Prop :=
  SteerReductionHyp W L P ε εs N1 k S m lam t' →
    ContinuousOn (steerSystemOf P N1 k S m lam t').W
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    ContinuousOn (steerSystemOf P N1 k S m lam t').c2
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    ContinuousOn (steerSystemOf P N1 k S m lam t').c3
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    ContinuousOn (steerSystemOf P N1 k S m lam t').d2
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    ContinuousOn (steerSystemOf P N1 k S m lam t').d3
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    (∀ τ ∈ Ioo 0 (min 1 (steerSystemOf P N1 k S m lam t').tauEnd),
      HasDerivAt (steerSystemOf P N1 k S m lam t').W
        ((steerSystemOf P N1 k S m lam t').c2 τ *
              (steerSystemOf P N1 k S m lam t').gsteerFirst ⟨P.eta, P.eta2⟩ τ /
            (steerSystemOf P N1 k S m lam t').chi τ +
          (steerSystemOf P N1 k S m lam t').d2 τ) τ) ∧
    (∀ τ ∈ Ioo 1 (steerSystemOf P N1 k S m lam t').tauEnd,
      HasDerivAt (steerSystemOf P N1 k S m lam t').W
        ((steerSystemOf P N1 k S m lam t').c2 τ *
              (steerSystemOf P N1 k S m lam t').gsteerDip ⟨P.eta, P.eta2⟩ τ /
            (steerSystemOf P N1 k S m lam t').chi τ +
          (steerSystemOf P N1 k S m lam t').d2 τ) τ) ∧
    ∀ τ ∈ Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd,
      |(steerSystemOf P N1 k S m lam t').c2 τ - 1| ≤ L.kRed * εs ∧
        |(steerSystemOf P N1 k S m lam t').c3 τ - 1| ≤ L.kRed * εs ∧
        |(steerSystemOf P N1 k S m lam t').d2 τ| ≤ L.kRed * εs ∧
        |(steerSystemOf P N1 k S m lam t').d3 τ| ≤ L.kRed * εs

/-- Lemma 4.14 (M3). Under the hypotheses the read-off `v` and `d4` are continuous, `v` obeys the
Riccati law (M3) before and during the kick, and `|c4 - 1|`, `|d4|` are at most `kRed εs`. -/
@[expose]
def SteerReductionSlope (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (lam t' : ℝ) : Prop :=
  SteerReductionHyp W L P ε εs N1 k S m lam t' →
    ContinuousOn (steerSystemOf P N1 k S m lam t').v
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    ContinuousOn (steerSystemOf P N1 k S m lam t').d4
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    (∀ τ ∈ Ioo 0 (min 1 (steerSystemOf P N1 k S m lam t').tauEnd),
      HasDerivAt (steerSystemOf P N1 k S m lam t').v
        ((steerSystemOf P N1 k S m lam t').fsteerFirst ⟨P.eta, P.eta2⟩ τ -
          (steerSystemOf P N1 k S m lam t').ksteer τ *
            (steerSystemOf P N1 k S m lam t').v τ ^ 2) τ) ∧
    (∀ τ ∈ Ioo 1 (steerSystemOf P N1 k S m lam t').tauEnd,
      HasDerivAt (steerSystemOf P N1 k S m lam t').v
        ((steerSystemOf P N1 k S m lam t').fsteerDip ⟨P.eta, P.eta2⟩ τ -
          (steerSystemOf P N1 k S m lam t').ksteer τ *
            (steerSystemOf P N1 k S m lam t').v τ ^ 2) τ) ∧
    |(steerSystemOf P N1 k S m lam t').c4 - 1| ≤ L.kRed * εs ∧
    ∀ τ ∈ Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd,
      |(steerSystemOf P N1 k S m lam t').d4 τ| ≤ L.kRed * εs

/-- Lemma 4.14 (M4). Under the hypotheses the read-off `log P` is continuous with
`(log P)' = ksteer v`. -/
@[expose]
def SteerReductionAmplitude (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (lam t' : ℝ) : Prop :=
  SteerReductionHyp W L P ε εs N1 k S m lam t' →
    ContinuousOn (steerSystemOf P N1 k S m lam t').logP
        (Icc 0 (steerSystemOf P N1 k S m lam t').tauEnd) ∧
    ∀ τ ∈ Ioo 0 (steerSystemOf P N1 k S m lam t').tauEnd,
      HasDerivAt (steerSystemOf P N1 k S m lam t').logP
        ((steerSystemOf P N1 k S m lam t').ksteer τ * (steerSystemOf P N1 k S m lam t').v τ) τ

/-- Lemma 4.14, the conjunction of `R0` and `M1` to `M4`. -/
@[expose] def SteerReduction (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (lam t' : ℝ) : Prop :=
  SteerReductionAngles W L P ε εs N1 k S m lam t' ∧
    SteerReductionLength W L P ε εs N1 k S m lam t' ∧
    SteerReductionVorticity W L P ε εs N1 k S m lam t' ∧
    SteerReductionSlope W L P ε εs N1 k S m lam t' ∧
    SteerReductionAmplitude W L P ε εs N1 k S m lam t'

/-- Under the hypotheses of Lemma 4.14 the read-off steer system satisfies the model hypothesis with
error `(1 + kRed + kChi1 + kW0 + kV0) εs`. -/
@[expose]
def SteerReductionModel (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (lam t' : ℝ) : Prop :=
  SteerReductionHyp W L P ε εs N1 k S m lam t' →
    (steerSystemOf P N1 k S m lam t').ModelHyp ⟨P.eta, P.eta2⟩ P.cLam
      ((1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs)

/-- Under the hypotheses of Lemma 4.14, during the steer `Θ_m < 0`, the slope is positive in the
first unit of clock and the normalized slope stays above `-cLam H2 (1 + kRed εs)`. -/
@[expose]
def SteerReductionSigns (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (lam t' : ℝ) : Prop :=
  SteerReductionHyp W L P ε εs N1 k S m lam t' →
    ∀ t ∈ Icc (S.tOne m) t',
      S.Theta m t < 0 ∧ 0 < S.Pamp m t ∧
      (S.Gam P N1 k m * (t - S.tOne m) ≤ 1 → 0 < S.slope m t) ∧
      -(P.cLam * P.H2 * (1 + L.kRed * εs)) ≤ vsh P N1 S m t

/-- `X` holds along the family of readouts of every stage `m` with kick `lam`, at every time `t'`,
under the standing hypotheses and the solvability of the setup of stage `m - 1`. -/
@[expose] def ClosedOnKicks (X : StageWindows → StageLetters → DesignParams → ℝ → ℝ → ℝ → (ℕ → ℕ) →
    SkeletonReadout → ℕ → ℝ → ℝ → Prop) : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦
    KAdmissible P k → ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
      ∀ (m : ℕ) (lam t' : ℝ),
        NoDefaultRuns (Protocol.protocolData W.CS P N1 k).pr
            (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)) →
          X W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m lam t'

/-- Lemma 4.14 (R0) along every member of the kick family under the standing hypotheses. -/
@[expose] def SteerReductionAnglesStatement : Prop := ClosedOnKicks SteerReductionAngles

/-- Lemma 4.14 (M1) along every member of the kick family under the standing hypotheses. -/
@[expose] def SteerReductionLengthStatement : Prop := ClosedOnKicks SteerReductionLength

/-- Lemma 4.14 (M2) along every member of the kick family under the standing hypotheses. -/
@[expose] def SteerReductionVorticityStatement : Prop := ClosedOnKicks SteerReductionVorticity

/-- Lemma 4.14 (M3) along every member of the kick family under the standing hypotheses. -/
@[expose] def SteerReductionSlopeStatement : Prop := ClosedOnKicks SteerReductionSlope

/-- Lemma 4.14 (M4) along every member of the kick family under the standing hypotheses. -/
@[expose] def SteerReductionAmplitudeStatement : Prop := ClosedOnKicks SteerReductionAmplitude

/-- Lemma 4.14 along every member of the kick family under the standing hypotheses. -/
@[expose] def SteerReductionStatement : Prop := ClosedOnKicks SteerReduction

/-- The model hypothesis of the read-off steer system along every member of the kick family. -/
@[expose] def SteerReductionModelStatement : Prop := ClosedOnKicks SteerReductionModel

/-- The signs of Lemma 4.14 along every member of the kick family under the standing hypotheses. -/
@[expose] def SteerReductionSignsStatement : Prop := ClosedOnKicks SteerReductionSigns

end StageAnalysis

end AffineCore
