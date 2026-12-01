/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.OldStrain
public import AffineCore.Skeleton.Statement.StageAnalysis.ModelLinks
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
# The steps of a later stage: growth, blend and steer

We state the steps of the analysis of a later stage `m ≥ 2` of Lemma S. Step G (`GrowthStep` and its
parts) treats the growth phase: while the layer below is flat the newest layer keeps its tilt and
length up to `kGrowthDrift εs`, its coefficients `a` and `b` track the rate `Γ_m`, its slope tracks
the growing mode, and the amplitude reaches its target in time about `L_m/Γ_m`. Step B (`BlendStep`)
treats the blend: the layer below stays within `kBlendPrev εs` of flat, the newest layer drifts by
at most `kBlendDrift εs`, and the data at `t₁` are close to those of the steer model. Step S
(`SteerPrescription`) rewrites the steer prescription in terms of `κ`, `χ` and the kick. `bootBS`
and `bootBS_rec` are the wide and narrow bootstrap bands of the steer, and the closed forms
`StepG*Closed`, `StepB*Closed` and `SteerPrescriptionStatement` state each step along every member
of the kick family.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore



namespace StageAnalysis

/-- The length `|ζ_m(t)|` of the newest covector. -/
@[expose] def chi (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ := ‖S.zeta m t‖

/-- The length `χ₁ = |ζ_m(t₁)|` of the newest covector at the start of the steer. -/
@[expose] def chiOne (S : SkeletonReadout) (m : ℕ) : ℝ := ‖S.zeta m (S.tOne m)‖

/-- The normalized vorticity `Ω_{m-1}/σ_{m-1}` of the layer below. -/
@[expose] def Wsh (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ := S.Omega (m - 1) t / S.sigma (m - 1)

/-- The normalized slope `σ_{m-1} (Ω_m/Θ_m) / (N_m χ₁)` of the newest layer. -/
@[expose] def vsh (P : DesignParams) (N1 : ℝ) (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  S.sigma (m - 1) * S.slope m t / (N P N1 m * chiOne S m)

/-- The steer clock `Γ_m (t - t₁)`. -/
@[expose]
def tau (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  S.Gam P N1 k m * (t - S.tOne m)

/-- The normalized kick strength `λ / (Λ_m sin s_m)`. -/
@[expose]
def muSteer (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (lam : ℝ) : ℝ :=
  lam / (SkeletonReadout.Lam P N1 k m * sinTilt P N1 k S m)

/-- The relative error `ζ_{m,0}(t₁)/κ(t₁) - 1` of the horizontal component at the start of the
steer. -/
@[expose]
def e4 (S : SkeletonReadout) (m : ℕ) : ℝ := (S.zeta m (S.tOne m)) 0 / kappa S m (S.tOne m) - 1

/-- The steer bootstrap band at time `t`: `χ` within a factor two of `χ₁` and the normalized
vorticity of the layer below in `[-1, 2 + cLam]`. -/
@[expose] def SteerBootstrapBand (P : DesignParams) (S : SkeletonReadout) (m : ℕ) (t : ℝ) : Prop :=
  chiOne S m / 2 ≤ chi S m t ∧ chi S m t ≤ 2 * chiOne S m ∧
  -1 ≤ Wsh S m t ∧ Wsh S m t ≤ 2 + P.cLam

/-- The steer bootstrap band holds on `[t₁, t']`. -/
@[expose] def bootBS (P : DesignParams) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  ∀ t ∈ Icc (S.tOne m) t', SteerBootstrapBand P S m t

/-- The narrow steer band on `[t₁, t']`: `χ` in `[(1 - 2 kChi εs) χ₁, (3/2 + 2 kChi εs) χ₁]` and the
normalized vorticity of the layer below at least `-2 kOmegaPrev εs`. -/
@[expose]
def bootBS_rec (L : StageLetters) (εs : ℝ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  ∀ t ∈ Icc (S.tOne m) t',
    (1 - 2 * L.kChi * εs) * chiOne S m ≤ chi S m t ∧
    chi S m t ≤ (3 / 2 + 2 * L.kChi * εs) * chiOne S m ∧
    -(2 * L.kOmegaPrev * εs) ≤ Wsh S m t

/-- Step G, the exact part. For a stage `m ≥ 2` with (H), the bootstrap boxes up to an admissible
`t'` and `ψ̇` equal to the feedback of layer `m - 1` on `[t_in, t']`, the relative tilt decreases,
the layer below stays flat with `ζ₀ = φ = Ω = 0`, the polar angle of layer `m` equals its relative
tilt and `E1 ≥ 0`. -/
@[expose]
def GrowthExact (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    (∀ t ∈ Icc (S.tIn m) t', S.psidot t = S.feedback P N1 k (m - 1) t) →
    AntitoneOn (S.vartheta m) (Icc (S.tIn m) t') ∧
    ∀ t ∈ Icc (S.tIn m) t',
      (S.zeta (m - 1) t) 0 = 0 ∧ S.phi (m - 1) t = 0 ∧ S.Omega (m - 1) t = 0 ∧
      S.phi m t = S.vartheta m t ∧ 0 ≤ S.E1 m t

/-- Step G, the drift. For a stage `m ≥ 2` with (H), the bootstrap boxes up to an admissible `t'`
and `ψ̇` equal to the feedback of layer `m - 1` on `[t_in, t']`, the relative tilt stays within
`kGrowthDrift εs s_m` below `s_m` and `|log |ζ_m||` stays below `kGrowthDrift εs`. -/
@[expose]
def GrowthDrift (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    (∀ t ∈ Icc (S.tIn m) t', S.psidot t = S.feedback P N1 k (m - 1) t) →
    ∀ t ∈ Icc (S.tIn m) t',
      0 ≤ S.sTilt P N1 k m - S.vartheta m t ∧
      S.sTilt P N1 k m - S.vartheta m t ≤ L.kGrowthDrift * εs * S.sTilt P N1 k m ∧
      |S.rho m t| ≤ L.kGrowthDrift * εs

/-- Step G, the coefficients. For a stage `m ≥ 2` with (H), the bootstrap boxes up to an admissible
`t'` and `ψ̇` equal to the feedback of layer `m - 1` on `[t_in, t']`, `𝒢_m` is within a relative
`kGyr εs` of `A_{m-1} κ`, `a` and `b` are positive, `√(ab)` is within `kGamma εs` of `Γ_m`, and
`√(b/a)` is within `kEigen εs` of `N_m e^ρ / σ_{m-1}` and of `N_m / σ_{m-1}`. -/
@[expose]
def GrowthCoeffs (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    (∀ t ∈ Icc (S.tIn m) t', S.psidot t = S.feedback P N1 k (m - 1) t) →
    ∀ t ∈ Icc (S.tIn m) t',
      (Window.relTol (L.kGyr * εs)).MemScaled (S.Aamp P N1 (m - 1) t * kappa S m t)
        (S.calG P N1 k m t) ∧
      0 < S.acoef P N1 k m t ∧ 0 < S.bcoef P N1 m t ∧
      (Window.relTol (L.kGamma * εs)).MemScaled (S.Gam P N1 k m)
        (Real.sqrt (S.acoef P N1 k m t * S.bcoef P N1 m t)) ∧
      (Window.relTol (L.kEigen * εs)).MemScaled
        (N P N1 m * Real.exp (S.rho m t) / S.sigma (m - 1))
        (Real.sqrt (S.bcoef P N1 m t / S.acoef P N1 k m t)) ∧
      (Window.relTol (L.kEigen * εs)).Mem
        ((N P N1 m / S.sigma (m - 1)) / Real.sqrt (S.bcoef P N1 m t / S.acoef P N1 k m t))

/-- Step G, the rates. For a stage `m ≥ 2` with (H), the bootstrap boxes up to an admissible `t'`
and `ψ̇` equal to the feedback of layer `m - 1` on `[t_in, t']`, the logarithmic derivatives of `a`
and `b` are each at most `kLogCoef 𝔰_m` and together at most `2 kLogCoef εs Γ_m / L_m`. -/
@[expose]
def GrowthRates (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    (∀ t ∈ Icc (S.tIn m) t', S.psidot t = S.feedback P N1 k (m - 1) t) →
    ∀ t ∈ Icc (S.tIn m) t',
      ∃ da db : ℝ,
        HasDerivWithinAt (S.acoef P N1 k m) da (Icc (S.tIn m) t') t ∧
        HasDerivWithinAt (S.bcoef P N1 m) db (Icc (S.tIn m) t') t ∧
        |da / S.acoef P N1 k m t| ≤ L.kLogCoef * frakS P N1 k S m ∧
        |db / S.bcoef P N1 m t| ≤ L.kLogCoef * frakS P N1 k S m ∧
        |da / S.acoef P N1 k m t| + |db / S.bcoef P N1 m t| ≤
          2 * L.kLogCoef * εs * S.Gam P N1 k m / logGain P N1 k m

/-- Step G, the tracking. For a stage `m ≥ 2` with (H), the bootstrap boxes up to an admissible `t'`
and `ψ̇` equal to the feedback of layer `m - 1` on `[t_in, t']`, the slope `Ω/Θ` is within
`kTrack εs` of `√(b/a)`, and the growth rate `a Ω/Θ` is positive and within `kGrowthRate εs` of
`Γ_m`. -/
@[expose]
def GrowthTrack (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    (∀ t ∈ Icc (S.tIn m) t', S.psidot t = S.feedback P N1 k (m - 1) t) →
    ∀ t ∈ Icc (S.tIn m) t',
      (Window.relTol (L.kTrack * εs)).Mem
        (S.slope m t / Real.sqrt (S.bcoef P N1 m t / S.acoef P N1 k m t)) ∧
      (Window.relTol (L.kGrowthRate * εs)).MemScaled (S.Gam P N1 k m)
        (S.acoef P N1 k m t * S.slope m t) ∧
      0 < S.acoef P N1 k m t * S.slope m t

/-- Step G, the top pair. For a stage `m ≥ 2` with (H), the bootstrap boxes up to an admissible `t'`
and `ψ̇` equal to the feedback of layer `m - 1` on `[t_in, t']`, `Θ_m` and `Ω_m` are negative with
`|Ω_m| ≤ (1 + kTopPair εs) N_m P_m / σ_{m-1}`. -/
@[expose]
def GrowthTopPair (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    (∀ t ∈ Icc (S.tIn m) t', S.psidot t = S.feedback P N1 k (m - 1) t) →
    ∀ t ∈ Icc (S.tIn m) t',
      S.Theta m t < 0 ∧ S.Omega m t < 0 ∧
      |S.Omega m t| ≤ (1 + L.kTopPair * εs) * N P N1 m * S.Pamp m t / S.sigma (m - 1)

/-- Step G, the reach. For a stage `m ≥ 2` with (H), the bootstrap boxes up to `t_a` and `ψ̇`
equal to the feedback of layer `m - 1` in growth, the amplitude starts positive, equals its target
`N_m^{β-1}` at `t_a`, and `t_a` comes before `t_in + CS / σ_{m-2}`. -/
@[expose]
def GrowthReach (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  2 ≤ m → BootBJ W S m (S.tA m) → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m (S.tA m) →
    (∀ t ∈ Icc (S.tIn m) (S.tA m), S.psidot t = S.feedback P N1 k (m - 1) t) →
    0 < S.Pamp m (S.tIn m) ∧ S.Pamp m (S.tA m) = N P N1 m ^ (-1 + beta) ∧
    S.tA m < S.tIn m + W.CS / S.sigma (m - 2)

/-- Step G, the hit. Under (H) and the bootstrap up to `t_a`, if the amplitude first reaches its
target at `t_a` then it is strictly increasing in growth, the growth lasts `L_m/Γ_m` up to a
relative `kTau εs`, at least the ramp time, and the whole stage fits in a time of order `1/σ_{m-2}`
up to `kStageLen εs`. -/
@[expose]
def GrowthHit (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  2 ≤ m → BootBJ W S m (S.tA m) → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m (S.tA m) →
    S.Pamp m (S.tA m) = N P N1 m ^ (-1 + beta) →
    (∀ t ∈ Ico (S.tIn m) (S.tA m), S.Pamp m t < N P N1 m ^ (-1 + beta)) →
    StrictMonoOn (S.Pamp m) (Icc (S.tIn m) (S.tA m)) ∧
    (Window.relTol (L.kTau * εs)).MemScaled (logGain P N1 k m / S.Gam P N1 k m)
      (S.tA m - S.tIn m) ∧
    0 < S.Gam P N1 k m ∧ S.tIn m + (S.Gam P N1 k m)⁻¹ ≤ S.tA m ∧
    S.tA m - S.tIn m + (2 + (SkeletonReadout.Lam P N1 k m)⁻¹) / S.Gam P N1 k m ≤
      (1 + L.kStageLen * εs) *
        (1 + 2 / logGain P N1 k m + 1 / logGain P N1 k m ^ 2) / S.sigma (m - 2)

/-- Step G, the box form. For a stage `m ≥ 2` with (H), the bootstrap boxes up to an admissible `t'`
and `ψ̇` equal to the feedback of layer `m - 1` on `[t_in, t']`, the readout lies in the explicit
bands that the growth boxes recover: the layer below flat, the tilt and length drifts, two-sided
bounds on `a`, `b` and `√(b/a)`, the ratio of `Ω` to the growing mode within
`(1 ± kLogCoef εs)(1 ± kEigen εs)`, the logarithmic derivatives of `a` and `b`, negative amplitudes,
a decreasing relative tilt and an increasing amplitude. -/
@[expose] def GrowthBox (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    (∀ t ∈ Icc (S.tIn m) t', S.psidot t = S.feedback P N1 k (m - 1) t) →
    (∀ t ∈ Icc (S.tIn m) t',
      (S.zeta (m - 1) t) 0 = 0 ∧ S.phi (m - 1) t = 0 ∧ S.Omega (m - 1) t = 0 ∧
      S.phi m t = S.vartheta m t ∧ 0 ≤ S.E1 m t ∧
      0 ≤ S.sTilt P N1 k m - S.vartheta m t ∧
      S.sTilt P N1 k m - S.vartheta m t ≤ L.kGrowthDrift * εs * S.sTilt P N1 k m ∧
      1 - L.kGrowthDrift * εs ≤ Real.exp (S.rho m t) ∧
      Real.exp (S.rho m t) ≤ 1 + 2 * (L.kGrowthDrift * εs) ∧
      0 < S.acoef P N1 k m t ∧ 0 < S.bcoef P N1 m t ∧
      ((1 - (L.kClock + 4 * L.kRhoIncr) * εs) * S.sigma (m - 1) ^ 2 *
            Real.sin ((1 - L.kGrowthDrift * εs) * S.sTilt P N1 k m) - |P.A0|) /
          (N P N1 m * (1 + 2 * (L.kGrowthDrift * εs))) ≤ S.acoef P N1 k m t ∧
      S.acoef P N1 k m t ≤
        (|P.A0| + (1 + (2 * (L.kAmpHold * εs) + (L.kClock + 4 * L.kRhoIncr) * εs)) *
            (S.sigma (m - 1) ^ 2 / (1 - εs ^ 2))) / (N P N1 m * (1 - L.kGrowthDrift * εs)) ∧
      N P N1 m * (1 - L.kGrowthDrift * εs) *
          Real.sin ((1 - L.kGrowthDrift * εs) * S.sTilt P N1 k m) ≤ S.bcoef P N1 m t ∧
      S.bcoef P N1 m t ≤ N P N1 m * (1 + 2 * (L.kGrowthDrift * εs)) * Real.sin (S.sTilt P N1 k m) ∧
      Real.sqrt ((N P N1 m * (1 - L.kGrowthDrift * εs) *
            Real.sin ((1 - L.kGrowthDrift * εs) * S.sTilt P N1 k m)) /
          ((|P.A0| + (1 + (2 * (L.kAmpHold * εs) + (L.kClock + 4 * L.kRhoIncr) * εs)) *
              (S.sigma (m - 1) ^ 2 / (1 - εs ^ 2))) / (N P N1 m * (1 - L.kGrowthDrift * εs))))
        ≤ Real.sqrt (S.bcoef P N1 m t / S.acoef P N1 k m t) ∧
      Real.sqrt (S.bcoef P N1 m t / S.acoef P N1 k m t) ≤
        Real.sqrt ((N P N1 m * (1 + 2 * (L.kGrowthDrift * εs)) * Real.sin (S.sTilt P N1 k m)) /
          (((1 - (L.kClock + 4 * L.kRhoIncr) * εs) * S.sigma (m - 1) ^ 2 *
              Real.sin ((1 - L.kGrowthDrift * εs) * S.sTilt P N1 k m) - |P.A0|) /
            (N P N1 m * (1 + 2 * (L.kGrowthDrift * εs))))) ∧
      (1 - L.kLogCoef * εs) * (1 - L.kEigen * εs) ≤
        S.Omega m t /
          (Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m)) *
            min (S.Theta m t) (-|S.Theta m (S.tIn m)| / 2)) ∧
      S.Omega m t /
          (Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m)) *
            min (S.Theta m t) (-|S.Theta m (S.tIn m)| / 2)) ≤
        (1 + L.kLogCoef * εs) * (1 + L.kEigen * εs) ∧
      (t ∈ Ioo (S.tIn m) t' → ∃ da db : ℝ,
        HasDerivAt (S.acoef P N1 k m) da t ∧ HasDerivAt (S.bcoef P N1 m) db t ∧
        |da / S.acoef P N1 k m t| ≤
          L.kLogCoef * (frakS P N1 k S m + εs * S.Gam P N1 k m / logGain P N1 k m) ∧
        |db / S.bcoef P N1 m t| ≤ L.kLogCoef * frakS P N1 k S m ∧
        |da / S.acoef P N1 k m t| + |db / S.bcoef P N1 m t| ≤
          2 * L.kLogCoef * εs * S.Gam P N1 k m / logGain P N1 k m) ∧
      S.Theta m t < 0 ∧ S.Omega m t < 0) ∧
    AntitoneOn (S.vartheta m) (Icc (S.tIn m) t') ∧ StrictMonoOn (S.Pamp m) (Icc (S.tIn m) t')

/-- Step G, the hit in box form. For a stage `m ≥ 2` with (H), the bootstrap boxes up to `t_a` and
`ψ̇` equal to the feedback of layer `m - 1` in growth, the growth lasts at most
`(1 + kTau εs) Λ_m/Γ_m`, and the whole stage of growth, blend and steer ends before
`t_in + CS / σ_{m-2}`. -/
@[expose] def GrowthHitBox (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  2 ≤ m → BootBJ W S m (S.tA m) → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m (S.tA m) →
    (∀ t ∈ Icc (S.tIn m) (S.tA m), S.psidot t = S.feedback P N1 k (m - 1) t) →
    S.tA m - S.tIn m ≤ (1 + L.kTau * εs) * (SkeletonReadout.Lam P N1 k m / S.Gam P N1 k m) ∧
    (1 + L.kTau * εs) * (SkeletonReadout.Lam P N1 k m / S.Gam P N1 k m) + (S.Gam P N1 k m)⁻¹ +
        (1 + (SkeletonReadout.Lam P N1 k m)⁻¹) * (S.Gam P N1 k m)⁻¹ ≤ W.CS / S.sigma (m - 2) ∧
    S.tB m - S.tIn m ≤ W.CS / S.sigma (m - 2) ∧
    0 < S.Gam P N1 k m ∧ S.tIn m + (S.Gam P N1 k m)⁻¹ ≤ S.tA m

/-- Step G, the tight part: drift, coefficients, rates, tracking, top pair and hit. -/
@[expose]
def GrowthTight (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  GrowthDrift W L P ε εs N1 k S m t' ∧ GrowthCoeffs W L P ε εs N1 k S m t' ∧
    GrowthRates W L P ε εs N1 k S m t' ∧ GrowthTrack W L P ε εs N1 k S m t' ∧
    GrowthTopPair W L P ε εs N1 k S m t' ∧ GrowthHit W L P ε εs N1 k S m

/-- Step G: the exact part, the box form, the hit in box form, the reach and the tight part. -/
@[expose]
def GrowthStep (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  GrowthExact W L P ε εs N1 k S m t' ∧ GrowthBox W L P ε εs N1 k S m t' ∧
    GrowthHitBox W L P ε εs N1 k S m ∧ GrowthReach W L P ε εs N1 k S m ∧
    GrowthTight W L P ε εs N1 k S m t'

/-- Step B, the layer below. For a stage `m ≥ 2` with (H), the bootstrap boxes up to
`t' ∈ [t_a, t₁]` and the layer below within `blendScale` of flat in angle and vorticity during the
blend, the polar angle and vorticity of the layer below stay within `kBlendPrev εs` times `s_m` and
`σ_{m-1}`, and vanish when `m = 2`. -/
@[expose]
def BlendLayerBelow (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ)
    (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    S.tA m ≤ t' → t' ≤ S.tOne m →
    (∀ t ∈ Icc (S.tA m) t',
      |S.phi (m - 1) t| ≤ blendScale W * S.sTilt P N1 k m ∧
        |S.Omega (m - 1) t| ≤ blendScale W * S.sigma (m - 1)) →
    ∀ t ∈ Icc (S.tA m) t',
      |S.phi (m - 1) t| ≤ L.kBlendPrev * εs * S.sTilt P N1 k m ∧
      |S.Omega (m - 1) t| ≤ L.kBlendPrev * εs * S.sigma (m - 1) ∧
      (m = 2 → S.phi (m - 1) t = 0 ∧ S.Omega (m - 1) t = 0)

/-- Step B, the drift. For a stage `m ≥ 2` with (H), the bootstrap boxes up to `t' ∈ [t_a, t₁]` and
the layer below within `blendScale` of flat in angle and vorticity during the blend, `log |ζ_m|` and
the relative tilt move by at most `kBlendDrift εs` and `kBlendDrift εs s_m`, and `φ_m` stays within
a factor `1 ± kBlendDrift εs` of `s_m`. -/
@[expose]
def BlendDrift (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    S.tA m ≤ t' → t' ≤ S.tOne m →
    (∀ t ∈ Icc (S.tA m) t',
      |S.phi (m - 1) t| ≤ blendScale W * S.sTilt P N1 k m ∧
        |S.Omega (m - 1) t| ≤ blendScale W * S.sigma (m - 1)) →
    ∀ t ∈ Icc (S.tA m) t',
      |S.rho m t - S.rho m (S.tA m)| ≤ L.kBlendDrift * εs ∧
      |S.vartheta m t - S.vartheta m (S.tA m)| ≤ L.kBlendDrift * εs * S.sTilt P N1 k m ∧
      (Window.relTol (L.kBlendDrift * εs)).MemScaled (S.sTilt P N1 k m) (S.phi m t)

/-- Step B, the tracking. For a stage `m ≥ 2` with (H), the bootstrap boxes up to `t' ∈ [t_a, t₁]`
and the layer below within `blendScale` of flat in angle and vorticity during the blend, `a, b > 0`
with the logarithmic derivatives bounded by `kLogCoef 𝔰_m`, `√(ab)` within `kGamma εs` of `Γ_m`, the
slope within `kTrack εs` of `√(b/a)`, the top pair negative and bounded by `kTopPair`, and at `t₁`
the log gain of the blend within `kBlendGain εs` of one. -/
@[expose]
def BlendTrack (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    S.tA m ≤ t' → t' ≤ S.tOne m →
    (∀ t ∈ Icc (S.tA m) t',
      |S.phi (m - 1) t| ≤ blendScale W * S.sTilt P N1 k m ∧
        |S.Omega (m - 1) t| ≤ blendScale W * S.sigma (m - 1)) →
    (∀ t ∈ Icc (S.tA m) t',
      0 < S.acoef P N1 k m t ∧ 0 < S.bcoef P N1 m t ∧
      (∃ da db : ℝ,
        HasDerivWithinAt (S.acoef P N1 k m) da (Icc (S.tA m) t') t ∧
        HasDerivWithinAt (S.bcoef P N1 m) db (Icc (S.tA m) t') t ∧
        |da / S.acoef P N1 k m t| ≤ L.kLogCoef * frakS P N1 k S m ∧
        |db / S.bcoef P N1 m t| ≤ L.kLogCoef * frakS P N1 k S m) ∧
      (Window.relTol (L.kGamma * εs)).MemScaled (S.Gam P N1 k m)
        (Real.sqrt (S.acoef P N1 k m t * S.bcoef P N1 m t)) ∧
      (Window.relTol (L.kTrack * εs)).Mem
        (S.slope m t / Real.sqrt (S.bcoef P N1 m t / S.acoef P N1 k m t)) ∧
      S.Theta m t < 0 ∧ S.Omega m t < 0 ∧
      |S.Omega m t| ≤ (1 + L.kTopPair * εs) * N P N1 m * S.Pamp m t / S.sigma (m - 1)) ∧
    (t' = S.tOne m →
      (Window.relTol (L.kBlendGain * εs)).Mem
        (Real.log (S.Pamp m (S.tOne m) / S.Pamp m (S.tA m))))

/-- Step B, the steer data. For a stage with (H), the bootstrap up to `t₁` and the layer below
within `blendScale` of flat during the blend, the data at `t₁` are close to the model: `χ₁` within
`kChi1 εs` of one, `|W| ≤ kW0 εs`, `v` within `kV0 εs` of one, `κ(t₁) > 0` and
`ζ_{m,0}(t₁) = κ(t₁)(1 + e4)` with `|e4| ≤ kE4 εs`. -/
@[expose]
def BlendData (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  2 ≤ m → BootBJ W S m (S.tOne m) → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m (S.tOne m) →
    (∀ t ∈ Icc (S.tA m) (S.tOne m),
      |S.phi (m - 1) t| ≤ blendScale W * S.sTilt P N1 k m ∧
        |S.Omega (m - 1) t| ≤ blendScale W * S.sigma (m - 1)) →
    (Window.relTol (L.kChi1 * εs)).Mem (chiOne S m) ∧
    |Wsh S m (S.tOne m)| ≤ L.kW0 * εs ∧
    (Window.relTol (L.kV0 * εs)).Mem (vsh P N1 S m (S.tOne m)) ∧
    0 < kappa S m (S.tOne m) ∧
    (S.zeta m (S.tOne m)) 0 = kappa S m (S.tOne m) * (1 + e4 S m) ∧
    |e4 S m| ≤ L.kE4 * εs

/-- Step B: the layer below, the drift, the tracking and the steer data. -/
@[expose]
def BlendStep (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  BlendLayerBelow W L P ε εs N1 k S m t' ∧ BlendDrift W L P ε εs N1 k S m t' ∧
    BlendTrack W L P ε εs N1 k S m t' ∧ BlendData W L P ε εs N1 k S m

/-- Step B, the gain. For a stage `m ≥ 2` with (H), the bootstrap boxes up to `t' ∈ [t_a, t₁]` and
the layer below within `blendScale` of flat in angle and vorticity during the blend, at `t₁` the log
gain of the blend is within `kBlendGain εs` of one. -/
@[expose]
def BlendGain (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    S.tA m ≤ t' → t' ≤ S.tOne m →
    (∀ t ∈ Icc (S.tA m) t',
      |S.phi (m - 1) t| ≤ blendScale W * S.sTilt P N1 k m ∧
        |S.Omega (m - 1) t| ≤ blendScale W * S.sigma (m - 1)) →
    (t' = S.tOne m →
      (Window.relTol (L.kBlendGain * εs)).Mem
        (Real.log (S.Pamp m (S.tOne m) / S.Pamp m (S.tA m))))

/-- Step B, the top pair. For a stage `m ≥ 2` with (H), the bootstrap boxes up to `t' ∈ [t_a, t₁]`
and the layer below within `blendScale` of flat in angle and vorticity during the blend, `Θ_m` and
`Ω_m` are negative with `|Ω_m| ≤ (1 + kTopPair εs) N_m P_m / σ_{m-1}`. -/
@[expose]
def BlendTopPair (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    S.tA m ≤ t' → t' ≤ S.tOne m →
    (∀ t ∈ Icc (S.tA m) t',
      |S.phi (m - 1) t| ≤ blendScale W * S.sTilt P N1 k m ∧
        |S.Omega (m - 1) t| ≤ blendScale W * S.sigma (m - 1)) →
    ∀ t ∈ Icc (S.tA m) t',
      S.Theta m t < 0 ∧ S.Omega m t < 0 ∧
      |S.Omega m t| ≤ (1 + L.kTopPair * εs) * N P N1 m * S.Pamp m t / S.sigma (m - 1)

/-- Step B, the tracking in box form. For a stage `m ≥ 2` with (H), the bootstrap boxes up to
`t' ∈ [t_a, t₁]` and the layer below within `blendScale` of flat in angle and vorticity during the
blend, `a, b > 0`, the amplitudes are negative, the gain since `t_a` lies in `[1, e^GallHi]`, and
`Ω` stays within `(1 ± kLogCoef εs)(1 ± kEigen εs)` of the growing mode set at planting. -/
@[expose]
def BlendTrackBox (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    S.tA m ≤ t' → t' ≤ S.tOne m →
    (∀ t ∈ Icc (S.tA m) t',
      |S.phi (m - 1) t| ≤ blendScale W * S.sTilt P N1 k m ∧
        |S.Omega (m - 1) t| ≤ blendScale W * S.sigma (m - 1)) →
    ∀ t ∈ Icc (S.tA m) t',
      0 < S.acoef P N1 k m t ∧ 0 < S.bcoef P N1 m t ∧
      S.Theta m t < 0 ∧ S.Omega m t < 0 ∧
      1 ≤ S.Pamp m t / S.Pamp m (S.tA m) ∧
      S.Pamp m t / S.Pamp m (S.tA m) ≤ Real.exp W.GallHi ∧
      (1 - L.kLogCoef * εs) * (1 - L.kEigen * εs) ≤
        S.Omega m t /
          (Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m)) *
            min (S.Theta m t) (-|S.Theta m (S.tIn m)| / 2)) ∧
      S.Omega m t /
          (Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m)) *
            min (S.Theta m t) (-|S.Theta m (S.tIn m)| / 2)) ≤
        (1 + L.kLogCoef * εs) * (1 + L.kEigen * εs) ∧
      |S.Omega m t| ≤
        (1 + L.kLogCoef * εs) * (1 + L.kEigen * εs) *
          Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m)) * S.Pamp m t

/-- Step B in box form: the layer below, the drift, the tracking in box form and the steer data. -/
@[expose]
def BlendBox (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  BlendLayerBelow W L P ε εs N1 k S m t' ∧ BlendDrift W L P ε εs N1 k S m t' ∧
    BlendTrackBox W L P ε εs N1 k S m t' ∧ BlendData W L P ε εs N1 k S m

/-- Step S, the steer prescription. For a stage with (H) and the bootstrap up to `t' ∈ [t₁, t_b]`, a
kick `λ ∈ [0, λmax]`, `ψ̇` equal to the steer control and the steer bootstrap, the horizontal
component `ζ_{m,0}` follows `ZsteerAt`, `sin φ_m = ZsteerAt/χ`, `sin ϑ_m = κ/χ`, `b = N_m ZsteerAt`,
the prescription is `κ(t₁)(1 + e4)(1 - η(τ))` in the first unit of clock and `-λ χ₁ η₂(Λ(τ - 1))`
during the kick, of size at most `cLam H2 Λ sin s_m χ₁`. -/
@[expose]
def SteerPrescription (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ)
    (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (lam t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    S.tOne m ≤ t' → t' ≤ S.tB m → lam ∈ Icc 0 (S.lamMax P N1 k m) →
    (∀ t ∈ Icc (S.tOne m) t',
      S.psidot t = S.feedback P N1 k m t - S.ZdotAt P N1 k m lam t / (S.zeta m t) 1) →
    bootBS P S m t' →
    ∀ t ∈ Icc (S.tOne m) t',
      (S.zeta m t) 0 = S.ZsteerAt P N1 k m lam t ∧
      Real.sin (S.phi m t) = S.ZsteerAt P N1 k m lam t / chi S m t ∧
      Real.sin (S.vartheta m t) = kappa S m t / chi S m t ∧
      S.bcoef P N1 m t = N P N1 m * S.ZsteerAt P N1 k m lam t ∧
      (tau P N1 k S m t ≤ 1 →
        S.ZsteerAt P N1 k m lam t =
          kappa S m (S.tOne m) * (1 + e4 S m) * (1 - P.eta (tau P N1 k S m t))) ∧
      (1 ≤ tau P N1 k S m t →
        S.ZsteerAt P N1 k m lam t =
          -(lam * chiOne S m * P.eta2 (SkeletonReadout.Lam P N1 k m * (tau P N1 k S m t - 1))) ∧
        |S.ZsteerAt P N1 k m lam t| ≤
          P.cLam * P.H2 * SkeletonReadout.Lam P N1 k m * sinTilt P N1 k S m * chiOne S m)

/-- `X` holds along the family of readouts of every stage `m ≥ 2`, for every `lam ∈ [0, lamMax]`
and every time `t'`, under the standing hypotheses, the model links and the stage hypotheses. -/
@[expose]
def ClosedOnFamily (X : StageWindows → StageLetters → DesignParams → ℝ → ℝ → ℝ → (ℕ → ℕ) →
    SkeletonReadout → ℕ → ℝ → Prop) : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦ ModelLinks W L P εs →
    ForallStage W L P ε εs N1 k NoDefaultRuns fun m ↦
      ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) → ∀ t' : ℝ,
        X W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t'

/-- Step G along every member of the kick family, under the standing hypotheses and model links. -/
@[expose] def GrowthStepStatement : Prop := ClosedOnFamily GrowthStep

/-- The exact part of Step G along every member of the kick family. -/
@[expose] def GrowthExactStatement : Prop := ClosedOnFamily GrowthExact

/-- The reach of Step G along every member of the kick family. -/
@[expose] def GrowthReachStatement : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦ ModelLinks W L P εs →
    ForallStage W L P ε εs N1 k NoDefaultRuns fun m ↦
      ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) →
        GrowthReach W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m

/-- The tight part of Step G along every member of the kick family. -/
@[expose] def GrowthTightStatement : Prop := ClosedOnFamily GrowthTight

/-- The top pair of Step G along every member of the kick family. -/
@[expose] def GrowthTopPairStatement : Prop := ClosedOnFamily GrowthTopPair

/-- Step G in box form along every member of the kick family. -/
@[expose] def GrowthBoxStatement : Prop := ClosedOnFamily GrowthBox

/-- The hit of Step G in box form along every member of the kick family. -/
@[expose] def GrowthHitBoxStatement : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦ ModelLinks W L P εs →
    ForallStage W L P ε εs N1 k NoDefaultRuns fun m ↦
      ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) →
        GrowthHitBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m

/-- Step B along every member of the kick family, under the standing hypotheses and model links. -/
@[expose] def BlendStepStatement : Prop := ClosedOnFamily BlendStep

/-- Step B in box form along every member of the kick family. -/
@[expose] def BlendBoxStatement : Prop := ClosedOnFamily BlendBox

/-- The gain of Step B along every member of the kick family. -/
@[expose] def BlendGainStatement : Prop := ClosedOnFamily BlendGain

/-- The top pair of Step B along every member of the kick family. -/
@[expose] def BlendTopPairStatement : Prop := ClosedOnFamily BlendTopPair

/-- Step S along every member of the kick family, under the standing hypotheses and model links. -/
@[expose] def SteerPrescriptionStatement : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦ ModelLinks W L P εs →
    ForallStage W L P ε εs N1 k NoDefaultRuns fun m ↦
      ∀ lam t' : ℝ, SteerPrescription W L P ε εs N1 k
          (Protocol.familyReadout W P N1 k m lam) m lam t'

end StageAnalysis

end AffineCore
