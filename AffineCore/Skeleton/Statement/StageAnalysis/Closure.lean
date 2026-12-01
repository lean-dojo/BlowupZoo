/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Comparison
public import AffineCore.Skeleton.Statement.StageAnalysis.Stage1Landing
public import AffineCore.Skeleton.Statement.StageAnalysis.Reduction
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
# The closure of a later stage

We state what the analysis of a later stage `m ≥ 2` concludes, for the protocol of record and its
kick family. `closure` is the bootstrap closed on the whole stage for every kick, `Root` the landing
root and the signs of the landing function, `LandingValues` the values at the landing, `SteerMasses`
the coefficient masses of the steer, `Witness` the core vorticity at the landing and `ClockStep` the
new gradient scale `σ_m`. The parts `HoldAfterLanding` to `HoldFrames` of Step H carry (H) from
stage `m` to stage `m + 1`: the hold after the landing, the drift of the older layers, the layer
below, the timeline, the angles, the lengths and amplitudes, the tails and the frames. The closed
forms `ClosureClosed` to `ClockStepClosed`, and `HoldAfterLandingStatement` to `HoldFramesStatement`
for Step H, state each conclusion under the hypotheses that its proof uses, packaged by
`WithStageIndex`, `WithFamilyFacts`, `WithStepBGain`, `WithLanding`, `ClosedForHold` and
`ClosedForStepHFrame`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace StageAnalysis

/-- The closure of stage `m`. For every kick `λ ∈ [0, λmax]` the readout of the family member
satisfies the bootstrap boxes up to `t_b`, the layer below stays within `kBlendPrev εs` of flat in
the blend, and during the steer the newest covector length, its ratio to the length at `t₁`, the
polar angles, the relative tilt, the sign and gain of the amplitude, the vorticity of the layer
below and that of the newest layer stay in their recovered bands. -/
@[expose] def Closure (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) : Prop :=
  let S : SkeletonReadout := Protocol.readout W P N1 k
  ∀ lam ∈ Icc 0 (S.lamMax P N1 k m),
    let R : SkeletonReadout := Protocol.familyReadout W P N1 k m lam
    BootB W P ε N1 k R m (S.tB m) ∧
    (∀ t ∈ Icc (S.tA m) (S.tOne m),
      |R.phi (m - 1) t| ≤ L.kBlendPrev * εs * S.sTilt P N1 k m ∧
        |R.Omega (m - 1) t| ≤ L.kBlendPrev * εs * S.sigma (m - 1) ∧
        (m = 2 → R.phi (m - 1) t = 0 ∧ R.Omega (m - 1) t = 0)) ∧
    ∀ t ∈ Icc (S.tOne m) (S.tB m),
      (1 - L.kZetaLen * εs ≤ ‖R.zeta m t‖ ∧ ‖R.zeta m t‖ ≤ 3 / 2 + L.kZetaLen * εs) ∧
      ((1 - L.kChi * εs) * ‖R.zeta m (S.tOne m)‖ ≤ ‖R.zeta m t‖ ∧
        ‖R.zeta m t‖ ≤ (3 / 2 + L.kChi * εs) * ‖R.zeta m (S.tOne m)‖) ∧
      |R.phi m t| ≤ P.cLam * P.H2 * (1 + L.kPhiSteer * εs) * S.varpi P N1 k m ∧
      |R.phi (m - 1) t| ≤
        (P.cLam * P.H2 * (1 + L.kPhiSteer * εs) + 1 + L.kPhiSteer * εs) * S.varpi P N1 k m ∧
      (0 < R.vartheta m t ∧ (2 / 3 - L.kVarthetaFloor * εs) * S.sTilt P N1 k m ≤ R.vartheta m t ∧
        R.vartheta m t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k m) ∧
      R.Theta m t < 0 ∧ 0 < R.Pamp m t ∧ 0 < R.Pamp m (S.tA m) ∧
      (1 - L.kGainAll * εs ≤ Real.log (R.Pamp m t / R.Pamp m (S.tA m)) ∧
        Real.log (R.Pamp m t / R.Pamp m (S.tA m)) ≤ 1 + W.vbar + L.kGainAll * εs) ∧
      (-(L.kOmegaPrev * εs) * S.sigma (m - 1) ≤ R.Omega (m - 1) t ∧
        R.Omega (m - 1) t ≤ (1 + P.cLam + L.kOmegaPrev * εs) * S.sigma (m - 1)) ∧
      |R.Omega m t| * S.sigma (m - 1) ≤ W.cv * (1 + L.kVsteer * εs) * N P N1 m * R.Pamp m t

/-- The family member with the chosen kick `λ_m` agrees with the protocol readout on stage `m`: same
angle, rate, flow maps, covectors, polar angles and amplitudes for every layer up to `m`. -/
@[expose]
def FamilyAtLam (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) : Prop :=
  let S : SkeletonReadout := Protocol.readout W P N1 k
  let R : SkeletonReadout := Protocol.familyReadout W P N1 k m (S.lam m)
  (∀ t ∈ Ico (S.tIn m) (S.tB m), R.psidot t = S.psidot t) ∧
  ∀ t ∈ Icc (S.tIn m) (S.tB m),
    R.psi t = S.psi t ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ m →
        R.M j t = S.M j t ∧ R.Minv j t = S.Minv j t ∧ R.zeta j t = S.zeta j t ∧
          R.phi j t = S.phi j t ∧ R.Theta j t = S.Theta j t ∧ R.Omega j t = S.Omega j t

/-- The landing root of stage `m`. All family members agree up to one clock unit into the steer, the
landed vorticity `Ω_m(t_b)` is continuous in `λ`, `Θ_m(t_b) < 0`, the landing function is negative
at `λ = 0` and positive at `λmax`, the chosen kick `λ_m` is its least zero, `λ_m` lies in
`[(1/2 - kMu εs) L_m sin s_m, v̄ L_m sin s_m]`, and the family member at `λ_m` is the protocol
readout. -/
@[expose] def Root (W : StageWindows) (L : StageLetters) (P : DesignParams) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) : Prop :=
  let S : SkeletonReadout := Protocol.readout W P N1 k
  let lamMax : ℝ := S.lamMax P N1 k m
  let R : ℝ → SkeletonReadout := fun lam ↦ Protocol.familyReadout W P N1 k m lam
  (∀ lam ∈ Icc 0 lamMax, ∀ lam' ∈ Icc 0 lamMax,
      ∀ t ∈ Icc (S.tIn m) (S.tOne m + (S.Gam P N1 k m)⁻¹),
        (R lam).psi t = (R lam').psi t ∧ (R lam).psidot t = (R lam').psidot t ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ m →
            (R lam).M j t = (R lam').M j t ∧ (R lam).zeta j t = (R lam').zeta j t ∧
              (R lam).phi j t = (R lam').phi j t ∧ (R lam).Theta j t = (R lam').Theta j t ∧
              (R lam).Omega j t = (R lam').Omega j t) ∧
  ContinuousOn (fun lam ↦ (R lam).Omega m (S.tB m)) (Icc 0 lamMax) ∧
  (∀ lam ∈ Icc 0 lamMax, (R lam).Theta m (S.tB m) < 0) ∧
  ((R 0).Omega m (S.tB m) < 0 ∧ 0 < (R lamMax).Omega m (S.tB m)) ∧
  (S.lam m ∈ Icc 0 lamMax ∧ (R (S.lam m)).Omega m (S.tB m) = 0 ∧
    ∀ lam ∈ Ico 0 (S.lam m), (R lam).Omega m (S.tB m) < 0) ∧
  ((1 / 2 - L.kMu * εs) * (SkeletonReadout.L P N1 k m * Real.sin (S.sTilt P N1 k m)) ≤
      S.lam m ∧
    S.lam m ≤ W.vbar * (SkeletonReadout.L P N1 k m * Real.sin (S.sTilt P N1 k m))) ∧
  FamilyAtLam W P N1 k m

/-- The landing values of stage `m`. The newest layer lands flat with no vorticity, the vorticity of
the layer below at the landing lies in
`[(1/3 - kOmegaLand εs) σ_{m-1}, (1 + v̄ + kOmegaLand εs) σ_{m-1}]`, `log |ζ_m|` lies in the landing
band, the relative tilt and the polar angle of the layer below are bounded at the landing and along
the stage, the log gain `log(Θ_m(t_b)/Θ_m(t_a))` lies in `[1 + I0 - kGain εs, 1 + v̄ + kGain εs]`,
and `-Θ_m(t_b)` lies between the exponentials of these two edges times `N_m^{-7/8}`. -/
@[expose]
def LandingValues (W : StageWindows) (L : StageLetters) (P : DesignParams) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  let σ : ℝ := S.sigma (m - 1)
  let s : ℝ := S.sTilt P N1 k m
  (S.Omega m (S.tB m) = 0 ∧ (S.zeta m (S.tB m)) 0 = 0 ∧ S.phi m (S.tB m) = 0) ∧
  ((1 / 3 - L.kOmegaLand * εs) * σ ≤ S.Omega (m - 1) (S.tB m) ∧
    S.Omega (m - 1) (S.tB m) ≤ (1 + W.vbar + L.kOmegaLand * εs) * σ ∧
    ∀ t ∈ S.Wwin m, S.Omega (m - 1) t ≤ (1 + W.vbar + L.kOmegaLand * εs) * σ) ∧
  (-(L.kRhoLand * εs) ≤ S.rho m (S.tB m) ∧ S.rho m (S.tB m) ≤ Real.log (3 / 2) + L.kRhoLand * εs) ∧
  ((2 / 3 - L.kVarthetaLand * εs) * s ≤ S.vartheta m (S.tB m) ∧
    |S.phi (m - 1) (S.tB m)| ≤ 3 * W.Cvth * s ∧
    ∀ t ∈ S.Wwin m, 0 < S.vartheta m t ∧ S.vartheta m t ≤ (1 + L.kVarthetaHi * εs) * s ∧
      1 - L.kZeta2 * εs ≤ (S.zeta m t) 1) ∧
  (0 < S.Pamp m (S.tA m) ∧ 0 < S.Pamp m (S.tB m) ∧
    1 + I0 - L.kGain * εs ≤ Real.log (S.Pamp m (S.tB m) / S.Pamp m (S.tA m)) ∧
    Real.log (S.Pamp m (S.tB m) / S.Pamp m (S.tA m)) ≤ 1 + W.vbar + L.kGain * εs ∧
    Real.exp (1 + I0 - L.kGain * εs) * N P N1 m ^ (-(7 : ℝ) / 8) ≤ S.Pamp m (S.tB m) ∧
    S.Pamp m (S.tB m) ≤ Real.exp (1 + W.vbar + L.kGain * εs) * N P N1 m ^ (-(7 : ℝ) / 8))

/-- The steer masses of stage `m` for every kick: `∫ |â|` over blend and steer is at most
`2 + kSteerMass εs`, `∫ |b̂|` at most `2 + cLam (1 + kSteerMass εs)`, and the vorticity of the layer
below times `sin s_m` integrates over the steer to at most `1/2 + kDsym εs`. -/
@[expose]
def SteerMasses (W : StageWindows) (L : StageLetters) (P : DesignParams) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) : Prop :=
  let S : SkeletonReadout := Protocol.readout W P N1 k
  ∀ lam ∈ Icc 0 (S.lamMax P N1 k m),
    let R : SkeletonReadout := Protocol.familyReadout W P N1 k m lam
    IntervalIntegrable (fun t ↦ |R.ahat P N1 k m t|) volume (S.tA m) (S.tB m) ∧
      IntervalIntegrable (fun t ↦ |R.bhat m t|) volume (S.tA m) (S.tB m) ∧
      IntervalIntegrable (fun t ↦ |R.Omega (m - 1) t|) volume (S.tOne m) (S.tB m) ∧
      (∫ t in (S.tA m)..(S.tB m), |R.ahat P N1 k m t|) ≤ 2 + L.kSteerMass * εs ∧
      (∫ t in (S.tA m)..(S.tB m), |R.bhat m t|) ≤ 2 + P.cLam * (1 + L.kSteerMass * εs) ∧
      (∫ t in (S.tOne m)..(S.tB m), |R.Omega (m - 1) t|) * Real.sin (S.sTilt P N1 k m) ≤
        1 / 2 + L.kDsym * εs

/-- The core vorticity at the landing of stage `m`. The feedback of layer `m` equals `-Σ_m` and lies
in `[-kWitness εs σ_{m-1}, 0]`, `0 ≤ Σ_m ≤ kSigmaSum Σ_{1 ≤ i < m} σ_i s_{i+1}²`, twice the
feedback plus the ramp-weighted vorticities is at least `(1/3 - kWitness εs) σ_{m-1}`, and the
older vorticities sum to at most `(1 + 2ε)(1 + v̄ + ε + kOmegaLand εs) σ_{m-2}`, all at `t_b`. -/
@[expose] def Witness (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  let σ : ℝ := S.sigma (m - 1)
  let tb : ℝ := S.tB m
  (S.feedback P N1 k m tb = -S.SigmaK P N1 k m tb ∧
    -(L.kWitness * εs * σ) ≤ S.feedback P N1 k m tb ∧ S.feedback P N1 k m tb ≤ 0 ∧
    0 ≤ S.SigmaK P N1 k m tb ∧
    S.SigmaK P N1 k m tb ≤
      L.kSigmaSum * ∑ i ∈ Finset.Ico 1 m, S.sigma i * S.sTilt P N1 k (i + 1) ^ 2) ∧
  (1 / 3 - L.kWitness * εs) * σ ≤
      2 * S.feedback P N1 k m tb + ∑ j ∈ Finset.Icc 1 m, S.ramp P N1 k j tb * S.Omega j tb ∧
  ∑ j ∈ Finset.Icc 1 (m - 2), |S.Omega j tb| ≤
    (1 + 2 * ε) * (1 + W.vbar + ε + L.kOmegaLand * εs) * S.sigma (m - 2)

/-- The clock step of stage `m`. At the landing the tilts are ordered and the tilt from the base is
at most `(1 + kTheta0 εs) s*`, the layer gradient `A_m` lies in its band around `N_m^β`, the older
gradients sum to at most `kOldAmp εs A_m`, the new scale `σ_m² = |G_below|` is positive and within
`kClock εs` above `A_m`, and the scales separate, `σ_{m-1} ≤ εs σ_m`, `σ_{m-1} ≤ ε σ_m` and
`σ_{m-1}³ ≤ σ_m`. -/
@[expose]
def ClockStep (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  let tb : ℝ := S.tB m
  let A : ℝ := S.Aamp P N1 m tb
  (∀ i j : ℕ, i ≤ j → j ≤ m → 0 ≤ S.thetaPair i j tb ∧ S.thetaPair i j tb ≤ S.thetaPair 0 m tb) ∧
  S.thetaPair 0 m tb ≤ (1 + L.kTheta0 * εs) * P.sStar ∧
  ((1 - L.kAmpLand * εs) * Real.exp (1 + I0) * N P N1 m ^ beta ≤ A ∧
    A ≤ (3 / 2 + L.kAmpLand * εs) * Real.exp (1 + W.vbar + L.kAmpLand * εs) * N P N1 m ^ beta) ∧
  ∑ i ∈ Finset.range m, S.Aamp P N1 i tb ≤ L.kOldAmp * εs * A ∧
  (S.sigma m ^ 2 = ‖S.Gbelow P N1 k (m + 1) tb‖ ∧ 0 < S.sigma m ∧
    A ≤ S.sigma m ^ 2 ∧ S.sigma m ^ 2 ≤ (1 + L.kClock * εs) * A ∧
    1 - L.kClock * εs ≤ A / S.sigma m ^ 2 ∧ A / S.sigma m ^ 2 ≤ 1) ∧
  (S.sigma (m - 1) ≤ εs * S.sigma m ∧ S.sigma (m - 1) ≤ ε * S.sigma m ∧
    S.sigma (m - 1) ^ 3 ≤ S.sigma m)

/-- Step H (i), the hold after the landing. On `[t_b(m), t_a(m + 1)]` the angle rate is the feedback
of layer `m`, the layer stays flat with no vorticity and a constant amplitude, and `∫ |â_m|` over
the hold is at most `(1 + kHoldMass εs) sin s_m`. -/
@[expose] def HoldAfterLanding (L : StageLetters) (P : DesignParams) (εs : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) : Prop :=
  (∀ t ∈ Icc (S.tB m) (S.tA (m + 1)),
    S.psidot t = S.feedback P N1 k m t ∧ (S.zeta m t) 0 = 0 ∧ S.phi m t = 0 ∧ S.Omega m t = 0 ∧
      S.Pamp m t = S.Pamp m (S.tB m) ∧ S.bhat m t = 0) ∧
  IntervalIntegrable (fun t ↦ |S.ahat P N1 k m t|) volume (S.tB m) (S.tA (m + 1)) ∧
  (∫ t in (S.tB m)..(S.tA (m + 1)), |S.ahat P N1 k m t|) ≤
    (1 + L.kHoldMass * εs) * Real.sin (S.sTilt P N1 k m)

/-- Step H (ii), the older layers during stage `m`. Their polar angles stay negative and below
`3 Cϑ s_{j+1}`, their vorticities increase by at most the rate and size bounds of the letters and by
`ε σ_j`, `log |ζ_j|`, the log amplitudes and the gradient ratios drift at most at the letter rates
and by `ε`, and the relative tilts stay below `(1 + kVarthetaHi εs) s_j`, decrease and do so at most
exponentially, with the first layer kept at `s*` from the base. -/
@[expose] def HoldOlderLayers (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ)
    (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → j ≤ m - 2 →
    (∀ t ∈ S.Wwin m, S.phi j t < 0 ∧ |S.phi j t| ≤ 3 * W.Cvth * S.sTilt P N1 k (j + 1)) ∧
    MonotoneOn (S.Omega j) (S.Wwin m) ∧
    ∀ t ∈ S.Wwin m,
      S.Omega j t - S.Omega j (S.tB (j + 1)) ≤
          L.kOmRate * S.sigma j ^ 2 * S.sTilt P N1 k (j + 1) * (t - S.tB (j + 1)) ∧
      S.Omega j t - S.Omega j (S.tB (j + 1)) ≤ L.kOmegaIncr * S.sTilt P N1 k (j + 1) * S.sigma j ∧
      S.Omega j t - S.Omega j (S.tB (j + 1)) ≤ ε * S.sigma j) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 →
    MonotoneOn (S.rho j) (S.Wwin m) ∧
    ∀ t ∈ S.Wwin m,
      S.rho j t - S.rho j (S.tB j) ≤
          L.kRhoRate * S.sTilt P N1 k j * S.sigma (j - 1) * (t - S.tB j) ∧
      S.rho j t - S.rho j (S.tB j) ≤ L.kRhoIncr * S.sTilt P N1 k j ∧
      S.rho j t - S.rho j (S.tB j) ≤ ε ∧
      0 < S.Pamp j t ∧ 0 < S.Pamp j (S.tB j) ∧
      |Real.log (S.Pamp j t / S.Pamp j (S.tB j))| ≤
          L.kLogPRate * (S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j / S.sigma j) * (t - S.tB j) ∧
      |Real.log (S.Pamp j t / S.Pamp j (S.tB j))| ≤ L.kLogPHold * εs * S.sTilt P N1 k j ∧
      |Real.log (S.Pamp j t / S.Pamp j (S.tB j))| ≤ ε ∧
      |S.Aamp P N1 j t / S.sigma j ^ 2 - S.Aamp P N1 j (S.tB j) / S.sigma j ^ 2| ≤
          (if j = 1 then L.kARate * S.sTilt P N1 k 1 * S.sigma 0 ^ 2 / S.sigma 1
            else L.kARate * S.sTilt P N1 k j * S.sigma (j - 1)) * (t - S.tB j) ∧
      (j ≤ m - 2 →
        1 - L.kAmpHold * εs ≤ S.Aamp P N1 j t / S.sigma j ^ 2 ∧
          S.Aamp P N1 j t / S.sigma j ^ 2 ≤ 1 + L.kAmpHold * εs)) ∧
  (∀ j : ℕ, 2 ≤ j → j ≤ m - 1 →
    (∀ t ∈ S.Wwin m, S.vartheta j t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k j) ∧
    AntitoneOn (S.vartheta j) (S.Wwin m) ∧
    ∀ t t' : ℝ, S.tIn m ≤ t → t ≤ t' → t' ≤ S.tB m →
      S.vartheta j t ≤ S.vartheta j t' * Real.exp
        ((L.kVarthetaRate * S.sigma (j - 1) * S.sTilt P N1 k j +
            (if 3 ≤ j then L.kVarthetaRate * S.sTilt P N1 k (j - 1) * S.sigma (j - 2) else 0)) *
          (t' - t))) ∧
  (∀ t ∈ S.Wwin m, S.vartheta m t ≤ (1 + L.kVarthetaHi * εs) * S.sTilt P N1 k m) ∧
  (∀ t ∈ S.Wwin m, S.vartheta 1 t = P.sStar)

/-- Step H (iii), the layer below during stage `m`. Its vorticity at the landing lies in the landing
band, it stays flat in growth, its vorticity increases after the first clock unit of the steer, is
at least `-(kBlendPrev + kOmegaPrev) εs σ_{m-1}` before and at most `2 CWall σ_{m-1}` throughout. -/
@[expose] def HoldLayerBelow (W : StageWindows) (L : StageLetters) (P : DesignParams) (εs : ℝ)
    (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  ((1 / 3 - L.kOmegaLand * εs) * S.sigma (m - 1) ≤ S.Omega (m - 1) (S.tB m) ∧
    S.Omega (m - 1) (S.tB m) ≤ (1 + W.vbar + L.kOmegaLand * εs) * S.sigma (m - 1)) ∧
  (∀ t ∈ S.Gwin m, S.Omega (m - 1) t = 0 ∧ S.phi (m - 1) t = 0 ∧ (S.zeta (m - 1) t) 0 = 0) ∧
  MonotoneOn (S.Omega (m - 1)) (Icc (S.tOne m + (S.Gam P N1 k m)⁻¹) (S.tB m)) ∧
  (∀ t ∈ Icc (S.tIn m) (S.tOne m + (S.Gam P N1 k m)⁻¹),
    -((L.kBlendPrev + L.kOmegaPrev) * εs) * S.sigma (m - 1) ≤ S.Omega (m - 1) t) ∧
  (∀ t ∈ S.Wwin m, |S.Omega (m - 1) t| ≤ 2 * W.CWall * S.sigma (m - 1))

/-- Step H (iv), the timeline of stage `m`: the times are ordered with `t_b(m) = t_in(m + 1)`,
`Γ_m > 0`, the growth lasts at least the ramp time, and the stage lasts at most
`(1 + kStageLen εs)(1 + 2/L + 1/L²)/σ_{m-2}` and at most `CS / σ_{m-2}`. -/
@[expose] def HoldTimeline (W : StageWindows) (L : StageLetters) (P : DesignParams) (εs : ℝ)
    (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧ S.tB m = S.tIn (m + 1) ∧
  0 < S.Gam P N1 k m ∧ S.tIn m + (S.Gam P N1 k m)⁻¹ ≤ S.tA m ∧
  S.tB m - S.tIn m ≤
    (1 + L.kStageLen * εs) *
        (1 + 2 / SkeletonReadout.L P N1 k m + (SkeletonReadout.L P N1 k m ^ 2)⁻¹) /
      S.sigma (m - 2) ∧
  S.tB m - S.tIn m ≤ W.CS / S.sigma (m - 2)

/-- The ceiling `|ψ̇| ≤ Cψ` on stage `m`. -/
@[expose] def PsidotCeiling (P : DesignParams) (S : SkeletonReadout) (m : ℕ) : Prop :=
  ∀ t ∈ Ico (S.tIn m) (S.tB m), |S.psidot t| ≤ P.Cpsi

/-- Step H (v), the angles on stage `m`. Tilts between layers lie in
`[(2/3 - kVarthetaFloor εs) s_{i+1}, (1 + kVarthetaHi εs)(1 + ε) s_{i+1}]`, the tilt from the base
in `[s*, (1 + kTheta0 εs) s*]`, `ψ` within a factor `1 ± kPsi εs` of `s*` and equal to `s*` in the
growth and blend of stage two, and `|ψ̇| ≤ Cψ`. -/
@[expose] def HoldAngles (L : StageLetters) (P : DesignParams) (ε εs : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) : Prop :=
  (∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m → ∀ t ∈ S.Wwin m,
    (2 / 3 - L.kVarthetaFloor * εs) * S.sTilt P N1 k (i + 1) ≤ S.thetaPair i j t ∧
      S.thetaPair i j t ≤ (1 + L.kVarthetaHi * εs) * (1 + ε) * S.sTilt P N1 k (i + 1)) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ t ∈ S.Wwin m,
    P.sStar ≤ S.thetaPair 0 j t ∧ S.thetaPair 0 j t ≤ (1 + L.kTheta0 * εs) * P.sStar) ∧
  (∀ t ∈ S.Wwin m,
    (1 - L.kPsi * εs) * P.sStar ≤ S.psi t ∧ S.psi t ≤ (1 + L.kPsi * εs) * P.sStar) ∧
  (m = 2 → ∀ t ∈ Icc (S.tIn 2) (S.tOne 2), S.psi t = P.sStar) ∧
  (∀ t ∈ Ico (S.tIn m) (S.tB m), |S.psidot t| ≤ P.Cpsi)

/-- Step H (vi), lengths and amplitudes on stage `m`. The first covector keeps length one, every
covector up to `m` has length in `[1 - kZetaLen εs, 3/2 + kZetaLen εs]` and vertical component and
`cos φ` above `1 - kZeta2 εs`, every amplitude is negative of size at most
`e^{1 + v̄ + ε + (kGain + kGainAll + kBlendGain) εs} N_j^{-7/8}` and after its hit at least
`N_j^{-7/8}` with gradient at least `(1 - kZetaLen εs) N_j^β`, and the growth coefficients are
positive and at most `(1 + kCalGsharp εs) σ_{q-1} Γ_q`. -/
@[expose] def HoldLengths (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ)
    (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  (∀ t ∈ S.Wwin m, ‖S.zeta 1 t‖ = 1) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ t ∈ S.Wwin m,
    (1 - L.kZetaLen * εs ≤ ‖S.zeta j t‖ ∧ ‖S.zeta j t‖ ≤ 3 / 2 + L.kZetaLen * εs) ∧
    (1 - L.kZeta2 * εs ≤ (S.zeta j t) 1 ∧ 1 - L.kZeta2 * εs ≤ Real.cos (S.phi j t)) ∧
    S.Theta j t < 0 ∧
    S.Pamp j t ≤
      Real.exp (1 + W.vbar + ε + (L.kGain + L.kGainAll + L.kBlendGain) * εs) *
        N P N1 j ^ (-(7 : ℝ) / 8) ∧
    (S.tA j ≤ t →
      N P N1 j ^ (-(7 : ℝ) / 8) ≤ S.Pamp j t ∧
        (1 - L.kZetaLen * εs) * N P N1 j ^ beta ≤ S.Aamp P N1 j t)) ∧
  (∀ q : ℕ, 1 ≤ q → q ≤ m → ∀ t ∈ S.Wwin m,
      0 < S.calG P N1 k q t ∧
      S.calG P N1 k q t ≤ (1 + L.kCalGsharp * εs) * (S.sigma (q - 1) * S.Gam P N1 k q) ∧
      (q = 1 → S.calG P N1 k 1 t = S.sigma 0 * S.Gam P N1 k 1))

/-- Step H (vii), the tails. The coefficient masses `∫ |â_j| + |b̂_j|` of the older layers from
`t_a(j + 1)` to `t_b(m)` are bounded by `kTail` times their tilts, the log gains and the inverse
scales of the stages in between. -/
@[expose] def HoldTails (L : StageLetters) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
    IntervalIntegrable (fun t ↦ |S.ahat P N1 k j t| + |S.bhat j t|) volume (S.tA (j + 1))
      (S.tB m) ∧
    (j + 1 = m →
      (∫ t in (S.tA m)..(S.tB m), (|S.ahat P N1 k j t| + |S.bhat j t|)) ≤
        L.kTail * (S.sTilt P N1 k j / SkeletonReadout.L P N1 k m + S.sTilt P N1 k (j + 1))) ∧
    (j + 2 ≤ m →
      (∫ t in (S.tIn m)..(S.tB m), (|S.ahat P N1 k j t| + |S.bhat j t|)) * S.sigma (m - 2) ≤
        L.kTail * (S.sTilt P N1 k j + S.sTilt P N1 k (j + 1)) * S.sigma (j - 1)) ∧
    (∫ t in (S.tA (j + 1))..(S.tB m), (|S.ahat P N1 k j t| + |S.bhat j t|)) ≤
      L.kTail * (S.sTilt P N1 k j / SkeletonReadout.L P N1 k (j + 1) + S.sTilt P N1 k (j + 1)) +
        L.kTail * (S.sTilt P N1 k j + S.sTilt P N1 k (j + 1)) * S.sigma (j - 1) *
          ∑ n ∈ Finset.Ico (j + 2) (m + 1), (S.sigma (n - 2))⁻¹

/-- Step H (viii), the mass part. The symmetric part of the strain below layer `j` is at most half
the sum of the ramped `|Ω_i|` of the layers `1 ≤ i < j`, and `|Ω_{m-1}|` times `sin s_m`
integrates to at most `1/2 + kDsym εs` over the steer and `kDsym εs` over growth and blend. -/
@[expose] def HoldStrainMass (L : StageLetters) (P : DesignParams) (εs : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) : Prop :=
  (∀ j : ℕ, j ≤ m → ∀ t ∈ S.Wwin m,
    ‖(2 : ℝ)⁻¹ • (S.Dbelow P N1 k j t + Mat2.transpose (S.Dbelow P N1 k j t))‖ ≤
      (1 / 2) * ∑ i ∈ Finset.Ico 1 j, S.ramp P N1 k i t * |S.Omega i t|) ∧
  IntervalIntegrable (fun t ↦ |S.Omega (m - 1) t|) volume (S.tIn m) (S.tB m) ∧
  (∫ t in (S.tOne m)..(S.tB m), |S.Omega (m - 1) t|) * Real.sin (S.sTilt P N1 k m) ≤
    1 / 2 + L.kDsym * εs ∧
  (∫ t in (S.tIn m)..(S.tOne m), |S.Omega (m - 1) t|) * Real.sin (S.sTilt P N1 k m) ≤ L.kDsym * εs

/-- Step H (viii), the frame part. Every flow map up to `m` has determinant one, inverse `Minv` of
the same norm and norm at most `1` or `CK / s_j`, and the integral of the symmetric strain below
layer `j` times `sin s_j` is at most `1/4 + kDsym εs + kD (1 + v̄ + ε + kOmegaLand εs) CT sin s_j`.
-/
@[expose]
def HoldFlowMaps (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ t ∈ S.Wwin m,
    Mat2.det (S.M j t) = 1 ∧
      (S.M j t).comp (S.Minv j t) = ContinuousLinearMap.id ℝ R2 ∧
      (S.Minv j t).comp (S.M j t) = ContinuousLinearMap.id ℝ R2 ∧
      ‖S.M j t‖ = ‖S.Minv j t‖ ∧ (j = 1 → ‖S.M j t‖ = 1) ∧
      ‖S.M j t‖ ≤ (if j ≤ 1 then 1 else W.CK / S.sTilt P N1 k j) ∧
      ‖S.Minv j t‖ ≤ (if j ≤ 1 then 1 else W.CK / S.sTilt P N1 k j)) ∧
  (∀ j : ℕ, 2 ≤ j → j ≤ m →
    IntervalIntegrable
        (fun u ↦ ‖(2 : ℝ)⁻¹ • (S.Dbelow P N1 k j u + Mat2.transpose (S.Dbelow P N1 k j u))‖)
        volume (S.tIn j) (S.tB m) ∧
      ∀ t ∈ S.Wwin m,
        (∫ u in (S.tIn j)..t,
            ‖(2 : ℝ)⁻¹ • (S.Dbelow P N1 k j u + Mat2.transpose (S.Dbelow P N1 k j u))‖) *
            Real.sin (S.sTilt P N1 k j) ≤
          1 / 4 + L.kDsym * εs +
            L.kD * (1 + W.vbar + ε + L.kOmegaLand * εs) * W.CT * Real.sin (S.sTilt P N1 k j))

/-- Step H (viii), the mass part and the frame part. -/
@[expose]
def HoldFrames (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  HoldStrainMass L P εs N1 k S m ∧ HoldFlowMaps W L P ε εs N1 k S m

/-- `C` under the stage index facts of stage `m`: the protocol runs stage `m - 1` on
`[tIn m, tB m)` and has reached stage `m` at `tB m`. -/
@[expose] def WithStageIndex (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (C : Prop) : Prop :=
  (∀ t ∈ Set.Ico ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m),
      Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m - 1) →
    Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k)
        ((Protocol.readout W P N1 k).tB m) = m →
    C

/-- `C` under the closed steps of the family of readouts at stage `m`: Step G with its box and
hit box, the box of Step B, Step S, Lemma 4.13 and the three parts of Lemma 4.14. -/
@[expose]
def WithFamilyFacts (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (C : Prop) : Prop :=
  (∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) → ∀ t' : ℝ,
      GrowthExact W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t' ∧
        GrowthBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t') →
    (∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) →
      GrowthHitBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m) →
    (∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) → ∀ t' : ℝ,
      BlendBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t') →
    (∀ lam t' : ℝ, SteerPrescription W L P ε εs N1 k
        (Protocol.familyReadout W P N1 k m lam) m lam t') →
    (∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) → ∀ t' : ℝ,
      OldStrain W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t') →
    (∀ lam t' : ℝ, SteerReduction W L P ε εs N1 k
      (Protocol.familyReadout W P N1 k m lam) m lam t') →
    (∀ lam t' : ℝ,
      SteerReductionModel W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m lam t') →
    (∀ lam t' : ℝ,
      SteerReductionSigns W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m lam t') →
    C

/-- `C` under the gain of Step B along the family of readouts at stage `m`. -/
@[expose] def WithStepBGain (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (C : Prop) : Prop :=
  (∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) → ∀ t' : ℝ,
      BlendGain W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t') →
    C

/-- `C` under the first six conclusions of the closure at stage `m`: the closure itself, the
root, the steering masses, the landing values, the witness and the clock step. -/
@[expose] def WithLanding (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (m : ℕ) (C : Prop) : Prop :=
  Closure W L P ε εs N1 k m → Root W L P εs N1 k m → SteerMasses W L P εs N1 k m →
    LandingValues W L P εs N1 k (Protocol.readout W P N1 k) m →
    Witness W L P ε εs N1 k (Protocol.readout W P N1 k) m →
    ClockStep W L P ε εs N1 k (Protocol.readout W P N1 k) m →
    C

/-- Under the standing hypotheses, the model links and (H) at stage `m` and no default up to that
stage, given the family facts, the closure of stage `m` holds once the gain of Step B is known along
the family. -/
@[expose] def ClosureClosed : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦ ModelLinks W L P εs →
    ForallStage W L P ε εs N1 k Protocol.StageSetup.NoDefault fun m ↦
      WithFamilyFacts W L P ε εs N1 k m <| WithStepBGain W L P ε εs N1 k m <|
        Closure W L P ε εs N1 k m

/-- Under the standing hypotheses, the model links and (H) at stage `m` and no default up to that
stage, given the stage index facts and the family facts, the closure of stage `m` gives its landing
root. -/
@[expose] def RootClosed : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦ ModelLinks W L P εs →
    ForallStage W L P ε εs N1 k Protocol.StageSetup.NoDefault fun m ↦
      WithStageIndex W P N1 k m <| WithFamilyFacts W L P ε εs N1 k m <|
        Closure W L P ε εs N1 k m → Root W L P εs N1 k m

/-- Under the standing hypotheses, the model links and (H) at stage `m` and no default up to that
stage, given the stage index facts and the family facts, with the gain of Step B, the closure, the
root and the steer masses give the landing values of stage `m`. -/
@[expose] def LandingValuesClosed : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦ ModelLinks W L P εs →
    ForallStage W L P ε εs N1 k Protocol.StageSetup.NoDefault fun m ↦
      WithStageIndex W P N1 k m <| WithFamilyFacts W L P ε εs N1 k m <|
        WithStepBGain W L P ε εs N1 k m <|
        Closure W L P ε εs N1 k m → Root W L P εs N1 k m → SteerMasses W L P εs N1 k m →
        LandingValues W L P εs N1 k (Protocol.readout W P N1 k) m

/-- Under the standing hypotheses, the model links and (H) at stage `m` and no default up to that
stage, given the stage index facts and the family facts, the closure, the root, the steer masses and
the landing values give `|ψ̇| ≤ Cψ` on stage `m`. -/
@[expose] def PsidotCeilingClosed : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦ ModelLinks W L P εs →
    ForallStage W L P ε εs N1 k Protocol.StageSetup.NoDefault fun m ↦
      WithStageIndex W P N1 k m <| WithFamilyFacts W L P ε εs N1 k m <|
        Closure W L P ε εs N1 k m → Root W L P εs N1 k m → SteerMasses W L P εs N1 k m →
        LandingValues W L P εs N1 k (Protocol.readout W P N1 k) m →
        PsidotCeiling P (Protocol.readout W P N1 k) m

/-- Under the standing hypotheses, the model links and (H) at stage `m` and no default up to that
stage, given the stage index facts and the family facts, the closure and the root give the steer
masses of stage `m`. -/
@[expose] def SteerMassesClosed : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦ ModelLinks W L P εs →
    ForallStage W L P ε εs N1 k Protocol.StageSetup.NoDefault fun m ↦
      WithStageIndex W P N1 k m <| WithFamilyFacts W L P ε εs N1 k m <|
        Closure W L P ε εs N1 k m → Root W L P εs N1 k m → SteerMasses W L P εs N1 k m

/-- Under the standing hypotheses, the model links and (H) at stage `m` and no default up to that
stage, given the stage index facts and the family facts, the closure, the root, the steer masses and
the landing values give the core vorticity at the landing of stage `m`. -/
@[expose] def WitnessClosed : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦ ModelLinks W L P εs →
    ForallStage W L P ε εs N1 k Protocol.StageSetup.NoDefault fun m ↦
      WithStageIndex W P N1 k m <| WithFamilyFacts W L P ε εs N1 k m <|
        Closure W L P ε εs N1 k m → Root W L P εs N1 k m → SteerMasses W L P εs N1 k m →
        LandingValues W L P εs N1 k (Protocol.readout W P N1 k) m →
        Witness W L P ε εs N1 k (Protocol.readout W P N1 k) m

/-- Under the standing hypotheses, the model links and (H) at stage `m` and no default up to that
stage, given the stage index facts and the family facts, with the gain of Step B, the closure, the
root, the steer masses, the landing values and the witness give the clock step of stage `m`. -/
@[expose] def ClockStepClosed : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦ ModelLinks W L P εs →
    ForallStage W L P ε εs N1 k Protocol.StageSetup.NoDefault fun m ↦
      WithStageIndex W P N1 k m <| WithFamilyFacts W L P ε εs N1 k m <|
        WithStepBGain W L P ε εs N1 k m <|
        Closure W L P ε εs N1 k m → Root W L P εs N1 k m → SteerMasses W L P εs N1 k m →
        LandingValues W L P εs N1 k (Protocol.readout W P N1 k) m →
        Witness W L P ε εs N1 k (Protocol.readout W P N1 k) m →
        ClockStep W L P ε εs N1 k (Protocol.readout W P N1 k) m

/-- `C m` at every stage `m ≥ lo` under the hypotheses of the hold that ends stage `m`: the
standing hypotheses, an admissible `k` with its schedule facts, the setup of stage `m` without
default, `hypH` at stage `m + 1`, the stage index on the hold, the steps of the next family, its
closure and Step H (vi), Proposition 4.12, the landing of stage one, and the landing values and
clock step of stage `m`. -/
@[expose] def ClosedForHold (lo : ℕ)
    (C : StageWindows → StageLetters → DesignParams → ℝ → ℝ → ℝ → (ℕ → ℕ) → ℕ → Prop) : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦
    KAdmissible P k → ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
    ∀ m : ℕ, lo ≤ m →
      Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) m) →
      hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (m + 1) →
      (∀ t ∈ Set.Icc ((Protocol.readout W P N1 k).tB m)
          ((Protocol.readout W P N1 k).tA (m + 1)),
          Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m) →
      (∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (m + 1)) → ∀ t' : ℝ,
          GrowthExact W L P ε εs N1 k (Protocol.familyReadout W P N1 k (m + 1) lam) (m + 1) t' ∧
            GrowthBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k (m + 1) lam) (m + 1) t') →
      (∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (m + 1)) →
          GrowthHitBox W L P ε εs N1 k (Protocol.familyReadout W P N1 k (m + 1) lam) (m + 1)) →
      (∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (m + 1)) → ∀ t' : ℝ,
          OldStrain W L P ε εs N1 k (Protocol.familyReadout W P N1 k (m + 1) lam) (m + 1) t') →
      Closure W L P ε εs N1 k (m + 1) →
      HoldLengths W L P ε εs N1 k (Protocol.readout W P N1 k) (m + 1) →
      FirstLanding W L P ε εs N1 k (Protocol.readout W P N1 k) →
      FirstKickChoice W P N1 k (Protocol.readout W P N1 k) →
      (2 ≤ m → LandingValues W L P εs N1 k (Protocol.readout W P N1 k) m) →
      (2 ≤ m → ClockStep W L P ε εs N1 k (Protocol.readout W P N1 k) m) →
      C W L P ε εs N1 k m

/-- Step H (i) at every stage `m ≥ 1` under the hypotheses of the hold. -/
@[expose] def HoldAfterLandingStatement : Prop :=
  ClosedForHold 1 fun W L P _ εs N1 k m ↦ HoldAfterLanding L P εs N1 k (Protocol.readout W P N1 k) m

/-- Under the standing hypotheses and (H) at stage `m`, given the stage index facts, the family
facts, the landing conclusions and the timeline, Step H (ii) holds. -/
@[expose] def HoldOlderLayersStatement : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦
    ForallStage W L P ε εs N1 k Protocol.StageSetup.NoDefault fun m ↦
      WithStageIndex W P N1 k m <| WithFamilyFacts W L P ε εs N1 k m <|
        WithLanding W L P ε εs N1 k m <|
        HoldTimeline W L P εs N1 k (Protocol.readout W P N1 k) m →
        HoldOlderLayers W L P ε εs N1 k (Protocol.readout W P N1 k) m

/-- Under the standing hypotheses, the model links and (H) at stage `m` and no default up to that
stage, given the stage index facts and the family facts, and the landing conclusions, Step H (iii)
holds. -/
@[expose] def HoldLayerBelowStatement : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦ ModelLinks W L P εs →
    ForallStage W L P ε εs N1 k Protocol.StageSetup.NoDefault fun m ↦
      WithStageIndex W P N1 k m <| WithFamilyFacts W L P ε εs N1 k m <|
        WithLanding W L P ε εs N1 k m <|
        HoldLayerBelow W L P εs N1 k (Protocol.readout W P N1 k) m

/-- Under the standing hypotheses and (H) at stage `m`, given that the protocol runs stage `m - 1`
on `[t_in(m), t_b(m))`, the family facts and the landing conclusions, Step H (iv) holds. -/
@[expose] def HoldTimelineStatement : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦
    ForallStage W L P ε εs N1 k Protocol.StageSetup.NoDefault fun m ↦
      (∀ t ∈ Set.Ico ((Protocol.readout W P N1 k).tIn m) ((Protocol.readout W P N1 k).tB m),
        Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = m - 1) →
      WithFamilyFacts W L P ε εs N1 k m
        (WithLanding W L P ε εs N1 k m (HoldTimeline W L P εs N1 k (Protocol.readout W P N1 k) m))

/-- Under the standing hypotheses and (H) at stage `m`, given the stage index facts, the family
facts, the landing conclusions, Step H (ii) and the ceiling on `ψ̇`, Step H (v) holds. -/
@[expose] def HoldAnglesStatement : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦
    ForallStage W L P ε εs N1 k Protocol.StageSetup.NoDefault fun m ↦
      WithStageIndex W P N1 k m <| WithFamilyFacts W L P ε εs N1 k m <|
        WithLanding W L P ε εs N1 k m <|
        HoldOlderLayers W L P ε εs N1 k (Protocol.readout W P N1 k) m →
        PsidotCeiling P (Protocol.readout W P N1 k) m →
        HoldAngles L P ε εs N1 k (Protocol.readout W P N1 k) m

/-- Under the standing hypotheses, the model links and (H) at stage `m` and no default up to that
stage, given the stage index facts and the family facts, the gain of Step B, the landing conclusions
and Steps H (ii) and (v), Step H (vi) holds. -/
@[expose] def HoldLengthsStatement : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦ ModelLinks W L P εs →
    ForallStage W L P ε εs N1 k Protocol.StageSetup.NoDefault fun m ↦
      WithStageIndex W P N1 k m <| WithFamilyFacts W L P ε εs N1 k m <|
        WithStepBGain W L P ε εs N1 k m <| WithLanding W L P ε εs N1 k m <|
        HoldOlderLayers W L P ε εs N1 k (Protocol.readout W P N1 k) m →
        HoldAngles L P ε εs N1 k (Protocol.readout W P N1 k) m →
        HoldLengths W L P ε εs N1 k (Protocol.readout W P N1 k) m

/-- Under the standing hypotheses and (H) at stage `m`, given the stage index facts, the family
facts, the landing conclusions and Steps H (ii), (iv) and (vi), Step H (vii) holds. -/
@[expose] def HoldTailsStatement : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦
    ForallStage W L P ε εs N1 k Protocol.StageSetup.NoDefault fun m ↦
      WithStageIndex W P N1 k m <| WithFamilyFacts W L P ε εs N1 k m <|
        WithLanding W L P ε εs N1 k m <|
        HoldOlderLayers W L P ε εs N1 k (Protocol.readout W P N1 k) m →
        HoldTimeline W L P εs N1 k (Protocol.readout W P N1 k) m →
        HoldLengths W L P ε εs N1 k (Protocol.readout W P N1 k) m →
        HoldTails L P N1 k (Protocol.readout W P N1 k) m

/-- Under the standing hypotheses and (H) at stage `m`, given the stage index facts, the family
facts, the landing conclusions and Steps H (iii) and (iv), the mass part of Step H (viii) holds. -/
@[expose] def HoldStrainMassStatement : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦
    ForallStage W L P ε εs N1 k Protocol.StageSetup.NoDefault fun m ↦
      WithStageIndex W P N1 k m <| WithFamilyFacts W L P ε εs N1 k m <|
        WithLanding W L P ε εs N1 k m <|
        HoldLayerBelow W L P εs N1 k (Protocol.readout W P N1 k) m →
        HoldTimeline W L P εs N1 k (Protocol.readout W P N1 k) m →
        HoldStrainMass L P εs N1 k (Protocol.readout W P N1 k) m

/-- `C` at every stage `m ≥ 2` under the hypotheses of the frame part of Step H (viii): those of
its mass part, the mass part itself, the setups and stage indices of the stages up to `m`, the
frame bounds of Lemma 4.4 up to `tB m`, and the length window of every `zeta j`. -/
@[expose] def ClosedForStepHFrame
    (C : StageWindows → StageLetters → DesignParams → ℝ → ℝ → ℝ → (ℕ → ℕ) → ℕ → Prop) : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦
    ForallStage W L P ε εs N1 k Protocol.StageSetup.NoDefault fun m ↦
      WithStageIndex W P N1 k m <| WithFamilyFacts W L P ε εs N1 k m <|
        WithLanding W L P ε εs N1 k m <|
        HoldLayerBelow W L P εs N1 k (Protocol.readout W P N1 k) m →
        HoldTimeline W L P εs N1 k (Protocol.readout W P N1 k) m →
        (∀ n : ℕ, 1 ≤ n → n ≤ m →
          Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
            (Protocol.protocolData W.CS P N1 k).th
            (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n - 1))) →
        (∀ n : ℕ, 1 ≤ n → n ≤ m →
          ∀ t ∈ Set.Ico ((Protocol.readout W P N1 k).tIn n) ((Protocol.readout W P N1 k).tB n),
            Protocol.Readout.stageIndex (Protocol.protocolData W.CS P N1 k) t = n - 1) →
        (∀ j : ℕ, 1 ≤ j → j ≤ m →
          IsStrainFlow ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB m)
            ((Protocol.readout W P N1 k).Dbelow P N1 k j) ((Protocol.readout W P N1 k).M j)) →
        (∀ j : ℕ, 1 ≤ j → j ≤ m →
          ∀ t ∈ Icc ((Protocol.readout W P N1 k).tIn j) ((Protocol.readout W P N1 k).tB m),
            1 - L.kZetaLen * εs ≤ ‖(Protocol.readout W P N1 k).zeta j t‖ ∧
              ‖(Protocol.readout W P N1 k).zeta j t‖ ≤ 3 / 2 + L.kZetaLen * εs) →
        HoldStrainMass L P εs N1 k (Protocol.readout W P N1 k) m →
        C W L P ε εs N1 k m

/-- The frame part of Step H (viii) at every stage `m ≥ 2` under its hypotheses. -/
@[expose] def HoldFlowMapsStatement : Prop :=
  ClosedForStepHFrame fun W L P ε εs N1 k m ↦
    HoldFlowMaps W L P ε εs N1 k (Protocol.readout W P N1 k) m

/-- Step H (viii) at every stage `m ≥ 2` under the hypotheses of its frame part. -/
@[expose] def HoldFramesStatement : Prop :=
  ClosedForStepHFrame fun W L P ε εs N1 k m ↦
    HoldFrames W L P ε εs N1 k (Protocol.readout W P N1 k) m

end StageAnalysis

end AffineCore
