/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Hypothesis
public import AffineCore.Design.Statement.Protocol.CurveReadout
public import AffineCore.Skeleton.Statement.StageAnalysis.Identities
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
# The older strain during a stage, Lemma 4.13

We state the four parts of Lemma 4.13 for stage `m ≥ 2`. Each part assumes hypothesis (H) at
planting and the bootstrap boxes up to a time `t'`, and bounds what the older layers do on
`[t_in(m), t']`: their tilts and polar angles (a), the error terms `E1`, `E2`, `E3`, the strain sums
`Σ_j`, the old gradient and `Fblend` (b), the growth coefficients and rates of the older layers (c),
and the drift of their vorticities, lengths, amplitudes and tilts together with the length and
gradient of the layer below and the size of `κ` (d). `OldStrainDriftAlong` restates part (d) along
an arbitrary solution of the stage field, the form the box recoveries use, and `ClosedOnRuns` turns
each part into a statement about every member of the kick family.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore



namespace StageAnalysis

/-- Lemma 4.13 (a), the angles. Under (H) and the bootstrap on `[t_in(m), t']`, every tilt is the
sum of the relative tilts in between, the tilt between any two layers `i < j` other than the newest
pair lies between `cϑ s_{i+1}/2` and `2 Cϑ (1 + ε) s_{i+1}`, the tilt from the base stays in
`[s*, (1 + ε) s*]`, the older polar angles are negative with `-φ_j ≤ 3 Cϑ s_{j+1}` and `-φ_j` at
least `cϑ s_{j+1}/2` minus a multiple of `ϖ_m`, and `ψ` stays within `1 ± ε` of `s*`. -/
@[expose] def OldStrainAngles (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ)
    (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    ∀ t ∈ Icc (S.tIn m) t',
      (∀ i j : ℕ, i < j → j ≤ m → S.thetaPair i j t = ∑ l ∈ Finset.Ioc i j, S.vartheta l t) ∧
      (∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m → ¬(i = m - 1 ∧ j = m) →
        1 / 2 * W.cvth * S.sTilt P N1 k (i + 1) ≤ S.thetaPair i j t ∧
        S.thetaPair i j t ≤ 2 * W.Cvth * (1 + ε) * S.sTilt P N1 k (i + 1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m →
        P.sStar ≤ S.thetaPair 0 j t ∧ S.thetaPair 0 j t ≤ (1 + ε) * P.sStar) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m - 2 →
        S.phi j t = S.phi (m - 1) t - S.thetaPair j (m - 1) t ∧ S.phi j t < 0 ∧
        1 / 2 * W.cvth * S.sTilt P N1 k (j + 1) - 2 * (W.Cphi + W.Cvth) * S.varpi P N1 k m ≤
          -S.phi j t ∧
        -S.phi j t ≤ 3 * W.Cvth * S.sTilt P N1 k (j + 1)) ∧
      (1 - ε) * P.sStar ≤ S.psi t ∧ S.psi t ≤ (1 + ε) * P.sStar

/-- Lemma 4.13 (b), the error terms. Under (H) and the bootstrap, `|E2|` and `|E3|` are at most
`kE23 𝔰_m`, `|E1| ≤ kE1 s_m 𝔰_m`, the strain sums `Σ_j` are nonnegative below `m` and small against
`εs Γ_m / L_m`, the feedback of the flat layer below is `-Σ_{m-1}` and so lies in
`[-kSigmaEps εs Γ_m / L_m, 0]`, the old gradient projected on the newest layer is at most
`kOldGrad εs σ_{m-1}² s_m`, and `|Fblend|` is bounded by `kF`. Here `𝔰_m` is `frakS`. -/
@[expose] def OldStrainErrors (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ)
    (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    ∀ t ∈ Icc (S.tIn m) t',
      |S.E2 m t| ≤ L.kE23 * frakS P N1 k S m ∧ |S.E3 P N1 k m t| ≤ L.kE23 * frakS P N1 k S m ∧
      |S.E1 m t| ≤ L.kE1 * S.sTilt P N1 k m * frakS P N1 k S m ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → 0 ≤ S.SigmaK P N1 k j t) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m →
        |S.SigmaK P N1 k j t| ≤
          L.kSigmaSum * ∑ i ∈ Finset.Ico 1 j, S.sigma i * S.sTilt P N1 k (i + 1) ^ 2 ∧
        |S.SigmaK P N1 k j t| ≤ L.kSigmaEps * εs * S.Gam P N1 k m / logGain P N1 k m) ∧
      (S.phi (m - 1) t = 0 →
        S.feedback P N1 k (m - 1) t = -S.SigmaK P N1 k (m - 1) t ∧
        -(L.kSigmaEps * εs * S.Gam P N1 k m / logGain P N1 k m) ≤
          S.feedback P N1 k (m - 1) t ∧
        S.feedback P N1 k (m - 1) t ≤ 0) ∧
      |∑ i ∈ Finset.range (m - 1), S.Aamp P N1 i t * Real.sin (S.thetaPair i m t)| ≤
        L.kOldGrad * εs * S.sigma (m - 1) ^ 2 * S.sTilt P N1 k m ∧
      |S.Fblend P N1 k m t| ≤
        L.kF * (S.sTilt P N1 k m * frakS P N1 k S m + frakS P N1 k S m * |S.phi (m - 1) t|)

/-- Lemma 4.13 (c), the older coefficients. Under (H) and the bootstrap, the vorticity rates
`-A_j sin φ_j` of the oldest layers are nonnegative and at most `(1 + 2ε) σ_j² |φ_j|`, and for every
layer below `m` the growth coefficient `𝒢_j`, the rate of `log |ζ_j|` and the change of the strain
sums are bounded by the letters `kCalG`, `kRhoRate` and `kVarthetaRate`. -/
@[expose] def OldStrainCoeffs (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ)
    (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    ∀ t ∈ Icc (S.tIn m) t',
      (∀ j : ℕ, 1 ≤ j → j ≤ m - 2 →
        0 ≤ -(S.Aamp P N1 j t * Real.sin (S.phi j t)) ∧
        -(S.Aamp P N1 j t * Real.sin (S.phi j t)) ≤ (1 + 2 * ε) * S.sigma j ^ 2 * |S.phi j t|) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 →
        |S.calG P N1 k j t| ≤ L.kCalG * S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j ∧
        |S.calG P N1 k j t * S.Omega j t / S.Aamp P N1 j t| ≤
          L.kCalG * S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j * |S.Omega j t| / S.Aamp P N1 j t ∧
        0 ≤ S.rhoDotExpr P N1 k j t ∧
        S.rhoDotExpr P N1 k j t ≤ L.kRhoRate * S.sTilt P N1 k j * S.sigma (j - 1) ∧
        S.SigmaK P N1 k (j - 1) t - S.SigmaK P N1 k j t ≤ 0 ∧
        |S.SigmaK P N1 k (j - 1) t - S.SigmaK P N1 k j t| ≤
          S.vartheta j t *
            (L.kVarthetaRate * (S.sigma (j - 1) * S.sTilt P N1 k j + frakS P N1 k S j)))

/-- Lemma 4.13 (d), the drift of the older layers. Under (H) and the bootstrap, the vorticity of
each older layer increases at most at the rate `kOmRate σ_j² s_{j+1}` and stays in its landing band,
`log |ζ_j|`, the log amplitude and the gradient ratio move at most at the rates of the letters, the
oldest gradients stay within `kAmpHold εs` of `σ_j²`, the relative tilts stay above
`(2/3 - kVarthetaFloor εs) s_j`, the vertical components above `1 - kZeta2 εs`, and the layer below
keeps `|ζ| ≥ 1 - kRhoLand εs` and `|epsA| ≤ kEpsA εs`, and `κ` of the newest layer lies in
`[(1 - kKappa εs) sin s_m, sin s_m]`. -/
@[expose] def OldStrainDrift (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ)
    (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  2 ≤ m → BootBJ W S m t' → hypH W L P ε εs N1 k S m → BootB W P ε N1 k S m t' →
    ∀ t ∈ Icc (S.tIn m) t',
      (∀ j : ℕ, 1 ≤ j → j ≤ m - 2 →
        S.Omega j (S.tIn m) ≤ S.Omega j t ∧
        S.Omega j t - S.Omega j (S.tB (j + 1)) ≤
          L.kOmRate * S.sigma j ^ 2 * S.sTilt P N1 k (j + 1) * (t - S.tB (j + 1)) ∧
        S.Omega j t ≤ S.Omega j (S.tIn m) + L.kOmegaIncr * S.sTilt P N1 k (j + 1) * S.sigma j ∧
        S.Omega j t - S.Omega j (S.tB (j + 1)) ≤ L.kOmegaIncr * S.sTilt P N1 k (j + 1) * S.sigma j ∧
        (1 / 3 - L.kOmegaLand * εs) * S.sigma j ≤ S.Omega j t ∧
        S.Omega j t ≤
          (1 + W.vbar + L.kOmegaLand * εs + L.kOmegaIncr * S.sTilt P N1 k (j + 1)) *
            S.sigma j) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 →
        0 ≤ S.rho j t - S.rho j (S.tIn m) ∧
        S.rho j t - S.rho j (S.tIn m) ≤
          L.kRhoRate * S.sTilt P N1 k j * S.sigma (j - 1) * (t - S.tIn m) ∧
        S.rho j t - S.rho j (S.tB j) ≤
          L.kRhoRate * S.sTilt P N1 k j * S.sigma (j - 1) * (t - S.tB j) ∧
        0 < S.Pamp j t ∧
        |Real.log (S.Pamp j t / S.Pamp j (S.tB j))| ≤
          L.kLogPRate * (S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j / S.sigma j) * (t - S.tB j) ∧
        |S.Aamp P N1 j t / S.sigma j ^ 2 - S.Aamp P N1 j (S.tB j) / S.sigma j ^ 2| ≤
          (if j = 1 then L.kARate * S.sTilt P N1 k 1 * S.sigma 0 ^ 2 / S.sigma 1
            else L.kARate * S.sTilt P N1 k j * S.sigma (j - 1)) * (t - S.tB j)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m - 2 →
        S.rho j t - S.rho j (S.tB j) ≤ L.kRhoIncr * S.sTilt P N1 k j ∧
        |Real.log (S.Pamp j t / S.Pamp j (S.tB j))| ≤ L.kLogPHold * εs * S.sTilt P N1 k j ∧
        1 - L.kAmpHold * εs ≤ S.Aamp P N1 j t / S.sigma j ^ 2 ∧
        S.Aamp P N1 j t / S.sigma j ^ 2 ≤ 1 + L.kAmpHold * εs) ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ m - 1 →
        (2 / 3 - L.kVarthetaFloor * εs) * S.sTilt P N1 k j ≤ S.vartheta j t) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → 1 - L.kZeta2 * εs ≤ (S.zeta j t) 1) ∧
      1 - L.kRhoLand * εs ≤ ‖S.zeta (m - 1) t‖ ∧
      |epsA P N1 S m t| ≤ L.kEpsA * εs ∧
      (1 - L.kKappa * εs) * sinTilt P N1 k S m ≤ kappa S m t ∧
      kappa S m t ≤ sinTilt P N1 k S m

/-- Lemma 4.13, the conjunction of its four parts. -/
@[expose]
def OldStrain (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  OldStrainAngles W L P ε εs N1 k S m t' ∧ OldStrainErrors W L P ε εs N1 k S m t' ∧
    OldStrainCoeffs W L P ε εs N1 k S m t' ∧ OldStrainDrift W L P ε εs N1 k S m t'

/-- Part (d) of Lemma 4.13 along a solution `x` of the stage field with kick `λ` on
`[t_in(n + 1), c]`. If `S` has the frame of the protocol, `x` starts at the planted state and agrees
with `S` at planting, (H) holds for `S` and the bootstrap holds for the readout `R` of `x`, then `R`
has the drift bounds of part (d) relative to the landing values of `S`. -/
@[expose]
def OldStrainDriftAlong (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ)
    (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (n : ℕ) (lam : ℝ) (x : ℝ → StageState (n + 1))
    (c : ℝ) : Prop :=
  1 ≤ n →
  S.sigma = (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).sigma →
  S.tIn = (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tIn →
  S.tA = (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tA →
  S.tOne = (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tOne →
  S.tB = (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k)).tB →
  x (S.tIn (n + 1)) = (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).x0 →
  (∀ j : ℕ, j ≤ n + 1 →
    (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).M j
        (S.tIn (n + 1)) = S.M j (S.tIn (n + 1)) ∧
    (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).Theta j
        (S.tIn (n + 1)) = S.Theta j (S.tIn (n + 1)) ∧
    (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).Omega j
        (S.tIn (n + 1)) = S.Omega j (S.tIn (n + 1))) →
  (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x).psi (S.tIn (n + 1)) =
    S.psi (S.tIn (n + 1)) →
  ODE.SolvesOn
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).fieldAt
        (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th lam)
      ((Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).U
        (Protocol.protocolData W.CS P N1 k).th)
      (S.tIn (n + 1)) c x →
  hypH W L P ε εs N1 k S (n + 1) →
  BootBJ W
      (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x) (n + 1) c →
  BootB W P ε N1 k
      (Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x) (n + 1) c →
  let R := Protocol.readoutOfCurve (Protocol.frameOf P (Protocol.protocolData W.CS P N1 k))
    (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).P x
  ∀ t ∈ Icc (S.tIn (n + 1)) c,
    (∀ j : ℕ, 1 ≤ j → j + 1 ≤ n →
      S.Omega j (S.tIn (n + 1)) ≤ R.Omega j t ∧
      R.Omega j t - S.Omega j (S.tB (j + 1)) ≤
        L.kOmRate * S.sigma j ^ 2 * S.sTilt P N1 k (j + 1) * (t - S.tB (j + 1)) ∧
      (1 / 3 - L.kOmegaLand * εs) * S.sigma j ≤ R.Omega j t ∧
      R.Omega j t ≤
        (1 + W.vbar + L.kOmegaLand * εs) * S.sigma j +
          L.kOmRate * S.sigma j ^ 2 * S.sTilt P N1 k (j + 1) * (t - S.tB (j + 1))) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ n →
      0 ≤ R.rho j t - S.rho j (S.tIn (n + 1)) ∧
      R.rho j t - S.rho j (S.tIn (n + 1)) ≤
        L.kRhoRate * S.sTilt P N1 k j * S.sigma (j - 1) * (t - S.tIn (n + 1)) ∧
      R.rho j t - S.rho j (S.tB j) ≤
        L.kRhoRate * S.sTilt P N1 k j * S.sigma (j - 1) * (t - S.tB j) ∧
      0 < R.Pamp j t ∧
      |Real.log (R.Pamp j t / S.Pamp j (S.tB j))| ≤
        L.kLogPRate * (S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j / S.sigma j) * (t - S.tB j) ∧
      |R.Aamp P N1 j t / S.sigma j ^ 2 - S.Aamp P N1 j (S.tB j) / S.sigma j ^ 2| ≤
        (if j = 1 then L.kARate * S.sTilt P N1 k 1 * S.sigma 0 ^ 2 / S.sigma 1
          else L.kARate * S.sTilt P N1 k j * S.sigma (j - 1)) * (t - S.tB j)) ∧
    (∀ j : ℕ, 1 ≤ j → j + 1 ≤ n →
      1 - L.kAmpHold * εs ≤ R.Aamp P N1 j t / S.sigma j ^ 2 ∧
      R.Aamp P N1 j t / S.sigma j ^ 2 ≤ 1 + L.kAmpHold * εs) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ n → (2 / 3 - L.kVarthetaFloor * εs) * S.sTilt P N1 k j ≤ R.vartheta j t) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ n → 1 - L.kZeta2 * εs ≤ (R.zeta j t) 1) ∧
    1 - L.kRhoLand * εs ≤ ‖R.zeta n t‖ ∧
    |R.Aamp P N1 n t / S.sigma n ^ 2 - 1| ≤ L.kEpsA * εs ∧
    (1 - L.kKappa * εs) * sinTilt P N1 k S (n + 1) ≤ kappa R (n + 1) t ∧
    kappa R (n + 1) t ≤ sinTilt P N1 k S (n + 1)

/-- `X` holds along the family of readouts of every stage `m`, for every `lam ∈ [0, lamMax]` and
every time `t'`, under the standing hypotheses and the solvability of the setup of stage `m - 1`. -/
@[expose] def ClosedOnRuns (X : StageWindows → StageLetters → DesignParams → ℝ → ℝ → ℝ → (ℕ → ℕ) →
    SkeletonReadout → ℕ → ℝ → Prop) : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦
    KAdmissible P k →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
    ∀ m : ℕ,
    NoDefaultRuns (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)) →
    ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) → ∀ t' : ℝ,
      X W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t'

/-- Lemma 4.13 (a) along every member of the kick family under the standing hypotheses. -/
@[expose] def OldStrainAnglesStatement : Prop := ClosedOnRuns OldStrainAngles

/-- Lemma 4.13 (b) along every member of the kick family under the standing hypotheses. -/
@[expose] def OldStrainErrorsStatement : Prop := ClosedOnRuns OldStrainErrors

/-- Lemma 4.13 (c) along every member of the kick family under the standing hypotheses. -/
@[expose] def OldStrainCoeffsStatement : Prop := ClosedOnRuns OldStrainCoeffs

/-- Lemma 4.13 (d) along every member of the kick family under the standing hypotheses. -/
@[expose] def OldStrainDriftStatement : Prop := ClosedOnRuns OldStrainDrift

end StageAnalysis

end AffineCore
