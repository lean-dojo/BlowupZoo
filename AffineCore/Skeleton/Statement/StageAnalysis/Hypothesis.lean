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
public import AffineCore.Skeleton.Statement.StageAnalysis.HypShape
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
# Hypothesis (H) and the bootstrap boxes of a stage

We fill the abstract hypothesis `HypH` with constants made of the letters (`HypConsts.ofLetters`)
and add the smallness of the older drifts (`HypHExtra`), giving `hypH`, the hypothesis of the stage
induction of Lemma S at the planting time of stage `m ≥ 2`. The bootstrap boxes `BootBB1` (the
newest two layers) and `BootBB2` (the older layers) are the wide bands that the steps of a stage
assume up to a time `t'`, and `BootBJ` is the range of such times. We also define the auxiliary
quantities `sinTilt`, `epsA`, `frakS` and `kappa` that the steps use, and `NoDefaultRuns`, the
solvability facts that keep a stage off its default branch.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore



namespace StageAnalysis

/-- The sine of the stage tilt `s_m`. -/
@[expose] def sinTilt (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : ℝ :=
  Real.sin (S.sTilt P N1 k m)

/-- The relative deviation `A_{m-1}/σ_{m-1}² - 1` of the gradient of the layer below from its
scale. -/
@[expose] def epsA (P : DesignParams) (N1 : ℝ) (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  S.Aamp P N1 (m - 1) t / S.sigma (m - 1) ^ 2 - 1

/-- The rate scale `s_{m-1} σ_{m-2}` at which the older layers move during stage `m`, zero for
`m ≤ 2`. -/
@[expose] def frakS (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : ℝ :=
  if m ≤ 2 then 0 else S.sTilt P N1 k (m - 1) * S.sigma (m - 2)

/-- The quantity `|ζ_m| sin ϑ_m`, the horizontal component that the covector of layer `m` has when
the layer below is flat. -/
@[expose] def kappa (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  Real.exp (S.rho m t) * Real.sin (S.vartheta m t)

/-- The solvability facts that keep a stage off its default branch: the growth field is solvable
up to the horizon, the growing amplitude reaches the target before it, the growth and blend field
is solvable up to `t₁`, and for every kick `λ ∈ [0, λmax]` the stage field is solvable up to
`t_b`. -/
@[expose] def NoDefaultRuns (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : Protocol.StageSetup m) : Prop :=
  ODE.Solvable (StageField.growthField pr S.P) (S.U th) S.tin S.x0 (S.thor) ∧
  (∃ t ∈ Icc S.tin (S.thor), S.inp.target ≤ S.growthAmp pr th t) ∧
  ODE.Solvable (S.preField pr th) (S.U th) S.tin S.x0 (S.t1 pr th) ∧
  (∀ l ∈ Icc 0 S.inp.lamMax, ODE.Solvable (S.fieldAt pr th l) (S.U th) S.tin S.x0 (S.tb pr th))

/-- The constants of hypothesis (H) made of the windows, the stage letters and the design, with
every tolerance a letter times `εs`. -/
@[expose]
def HypConsts.ofLetters (W : StageWindows) (L : StageLetters) (P : DesignParams) (εs : ℝ) :
    HypConsts where
  CK := W.CK
  zeta2Floor := W.zeta2Lo
  lenLo := 1 - L.kZetaLen * εs
  lenHi := 3 / 2 + L.kZetaLen * εs
  psiMax := P.psiPlus
  psiTol := L.kPsi * εs
  sigmaSep := εs
  phiPast := 3 * W.Cvth
  OmegaPast := 2 * W.CWall
  shearMassTol := L.kDsym * εs
  lenStage := W.CS
  rhoLandLo := -(L.kRhoLand * εs)
  rhoLandHi := Real.log (3 / 2) + L.kRhoLand * εs
  gainLo := Real.exp (1 + I0 - L.kGain * εs)
  gainHi := Real.exp (1 + W.vbar + L.kGain * εs)
  clockLo := W.cSig
  clockHi := W.CSig
  aTolLand := L.kClock * εs
  varthetaLandLo := 2 / 3 - L.kVarthetaLand * εs
  varthetaUpTol := L.kVarthetaHi * εs
  c1 := L.kVarthetaRate
  c2 := L.kVarthetaRate
  OmegaLandLo := 1 / 3 - L.kOmegaLand * εs
  OmegaLandHi := 1 + W.vbar + L.kOmegaLand * εs
  omegaRate := fun sig s j ↦ L.kOmRate * sig j ^ 2 * s (j + 1)
  rhoRate := fun sig s j ↦ L.kRhoRate * s j * sig (j - 1)
  logPRate := fun sig s j ↦ L.kLogPRate * (sig (j - 1) ^ 2 * s j / sig j)
  aRate := fun sig s j ↦
    if j = 1 then L.kARate * s 1 * sig 0 ^ 2 / sig 1 else L.kARate * s j * sig (j - 1)

/-- The smallness part of hypothesis (H) at stage `m`: the older layers have drifted by at most
`ε` in vorticity, `log |ζ|` and log amplitude since their landing, and the coefficient mass of
each tail is bounded by the letter `kTail`. -/
structure HypHExtra (L : StageLetters) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) : Prop where

  /-- The vorticity of each older layer has grown by at most `ε σ_j` since the next landing. -/
  Omega_incr_eps : ∀ j : ℕ, 1 ≤ j → j ≤ m - 2 →
    S.Omega j (S.tIn m) - S.Omega j (S.tB (j + 1)) ≤ ε * S.sigma j

  /-- `log |ζ|` of each older layer has grown by at most `ε` since its landing. -/
  rho_incr_eps : ∀ j : ℕ, 1 ≤ j → j ≤ m - 2 → S.rho j (S.tIn m) - S.rho j (S.tB j) ≤ ε

  /-- The log amplitude of each older layer has moved by at most `ε` since its landing. -/
  logP_eps : ∀ j : ℕ, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Icc (S.tB j) (S.tIn m),
    |Real.log (S.Pamp j t / S.Pamp j (S.tB j))| ≤ ε

  /-- The tail integral of `|â_j| + |b̂_j|` up to the planting time is bounded by `kTail` times
  the tilts and the sum of the inverse scales of the stages in between. -/
  tail_mass : ∀ j : ℕ, 1 ≤ j → j + 2 ≤ m →
    IntervalIntegrable (fun t ↦ |S.ahat P N1 k j t| + |S.bhat j t|) volume
        (S.tA (j + 1)) (S.tIn m) ∧
      (∫ t in (S.tA (j + 1))..(S.tIn m), (|S.ahat P N1 k j t| + |S.bhat j t|)) ≤
        L.kTail * (S.sTilt P N1 k j / SkeletonReadout.L P N1 k (j + 1) + S.sTilt P N1 k (j + 1)) +
          L.kTail * (S.sTilt P N1 k j + S.sTilt P N1 k (j + 1)) * S.sigma (j - 1) *
            ∑ n ∈ Finset.Ico (j + 2) m, (S.sigma (n - 2))⁻¹

/-- Hypothesis (H) of the stage induction at stage `m`: `HypH` with the constants from the
letters, together with `HypHExtra`. -/
@[expose]
def hypH (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε : ℝ) (εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  HypH (HypConsts.ofLetters W L P εs) P N1 k S m ∧ HypHExtra L P ε N1 k S m

/-- For an admissible `k` with its schedule facts, `C m` holds at every stage `m ≥ 2` whose
previous setup satisfies `D`, whose older setups have no default, and whose earlier stages and
itself satisfy `hypH`. -/
@[expose] def ForallStage (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ)
    (k : ℕ → ℕ) (D : SteerProfiles → StageField.Thresholds →
      ∀ {m : ℕ}, Protocol.StageSetup m → Prop)
    (C : ℕ → Prop) : Prop :=
  KAdmissible P k → ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
  ∀ m : ℕ, 2 ≤ m →
    D (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)) →
    (∀ n : ℕ, 2 ≤ n → n ≤ m - 1 → hypH W L P ε εs N1 k (Protocol.readout W P N1 k) n) →
    (∀ n : ℕ, n < m - 1 →
      Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n)) →
    hypH W L P ε εs N1 k (Protocol.readout W P N1 k) m →
    C m

/-- The bootstrap box of the newest two layers at time `t`: the polar angles of layers `m - 1` and
`m` within multiples of `ϖ_m` and `s_m`, the relative tilt in `[0, 2 Cϑ s_m]`, the vorticity of
layer `m - 1` in `[-2ε σ_{m-1}, 2 CWall σ_{m-1}]`, `|ζ_{m-1}| ≥ 1/2` and `|ζ_m| ∈ [1/2, 2]`. -/
@[expose] def BootBB1 (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (t : ℝ) : Prop :=
  |S.phi (m - 1) t| ≤ 2 * (W.Cphi + W.Cvth) * S.varpi P N1 k m ∧
  |S.phi m t| ≤ 2 * (W.Cphi + W.Cvth) * S.varpi P N1 k m + 2 * W.Cvth * S.sTilt P N1 k m ∧
  0 ≤ S.vartheta m t ∧ S.vartheta m t ≤ 2 * W.Cvth * S.sTilt P N1 k m ∧
  -(2 * ε * S.sigma (m - 1)) ≤ S.Omega (m - 1) t ∧
  S.Omega (m - 1) t ≤ 2 * W.CWall * S.sigma (m - 1) ∧
  1 / 2 ≤ ‖S.zeta (m - 1) t‖ ∧
  1 / 2 ≤ ‖S.zeta m t‖ ∧ ‖S.zeta m t‖ ≤ 2

/-- The bootstrap box of the older layers at time `t`: their vorticities in
`[cW σ_j/2, 2 CW σ_j]`, their gradients within a factor `1 ± 2ε` of `σ_j²`, their relative tilts
in `[cϑ s_j/2, 2 Cϑ s_j]` with vertical covector component above `1/16`, and the gradient of layer
`m - 1` within a factor `1 ± 2ε` of `σ_{m-1}²`. -/
@[expose] def BootBB2 (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (t : ℝ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → j ≤ m - 2 →
    1 / 2 * W.cW * S.sigma j ≤ S.Omega j t ∧ S.Omega j t ≤ 2 * W.CW * S.sigma j ∧
    (Window.relTol (2 * ε)).Mem (S.Aamp P N1 j t / S.sigma j ^ 2)) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 →
    1 / 2 * W.cvth * S.sTilt P N1 k j ≤ S.vartheta j t ∧
    S.vartheta j t ≤ 2 * W.Cvth * S.sTilt P N1 k j ∧ (1 / 16 : ℝ) < (S.zeta j t) 1) ∧
  (Window.relTol (2 * ε)).Mem (S.Aamp P N1 (m - 1) t / S.sigma (m - 1) ^ 2)

/-- The admissible end times `t'` of a bootstrap: inside stage `m` and at most `CS / σ_{m-2}` after
its planting. -/
@[expose] def BootBJ (W : StageWindows) (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  S.tIn m ≤ t' ∧ t' ≤ S.tB m ∧ t' - S.tIn m ≤ W.CS / S.sigma (m - 2)

/-- The box of the newest two layers holds on `[t_in(m), t']`. -/
@[expose] def bootB_1 (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  ∀ t ∈ Icc (S.tIn m) t', BootBB1 W P ε N1 k S m t

/-- The box of the older layers holds on `[t_in(m), t']`. -/
@[expose] def bootB_2 (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  ∀ t ∈ Icc (S.tIn m) t', BootBB2 W P ε N1 k S m t

/-- Both bootstrap boxes hold on `[t_in(m), t']`. -/
@[expose] def BootB (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (t' : ℝ) : Prop :=
  bootB_1 W P ε N1 k S m t' ∧ bootB_2 W P ε N1 k S m t'

end StageAnalysis

end AffineCore
