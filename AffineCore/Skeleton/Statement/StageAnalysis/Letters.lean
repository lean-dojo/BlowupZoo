/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Design.Statement.Windows
import AffineCore.Design.Statement.Schedule
public import AffineCore.Design.Statement.StageAnalysis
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
# The stage letters and their ranges

Lemma S is proved with constants that are letters. `StageLetters` holds the sixty-five letters of
a stage, each the constant of one error bound, most of them in the form `k εs`. `Valid` asks them
to be positive, `Dominates` ties them to each other, to the windows and to the design in 103
inequalities, and `SmallEnough` lists the 163 conditions on the error sizes `ε` and `εs` under
which the bands of the stage boxes nest. `SmallEnoughInhabited` asks for a cap on `εs` below which
all of them hold. The combinations `blendInnerDrift`, `aPrevLin`, `dKapLin`, `d2Lin` and `wTLin`
name sums of letters that recur in the clauses; `blendInnerDrift_pos` says that the first is
positive for valid windows and letters.
-/

public section

noncomputable section

namespace AffineCore

namespace StageAnalysis

/-- The sixty-five letters of a stage. Each is the constant of one bound in the analysis of a stage,
a tolerance `k εs` around a band edge or a rate constant. -/
structure StageLetters where

  /-- Relative gap between the new scale `σ_m²` and the landed gradient `A_m`. -/
  kClock : ℝ

  /-- Growth of the vorticity of an older layer during a stage, in units of `s_{j+1} σ_j`. -/
  kOmegaIncr : ℝ

  /-- Growth of `log |ζ_j|` of an older layer since its landing, in units of `s_j`. -/
  kRhoIncr : ℝ

  /-- Drift of the log amplitude of an older layer, in units of `εs s_j`. -/
  kLogPHold : ℝ

  /-- Tolerance of `log |ζ|` at a landing, the band `[-kRhoLand εs, log(3/2) + kRhoLand εs]`. -/
  kRhoLand : ℝ

  /-- Tolerance of the landed relative tilt, at least `(2/3 - kVarthetaLand εs) s_m`. -/
  kVarthetaLand : ℝ

  /-- Tolerance of the relative tilt above the stage tilt, `ϑ ≤ (1 + kVarthetaHi εs) s`. -/
  kVarthetaHi : ℝ

  /-- Rate constant of the decay of the relative tilts of older layers. -/
  kVarthetaRate : ℝ

  /-- Tolerance of the landed vorticity of the layer below, in `[1/3, 1 + v̄]` times `σ`. -/
  kOmegaLand : ℝ

  /-- Tolerance of the gradients of older layers around `σ_j²`. -/
  kAmpHold : ℝ

  /-- Bound on the error terms `E2` and `E3` in units of `𝔰_m`. -/
  kE23 : ℝ

  /-- Bound on the error term `E1` in units of `s_m 𝔰_m`. -/
  kE1 : ℝ

  /-- Bound on the strain sums `Σ_j` by the sum of `σ_i s_{i+1}²`. -/
  kSigmaSum : ℝ

  /-- Bound on the strain sums `Σ_j` in units of `εs Γ_m / L_m`. -/
  kSigmaEps : ℝ

  /-- Bound on the older gradient seen by the newest layer, in units of `εs σ_{m-1}² s_m`. -/
  kOldGrad : ℝ

  /-- Bound on the blend remainder `Fblend`. -/
  kF : ℝ

  /-- Bound on the growth coefficients `𝒢_j` in units of `σ_{j-1}² s_j`. -/
  kCalG : ℝ

  /-- Rate bound for `log |ζ_j|` in units of `s_j σ_{j-1}`. -/
  kRhoRate : ℝ

  /-- Tolerance of the floor `(2/3 - kVarthetaFloor εs) s_j` of the relative tilts. -/
  kVarthetaFloor : ℝ

  /-- Bound on the relative deviation `epsA` of the gradient of the layer below. -/
  kEpsA : ℝ

  /-- Tolerance of `κ` below `sin s_m`. -/
  kKappa : ℝ

  /-- Drift of the tilt and of the length of the newest covector during growth. -/
  kGrowthDrift : ℝ

  /-- Relative tolerance of `𝒢_m` around `A_{m-1} κ` during growth. -/
  kGyr : ℝ

  /-- Relative tolerance of `√(ab)` around the rate `Γ_m`. -/
  kGamma : ℝ

  /-- Relative tolerance of `√(b/a)` around `N_m e^ρ / σ_{m-1}` and `N_m / σ_{m-1}`. -/
  kEigen : ℝ

  /-- Bound on the logarithmic derivatives of the coefficients `a` and `b`. -/
  kLogCoef : ℝ

  /-- Relative tolerance of the slope `Ω/Θ` around the growing mode `√(b/a)`. -/
  kTrack : ℝ

  /-- Relative tolerance of the growth rate `a Ω/Θ` around `Γ_m`. -/
  kGrowthRate : ℝ

  /-- Relative tolerance of the growth time around `L_m / Γ_m`. -/
  kTau : ℝ

  /-- Tolerance in the bound `|Ω_m| ≤ (1 + kTopPair εs) N_m P_m / σ_{m-1}`. -/
  kTopPair : ℝ

  /-- Relative tolerance of the length of a later stage. -/
  kStageLen : ℝ

  /-- Size of the layer below during the blend, within `kBlendPrev εs` of flat. -/
  kBlendPrev : ℝ

  /-- Drift of the newest layer during the blend. -/
  kBlendDrift : ℝ

  /-- Tolerance of the log gain of the blend around one. -/
  kBlendGain : ℝ

  /-- Tolerance of the covector length `χ₁` at the start of the steer around one. -/
  kChi1 : ℝ

  /-- Bound on the normalized vorticity `W` of the layer below at the start of the steer. -/
  kW0 : ℝ

  /-- Tolerance of the normalized slope `v` at the start of the steer around one. -/
  kV0 : ℝ

  /-- Bound on the relative error `e4` of the horizontal component at the start of the steer. -/
  kE4 : ℝ

  /-- Tolerance of the coefficients of the read-off steer model around their model values. -/
  kRed : ℝ

  /-- Tolerance of the vertical components of the covectors below one. -/
  kZeta2 : ℝ

  /-- Tolerance of the band of `log |ζ_m|` during the steer. -/
  kRhoSteer : ℝ

  /-- Tolerance of the band of `χ / χ₁` during the steer. -/
  kChi : ℝ

  /-- Tolerance of the bound on the polar angles during the steer. -/
  kPhiSteer : ℝ

  /-- Tolerance of the log gain since the hit during the steer. -/
  kGainAll : ℝ

  /-- Tolerance of the band `[0, 1 + cLam] σ_{m-1}` of the vorticity below during the steer. -/
  kOmegaPrev : ℝ

  /-- Tolerance in the bound on `|Ω_m|` by `cv` during the steer. -/
  kVsteer : ℝ

  /-- Tolerance of the lower edge of the kick strength, `λ_m ≥ (1/2 - kMu εs) L_m sin s_m`. -/
  kMu : ℝ

  /-- Tolerance of the log gain of a later stage, in `[1 + I0, 1 + v̄]`. -/
  kGain : ℝ

  /-- Tolerance of the coefficient mass `∫ |â|` of the blend and steer above `2`. -/
  kSteerMass : ℝ

  /-- Tolerance of the feedback and the core vorticity at a landing. -/
  kWitness : ℝ

  /-- Tolerance of the tilt from the base above `s*`. -/
  kTheta0 : ℝ

  /-- Tolerance of the band of the landed gradient against `N_m^β`. -/
  kAmpLand : ℝ

  /-- Bound on the older gradients against the landed gradient, in units of `εs`. -/
  kOldAmp : ℝ

  /-- Tolerance of the coefficient mass of the hold above `sin s_m`. -/
  kHoldMass : ℝ

  /-- Constant of the tail masses of the coefficients of older layers. -/
  kTail : ℝ

  /-- Tolerance of the masses of the symmetric strain and of the vorticity below. -/
  kDsym : ℝ

  /-- Constant of the frame bound on the integral of the symmetric strain. -/
  kD : ℝ

  /-- Tolerance of the band `[1, 3/2]` of the covector lengths. -/
  kZetaLen : ℝ

  /-- Tolerance of the angle `ψ` around `s*`. -/
  kPsi : ℝ

  /-- Rate bound for the vorticity of an older layer in units of `σ_j² s_{j+1}`. -/
  kOmRate : ℝ

  /-- Rate bound for the log amplitude of an older layer. -/
  kLogPRate : ℝ

  /-- Rate bound for the gradient ratio of an older layer. -/
  kARate : ℝ

  /-- Tolerance of the sharp bound `𝒢_q ≤ (1 + kCalGsharp εs) σ_{q-1} Γ_q`. -/
  kCalGsharp : ℝ

  /-- A letter above `kBlendPrev` and the drift and slope letters of growth and blend. -/
  kDev : ℝ

  /-- Second-order tolerance of `ψ` in the growth boxes, `(kPsi + kPsiG εs) εs`. -/
  kPsiG : ℝ

namespace StageLetters

/-- Every stage letter is positive. -/
structure Valid (L : StageLetters) : Prop where

  /-- The clock gap tolerance is positive. -/
  kClock_pos : 0 < L.kClock

  /-- The older-layer vorticity increment constant is positive. -/
  kOmegaIncr_pos : 0 < L.kOmegaIncr

  /-- The older-layer covector-length drift constant is positive. -/
  kRhoIncr_pos : 0 < L.kRhoIncr

  /-- The held log-amplitude drift constant is positive. -/
  kLogPHold_pos : 0 < L.kLogPHold

  /-- The landing tolerance for the logarithmic covector length is positive. -/
  kRhoLand_pos : 0 < L.kRhoLand

  /-- The landing tolerance for the relative tilt is positive. -/
  kVarthetaLand_pos : 0 < L.kVarthetaLand

  /-- The upper relative-tilt tolerance is positive. -/
  kVarthetaHi_pos : 0 < L.kVarthetaHi

  /-- The decay-rate constant for older relative tilts is positive. -/
  kVarthetaRate_pos : 0 < L.kVarthetaRate

  /-- The landing tolerance for the vorticity below is positive. -/
  kOmegaLand_pos : 0 < L.kOmegaLand

  /-- The held gradient tolerance is positive. -/
  kAmpHold_pos : 0 < L.kAmpHold

  /-- The bound on the errors `E2` and `E3` is positive. -/
  kE23_pos : 0 < L.kE23

  /-- The bound on the tilt error `E1` is positive. -/
  kE1_pos : 0 < L.kE1

  /-- The strain-sum bound is positive. -/
  kSigmaSum_pos : 0 < L.kSigmaSum

  /-- The strain bound in units of `εs Γ_m / L_m` is positive. -/
  kSigmaEps_pos : 0 < L.kSigmaEps

  /-- The bound on the older gradient seen by the top layer is positive. -/
  kOldGrad_pos : 0 < L.kOldGrad

  /-- The blend remainder bound is positive. -/
  kF_pos : 0 < L.kF

  /-- The growth-coefficient bound is positive. -/
  kCalG_pos : 0 < L.kCalG

  /-- The rate bound for logarithmic covector lengths is positive. -/
  kRhoRate_pos : 0 < L.kRhoRate

  /-- The lower relative-tilt tolerance is positive. -/
  kVarthetaFloor_pos : 0 < L.kVarthetaFloor

  /-- The relative gradient-error tolerance is positive. -/
  kEpsA_pos : 0 < L.kEpsA

  /-- The kick-strength tolerance is positive. -/
  kKappa_pos : 0 < L.kKappa

  /-- The growth-phase tilt and covector-length drift bound is positive. -/
  kGrowthDrift_pos : 0 < L.kGrowthDrift

  /-- The relative growth-coefficient tolerance is positive. -/
  kGyr_pos : 0 < L.kGyr

  /-- The relative growth-rate tolerance is positive. -/
  kGamma_pos : 0 < L.kGamma

  /-- The relative growing-mode tolerance is positive. -/
  kEigen_pos : 0 < L.kEigen

  /-- The logarithmic coefficient-derivative bound is positive. -/
  kLogCoef_pos : 0 < L.kLogCoef

  /-- The growing-mode tracking tolerance is positive. -/
  kTrack_pos : 0 < L.kTrack

  /-- The amplitude growth-rate tolerance is positive. -/
  kGrowthRate_pos : 0 < L.kGrowthRate

  /-- The growth-time tolerance is positive. -/
  kTau_pos : 0 < L.kTau

  /-- The top-vorticity tolerance is positive. -/
  kTopPair_pos : 0 < L.kTopPair

  /-- The stage-length tolerance is positive. -/
  kStageLen_pos : 0 < L.kStageLen

  /-- The blend tolerance for the layer below is positive. -/
  kBlendPrev_pos : 0 < L.kBlendPrev

  /-- The blend drift bound for the newest layer is positive. -/
  kBlendDrift_pos : 0 < L.kBlendDrift

  /-- The blend log-gain tolerance is positive. -/
  kBlendGain_pos : 0 < L.kBlendGain

  /-- The initial steer covector-length tolerance is positive. -/
  kChi1_pos : 0 < L.kChi1

  /-- The initial steer bound on normalized vorticity below is positive. -/
  kW0_pos : 0 < L.kW0

  /-- The initial steer normalized-slope tolerance is positive. -/
  kV0_pos : 0 < L.kV0

  /-- The initial steer horizontal-component error bound is positive. -/
  kE4_pos : 0 < L.kE4

  /-- The steer model coefficient-error tolerance is positive. -/
  kRed_pos : 0 < L.kRed

  /-- The vertical covector-component tolerance is positive. -/
  kZeta2_pos : 0 < L.kZeta2

  /-- The steer tolerance for logarithmic covector length is positive. -/
  kRhoSteer_pos : 0 < L.kRhoSteer

  /-- The relative steer covector-length tolerance is positive. -/
  kChi_pos : 0 < L.kChi

  /-- The steer polar-angle tolerance is positive. -/
  kPhiSteer_pos : 0 < L.kPhiSteer

  /-- The post-hit log-gain tolerance is positive. -/
  kGainAll_pos : 0 < L.kGainAll

  /-- The steer vorticity tolerance for the layer below is positive. -/
  kOmegaPrev_pos : 0 < L.kOmegaPrev

  /-- The top-vorticity steer tolerance is positive. -/
  kVsteer_pos : 0 < L.kVsteer

  /-- The lower kick-strength tolerance is positive. -/
  kMu_pos : 0 < L.kMu

  /-- The later-stage log-gain tolerance is positive. -/
  kGain_pos : 0 < L.kGain

  /-- The blend and steer coefficient-mass tolerance is positive. -/
  kSteerMass_pos : 0 < L.kSteerMass

  /-- The landing feedback and core-vorticity tolerance is positive. -/
  kWitness_pos : 0 < L.kWitness

  /-- The tilt-from-base tolerance is positive. -/
  kTheta0_pos : 0 < L.kTheta0

  /-- The landed-gradient tolerance is positive. -/
  kAmpLand_pos : 0 < L.kAmpLand

  /-- The bound on older gradients relative to the landed gradient is positive. -/
  kOldAmp_pos : 0 < L.kOldAmp

  /-- The hold coefficient-mass tolerance is positive. -/
  kHoldMass_pos : 0 < L.kHoldMass

  /-- The older-layer coefficient tail bound is positive. -/
  kTail_pos : 0 < L.kTail

  /-- The symmetric-strain and lower-vorticity mass tolerance is positive. -/
  kDsym_pos : 0 < L.kDsym

  /-- The frame integral bound is positive. -/
  kD_pos : 0 < L.kD

  /-- The covector-length band tolerance is positive. -/
  kZetaLen_pos : 0 < L.kZetaLen

  /-- The base-angle tolerance is positive. -/
  kPsi_pos : 0 < L.kPsi

  /-- The older-layer vorticity-rate bound is positive. -/
  kOmRate_pos : 0 < L.kOmRate

  /-- The older-layer log-amplitude rate bound is positive. -/
  kLogPRate_pos : 0 < L.kLogPRate

  /-- The older-layer gradient-ratio rate bound is positive. -/
  kARate_pos : 0 < L.kARate

  /-- The sharp growth-coefficient tolerance is positive. -/
  kCalGsharp_pos : 0 < L.kCalGsharp

  /-- The combined blend, drift and slope tolerance is positive. -/
  kDev_pos : 0 < L.kDev

  /-- The second-order growth-box angle tolerance is positive. -/
  kPsiG_pos : 0 < L.kPsiG

/-- The drift rate of the top layer inside the blend, `kE23 + kE1 + (4 Cϑ + 8 Cϑ²) kBlendPrev`. -/
@[expose] def blendInnerDrift (L : StageLetters) (W : StageWindows) : ℝ :=
  (L.kE23 + L.kE1) + (4 * W.Cvth + 8 * W.Cvth ^ 2) * L.kBlendPrev

/-- For valid windows and letters the inner blend drift is positive. -/
theorem blendInnerDrift_pos {W : StageWindows} {L : StageLetters} (hW : W.Valid)
    (hL : L.Valid) : 0 < L.blendInnerDrift W := by
  unfold blendInnerDrift
  have h1 := hL.kE23_pos; have h2 := hL.kE1_pos; have h3 := hL.kBlendPrev_pos
  have h4 : 0 ≤ W.Cvth := zero_le_one.trans hW.Cvth_gt.le
  positivity

/-- For valid windows and letters the inner blend drift is nonnegative. -/
theorem blendInnerDrift_nonneg {W : StageWindows} {L : StageLetters} (hW : W.Valid)
    (hL : L.Valid) : 0 ≤ L.blendInnerDrift W :=
  (blendInnerDrift_pos hW hL).le

/-- The coefficient `2 (kEpsA + 4 kARate CT)` of `εs` in the tolerance of the gradient of the layer
below during the steer, one of the sums in the steer recovery of `χ` and `W`. -/
@[expose]
def aPrevLin (L : StageLetters) (W : StageWindows) : ℝ := 2 * (L.kEpsA + 4 * L.kARate * W.CT)

/-- The coefficient `4 (kRhoIncr + 2 kRhoRate CT)` of `εs` in twice the drift of `log |ζ_{m-1}|`
during the steer. -/
@[expose] def dKapLin (L : StageLetters) (W : StageWindows) : ℝ :=
  4 * (L.kRhoIncr + 2 * (L.kRhoRate * W.CT))

/-- The design part `48 cLam H2 Cϑ² + 16 (Cphi + 2 Cϑ)²` of the steer tolerances of `χ` and `W`,
with no stage letter in it. -/
@[expose] def d2Lin (W : StageWindows) (P : DesignParams) : ℝ :=
  48 * P.cLam * P.H2 * W.Cvth ^ 2 + 16 * (W.Cphi + 2 * W.Cvth) ^ 2

/-- The sum `kBlendPrev + 8 (kE4 + 2 dKapLin) + d2Lin` that enters the steer recovery of `χ` and
`W`. -/
@[expose] def wTLin (L : StageLetters) (W : StageWindows) (P : DesignParams) : ℝ :=
  L.kBlendPrev + 8 * (L.kE4 + 2 * L.dKapLin W) + d2Lin W P

/-- The domination of the stage letters: 103 inequalities that make each letter at least the
combination of the letters, windows and design constants that its bound collects in the proof. -/
structure Dominates (L : StageLetters) (W : StageWindows) (P : DesignParams) : Prop where

  /-- Absorbs the Gronwall factor `3e` multiplying the blend remainder bound. -/
  kBlendPrev_dom : 3 * Real.exp 1 * L.kF ≤ L.kBlendPrev

  /-- Collects the inner blend drift, lower-layer deviation and preceding growth drift. -/
  kBlendDrift_dom : (L.kE23 + L.kE1) + (4 * W.Cvth + 8 * W.Cvth ^ 2 + 1) * L.kBlendPrev +
      L.kGrowthDrift ≤ L.kBlendDrift

  /-- Absorbs the growth-rate and tracking errors and their product in the blend gain. -/
  kBlendGain_dom : L.kGamma + L.kTrack + L.kGamma * L.kTrack ≤ L.kBlendGain

  /-- Controls the initial steer length by twice the accumulated growth and blend drift. -/
  kChi1_dom : 2 * (L.kGrowthDrift + L.kBlendDrift) ≤ L.kChi1

  /-- The initial normalized-vorticity bound covers the lower-layer blend tolerance. -/
  kW0_dom : L.kBlendPrev ≤ L.kW0

  /-- The initial horizontal-component error covers four times the blend tolerance. -/
  kE4_dom : 4 * L.kBlendPrev ≤ L.kE4

  /-- Absorbs the combined tracking, blend and growth-coefficient errors in the slope. -/
  kV0_dom : L.kTrack + L.kBlendDrift + L.kGyr + L.kTrack * L.kBlendDrift + L.kTrack * L.kGyr +
      L.kBlendDrift * L.kGyr + L.kTrack * L.kBlendDrift * L.kGyr ≤ L.kV0

  /-- The global covector-length tolerance covers its relative steer tolerance. -/
  kZetaLen_dom : L.kChi ≤ L.kZetaLen

  /-- The steer tolerance for lower vorticity covers the blend tolerance. -/
  kOmegaPrev_dom : L.kBlendPrev ≤ L.kOmegaPrev

  /-- Absorbs the older-vorticity growth over a stage of length at most `CT`. -/
  kOmegaIncr_dom : (3 / 2) * (3 * W.Cvth) * W.CT ≤ L.kOmegaIncr

  /-- The covector-length drift covers its rate bound integrated over `CT`. -/
  kRhoIncr_dom : L.kRhoRate * W.CT ≤ L.kRhoIncr

  /-- Absorbs the held log-amplitude drift from the growth coefficient and windows. -/
  kLogPHold_dom : 2 * L.kCalG * max (2 * W.CW) (max (2 * W.CWall) (W.vbar + 3 / 2)) * W.CT ≤
      L.kLogPHold

  /-- Collects the clock, covector-length and log-amplitude errors in the held gradient. -/
  kAmpHold_dom : L.kClock + 2 * L.kRhoIncr + 2 * L.kLogPHold ≤ L.kAmpHold

  /-- The tilt floor absorbs landing error and the older-tilt decay over `CT`. -/
  kVarthetaFloor_dom : L.kVarthetaLand + 2 * L.kVarthetaRate * W.CT ≤ L.kVarthetaFloor

  /-- Collects the clock and integrated coefficient errors in the relative gradient bound. -/
  kEpsA_dom : L.kClock + 2 * L.kE23 * W.CS + 8 * L.kCalG * W.CWall * W.CS ≤ L.kEpsA

  /-- The kick-strength tolerance absorbs the `E2` and `E3` error over `CS`. -/
  kKappa_dom : L.kE23 * W.CS ≤ L.kKappa

  /-- The hold-mass tolerance is at least one. -/
  kHoldMass_dom1 : 1 ≤ L.kHoldMass

  /-- The older-vorticity rate bound covers `9 Cϑ / 2`. -/
  kOmRate_dom : (9 / 2) * W.Cvth ≤ L.kOmRate

  /-- The log-amplitude rate bound covers the growth coefficient and vorticity windows. -/
  kLogPRate_dom : 2 * L.kCalG * max (2 * W.CW) (max (2 * W.CWall) (W.vbar + 3 / 2)) ≤ L.kLogPRate

  /-- The older-vorticity increment covers its rate bound integrated over `CT`. -/
  kOmegaIncr_dom2 : L.kOmRate * W.CT ≤ L.kOmegaIncr

  /-- The held log-amplitude drift covers its rate bound integrated over `CT`. -/
  kLogPHold_dom2 : L.kLogPRate * W.CT ≤ L.kLogPHold

  /-- The `E2` and `E3` bound covers `10 CW Cϑ`. -/
  kE23_dom : 10 * W.CW * W.Cvth ≤ L.kE23

  /-- The `E1` bound covers `40 CW Cϑ²`. -/
  kE1_dom : 40 * W.CW * W.Cvth ^ 2 ≤ L.kE1

  /-- The strain-sum letter absorbs the lower-vorticity and angle window bounds. -/
  kSigmaSum_dom : 16 * W.Cvth ^ 2 * (W.CW + W.CWall + 1) ≤ L.kSigmaSum

  /-- The scaled strain letter covers the strain-sum letter. -/
  kSigmaEps_dom : L.kSigmaSum ≤ L.kSigmaEps

  /-- The older-gradient letter covers the tilt-window contribution `4 Cϑ + 2`. -/
  kOldGrad_dom : 4 * W.Cvth + 2 ≤ L.kOldGrad

  /-- The blend remainder collects `E1` and the amplified `E2` and `E3` errors. -/
  kF_dom : L.kE1 + 4 * (W.Cvth + 1) * L.kE23 ≤ L.kF

  /-- The frame integral letter is at least `5/2`. -/
  kD_dom : 5 / 2 ≤ L.kD

  /-- The symmetric-strain mass tolerance covers the lower-layer blend tolerance. -/
  kDsym_dom1 : L.kBlendPrev ≤ L.kDsym

  /-- The steer reduction letter absorbs the `c1` coefficient error. -/
  kRed_dom_c1 : L.kKappa * (1 + W.Cvth ^ 2) + 2 * W.Cvth ^ 2 ≤ L.kRed

  /-- The steer reduction letter absorbs the coupled gradient and kick errors in `c2`. -/
  kRed_dom_c2 : L.kEpsA + L.kKappa + L.kEpsA * L.kKappa ≤ L.kRed

  /-- The steer reduction letter absorbs twice the kick error in `c3`. -/
  kRed_dom_c3 : 2 * L.kKappa ≤ L.kRed

  /-- The steer reduction letter absorbs the kick and horizontal errors in `c4`. -/
  kRed_dom_c4 : L.kKappa + L.kE4 + L.kKappa * L.kE4 ≤ L.kRed

  /-- The steer reduction letter absorbs the kick and horizontal errors in `d3`. -/
  kRed_dom_d3 : 4 * L.kKappa + L.kE4 + 2 * L.kKappa * L.kE4 ≤ L.kRed

  /-- The steer reduction letter absorbs six times the `E2` and `E3` bound in `d1`. -/
  kRed_dom_d1 : 6 * L.kE23 ≤ L.kRed

  /-- The steer reduction letter absorbs the angle and design terms in `d2`. -/
  kRed_dom_d2 : 4 * (2 * W.Cphi + 4 * W.Cvth) ^ 2 + 32 * W.Cvth ^ 2 * (1 + P.cLam * P.H2) ≤ L.kRed

  /-- The steer reduction letter absorbs four times the older-gradient bound in `d4`. -/
  kRed_dom_d4 : 4 * L.kOldGrad ≤ L.kRed

  /-- The gradient-ratio rate covers twice the covector-length and log-amplitude rates. -/
  kARate_dom : 2 * (L.kRhoRate + L.kLogPRate) ≤ L.kARate

  /-- The growth-coefficient letter covers `1/2 + 15 Cϑ / 2`. -/
  kCalG_dom : 1 / 2 + 15 / 2 * W.Cvth ≤ L.kCalG

  /-- The logarithmic covector-length rate covers `10 CW Cϑ`. -/
  kRhoRate_dom : 10 * W.CW * W.Cvth ≤ L.kRhoRate

  /-- The older-tilt decay rate covers `20 CW Cϑ`. -/
  kVarthetaRate_dom : 20 * W.CW * W.Cvth ≤ L.kVarthetaRate

  /-- Collects the growth, blend and stage-length contributions to coefficient tails. -/
  kTail_dom : 2 * ((5 * (1 + L.kGyr / 2)) / W.zetaLo +
        W.zetaHi * (L.kBlendPrev / 2 + 3 * (P.cLam * P.H2 + 1) * (1 + L.kPhiSteer / 2)) +
        (4 + 2 * L.kStageLen) * ((1 + L.kGyr / 2) / W.zetaLo + 3 * W.zetaHi * W.Cvth)) ≤ L.kTail

  /-- The base-tilt tolerance covers the upper relative-tilt tolerance plus one. -/
  kTheta0_dom2 : 1 + L.kVarthetaHi ≤ L.kTheta0

  /-- The base-angle tolerance absorbs blend and steer contributions. -/
  kPsi_dom2 : 3 / 2 + L.kBlendPrev / 2 + (P.cLam * P.H2 + 1) * (1 + L.kPhiSteer / 2) / 2 ≤ L.kPsi

  /-- The base-tilt tolerance is at least `3/2`. -/
  kTheta0_dom : 3 / 2 ≤ L.kTheta0

  /-- The base-angle tolerance is at least `7/2`. -/
  kPsi_dom : 7 / 2 ≤ L.kPsi

  /-- The steer log-length tolerance absorbs the relative and initial length errors. -/
  kRhoSteer_dom : 8 * L.kChi + 4 * L.kChi1 ≤ L.kRhoSteer

  /-- The vertical-component tolerance absorbs length errors and steer design terms. -/
  kZeta2_dom : 2 * L.kChi + L.kChi1 + 5 * (1 + P.cLam * P.H2) ^ 2 ≤ L.kZeta2

  /-- The upper tilt tolerance absorbs the recovered steer length errors. -/
  kVarthetaHi_dom : 16 * L.kChi + 8 * L.kChi1 + 1 ≤ L.kVarthetaHi

  /-- Collects the length and design errors in the recovered steer polar angles. -/
  kPhiSteer_dom : (1 + 4 * L.kChi + 6 / (P.cLam * P.H2)) *
        (8 + 2 * (P.cLam * P.H2) + 4 * L.kChi * (P.cLam * P.H2)) +
      16 * L.kChi + 8 * L.kChi1 + 1 ≤ L.kPhiSteer

  /-- The hold-mass tolerance absorbs growth-coefficient, time and length errors. -/
  kHoldMass_dom2 : 2 * (L.kGyr + L.kTau + 2 * L.kZetaLen + 2) ≤ L.kHoldMass

  /-- The held gradient tolerance absorbs the clock and integrated gradient-rate errors. -/
  kAmpHold_dom2 : L.kClock + L.kARate * W.CT ≤ L.kAmpHold

  /-- The relative steer length tolerance leaves room for three initial length errors. -/
  kChi1_share : 3 * L.kChi1 ≤ L.kChi

  /-- The steer reduction letter covers the normalized-slope floor error. -/
  kRed_dom_vfloor : 16 * (W.Cvth + 1) * P.cLam * P.H2 ≤ L.kRed

  /-- The slope-floor reduction bound also leaves the additive margin `51`. -/
  kRed_dom_vfloor_b : 16 * (W.Cvth + 1) * P.cLam * P.H2 + 51 ≤ L.kRed

  /-- The clock gap tolerance is at least one. -/
  one_le_kClock : 1 ≤ L.kClock

  /-- The slope-tracking tolerance covers the logarithmic coefficient-rate bound. -/
  kLogCoef_le_kTrack : L.kLogCoef ≤ L.kTrack

  /-- Collects amplitude, tilt and strain errors in the sharp growth-coefficient bound. -/
  kCalGsharp_dom : L.kAmpHold + 2 * L.kVarthetaHi + L.kSigmaEps + 2 ≤ L.kCalGsharp

  /-- The growth drift letter absorbs the window contribution `88 CW Cϑ² CS`. -/
  kGrowthDrift_dom : 88 * W.CW * W.Cvth ^ 2 * W.CS ≤ L.kGrowthDrift

  /-- The length tolerance covers initial steer error and accumulated older-layer drift. -/
  kZetaLen_dom2 : max L.kChi1 (3 * (L.kRhoLand + max L.kRhoIncr (L.kRhoRate * W.CS))) ≤ L.kZetaLen

  /-- The kick tolerance covers covector drift before and during a stage. -/
  kKappa_dom2 : L.kRhoIncr + L.kRhoRate * W.CT ≤ L.kKappa

  /-- The growth-coefficient tolerance absorbs gradient error and growth drift. -/
  kGyr_dom : L.kEpsA + 2 * L.kGrowthDrift + 16 ≤ L.kGyr

  /-- The landed-gradient tolerance covers twice the initial steer length error. -/
  kAmpLand_chi1 : 2 * L.kChi1 ≤ L.kAmpLand

  /-- The initial slope tolerance absorbs the product of coefficient, mode and length errors. -/
  kV0_dom2 : (1 + L.kLogCoef) * (1 + L.kEigen) * (1 + 2 * L.kGyr) * (1 + 2 * L.kChi1) ≤ 1 + L.kV0

  /-- The coefficient-rate letter covers the growth estimate `16384 CW Cϑ²`. -/
  kLogCoef_dom : 16384 * W.CW * W.Cvth ^ 2 ≤ L.kLogCoef

  /-- The lower-vorticity steer tolerance covers twice the combined `wTLin` error. -/
  kOmegaPrev_dom2 : 2 * L.wTLin W P ≤ L.kOmegaPrev

  /-- Collects the full recovered steer error in the lower vorticity. -/
  kOmegaPrev_dom3 : 2 * (L.kBlendPrev + L.aPrevLin W + 4 * L.dKapLin W + L.kE4 + 2 * L.kChi1 +
        4 * L.wTLin W P + 6 * L.kE23 + d2Lin W P + 9 +
        P.cLam * (2 * (L.aPrevLin W + 3 * L.dKapLin W) + 12 * (L.wTLin W P + 2 * L.kE23))) ≤
      L.kOmegaPrev

  /-- Collects the full recovered steer error in the relative covector length. -/
  kChi_dom2 : 2 * (6 * (L.wTLin W P + 2 * L.kE23) + 2 * L.kChi1 + L.kBlendPrev + 3 * L.kE23 +
        (L.aPrevLin W + 4 * L.dKapLin W + L.kE4 + 2 * L.kChi1 + 4 * L.wTLin W P +
          6 * L.kE23) / 2 + d2Lin W P / 2 + 2 * (3 + P.cLam) + W.Cvth ^ 2) ≤ L.kChi

  /-- The combined blend, drift and slope letter is at least one. -/
  one_le_kDev : 1 ≤ L.kDev

  /-- The combined deviation letter covers the lower-layer blend tolerance. -/
  kDev_dom_blendPrev : L.kBlendPrev ≤ L.kDev

  /-- The combined deviation letter covers four times the growth and inner blend drift. -/
  kDev_dom_drift : 4 * (L.kGrowthDrift +
        ((L.kE23 + L.kE1) + (4 * W.Cvth + 8 * W.Cvth ^ 2) * L.kBlendPrev)) ≤ L.kDev

  /-- The combined deviation letter covers the slope-tracking error and its margin. -/
  kDev_dom_slope : 8 * (L.kLogCoef + L.kEigen + L.kGrowthDrift +
        ((L.kE23 + L.kE1) + (4 * W.Cvth + 8 * W.Cvth ^ 2) * L.kBlendPrev)) + 2 ≤ L.kDev

  /-- The growth-time tolerance absorbs drift, coefficient, mode and gradient errors. -/
  kTau_dom : 2 * (4 * L.kGrowthDrift + L.kLogCoef + L.kEigen + L.kEpsA + 26) ≤ L.kTau

  /-- The gradient-error tolerance covers the clock and accumulated older-layer drift. -/
  kEpsA_dom2 : L.kClock + 4 * L.kRhoIncr + 4 * L.kARate * W.CT ≤ L.kEpsA

  /-- The vertical-component tolerance absorbs length and squared angle errors. -/
  kZeta2_dom3 : L.kZetaLen + ((L.kTheta0 + L.kPsi) * P.sStar) ^ 2 + 5 * W.Cvth ≤ L.kZeta2

  /-- The held gradient tolerance covers the relative gradient-error tolerance. -/
  kAmpHold_dom3 : L.kEpsA ≤ L.kAmpHold

  /-- The kick tolerance covers older drift and twice the integrated log-length rate. -/
  kKappa_dom3 : L.kRhoIncr + 2 * (L.kRhoRate * W.CT) ≤ L.kKappa

  /-- The horizontal-component tolerance covers initial length and blend drift errors. -/
  kE4_dom2 : 2 * (L.kChi1 + L.kBlendDrift) ≤ L.kE4

  /-- The coefficient-rate letter absorbs the blend estimates and profile derivative bound. -/
  kLogCoef_domB : 16000 * W.CW + 1600 * L.kBlendPrev + 720 * P.H1p + 9000 * W.CW * W.Cvth ≤
      L.kLogCoef

  /-- The growing-mode tolerance absorbs blend drift, gradient error and the remainder. -/
  kEigen_domB : 2 * L.kEpsA + 4 * L.kGrowthDrift + 8 * L.blendInnerDrift W + 3 * L.kF + 8 ≤ L.kEigen

  /-- The strain-sum letter absorbs angle windows and design-profile derivative bounds. -/
  kSigmaSum_dom2 : 60 * W.CW * W.Cvth ^ 2 + 16 * W.CWall * W.Cvth * (W.Cphi + W.Cvth) +
        16 * P.H1p * (W.Cphi + 2 * W.Cvth) + 8 * P.cLam * P.H2p ≤ L.kSigmaSum

  /-- The top-vorticity steer tolerance covers the initial covector-length tolerance. -/
  kChi1_le_kVsteer : L.kChi1 ≤ L.kVsteer

  /-- The hold-mass tolerance absorbs the sharp coefficient, time and length errors. -/
  kHoldMass_dom3 : 2 * (L.kCalGsharp + L.kTau + 2 * L.kZetaLen + 2) ≤ L.kHoldMass

  /-- The tail letter absorbs the sharp coefficient bound and the blend and stage errors. -/
  kTail_dom2 : 2 * ((5 * (1 + L.kCalGsharp / 2)) / W.zetaLo +
        W.zetaHi * (L.kBlendPrev / 2 + 3 * (P.cLam * P.H2 + 1) * (1 + L.kPhiSteer / 2)) +
        (4 + 2 * L.kStageLen) * ((1 + L.kCalGsharp / 2) / W.zetaLo + 3 * W.zetaHi * W.Cvth)) ≤
      L.kTail

  /-- The growth-coefficient tolerance covers gradient, length and tilt errors in growth. -/
  kGyr_domG : 2 * L.kEpsA + 4 * L.kRhoIncr + 6 * L.kGrowthDrift + 32 * W.Cvth + 6 ≤ L.kGyr

  /-- The growth-rate tolerance covers gradient and tilt drift errors in growth. -/
  kGamma_domG : L.kEpsA + 3 * L.kGrowthDrift + 16 * W.Cvth + 3 ≤ L.kGamma

  /-- The growing-mode tolerance covers gradient, length and tilt drift errors in growth. -/
  kEigen_domG : 16 * L.kEpsA + 48 * L.kRhoIncr + 64 * L.kGrowthDrift + 256 * W.Cvth + 40 ≤ L.kEigen

  /-- The amplitude growth-rate tolerance absorbs rate and logarithmic coefficient errors. -/
  au_dom : 2 * L.kGamma + 4 * L.kLogCoef + 1 ≤ L.kGrowthRate

  /-- The stage-length tolerance covers four growth-rate errors and the margin `8`. -/
  kStageLen_domG : 4 * L.kGrowthRate + 8 ≤ L.kStageLen

  /-- The growth-rate tolerance absorbs the blend drift and coefficient errors. -/
  kGamma_domB : 5 * L.kGrowthDrift + 8 * L.blendInnerDrift W + 3 * L.kF + 2 * L.kEpsA + 6 ≤ L.kGamma

  /-- The top-vorticity tolerance absorbs the blend drift and coefficient errors. -/
  kTopPair_domB : 2 * L.kLogCoef + 5 * L.kGrowthDrift + 8 * L.blendInnerDrift W + 4 * L.kF +
        2 * L.kEpsA + 6 ≤ L.kTopPair

  /-- The stage-length tolerance covers twice the growth-time tolerance plus `2`. -/
  kStageLen_dom2 : 2 * L.kTau + 2 ≤ L.kStageLen

  /-- The top-vorticity tolerance absorbs the product of coefficient, mode and growth errors. -/
  kTopPair_domP : (1 + L.kLogCoef) * (1 + L.kEigen) * (1 + L.kGyr) ≤ 1 + L.kTopPair

  /-- Collects all coefficient, gradient, length and tilt errors in the top-vorticity bound. -/
  kTopPair_dom : 8 * L.kLogCoef + 2 * L.kEigen + 4 * L.kGyr + 6 * L.kEpsA + 24 * L.kGrowthDrift +
        12 * L.kRhoIncr + 96 * W.Cvth + 16 ≤ L.kTopPair

  /-- The older-gradient comparison constant is at least two. -/
  kOldAmp_dom : 2 ≤ L.kOldAmp

  /-- The growth-time tolerance covers twice the growth-rate tolerance. -/
  kTau_domG : 2 * L.kGrowthRate ≤ L.kTau

  /-- The second-order growth-angle tolerance covers `168 CW zetaHi CS`. -/
  kPsiG_dom : 168 * W.CW * W.zetaHi * W.CS ≤ L.kPsiG

  /-- The clock gap tolerance covers the older-gradient comparison constant. -/
  kClock_domOld : L.kOldAmp ≤ L.kClock

  /-- The global length tolerance covers four relative steer length errors. -/
  kZetaLen_dom3 : 4 * L.kChi ≤ L.kZetaLen

  /-- The landed-gradient tolerance covers landing-length and log-gain errors. -/
  kAmpLand_dom : L.kRhoLand + L.kGain ≤ L.kAmpLand

  /-- The upper tilt tolerance absorbs older drift, blend drift and steer length errors. -/
  kVarthetaHi_dom2 : 2 * (4 * (L.kRhoIncr + 2 * L.kRhoRate * W.CT) + 2 * L.blendInnerDrift W +
        4 * L.kChi + 2 * L.kGrowthDrift) + 2 ≤ L.kVarthetaHi

  /-- The tilt-floor tolerance absorbs older drift, blend drift and growth drift. -/
  kVarthetaFloor_dom2 : 2 * (L.kRhoIncr + 2 * L.kRhoRate * W.CT) + L.blendInnerDrift W +
        2 * L.kChi + 2 * L.kGrowthDrift + 2 ≤ L.kVarthetaFloor

  /-- The second-order growth-angle tolerance covers `336 CW CS`. -/
  kPsiG_dom2 : 336 * W.CW * W.CS ≤ L.kPsiG

end StageLetters

/-- The size `1/(16 Cϑ)` of the blend band of the layer below, in units of `s_m` and `σ_{m-1}`. -/
@[expose] def blendScale (W : StageWindows) : ℝ := 1 / (16 * W.Cvth)

/-- The smallness of the error sizes: 163 conditions on `ε` and `εs`, among them `εs ≤ ε`,
`εs ≤ 1/2`, and the conditions that make every recovered band of a stage box lie strictly inside its
assumed band. -/
structure SmallEnough (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ) :
    Prop where

  /-- The error size of the letters is at most the error size `ε` of Lemma S. -/
  epss_le_eps : εs ≤ ε

  /-- The stage error size `εs` is at most one half. -/
  epss_le_half : εs ≤ 1 / 2

  /-- The relative steer length error is strictly below one half. -/
  half_chi : L.kChi * εs < 1 / 2

  /-- The lower-vorticity steer error lies strictly inside the `2ε` envelope. -/
  omPrev_env : L.kOmegaPrev * εs < 2 * ε

  /-- The blend angle bound lies in the unit range for the trigonometric estimates. -/
  blend_cos : (2 * W.Cphi + 4 * W.Cvth) * εs ≤ 1

  /-- The scaled blend remainder is at most one half for the Gronwall bound. -/
  blend_gronwall : L.kF * εs ≤ 1 / 2

  /-- The recovered blend band of the layer below lies strictly inside `blendScale`. -/
  blend_strict : L.kBlendPrev * εs < blendScale W

  /-- The combined growth and blend drift is at most one half. -/
  blend_chi1 : (L.kGrowthDrift + L.kBlendDrift) * εs ≤ 1 / 2

  /-- The initial steer covector-length error is at most one half. -/
  halfChi1 : L.kChi1 * εs ≤ 1 / 2

  /-- The initial steer horizontal-component error is at most one half. -/
  halfE4 : L.kE4 * εs ≤ 1 / 2

  /-- The kick-strength error is at most one half. -/
  halfKappa : L.kKappa * εs ≤ 1 / 2

  /-- Room between the growth time and the horizon `CS / σ_{m-2}` of a later stage. -/
  reach_CS : 1 < (1 - L.kGrowthRate * εs) * (1 - εs) * W.CS

  /-- The log gain band `[1 + I0, 1 + v̄]` widened by `kGain εs` lies in `[Glo, Ghi]`. -/
  gain_window : W.Glo ≤ 1 + I0 - L.kGain * εs ∧ 1 + W.vbar + L.kGain * εs ≤ W.Ghi

  /-- The band of the new scale `σ_m²` against `N_m^β` lies in `[cSig, CSig]`. -/
  clock_window : W.cSig ≤ (1 - L.kAmpLand * εs) * Real.exp (1 + I0) ∧
      (1 + L.kClock * εs) * ((3 / 2 + L.kAmpLand * εs) * Real.exp (1 + W.vbar + L.kAmpLand * εs)) ≤
        W.CSig

  /-- The bound on the length of a later stage fits under `CS`. -/
  stage_window : (1 + L.kStageLen * εs) * (1 + 3 * εs) ≤ W.CS

  /-- The floor `1 - kZeta2 εs` of the vertical components stays above `zeta2Lo`. -/
  chart_window : W.zeta2Lo < 1 - L.kZeta2 * εs

  /-- The flow map bound of Lemma 4.4 fits under `CK`. -/
  frame_absorb : (W.zetaHi + W.zetaLo⁻¹ +
        2 * W.zetaHi * (W.zetaLo ^ 2)⁻¹ * L.kD * (1 + W.vbar + ε + L.kOmegaLand * εs) * W.CT) * εs +
      2 * W.zetaHi * (W.zetaLo ^ 2)⁻¹ * (1 / 4 + L.kDsym * εs) * (1 + εs) ≤ W.CK

  /-- The upper relative-tilt band fits below three times `Cϑ`. -/
  vth_env3 : L.kVarthetaHi * εs ≤ 3 * W.Cvth - 1

  /-- The global covector-length error is at most `ε`. -/
  zetaLen_eps : L.kZetaLen * εs ≤ ε

  /-- The lower-layer landing-vorticity error is at most `ε`. -/
  omegaLand_eps : L.kOmegaLand * εs ≤ ε

  /-- The older-layer vorticity increment error is at most `ε`. -/
  omegaIncr_eps : L.kOmegaIncr * εs ≤ ε

  /-- The older-layer logarithmic covector-length increment is at most `ε`. -/
  rhoIncr_eps : L.kRhoIncr * εs ≤ ε

  /-- The held log-amplitude drift is at most one. -/
  logPHold_eps : L.kLogPHold * εs ≤ 1

  /-- The lower-vorticity steer error is at most `ε`. -/
  omPrev_eps : L.kOmegaPrev * εs ≤ ε

  /-- The clock gap error is at most `ε`. -/
  clock_eps : L.kClock * εs ≤ ε

  /-- The held gradient error is at most `ε`. -/
  ampHold_eps : L.kAmpHold * εs ≤ ε

  /-- All three relative-tilt tolerance errors fit within `ε`. -/
  vartheta_eps : max L.kVarthetaFloor (max L.kVarthetaLand L.kVarthetaHi) * εs ≤ ε

  /-- The tilt-from-base error is at most `ε`. -/
  theta0_eps : L.kTheta0 * εs ≤ ε

  /-- The base-angle error is at most `ε`. -/
  psi_eps : L.kPsi * εs ≤ ε

  /-- Both growth-coefficient error bounds fit within `ε`. -/
  gyr_eps : max L.kGyr L.kCalG * εs ≤ ε

  /-- The combined pairwise polar-angle error fits within `ε`. -/
  phiPair_eps : 2 * (W.Cphi + 3 * W.Cvth) * εs ≤ ε

  /-- The later-stage log-gain error is at most `ε`. -/
  gain_eps : L.kGain * εs ≤ ε

  /-- The landing log-length error is at most `ε`. -/
  rhoLand_eps : L.kRhoLand * εs ≤ ε

  /-- The top-vorticity steer error is at most `ε`. -/
  vsteer_eps : L.kVsteer * εs ≤ ε

  /-- The top-vorticity error is at most `ε`. -/
  topPair_eps : L.kTopPair * εs ≤ ε

  /-- The lower-layer blend error is at most `ε`. -/
  blendPrev_eps : L.kBlendPrev * εs ≤ ε

  /-- The lower kick-strength error is at most `ε`. -/
  mu_eps : L.kMu * εs ≤ ε

  /-- The relative growth-rate error is at most `ε`. -/
  gamma_eps : L.kGamma * εs ≤ ε

  /-- The growing-mode error is at most `ε`. -/
  eigen_eps : L.kEigen * εs ≤ ε

  /-- The growing-mode tracking error is at most `ε`. -/
  track_eps : L.kTrack * εs ≤ ε

  /-- Twice the logarithmic coefficient-rate error fits within `ε`. -/
  logCoef_eps : 2 * L.kLogCoef * εs ≤ ε

  /-- The growth-time error is at most `ε`. -/
  tau_eps : L.kTau * εs ≤ ε

  /-- The hold coefficient-mass error is at most `ε`. -/
  holdMass_eps : L.kHoldMass * εs ≤ ε

  /-- Four times the scaled coefficient-tail bound fits within `ε`. -/
  tail_eps : 4 * L.kTail * εs ≤ ε

  /-- The landing feedback and core-vorticity error is at most `ε`. -/
  witness_eps : L.kWitness * εs ≤ ε

  /-- The rate, mode and tracking errors in the ramp fit within `ε`. -/
  ramp_eps : (L.kGrowthRate + L.kEigen + L.kTrack) * εs ≤ ε

  /-- The length band `[1 - kZetaLen εs, 3/2 + kZetaLen εs]` lies in `[zetaLo, zetaHi]`. -/
  zetaLen_window : W.zetaLo ≤ 1 - L.kZetaLen * εs ∧ 3 / 2 + L.kZetaLen * εs ≤ W.zetaHi

  /-- The gradient floor `1 - kZetaLen εs` after the hit stays above `cA`. -/
  cA_window : W.cA ≤ 1 - L.kZetaLen * εs

  /-- The exponent of the amplitude bound of Step H (vi), without its `ε`, is at most `Ghi`. -/
  theta_window : 1 + W.vbar + (L.kGain + L.kGainAll + L.kBlendGain) * εs ≤ W.Ghi

  /-- The vorticity band of an older layer lies in `[cW, CW]` times `σ_j`. -/
  omega_window : W.cW ≤ 1 / 3 - max L.kWitness (L.kOmegaLand + L.kOmegaIncr) * εs ∧
      1 + W.vbar + (L.kOmegaLand + L.kOmegaIncr) * εs ≤ W.CW

  /-- The band of the relative tilt lies in `[cϑ, Cϑ]` times the stage tilt. -/
  vartheta_window : W.cvth ≤ 2 / 3 - max L.kVarthetaFloor L.kVarthetaLand * εs ∧
      1 + L.kVarthetaHi * εs ≤ W.Cvth

  /-- The band of the log gain during the steer lies in `[GallLo, GallHi]`. -/
  gainAll_window : W.GallLo ≤ 1 - L.kGainAll * εs ∧ 1 + W.vbar + L.kGainAll * εs ≤ W.GallHi

  /-- With `phi_window`, the steer bound on `|φ_{m-1}|` fits under `(Cphi + Cϑ) ϖ_m`. -/
  phiPrev_window : 1 + L.kPhiSteer * εs ≤ W.Cvth

  /-- The tail mass `4 kTail εs` fits under `Ctl`. -/
  tail_window : 4 * L.kTail * εs ≤ W.Ctl

  /-- The steer bound on `|φ_m|` fits under `Cphi ϖ_m`. -/
  phi_window : P.cLam * P.H2 * (1 + L.kPhiSteer * εs) ≤ W.Cphi

  /-- The steer band of the vorticity of the layer below fits under `CWall σ_{m-1}`. -/
  omegaAll_window : 1 + P.cLam + L.kOmegaPrev * εs ≤ W.CWall

  /-- The bounds on `|Ω_m|` in the steer and in growth fit under `COmHat`. -/
  topPair_window : W.cv * (1 + L.kVsteer * εs) ≤ W.COmHat ∧ 1 + L.kTopPair * εs ≤ W.COmHat

  /-- The coefficient masses of the blend and the steer fit under `Cst`. -/
  steerMass_window : 4 + P.cLam + P.Lambda1⁻¹ + (1 + P.cLam) * L.kSteerMass * εs ≤ W.Cst

  /-- The later-hold coefficient-mass bound fits under `Ch`. -/
  holdMass_window : (1 + L.kHoldMass * εs) * εs ≤ W.Ch

  /-- The band of `ψ` around `s*` stays below `ψ₊`. -/
  psi_window : (1 + L.kPsi * εs) * P.sStar ≤ P.psiPlus ∧ L.kPsi * εs ≤ 1

  /-- The relative base-angle error is at most one. -/
  psi_tol : L.kPsi * εs ≤ 1

  /-- The relative steer length error is at most `ε`. -/
  chi_eps : L.kChi * εs ≤ ε

  /-- The bands of `log |ζ|` fit in `[-rhoMinus, rhoPlus]`. -/
  rho_window : Real.log (3 / 2) + (L.kRhoLand + L.kRhoIncr + L.kRhoSteer) * εs ≤ W.rhoPlus ∧
      (L.kRhoLand + L.kRhoSteer) * εs ≤ W.rhoMinus

  /-- The coefficient mass of the first hold fits under `Ch`. -/
  holdMass1_window : (1 + L.kHoldMass * εs) * Real.sin P.sStar ≤ W.Ch

  /-- The held gradient error lies strictly inside the `2ε` envelope. -/
  ampHold_env : L.kAmpHold * εs < 2 * ε

  /-- The combined older log-length and log-amplitude drift is at most one. -/
  rhoLogP_small : (L.kRhoIncr + L.kLogPHold) * εs ≤ 1

  /-- The clock gap error is at most one. -/
  clock_small : L.kClock * εs ≤ 1

  /-- The relative-tilt landing error is at most `2/3`. -/
  vthLand_small : L.kVarthetaLand * εs ≤ 2 / 3

  /-- Twice the integrated older-tilt rate error is at most one. -/
  vthRate_small : 2 * L.kVarthetaRate * W.CT * εs ≤ 1

  /-- The integrated `E2`, `E3` and growth-coefficient error is at most one. -/
  epsA_small : (L.kE23 * W.CS + 4 * L.kCalG * W.CWall * W.CS) * εs ≤ 1

  /-- The stage error size `εs` is at most one. -/
  epss_le_one : εs ≤ 1

  /-- The landing-vorticity error is at most one sixth. -/
  omLand_small : L.kOmegaLand * εs ≤ 1 / 6

  /-- The older-vorticity band lies strictly below twice its window cap. -/
  om_env : 1 + W.vbar + (L.kOmegaLand + L.kOmegaIncr) * εs < 2 * W.CW

  /-- Eight times the polar-angle error is bounded by the lower tilt-window constant. -/
  oldTilt_neg : 8 * (W.Cphi + W.Cvth) * εs ≤ W.cvth

  /-- The initial horizontal-component error is at most one. -/
  red_e4 : L.kE4 * εs ≤ 1

  /-- The integrated covector-length and log-amplitude rate error is at most one. -/
  aLin_small : (L.kRhoRate + L.kLogPRate) * W.CT * εs ≤ 1

  /-- The relative gradient error is at most one. -/
  epsA_one : L.kEpsA * εs ≤ 1

  /-- The combined growth, time and length error in the hold mass is at most one. -/
  holdMass_small : (L.kGyr + L.kTau + 2 * L.kZetaLen + 2) * εs ≤ 1

  /-- The landing log-length error is strictly below one half. -/
  rhoLand_half : L.kRhoLand * εs < 1 / 2

  /-- The lower vertical-component factor remains positive. -/
  zeta2_pos : L.kZeta2 * εs < 1

  /-- The scaled older-gradient contribution is at most one. -/
  oldGrad_one : L.kOldGrad * εs ≤ 1

  /-- The normalized slope-floor error is at most one half. -/
  vfloor_eps : 16 * (W.Cvth + 1) * P.cLam * P.H2 * εs ≤ 1 / 2

  /-- The lower edge of the growing-mode band lies above `1 - 2ε`. -/
  slope_lo : 1 - 2 * ε < (1 - L.kLogCoef * εs) * (1 - L.kEigen * εs)

  /-- The upper edge of the growing-mode band lies below `1 + 2ε`. -/
  slope_hi : (1 + L.kLogCoef * εs) * (1 + L.kEigen * εs) < 1 + 2 * ε

  /-- The steer model coefficient error is at most one eighth. -/
  kRed_eighth : L.kRed * εs ≤ 1 / 8

  /-- Twenty times the scaled older-gradient contribution is at most one. -/
  oldGrad_small : 20 * L.kOldGrad * εs ≤ 1

  /-- The design and strain-sum contribution to the base-angle rate is at most one. -/
  psidot_small : (P.cLam * (P.H1p + P.H2p + 1) + L.kSigmaSum) * εs ≤ 1

  /-- The relative gradient error is strictly below one half. -/
  epsA_half : 2 * L.kEpsA * εs < 1

  /-- The combined landing, growth and blend tilt errors fit within `ε`. -/
  vth_real : (L.kVarthetaFloor + L.kVarthetaHi + L.kGrowthDrift + L.kBlendDrift) * εs ≤ ε

  /-- The old covector log-length band fits within the logarithmic length windows. -/
  rho_old_env : L.kRhoLand * εs ≤ -Real.log W.zetaLo ∧
      Real.log (3 / 2) + (L.kRhoLand + L.kRhoRate * W.CT) * εs ≤ Real.log W.zetaHi

  /-- The top covector log-length band fits within the logarithmic length windows. -/
  rho_top_env : 2 * L.kChi * εs ≤ -Real.log W.zetaLo ∧
      Real.log (3 / 2) + L.kChi * εs ≤ Real.log W.zetaHi

  /-- Both recovered steer polar-angle bounds fit within their angle windows. -/
  phi_steer_env : P.cLam * P.H2 + L.kPhiSteer * εs ≤ W.Cphi ∧
      P.cLam * P.H2 + (L.kPhiSteer + L.kVarthetaHi) * εs ≤ W.Cphi + W.Cvth

  /-- The growth-time error fits within half the `ε` envelope. -/
  hit_env : L.kTau * εs ≤ ε / 2

  /-- The rate, tracking and mode errors in the growth phase fit within `ε`. -/
  growth_env : (L.kGamma + L.kTrack + L.kEigen) * εs ≤ ε

  /-- The steer bound on the normalized slope fits under `(1 + ε) cv`. -/
  vsteer_env : max W.vbar (P.cLam - 1 / 2) + L.kVsteer * εs ≤ (1 + ε) * W.cv

  /-- The blend and steer coefficient masses fit under `Cst`. -/
  stmass_env : 4 + P.cLam + P.Lambda1⁻¹ + L.kSteerMass * εs ≤ W.Cst

  /-- The basic polar-angle error `3εs` fits within `2ε`. -/
  phi1_eps : 3 * εs ≤ 2 * ε

  /-- The sharp growth-coefficient error is at most `ε`. -/
  calG_eps : L.kCalGsharp * εs ≤ ε

  /-- The recovered lower-gradient tolerance remains strictly below one. -/
  aPrevTol_small : 2 * L.kEpsA * εs + 4 * L.kARate * W.CT * εs < 1

  /-- The model error `(1 + kRed + kChi1 + kW0 + kV0) εs` of the steer is at most `1/2`. -/
  box_half : (1 + L.kRed + L.kChi1 + L.kW0 + L.kV0) * εs ≤ 1 / 2

  /-- The held log-amplitude drift weighted by `sStar` fits within `ε`. -/
  logPHold_eps1 : L.kLogPHold * εs * P.sStar ≤ ε

  /-- The accumulated landing and older covector-length error is at most one half. -/
  zetaLen_small : (L.kRhoLand + max L.kRhoIncr (L.kRhoRate * W.CS)) * εs ≤ 1 / 2

  /-- The relative gradient error is at most one quarter. -/
  epsA_quarter : 4 * L.kEpsA * εs ≤ 1

  /-- The growth band of `|ζ_m|` stays above `zetaLo`. -/
  zetaLo_growth : W.zetaLo < 1 - L.kGrowthDrift * εs

  /-- The growth band of `|ζ_m|` stays below `zetaHi`. -/
  zetaHi_growth : 1 + 2 * L.kGrowthDrift * εs < W.zetaHi

  /-- The doubled base-angle band fits below `psiPlus` with unit relative error. -/
  psi_window2 : (1 + 2 * L.kPsi * εs) * P.sStar ≤ P.psiPlus ∧ 2 * L.kPsi * εs ≤ 1

  /-- The held-gradient tail weighted by `CSig` fits under `cSig`. -/
  tail_clock : 2 * (1 + L.kAmpHold * εs) * εs * W.CSig ≤ W.cSig

  /-- The relative gradient error is at most `ε`. -/
  epsA_eps : L.kEpsA * εs ≤ ε

  /-- Four integrated gradient-ratio rate errors fit within `ε`. -/
  aRate_eps : 4 * L.kARate * W.CT * εs ≤ ε

  /-- The recovered lower-gradient tolerance is at most one half. -/
  aPrevTol_half : 2 * L.kEpsA * εs + 4 * L.kARate * W.CT * εs ≤ 1 / 2

  /-- The growth-time and stage-size corrections fit in the spare `CS` horizon. -/
  tau_room : 2 * (1 + L.kTau) * εs + 6 * εs ≤ W.CS - 1

  /-- The combined steer length and vorticity recovery error is at most one eighth. -/
  chiW_small : (L.aPrevLin W + L.dKapLin W + StageLetters.d2Lin W P + L.kE4 + L.kChi1 +
        4 * L.wTLin W P + 6 * L.kE23 + W.Cvth ^ 2 + L.kEpsA + L.kARate * W.CT) * εs ≤ 1 / 8

  /-- Twice the accumulated older log-length drift during the steer is at most one half. -/
  rhoSteer_small : 2 * (L.kRhoIncr + 2 * (L.kRhoRate * W.CT)) * εs ≤ 1 / 2

  /-- The gradient-error budget during the steer is at most one quarter. -/
  aSteer_small : (L.kEpsA + L.kARate * W.CT) * εs ≤ 1 / 4

  /-- The combined blend, drift and slope tolerance remains strictly below one. -/
  dev_small : L.kDev * εs < 1

  /-- Leaves the numerator margin needed for the growing-mode lower bound. -/
  floor_num : εs * (3 + 2 * (L.kAmpHold * εs)) <
      (1 - L.kEpsA * εs) * (1 - L.kGrowthDrift * εs) * (2 / Real.pi)

  /-- Twice the recovered lower-layer blend tolerance fits strictly inside `blendScale`. -/
  blend_strict2 : 2 * L.kBlendPrev * εs < blendScale W

  /-- The older-layer logarithmic covector-length increment is at most one half. -/
  rhoIncr_half : 2 * L.kRhoIncr * εs ≤ 1

  /-- Twice the clock and accumulated gradient-drift error is at most one. -/
  ladder_small : 2 * (L.kClock + 4 * L.kRhoIncr + L.kARate * W.CT) * εs ≤ 1

  /-- The relative steer length error is at most one quarter. -/
  quarter_chi : L.kChi * εs ≤ 1 / 4

  /-- The relative growth-coefficient error is at most one half. -/
  gyr_small : L.kGyr * εs ≤ 1 / 2

  /-- The growth-time error is at most one quarter. -/
  tau_small : L.kTau * εs ≤ 1 / 4

  /-- The drifted lower length band stays above `zetaLo`. -/
  zetaLo_room : W.zetaLo ≤ (1 - L.kZetaLen * εs) * Real.exp (-(36 * W.CW * W.Cvth * W.CS * εs))

  /-- The drifted upper length band stays below `zetaHi`. -/
  zetaHi_room : (3 / 2 + L.kZetaLen * εs) * Real.exp (36 * W.CW * W.Cvth * W.CS * εs) ≤ W.zetaHi

  /-- The drifted length and angle bands preserve the vertical-component window. -/
  zeta2Lo_room : W.zeta2Lo ≤ (1 - L.kZetaLen * εs) * Real.exp (-(36 * W.CW * W.Cvth * W.CS * εs)) *
        Real.cos ((2 * W.Cphi + 5 * W.Cvth) * εs)

  /-- The top-layer angle bound preserves the vertical floor supplied by `zetaLo`. -/
  zeta2Lo_room_top : W.zeta2Lo ≤ W.zetaLo * Real.cos ((2 * W.Cphi + 4 * W.Cvth) * εs)

  /-- The blend-rate error budget is at most one eighth. -/
  blend_rate_small : (2 + ((L.kE23 + L.kE1) + (4 * W.Cvth + 8 * W.Cvth ^ 2) * L.kBlendPrev)) * εs ≤
      1 / 8

  /-- The angle bound used to preserve the vertical chart stays within one radian. -/
  zeta_room_arg : (2 * W.Cphi + 5 * W.Cvth) * εs ≤ 1

  /-- The post-hit log-gain error is at most one. -/
  gainAll_small : L.kGainAll * εs ≤ 1

  /-- The relative-tilt floor error is strictly below one sixth. -/
  varthetaFloor_sixth : 6 * L.kVarthetaFloor * εs < 1

  /-- The corrected growth-time upper bound fits inside the reduced `CS` horizon. -/
  taMax_fit : 1 + L.kTau * εs + (2 + εs) * εs ≤ W.CS * (1 - εs)

  /-- The clock and held-gradient errors leave a quarter-unit top-vorticity margin. -/
  omTop_room : (L.kClock + 4 * L.kRhoIncr) * εs + 2 * εs * (3 + 2 * L.kAmpHold * εs) ≤ 3 / 4

  /-- The clock, coefficient and growth-drift ramp error budget is at most one quarter. -/
  ramp_small : (2 * (L.kClock + 4 * L.kRhoIncr) + L.kLogCoef + L.kEigen + 4 * L.kGrowthDrift + 8) *
        εs ≤ 1 / 4

  /-- The stage error size `εs` is at most `1/28`. -/
  eps_28th : 28 * εs ≤ 1

  /-- The held gradient error is at most one quarter. -/
  ampHold_quarter : L.kAmpHold * εs ≤ 1 / 4

  /-- The growth, blend and remainder errors in the tilt floor are at most one quarter. -/
  tiltfloor_small : (L.kGrowthDrift + 2 * L.blendInnerDrift W + 3 * L.kF) * εs ≤ 1 / 4

  /-- The scaled steer dip coefficient is at most one. -/
  dipB_small : 32 / Real.pi * (4 * W.Cvth + 1 / 2) * εs ≤ 1

  /-- The global covector-length error is at most one half. -/
  zetaLen_half : L.kZetaLen * εs ≤ 1 / 2

  /-- The growth band `[1 - k εs, 1 + 2 k εs]` of `|ζ_m|`, `k = kGrowthDrift`, nests strictly in
  `[1/2, 2]`. -/
  growthDrift_half : 2 * L.kGrowthDrift * εs < 1

  /-- The sharp coefficient, time and length error in the hold mass is at most one. -/
  holdMass_small2 : (L.kCalGsharp + L.kTau + 2 * L.kZetaLen + 2) * εs ≤ 1

  /-- The combined growth-exponent error budget is at most one eighth. -/
  gexp_small : (L.kEpsA + 6 * L.kRhoIncr + 7 * L.kGrowthDrift + 16 * W.Cvth + 4) * εs ≤ 1 / 8

  /-- The relative growth-rate error is at most one half. -/
  gamma_half : L.kGamma * εs ≤ 1 / 2

  /-- Six growth-rate errors fit in the unit budget for the hit-time estimate. -/
  hit_prod1 : 6 * L.kGrowthRate * εs ≤ 1

  /-- The enlarged growth-rate error fits in the unit hit-time budget. -/
  hit_prod2 : (4 * L.kGrowthRate + 8) * εs ≤ 1

  /-- The growth-rate timing correction fits within half the spare `CS` horizon. -/
  hit_fit : (2 * L.kGrowthRate + 3) * εs ≤ (W.CS - 1) / 2

  /-- The combined top-vorticity error budget is at most one quarter. -/
  topPair_small : (4 * L.kLogCoef + 6 * L.kEpsA + 24 * L.kGrowthDrift + 12 * L.kRhoIncr +
        96 * W.Cvth + 16) * εs ≤ 1 / 4

  /-- The quadratic growth-box norm error remains in the unit budget. -/
  normG_room : 168 * W.CW * W.zetaHi * W.CS * εs ^ 2 ≤ 1

  /-- The older-amplitude and growth-angle errors share the unit growth-box budget. -/
  thetaG_room : (56 * W.CW * W.Cvth + 2 * L.kAmpHold) * εs ≤ 1

  /-- The second-order growth-angle correction is at most one eighth. -/
  psiG_small : L.kPsiG * εs * εs ≤ 1 / 8

  /-- The growth-corrected base-angle band fits below `psiPlus` with unit relative error. -/
  psi_window3 : (1 + 2 * ((L.kPsi + L.kPsiG * εs) * εs)) * P.sStar ≤ P.psiPlus ∧
      2 * ((L.kPsi + L.kPsiG * εs) * εs) ≤ 1

  /-- The combined gradient and blend error in the recovered cap is at most `1/20`. -/
  rbcap_small : (2 * L.kEpsA + 2 * L.blendInnerDrift W + L.kGyr + L.kGrowthDrift + 4) * εs ≤ 1 / 20

  /-- The relative steer length error is at most `1/16`. -/
  chi_16th : 16 * L.kChi * εs ≤ 1

  /-- The recovered top relative-tilt error budget is at most one quarter. -/
  vthTop_small : (4 * (L.kRhoIncr + 2 * L.kRhoRate * W.CT) + 2 * L.blendInnerDrift W + 4 * L.kChi +
        2 * L.kGrowthDrift + 2 + W.Cvth ^ 2) * εs ≤ 1 / 4

  /-- The global covector-length error is at most one quarter. -/
  zetaLen_quarter : L.kZetaLen * εs ≤ 1 / 4

  /-- The top length band leaves room for blend drift inside the length windows. -/
  rbc_len_top_room : W.zetaLo * Real.exp (2 * L.blendInnerDrift W * εs) ≤ 1 - L.kGrowthDrift * εs ∧
      (1 + 2 * (L.kGrowthDrift * εs)) * Real.exp (2 * L.blendInnerDrift W * εs) ≤ W.zetaHi

  /-- The squared tilt-window constant times `εs` is at most one. -/
  cvth_sq_small : W.Cvth * W.Cvth * εs ≤ 1

  /-- The older-layer chart floor stays strictly above one quarter. -/
  zeta2C_room_quarter : 1 / 4 < (1 - L.kZetaLen * εs) *
        Real.exp (-(36 * W.CW * W.Cvth * W.CS * εs)) * Real.cos ((2 * W.Cphi + 5 * W.Cvth) * εs)

  /-- The top-layer chart floor stays strictly above one quarter. -/
  zeta2C_room_top_quarter : 1 / 4 < 1 / 2 * Real.cos ((2 * W.Cphi + 4 * W.Cvth) * εs)

  /-- The vertical-component tolerance error is at most one half. -/
  zeta2_half : L.kZeta2 * εs ≤ 1 / 2

  /-- The drifted lower length band of an older covector stays above one half. -/
  rbc_len_old_lo : 1 / 2 ≤ (1 - L.kZetaLen * εs) * Real.exp (-(36 * W.CW * W.Cvth * W.CS * εs))

  /-- The drifted upper length band of an older covector fits below two. -/
  rbc_len_old_hi : (3 / 2 + L.kZetaLen * εs) * Real.exp (36 * W.CW * W.Cvth * W.CS * εs) ≤ 2

  /-- The drifted lower band for the previous covector length stays above one half. -/
  lenPrev_lo : 1 / 2 ≤ (1 - L.kZetaLen * εs) *
        Real.exp (-(2 * (L.kRhoIncr + 2 * L.kRhoRate * W.CT) * εs))

  /-- The drifted upper band for the previous covector length fits below two. -/
  lenPrev_hi : (3 / 2 + L.kZetaLen * εs) *
        Real.exp (2 * (L.kRhoIncr + 2 * L.kRhoRate * W.CT) * εs) ≤ 2

/-- `C` holds for all data under the standing hypotheses of Lemma S: valid windows and letters
that dominate an admissible design compatible with the windows,
`0 < ε ≤ min (min (1 / 4) s_*) C_tl`, `0 < εs`, and both error sizes small enough. -/
@[expose] def ForallStanding
    (C : StageWindows → StageLetters → DesignParams → ℝ → ℝ → ℝ → (ℕ → ℕ) → Prop) : Prop :=
  ∀ (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs N1 : ℝ) (k : ℕ → ℕ),
    W.Valid → L.Valid → L.Dominates W P → P.Admissible → P.Compatible W →
    0 < ε → ε ≤ min (min (1 / 4) P.sStar) W.Ctl → 0 < εs → SmallEnough W L P ε εs →
    C W L P ε εs N1 k

/-- For valid windows, an admissible compatible design, valid dominating stage letters and every
`ε > 0` there is a cap `εs₀ > 0` such that `SmallEnough` holds for every `0 < εs ≤ εs₀`. -/
@[expose] def SmallEnoughInhabited : Prop :=
  ∀ W : StageWindows, W.Valid → ∀ P : DesignParams, P.Admissible → P.Compatible W →
    ∀ L : StageLetters, L.Valid → L.Dominates W P → ∀ ε : ℝ, 0 < ε →
      ∃ εs₀ : ℝ, 0 < εs₀ ∧ ∀ εs : ℝ, 0 < εs → εs ≤ εs₀ → SmallEnough W L P ε εs

end StageAnalysis

end AffineCore
