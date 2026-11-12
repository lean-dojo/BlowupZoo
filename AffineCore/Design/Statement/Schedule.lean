/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Main
public import AffineCore.Design.Statement.Datum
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
# The design letters and the schedule

We define `DesignParams`, the nineteen letters of a design for Theorem 1: the datum `A0` and `chi0`,
the profiles `F`, `fBump`, `H`, `eta`, `eta2` and `phi0`, and a few sizes and bounds. Its range
`DesignParams.Admissible` lists in forty-one clauses what the proof asks of them. The exponents that
are not letters, `beta`, `suppExp`, `gaugeExpN`, `gaugeExpLog`, `seedSlack`, `thetaStarExp` and
`levelGainExp`, are fixed here once.

The schedule turns a design, the first frequency `N1` and the derivative counts `k` into the data of
every stage: the tower exponents `Q`, the frequencies `N` with `N_{m+2} = N_{m+1} ^ Q_{m+2}`, the
tube sizes `ell`, the gauge `gaugePi` of Theorem A, the seed `thetaSeed`, the log gain `logGain`,
and the tilt, rates and kick range (`stageTilt`, `stageRate`, `steerRate`, `steerRange`) that
`Protocol.scheduleOf` hands to each stage.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

/-- A function on the plane is radial when it takes equal values at points of equal norm. -/
@[expose] def IsRadial (g : R2 → ℝ) : Prop := ∀ x y : R2, ‖x‖ = ‖y‖ → g x = g y

/-- The exponent `β = 1/8` of the gradient scale: stage `m` leaves a temperature gradient of order
`N_m ^ β`. -/
@[expose] def beta : ℝ := 1 / 8

/-- The exponent `3` of the core radius: the tube of stage `m + 2` has size `N_{m+1} ^ (-3)`. -/
@[expose] def suppExp : ℝ := 3

/-- The power `4` of `N_{m-1}` in the gauge `Π_m = N_{m-1} ^ 4 (log N_m) ^ 10` of Theorem A. -/
@[expose] def gaugeExpN : ℕ := 4

/-- The power `10` of `log N_m` in the gauge `Π_m` of Theorem A. -/
@[expose] def gaugeExpLog : ℕ := 10

/-- The slack `6` in the seed amplitude `-N_m ^ (-(k_m + 6))` of a new layer. -/
@[expose] def seedSlack : ℝ := 6

/-- The exponent `7/8` of the amplitude cap `C_Θ N_m ^ (-7/8)` and of the level gain. -/
@[expose] def thetaStarExp : ℝ := 7 / 8

/-- The power `5` of the gauge in the level gain `Π_m ^ 5 N_m ^ (-7/8)`. -/
@[expose] def levelGainExp : ℕ := 5

/-- The nineteen letters of a design. None of them carries a value: the range `Admissible` lists
what the proof asks of them, and `AdmissibleInhabited` asks that the range be nonempty. -/
structure DesignParams where

  /-- The amplitude `A₀` of the datum, whose temperature has gradient `-A₀ e₁` at the origin. -/
  A0 : ℝ

  /-- The radial cutoff `χ₀` of the datum. -/
  chi0 : R2 → ℝ

  /-- A radius `R₀` whose open ball holds the support of `χ₀`. -/
  R0 : ℝ

  /-- The half width `s₀` of the interval on which the profile `F` is the identity. -/
  s0 : ℝ

  /-- The wave profile that replaces the sine of the datum during the first unit of time. -/
  F : ℝ → ℝ

  /-- The envelope bump `f` that cuts each layer off to its tube. -/
  fBump : R2 → ℝ

  /-- The stream function profile of the stirring: the base stream function is `ψ'(t) H`. -/
  H : R2 → ℝ

  /-- The radius `R_H` of a ball that holds the support of `H`. -/
  RH : ℝ

  /-- The smooth step `η` in time. It runs the swap of the profile, the time ramp of each layer, the
  blend and the turn of the covector in each steer phase. -/
  eta : ℝ → ℝ

  /-- The bump `η₂` of mass one that shapes the kick at the end of each steer phase. -/
  eta2 : ℝ → ℝ

  /-- A radial bump of mass one on the ball of radius `1/2`, the bump of the right inverse
  `Planar.Rc` of the curl that builds the velocity force. -/
  phi0 : R2 → ℝ

  /-- The constant `C_cell` that sets the first tube size `ℓ₁ = s₀ / (C_cell N₀)`. -/
  Cell : ℝ

  /-- The tilt `s_*` of the first layer. -/
  sStar : ℝ

  /-- The offset `q₀` of the tower exponents `Q_m = q₀ + m`. -/
  q0 : ℕ

  /-- A bound `H₂` on `|η₂|`. -/
  H2 : ℝ

  /-- A bound `H₁'` on `|η'|`. -/
  H1p : ℝ

  /-- A bound `H₂'` on `|η₂'|`. -/
  H2p : ℝ

  /-- The factor `c_Λ` of the kick range: the largest kick searched at a stage is `c_Λ Λ sin s`. -/
  cLam : ℝ

  /-- The steering rate `Λ₁` of the first stage. -/
  Lambda1 : ℝ

namespace DesignParams

/-- The gradient scale `σ₀ = √A₀` of the base. -/
@[expose] def sigma0 (P : DesignParams) : ℝ := Real.sqrt P.A0

/-- The frequency `N₀ = ⌈√A₀ / 2⌉` of the datum, as a real number. -/
@[expose] def N0 (P : DesignParams) : ℝ := (datumN0 P.A0 : ℝ)

/-- The radius `R_H + 2` of an open ball around the closed ball of radius `R_H` that holds the
forces. -/
@[expose] def RF (P : DesignParams) : ℝ := P.RH + 2

/-- The range of the design letters, forty-one clauses. Most say that a profile is smooth, radial,
supported in a ball or simple near the origin. `F_linear` makes the base exactly linear in its
strip, and `H_core` makes the stirring a rigid rotation on the ball of radius `R₀ + 1`. -/
structure Admissible (P : DesignParams) : Prop where

  /-- The datum amplitude A₀ is at least one. -/
  one_le_A0 : 1 ≤ P.A0

  /-- `χ₀` is a radial cutoff in the sense of the published statement: smooth, compactly supported,
  radial and equal to `1` on the ball of radius `2`. -/
  chi0_cutoff : IsRadialCutoff P.chi0

  /-- The support radius R₀ is strictly larger than the radius-two cutoff core. -/
  two_lt_R0 : 2 < P.R0

  /-- The closed support of χ₀ lies in the open ball of radius R₀. -/
  chi0_support : tsupport P.chi0 ⊆ Metric.ball (0 : R2) P.R0

  /-- The half-width s₀ of the linear strip is positive. -/
  s0_pos : 0 < P.s0

  /-- The linear strip has half-width less than one. -/
  s0_lt_one : P.s0 < 1

  /-- The periodic wave profile F is smooth on the real line. -/
  F_smooth : ContDiff ℝ ∞ P.F

  /-- The profile is odd, which keeps the base temperature odd in `x`. -/
  F_odd : ∀ s : ℝ, P.F (-s) = -P.F s

  /-- The wave profile F has period 2π. -/
  F_periodic : Function.Periodic P.F (2 * π)

  /-- The profile is exactly the identity on `|s| ≤ s₀`, which makes the base exactly linear in its
  strip. -/
  F_linear : ∀ s : ℝ, |s| ≤ P.s0 → P.F s = s

  /-- The tube envelope is smooth on the plane. -/
  fBump_smooth : ContDiff ℝ ∞ P.fBump

  /-- The tube envelope depends only on distance from the origin. -/
  fBump_radial : IsRadial P.fBump

  /-- The tube envelope takes values in [0, 1] everywhere. -/
  fBump_range : ∀ x : R2, 0 ≤ P.fBump x ∧ P.fBump x ≤ 1

  /-- The envelope equals `1` on the ball of radius `1/2`, the flat core of every tube. -/
  fBump_core : ∀ x : R2, ‖x‖ < 1 / 2 → P.fBump x = 1

  /-- The envelope vanishes outside the unit ball, so a layer lives in its tube. -/
  fBump_support : tsupport P.fBump ⊆ Metric.ball (0 : R2) 1

  /-- The stirring stream-function profile H is smooth on the plane. -/
  H_smooth : ContDiff ℝ ∞ P.H

  /-- The stirring profile H depends only on distance from the origin. -/
  H_radial : IsRadial P.H

  /-- `H = |x|²/2` on the ball of radius `R₀ + 1`, so the stirring is a rigid rotation there. -/
  H_core : ∀ x : R2, ‖x‖ < P.R0 + 1 → P.H x = ‖x‖ ^ 2 / 2

  /-- The closed support of H lies in the open ball of radius RH. -/
  H_support : tsupport P.H ⊆ Metric.ball (0 : R2) P.RH

  /-- The time step η is smooth on the real line. -/
  eta_smooth : ContDiff ℝ ∞ P.eta

  /-- The time step η is nondecreasing. -/
  eta_mono : Monotone P.eta

  /-- The time step η vanishes at every time t ≤ 0. -/
  eta_zero : ∀ t : ℝ, t ≤ 0 → P.eta t = 0

  /-- The time step η equals one at every time t ≥ 1. -/
  eta_one : ∀ t : ℝ, 1 ≤ t → P.eta t = 1

  /-- The kick bump η₂ is smooth on the real line. -/
  eta2_smooth : ContDiff ℝ ∞ P.eta2

  /-- The kick bump η₂ is nonnegative everywhere. -/
  eta2_nonneg : ∀ y : ℝ, 0 ≤ P.eta2 y

  /-- The kick bump lives in the open unit interval, so the kick acts only in the last `1/Λ` of the
  steer clock. -/
  eta2_support : tsupport P.eta2 ⊆ Ioo 0 1

  /-- The kick bump has mass one, which fixes the total push of the kick. -/
  eta2_integral : ∫ y : ℝ, P.eta2 y = 1

  /-- The constant H₂ bounds the absolute value of the kick bump everywhere. -/
  eta2_bound : ∀ y : ℝ, |P.eta2 y| ≤ P.H2

  /-- The kick-height bound H₂ is at least one. -/
  one_le_H2 : 1 ≤ P.H2

  /-- The constant H₁′ bounds the absolute derivative of the time step everywhere. -/
  eta_deriv_bound : ∀ t : ℝ, |deriv P.eta t| ≤ P.H1p

  /-- The constant H₂′ bounds the absolute derivative of the kick bump everywhere. -/
  eta2_deriv_bound : ∀ y : ℝ, |deriv P.eta2 y| ≤ P.H2p

  /-- The curl-inverse bump φ₀ is smooth on the plane. -/
  phi0_smooth : ContDiff ℝ ∞ P.phi0

  /-- The curl-inverse bump φ₀ depends only on distance from the origin. -/
  phi0_radial : IsRadial P.phi0

  /-- The closed support of φ₀ lies in the open ball of radius 1/2. -/
  phi0_support : tsupport P.phi0 ⊆ Metric.ball (0 : R2) (1 / 2)

  /-- `φ₀` has mass one. The Bogovskii operator `B` built from it then satisfies
  `div (B E) = E - (∫ E) φ₀`. -/
  phi0_integral : ∫ x : R2, P.phi0 x = 1

  /-- `C_cell ≥ 4`, which keeps the first tube `ℓ₁ = s₀ / (C_cell N₀)` below `1/4`. -/
  four_le_Cell : 4 ≤ P.Cell

  /-- `q₀ ≥ 200`, so the tower exponent `Q_3` of the first largeness condition is at least `203`. -/
  q0_large : 200 ≤ P.q0

  /-- The first-layer planting tilt s_* is positive. -/
  sStar_pos : 0 < P.sStar

  /-- The first-layer planting tilt s_* is less than one. -/
  sStar_lt_one : P.sStar < 1

  /-- The multiplier c_Λ of the searched kick range is positive. -/
  cLam_pos : 0 < P.cLam

  /-- The first-stage steering rate Λ₁ is positive. -/
  Lambda1_pos : 0 < P.Lambda1

/-- The letter `z₊ = c_Λ Λ₁ H₂ sin s_*`, the largest first-stage kick times the bound `H₂` of its
bump. -/
@[expose] def zPlus (P : DesignParams) : ℝ := P.cLam * P.Lambda1 * P.H2 * Real.sin P.sStar

/-- The bound `ψ₊ = s_* + (6/5) z₊` on the stirring angle `|ψ|` that Lemma S proves. -/
@[expose] def psiPlus (P : DesignParams) : ℝ := P.sStar + 6 / 5 * P.zPlus

/-- The constant `4 c_Λ` of the first-stage steer bound `|Ω₁| ≤ 4 c_Λ N₁ |Θ₁| / σ₀` of Lemma S. -/
@[expose] def cv1 (P : DesignParams) : ℝ := 4 * P.cLam

/-- The bound `C_ψ = 1 + 2 max(1, σ₀) s_*² (H₁' + c_Λ Λ₁² H₂')` on the stirring rate `|ψ'|` that
Lemma S proves. -/
@[expose] def Cpsi (P : DesignParams) : ℝ :=
  1 + 2 * max 1 P.sigma0 * P.sStar ^ 2 * (P.H1p + P.cLam * P.Lambda1 ^ 2 * P.H2p)

/-- Some design satisfies `Admissible`, so the design range is not empty. -/
@[expose] def AdmissibleInhabited : Prop := ∃ P : DesignParams, P.Admissible

end DesignParams

/-- The tower exponent `Q_m = q₀ + m` of stage `m`. -/
@[expose] def Q (P : DesignParams) (m : ℕ) : ℕ := P.q0 + m

/-- The frequency tower: `N₀` from the datum, the free first frequency `N₁`, and
`N_{m+2} = N_{m+1} ^ Q_{m+2}`, so that `log N_n = log N₁ ∏_{j=2}^{n} Q_j`. -/
@[expose] def N (P : DesignParams) (N1 : ℝ) : ℕ → ℝ
  | 0 => P.N0
  | 1 => N1
  | (m + 2) => N P N1 (m + 1) ^ Q P (m + 2)

/-- The tube sizes: `ℓ₁ = s₀ / (C_cell N₀)` for the first layer and `ℓ_{m+2} = N_{m+1} ^ (-3)`
afterwards, with the unused value `ℓ₀ = 0`. -/
@[expose] def ell (P : DesignParams) (N1 : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => P.s0 / (P.Cell * P.N0)
  | (m + 2) => (N P N1 (m + 1)) ^ (-suppExp)

/-- The gauge `Π_{m+1} = N_m ^ 4 (log N_{m+1}) ^ 10` of Theorem A, with `Π₀ = 0`. Each time
derivative of a quantity of stage `m` costs one factor `Π_m`. -/
@[expose] def gaugePi (P : DesignParams) (N1 : ℝ) : ℕ → ℝ
  | 0 => 0
  | (m + 1) => N P N1 m ^ gaugeExpN * Real.log (N P N1 (m + 1)) ^ gaugeExpLog

/-- Derivative counts `k` are admissible when `k_m ≤ Q_m / 120` at every stage `m ≥ 1`. -/
@[expose]
def KAdmissible (P : DesignParams) (k : ℕ → ℕ) : Prop := ∀ m : ℕ, 1 ≤ m → k m ≤ Q P m / 120

/-- The derivative count of stage `m` chosen from master thresholds `K`: the largest `j ≤ Q_m / 120`
with `K j ≤ log N_m`, or `0` if there is none. -/
@[expose] def kOfMaster (P : DesignParams) (N1 : ℝ) (K : ℕ → ℝ) (m : ℕ) : ℕ :=
  Nat.findGreatest (fun j ↦ K j ≤ Real.log (N P N1 m)) (Q P m / 120)

/-- The number `2 k_m + 8` of levels in the cascade of layer `m`. -/
@[expose] def J (k : ℕ → ℕ) (m : ℕ) : ℕ := 2 * k m + 8

/-- The seed `-N_m ^ (-(k_m + 6))`, the temperature amplitude with which layer `m` is planted. -/
@[expose] def thetaSeed (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) : ℝ :=
  -((N P N1 m) ^ (-((k m : ℝ) + seedSlack)))

/-- The log gain `L_m = (k_m + 5 + β) log N_m` of stage `m`, the logarithm of the ratio between the
target `N_m ^ (β - 1)` and the size of the seed. -/
@[expose] def logGain (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) : ℝ :=
  ((k m : ℝ) + 5 + beta) * Real.log (N P N1 m)

/-- The cap `C_Θ N_m ^ (-7/8)` on the temperature amplitude `|Θ_m|` of layer `m`. -/
@[expose] def thetaStar (P : DesignParams) (N1 : ℝ) (CTheta : ℝ) (m : ℕ) : ℝ :=
  CTheta * (N P N1 m) ^ (-thetaStarExp)

/-- The level gain `δ_m = Π_m ^ 5 N_m ^ (-7/8)`. In the cascade of layer `m` the bound on level `j`
carries the factor `δ_m ^ j`. -/
@[expose] def levelGain (P : DesignParams) (N1 : ℝ) (m : ℕ) : ℝ :=
  gaugePi P N1 m ^ levelGainExp * (N P N1 m) ^ (-thetaStarExp)

/-- The planting tilt `s_m` of stage `m` from its log gain `L` and the two previous gradient scales
`σ''` and `σ'`: `s_*` for `m ≤ 1` and `L σ'' / σ'` afterwards. -/
@[expose] def stageTilt (P : DesignParams) (m : ℕ) (L σ'' σ' : ℝ) : ℝ :=
  if m ≤ 1 then P.sStar else L * σ'' / σ'

/-- The growth rate `Γ_m = σ' sin s_m` of stage `m`, which sets its clock. -/
@[expose] def stageRate (P : DesignParams) (m : ℕ) (L σ'' σ' : ℝ) : ℝ :=
  σ' * Real.sin (stageTilt P m L σ'' σ')

/-- The steering rate `Λ_m` of stage `m`: `Λ₁` for `m ≤ 1` and the log gain `L` afterwards. -/
@[expose] def steerRate (P : DesignParams) (m : ℕ) (L : ℝ) : ℝ := if m ≤ 1 then P.Lambda1 else L

/-- The largest kick strength searched at stage `m`: `c_Λ Λ₁ sin s_*` for `m ≤ 1` and
`c_Λ L sin s_m` afterwards. -/
@[expose] def steerRange (P : DesignParams) (m : ℕ) (L σ'' σ' : ℝ) : ℝ :=
  if m ≤
    1 then P.cLam * P.Lambda1 * Real.sin P.sStar else P.cLam * L * Real.sin (stageTilt P m L σ'' σ')

/-- The tilt amplitude `ϖ_m` of stage `m`: `c_Λ Λ₁ s_*` for `m ≤ 1` and `L s_m` afterwards. -/
@[expose] def tiltAmplitude (P : DesignParams) (m : ℕ) (L σ'' σ' : ℝ) : ℝ :=
  if m ≤ 1 then P.cLam * P.Lambda1 * P.sStar else L * stageTilt P m L σ'' σ'

end AffineCore
