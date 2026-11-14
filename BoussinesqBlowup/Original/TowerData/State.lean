/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.Objects
public import BoussinesqBlowup.Original.Layer.Force.InsertionLeak
public import BoussinesqBlowup.TowerData.Schedule
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Tower data and the state of a stage

Defines `TowerData`, the record of a whole construction: base parameters, layer parameters,
parking times `t k`, manoeuvre starts, the stirrer angle `ψ`, the chosen hump lengths and every
layer with its phase and propagators. From it come the quantities the proof tracks at the origin:
the amplitudes `Theta` and `Omega`, the gradient size `Agrad` and its parked value `Aflat`, the
clock, the wave angles `phiAng`, `tauTilt`, `delta`, and the stage time `varsigma`.

`StateCore` and `StateRed` list what a tower has achieved by stage `k` (parked parent, landed
clocks and angles, the gap law instances, the stage lengths). `StatePDE` adds, for every built
layer, its kinematic recipe, its layer and propagator bounds and the record of its birth, and
`State` is the conjunction. It is the induction hypothesis of Theorem H.

## The step: the tower data

The fourth step of the construction defines the tower, the record of a whole construction, and
the propositions about it that the later steps prove and use: the state at a stage, the schedule
of the stages, the frequency thresholds, the analytic rows and the stage runs. The step proves
the facts about these definitions that need no estimate of the layers.

### Main definitions of the step

* `BoussinesqBlowup.Tower.TowerData`: the base parameters, the layer parameters, the parking times
  `t k`, the manoeuvre starts, the stirrer angle, the hump lengths and every layer with its phase
  and propagators, and the quantities read at the origin (`Theta`, `Omega`, `Agrad`, `Aflat`).
* `BoussinesqBlowup.Tower.TowerData.BaseOK`: the conditions that fix the base layer.
* `BoussinesqBlowup.Tower.BackgroundGaugeRows`, `BoussinesqBlowup.Tower.TaylorRows`,
  `BoussinesqBlowup.Tower.R1primeRow` and `BoussinesqBlowup.Tower.CrossRow`: the analytic rows,
  bounds on the jets of a background from the jets of the layers below it, on the site jets and on
  the cross shear of a layer.
* `BoussinesqBlowup.Tower.Schedule.GapLaw`: the gap law that the stage ratios obey.
* `BoussinesqBlowup.Tower.NStar`: the frequency threshold above which every layer estimate holds.
* `BoussinesqBlowup.Tower.TowerData.IsStageRun` and `BoussinesqBlowup.Tower.IsPartialRun`: a
  complete and a partial run of a stage for the scheme `BoussinesqBlowup.Tower.flatScheme`, and
  `BoussinesqBlowup.Tower.StageRecords`, the records the bootstrap of a stage carries.
* `BoussinesqBlowup.SolutionConstruction.Escalation.Esc` and
  `BoussinesqBlowup.SolutionConstruction.Escalation.HalvingRule`: the escalation condition, and
  the rule that halves `β` whenever the condition holds for the halved value.

### Main results of the step

* `BoussinesqBlowup.Tower.Schedule.steer_small` and `BoussinesqBlowup.Tower.Schedule.tail_time_le`:
  under the gap law the steering constants from layer `3` on are at most `1e-3` and decrease, and
  stages from the second on with lengths at most `1.2 frakA (n - 1) ^ (-1/2)` take at most `0.06`
  in total.
* `BoussinesqBlowup.Tower.thr4_spec` and `BoussinesqBlowup.Tower.absExplicit_eventually`: `NStar`
  is above the thresholds of the layer estimates, and the explicit inequalities in `N` hold for all
  large `N`.
* `BoussinesqBlowup.SolutionConstruction.Escalation.esc_gap` and
  `BoussinesqBlowup.SolutionConstruction.Escalation.beta_tendsto_zero`: the escalation condition
  and the growth record of a stage give the next instance of the gap law, and under the gap law
  and the halving rule `β → 0` and `m0 β → ∞`.
* `BoussinesqBlowup.Tower.sum_fTheta_eq` and `BoussinesqBlowup.Tower.sum_fOmega_eq`: the residuals
  of the layers telescope into the Boussinesq residual of their partial sum.
* `BoussinesqBlowup.Tower.isPartialRun_of_isStageRun`: a complete run of stage `k` is a partial
  run up to every time of `[t k, t' (k + 1)]`.
* `BoussinesqBlowup.Tower.TowerData.H2_additive_evaluation`: the transport Jacobian of a layer is
  bounded by the stretch of a transported covector plus the integrated strain of the model
  gradient `BoussinesqBlowup.Tower.classMGradient`.

### How the step works

The tower is data, not a solution: it lists all layers at once, and the propositions on it say
how far a construction has come. The schedule is explicit in the stage ratios, and its bounds
are inequalities between real numbers. A layer depends only on its kinematic data and its
background on the interval in question, so runs that agree up to a time agree in every field up
to that time. The ledger is an algebraic identity of the residuals.

### Place in the proof

The step uses the layers (`BoussinesqBlowup/Layer/`), the reduced system
(`BoussinesqBlowup/ReducedSystem/`) for the windows and dressings, and the background
`BoussinesqBlowup.Fan`. Every later step states its results with these definitions: the tower
estimates prove the analytic rows, the stage step and the tower build towers in the state of each
stage, and the solution sums the layers of a finished tower.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- Parameters of the base layer: its frequency `N0`, its gradient size `A0` and the length
`L1free` of the free growth of layer 1 in units of `1 / sqrt (κ A0)`. -/
structure BaseParams where
  /-- The base frequency. -/
  N0 : ℝ
  /-- The base gradient size. -/
  A0 : ℝ
  /-- The free growth length of layer 1. -/
  firstFreeLength : ℝ
  /-- The base frequency is positive. -/
  N0_pos : 0 < N0
  /-- The base amplitude is at least `1`. -/
  A0_ge : 1 ≤ A0
  /-- The free window length is positive. -/
  firstFreeLength_pos : 0 < firstFreeLength

namespace BaseParams
/-- The temperature amplitude `-A0 / N0` of the base plane wave. -/
@[expose] def Theta0 (b : BaseParams) : ℝ := -(b.A0 / b.N0)
end BaseParams

/-- The record of a tower construction. Layer `m` enters at `t (m - 1)` and parks at `t m`, its
manoeuvre starts at `manStart m`, and its temperature, vorticity and velocity are `θL m`, `omL m`
and `uL m`, with phase `X m`, transport Jacobian `Phi m` and amplitude propagator `Rhat m`. -/
structure TowerData (κ : ℝ) (Pr : Profiles) where
  /-- The base parameters. -/
  base : BaseParams
  /-- The parameters of each layer. -/
  P : ℕ → LayerParams
  /-- The parking times. -/
  t : ℕ → ℝ
  /-- The manoeuvre start of each layer. -/
  manStart : ℕ → ℝ
  /-- The stirrer angle. -/
  ψ : ℝ → ℝ
  /-- The hump length chosen for each stage. -/
  Dsel : ℕ → ℝ
  /-- The temperature of each layer. -/
  θL : ℕ → ℝ → R2 → ℝ
  /-- The vorticity of each layer. -/
  omL : ℕ → ℝ → R2 → ℝ
  /-- The velocity of each layer. -/
  uL : ℕ → ℝ → R2 → R2
  /-- The phase of each layer. -/
  X : ℕ → ℝ → R2 → ℝ
  /-- The two-time transport Jacobian of each layer. -/
  Phi : ℕ → ℝ → ℝ → (R2 →L[ℝ] R2)
  /-- The two-time amplitude propagator of each layer. -/
  Rhat : ℕ → ℝ → ℝ → (R2 →L[ℝ] R2)

namespace TowerData

variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- The relative slack `1e-5` allowed on the summed increment bounds of `StateRed`. -/
@[expose] def ηrel : ℝ := 1e-5
/-- The absolute slack `1e-6` allowed on the summed gradient increments of `StateRed`. -/
@[expose] def ηabs : ℝ := 1e-6

/-- The supremum of the parking times, the blowup time of the tower. -/
@[expose] def Tstar : ℝ := ⨆ k, T.t k
/-- The entry time of layer `m`, the parking time `t (m - 1)` of its parent. -/
@[expose] def tIn (m : ℕ) : ℝ := T.t (m - 1)
/-- Stage `k`, the time interval `[t k, t (k + 1)]`. -/
@[expose] def I (k : ℕ) : Set ℝ := Icc (T.t k) (T.t (k + 1))

/-- The stirrer velocity `ψ'(t) ∇^⊥H`. -/
@[expose] def uSt (t' : ℝ) (x : R2) : R2 := deriv T.ψ t' • perpGrad Pr.H x
/-- The stirrer vorticity `ψ'(t) ΔH`. -/
@[expose] def omSt (t' : ℝ) (x : R2) : ℝ := deriv T.ψ t' * Layer.lap Pr.H x
/-- The background velocity of layer `m`: the stirrer plus the velocities of layers `0` to
`m - 1`. -/
@[expose] def Ult (m : ℕ) (t' : ℝ) (x : R2) : R2 := T.uSt t' x + ∑ i ∈ Finset.range m, T.uL i t' x
/-- The background temperature of layer `m`, the sum of the temperatures of layers `0` to
`m - 1`. -/
@[expose] def Thlt (m : ℕ) (t' : ℝ) (x : R2) : ℝ := ∑ i ∈ Finset.range m, T.θL i t' x
/-- The background vorticity of layer `m`: the stirrer plus the vorticities of layers `0` to
`m - 1`. -/
@[expose] def Omlt (m : ℕ) (t' : ℝ) (x : R2) : ℝ := T.omSt t' x + ∑ i ∈ Finset.range m, T.omL i t' x
/-- The frame angle of the background of layer `m`: zero for `m ≤ 1`, and otherwise the angle of
the parent's phase gradient at the origin at entry, less `π / 2`. -/
@[expose] def frameAt (m : ℕ) : ℝ :=
  if m ≤ 1 then T.ψ (T.tIn m) - T.ψ (T.tIn m)
  else Complex.arg (⟨pd 0 (T.X (m - 1) (T.tIn m)) 0, pd 1 (T.X (m - 1) (T.tIn m)) 0⟩ : ℂ) -
        Real.pi / 2
/-- The flag of the initial wave direction `e₁' - Xin • e₂'` in the background of layer `m`: `0`
for `m ≤ 1` and `1` otherwise. -/
@[expose] def entryXOf (m : ℕ) : ℝ := if m ≤ 1 then 0 else 1
/-- The background of layer `m` on `[tIn m, τ']`, its fields frozen at their value at `τ'` after
that time. -/
@[expose] def bg (m : ℕ) (τ' : ℝ) : Background :=
  ⟨T.tIn m, τ', fun t ↦ T.ψ (min t τ'), fun t ↦ T.Ult m (min t τ'), fun t ↦ T.Thlt m (min t τ'),
    fun t ↦ T.Omlt m (min t τ'), T.frameAt m, entryXOf m,
    by unfold entryXOf; split <;> simp⟩
/-- The temperature gradient at the origin of the background of layer `m`. -/
@[expose] def Glt (m : ℕ) (t' : ℝ) : R2 := (T.bg m t').G t'
/-- The velocity gradient at the origin of the background of layer `m`. -/
@[expose] def Dlt (m : ℕ) (t' : ℝ) : R2 →L[ℝ] R2 := (T.bg m t').D t'

/-- The unit frequency wave vector of layer `m`: the gradient of its phase at the origin, and the
vertical frame vector `frameE2 ψ` for the base. -/
@[expose] def xiN (m : ℕ) (t' : ℝ) : R2 :=
  if m = 0 then frameE2 (T.ψ t')
  else (pd 0 (T.X m t') 0) • e 0 + (pd 1 (T.X m t') 0) • e 1
/-- The frequency of layer `m`, `N0` for the base and `(P m).N` otherwise. -/
@[expose] def N (m : ℕ) : ℝ := if m = 0 then T.base.N0 else (T.P m).N
/-- The wave vector `N m • xiN m` of layer `m`. -/
@[expose] def xi (m : ℕ) (t' : ℝ) : R2 := T.N m • T.xiN m t'
/-- The ramp factor of layer `m`, the profile `wb` at `N (m - 1) (t - tIn m)`, which switches the
layer on just after entry. -/
@[expose] def ramp (m : ℕ) (t' : ℝ) : ℝ := Pr.wb (T.N (m - 1) * (t' - T.tIn m))
/-- The growth of layer `m`, the first entry of its amplitude propagator from entry time. -/
@[expose] def growth (m : ℕ) (t' : ℝ) : ℝ := T.Rhat m t' (T.tIn m) (e 0) 0
/-- The second entry of the amplitude propagator of layer `m` from entry time, the one that
carries its vorticity. -/
@[expose] def whatD (m : ℕ) (t' : ℝ) : ℝ := T.Rhat m t' (T.tIn m) (e 0) 1
/-- The sign `-1` of the amplitudes of the built layers. -/
@[expose] def sgnAmp : ℝ := -1
/-- The temperature amplitude of layer `m`: `Theta0` for the base, and otherwise the ramp times the
seed amplitude times the growth, with the sign `sgnAmp`. -/
@[expose] def Theta (m : ℕ) (t' : ℝ) : ℝ :=
  if m = 0 then T.base.Theta0 else sgnAmp * (T.ramp m t' * (T.P m).thetaSeed * T.growth m t')
/-- The vorticity amplitude of the base, `κ A0 ∫_0^t sin ψ`, the torque of the tilted base
temperature integrated in time. -/
@[expose] def Om0 (t' : ℝ) : ℝ := κ * T.base.A0 * ∫ τ in (0 : ℝ)..t', Real.sin (T.ψ τ)
/-- The flat value of layer `m`, the size of its background temperature gradient at entry. -/
@[expose] def Aflat4 (m : ℕ) : ℝ := ‖T.Glt m (T.tIn m)‖
/-- The vorticity scale `N m sqrt (κ / Aflat4 m)` of layer `m`. -/
@[expose] def nu (m : ℕ) : ℝ := T.N m * Real.sqrt (κ / T.Aflat4 m)
/-- The vorticity amplitude of layer `m` at the origin: `Om0` for the base, and otherwise `nu m`
times the ramp, the seed amplitude and `whatD`, with the sign `sgnAmp`. -/
@[expose] def Omega (m : ℕ) (t' : ℝ) : ℝ :=
  if m = 0 then T.Om0 t' else sgnAmp * (T.nu m * (T.ramp m t' * (T.P m).thetaSeed * T.whatD m t'))
/-- The temperature gradient size `|Theta m| |xi m|` of layer `m`. -/
@[expose] def Agrad (m : ℕ) (t' : ℝ) : ℝ := |T.Theta m t'| * ‖T.xi m t'‖
/-- The gradient size of layer `m` at its parking time `t m`. -/
@[expose] def Aflat (m : ℕ) : ℝ := T.Agrad m (T.t m)
/-- The rate `sqrt (κ Agrad)` of layer `m` at the end `t (m + 1)` of the stage after it parks. -/
@[expose] def sigmaS2 (m : ℕ) : ℝ := Real.sqrt (κ * T.Agrad m (T.t (m + 1)))
/-- The clock of layer `m`, its vorticity amplitude divided by `sigmaS2 m`. -/
@[expose] def clock (m : ℕ) (t' : ℝ) : ℝ := T.Omega m t' / T.sigmaS2 m
/-- The unit frequency wave vector of layer `m` as a complex number. -/
@[expose] def zc (m : ℕ) (t' : ℝ) : ℂ := ⟨T.xiN m t' 0, T.xiN m t' 1⟩
/-- The angle of the wave vector of layer `m`. -/
@[expose] def phiAng (m : ℕ) (t' : ℝ) : ℝ := Complex.arg (T.zc m t')
/-- The tilt of layer `m`, the angle of its wave vector measured from the vertical. -/
@[expose] def tauTilt (m : ℕ) (t' : ℝ) : ℝ := Complex.arg (T.zc m t' * (starRingEnd ℂ) Complex.I)
/-- The angle from the wave vector of layer `m + 1` to that of layer `m`. -/
@[expose]
def delta (m : ℕ) (t' : ℝ) : ℝ := Complex.arg (T.zc m t' * (starRingEnd ℂ) (T.zc (m + 1) t'))

/-- The strain felt by layer `m` between `s` and `t`, the time integral of `∑_{i<m} |Omega i|`. -/
@[expose] def strain (m : ℕ) (s t' : ℝ) : ℝ := ∫ τ in s..t', ∑ i ∈ Finset.range m, |T.Omega i τ|

/-- The natural rate `sqrt (κ Aflat m)` of a parked layer. -/
@[expose] def sigmaFlat (m : ℕ) : ℝ := Real.sqrt (κ * T.Aflat m)
/-- The scaled flat value `κ Aflat i`. -/
@[expose] def frakA (i : ℕ) : ℝ := κ * T.Aflat i
/-- The stage ratio `Aflat i / Aflat (i - 1)` of consecutive flat values. -/
@[expose] def rho (i : ℕ) : ℝ := T.Aflat i / T.Aflat (i - 1)
/-- The steering constant of layer `m` stored in its parameters. -/
@[expose] def steer (m : ℕ) : ℝ := (T.P m).steer
/-- The scheduled steering constant `Schedule.steerR` of layer `m`, computed from `frakA` and
`rho`. -/
@[expose] def steerSched (m : ℕ) : ℝ := Schedule.steerR T.frakA T.rho m
/-- The tilt size `ψ0` of the manoeuvre that builds layer `m`. -/
@[expose] def psi0 (m : ℕ) : ℝ := (T.P m).psi0
/-- The stage time `1.09 frakA (k - 1)^(-1/2) + 3.8 / steerSched (k + 1) · frakA k^(-1/6)`, the free
part plus the manoeuvre of stage `k` (equation (9.4) of the book). -/
@[expose] def varsigma (k' : ℕ) : ℝ :=
  1.09 * T.frakA (k' - 1) ^ (-(1 / 2 : ℝ)) + 3.8 * (T.steerSched (k' + 1))⁻¹ *
    T.frakA k' ^ (-(1 / 6 : ℝ))
/-- The bound on how much the clock of layer `m` can move during stage `k'`. -/
@[expose]
def incrC (m k' : ℕ) : ℝ := 0.356 * T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ) * T.varsigma k'
/-- The bound on how much the log gradient size of layer `m` can move during stage `k'`. -/
@[expose] def incrA (m k' : ℕ) : ℝ :=
  if m = 0 then 0 else 0.945 * T.steer m * T.frakA (m - 1) ^ (1 / 6 : ℝ) * T.varsigma k'
/-- The rate constant of the angle increments of layer `m`, from the steering of layers `m` and
`m + 1`. -/
@[expose] def qIncr (m : ℕ) : ℝ :=
  0.93 * T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ) +
    (if m = 0 then 0 else 1.91 * T.steer m * T.frakA (m - 1) ^ (1 / 6 : ℝ))
/-- The bound `qIncr m · varsigma k'` on how much the angle `delta m` can move during stage `k'`. -/
@[expose] def incrDelta (m k' : ℕ) : ℝ := T.qIncr m * T.varsigma k'
/-- The bound on how much the log temperature amplitude of layer `m` can move during stage `k'`. -/
@[expose] def incrTheta (m k' : ℕ) : ℝ :=
  if m =
    0 then
    0 else
     1.1 * T.steer m * T.frakA (m - 1) ^ (1 / 6 : ℝ) * T.rho m ^ (-(1 / 2 : ℝ)) * T.varsigma k'
/-- The bound on the strain that layer `m` accumulates during stage `k'`. -/
@[expose] def incrLambda (m k' : ℕ) : ℝ := 2.621 * Real.sqrt (T.frakA (m - 1)) * T.varsigma k'
/-- The sweep separation of stage `k`, the parent's landed clock scaled by
`frakA (k - 1)^(1/3) rho k^(-1/6) / steerSched (k + 1)`. -/
@[expose] def sweepSep (k : ℕ) : ℝ :=
  T.clock (k - 1) (T.t k) * T.frakA (k - 1) ^ (1 / 3 : ℝ) * T.rho k ^ (-(1 / 6 : ℝ)) /
    T.steerSched (k + 1)

/-- The facts of `StateRed` that the planar and the ring towers state in the same form. -/
structure StateCore (k : ℕ) : Prop where
  /-- The stage index is at least `1`. -/
  hk : 1 ≤ k
  /-- The first stage starts at time `0`. -/
  t_zero : T.t 0 = 0
  /-- The parking times increase up to stage `k`. -/
  t_mono : StrictMonoOn T.t {i | i ≤ k}
  /-- Each manoeuvre starts strictly inside its stage. -/
  man_mem : ∀ m, 1 ≤ m → m ≤ k → T.manStart m ∈ Ioo (T.t (m - 1)) (T.t m)
  /-- At `t k` the older layers have positive vorticity and the parent is parked. -/
  S1_sign : (∀ i, i < k → 0 < T.Omega i (T.t k)) ∧ T.Omega k (T.t k) = 0
  /-- At `t k` the parent's wave vector is vertical. -/
  S1_vertical : T.phiAng k (T.t k) = Real.pi / 2
  /-- At `t k` the older wave vectors are ordered and lie within `π / 2` of the base. -/
  S1_order : ∀ i, i < k → 0 < T.delta i (T.t k) ∧
    Complex.arg (T.zc 0 (T.t k) * (starRingEnd ℂ) (T.zc k (T.t k))) < Real.pi / 2
  /-- Every earlier layer ended its stage with its clock in `[2.12, 2.42]`. -/
  S2_land : ∀ m, m < k → T.clock m (T.t (m + 1)) ∈ Icc (2.12 : ℝ) 2.42
  /-- Every earlier layer ended its stage at an angle in `[0.175, 0.311] · psi0` to its child. -/
  S3_land : ∀ m, m < k →
    T.delta m (T.t (m + 1)) ∈ Icc (0.175 * T.psi0 (m + 1)) (0.311 * T.psi0 (m + 1))
  /-- The angles to the children decrease up to `1e-4 psi0` after landing. -/
  S3_mono : ∀ m, m < k → ∀ t' ∈ Icc (T.t (m + 1)) (T.t k), ∀ t'' ∈ Icc (T.t (m + 1)) t',
    T.delta m t' ≤ T.delta m t'' + 1e-4 * T.psi0 (m + 1)
  /-- The flat values are positive. -/
  Aflat_pos : ∀ m, m ≤ k → 0 < T.Aflat m
  /-- Each temperature amplitude is nonzero at its parking time. -/
  Theta_ne : ∀ m, m ≤ k → T.Theta m (T.t m) ≠ 0
  /-- The stretch of each parked wave vector lies in `[3.2, 5.7] / psi0`. -/
  W3_stretch : ∀ m, 1 ≤ m → m ≤ k → T.psi0 m * ‖T.xiN m (T.t m)‖ ∈ Icc (3.2 : ℝ) 5.7
  /-- Wave vectors do not shrink after parking, up to the factor `exp 1e-6`. -/
  stretch_mono : ∀ m, 1 ≤ m → m ≤ k → ∀ s ∈ Icc (T.t m) (T.t k), ∀ u ∈ Icc s (T.t k),
    ‖T.xi m s‖ ≤ Real.exp 1e-6 * ‖T.xi m u‖
  /-- Each layer uses the scheduled steering and the parent units at its manoeuvre start. -/
  sched : ∀ m, 1 ≤ m → m ≤ k → (T.P m).steer = T.steerSched m ∧
    (T.P m).aPrev = κ * T.Agrad (m - 1) (T.manStart m)
  /-- Each layer's ramp is over before it parks. -/
  ramp_end : ∀ m, 1 ≤ m → m ≤ k → T.tIn m + (T.N (m - 1))⁻¹ ≤ T.t m
  /-- The parent's tilt is zero before the next manoeuvre and at most `1.35 psi0` after it
  starts. -/
  lever_tilt : ∀ m, m + 1 ≤ k → ∀ t' ∈ Icc (T.t m) (T.t (m + 1)),
    (t' ≤ T.manStart (m + 1) → T.tauTilt m t' = 0) ∧
    (T.manStart (m + 1) ≤ t' → |T.tauTilt m t'| ≤ 1.35 * T.psi0 (m + 1))
  /-- The bound on the stirrer angle by the summed scheduled tilts. -/
  S9_sup : ∀ t' ∈ Icc 0 (T.t k), |T.ψ t'| ≤ 1 / 4 + ∑ j ∈ Finset.Icc 1 k,
    2 * (T.steerSched j * T.frakA (j - 1) ^ (-(1 / 3 : ℝ)))
  /-- Every stage ratio is at least `1e10`. -/
  S7_rho : ∀ i, 1 ≤ i → i ≤ k → (1e10 : ℝ) ≤ T.rho i
  /-- The first stage ratio is at least `2.8e23` at the base normalisation. -/
  S7_rho1 : (2.8e23 : ℝ) * (κ * T.base.A0 / 1e5) ^ 2 ≤ T.rho 1
  /-- The gap law instances up to stage `k`. -/
  S7_gap : ∀ i, 2 ≤ i → i ≤ k →
    Real.exp 67 * T.frakA (i - 1) ^ (2.5 + 3.17 * ((i : ℝ) - 2)) ≤ T.rho i
  /-- The base satisfies `κ A0 ≥ 1e5`. -/
  S7_base : (1e5 : ℝ) ≤ κ * T.base.A0
  /-- The sweep separation and the parent's clock at `t k` are small. -/
  S7_sweep : T.sweepSep k ≤ 0.05 ∧ T.clock (k - 1) (T.t k) ≤ 2.76
  /-- The frequency gauge: each new frequency is large compared with the stage ratio and the older
  frequencies. -/
  S7_gauge : ∀ n, 1 ≤ n → n + 1 ≤ k →
    5.07 * (T.P (n + 1)).β * T.rho n ^ (1 / 2 : ℝ) ≤ Real.log (T.N (n + 1)) ∧
    T.N n ≤ (Real.log (T.N (n + 1)) / (2 * (T.P (n + 1)).β)) ^ (4 / (T.P n).β) ∧
    T.frakA n ≤ (Real.log (T.N (n + 1)) / (5 * (T.P (n + 1)).β)) ^ (3.1 : ℝ) ∧
    2 * Real.log (T.N n) ≤ Real.log (T.N (n + 1))
  /-- The stirrer angle is smooth up to `t k`. -/
  S9_smooth : ContDiffOn ℝ ∞ T.ψ (Icc 0 (T.t k))
  /-- The stirrer turns at speed at most `1`. -/
  S9_vel : ∀ t' ∈ Icc 0 (T.t k), |derivWithin T.ψ (Icc 0 (T.t k)) t'| ≤ 1
  /-- The stirrer starts at rest. -/
  S9_rest : T.ψ 0 = 0 ∧ derivWithin T.ψ (Icc 0 (T.t k)) 0 = 0
  /-- The base vorticity stays at most `3.3 sqrt (κ A0)`. -/
  abs_Om0_le : ∀ t' ∈ Icc 0 (T.t k), |T.Om0 t'| ≤ 3.3 * Real.sqrt (κ * T.base.A0)
  /-- Each stage from the first on lasts at most `exp 0.0022 · varsigma`. -/
  lengths : ∀ j, 1 ≤ j → j + 1 ≤ k → T.t (j + 1) - T.t j ≤ Real.exp 0.0022 * T.varsigma j
  /-- The base stage ends within `3.8 / (psi0 1 sqrt (κ A0))` of its manoeuvre start. -/
  dur1 : T.t 1 - T.manStart 1 ≤ 3.8 / (T.psi0 1 * Real.sqrt (κ * T.base.A0))
  /-- Each later manoeuvre lasts at most `3.8 / (psi0 sigmaFlat)`. -/
  man_dur : ∀ m, 1 ≤ m → m + 1 ≤ k → T.t (m + 1) - T.manStart (m + 1) ≤
    3.8 / (T.psi0 (m + 1) * T.sigmaFlat m)
  /-- The values of `β` are positive, at most `1 / 80`, and each is a power of two times every later
  one. -/
  beta_dyadic : ∀ i j, 1 ≤ i → i ≤ j → j ≤ k →
    0 < (T.P i).β ∧ (T.P i).β ≤ 1 / 80 ∧ ∃ h : ℕ, (T.P i).β = 2 ^ h * (T.P j).β

/-- The base size bound `S7_base` of a state, `1e5 ≤ κ A₀` with `A₀ ≥ 1`, makes `κ` positive. -/
theorem StateCore.kappa_pos {T : TowerData κ Pr} {k : ℕ} (hS : T.StateCore k) : 0 < κ := by
  have h := hS.S7_base
  have hA0 := T.base.A0_ge
  by_contra hn
  push Not at hn
  have : κ * T.base.A0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn (by linarith)
  linarith

/-- What a tower has achieved by stage `k`: `StateCore` together with the summed increment bounds
on the clocks, angles, gradient sizes, amplitudes and strains of the layers already built. -/
structure StateRed (k : ℕ) : Prop extends T.StateCore k where
  /-- The clock of an older layer grows by at most `(1 + η) ∑ incrC` since its parking. -/
  S2_incr : ∀ m, m < k → ∀ t' ∈ Icc (T.t (m + 1)) (T.t k),
    0 ≤ T.clock m t' - T.clock m (T.t (m + 1)) ∧
    T.clock m t' - T.clock m (T.t (m + 1)) ≤
      (1 + ηrel) * ∑ k' ∈ Finset.Ico (m + 1) k, T.incrC m k'
  /-- The relative angle of an older layer stays above its lower band. -/
  S3_lower : ∀ m, m < k → ∀ t' ∈ Icc (T.t (m + 1)) (T.t k),
    (0.175 * Real.exp (-(0.008 * (1 + 1e-5))) - 0.9725e-4) * T.psi0 (m + 1) ≤ T.delta m t'
  /-- The gradient amplitude stays within `e^{-1e-6}` and `e^{(1 + η) ∑ incrA + η_abs}` of flat. -/
  S4_grad : ∀ m, m ≤ k → ∀ t' ∈ Icc (T.t m) (T.t k),
    Real.exp (-(1e-6 : ℝ)) ≤ T.Agrad m t' / T.Aflat m ∧
    T.Agrad m t' / T.Aflat m ≤ Real.exp ((1 + ηrel) * (∑ k' ∈ Finset.Ico m k, T.incrA m k') + ηabs)
  /-- The temperature amplitude stays within `e^{±1e-8 (1 + 1e-5)}` of its parking value. -/
  S5_amp : ∀ m, m ≤ k → ∀ t' ∈ Icc (T.t m) (T.t k),
    Real.exp (-(1e-8 * (1 + 1e-5))) ≤ |T.Theta m t'| / |T.Theta m (T.t m)| ∧
    |T.Theta m t'| / |T.Theta m (T.t m)| ≤ Real.exp (1e-8 * (1 + 1e-5))
  /-- The strain of each layer is at most `2.2 + 5.7 / ψ₀ + (1 + η) ∑ incrLambda`. -/
  S6_strain : ∀ m, 1 ≤ m → m ≤ k →
    T.strain m (T.tIn m) (T.t k) ≤
      2.2 + 5.7 / T.psi0 m + (1 + ηrel) * ∑ k' ∈ Finset.Ico m k, T.incrLambda m k'

/-- A kinematic recipe `R` for layer `m` agrees with the tower's phase, Jacobian and propagator on
`[tIn m, τ']`. -/
structure IsKinOn (m : ℕ) (τ' : ℝ) (R : RecipeKin κ (T.P m).M (T.bg m τ')) : Prop where
  /-- The recipe has the stored phase. -/
  X_eq : ∀ t' ∈ Icc (T.tIn m) τ', ∀ x, R.X t' x = T.X m t' x
  /-- The recipe has the stored flow. -/
  Phi_eq : ∀ s ∈ Icc (T.tIn m) τ', ∀ t' ∈ Icc (T.tIn m) τ', R.Phi t' s = T.Phi m t' s
  /-- The recipe has the stored amplitude propagator. -/
  Rhat_eq : ∀ s ∈ Icc (T.tIn m) τ', ∀ t' ∈ Icc (T.tIn m) τ', R.Rhat t' s = T.Rhat m t' s

/-- The layer bounds of layer `m` on `[s, t]`: gradient size within `[Aflat/2, 8 Aflat]` and
vorticity at most `3.3 sigmaFlat` after parking, wave vector and Jacobian at most `gammaStar`. -/
structure IntervalL (m : ℕ) (s t' : ℝ) : Prop where
  /-- After parking the gradient amplitude stays in `[Aflat / 2, 8 Aflat]`. -/
  A_window : ∀ u ∈ Icc s t', T.t m ≤ u → T.Aflat m / 2 ≤ T.Agrad m u ∧ T.Agrad m u ≤ 8 * T.Aflat m
  /-- After parking the lever clock is at most `3.3 σ`. -/
  Omega_le : ∀ u ∈ Icc s t', T.t m ≤ u → |T.Omega m u| ≤ 3.3 * T.sigmaFlat m
  /-- The wave vector is at most `γ* N`. -/
  stretch : ∀ u ∈ Icc s t', ‖T.xi m u‖ ≤ (T.P m).gammaStar * T.N m
  /-- The flow is at most `γ*`. -/
  deform : ∀ u ∈ Icc s t', ∀ v ∈ Icc s t', ‖T.Phi m v u‖ ≤ (T.P m).gammaStar

/-- After it parks, layer `m` keeps its tilt in `[0, 0.312 psi0 (m + 1)]` on `[s, t]`. -/
structure Abandoned (m : ℕ) (s t' : ℝ) : Prop where
  /-- The tilt stays in `[0, 0.312 ψ₀]`. -/
  tilt : ∀ u ∈ Icc s t', 0 ≤ T.tauTilt m u ∧ T.tauTilt m u ≤ 0.312 * T.psi0 (m + 1)

/-- The windows that a landed layer `m` stays in on `[s, t]`: its clock, its angle to the next
layer and its tilt after `t (m + 1)`, its gradient size and its Jacobian. -/
structure WindowsBcore (m : ℕ) (s t' : ℝ) : Prop where
  /-- After the next parking the clock is in `[2.12, 2.467]`. -/
  clock : ∀ u ∈ Icc s t', T.t (m + 1) ≤ u → T.clock m u ∈ Icc (2.12 : ℝ) 2.467
  /-- After the next parking the relative angle is in `[0.1538 ψ₀, 0.312 ψ₀]`. -/
  angle : ∀ u ∈ Icc s t', T.t (m + 1) ≤ u →
    T.delta m u ∈ Icc (0.1538 * T.psi0 (m + 1)) (0.312 * T.psi0 (m + 1))
  /-- The relative angle never rises more than `1e-4 ψ₀` above an earlier value. -/
  angle_mono : ∀ u ∈ Icc s t', ∀ v ∈ Icc (T.t (m + 1)) u, T.delta m u ≤
    T.delta m v + 1e-4 * T.psi0 (m + 1)
  /-- After parking the gradient amplitude is within `e^{-1e-6}` and `e^{0.123}` of flat. -/
  grad : ∀ u ∈ Icc s t', T.t m ≤ u →
    Real.exp (-(1e-6 : ℝ)) ≤ T.Agrad m u / T.Aflat m ∧ T.Agrad m u / T.Aflat m ≤ Real.exp 0.123
  /-- After the next parking the tilt is at most `0.312 ψ₀`. -/
  tilt : ∀ u ∈ Icc s t', T.t (m + 1) ≤ u → T.tauTilt m u ≤ 0.312 * T.psi0 (m + 1)
  /-- The flow of a layer is at most `10 / ψ₀`. -/
  deform : 1 ≤ m → ∀ u ∈ Icc s t', ∀ v ∈ Icc s t', T.tIn m ≤ v → ‖T.Phi m u v‖ ≤ 10 / T.psi0 m

/-- `WindowsBcore` plus the ratio `delta m / delta (m + 1) ≥ 0.49 rho (m + 1)^(1/3)` after
`t (m + 2)`. -/
structure WindowsB (m : ℕ) (s t' : ℝ) : Prop extends T.WindowsBcore m s t' where
  /-- After two parkings the ratio of consecutive relative angles is at least `0.49 ρ^{1/3}`. -/
  ratio : ∀ u ∈ Icc s t', T.t (m + 2) ≤ u → 0.49 * T.rho (m + 1) ^ (1 / 3 : ℝ) ≤
    T.delta m u / T.delta (m + 1) u

/-- The propagator bound of layer `m` up to time `t`: `‖Rhat m u s‖ growth m s ≤ CR' growth m u`
for `tIn m ≤ s ≤ u ≤ t`. -/
@[expose] def H1m (m : ℕ) (CR' : ℝ) (t' : ℝ) : Prop :=
  ∀ s ∈ Icc (T.tIn m) t', ∀ u ∈ Icc s t', ‖T.Rhat m u s‖ * T.growth m s ≤ CR' * T.growth m u

/-- The Jacobian bound `‖Phi m u s‖ ≤ 10 / psi0 m` and the wave vector bounds
`N m / sqrt 2 ≤ ‖xi m u‖ ≤ 6.5 N m / psi0 m` of layer `m` up to time `t`. -/
@[expose] def H2m (m : ℕ) (t' : ℝ) : Prop :=
  (∀ s ∈ Icc (T.tIn m) t', ∀ u ∈ Icc (T.tIn m) t', ‖T.Phi m u s‖ ≤ 10 / T.psi0 m) ∧
  ∀ u ∈ Icc (T.tIn m) t',
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T.N m ≤ ‖T.xi m u‖ ∧ ‖T.xi m u‖ ≤ 6.5 * T.N m / T.psi0 m

/-- The partial differential equation side of the state at stage `k`: each built layer comes from
a kinematic recipe that satisfies the stage hypotheses of chapter 07, obeys the layer bounds and
the propagator bounds, was born with a growth phase ending at `whatD = 0`, and stays abandoned. -/
structure StatePDE (Cg : ℝ → ℝ) (k : ℕ) : Prop where
  /-- Each built layer comes from a kinematic recipe satisfying the stage hypotheses. -/
  kin : ∀ m, 1 ≤ m → m ≤ k → ∃ R : RecipeKin κ (T.P m).M (T.bg m (T.t k)), T.IsKinOn m (T.t k) R ∧
    (∀ t' ∈ Icc (T.tIn m) (T.t k), 0 ≤ R.growth t' ∧ R.growth t' * (T.P m).thetaSeed ≤
      2 * (T.P m).thetaPark) ∧
    ∃ K : S4Const, S4Hyp R (T.P m) K ∧
    GaugeHyp κ (T.P m) (T.bg m (T.t k)) K (T.N (m - 1)) (Cg (T.P m).β) ∧
      Layer.S4GlobalHyp (T.bg m (T.t k)) (T.P m) K
  /-- The layer bounds of each built layer. -/
  L : ∀ m, 1 ≤ m → m ≤ k → T.IntervalL m (T.tIn m) (T.t k)
  /-- The propagator bounds of each built layer, at parking and up to `t k`. -/
  H1own : ∀ m, 1 ≤ m → m ≤ k → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.P m).gauge (Cg (T.P m).β) ∧
    T.H1m m C (T.t m) ∧
    T.H1m m (1.05 * C) (T.t k)
  /-- The birth of each layer: a bounded ramp, then monotone growth until `whatD` reaches zero at
  parking, with `exp Λ` equal to the parked growth. -/
  birth : ∀ m, 1 ≤ m → m ≤ k → ∃ tv : ℝ, T.tIn m < tv ∧ tv < T.t m ∧
      (∀ t' ∈ Icc (T.tIn m) (T.tIn m + (T.N (m - 1))⁻¹), ‖T.Rhat m t' (T.tIn m)‖ ≤ Real.exp 3) ∧
      MonotoneOn (T.growth m) (Icc tv (T.t m)) ∧ (∀ t' ∈ Ico tv (T.t m), 0 < T.whatD m t') ∧
      T.whatD m (T.t m) = 0 ∧ Real.exp (T.P m).Λ = T.growth m (T.t m)
  /-- Each older layer stays abandoned up to `t k`. -/
  abandoned : ∀ m, m + 1 ≤ k → T.Abandoned m (T.t (m + 1)) (T.t k)

/-- The state of a tower at stage `k`, `StateRed k` together with `StatePDE Cg k`. -/
@[expose] def State (Cg : ℝ → ℝ) (k : ℕ) : Prop := T.StateRed k ∧ T.StatePDE Cg k

end TowerData

end Tower
end BoussinesqBlowup
