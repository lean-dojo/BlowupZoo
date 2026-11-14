/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Statement.Protocol.ODEDefs
public import AffineCore.Design.Statement.Protocol.StageField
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
# The stage protocol

The protocol runs the stages of the affine core one after another. A stage receives its inputs
`StageInputs` from a schedule and the `History` of the earlier stages, plants a new layer in its
growing mode (`plantState`), and integrates the stage field. Its times are `StageSetup.ta`, the
first time the growing amplitude `-Θ` reaches the target, `StageSetup.t1` at the end of the blend
and `StageSetup.tb` at the end of the steer. The kick strength `StageSetup.lam` is the least root
in `[0, λ_max]` of the landing function `StageSetup.landing`, the vorticity of the new layer at
`t_b`. Each step falls back to a default when it fails, and `StageSetup.NoDefault` says no step
fails.

`history` iterates the stages from an initial history, and `Tstar` is the supremum of their start
times. The namespace `Protocol.Readout` reads the history, the times, kicks, gradient scales,
tilts and planted covectors of every stage and the stirring angle off a `ProtocolData`.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore

/-- The inputs a schedule hands to one stage. -/
structure StageInputs where

  /-- The tilt `s` of the new layer, planted along `unitAt s`. -/
  sAngle : ℝ

  /-- The growth rate `Γ`, the unit of the stage clock. -/
  Gam : ℝ

  /-- The steering rate `Λ`. -/
  Lam : ℝ

  /-- The upper end `λ_max` of the range `[0, λ_max]` of the kick strength. -/
  lamMax : ℝ

  /-- The frequency `N_m` of the new layer. -/
  Nlay : ℝ

  /-- The initial temperature amplitude of the new layer. -/
  seed : ℝ

  /-- The target that the growing amplitude `-Θ` has to reach. -/
  target : ℝ

  /-- The length of the time window in which growth looks for the target. -/
  horizon : ℝ

  /-- The length of the blend in units of the clock, so `t_1 = t_a + blendLen / Γ`. -/
  blendLen : ℝ

  /-- The length of the steer in units of the clock, so `t_b = t_1 + steerLen / Γ`. -/
  steerLen : ℝ

/-- What the next stage needs to know after `m` stages. -/
structure History (m : ℕ) where
  /-- The start time of the next stage. -/
  tin : ℝ
  /-- The planting data of the `m` layers. -/
  P : Planting m
  /-- The stage state at that time. -/
  state : StageState m
  /-- The gradient scale `σ` of the stage before the last one. -/
  sigmaPrev : ℝ
  /-- The gradient scale `σ` of the last stage. -/
  sigmaLast : ℝ

/-- The result of a stage that plants a new layer on top of `m` older layers. -/
structure StageOut (m : ℕ) where
  /-- The planting data, the new layer included. -/
  P : Planting (m + 1)
  /-- The rates `Γ` and `Λ` of the stage. -/
  clock : StageClock
  /-- The times, the newest covector at the end of the blend and the chosen kick strength. -/
  frozen : StageFrozen
  /-- The trajectory of the stage, with the chosen kick. -/
  traj : ℝ → StageState (m + 1)
  /-- The trajectory for each kick strength `λ`. -/
  family : ℝ → ℝ → StageState (m + 1)
  /-- The gradient scale `σ` that the stage leaves behind. -/
  sigma : ℝ

namespace Protocol

/-- One stage, ready to run: its inputs, the planting data with the new layer, its start time and
its initial state with the new layer planted. -/
structure StageSetup (m : ℕ) where
  /-- The inputs from the schedule. -/
  inp : StageInputs
  /-- The planting data of the `m + 1` layers. -/
  P : Planting (m + 1)
  /-- The start time `t_in` of the stage. -/
  tin : ℝ
  /-- The initial state, the old state with the new layer planted. -/
  x0 : StageState (m + 1)

namespace StageSetup

/-- The rates `Γ` and `Λ` of the stage. -/
@[expose] def clock {m : ℕ} (S : StageSetup m) : StageClock := ⟨S.inp.Gam, S.inp.Lam⟩

/-- The allowed set `Uopen` of states for the stage. -/
@[expose]
def U (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) : Set (StageState (m + 1)) :=
  StageField.Uopen th S.P

/-- The end `t_in + horizon` of the window in which growth looks for the target. -/
@[expose] def thor {m : ℕ} (S : StageSetup m) : ℝ := S.tin + S.inp.horizon

/-- The flow of the growth field from the initial state, the growth phase run on its own. -/
@[expose]
def virtualGrowth (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) : ℝ →
    StageState (m + 1) := ODE.flow (StageField.growthField pr S.P) (S.U th) S.tin S.x0

/-- The growing amplitude `-Θ` of the new layer along the virtual growth. -/
@[expose]
def growthAmp (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) (t : ℝ) :
    ℝ := Readings.Pamp (S.virtualGrowth pr th t) (Fin.last m)

/-- The time `t_a` at which the growing amplitude first reaches the target in the window
`[t_in, t_in + horizon]`, or the end of the window by default. -/
@[expose] def ta (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) : ℝ :=
  ODE.hitTime (S.growthAmp pr th) S.inp.target S.tin (S.thor)

/-- The end `t_1 = t_a + blendLen / Γ` of the blend. -/
@[expose] def t1 (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) : ℝ :=
  S.ta pr th + S.inp.blendLen / S.inp.Gam

/-- The end `t_b = t_1 + steerLen / Γ` of the steer, the landing time. -/
@[expose] def tb (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) : ℝ :=
  S.t1 pr th + S.inp.steerLen / S.inp.Gam

/-- The frozen numbers of the stage, with its times and the given `z1`, `chi1` and kick `l`. -/
@[expose]
def frozenWith (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m)
    (z1 chi1 l : ℝ) : StageFrozen := ⟨S.tin, S.ta pr th, S.t1 pr th, S.tb pr th, z1, chi1, l⟩

/-- The steering field with `z1`, `chi1` and the kick set to zero. Its prescribed curve is zero,
so it is the field of growth and blend. -/
@[expose]
def preField (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) : ℝ →
    StageState (m + 1) → StageState (m + 1) :=
  StageField.field pr S.P (S.clock) (S.frozenWith pr th 0 0 0)

/-- The flow of the growth and blend field from the initial state. -/
@[expose]
def preSteer (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) : ℝ →
    StageState (m + 1) := ODE.flow (S.preField pr th) (S.U th) S.tin S.x0

/-- The horizontal component of the newest covector at `t_1`, along growth and blend. -/
@[expose] def z1 (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) : ℝ :=
  (Readings.zeta S.P (S.preSteer pr th (S.t1 pr th)) (Fin.last m)) 0

/-- The length of the newest covector at `t_1`, along growth and blend. -/
@[expose]
def chi1 (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) : ℝ :=
  ‖Readings.zeta S.P (S.preSteer pr th (S.t1 pr th)) (Fin.last m)‖

/-- The frozen numbers of the stage with kick strength `l`. -/
@[expose]
def frozenAt (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) (l : ℝ) :
    StageFrozen := S.frozenWith pr th (S.z1 pr th) (S.chi1 pr th) l

/-- The stage field with kick strength `l`. -/
@[expose]
def fieldAt (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) (l : ℝ) :
    ℝ → StageState (m + 1) → StageState (m + 1) :=
  StageField.field pr S.P (S.clock) (S.frozenAt pr th l)

/-- The trajectory of the stage with kick strength `l`, the flow of `fieldAt l`. -/
@[expose]
def family (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) (l : ℝ) :
    ℝ → StageState (m + 1) := ODE.flow (S.fieldAt pr th l) (S.U th) S.tin S.x0

/-- The landing function, the vorticity amplitude of the new layer at `t_b` for the kick `l`. -/
@[expose]
def landing (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) (l : ℝ) :
    ℝ := (S.family pr th l (S.tb pr th)).Omega (Fin.last m)

/-- The kick strength `λ`, the least root of the landing function in `[0, λ_max]`, or `0` by
default. -/
@[expose]
def lam (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) : ℝ :=
  ODE.leastRoot (S.landing pr th) 0 S.inp.lamMax

/-- The trajectory of the stage, with the kick `λ`. -/
@[expose]
def traj (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) : ℝ →
    StageState (m + 1) := S.family pr th (S.lam pr th)

/-- The gradient scale `σ` that the stage leaves behind, the square root of the length of the full
temperature gradient on the core at `t_b`. -/
@[expose]
def sigma (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) : ℝ :=
  Real.sqrt ‖Readings.Gbelow pr.eta S.P (S.tb pr th) (S.traj pr th (S.tb pr th)) (m + 2)‖

/-- The result of the stage. -/
@[expose]
def out (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) : StageOut m :=
  { P := S.P
    clock := S.clock
    frozen := S.frozenAt pr th (S.lam pr th)
    traj := S.traj pr th
    family := S.family pr th
    sigma := S.sigma pr th }

/-- No step of the stage falls back to a default: growth runs in the allowed set up to the end of
its window and reaches the target within it, growth and blend run up to `t_1`, every kick in
`[0, λ_max]` runs up to `t_b`, and the landing function has a root in `[0, λ_max]`. -/
@[expose]
def NoDefault (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m) : Prop :=
  ODE.Solvable (StageField.growthField pr S.P) (S.U th) S.tin S.x0 (S.thor) ∧
  (∃ t ∈ Icc S.tin (S.thor), S.inp.target ≤ S.growthAmp pr th t) ∧
  ODE.Solvable (S.preField pr th) (S.U th) S.tin S.x0 (S.t1 pr th) ∧
  (∀ l ∈ Icc 0 S.inp.lamMax, ODE.Solvable (S.fieldAt pr th l) (S.U th) S.tin S.x0 (S.tb pr th)) ∧
  (∃ l ∈ Icc 0 S.inp.lamMax, S.landing pr th l = 0)

end StageSetup

/-- Plants the new layer in its growing mode, with the identity flow map, `Θ` equal to the seed and
`Ω = u* Θ`, where `u*` is the slope `ustar` of the growing mode at the start time. -/
@[expose]
def plantState (pr : SteerProfiles) {m : ℕ} (inp : StageInputs) (P : Planting (m + 1)) (tin : ℝ)
    (x : StageState m) :
    StageState (m + 1) :=
  let pre : StageState (m + 1) := x.plant (Layer.mk (ContinuousLinearMap.id ℝ R2) inp.seed 0)
  let us : ℝ := Readings.ustar pr.eta P tin pre (Fin.last m)
  x.plant (Layer.mk (ContinuousLinearMap.id ℝ R2) inp.seed (us * inp.seed))

/-- The setup of the next stage after the history `H`: its inputs from the schedule at stage number
`m + 1` and the two last gradient scales, the new layer planted along `unitAt s` at the time
`H.tin`. -/
@[expose]
def setupFrom (pr : SteerProfiles) (schedule : ℕ → ℝ → ℝ → StageInputs) {m : ℕ} (H : History m) :
    StageSetup m :=
  let inp := schedule (m + 1) H.sigmaPrev H.sigmaLast
  let P : Planting (m + 1) := H.P.plant (Mat2.unitAt inp.sAngle) inp.Nlay H.tin inp.Gam
  ⟨inp, P, H.tin, plantState pr inp P H.tin H.state⟩

/-- The result of the next stage after the history `H`. -/
@[expose]
def stageFrom (pr : SteerProfiles) (th : StageField.Thresholds) (schedule : ℕ → ℝ → ℝ → StageInputs)
    {m : ℕ} (H : History m) : StageOut m :=
  StageSetup.out pr th (setupFrom pr schedule H)

/-- The history after one more stage: it starts at the landing time, with the landed state and the
gradient scale of the new stage as the last one. -/
@[expose] def advance {m : ℕ} (H : History m) (S : StageOut m) : History (m + 1) :=
  { tin := S.frozen.tb
    P := S.P
    state := S.traj S.frozen.tb
    sigmaPrev := H.sigmaLast
    sigmaLast := S.sigma }

/-- The history after `m` stages, starting from `H0`. -/
@[expose]
def history (pr : SteerProfiles) (th : StageField.Thresholds) (schedule : ℕ → ℝ → ℝ → StageInputs)
    (H0 : History 0) : (m : ℕ) → History m
  | 0 => H0
  | m + 1 =>
      advance (history pr th schedule H0 m) (stageFrom pr th schedule (history pr th schedule H0 m))

/-- The result of stage `m`, which plants the layer of index `m` on top of `m` older layers. -/
@[expose]
def stage (pr : SteerProfiles) (th : StageField.Thresholds) (schedule : ℕ → ℝ → ℝ → StageInputs)
    (H0 : History 0) (m : ℕ) : StageOut m :=
  stageFrom pr th schedule (history pr th schedule H0 m)

/-- The start time of stage `m`. -/
@[expose]
def tIn (pr : SteerProfiles) (th : StageField.Thresholds) (schedule : ℕ → ℝ → ℝ → StageInputs)
    (H0 : History 0) (m : ℕ) : ℝ :=
  (history pr th schedule H0 m).tin

/-- The supremum `T*` of the start times of all stages. -/
@[expose]
def Tstar (pr : SteerProfiles) (th : StageField.Thresholds) (schedule : ℕ → ℝ → ℝ → StageInputs)
    (H0 : History 0) : ℝ :=
  ⨆ m : ℕ, tIn pr th schedule H0 m

/-- The setup of stage `m`. -/
@[expose]
def setup (pr : SteerProfiles) (th : StageField.Thresholds) (schedule : ℕ → ℝ → ℝ → StageInputs)
    (H0 : History 0) (m : ℕ) : StageSetup m :=
  setupFrom pr schedule (history pr th schedule H0 m)

/-- No stage of the protocol falls back to a default. -/
@[expose] def NoDefaultBranch (pr : SteerProfiles) (th : StageField.Thresholds)
    (schedule : ℕ → ℝ → ℝ → StageInputs) (H0 : History 0) : Prop :=
  ∀ m : ℕ, StageSetup.NoDefault pr th (setup pr th schedule H0 m)

/-- The index of the stage running at time `t`, the largest `m` such that the stages `0` to `m`
have all started by `t`, and `0` when there is no largest. -/
@[expose] def stageIndex (pr : SteerProfiles) (th : StageField.Thresholds)
    (schedule : ℕ → ℝ → ℝ → StageInputs) (H0 : History 0) (t : ℝ) : ℕ :=
  sSup {m : ℕ | ∀ i ≤ m, tIn pr th schedule H0 i ≤ t}

/-- The stage state at time `t`, read off the trajectory of the stage running then. -/
@[expose]
def stateAt (pr : SteerProfiles) (th : StageField.Thresholds) (schedule : ℕ → ℝ → ℝ → StageInputs)
    (H0 : History 0) (t : ℝ) :
    StageState (stageIndex pr th schedule H0 t + 1) :=
  (stage pr th schedule H0 (stageIndex pr th schedule H0 t)).traj t

/-- The stirring angle at time `t`, equal to the initial angle before the first stage. -/
@[expose]
def psi (pr : SteerProfiles) (th : StageField.Thresholds) (schedule : ℕ → ℝ → ℝ → StageInputs)
    (H0 : History 0) (t : ℝ) : ℝ :=
  if t < H0.tin then H0.state.psi else (stateAt pr th schedule H0 t).psi

/-- The state of layer `i` at time `t`, or the identity flow map with zero amplitudes when that
layer is not yet planted. -/
@[expose]
def layerAt (pr : SteerProfiles) (th : StageField.Thresholds) (schedule : ℕ → ℝ → ℝ → StageInputs)
    (H0 : History 0) (i : ℕ) (t : ℝ) : Layer :=
  if h : i < stageIndex pr th schedule H0 t + 1 then (stateAt pr th schedule H0 t).layer ⟨i, h⟩
  else Layer.mk (ContinuousLinearMap.id ℝ R2) 0 0

/-- The history before the first stage: no layers, start time `tOne`, base amplitude `A0`, angle
`0` and both gradient scales equal to `sigma0`. -/
@[expose] def initialHistory (tOne A0 sigma0 : ℝ) : History 0 :=
  { tin := tOne
    P := ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, A0⟩
    state := StageState.mk 0 Fin.elim0
    sigmaPrev := sigma0
    sigmaLast := sigma0 }

/-- Everything that determines a run of the protocol. -/
structure ProtocolData where
  /-- The step and kick profiles. -/
  pr : SteerProfiles
  /-- The thresholds of the allowed sets. -/
  th : StageField.Thresholds
  /-- The schedule, giving the inputs of each stage from its index and the two last gradient
  scales. -/
  schedule : ℕ → ℝ → ℝ → StageInputs
  /-- The initial history. -/
  H0 : History 0

namespace Readout

/-- The history after `m` stages. -/
@[expose]
def hist (pd : ProtocolData) (m : ℕ) : History m := history pd.pr pd.th pd.schedule pd.H0 m

/-- The setup of stage `m`, the one that plants the layer of index `m`. -/
@[expose]
def stageSetup (pd : ProtocolData) (m : ℕ) : StageSetup m := setup pd.pr pd.th pd.schedule pd.H0 m

/-- The result of stage `m`. -/
@[expose]
def stageOut (pd : ProtocolData) (m : ℕ) : StageOut m := stage pd.pr pd.th pd.schedule pd.H0 m

/-- The inputs of stage `m`. -/
@[expose] def inputs (pd : ProtocolData) (m : ℕ) : StageInputs := (stageSetup pd m).inp

/-- The start time of stage `m`. -/
@[expose] def tIn (pd : ProtocolData) (m : ℕ) : ℝ := (stageOut pd m).frozen.tin

/-- The time `t_a` of stage `m`, when growth reaches its target. -/
@[expose] def tA (pd : ProtocolData) (m : ℕ) : ℝ := (stageOut pd m).frozen.ta

/-- The end `t_1` of the blend of stage `m`. -/
@[expose] def tOne (pd : ProtocolData) (m : ℕ) : ℝ := (stageOut pd m).frozen.t1

/-- The landing time `t_b` of stage `m`. -/
@[expose] def tB (pd : ProtocolData) (m : ℕ) : ℝ := (stageOut pd m).frozen.tb

/-- The kick strength of stage `m`. -/
@[expose] def lam (pd : ProtocolData) (m : ℕ) : ℝ := (stageOut pd m).frozen.lam

/-- The gradient scale left by stage `m`. -/
@[expose] def sigma (pd : ProtocolData) (m : ℕ) : ℝ := (stageOut pd m).sigma

/-- The tilt of the layer planted by stage `m`. -/
@[expose] def tiltS (pd : ProtocolData) (m : ℕ) : ℝ := (inputs pd m).sAngle

/-- The supremum `T*` of the start times of the stages. -/
@[expose] def Tstar (pd : ProtocolData) : ℝ := Protocol.Tstar pd.pr pd.th pd.schedule pd.H0

/-- The index of the stage running at time `t`. -/
@[expose] def stageIndex (pd : ProtocolData) (t : ℝ) : ℕ :=
  Protocol.stageIndex pd.pr pd.th pd.schedule pd.H0 t

/-- The stirring angle at time `t`. -/
@[expose] def psi (pd : ProtocolData) (t : ℝ) : ℝ := Protocol.psi pd.pr pd.th pd.schedule pd.H0 t

/-- The planted unit vector of layer `i`, the layer planted by stage `i`. -/
@[expose] def pCov (pd : ProtocolData) (i : ℕ) : R2 := (stageOut pd i).P.p (Fin.last i)

end Readout

end Protocol

end AffineCore
