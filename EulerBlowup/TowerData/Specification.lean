/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.TowerData.ReducedLayer
public import BoussinesqBlowup.Tower.Gluing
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

/-!
# The specification of the ring tower

`TowerSpecRing` is the full specification of a ring tower that the design output reads: stage
runs, parking with `D_sel ∈ [1.47, 1.60]`, growth exponents at least `0.634 ρ_k^(1/2)`, stage
lengths within the schedule, jet and node bounds, the speed and distance of the centre, the slot
bounds of the dressing and the dressing boxes, in which even the base stage is dressed (an
additive box instead of the trivial dressing). `TowerSpecRing.toCore` reads off the core shared
with the planar tower. `HStepRing` is the ring step theorem as a proposition: from a ring state
through stage `k` with its bounds it produces stage `k + 1` with `StageFactsRing`.
`BaseFactsRing` is what the base theorem delivers.

## The step: the ring tower, its state and its specification

The fourth step fixes the data of a ring tower, its state at the end of a stage, the stage runs, the
step and the specification that the tower construction proves, and shows that these predicates pass
between towers that agree up to a time.

### Main definitions of the step

* `EulerBlowup.Ring.Tower.TowerData`: a planar tower (stage times, frequencies, wave vectors,
  amplitudes and layer fields) with the background swirl, the steering velocity and vorticity, the
  centre `xc t` the layers are placed around, and the node of each layer.
* `EulerBlowup.Ring.Tower.PDEIface`: the PDE predicates the ring step refers to: a built child
  layer, a smooth force, the stage PDE, layer sizes, realised fields, the row bounds, the steering
  condition and the carried pieces.
* `EulerBlowup.Ring.Tower.TowerData.State`: the reduced state and the PDE state of a ring tower
  through stage `k`.
* `EulerBlowup.Ring.Tower.TowerData.IsStageRun` and `EulerBlowup.Ring.Tower.TowerData.IsPartialRun`:
  a tower continues another by a full stage, or by a stage cut at a time `t₁`, with a control member
  of the flat scheme.
* `EulerBlowup.Ring.Tower.BaseFactsRing`, `EulerBlowup.Ring.Tower.StageFactsRing` and
  `EulerBlowup.Ring.Tower.TowerSpecRing`: what the base stage provides, the facts of a later stage,
  and the specification of the whole tower.
* `EulerBlowup.Ring.Tower.HStepRing`: the ring step as a proposition: a tower with its state and
  bounds through stage `k` has a continuation that agrees with it through stage `k` and satisfies
  `StageFactsRing` for stage `k`.
* `EulerBlowup.Ring.Tower.RInputsRing` and `EulerBlowup.Ring.Tower.WindowsEvalRing`: the inputs of
  the stage estimates at a time of a stage, and the window evaluations of a stage.

### Main results of the step

* `EulerBlowup.Ring.Tower.stateR_transport`: a ring state through stage `k` passes to any tower that
  agrees with it through stage `k`, for local PDE predicates.
* `EulerBlowup.Ring.Tower.isPartialRun_of_agreesUpTo`, `EulerBlowup.Ring.Tower.selfRunR_transport`
  and `EulerBlowup.Ring.Tower.siteJetBoundsRing_transport`: partial runs, regular partial self runs
  and the site jet bounds of the layers pass to towers that agree through the stage.

### How the step works

A ring tower is a planar tower of `BoussinesqBlowup` together with the ring objects, so the reduced
state is the planar one read on the ring and the PDE state is stated through `PDEIface`.
`EulerBlowup.TowerData.Base` holds the base parameters, the background swirl and the first layer;
`EulerBlowup.TowerData.Threshold` the largeness conditions on the frequency;
`EulerBlowup.TowerData.Drift` the separation of consecutive nodes;
`EulerBlowup.TowerData.CentreWeight` the centre weights; `EulerBlowup.TowerData.RunClass` the stage
runs; `EulerBlowup.TowerData.ReducedLayer` the reduced layer equations and the inputs of the stage
estimates; `EulerBlowup.TowerData.Specification` the step and the specification; and
`EulerBlowup.TowerData.Transport` the transport between agreeing towers, read off the agreement
record by record.

### Earlier and later steps

TowerData takes the geometry, the steering flow and the layers from `EulerBlowup/Geometry/`,
`EulerBlowup/Steering/` and `EulerBlowup/Layer/`. `EulerBlowup/TowerEstimates/` reads `RInputsRing`;
`EulerBlowup/Evolution/`, `EulerBlowup/StageStep/`, `EulerBlowup/Tower/` and
`EulerBlowup/SolutionConstruction/` work with the tower data, the runs and the specification.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- Specification of a ring tower `T` for the PDE predicates `pde`, the velocity law `K`, the
threshold `NStar`, gauge exponents `Cr`, `Cg` and base parameters `b`. Every stage is a stage run
that parks with `D_sel ∈ [1.47, 1.60]`, the next growth exponent is at least `0.634 ρ_k^(1/2)`,
stage lengths fit the planar schedule, every layer satisfies `LnodeGrow` from insertion to landing
and the ring jet bounds, the centre's speed and travelled distance are bounded, the base sizes are
at most `log N₁`, the escalation and halving rules hold, the dressings have slots in the realized
boxes and the base stage lands in an additive box with `ε ≤ 0.0008`, `η ≤ 0.0002`. -/
structure TowerSpecRing {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (pde : PDEIface g κc Pr)
    (K : (R2 → ℝ) → R2 → R2)
    (NStar Cr Cg : ℝ → ℝ) (b : RingBaseParams g) (T : Tower.TowerData g κc Pr) : Prop where

  /-- `κc` is positive. -/
  kpos : 0 < κc
  /-- All velocities of the tower come from the velocity law `K` (`TowerUsesK`). -/
  usesK : T.TowerUsesK K
  /-- The base conditions `BaseOKRing` for the gauge exponents `Cg` and the base parameters `b`. -/
  base : T.BaseOKRing Cg b
  /-- The base inequalities `Ineq911At` for `Cg` and `b`. -/
  baseInequalities : T.Ineq911At Cg b
  /-- The ring state, reduced and PDE, holds through every stage `k ≥ 1`. -/
  state : ∀ k, 1 ≤ k → T.State pde Cg k
  /-- For `k ≥ 1`, stage `k + 1` is a full stage run of the tower over itself, with the selected
  hump length `D_sel k` and the exponent, log-gain and tilt number of layer `k + 1`. -/
  run : ∀ k, 1 ≤ k → ∃ h : Tower.flatScheme.u0 ≤ T.pl.Dsel k ∧ T.pl.Dsel k ≤ Tower.flatScheme.Dhi,
    T.IsStageRun pde K T k ⟨T.pl.Dsel k, h.1, h.2⟩ (T.pl.P (k + 1)).β (T.pl.P (k + 1)).Λ
      (T.pl.P (k + 1)).aPrev
  /-- Every child parks at the end of its stage, with hump length in `[1.47, 1.60]`. -/
  parks : ∀ k, 1 ≤ k → T.pl.whatD (k + 1) (T.pl.t (k + 1)) = 0 ∧ T.pl.Dsel k ∈ Icc (1.47 : ℝ) 1.60
  /-- For `k ≥ 1`, the tower is a partial run of stage `k` over itself up to some `t₁ ≥ t_k`, with
  the exponent, log-gain and tilt number of layer `k`, and the run is regular up to `t₁`. -/
  self : ∀ k, 1 ≤ k → ∃ (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ), T.pl.t k ≤ t₁ ∧
    T.IsPartialRun pde K T (k - 1) c (T.pl.P k).β (T.pl.P k).Λ (T.pl.P k).aPrev t₁ ∧
    T.RunRegular (k - 1) t₁
  /-- The run through stage `k + 1` is regular (`RunRegular`) up to `t_{k+1}`, for every `k`. -/
  reg : ∀ k, T.RunRegular k (T.pl.t (k + 1))
  /-- Every layer satisfies the node bounds `LnodeGrow` from its insertion to its landing. -/
  nodesGrow : ∀ m, 1 ≤ m → T.LnodeGrow Cg m (T.pl.tIn m) (T.pl.t m)
  /-- For `j ≥ 1`, `N_j^(-β_j/2) ≤ ψ₀(j + 1) · log (N j) ^ Cg β_j`. -/
  psi0Floor : ∀ j, 1 ≤ j → T.pl.N j ^ (-(T.pl.P j).β / 2) ≤ T.pl.psi0 (j + 1) * T.pl.gaugeJ Cg j
  /-- The centre moves with speed at most `16 N₁^(-2+2β₁) P²`. -/
  siteSpeed : ∀ k, ∀ u ∈ Icc 0 (T.pl.t (k + 1)),
    ‖T.xcDot u‖ ≤ 16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ^ 2
  /-- On stage `k`, every layer `1 ≤ m ≤ k + 1` has `1 / N_{m-1} ≤ 2 / σ`, with `σ` the growth rate
  `sigma` of its node background. -/
  burnin : ∀ k, ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), (T.pl.N (m - 1))⁻¹ ≤
    2 / (T.nbg m s).sigma κc
  /-- For `k ≥ 1`, layer `k + 1` has `e^Λ` at most its growth at landing and its growth at landing
  times its seed amplitude at most `32` times its parked amplitude, and its amplitude unit and
  steering constant follow the schedule. -/
  params : ∀ k, 1 ≤ k →
    (Real.exp (T.pl.P (k + 1)).Λ ≤ T.pl.growth (k + 1) (T.pl.t (k + 1)) ∧
      T.pl.growth (k + 1) (T.pl.t (k + 1)) * (T.pl.P (k + 1)).thetaSeed ≤
        32 * (T.pl.P (k + 1)).thetaPark) ∧
    (T.pl.P (k + 1)).aPrev = T.pl.frakAman k ∧
    (T.pl.P (k + 1)).steer = T.pl.steerSched (k + 1)
  /-- The next growth exponent is at least `0.634 ρ_k^(1/2)` and the growth at landing is
  positive. -/
  gain : ∀ k, 1 ≤ k → 0.634 * T.pl.rho k ^ (1 / 2 : ℝ) ≤ (T.pl.P (k + 1)).Λ ∧
    0 < T.pl.growth (k + 1) (T.pl.t (k + 1))
  /-- Each stage `k ≥ 1` lasts at most `varsigma k`. -/
  length : ∀ k, 1 ≤ k → T.pl.t (k + 1) - T.pl.t k ≤ T.pl.varsigma k
  /-- The free growth of layer 1 ends before `log N 1`. -/
  free : T.pl.base.firstFreeLength / Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N 1)
  /-- For some error sizes `Cε` that fit the schedule `Abs10Sched`, every layer `i` has the ring
  site jet bounds at every time from `t_i` to before `Tstar`. -/
  jets : ∃ Cε : ℝ → ℝ, (∀ k, 1 ≤ k → T.pl.Abs10Sched Cε (k + 1)) ∧
    ∀ i : ℕ, ∀ s : ℝ, T.pl.t i ≤ s → s < T.pl.Tstar → SiteJetBoundsRing T (T.epsJRing Cε) i s
  /-- The base frequency, amplitude and rate, the base swirl level `Gbar0`, the radius `r₀` and its
  inverse are at most `log N 1`. -/
  basesmall : T.pl.base.N0 ≤ Real.log (T.pl.N 1) ∧ T.pl.base.A0 ≤ Real.log (T.pl.N 1) ∧
    Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N 1) ∧ b.Gbar0 ≤ Real.log (T.pl.N 1) ∧
    g.r₀⁻¹ ≤ Real.log (T.pl.N 1) ∧ g.r₀ ≤ Real.log (T.pl.N 1)
  /-- Every layer's frequency is above the threshold `NStar`. -/
  thresholds : ∀ m, 1 ≤ m → NStar (T.pl.P m).β ≤ T.pl.N m
  /-- The escalation condition holds at every stage `k ≥ 1`. -/
  esc : ∀ k, 1 ≤ k → SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho k
    (T.pl.P (k + 1)).β
  /-- The `β` follow the halving rule. -/
  halving : SolutionConstruction.Escalation.HalvingRule NStar κc T.pl.frakA T.pl.rho
    (fun n ↦ (T.pl.P n).β)
  /-- The windows of the landed layers hold during every stage. -/
  windows : ∀ k, 1 ≤ k → ∀ t' ∈ T.pl.I k, ∀ m, m + 1 ≤ k → T.pl.WindowsB m (T.pl.tIn m) t'
  /-- During every stage `k ≥ 1`, each layer `1 ≤ m ≤ k` has the ring interval bounds from its
  insertion, the tilt bound `Abandoned` from `t_{m+1}` when `m + 1 ≤ k`, and the stage PDE, force
  and size predicates of `pde`. -/
  older : ∀ k, 1 ≤ k → ∀ t' ∈ T.pl.I k, ∀ m, 1 ≤ m → m ≤ k →
    T.IntervalLRing Cg m (T.pl.tIn m) t' ∧ (m + 1 ≤ k → T.pl.Abandoned m (T.pl.t (m + 1)) t') ∧
    pde.stagePDE T Cr m t' ∧ pde.forceOK T m t' ∧ pde.sizes T Cr m t'
  /-- During every stage, the base layer has the node bounds `Lnode0` and the jet bounds `LjetsBase`
  from time `0`. -/
  base_node : ∀ k, ∀ t' ∈ T.pl.I k, T.Lnode0 Cg 0 t' ∧ T.LjetsBase Cg 0 t'
  /-- The centre travels at most `N₁^(-2+2β₁) P₁` in total. -/
  dtot : ∀ k, ∀ t' ∈ T.pl.I k, T.dTot 0 t' ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1
  /-- Every layer `m ≥ 1` is built (`pde.childBuilt`). -/
  child : ∀ m, 1 ≤ m → pde.childBuilt T Cr m
  /-- The stage conditions hold during every stage `k ≥ 1`. -/
  cond : ∀ k, 1 ≤ k → ∀ t' ∈ T.pl.I k, Tower.StageCond T.pl T.pl k t'
  /-- The drive records hold during every stage. -/
  drive : ∀ k, ∀ t' ∈ T.pl.I k, Tower.StageDrive T.pl T.pl k t'
  /-- Slot bounds of the realized dressing: multiplicative slots at most `0.0015`, linear slot at
  most `3.2·10⁻⁴`, additive slot at most `10⁻¹⁰`. -/
  slotbox : ∀ k, ∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))),
    |T.pl.realEps1 k s| ≤ 0.0015 ∧ |T.pl.realEps2 k s| ≤ 0.0015 ∧ |T.pl.realEps3 k s| ≤ 0.0015 ∧
      |T.pl.realLam k s| ≤ 3.2e-4 ∧ |T.pl.realEta k s| ≤ 1e-10
  /-- Each stage solves a dressed reduced equation, with an additive box for the base stage and the
  realized big and small boxes after it. -/
  dress : ∀ k, ∃ d : ReducedSystem.Dressing, d.IsC1 ∧
          (k = 0 → ∃ εR ηR : ℝ, 0 ≤ εR ∧ εR ≤ 0.0008 ∧ 0 ≤ ηR ∧ ηR ≤ 0.0002 ∧
            d.InAdditiveBox εR ηR) ∧
    (k = 1 → d.InRealizedBigBox) ∧ (2 ≤ k → d.InRealizedSmallBox) ∧
    ReducedSystem.SolvesDressedRs (T.pl.psi0 (k + 1)) d (fun s ↦
          T.pl.tauTilt k (T.pl.ofSlow k s) / T.pl.psi0 (k + 1)) (T.pl.zOf k) 0
      (T.pl.slow k (T.pl.t (k + 1)))
  /-- Stage `1` is a full stage run of the tower over itself, for some control member, with the
  exponent, log-gain and tilt number of layer `1`. -/
  run0 : ∃ c : Tower.ControlMember Tower.flatScheme,
          T.IsStageRun pde K T 0 c (T.pl.P 1).β (T.pl.P 1).Λ (T.pl.P 1).aPrev

/-- The shared core of a ring tower specification, read on its planar tower. -/
theorem TowerSpecRing.toCore {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {NStar Cr Cg : ℝ → ℝ} {b : RingBaseParams g} {T : Tower.TowerData g κc Pr}
    (hT : TowerSpecRing pde K NStar Cr Cg b T) :
    Tower.TowerSpecCore NStar T.pl :=
  { hT with
    t_zero := hT.base.t_zero
    rest := hT.base.rest
    normalisation := hT.base.normalisation
    N0_ge := hT.base.N0_ge
    state := fun k hk ↦ (hT.state k hk).1.toStateCore
    tD_gt := fun k hk ↦ (hT.run k hk).elim fun _ h ↦ h.tD_gt
    params := fun k hk ↦ (hT.params k hk).2
    basesmall := ⟨hT.basesmall.1, hT.basesmall.2.1, hT.basesmall.2.2.1⟩ }

/-- Facts about stage `k + 1` of a ring tower: the ring state through `k + 1`, the velocity law up
to `t_{k+1}`, a stage run with the selected excursion length, parking with `D_sel ∈ [1.47, 1.60]`,
the growth and parameter bounds of the planar step, and the ring records: PDE, sizes and node
records, node bounds at landing, `H2` bounds, base jets, burn-in, `Lnode`, `LnodeGrow`, `Ljets`, the
`ψ₀` floor, and the speed, phase and distance bounds of the centre. -/
@[expose] def StageFactsRing {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (pde : PDEIface g κc Pr)
    (K : (R2 → ℝ) → R2 → R2)
    (NStar Cr Cd Cg Cε En : ℝ → ℝ) (b : RingBaseParams g) (T : Tower.TowerData g κc Pr)
    (k : ℕ) : Prop :=
  T.State pde Cg (k + 1) ∧ T.UsesKOn K k (T.pl.t (k + 1)) ∧
  (∃ h : Tower.flatScheme.u0 ≤ T.pl.Dsel k ∧ T.pl.Dsel k ≤ Tower.flatScheme.Dhi,
    T.IsStageRun pde K T k ⟨T.pl.Dsel k, h.1, h.2⟩ (T.pl.P (k + 1)).β (T.pl.P (k + 1)).Λ
      (T.pl.P (k + 1)).aPrev) ∧
  (T.pl.whatD (k + 1) (T.pl.t (k + 1)) = 0 ∧ T.pl.Dsel k ∈ Icc (1.47 : ℝ) 1.60) ∧
  ((Real.exp (T.pl.P (k + 1)).Λ ≤ T.pl.growth (k + 1) (T.pl.t (k + 1)) ∧
      T.pl.growth (k + 1) (T.pl.t (k + 1)) * (T.pl.P (k + 1)).thetaSeed ≤
        32 * (T.pl.P (k + 1)).thetaPark) ∧
    (T.pl.P (k + 1)).aPrev = T.pl.frakAman k ∧ (T.pl.P (k + 1)).steer = T.pl.steerSched (k + 1)) ∧
  (0.634 * T.pl.rho k ^ (1 / 2 : ℝ) ≤ (T.pl.P (k + 1)).Λ ∧
    0 < T.pl.growth (k + 1) (T.pl.t (k + 1))) ∧
  T.pl.t (k + 1) - T.pl.t k ≤ T.pl.varsigma k ∧
  NStar (T.pl.P (k + 1)).β ≤ T.pl.N (k + 1) ∧
  SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho k (T.pl.P (k + 1)).β ∧
  (2 ≤ k → (SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho k ((T.pl.P k).β / 2) →
      (T.pl.P (k + 1)).β = (T.pl.P k).β / 2) ∧
    (¬ SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho k ((T.pl.P k).β / 2) →
      (T.pl.P (k + 1)).β = (T.pl.P k).β)) ∧
  (∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), ∀ m, m + 1 ≤ k → T.pl.WindowsB m (T.pl.tIn m) t') ∧
  (∀ t' ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), ∀ m, 1 ≤ m → m ≤ k →
    T.IntervalLRing Cg m (T.pl.tIn m) t' ∧ (m + 1 ≤ k → T.pl.Abandoned m (T.pl.t (m + 1)) t') ∧
    pde.stagePDE T Cr m t' ∧ pde.forceOK T m t' ∧ pde.sizes T Cr m t') ∧
  (∀ t' ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), T.Lnode0 Cg 0 t' ∧ T.LjetsBase Cg 0 t' ∧
    T.dTot 0 t' ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1) ∧
  T.pl.Abs10Sched Cε (k + 2) ∧
  (∀ i, i ≤ k + 1 → ∀ s ∈ Icc (T.pl.t i) (T.pl.t (k + 1)),
    SiteJetBoundsRing T (T.epsJRing Cε) i s) ∧
  (Tower.StagePDE pde Cr T k (T.pl.t (k + 1)) ∧ Tower.StageSizes pde Cr T k (T.pl.t (k + 1)) ∧
    Tower.StageNodes En T k (T.pl.t (k + 1)) ∧
      (∀ m, 1 ≤ m → m ≤ k + 1 → ‖T.nodeRel m (T.pl.t m)‖ ≤
        T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cd m ∧
      |inner ℝ (T.pl.xi m (T.pl.t m)) (T.nodeRel m (T.pl.t m))| ≤
          T.pl.N m ^ (-1 + T.betaL m) * T.gaugeL Cd m) ∧
      (∀ m, 1 ≤ m → m ≤ k + 1 → T.pl.H2m m (T.pl.t (k + 1))) ∧
      T.LjetsBase Cg 0 (T.pl.t (k + 1)) ∧
      (∀ m, 1 ≤ m → m ≤ k + 1 → ∀ s ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), (T.pl.N (m - 1))⁻¹ ≤
          2 / (T.nbg m s).sigma κc) ∧
      (∀ m, 1 ≤ m → m + 1 ≤ k + 1 → T.Lnode En m (T.pl.tIn m) (T.pl.t (k + 1))) ∧
      (1 ≤ k + 1 → T.LnodeGrow Cd (k + 1) (T.pl.tIn (k + 1)) (T.pl.t (k + 1))) ∧
      (∀ m, 1 ≤ m → m ≤ k + 1 → T.Ljets En m (T.pl.tIn m) (T.pl.t (k + 1))) ∧
      (∀ j, 1 ≤ j → j + 1 ≤ k + 1 → T.pl.N j ^ (-(T.pl.P j).β / 2) ≤
          T.pl.psi0 (j + 1) * T.pl.gaugeJ Cg j) ∧
      (∀ u ∈ Icc 0 (T.pl.t (k + 1)), ‖T.xcDot u‖ ≤
          16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (speedLetter En) 1 ^ 2) ∧
      (∀ u ∈ Icc 0 (T.pl.t (k + 1)), |T.basePhaseOff u| ≤
          u * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (phaseLetter En) 1)) ∧
      (∀ u ∈ Icc 0 (T.pl.t (k + 1)), T.dTot 0 u ≤
          T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (excLetter En) 1) ∧
      (∀ m, 1 ≤ m → m ≤ k + 1 → 0 < T.pl.psi0 m ∧ T.pl.psi0 m ≤ 1 / 100 ∧ (T.pl.P m).gammaStar ≤
          Real.log (T.pl.N m) ^ (8 / (T.pl.P m).β + 4)) ∧
      (∀ m, 1 ≤ m → m ≤ k + 1 → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧
        T.pl.H1m m C (T.pl.t m) ∧ T.pl.H1m m (1.05 * C) (T.pl.t (k + 1)))) ∧
  (∀ m, 1 ≤ m → m ≤ k + 1 → pde.childBuilt T Cr m) ∧ T.SelfRun pde K (k + 1) ∧
      (∃ (c : Tower.ControlMember Tower.flatScheme) (t₁ : ℝ), T.pl.t k ≤ t₁ ∧ t₁ < T.pl.t (k + 1) ∧
        T.IsPartialRun pde K T (k - 1) c (T.pl.P k).β (T.pl.P k).Λ (T.pl.P k).aPrev t₁ ∧
          T.RunRegular (k - 1) t₁) ∧
      T.RunRegular k (T.pl.t (k + 1)) ∧
  T.BaseOKRing Cg b ∧ T.Ineq911At Cg b ∧
  (∀ t' ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), Tower.StageCond T.pl T.pl k t' ∧
          Tower.StageDrive T.pl T.pl k t') ∧
  (∀ s ∈ Icc 0 (T.pl.slow k (T.pl.t (k + 1))),
    |T.pl.realEps1 k s| ≤ 0.0015 ∧ |T.pl.realEps2 k s| ≤ 0.0015 ∧ |T.pl.realEps3 k s| ≤ 0.0015 ∧
      |T.pl.realLam k s| ≤ 3.2e-4 ∧ |T.pl.realEta k s| ≤ 1e-10) ∧
  (∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
          (2 ≤ k → d.InRealizedSmallBox) ∧
    ReducedSystem.SolvesDressedRs (T.pl.psi0 (k + 1)) d (fun s ↦
          T.pl.tauTilt k (T.pl.ofSlow k s) / T.pl.psi0 (k + 1)) (T.pl.zOf k) 0
      (T.pl.slow k (T.pl.t (k + 1))))

/-- What the base stage of a ring tower provides: the base conditions and base inequalities, the
ring state through stage 1, the velocity law, threshold, a built first layer, the base sizes at most
`log N₁`, a self run of stage 1, the jet bounds, node and jet bounds of the first layer, and the
speed, phase and distance bounds of the centre on `[0, t₁]`. -/
@[expose] def BaseFactsRing {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (pde : PDEIface g κc Pr)
    (K : (R2 → ℝ) → R2 → R2)
    (NStar Cr Cd Cg Cε En : ℝ → ℝ) (b : RingBaseParams g) (T₁ : Tower.TowerData g κc Pr) : Prop :=
  T₁.BaseOKRing Cg b ∧ T₁.Ineq911At Cg b ∧ T₁.State pde Cg 1 ∧ T₁.UsesKOn K 0 (T₁.pl.t 1) ∧
    NStar (T₁.pl.P 1).β ≤ T₁.pl.N 1 ∧ pde.childBuilt T₁ Cr 1 ∧
  T₁.pl.base.firstFreeLength / Real.sqrt (κc * T₁.pl.base.A0) ≤ Real.log (T₁.pl.N 1) ∧
  (T₁.pl.base.N0 ≤ Real.log (T₁.pl.N 1) ∧ T₁.pl.base.A0 ≤ Real.log (T₁.pl.N 1) ∧
    Real.sqrt (κc * T₁.pl.base.A0) ≤ Real.log (T₁.pl.N 1) ∧ b.Gbar0 ≤ Real.log (T₁.pl.N 1) ∧
    g.r₀⁻¹ ≤ Real.log (T₁.pl.N 1) ∧ g.r₀ ≤ Real.log (T₁.pl.N 1)) ∧
  T₁.SelfRun pde K 1 ∧ T₁.RunRegular 0 (T₁.pl.t 1) ∧ T₁.pl.Abs10Sched Cε 2 ∧
  (0 ≤ T₁.epsJRing Cε 0 ∧ T₁.epsJRing Cε 0 ≤ 1e-10 ∧
    T₁.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T₁.pl.psi0Sched 1) ^ 2) ∧
  (∀ i, i ≤ 1 → ∀ s ∈ Icc (T₁.pl.t i) (T₁.pl.t 1), SiteJetBoundsRing T₁ (T₁.epsJRing Cε) i s) ∧
  SolutionConstruction.Escalation.Esc NStar κc T₁.pl.frakA T₁.pl.rho 1 (1 / 80) ∧
  (∃ c : Tower.ControlMember Tower.flatScheme,
    T₁.IsStageRun pde K T₁ 0 c (1 / 80) (T₁.pl.P 1).Λ (T₁.pl.P 1).aPrev) ∧
  (∀ t' ∈ Icc (T₁.pl.t 0) (T₁.pl.t 1), Tower.StageDrive T₁.pl T₁.pl 0 t' ∧ T₁.Lnode0 Cg 0 t' ∧
    T₁.LjetsBase Cg 0 t' ∧
    T₁.dTot 0 t' ≤ T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) * T₁.gaugeL Cg 1) ∧
  (‖T₁.nodeRel 1 (T₁.pl.t 1)‖ ≤ T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) * T₁.gaugeL Cd 1 ∧
    |inner ℝ (T₁.pl.xi 1 (T₁.pl.t 1)) (T₁.nodeRel 1 (T₁.pl.t 1))| ≤
        T₁.pl.N 1 ^ (-1 + T₁.betaL 1) * T₁.gaugeL Cd 1) ∧
  T₁.pl.H2m 1 (T₁.pl.t 1) ∧
  T₁.LjetsBase Cg 0 (T₁.pl.t 1) ∧
  (∀ s ∈ Icc (T₁.pl.t 0) (T₁.pl.t 1), (T₁.pl.N 0)⁻¹ ≤ 2 / (T₁.nbg 1 s).sigma κc) ∧
  (T₁.LnodeGrow Cd 1 (T₁.pl.tIn 1) (T₁.pl.t 1) ∧ T₁.Ljets En 1 (T₁.pl.tIn 1) (T₁.pl.t 1) ∧
    T₁.pl.N 1 ^ (-(T₁.pl.P 1).β / 2) ≤ T₁.pl.psi0 2 * T₁.pl.gaugeJ Cg 1 ∧
    (∀ u ∈ Icc 0 (T₁.pl.t 1), ‖T₁.xcDot u‖ ≤ 16 * T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) *
        T₁.gaugeL (speedLetter En) 1 ^ 2) ∧
    (∀ u ∈ Icc 0 (T₁.pl.t 1), |T₁.basePhaseOff u| ≤
        u * (T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) * T₁.gaugeL (phaseLetter En) 1)) ∧
    (∀ u ∈ Icc 0 (T₁.pl.t 1), T₁.dTot 0 u ≤
        T₁.pl.N 1 ^ (-2 + 2 * T₁.betaL 1) * T₁.gaugeL (excLetter En) 1) ∧
    (∀ m, 1 ≤ m → m ≤ 1 → 0 < T₁.pl.psi0 m ∧ T₁.pl.psi0 m ≤ 1 / 100 ∧ (T₁.pl.P m).gammaStar ≤
        Real.log (T₁.pl.N m) ^ (8 / (T₁.pl.P m).β + 4)) ∧
    (∀ m, 1 ≤ m → m ≤ 1 → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T₁.pl.P m).gauge (Cr (T₁.pl.P m).β) ∧
      T₁.pl.H1m m C (T₁.pl.t m) ∧ T₁.pl.H1m m (1.05 * C) (T₁.pl.t 1)) ∧
    (∀ s ∈ Icc (T₁.pl.t 0) (T₁.pl.t 1), T₁.Lnode0 En 0 s)) ∧
  (∀ s ∈ Icc 0 (T₁.pl.slow 0 (T₁.pl.t 1)), |T₁.pl.realEps1 0 s| ≤ 0.0015 ∧
        |T₁.pl.realEps2 0 s| ≤ 0.0015 ∧
    |T₁.pl.realEps3 0 s| ≤ 0.0015 ∧ |T₁.pl.realLam 0 s| ≤ 3.2e-4 ∧ |T₁.pl.realEta 0 s| ≤ 1e-10) ∧
  (∃ d : ReducedSystem.Dressing, ∃ εR ηR : ℝ, 0 ≤ εR ∧ εR ≤ 0.0008 ∧ 0 ≤ ηR ∧ ηR ≤ 0.0002 ∧ d.IsC1 ∧
        d.InAdditiveBox εR ηR ∧
    ReducedSystem.SolvesDressedRs (T₁.pl.psi0 1) d (fun s ↦
        T₁.pl.tauTilt 0 (T₁.pl.ofSlow 0 s) / T₁.pl.psi0 1)
      (T₁.pl.zOf 0) 0 (T₁.pl.slow 0 (T₁.pl.t 1)))

/-- The ring step theorem as a proposition. For a tower `T₀` with `k ≥ 1`, base conditions, ring
state and self run through stage `k`, base sizes at most `log N₁`, an admissible next exponent
`βnext` (either `β_k` or `β_k/2`), the thresholds, ring jet bounds, node bounds at parking and the
bounds on the centre, there is a tower that agrees with `T₀` through stage `k`, has exponent `βnext`
for layer `k + 1` and satisfies `StageFactsRing` for stage `k`. -/
@[expose] def HStepRing {g : RingGeom} (Pr : Layer.Profiles) (κc : ℝ) (pde : PDEIface g κc Pr)
    (K : (R2 → ℝ) → R2 → R2)
    (NStar Cr Cd Cg Cε En : ℝ → ℝ) (b : RingBaseParams g) : Prop :=
  ∀ (T₀ : Tower.TowerData g κc Pr) (k : ℕ) (βnext : ℝ), 1 ≤ k → T₀.BaseOKRing Cg b →
    T₀.Ineq911At Cg b → T₀.State pde Cg k →
    T₀.UsesKOn K (k - 1) (T₀.pl.t k) → T₀.SelfRun pde K k →
    T₀.pl.base.firstFreeLength / Real.sqrt (κc * T₀.pl.base.A0) ≤ Real.log (T₀.pl.N 1) →
    (T₀.pl.base.N0 ≤ Real.log (T₀.pl.N 1) ∧ T₀.pl.base.A0 ≤ Real.log (T₀.pl.N 1) ∧
      Real.sqrt (κc * T₀.pl.base.A0) ≤ Real.log (T₀.pl.N 1) ∧ b.Gbar0 ≤ Real.log (T₀.pl.N 1) ∧
      g.r₀⁻¹ ≤ Real.log (T₀.pl.N 1) ∧ g.r₀ ≤ Real.log (T₀.pl.N 1)) →
    (∀ m, 1 ≤ m → m ≤ k → pde.childBuilt T₀ Cr m) →
    (βnext = (T₀.pl.P k).β ∨ βnext = (T₀.pl.P k).β / 2) → (2 : ℝ) ^ (-((k : ℝ) - 1)) / 80 ≤ βnext →
    (k = 1 → βnext = 1 / 80) →
    (2 ≤ k →
      (SolutionConstruction.Escalation.Esc NStar κc T₀.pl.frakA T₀.pl.rho k ((T₀.pl.P k).β / 2) →
      βnext = (T₀.pl.P k).β / 2) ∧
      (¬ SolutionConstruction.Escalation.Esc NStar κc T₀.pl.frakA T₀.pl.rho k ((T₀.pl.P k).β / 2) →
        βnext = (T₀.pl.P k).β)) →
    SolutionConstruction.Escalation.Esc NStar κc T₀.pl.frakA T₀.pl.rho k βnext →
    (∀ m, 1 ≤ m → m ≤ k → NStar (T₀.pl.P m).β ≤ T₀.pl.N m) →
    T₀.pl.Abs10Sched Cε (k + 1) →
    (∀ i, i ≤ k → ∀ s ∈ Icc (T₀.pl.t i) (T₀.pl.t k), SiteJetBoundsRing T₀ (T₀.epsJRing Cε) i s) →
    (0 ≤ T₀.epsJRing Cε 0 ∧ T₀.epsJRing Cε 0 ≤ 1e-10 ∧
      T₀.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T₀.pl.psi0Sched 1) ^ 2) →
    (∀ m, 1 ≤ m → m ≤ k → ‖T₀.nodeRel m (T₀.pl.t m)‖ ≤
      T₀.pl.N m ^ (-2 + 2 * T₀.betaL m) * T₀.gaugeL Cd m ∧
      |inner ℝ (T₀.pl.xi m (T₀.pl.t m)) (T₀.nodeRel m (T₀.pl.t m))| ≤
          T₀.pl.N m ^ (-1 + T₀.betaL m) * T₀.gaugeL Cd m) →
    (∀ m, 1 ≤ m → m ≤ k → T₀.pl.H2m m (T₀.pl.t k)) →
    T₀.LjetsBase Cg 0 (T₀.pl.t k) →
    (∀ m, 1 ≤ m → m + 1 ≤ k → T₀.Lnode En m (T₀.pl.tIn m) (T₀.pl.t k)) →
    (1 ≤ k → T₀.LnodeGrow Cd k (T₀.pl.tIn k) (T₀.pl.t k)) →
    (∀ m, 1 ≤ m → m ≤ k → T₀.Ljets En m (T₀.pl.tIn m) (T₀.pl.t k)) →
    (∀ j, 1 ≤ j → j + 1 ≤ k → T₀.pl.N j ^ (-(T₀.pl.P j).β / 2) ≤
          T₀.pl.psi0 (j + 1) * T₀.pl.gaugeJ Cg j) →
    (∀ u ∈ Icc 0 (T₀.pl.t k), ‖T₀.xcDot u‖ ≤ 16 * T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) *
          T₀.gaugeL (speedLetter En) 1 ^ 2) →
    (∀ u ∈ Icc 0 (T₀.pl.t k), |T₀.basePhaseOff u| ≤
          u * (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL (phaseLetter En) 1)) →
    (∀ u ∈ Icc 0 (T₀.pl.t k), T₀.dTot 0 u ≤
          T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL (excLetter En) 1) →
    (∀ m, 1 ≤ m → m ≤ k → 0 < T₀.pl.psi0 m ∧ T₀.pl.psi0 m ≤ 1 / 100 ∧ (T₀.pl.P m).gammaStar ≤
          Real.log (T₀.pl.N m) ^ (8 / (T₀.pl.P m).β + 4)) →
    (∀ m, 1 ≤ m → m ≤ k → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T₀.pl.P m).gauge (Cr (T₀.pl.P m).β) ∧
      T₀.pl.H1m m C (T₀.pl.t m) ∧ T₀.pl.H1m m (1.05 * C) (T₀.pl.t k)) →
    ∃ T : Tower.TowerData g κc Pr, T₀.AgreesUpTo T k ∧ (T.pl.P (k + 1)).β = βnext ∧
          StageFactsRing pde K NStar Cr Cd Cg Cε En b T k ∧
      SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho (k + 1) βnext

end Tower
end EulerBlowup.Ring
