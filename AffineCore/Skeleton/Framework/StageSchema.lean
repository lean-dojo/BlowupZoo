/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.Protocol
import AffineCore.Framework.ODE.FieldData
import AffineCore.Framework.ODE.Hitting
import AffineCore.Framework.ODE.Root
import AffineCore.Framework.ODE.Param
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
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
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Monotonicity.Lemmas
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
# The stage schema

We state once, for an abstract stage, what must be checked about the boxes of its three phases, and
prove once that these checks give the stage its conclusions. `StageLeaves` lists the checks: an
open state set, smooth fields affine in the kick strength, well-formed run data for growth, blend
and steer, the initial states and the recoveries of each phase, the hit of the growth target and the
signs of the landing function at `0` and `lamMax`.

## Main results

* `StageLeaves.conclusions`: the leaves give `StageConclusions`, that is, no default branch, the hit
  time `ta`, the recovered runs of the three phases, a continuous landing function, and its least
  root `lam` in `(0, lamMax]` with the landing function negative below it.

## How it works

Each phase is a bootstrap. Its run data name observables with assumed bounds and strictly smaller
recovered bounds, together with a compact set inside the open set of admissible states, and its
recovery leaf says that a run which keeps the assumed bounds keeps the recovered ones. Since the
field is `C^1`, `ODE.closed_open_of_contDiffOn` turns this into a run over the whole phase that
stays in the recovered bands (`growth_run`, `blend_run`, `steer_run`). The growth amplitude is
continuous along the growth run, so `ODE.hitTime_spec` gives the first time `ta` at which it reaches
the target (`hit_facts`), and uniqueness of solutions makes the run without kick equal to the growth
run up to `ta` (`preSteer_eq_growth`). The landing function is continuous in the kick strength
because the field is affine in it (`landing_continuousOn`, through
`ODE.continuousOn_param_observable`). With its signs at `0` and `lamMax`, `ODE.leastRoot_spec`
picks the least root (`root_facts`). Chapter 18 of the book ("The stage schema") describes the same
proof.
-/

public section

noncomputable section

open Set Filter Topology


namespace AffineCore
namespace Protocol
namespace StageSetup

/-- One-sided run data on states with `m + 1` layers: observables `g i` with assumed bounds
`g i ≤ bnd i`, narrower recovered bounds `g i ≤ bnd' i` and a compact set `C`. -/
structure RunData (m : ℕ) where
  /-- The number of constraints. -/
  n : ℕ
  /-- The constrained observables. -/
  g : Fin n → StageState (m + 1) → ℝ
  /-- The assumed bounds. -/
  bnd : Fin n → ℝ
  /-- The recovered bounds. -/
  bnd' : Fin n → ℝ
  /-- The set that holds every recovered state. -/
  C : Set (StageState (m + 1))

namespace RunData

/-- The state satisfies every assumed bound. -/
@[expose]
def Assumed {m : ℕ} (D : RunData m) (x : StageState (m + 1)) : Prop := ∀ i, D.g i x ≤ D.bnd i

/-- The state lies in `C` and satisfies every recovered bound. -/
@[expose] def Recovered {m : ℕ} (D : RunData m) (x : StageState (m + 1)) : Prop :=
  x ∈ D.C ∧ ∀ i, D.g i x ≤ D.bnd' i

/-- Run data are well formed on `U` when `C` is a compact subset of `U`, the observables are
continuous on `U` and each recovered bound is strictly below the assumed one. -/
structure WellFormed {m : ℕ} (D : RunData m) (U : Set (StageState (m + 1))) : Prop where
  /-- The recovered set is compact. -/
  compact : IsCompact D.C
  /-- The recovered set lies in `U`. -/
  subset : D.C ⊆ U
  /-- Every observable is continuous on `U`. -/
  cont : ∀ i, ContinuousOn (D.g i) U
  /-- Each recovered bound is strictly below its assumed bound. -/
  strict : ∀ i, D.bnd' i < D.bnd i

end RunData

/-- The run data of one stage: one for each of the growth, blend and steer phases, and the time
`taMax` within which growth must hit its target. -/
structure StageRunData (m : ℕ) where
  /-- Run data of the growth phase. -/
  G : RunData m
  /-- Run data of the blend phase. -/
  B : RunData m
  /-- Run data of the steer phase. -/
  St : RunData m

  /-- The growth phase hits its target within time `taMax` of the planting time. -/
  taMax : ℝ

/-- What must be checked about one stage `S` with run data `D`. Each phase contributes well-formed
run data, a starting state in its recovered bands and a recovery clause. The rest are the smoothness
of the fields, their agreement before `ta` and `t1`, the affine dependence on the kick strength, the
lengths of the phases, the growth hit and the signs of the landing function. -/
structure StageLeaves (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ} (S : StageSetup m)
    (D : StageRunData m) : Prop where

  /-- The set `S.U th` of admissible states is open. -/
  isOpen : IsOpen (S.U th)

  /-- The growth field is `C^1` in time and state on the admissible states. -/
  smooth_growth : ContDiffOn ℝ 1 (fun p : ℝ × StageState (m + 1) ↦
    StageField.growthField pr S.P p.1 p.2)
    (univ ×ˢ S.U th)

  /-- The field without kick is `C^1` in time and state on the admissible states. -/
  smooth_pre : ContDiffOn ℝ 1 (fun p : ℝ × StageState (m + 1) ↦ S.preField pr th p.1 p.2)
    (univ ×ˢ S.U th)

  /-- For every kick strength the stage field is `C^1` in time and state on the admissible
  states. -/
  smooth_field : ∀ l : ℝ, ContDiffOn ℝ 1 (fun p : ℝ × StageState (m + 1) ↦
    S.fieldAt pr th l p.1 p.2)
    (univ ×ˢ S.U th)

  /-- The stage field is affine in the kick strength, with a `C^1` coefficient. -/
  affine : ∃ f1 : ℝ → StageState (m + 1) → StageState (m + 1),
    ContDiffOn ℝ 1 (fun p : ℝ × StageState (m + 1) ↦ f1 p.1 p.2) (univ ×ˢ S.U th) ∧
    ∀ l t x, S.fieldAt pr th l t x = S.fieldAt pr th 0 t x + l • f1 t x

  /-- Before `ta` the stage field is the growth field, whatever the kick strength. -/
  agree_growth : ∀ l t x, t ≤ S.ta pr th → S.fieldAt pr th l t x = StageField.growthField pr S.P t x

  /-- Before `t1` the stage field is the field without kick, whatever the kick strength. -/
  agree_free : ∀ l t x, t ≤ S.t1 pr th → S.fieldAt pr th l t x = S.preField pr th t x

  /-- The growth run data are well formed. -/
  wfG : D.G.WellFormed (S.U th)
  /-- The blend run data are well formed. -/
  wfB : D.B.WellFormed (S.U th)
  /-- The steer run data are well formed. -/
  wfS : D.St.WellFormed (S.U th)

  /-- The blend and steer have nonnegative lengths and the kick range `lamMax` is positive. -/
  lengths : 0 ≤ S.inp.blendLen / S.inp.Gam ∧ 0 ≤ S.inp.steerLen / S.inp.Gam ∧ 0 < S.inp.lamMax
  /-- `taMax` is positive and the three phases fit in the horizon of the stage. -/
  fit : 0 < D.taMax ∧ D.taMax + S.inp.blendLen / S.inp.Gam +
    S.inp.steerLen / S.inp.Gam ≤ S.inp.horizon

  /-- The planted state lies in the recovered growth bands. -/
  initG : D.G.Recovered S.x0

  /-- Recovery for growth: a growth solution from the planted state that stays in the assumed growth
  bands up to `c ≤ thor` stays in the recovered ones up to `c`. -/
  recoverG : ∀ c ∈ Icc S.tin (S.thor), ∀ x : ℝ → StageState (m + 1),
    ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin c x → x S.tin = S.x0 →
    (∀ t ∈ Icc S.tin c, D.G.Assumed (x t)) → ∀ t ∈ Icc S.tin c, D.G.Recovered (x t)

  /-- Along a recovered growth run the growth amplitude starts below the target, reaches it by time
  `tin + taMax`, and is strictly increasing. -/
  hits : (∀ t ∈ Icc S.tin (S.thor), D.G.Recovered (S.virtualGrowth pr th t)) →
    ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin (S.thor) (S.virtualGrowth pr th) →
    S.growthAmp pr th S.tin < S.inp.target ∧ S.inp.target ≤ S.growthAmp pr th (S.tin + D.taMax) ∧
    StrictMonoOn (S.growthAmp pr th) (Icc S.tin (S.thor))

  /-- Along a recovered growth run that hits the target at `ta`, the state at `ta` lies in the
  recovered blend bands. -/
  initB : (∀ t ∈ Icc S.tin (S.thor), D.G.Recovered (S.virtualGrowth pr th t)) →
    ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin (S.thor) (S.virtualGrowth pr th) →
    S.growthAmp pr th (S.ta pr th) = S.inp.target →
    D.B.Recovered (S.virtualGrowth pr th (S.ta pr th))

  /-- Recovery for the blend: a solution of the field without kick from the state at `ta` that stays
  in the assumed blend bands up to `c ≤ t1` stays in the recovered ones up to `c`. -/
  recoverB : (∀ t ∈ Icc S.tin (S.thor), D.G.Recovered (S.virtualGrowth pr th t)) →
    ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin (S.thor) (S.virtualGrowth pr th) →
    S.growthAmp pr th (S.ta pr th) = S.inp.target →
    ∀ c ∈ Icc (S.ta pr th) (S.t1 pr th), ∀ x : ℝ → StageState (m + 1),
    ODE.SolvesOn (S.preField pr th) (S.U th) (S.ta pr th) c x →
    x (S.ta pr th) = S.virtualGrowth pr th (S.ta pr th) →
    (∀ t ∈ Icc (S.ta pr th) c, D.B.Assumed (x t)) → ∀ t ∈ Icc (S.ta pr th) c, D.B.Recovered (x t)

  /-- After recovered growth and blend runs, the state at `t1` lies in the recovered steer bands. -/
  initS : (∀ t ∈ Icc S.tin (S.thor), D.G.Recovered (S.virtualGrowth pr th t)) →
    ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin (S.thor) (S.virtualGrowth pr th) →
    S.growthAmp pr th (S.ta pr th) = S.inp.target →
    EqOn (S.preSteer pr th) (S.virtualGrowth pr th) (Icc S.tin (S.ta pr th)) →
    ODE.SolvesOn (S.preField pr th) (S.U th) S.tin (S.t1 pr th) (S.preSteer pr th) →
    (∀ t ∈ Icc (S.ta pr th) (S.t1 pr th), D.B.Recovered (S.preSteer pr th t)) →
    D.St.Recovered (S.preSteer pr th (S.t1 pr th))

  /-- Recovery for the steer: for every kick strength in `[0, lamMax]`, a solution of the stage
  field from the state at `t1` that stays in the assumed steer bands up to `c ≤ tb` stays in the
  recovered ones up to `c`. -/
  recoverS : (∀ t ∈ Icc S.tin (S.thor), D.G.Recovered (S.virtualGrowth pr th t)) →
    ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin (S.thor) (S.virtualGrowth pr th) →
    S.growthAmp pr th (S.ta pr th) = S.inp.target →
    EqOn (S.preSteer pr th) (S.virtualGrowth pr th) (Icc S.tin (S.ta pr th)) →
    ODE.SolvesOn (S.preField pr th) (S.U th) S.tin (S.t1 pr th) (S.preSteer pr th) →
    (∀ t ∈ Icc (S.ta pr th) (S.t1 pr th), D.B.Recovered (S.preSteer pr th t)) →
    ∀ l ∈ Icc 0 S.inp.lamMax, ∀ c ∈ Icc (S.t1 pr th) (S.tb pr th), ∀ x : ℝ → StageState (m + 1),
    ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) c x →
    x (S.t1 pr th) = S.preSteer pr th (S.t1 pr th) →
    (∀ t ∈ Icc (S.t1 pr th) c, D.St.Assumed (x t)) → ∀ t ∈ Icc (S.t1 pr th) c, D.St.Recovered (x t)

  /-- After recovered runs of all three phases, the landing function is negative at `0` and
  nonnegative at `lamMax`. -/
  signs : (∀ t ∈ Icc S.tin (S.ta pr th), D.G.Recovered (S.virtualGrowth pr th t)) →
    ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin (S.thor) (S.virtualGrowth pr th) →
    S.growthAmp pr th (S.ta pr th) = S.inp.target →
    EqOn (S.preSteer pr th) (S.virtualGrowth pr th) (Icc S.tin (S.ta pr th)) →
    ODE.SolvesOn (S.preField pr th) (S.U th) S.tin (S.t1 pr th) (S.preSteer pr th) →
    (∀ t ∈ Icc (S.ta pr th) (S.t1 pr th), D.B.Recovered (S.preSteer pr th t)) →
    (∀ l ∈ Icc 0 S.inp.lamMax, ODE.SolvesOn (S.fieldAt pr th l) (S.U th) S.tin (S.tb pr th)
      (S.family pr th l) ∧
      EqOn (S.family pr th l) (S.preSteer pr th) (Icc S.tin (S.t1 pr th)) ∧
      ∀ t ∈ Icc (S.t1 pr th) (S.tb pr th), D.St.Recovered (S.family pr th l t)) →
    S.landing pr th 0 < 0 ∧ 0 ≤ S.landing pr th S.inp.lamMax

/-- What the stage schema concludes about a stage: no default branch, the hit time `ta` in
`(tin, tin + taMax]` with the growth amplitude below target before it, the solutions and recovered
bands of the three phases, a continuous landing function, and its least root `lam` in `(0, lamMax]`
with the landing function negative on `[0, lam)` and the stage trajectory taken at `lam`. -/
structure StageConclusions (pr : SteerProfiles) (th : StageField.Thresholds) {m : ℕ}
    (S : StageSetup m)
    (D : StageRunData m) : Prop where
  /-- No step of the stage takes a default branch. -/
  noDefault : S.NoDefault pr th
  /-- The hit time lies in `(tin, tin + taMax]`. -/
  ta_mem : S.ta pr th ∈ Ioc S.tin (S.tin + D.taMax)
  /-- The growth amplitude equals the target at `ta`. -/
  hit : S.growthAmp pr th (S.ta pr th) = S.inp.target
  /-- The growth amplitude is below the target before `ta`. -/
  before_hit : ∀ t ∈ Ico S.tin (S.ta pr th), S.growthAmp pr th t < S.inp.target
  /-- The stage ends before its horizon. -/
  tb_le_thor : S.tb pr th ≤ S.thor
  /-- The virtual growth run solves the growth field up to the horizon. -/
  growth_solves : ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin (S.thor)
    (S.virtualGrowth pr th)
  /-- The virtual growth run stays in the recovered growth bands up to the horizon. -/
  growth_recovered : ∀ t ∈ Icc S.tin (S.thor), D.G.Recovered (S.virtualGrowth pr th t)
  /-- For every kick strength the run equals the growth run up to `ta`. -/
  family_eq_growth : ∀ l ∈ Icc 0 S.inp.lamMax,
    EqOn (S.family pr th l) (S.virtualGrowth pr th) (Icc S.tin (S.ta pr th))
  /-- For every kick strength the run equals the run without kick up to `t1`. -/
  family_eq_pre : ∀ l ∈ Icc 0 S.inp.lamMax,
    EqOn (S.family pr th l) (S.preSteer pr th) (Icc S.tin (S.t1 pr th))
  /-- The run without kick stays in the recovered blend bands on `[ta, t1]`. -/
  pre_recovered : ∀ t ∈ Icc (S.ta pr th) (S.t1 pr th), D.B.Recovered (S.preSteer pr th t)
  /-- For every kick strength the run solves the stage field up to `tb`. -/
  family_solves : ∀ l ∈ Icc 0 S.inp.lamMax,
    ODE.SolvesOn (S.fieldAt pr th l) (S.U th) S.tin (S.tb pr th) (S.family pr th l)
  /-- For every kick strength the run stays in the recovered steer bands on `[t1, tb]`. -/
  family_recovered : ∀ l ∈ Icc 0 S.inp.lamMax, ∀ t ∈ Icc (S.t1 pr th) (S.tb pr th),
    D.St.Recovered (S.family pr th l t)
  /-- The landing function is continuous on `[0, lamMax]`. -/
  landing_continuous : ContinuousOn (S.landing pr th) (Icc 0 S.inp.lamMax)
  /-- The landing root lies in `(0, lamMax]`. -/
  lam_mem : S.lam pr th ∈ Ioc 0 S.inp.lamMax
  /-- The landing function vanishes at the landing root. -/
  lam_root : S.landing pr th (S.lam pr th) = 0
  /-- The landing function is negative below the landing root. -/
  neg_below : ∀ l ∈ Ico 0 (S.lam pr th), S.landing pr th l < 0
  /-- The stage trajectory is the run with the kick strength `lam`. -/
  traj_eq : S.traj pr th = S.family pr th (S.lam pr th)

namespace StageLeaves

/-- The horizon of a stage with leaves is positive. -/
private theorem horizon_pos {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) : 0 < S.inp.horizon := by
  obtain ⟨h1, h2, _⟩ := L.lengths
  obtain ⟨h3, h4⟩ := L.fit
  linarith

/-- The planting time is at most the horizon end `thor`. -/
theorem tin_le_thor {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m}
    (L : StageLeaves pr th S D) : S.tin ≤ S.thor := by
  have := L.horizon_pos
  change S.tin ≤ S.tin + S.inp.horizon
  linarith

/-- The product of the time line with the admissible states is open. -/
private theorem prod_open {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) : IsOpen ((univ : Set ℝ) ×ˢ S.U th) := isOpen_univ.prod L.isOpen

/-- The growth phase in the schema: the bootstrap shows that the growth solution from the planted
state exists up to the horizon and stays in the recovered growth bands. -/
private theorem growth_run {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) :
    ODE.Solvable (StageField.growthField pr S.P) (S.U th) S.tin S.x0 (S.thor) ∧
      ∀ t ∈ Icc S.tin (S.thor), D.G.Recovered (S.virtualGrowth pr th t) := by
  have key := ODE.closed_open_of_contDiffOn (ι := Fin D.G.n) (v := StageField.growthField pr S.P)
    (O := (univ : Set ℝ) ×ˢ S.U th) (U := S.U th) (C := D.G.C) (g := D.G.g) (bnd := D.G.bnd)
    (bnd' := D.G.bnd') (t0 := S.tin) (t1 := S.thor) (x0 := S.x0)
    L.tin_le_thor L.prod_open L.smooth_growth L.isOpen L.wfG.compact L.wfG.subset
    (Set.prod_mono (subset_univ _) le_rfl) L.wfG.cont L.wfG.strict L.initG.1 L.initG.2 ?_
  · exact key
  · intro c hc x hx hx0 hass
    exact L.recoverG c hc x hx hx0 hass

/-- Solutions of the growth field in the admissible states are unique, since the field is `C^1`. -/
private theorem growth_unique {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) (T : ℝ) :
    ODE.UniqueSolutions (StageField.growthField pr S.P) (S.U th) S.tin T :=
  ODE.uniqueSolutions_of_contDiffOn L.prod_open L.smooth_growth L.isOpen
    (Set.prod_mono (subset_univ _) le_rfl)

/-- Solutions of the field without kick in the admissible states are unique. -/
private theorem pre_unique {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) (t0 T : ℝ) : ODE.UniqueSolutions (S.preField pr th) (S.U th) t0 T :=
  ODE.uniqueSolutions_of_contDiffOn L.prod_open L.smooth_pre L.isOpen
    (Set.prod_mono (subset_univ _) le_rfl)

/-- For every kick strength, solutions of the stage field in the admissible states are unique. -/
private theorem field_unique {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) (l t0 T : ℝ) :
      ODE.UniqueSolutions (S.fieldAt pr th l) (S.U th) t0 T :=
  ODE.uniqueSolutions_of_contDiffOn L.prod_open (L.smooth_field l) L.isOpen
    (Set.prod_mono (subset_univ _) le_rfl)

/-- The virtual growth run solves the growth field up to the horizon. -/
theorem growth_solves {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m}
    (L : StageLeaves pr th S D) :
    ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin (S.thor) (S.virtualGrowth pr th) :=
  ODE.flow_solvesOn (L.growth_unique _) L.growth_run.1

/-- The growth amplitude along the virtual growth run is continuous up to the horizon. -/
private theorem growthAmp_continuousOn {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) : ContinuousOn (S.growthAmp pr th) (Icc S.tin (S.thor)) := by
  have h := L.growth_solves.cont
  exact ((StageState.continuous_Theta (Fin.last m)).comp_continuousOn h).neg

/-- The growth amplitude hits the target at `ta`, which lies in `(tin, tin + taMax]`, and is below
the target before `ta`. -/
private theorem hit_facts {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) :
    S.ta pr th ∈ Ioc S.tin (S.tin + D.taMax) ∧ S.growthAmp pr th (S.ta pr th) = S.inp.target ∧
      ∀ t ∈ Ico S.tin (S.ta pr th), S.growthAmp pr th t < S.inp.target := by
  obtain ⟨hlow, hreach, hmono⟩ := L.hits L.growth_run.2 L.growth_solves
  obtain ⟨htaMax, hfit⟩ := L.fit
  obtain ⟨hb, hs, _⟩ := L.lengths
  have hmem : S.tin + D.taMax ∈ Icc S.tin (S.thor) := by
    refine ⟨by linarith, ?_⟩
    change S.tin + D.taMax ≤ S.tin + S.inp.horizon
    linarith
  have hthor : S.inp.target ≤ S.growthAmp pr th (S.thor) := by
    rcases eq_or_lt_of_le hmem.2 with h | h
    · rw [← h]; exact hreach
    · exact hreach.trans (hmono hmem ⟨L.tin_le_thor, le_rfl⟩ h).le
  obtain ⟨hIoc, heq, hbefore⟩ :=
    ODE.hitTime_spec L.tin_le_thor L.growthAmp_continuousOn hlow hthor
  have hle : S.ta pr th ≤ S.tin + D.taMax := ODE.hitTime_le_of_le hmem hreach
  exact ⟨⟨hIoc.1, hle⟩, heq, hbefore⟩

/-- The hit time lies between the planting time and the horizon end. -/
private theorem ta_mem_Icc {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) : S.ta pr th ∈ Icc S.tin (S.thor) := by
  obtain ⟨⟨h1, h2⟩, _, _⟩ := L.hit_facts
  obtain ⟨_, hfit⟩ := L.fit
  obtain ⟨hb, hs, _⟩ := L.lengths
  refine ⟨h1.le, ?_⟩
  change S.ta pr th ≤ S.tin + S.inp.horizon
  linarith

/-- The blend starts no later than it ends. -/
theorem ta_le_t1 {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m}
    (L : StageLeaves pr th S D) : S.ta pr th ≤ S.t1 pr th := by
  obtain ⟨hb, _, _⟩ := L.lengths
  change S.ta pr th ≤ S.ta pr th + S.inp.blendLen / S.inp.Gam
  linarith

/-- The steer starts no later than it ends. -/
theorem t1_le_tb {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m}
    (L : StageLeaves pr th S D) : S.t1 pr th ≤ S.tb pr th := by
  obtain ⟨_, hs, _⟩ := L.lengths
  change S.t1 pr th ≤ S.t1 pr th + S.inp.steerLen / S.inp.Gam
  linarith

/-- The stage ends before its horizon, since the three phases fit in it. -/
theorem tb_le_thor {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m}
    (L : StageLeaves pr th S D) : S.tb pr th ≤ S.thor := by
  obtain ⟨⟨_, h2⟩, _, _⟩ := L.hit_facts
  obtain ⟨_, hfit⟩ := L.fit
  change S.ta pr th + S.inp.blendLen / S.inp.Gam + S.inp.steerLen / S.inp.Gam ≤
      S.tin + S.inp.horizon
  linarith

/-- The virtual growth run starts at the planted state. -/
theorem virtualGrowth_self {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} : S.virtualGrowth pr th S.tin = S.x0 := ODE.flow_self

/-- The run without kick starts at the planted state. -/
private theorem preSteer_self {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} :
    S.preSteer pr th S.tin = S.x0 := ODE.flow_self

/-- For every kick strength, the run starts at the planted state. -/
theorem family_self {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    (l : ℝ) : S.family pr th l S.tin = S.x0 := ODE.flow_self

/-- Up to `ta` the virtual growth run also solves the field without kick, which agrees with the
growth field there. -/
private theorem growth_solves_pre {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) :
    ODE.SolvesOn (S.preField pr th) (S.U th) S.tin (S.ta pr th) (S.virtualGrowth pr th) := by
  refine (L.growth_solves.mono le_rfl L.ta_mem_Icc.2).congr_field ?_
  intro t ht
  rw [← L.agree_free 0 t _ (ht.2.le.trans L.ta_le_t1), L.agree_growth 0 t _ ht.2.le]

/-- The run without kick equals the virtual growth run up to `ta`, by uniqueness. -/
private theorem preSteer_eq_growth {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) :
    EqOn (S.preSteer pr th) (S.virtualGrowth pr th) (Icc S.tin (S.ta pr th)) :=
  ODE.flow_eqOn (L.pre_unique _ _) L.growth_solves_pre virtualGrowth_self

/-- The blend phase in the schema: the run without kick exists up to `t1` and stays in the recovered
blend bands on `[ta, t1]`. -/
private theorem blend_run {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) :
    ODE.SolvesOn (S.preField pr th) (S.U th) S.tin (S.t1 pr th) (S.preSteer pr th) ∧
      ∀ t ∈ Icc (S.ta pr th) (S.t1 pr th), D.B.Recovered (S.preSteer pr th t) := by
  obtain ⟨_, hhit, _⟩ := L.hit_facts
  have hG := L.growth_run.2
  set xa := S.virtualGrowth pr th (S.ta pr th)
  have hinit := L.initB hG L.growth_solves hhit
  have key := ODE.closed_open_of_contDiffOn (ι := Fin D.B.n) (v := S.preField pr th)
    (O := (univ : Set ℝ) ×ˢ S.U th) (U := S.U th) (C := D.B.C) (g := D.B.g) (bnd := D.B.bnd)
    (bnd' := D.B.bnd') (t0 := S.ta pr th) (t1 := S.t1 pr th) (x0 := xa)
    L.ta_le_t1 L.prod_open L.smooth_pre L.isOpen L.wfB.compact L.wfB.subset
    (Set.prod_mono (subset_univ _) le_rfl) L.wfB.cont L.wfB.strict hinit.1 hinit.2
    (fun c hc x hx hx0 hass ↦ L.recoverB hG L.growth_solves hhit c hc x hx hx0 hass)
  obtain ⟨hsolv, hrec⟩ := key
  set y := ODE.flow (S.preField pr th) (S.U th) (S.ta pr th) xa
  have hy_sol : ODE.SolvesOn (S.preField pr th) (S.U th) (S.ta pr th) (S.t1 pr th) y :=
    ODE.flow_solvesOn (L.pre_unique _ _) hsolv
  have hy0 : y (S.ta pr th) = xa := ODE.flow_self
  have hcont : ContinuousOn (fun p : ℝ × StageState (m + 1) ↦ S.preField pr th p.1 p.2)
      (Icc S.tin (S.t1 pr th) ×ˢ S.U th) :=
    L.smooth_pre.continuousOn.mono (Set.prod_mono (subset_univ _) le_rfl)
  have hglue := ODE.SolvesOn.append L.growth_solves_pre hy_sol L.ta_mem_Icc.1
      L.ta_le_t1 hy0.symm hcont
  have hglue0 : (fun t ↦ if t ≤ S.ta pr th then S.virtualGrowth pr th t else y t) S.tin = S.x0 := by
    simp only [ite_eq_left L.ta_mem_Icc.1]
    exact virtualGrowth_self
  have heq := ODE.flow_eqOn (L.pre_unique _ _) hglue hglue0
  have hpre_sol : ODE.SolvesOn (S.preField pr th) (S.U th) S.tin (S.t1 pr th) (S.preSteer pr th) :=
    hglue.congr (fun t ht ↦ (heq ht).symm)
  refine ⟨hpre_sol, ?_⟩
  have heq2 : EqOn y (S.preSteer pr th) (Icc (S.ta pr th) (S.t1 pr th)) := by
    have h1 : ODE.SolvesOn (S.preField pr th) (S.U th) (S.ta pr th) (S.t1 pr th)
        (S.preSteer pr th) :=
      hpre_sol.mono L.ta_mem_Icc.1 le_rfl
    have h0 : S.preSteer pr th (S.ta pr th) = xa := L.preSteer_eq_growth ⟨L.ta_mem_Icc.1, le_rfl⟩
    exact ODE.flow_eqOn (L.pre_unique _ _) h1 h0
  intro t ht
  rw [← heq2 ht]
  exact hrec t ht

/-- For every kick strength the run without kick solves the stage field up to `t1`, where the two
fields agree. -/
private theorem pre_solves_field {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) (l : ℝ) :
    ODE.SolvesOn (S.fieldAt pr th l) (S.U th) S.tin (S.t1 pr th) (S.preSteer pr th) := by
  refine L.blend_run.1.congr_field ?_
  intro t ht
  rw [L.agree_free l t _ ht.2.le]

/-- The steer phase in the schema: for a kick strength in `[0, lamMax]` the run exists up to `tb`,
equals the run without kick up to `t1` and stays in the recovered steer bands on `[t1, tb]`. -/
private theorem steer_run {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) (l : ℝ) (hl : l ∈ Icc 0 S.inp.lamMax) :
    ODE.SolvesOn (S.fieldAt pr th l) (S.U th) S.tin (S.tb pr th) (S.family pr th l) ∧
      EqOn (S.family pr th l) (S.preSteer pr th) (Icc S.tin (S.t1 pr th)) ∧
      ∀ t ∈ Icc (S.t1 pr th) (S.tb pr th), D.St.Recovered (S.family pr th l t) := by
  obtain ⟨hpre_sol, hBrec⟩ := L.blend_run
  have hG := L.growth_run.2
  set x1 := S.preSteer pr th (S.t1 pr th) with hx1
  obtain ⟨_, hhit, _⟩ := L.hit_facts
  have hinit := L.initS hG L.growth_solves hhit L.preSteer_eq_growth hpre_sol hBrec
  have key := ODE.closed_open_of_contDiffOn (ι := Fin D.St.n) (v := S.fieldAt pr th l)
    (O := (univ : Set ℝ) ×ˢ S.U th) (U := S.U th) (C := D.St.C) (g := D.St.g) (bnd := D.St.bnd)
    (bnd' := D.St.bnd') (t0 := S.t1 pr th) (t1 := S.tb pr th) (x0 := x1)
    L.t1_le_tb L.prod_open (L.smooth_field l) L.isOpen L.wfS.compact L.wfS.subset
    (Set.prod_mono (subset_univ _) le_rfl) L.wfS.cont L.wfS.strict hinit.1 hinit.2
    (fun c hc x hx hx0 hass ↦
      L.recoverS hG L.growth_solves hhit L.preSteer_eq_growth hpre_sol hBrec l
      hl c hc x hx hx0 hass)
  obtain ⟨hsolv, hrec⟩ := key
  set z := ODE.flow (S.fieldAt pr th l) (S.U th) (S.t1 pr th) x1
  have hz_sol : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) (S.tb pr th) z :=
    ODE.flow_solvesOn (L.field_unique _ _ _) hsolv
  have hz0 : z (S.t1 pr th) = x1 := ODE.flow_self
  have hcont : ContinuousOn (fun p : ℝ × StageState (m + 1) ↦ S.fieldAt pr th l p.1 p.2)
      (Icc S.tin (S.tb pr th) ×ˢ S.U th) :=
    (L.smooth_field l).continuousOn.mono (Set.prod_mono (subset_univ _) le_rfl)
  have htin_t1 : S.tin ≤ S.t1 pr th := L.ta_mem_Icc.1.trans L.ta_le_t1
  have hglue := ODE.SolvesOn.append (L.pre_solves_field l) hz_sol htin_t1 L.t1_le_tb hz0.symm hcont
  have hglue0 : (fun t ↦ if t ≤ S.t1 pr th then S.preSteer pr th t else z t) S.tin = S.x0 := by
    simp only [ite_eq_left htin_t1]
    exact preSteer_self
  have heq := ODE.flow_eqOn (L.field_unique _ _ _) hglue hglue0
  have hfam_sol : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) S.tin (S.tb pr th) (S.family pr th l) :=
    hglue.congr (fun t ht ↦ (heq ht).symm)
  refine ⟨hfam_sol, ?_, ?_⟩
  · intro t ht
    have := heq ⟨ht.1, ht.2.trans L.t1_le_tb⟩
    change ODE.flow (S.fieldAt pr th l) (S.U th) S.tin S.x0 t = S.preSteer pr th t
    rw [this]
    simp only [ite_eq_left ht.2]
  · have heq2 : EqOn z (S.family pr th l) (Icc (S.t1 pr th) (S.tb pr th)) := by
      have h1 : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) (S.tb pr th)
          (S.family pr th l) :=
        hfam_sol.mono htin_t1 le_rfl
      have h0 : S.family pr th l (S.t1 pr th) = x1 := by
        have := heq ⟨htin_t1, L.t1_le_tb⟩
        change ODE.flow (S.fieldAt pr th l) (S.U th) S.tin S.x0 (S.t1 pr th) = x1
        rw [this]
        simp only [ite_eq_left le_rfl, hx1]
      exact ODE.flow_eqOn (L.field_unique _ _ _) h1 h0
    intro t ht
    rw [← heq2 ht]
    exact hrec t ht

/-- The landing function is continuous on `[0, lamMax]`. It uses that the field is affine in the
kick strength, through `ODE.continuousOn_param_observable`. -/
private theorem landing_continuousOn {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) : ContinuousOn (S.landing pr th) (Icc 0 S.inp.lamMax) := by
  have : FiniteDimensional ℝ (StageState (m + 1)) := inferInstance
  obtain ⟨f1, hf1, haff⟩ := L.affine
  have hUO : Icc (S.t1 pr th) (S.tb pr th) ×ˢ S.U th ⊆ (univ : Set ℝ) ×ˢ S.U th :=
    Set.prod_mono (subset_univ _) le_rfl
  obtain ⟨R0, hR0, S0, hS0c, hS0U, hball0, K0, L0, hlip0, _, _⟩ :=
    ODE.field_data (v := S.fieldAt pr th 0) L.prod_open (L.smooth_field 0) L.isOpen L.wfS.compact
      L.wfS.subset hUO
  obtain ⟨R1, hR1, S1, _, _, hball1, K1, B1, hlip1, _, hbdd1⟩ :=
    ODE.field_data (v := f1) L.prod_open hf1 L.isOpen hS0c hS0U hUO
  have hS01 : S0 ⊆ S1 := fun x hx ↦ hball1 x hx (Metric.mem_closedBall_self hR1.le)
  have hCS0 : D.St.C ⊆ S0 := fun x hx ↦ hball0 x hx (Metric.mem_closedBall_self hR0.le)
  have hsol : ∀ l ∈ Icc 0 S.inp.lamMax,
      ODE.SolvesOn (ODE.affineField (S.fieldAt pr th 0) f1 l) (S.U th) (S.t1 pr th) (S.tb pr th)
        (S.family pr th l) ∧ S.family pr th l (S.t1 pr th) = S.preSteer pr th (S.t1 pr th) ∧
        ∀ t ∈ Ioo (S.t1 pr th) (S.tb pr th), S.family pr th l t ∈ S0 := by
    intro l hl
    obtain ⟨hs, heq, hrec⟩ := L.steer_run l hl
    have htin_t1 : S.tin ≤ S.t1 pr th := L.ta_mem_Icc.1.trans L.ta_le_t1
    refine ⟨(hs.mono htin_t1 le_rfl).congr_field ?_, heq ⟨htin_t1, le_rfl⟩, ?_⟩
    · intro t _
      simp only [ODE.affineField]
      exact haff l t _
    · intro t ht
      exact hCS0 (hrec t (Ioo_subset_Icc_self ht)).1
  have hlip : ∀ l ∈ Icc 0 S.inp.lamMax, ∀ t ∈ Ioo (S.t1 pr th) (S.tb pr th),
      LipschitzOnWith (K0 + Real.toNNReal S.inp.lamMax * K1)
        (ODE.affineField (S.fieldAt pr th 0) f1 l t) S0 := by
    intro l hl t ht
    have h1 : LipschitzOnWith K1 (f1 t) S0 := (hlip1 t (Ioo_subset_Icc_self ht)).mono hS01
    have : ODE.affineField (S.fieldAt pr th 0) f1 0 t = S.fieldAt pr th 0 t := by
      funext z; simp [ODE.affineField]
    have := ODE.lipschitzOnWith_affineField (v0 := S.fieldAt pr th 0) (v1 := f1) (t := t) (l := l)
      (Λ := S.inp.lamMax) (hlip0 t (Ioo_subset_Icc_self ht)) h1
        (by rw [abs_of_nonneg hl.1]; exact hl.2)
    exact this
  have hB : ∀ t ∈ Ioo (S.t1 pr th) (S.tb pr th), ∀ z ∈ S0, ‖f1 t z‖ ≤ B1 :=
    fun t ht z hz ↦ hbdd1 t (Ioo_subset_Icc_self ht) z (hS01 hz)
  have hcont := ODE.continuousOn_param_observable (φ := fun x : StageState (m + 1) ↦
      x.Omega (Fin.last m))
    L.t1_le_tb B1.coe_nonneg hlip hB hsol
    ((StageState.continuous_Omega (Fin.last m)).continuousOn)
  exact hcont

/-- The landing root `lam` lies in `(0, lamMax]`, the landing function vanishes there and is
negative on `[0, lam)`. -/
private theorem root_facts {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) :
    S.lam pr th ∈ Ioc 0 S.inp.lamMax ∧ S.landing pr th (S.lam pr th) = 0 ∧
      ∀ l ∈ Ico 0 (S.lam pr th), S.landing pr th l < 0 := by
  obtain ⟨_, _, hpos⟩ := L.lengths
  obtain ⟨_, hhit, _⟩ := L.hit_facts
  have hGrec : ∀ t ∈ Icc S.tin (S.ta pr th), D.G.Recovered (S.virtualGrowth pr th t) := fun t ht ↦
    L.growth_run.2 t ⟨ht.1, ht.2.trans ((L.ta_le_t1).trans ((L.t1_le_tb).trans L.tb_le_thor))⟩
  obtain ⟨hneg, hnonneg⟩ :=
    L.signs hGrec L.growth_solves hhit L.preSteer_eq_growth L.blend_run.1 L.blend_run.2 L.steer_run
  exact ODE.leastRoot_spec hpos.le L.landing_continuousOn hneg hnonneg

/-- The stage schema: the leaves of a stage give all its conclusions `StageConclusions`. -/
theorem conclusions {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m}
    {D : StageRunData m}
    (L : StageLeaves pr th S D) : StageConclusions pr th S D := by
  obtain ⟨hta, hhit, hbefore⟩ := L.hit_facts
  obtain ⟨hlam, hroot, hneg⟩ := L.root_facts
  refine
    { noDefault := ?_
      ta_mem := hta
      hit := hhit
      before_hit := hbefore
      tb_le_thor := L.tb_le_thor
      growth_solves := L.growth_solves
      growth_recovered := L.growth_run.2
      family_eq_growth := ?_
      family_eq_pre := fun l hl ↦ (L.steer_run l hl).2.1
      pre_recovered := L.blend_run.2
      family_solves := fun l hl ↦ (L.steer_run l hl).1
      family_recovered := fun l hl ↦ (L.steer_run l hl).2.2
      landing_continuous := L.landing_continuousOn
      lam_mem := hlam
      lam_root := hroot
      neg_below := hneg
      traj_eq := rfl }
  · refine ⟨L.growth_run.1, ⟨S.ta pr th, L.ta_mem_Icc, hhit.ge⟩, ?_, ?_,
        ⟨S.lam pr th, Ioc_subset_Icc_self hlam, hroot⟩⟩
    · exact ⟨L.ta_mem_Icc.1.trans L.ta_le_t1, S.preSteer pr th, L.blend_run.1, preSteer_self⟩
    · intro l hl
      exact ⟨(L.ta_mem_Icc.1.trans L.ta_le_t1).trans L.t1_le_tb, S.family pr th l,
          (L.steer_run l hl).1, family_self l⟩
  · intro l hl t ht
    rw [(L.steer_run l hl).2.1 ⟨ht.1, ht.2.trans L.ta_le_t1⟩]
    exact L.preSteer_eq_growth ht

end StageLeaves

end StageSetup
end Protocol
end AffineCore
