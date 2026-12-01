/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import BoussinesqBlowup.Original.StageStep.NextStage.Statement
import BoussinesqBlowup.TowerData.Schedule
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The prefixes of the infinite tower and their gluing

`TowerSpec` is the specification of a finished tower: every stage `k ≥ 1` is a landed run with its
hump length in `[1.47, 1.60]`, every record and window in force on every stage, the gain and length
bounds, the frequency thresholds, the escalation condition and the halving rule for `β`; its core
shared with the ring tower is `TowerSpecCore`. `tower_prefixes` applies Theorem H once per stage to
get a sequence of prefixes, each agreeing with the next up to its last parking time, and
`tower_glue` glues them into one tower whose fields are the eventual values of the sequence.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The specification of a finished tower: the bounds on `κ`, the base conditions, the state at
every stage, every stage a landed run with its hump length in `[1.47, 1.60]`, the gain, length and
threshold bounds, the escalation condition, the halving rule, and the windows and records on every
stage. -/
structure TowerSpec {κ : ℝ} {Pr : Profiles} (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) : Prop where
  /-- `κ` is positive with `|log κ| ≤ 30`. -/
  klog : 0 < κ ∧ |Real.log κ| ≤ 30
  /-- The base conditions. -/
  base : T.BaseOK
  /-- The state holds at every stage. -/
  state : ∀ k, 1 ≤ k → T.State Cg k
  /-- Every stage is a run of the tower with its selected hump length. -/
  run : ∀ k, 1 ≤ k → ∃ h : flatScheme.u0 ≤ T.Dsel k ∧ T.Dsel k ≤ flatScheme.Dhi,
    T.IsStageRun flatScheme T k ⟨T.Dsel k, h.1, h.2⟩ (T.P (k + 1)).β
  /-- Every child parks at the end of its stage, with hump length in `[1.47, 1.60]`. -/
  parks : ∀ k, 1 ≤ k → T.whatD (k + 1) (T.t (k + 1)) = 0 ∧ T.Dsel k ∈ Icc (1.47 : ℝ) 1.60
  /-- The growth, units and steering recorded in each new layer's parameters. -/
  params : ∀ k, 1 ≤ k →
    (T.P (k + 1)).Λ = Real.log (T.growth (k + 1) (T.t (k + 1))) ∧
    (T.P (k + 1)).aPrev = T.frakAman k ∧
    (T.P (k + 1)).steer = T.steerSched (k + 1)
  /-- The gain bound `Λ_{k+1} ≥ 0.634 rho k^(1/2)` with positive growth. -/
  gain : ∀ k, 1 ≤ k → 0.634 * T.rho k ^ (1 / 2 : ℝ) ≤ (T.P (k + 1)).Λ ∧
    0 < T.growth (k + 1) (T.t (k + 1))
  /-- Each stage lasts at most `varsigma k`. -/
  length : ∀ k, 1 ≤ k → T.t (k + 1) - T.t k ≤ T.varsigma k
  /-- The free growth of layer 1 ends before `log N 1`. -/
  free : T.base.firstFreeLength / Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1)
  /-- Site jet bounds at every time before `Tstar` for scheduled error sizes. -/
  jets : ∃ Cε : ℝ → ℝ, (∀ k, 1 ≤ k → T.Abs10Sched Cε (k + 1)) ∧
    ∀ i : ℕ, ∀ s : ℝ, T.t i ≤ s → s < T.Tstar → SiteJetBounds T (T.epsJ Cε) i s
  /-- The base constants are at most `log N 1`. -/
  basesmall : T.base.N0 ≤ Real.log (T.N 1) ∧ T.base.A0 ≤ Real.log (T.N 1) ∧
    Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1)
  /-- Every layer's frequency is above the threshold `NStar`. -/
  thresholds : ∀ m, 1 ≤ m → NStar (T.P m).β ≤ T.N m
  /-- The escalation condition at every stage. -/
  esc : ∀ k, 1 ≤ k → SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho k (T.P (k + 1)).β
  /-- `β` follows the halving rule. -/
  halving : SolutionConstruction.Escalation.HalvingRule NStar κ T.frakA T.rho (fun n ↦ (T.P n).β)
  /-- The windows of the landed layers on every stage. -/
  windows : ∀ k, 1 ≤ k → ∀ t' ∈ T.I k, ∀ m, m + 1 ≤ k → T.WindowsB m (T.tIn m) t'
  /-- The layer bounds, tilts, recipes and forces of the built layers on every stage. -/
  older : ∀ k, 1 ≤ k → ∀ t' ∈ T.I k, ∀ m, 1 ≤ m → m ≤ k →
    T.IntervalL m (T.tIn m) t' ∧ (m + 1 ≤ k → T.Abandoned m (T.t (m + 1)) t') ∧
    (∃ R : RecipeKin κ (T.P m).M (T.bg m t'), T.IsKinOn m t' R ∧ Layer.AmpBound (T.P m) R ∧
      ∃ K : S4Const, S4Hyp R (T.P m) K ∧
      GaugeHyp κ (T.P m) (T.bg m t') K (T.N (m - 1)) (Cg (T.P m).β) ∧
      Layer.S4GlobalHyp (T.bg m t') (T.P m) K) ∧
    T.ForceOKAt m t'
  /-- The size records on every stage. -/
  sizes : ∀ k, 1 ≤ k → ∀ t' ∈ T.I k, StageSizes Cg T k t'
  /-- Every layer is built at its parking time. -/
  child : ∀ m, 1 ≤ m → T.ChildBuiltAt Cg m
  /-- The stage conditions on every stage. -/
  cond : ∀ k, 1 ≤ k → ∀ t' ∈ T.I k, StageCond T T k t'
  /-- The drive records on every stage. -/
  drive : ∀ k, ∀ t' ∈ T.I k, StageDrive T T k t'
  /-- The realised dressing errors lie in the Big box bounds on every manoeuvre. -/
  slotbox : ∀ k, ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
    |T.realEps1 k s| ≤ 0.0015 ∧ |T.realEps2 k s| ≤ 0.0015 ∧ |T.realEps3 k s| ≤ 0.0015 ∧
        |T.realLam k s| ≤ 3.2e-4 ∧
      |T.realEta k s| ≤ 1e-10
  /-- Each stage's reduced state solves the dressed equation for a `C^1` dressing in the right box.
  -/
  dress : ∀ k, ∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 0 → d = ReducedSystem.Dressing.trivial) ∧
          (k = 1 → d.InRealizedBigBox) ∧
    (2 ≤ k → d.InRealizedSmallBox) ∧
    ReducedSystem.SolvesDressedRs (T.psi0 (k + 1)) d (fun s ↦
          T.tauTilt k (T.ofSlow k s) / T.psi0 (k + 1)) (T.zOf k) 0
      (T.slow k (T.t (k + 1)))
  /-- The base stage is a run of the tower. -/
  run0 : ∃ c : ControlMember flatScheme, T.IsStageRun flatScheme T 0 c (T.P 1).β

/-- The fields of a tower specification that the planar and the ring towers state in the same form.
-/
structure TowerSpecCore {κ : ℝ} {Pr : Profiles} (NStar : ℝ → ℝ) (T : TowerData κ Pr) : Prop where
  /-- The buoyancy constant is positive. -/
  kpos : 0 < κ
  /-- The first stage starts at time `0`. -/
  t_zero : T.t 0 = 0
  /-- The stirrer starts at rest. -/
  rest : T.ψ 0 = 0 ∧ derivWithin T.ψ (Icc 0 (T.t 1)) 0 = 0
  /-- The normalisation `κ A₀ = 1e5`. -/
  normalisation : κ * T.base.A0 = 1e5
  /-- The base frequency is at least `sqrt(κ A₀) / 2`. -/
  N0_ge : Real.sqrt (κ * T.base.A0) / 2 ≤ T.base.N0
  /-- The reduced state holds at every stage. -/
  state : ∀ k, 1 ≤ k → T.StateCore k
  /-- Every manoeuvre starts strictly inside its stage. -/
  tD_gt : ∀ k, 1 ≤ k → T.t k < T.manStart (k + 1) ∧ T.manStart (k + 1) < T.t (k + 1)
  /-- Every child parks at the end of its stage, with hump length in `[1.47, 1.60]`. -/
  parks : ∀ k, 1 ≤ k → T.whatD (k + 1) (T.t (k + 1)) = 0 ∧ T.Dsel k ∈ Icc (1.47 : ℝ) 1.60
  /-- The new layers' amplitude units and steering constants follow the schedule. -/
  params : ∀ k, 1 ≤ k → (T.P (k + 1)).aPrev = T.frakAman k ∧ (T.P (k + 1)).steer =
    T.steerSched (k + 1)
  /-- The gain `Λ_{k+1} ≥ 0.634 ρ_k^{1/2}`, with positive growth. -/
  gain : ∀ k, 1 ≤ k → 0.634 * T.rho k ^ (1 / 2 : ℝ) ≤ (T.P (k + 1)).Λ ∧
    0 < T.growth (k + 1) (T.t (k + 1))
  /-- Every stage lasts at most `ς_k`. -/
  length : ∀ k, 1 ≤ k → T.t (k + 1) - T.t k ≤ T.varsigma k
  /-- The free window is at most `log N 1`. -/
  free : T.base.firstFreeLength / Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1)
  /-- The base frequency, amplitude and rate are at most `log N 1`. -/
  basesmall : T.base.N0 ≤ Real.log (T.N 1) ∧ T.base.A0 ≤ Real.log (T.N 1) ∧
    Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1)
  /-- Every frequency is above its threshold `NStar β`. -/
  thresholds : ∀ m, 1 ≤ m → NStar (T.P m).β ≤ T.N m
  /-- The escalation condition holds at every stage. -/
  esc : ∀ k, 1 ≤ k → SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho k (T.P (k + 1)).β
  /-- The `β` follow the halving rule. -/
  halving : SolutionConstruction.Escalation.HalvingRule NStar κ T.frakA T.rho (fun n ↦ (T.P n).β)
  /-- The windows of the older layers hold during every stage. -/
  windows : ∀ k, 1 ≤ k → ∀ t' ∈ T.I k, ∀ m, m + 1 ≤ k → T.WindowsB m (T.tIn m) t'
  /-- The stage condition holds during every stage. -/
  cond : ∀ k, 1 ≤ k → ∀ t' ∈ T.I k, StageCond T T k t'
  /-- The drive records hold during every stage. -/
  drive : ∀ k, ∀ t' ∈ T.I k, StageDrive T T k t'
  /-- The realised dressing errors stay in their slot box. -/
  slotbox : ∀ k, ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
    |T.realEps1 k s| ≤ 0.0015 ∧ |T.realEps2 k s| ≤ 0.0015 ∧ |T.realEps3 k s| ≤ 0.0015 ∧
        |T.realLam k s| ≤ 3.2e-4 ∧
      |T.realEta k s| ≤ 1e-10

/-- The shared core of a planar tower specification. -/
theorem TowerSpec.toCore {κ : ℝ} {Pr : Profiles} {NStar Cg : ℝ → ℝ} {T : TowerData κ Pr}
    (hT : TowerSpec NStar Cg T) :
    TowerSpecCore NStar T :=
  { hT with
    kpos := hT.klog.1
    t_zero := hT.base.t_zero
    rest := hT.base.rest
    normalisation := hT.base.normalisation
    N0_ge := hT.base.N0_ge
    state := fun k hk ↦ (hT.state k hk).1.toStateCore
    tD_gt := fun k hk ↦ (hT.run k hk).elim fun _ h ↦ h.tD_gt
    params := fun k hk ↦ (hT.params k hk).2 }

/-- What a prefix records about stage `k` once that stage has landed: the state at `k + 1`, the run
with its selected hump length, parking, the new layer's parameters, gain and length, its threshold,
and the further records the next step needs. -/
@[expose]
def StageFacts {κ : ℝ} {Pr : Profiles} (NStar Cg Cε : ℝ → ℝ) (T : TowerData κ Pr) (k : ℕ) : Prop :=
  T.State Cg (k + 1) ∧
  (∃ h : flatScheme.u0 ≤ T.Dsel k ∧ T.Dsel k ≤ flatScheme.Dhi,
    T.IsStageRun flatScheme T k ⟨T.Dsel k, h.1, h.2⟩ (T.P (k + 1)).β) ∧
  (T.whatD (k + 1) (T.t (k + 1)) = 0 ∧ T.Dsel k ∈ Icc (1.47 : ℝ) 1.60) ∧
  ((T.P (k + 1)).Λ = Real.log (T.growth (k + 1) (T.t (k + 1))) ∧
    (T.P (k + 1)).aPrev = T.frakAman k ∧ (T.P (k + 1)).steer = T.steerSched (k + 1)) ∧
  (0.634 * T.rho k ^ (1 / 2 : ℝ) ≤ (T.P (k + 1)).Λ ∧ 0 < T.growth (k + 1) (T.t (k + 1))) ∧
  T.t (k + 1) - T.t k ≤ T.varsigma k ∧
  NStar (T.P (k + 1)).β ≤ T.N (k + 1) ∧
  SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho k (T.P (k + 1)).β ∧
  (2 ≤ k → (SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho k ((T.P k).β / 2) →
      (T.P (k + 1)).β = (T.P k).β / 2) ∧
    (¬ SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho k ((T.P k).β / 2) →
      (T.P (k + 1)).β = (T.P k).β)) ∧
  (∀ t' ∈ Ico (T.t k) (T.t (k + 1)), ∀ m, m + 1 ≤ k → T.WindowsB m (T.tIn m) t') ∧
  (∀ t' ∈ Ico (T.t k) (T.t (k + 1)), ∀ m, 1 ≤ m → m ≤ k →
    T.IntervalL m (T.tIn m) t' ∧ (m + 1 ≤ k → T.Abandoned m (T.t (m + 1)) t') ∧
    (∃ R : RecipeKin κ (T.P m).M (T.bg m t'), T.IsKinOn m t' R ∧ Layer.AmpBound (T.P m) R ∧
      ∃ K : S4Const, S4Hyp R (T.P m) K ∧
      GaugeHyp κ (T.P m) (T.bg m t') K (T.N (m - 1)) (Cg (T.P m).β) ∧
      Layer.S4GlobalHyp (T.bg m t') (T.P m) K) ∧
 T.ForceOKAt m t') ∧
  (∀ t' ∈ Ico (T.t k) (T.t (k + 1)), StageSizes Cg T k t') ∧
  (∀ t' ∈ Icc (T.t k) (T.t (k + 1)), StageJets Cε T k t') ∧ T.Abs10Sched Cε (k + 2) ∧
  (∀ i, i ≤ k + 1 → ∀ s ∈ Icc (T.t i) (T.t (k + 1)), SiteJetBounds T (T.epsJ Cε) i s) ∧
  (StagePDE Cg T k (T.t (k + 1)) ∧ StageSizes Cg T k (T.t (k + 1)) ∧
    ∀ m, 1 ≤ m → m ≤ k → T.IntervalL m (T.tIn m) (T.t (k + 1))) ∧
  (∀ m, 1 ≤ m → m ≤ k + 1 → T.ChildBuiltAt Cg m) ∧ T.SelfRun (k + 1) ∧ T.BaseOK ∧
  (∀ t' ∈ Icc (T.t k) (T.t (k + 1)), StageCond T T k t' ∧ StageDrive T T k t') ∧
  (∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
    |T.realEps1 k s| ≤ 0.0015 ∧ |T.realEps2 k s| ≤ 0.0015 ∧ |T.realEps3 k s| ≤ 0.0015 ∧
        |T.realLam k s| ≤ 3.2e-4 ∧
      |T.realEta k s| ≤ 1e-10) ∧
  (∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
          (2 ≤ k → d.InRealizedSmallBox) ∧
    ReducedSystem.SolvesDressedRs (T.psi0 (k + 1)) d (fun s ↦
          T.tauTilt k (T.ofSlow k s) / T.psi0 (k + 1)) (T.zOf k) 0
      (T.slow k (T.t (k + 1))))

/-- The stage conditions only read the parking times and the parent's rate of the reference tower.
-/
theorem stageCond_congr_left {κ : ℝ} {Pr : Profiles} (A A' B : TowerData κ Pr) (k : ℕ)
    (ht : ∀ i, i ≤ k → A'.t i = A.t i) (hσ : A'.sigmaFlat k = A.sigmaFlat k) (t' : ℝ)
    (hc : StageCond A B k t') :
    StageCond A' B k t' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  refine ⟨h1, h2, fun m hm hmk ↦ ⟨(h3 m hm hmk).1, fun hmk' ↦ ?_⟩, fun u hu ↦
      ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [ht (m + 1) hmk']; exact (h3 m hm hmk).2 hmk'
  · rw [hσ]; rw [ht k le_rfl] at hu; exact h4 u hu
  · rw [ht k le_rfl] at hu; exact h5 u hu
  · rw [ht k le_rfl] at hu; exact h6 u hu

/-- The drive records only read `t k` and `sigmaFlat (k - 1)` of the reference tower. -/
theorem stageDrive_congr_left {κ : ℝ} {Pr : Profiles} (A A' B : TowerData κ Pr) (k : ℕ)
    (ht : A'.t k = A.t k) (hσ : A'.sigmaFlat (k - 1) = A.sigmaFlat (k - 1)) (t' : ℝ)
    (hd : StageDrive A B k t') :
    StageDrive A' B k t' := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hd
  refine ⟨fun hk hs ↦ ?_, d2, d3, d4, d5, fun hk hms ↦ ?_, fun u hu ↦
      ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [ht, hσ]; exact d1 hk hs
  · rw [ht, hσ]; exact d6 hk hms
  · rw [ht] at hu; exact d7 u hu
  · rw [ht] at hu; exact d8 u hu
  · rw [ht] at hu; exact d9 u hu

/-- With the gain bound, the floor on `β` and the growth of the flat values, the child satisfies
`12 k ≤ β log N`, the step of `abs10_extend` that makes its jet error small. -/
theorem abs10_extend_aux_betaL {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ) (hk : 1 ≤ k)
    (hSR : T.StateCore (k + 1)) (β L Λ m : ℝ) (hβ0 : 0 < β) (hm0pos : 0 < m + β)
    (hm0β : m + β ≤ 1 / (4 * β))
    (hΛ0 : 0 ≤ Λ) (hΛL : Λ = (m + β) * L) (hgain : 0.634 * T.rho k ^ (1 / 2 : ℝ) ≤ Λ)
    (hβfloor : (2 : ℝ) ^ (-((k : ℝ) - 1)) / 80 ≤ β)
    (hfrakA : (1e5 : ℝ) * (1e10 : ℝ) ^ (k - 1) ≤ T.frakA (k - 1))
    (hfrakA1 : (1 : ℝ) ≤ T.frakA (k - 1)) :
    12 * (k : ℝ) ≤ β * L := by
  have hL' : L = Λ / (m + β) := by rw [hΛL]; field_simp
  have h4 : 4 * β ≤ 1 / (m + β) := by
    rw [le_div_iff₀ hm0pos]
    calc 4 * β * (m + β) ≤ 4 * β * (1 / (4 * β)) := mul_le_mul_of_nonneg_left hm0β (by positivity)
      _ = 1 := by field_simp
  have hβL1 : 4 * β ^ 2 * (0.634 * T.rho k ^ (1 / 2 : ℝ)) ≤ β * L := by
    have hstep : Λ * (4 * β) ≤ Λ / (m + β) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h4 hΛ0
    calc 4 * β ^ 2 * (0.634 * T.rho k ^ (1 / 2 : ℝ)) ≤
          4 * β ^ 2 * Λ := mul_le_mul_of_nonneg_left hgain (by positivity)
      _ = β * (Λ * (4 * β)) := by ring
      _ ≤ β * (Λ / (m + β)) := mul_le_mul_of_nonneg_left hstep hβ0.le
      _ = β * L := by rw [hL']
  have hkcast : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk]; simp
  have hβfl : ((2 : ℝ) ^ (k - 1))⁻¹ / 80 ≤ β := by
    rw [hkcast, Real.rpow_neg (by norm_num), Real.rpow_natCast] at hβfloor; exact hβfloor
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk1' : k = 1 := by omega
    have hρ1 : (2.8e23 : ℝ) ≤ T.rho 1 := by
      have h := hSR.S7_rho1
      have hb : (1 : ℝ) ≤ (κ * T.base.A0 / 1e5) ^ 2 := by
        have h1 : (1 : ℝ) ≤ κ * T.base.A0 / 1e5 := by
          rw [le_div_iff₀ (by norm_num)]; linarith only [hSR.S7_base]
        calc (1 : ℝ) = 1 ^ 2 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ zero_le_one h1 2
      have h2 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 2.8e23 by norm_num)
      linarith only [h, h2]
    have hsqrt : (5e11 : ℝ) ≤ T.rho k ^ (1 / 2 : ℝ) := by
      rw [hk1', ← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt' (by norm_num)).2 (by norm_num; linarith only [hρ1])
    have hβ80 : (1 / 80 : ℝ) ≤ β := by rw [hk1'] at hβfl; simpa using hβfl
    have hβsq1 : (1 / 6400 : ℝ) ≤ β ^ 2 := by
      calc (1 / 6400 : ℝ) = (1 / 80) ^ 2 := by norm_num
        _ ≤ β ^ 2 := pow_le_pow_left₀ (by norm_num) hβ80 2
    have hb' : 0.634 * 5e11 ≤ 0.634 * T.rho k ^ (1 / 2 : ℝ) := by linarith only [hsqrt]
    have hprod := mul_le_mul hβsq1 hb' (by norm_num) (sq_nonneg β)
    rw [hk1', Nat.cast_one, mul_one]
    linarith only [hβL1, hprod]
  · have hfr := hfrakA
    have hfr1 := hfrakA1
    have hgap := hSR.S7_gap k hk2 (by omega)
    have hq : (2 : ℝ) ≤ 2.5 + 3.17 * ((k : ℝ) - 2) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith only [this]
    have hρk : T.frakA (k - 1) ^ 2 ≤ T.rho k := by
      calc T.frakA (k - 1) ^ 2 = T.frakA (k - 1) ^ (2 : ℝ) := by norm_num
        _ ≤ T.frakA (k - 1) ^ (2.5 + 3.17 * ((k : ℝ) - 2)) :=
          Real.rpow_le_rpow_of_exponent_le hfr1 hq
        _ ≤ Real.exp 67 * T.frakA (k - 1) ^ (2.5 + 3.17 * ((k : ℝ) - 2)) :=
            le_mul_of_one_le_left (Real.rpow_nonneg (by linarith only [hfr1]) _)
              (by have := Real.add_one_le_exp (67 : ℝ); linarith only [this])
        _ ≤ T.rho k := hgap
    have hsqrt : T.frakA (k - 1) ≤ T.rho k ^ (1 / 2 : ℝ) := by
      calc T.frakA (k - 1) = (T.frakA (k - 1) ^ 2) ^ (1 / 2 : ℝ) := by cas
        _ ≤ T.rho k ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) hρk (by norm_num)
    have hpowk : (k : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      have h := Nat.lt_two_pow_self (n := k - 1)
      have : k ≤ 2 ^ (k - 1) := by omega
      exact_mod_cast this
    have hβsq : ((2 : ℝ) ^ (k - 1))⁻¹ ^ 2 / 6400 ≤ β ^ 2 := by
      have h0 : 0 ≤ ((2 : ℝ) ^ (k - 1))⁻¹ / 80 := by positivity
      calc ((2 : ℝ) ^ (k - 1))⁻¹ ^ 2 / 6400 = (((2 : ℝ) ^ (k - 1))⁻¹ / 80) ^ 2 := by ring
        _ ≤ β ^ 2 := pow_le_pow_left₀ h0 hβfl 2
    have hmain : 4 * β ^ 2 * (0.634 * T.rho k ^ (1 / 2 : ℝ)) ≥
        4 * (((2 : ℝ) ^ (k - 1))⁻¹ ^ 2 / 6400) * (0.634 * (1e5 * (1e10 : ℝ) ^ (k - 1))) := by
      have ha : 0.634 * (1e5 * (1e10 : ℝ) ^ (k - 1)) ≤ 0.634 * T.rho k ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (hfr.trans hsqrt) (by norm_num)
      have hb : 0 ≤ 0.634 * (1e5 * (1e10 : ℝ) ^ (k - 1)) := by positivity
      have hc := mul_le_mul (mul_le_mul_of_nonneg_left hβsq (by norm_num : (0 : ℝ) ≤ 4)) ha hb
          (by positivity)
      exact hc
    have hgeom : ((2 : ℝ) ^ (k - 1))⁻¹ ^ 2 * (1e10 : ℝ) ^ (k - 1) = (2.5e9 : ℝ) ^ (k - 1) := by
      rw [← inv_pow, ← pow_mul, mul_comm (k - 1) 2, pow_mul, ← mul_pow]; norm_num
    have hgeom2 : (2 : ℝ) ^ (k - 1) ≤ (2.5e9 : ℝ) ^ (k - 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have : 4 * (((2 : ℝ) ^ (k - 1))⁻¹ ^ 2 / 6400) * (0.634 * (1e5 * (1e10 : ℝ) ^ (k - 1))) =
        39.625 * (((2 : ℝ) ^ (k - 1))⁻¹ ^ 2 * (1e10 : ℝ) ^ (k - 1)) := by ring
    rw [this, hgeom] at hmain
    linarith only [hmain, hβL1, hpowk.trans hgeom2]

set_option maxHeartbeats 400000 in
-- 301806 heartbeats: 36 `norm_num`, 30 `omega`, 21 `positivity`; 345-line proof, 9-line statement
/-- The scheduled jet bounds extend by one stage: if they hold up to `k + 1` and the new layer is
above the threshold `NthrAbs` with the gain bound, they hold up to `k + 2`. -/
private theorem abs10_extend {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ) (T : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (hS : T.State Cg (k + 1)) (h : T.Abs10Sched Cε (k + 1))
    (hN : NthrAbs (T.P (k + 1)).β (Cε (T.P (k + 1)).β) ≤ T.N (k + 1))
    (hlam : (T.P (k + 1)).Λ = Real.log (T.growth (k + 1) (T.t (k + 1))))
    (hgain : 0.634 * T.rho k ^ (1 / 2 : ℝ) ≤ (T.P (k + 1)).Λ)
    (hβfloor : (2 : ℝ) ^ (-((k : ℝ) - 1)) / 80 ≤ (T.P (k + 1)).β)
    (hsched : (T.P (k + 1)).steer = T.steerSched (k + 1)) :
    T.Abs10Sched Cε (k + 2) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  obtain ⟨hSR, hPDE⟩ := hS
  set p : LayerParams := T.P (k + 1) with hp
  set β : ℝ := p.β with hβdef
  set N : ℝ := p.N with hNdef
  clear_value p β N
  set m0r : ℝ := (p.m0 : ℝ) with hm0r
  clear_value m0r
  have hm0r0 : 0 ≤ m0r := by rw [hm0r]; exact Nat.cast_nonneg _
  have hβ0 : 0 < β := by rw [hβdef]; exact p.β_pos
  have hβ1 : β ≤ 1 / 80 := by rw [hβdef]; exact p.β_le
  have hNk : T.N (k + 1) = N := by rw [hNdef, hp]; simp [TowerData.N]
  rw [hNk] at hN
  obtain ⟨hNe, -, hthr⟩ := nthrAbs_spec β (Cε β) N hN hβ0 hβ1
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hNe
  set L : ℝ := Real.log N with hLdef
  clear_value L
  have hL1 : 1 ≤ L := by rw [hLdef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hL0 : 0 < L := by linarith
  have hLβ : 1 ≤ L / β := by rw [le_div_iff₀ hβ0]; linarith
  set Q : ℝ := N ^ (-(β / 2)) * L ^ (Cε β) * (L / β) ^ 2 with hQ
  clear_value Q
  have hQ1 : Q ≤ 1e-6 := hthr
  have hε : T.epsJ Cε (k + 1) = N ^ (-(3 * β / 2)) * L ^ (Cε β) := by
    unfold TowerData.epsJ TowerData.gaugeJ
    rw [ite_eq_right (Nat.succ_ne_zero k), hNk, ← hp, ← hβdef, ← hLdef]
  have hε0 : 0 ≤ T.epsJ Cε (k + 1) := by rw [hε]; positivity
  have hsplitN : N ^ (-(3 * β / 2)) = N ^ (-β) * N ^ (-(β / 2)) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hεQ : T.epsJ Cε (k + 1) * (N ^ β * (L / β) ^ 2) = Q := by
    rw [hε, hQ]
    have : N ^ (-(3 * β / 2)) * N ^ β = N ^ (-(β / 2)) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    calc N ^ (-(3 * β / 2)) * L ^ (Cε β) * (N ^ β * (L / β) ^ 2)
        = (N ^ (-(3 * β / 2)) * N ^ β) * L ^ (Cε β) * (L / β) ^ 2 := by ring
      _ = _ := by rw [this]
  have hεβ : T.epsJ Cε (k + 1) ≤ N ^ (-β) * β ^ 2 := by
    have h1 : T.epsJ Cε (k + 1) = N ^ (-β) * β ^ 2 * (Q / L ^ 2) := by
      rw [hε, hsplitN, hQ]; field_simp
    rw [h1]
    have h2 : Q / L ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ N ^ (-β) * β ^ 2 := by positivity
    nlinarith
  have hframe : ∀ a : ℝ, ‖frameE2 a‖ = 1 := fun a ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hc : frameE2 a 0 = -Real.sin a ∧ frameE2 a 1 = Real.cos a := by
      constructor <;> simp [frameE2, e]
    rw [hc.1, hc.2, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have hA0 : T.Aflat 0 = T.base.A0 := by
    unfold TowerData.Aflat TowerData.Agrad TowerData.Theta TowerData.xi TowerData.N TowerData.xiN
    simp only [ite_true, norm_smul, hframe, mul_one, Real.norm_eq_abs, BaseParams.Theta0]
    rw [abs_neg, abs_div, abs_of_pos T.base.N0_pos,
        abs_of_pos (lt_of_lt_of_le one_pos T.base.A0_ge),
      div_mul_cancel₀ _ T.base.N0_pos.ne']
  have hAind : ∀ i, i ≤ k + 1 → (1e10 : ℝ) ^ i * T.base.A0 ≤ T.Aflat i := by
    intro i
    induction i with
    | zero => intro _; rw [hA0]; simp
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hpos : 0 < T.Aflat i := hSR.Aflat_pos i (by omega)
      have hrho : (1e10 : ℝ) ≤ T.rho (i + 1) := hSR.S7_rho (i + 1) (by omega) hi
      have heq : T.Aflat (i + 1) = T.rho (i + 1) * T.Aflat i := by
        unfold TowerData.rho; rw [Nat.add_sub_cancel, div_mul_cancel₀ _ hpos.ne']
      rw [heq, pow_succ]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1e10 by norm_num) i]
  have hAk : (1e10 : ℝ) ≤ T.Aflat k := by
    have h1 := hAind k (by omega)
    have h2 : (1e10 : ℝ) ^ 1 ≤ (1e10 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    nlinarith [T.base.A0_ge, pow_nonneg (show (0 : ℝ) ≤ 1e10 by norm_num) k]
  have hAkpos : 0 < T.Aflat k := by linarith
  have hfrakA : ∀ i, i ≤ k + 1 → (1e5 : ℝ) * (1e10 : ℝ) ^ i ≤ T.frakA i := by
    intro i hi
    unfold TowerData.frakA
    have h1 := hAind i hi
    have h2 : (1e5 : ℝ) ≤ κ * T.base.A0 := hSR.S7_base
    calc (1e5 : ℝ) * (1e10 : ℝ) ^ i ≤ (κ * T.base.A0) * (1e10 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg (by norm_num) i)
      _ = κ * ((1e10 : ℝ) ^ i * T.base.A0) := by ring
      _ ≤ κ * T.Aflat i := mul_le_mul_of_nonneg_left h1 hκ.le
  have hfrakA1 : ∀ i, i ≤ k + 1 → (1 : ℝ) ≤ T.frakA i := fun i hi ↦
    le_trans
      (by have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 1e10 by norm_num)
           (Nat.zero_le i); simp at this; nlinarith)
      (hfrakA i hi)
  have hfrakApos : ∀ i, i ≤ k + 1 → 0 < T.frakA i :=
    fun i hi ↦ lt_of_lt_of_le one_pos (hfrakA1 i hi)
  have hm0β : m0r + β ≤ 1 / (4 * β) := by
    have h1 : m0r ≤ 1 / (8 * β) := by
      rw [hm0r]
      unfold LayerParams.m0
      rw [← hβdef]
      have hfl : ((Nat.floor (1 / (8 * β)) - 10 : ℕ) : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      exact hfl.trans (Nat.floor_le (by have := hβ0; positivity))
    have h2 : β ≤ 1 / (8 * β) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : 1 / (8 * β) + 1 / (8 * β) = 1 / (4 * β) := by field_simp; ring
    linarith
  have hm0pos : 0 < m0r + β := by linarith only [hm0r0, hβ0]
  have hΛL : p.Λ = (m0r + β) * L := by
    rw [hLdef, hNdef]; unfold LayerParams.N; rw [Real.log_exp, ← hβdef, ← hm0r]; field_simp
  have hρkpos : 0 < T.rho k := lt_of_lt_of_le (by norm_num) (hSR.S7_rho k hk (by omega))
  have hΛ0 : 0 ≤ p.Λ := le_trans (mul_nonneg (by norm_num) (Real.rpow_nonneg hρkpos.le _)) hgain
  have hexpΛ : p.thetaSeed * Real.exp p.Λ = N ^ (β - 1) := by
    unfold LayerParams.thetaSeed
    rw [← hNdef, ← hm0r, show Real.exp p.Λ = N ^ (m0r + β) by
      rw [hNdef]
      unfold LayerParams.N
      rw [← Real.exp_mul, ← hβdef, ← hm0r]
      congr 1
      field_simp, ← Real.rpow_add hNpos]
    congr 1; ring
  have hramp : T.ramp (k + 1) (T.t (k + 1)) = 1 := by
    unfold TowerData.ramp
    apply Pr.hw.one
    have hre := hSR.ramp_end (k + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hre
    have hNk0 : 0 < T.N k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp [TowerData.N, T.base.N0_pos]
      · simp only [TowerData.N, h0.ne', ↓reduceIte]; unfold LayerParams.N; exact Real.exp_pos _
    rw [Nat.add_sub_cancel]
    have : (T.N k)⁻¹ ≤ T.t (k + 1) - T.tIn (k + 1) := by linarith
    calc (1 : ℝ) = T.N k * (T.N k)⁻¹ := by field_simp
      _ ≤ T.N k * (T.t (k + 1) - T.tIn (k + 1)) := mul_le_mul_of_nonneg_left this hNk0.le
  have hTheta : |T.Theta (k + 1) (T.t (k + 1))| ≤ N ^ (β - 1) := by
    unfold TowerData.Theta
    have hseedpos : 0 < p.thetaSeed := by
      unfold LayerParams.thetaSeed
      exact Real.rpow_pos_of_pos (by unfold LayerParams.N; exact Real.exp_pos _) _
    rw [ite_eq_right (Nat.succ_ne_zero k), hramp, one_mul, TowerData.sgnAmp, abs_mul, abs_neg,
        abs_one, one_mul, abs_mul, ← hp,
      abs_of_pos hseedpos, ← hexpΛ]
    refine mul_le_mul_of_nonneg_left ?_ hseedpos.le
    rcases eq_or_ne (T.growth (k + 1) (T.t (k + 1))) 0 with hz | hz
    · rw [hz, abs_zero]; exact (Real.exp_pos _).le
    · rw [hlam, Real.exp_log_eq_abs hz]
  have hψ₀pos : 0 < p.psi0 := by
    unfold LayerParams.psi0
    have : 0 < p.steer := by
      rw [hsched]; unfold TowerData.steerSched Schedule.steerR
      split_ifs
      · positivity
      · exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hfrakApos _ (by omega)) _))
          (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num)
            (hSR.S7_rho _ (by omega) (by omega))) _)
    exact mul_pos this (Real.rpow_pos_of_pos p.aPrev_pos _)
  have hxiN : ‖T.xiN (k + 1) (T.t (k + 1))‖ ≤ 5.7 / p.psi0 := by
    have hW := (hSR.W3_stretch (k + 1) (by omega) le_rfl).2
    rw [le_div_iff₀ hψ₀pos]; unfold TowerData.psi0 at hW; rw [← hp] at hW; linarith
  have hAnew : T.Aflat (k + 1) ≤ 5.7 * N ^ β / p.psi0 := by
    unfold TowerData.Aflat TowerData.Agrad TowerData.xi
    rw [norm_smul, hNk, Real.norm_eq_abs, abs_of_pos hNpos]
    calc |T.Theta (k + 1) (T.t (k + 1))| * (N * ‖T.xiN (k + 1) (T.t (k + 1))‖)
        ≤ N ^ (β - 1) * (N * (5.7 / p.psi0)) :=
          mul_le_mul hTheta (mul_le_mul_of_nonneg_left hxiN hNpos.le) (by positivity)
            (Real.rpow_nonneg hNpos.le _)
      _ = 5.7 * (N ^ (β - 1) * N ^ (1 : ℝ)) / p.psi0 := by rw [Real.rpow_one]; ring
      _ = 5.7 * N ^ β / p.psi0 := by rw [← Real.rpow_add hNpos, show β - 1 + 1 = β by ring]
  have haPrev : p.aPrev ≤ 8 * T.frakA k := by
    rw [hp, (hSR.sched (k + 1) (by omega) le_rfl).2, Nat.add_sub_cancel]
    unfold TowerData.frakA
    have hman := hSR.man_mem (k + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hman
    have hAw := (hPDE.L k hk (by omega)).A_window (T.manStart (k + 1))
      ⟨(show T.tIn k ≤ T.t k from by
          unfold TowerData.tIn
          exact (hSR.t_mono.le_iff_le (by simp only [Set.mem_ofPred_eq]; omega)
            (by simp only [Set.mem_ofPred_eq]; omega)).2 (Nat.sub_le k 1)).trans hman.1.le,
        hman.2.le⟩ hman.1.le
    calc κ * T.Agrad k (T.manStart (k + 1)) ≤
          κ * (8 * T.Aflat k) := mul_le_mul_of_nonneg_left hAw.2 hκ.le
      _ = 8 * (κ * T.Aflat k) := by ring
  have hst : 0 < p.steer := by
    rw [hsched]; unfold TowerData.steerSched Schedule.steerR
    split_ifs
    · positivity
    · exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hfrakApos _ (by omega)) _))
        (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) (hSR.S7_rho _ (by omega) (by omega))) _)
  have hFk := hfrakApos k (by omega)
  have h8 : (8 * T.frakA k) ^ (-(1 / 3 : ℝ)) = T.frakA k ^ (-(1 / 3 : ℝ)) / 2 := by
    rw [Real.mul_rpow (by norm_num) hFk.le,
      show (8 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 2 by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num [Real.rpow_neg_one]]
    ring
  have hψlow : p.steer * T.frakA k ^ (-(1 / 3 : ℝ)) / 2 ≤ p.psi0 := by
    unfold LayerParams.psi0
    rw [mul_div_assoc, ← h8]
    exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos p.aPrev_pos haPrev (by norm_num)) hst.le
  have hcancel : T.frakA k ^ (1 / 3 : ℝ) * T.frakA k ^ (-(1 / 3 : ℝ)) = 1 := by cas
  have hinvψ : 1 / p.psi0 ≤ 2 * T.frakA k ^ (1 / 3 : ℝ) / p.steer := by
    rw [div_le_div_iff₀ hψ₀pos hst]
    calc 1 * p.steer = 2 * T.frakA k ^ (1 / 3 : ℝ) *
          (p.steer * T.frakA k ^ (-(1 / 3 : ℝ)) / 2) := by
          grind
      _ ≤ 2 * T.frakA k ^ (1 / 3 : ℝ) * p.psi0 := mul_le_mul_of_nonneg_left hψlow (by positivity)
  have hLβ4 : L / (4 * β) ≤ (L / β) ^ 2 :=
    calc L / (4 * β) ≤ L / β := div_le_div_of_nonneg_left hL0.le hβ0 (by linarith)
      _ ≤ (L / β) ^ 2 := le_self_pow₀ hLβ two_ne_zero
  have hθ : T.frakA k ^ (1 / 3 : ℝ) / p.steer ≤ (L / β) ^ 2 := by
    rw [hsched]
    unfold TowerData.steerSched Schedule.steerR
    split_ifs with hk2
    · have hk1 : k = 1 := by omega
      have hN2 : T.N (1 + 1) = N := by rw [← hNk, hk1]
      have hP2 : T.P (1 + 1) = p := by rw [hp, hk1]
      have hx0 : 0 < L / (5 * β) := by positivity
      have hx1 : 1 ≤ L / (5 * β) := by rw [le_div_iff₀ (by positivity)]; linarith only [hβ1, hL1]
      have e1 : Real.log (T.N (1 + 1)) = L := by rw [hN2, hLdef]
      have e2 : (T.P (1 + 1)).β = β := by rw [hP2, hβdef]
      have hx1' : 1 ≤ Real.log (T.N (1 + 1)) / (5 * (T.P (1 + 1)).β) := by rw [e1, e2]; exact hx1
      have hg3' : T.frakA 1 ≤ (L / (5 * β)) ^ (6 : ℕ) := by
        obtain ⟨-, -, hg3, -⟩ := hSR.S7_gauge 1 le_rfl (by omega)
        have h6 :=
          hg3.trans (Real.rpow_le_rpow_of_exponent_le hx1' (show (3.1 : ℝ) ≤ 6 by norm_num))
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, e1, e2] at h6
        exact h6
      have hsq : Real.sqrt 2 ≤ 3 / 2 := by cega
      have hst2 : (3 / 10 : ℝ) ≤ 0.45 / Real.sqrt 2 := by cega
      have hF13 : T.frakA 1 ^ (1 / 3 : ℝ) ≤ (L / (5 * β)) ^ 2 := by
        calc T.frakA 1 ^ (1 / 3 : ℝ) ≤ ((L / (5 * β)) ^ (6 : ℕ)) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (hfrakApos 1 (by omega)).le hg3' (by norm_num)
          _ = (L / (5 * β)) ^ ((6 : ℝ) * (1 / 3)) := by
              rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hx0.le]; norm_num
          _ = (L / (5 * β)) ^ 2 := by norm_num
      have h25 : (L / (5 * β)) ^ 2 = (L / β) ^ 2 / 25 := by ring
      rw [hk1, div_le_iff₀ (by positivity)]
      have hLβ0 : 0 ≤ (L / β) ^ 2 := by positivity
      have hprod := mul_le_mul_of_nonneg_left hst2 hLβ0
      linarith only [hprod, hF13, h25, hLβ0]
    · rw [Nat.add_sub_cancel]
      have hρk : 0 < T.rho k := lt_of_lt_of_le (by norm_num) (hSR.S7_rho k hk (by omega))
      have heq : T.frakA k ^ (1 / 3 : ℝ) /
          (55.2 * T.frakA k ^ (1 / 3 : ℝ) * T.rho k ^ (-(1 / 2 : ℝ))) =
          T.rho k ^ (1 / 2 : ℝ) / 55.2 := by
        rw [Real.rpow_neg hρk.le]
        field_simp
      rw [heq, div_le_iff₀ (by norm_num)]
      have h1 : T.rho k ^ (1 / 2 : ℝ) ≤ p.Λ / 0.634 := by
        rw [le_div_iff₀ (by norm_num)]; linarith only [hgain]
      have h2 : p.Λ ≤ L / (4 * β) :=
        calc p.Λ = (m0r + β) * L := hΛL
          _ ≤ (1 / (4 * β)) * L := mul_le_mul_of_nonneg_right hm0β hL0.le
          _ = L / (4 * β) := by ring
      have h3 : p.Λ / 0.634 ≤ 2 * (L / β) ^ 2 := by grind
      linarith only [h1, h3, sq_nonneg (L / β)]
  have hAnew' : T.Aflat (k + 1) ≤ 11.4 * (N ^ β * (L / β) ^ 2) := by
    calc T.Aflat (k + 1) ≤ 5.7 * N ^ β / p.psi0 := hAnew
      _ = 5.7 * N ^ β * (1 / p.psi0) := by ring
      _ ≤ 5.7 * N ^ β * (2 * T.frakA k ^ (1 / 3 : ℝ) / p.steer) :=
        mul_le_mul_of_nonneg_left hinvψ (by positivity)
      _ = 11.4 * N ^ β * (T.frakA k ^ (1 / 3 : ℝ) / p.steer) := by ring
      _ ≤ 11.4 * N ^ β * (L / β) ^ 2 := mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = 11.4 * (N ^ β * (L / β) ^ 2) := by ring
  have hρnew : T.rho (k + 1) ≤ 1.14e-9 * (N ^ β * (L / β) ^ 2) := by
    unfold TowerData.rho
    rw [Nat.add_sub_cancel, div_le_iff₀ hAkpos]
    have hX0 : 0 ≤ 1.14e-9 * (N ^ β * (L / β) ^ 2) := by positivity
    have hprod := mul_le_mul_of_nonneg_left hAk hX0
    linarith only [hprod, hAnew']
  have hρnewpos : 0 < T.rho (k + 1) :=
    lt_of_lt_of_le (by norm_num) (hSR.S7_rho (k + 1) (by omega) le_rfl)
  have hερ : T.epsJ Cε (k + 1) * T.rho (k + 1) ≤ 1.2e-15 := by
    calc T.epsJ Cε (k + 1) * T.rho (k + 1) ≤
          T.epsJ Cε (k + 1) * (1.14e-9 * (N ^ β * (L / β) ^ 2)) :=
          mul_le_mul_of_nonneg_left hρnew hε0
      _ = 1.14e-9 * Q := by rw [← hεQ]; ring
      _ ≤ 1.14e-9 * 1e-6 := mul_le_mul_of_nonneg_left hQ1 (by norm_num)
      _ ≤ 1.2e-15 := by norm_num
  have hψS : T.psi0Sched (k + 2) = 55.2 * T.rho (k + 1) ^ (-(1 / 2 : ℝ)) := by
    unfold TowerData.psi0Sched TowerData.steerSched Schedule.steerR
    rw [ite_eq_right (by omega), show k + 2 - 1 = k + 1 by omega]
    have hF' := hfrakApos (k + 1) le_rfl
    calc 55.2 * T.frakA (k + 1) ^ (1 / 3 : ℝ) * T.rho (k + 1) ^ (-(1 / 2 : ℝ)) *
          T.frakA (k + 1) ^ (-(1 / 3 : ℝ))
        = 55.2 * T.rho (k + 1) ^ (-(1 / 2 : ℝ)) *
          (T.frakA (k + 1) ^ (1 / 3 : ℝ) * T.frakA (k + 1) ^ (-(1 / 3 : ℝ))) := by ring
      _ = 55.2 * T.rho (k + 1) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hF']; norm_num
  have hclauseA : T.epsJ Cε (k + 1) ≤ 2.7e-4 * (Real.exp (-0.05) * T.psi0Sched (k + 2)) ^ 2 := by
    rw [hψS]
    have hsq : (T.rho (k + 1) ^ (-(1 / 2 : ℝ))) ^ 2 = (T.rho (k + 1))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρnewpos.le]; norm_num [Real.rpow_neg_one]
    have hexp : (0.95 : ℝ) ≤ Real.exp (-0.05) := by cega
    have hrhs : 2.7e-4 * (0.95 * 55.2) ^ 2 * (T.rho (k + 1))⁻¹ ≤
        2.7e-4 * (Real.exp (-0.05) * (55.2 * T.rho (k + 1) ^ (-(1 / 2 : ℝ)))) ^ 2 := by
      rw [show (Real.exp (-0.05) * (55.2 * T.rho (k + 1) ^ (-(1 / 2 : ℝ)))) ^ 2 =
        (Real.exp (-0.05) * 55.2) ^ 2 * (T.rho (k + 1) ^ (-(1 / 2 : ℝ))) ^ 2 by ring, hsq]
      have hinv : 0 ≤ (T.rho (k + 1))⁻¹ := inv_nonneg.2 hρnewpos.le
      have h1 : (0.95 * 55.2 : ℝ) ^ 2 ≤ (Real.exp (-0.05) * 55.2) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hexp]) 2
      have h2 := mul_le_mul_of_nonneg_right h1 hinv
      linarith only [h2]
    refine le_trans ?_ hrhs
    rw [← div_eq_mul_inv, le_div_iff₀ hρnewpos]
    norm_num; linarith only [hερ]
  have hNβexp : N ^ (-β) = Real.exp (-(β * L)) := by
    rw [Real.rpow_def_of_pos hNpos, hLdef]; ring_nf
  have hβL : 12 * (k : ℝ) ≤ β * L :=
    abs10_extend_aux_betaL T k hk hSR.toStateCore β L p.Λ m0r hβ0 hm0pos hm0β hΛ0 hΛL hgain
    hβfloor (hfrakA (k - 1) (by omega)) (hfrakA1 (k - 1) (by omega))
  have hclauseB : T.epsJ Cε (k + 1) ≤ 1e-8 * (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) + 1)) := by
    have hexp12 : (150000 : ℝ) ≤ Real.exp 12 := by cega
    have hek : (150000 : ℝ) ^ k ≤ Real.exp (β * L) := by
      calc (150000 : ℝ) ^ k ≤ (Real.exp 12) ^ k := pow_le_pow_left₀ (by norm_num) hexp12 k
        _ = Real.exp (12 * k) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (β * L) := Real.exp_le_exp.2 hβL
    rw [show (((k + 1 : ℕ) : ℝ) + 1) = ((k + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hβsq2 : β ^ 2 ≤ 1 / 6400 := by cega
    have h1 : T.epsJ Cε (k + 1) ≤ ((150000 : ℝ) ^ k)⁻¹ * (1 / 6400) := by
      refine hεβ.trans ?_
      rw [hNβexp]
      have hexpinv : Real.exp (-(β * L)) ≤ ((150000 : ℝ) ^ k)⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hek
      exact mul_le_mul hexpinv hβsq2 (sq_nonneg β) (by positivity)
    refine h1.trans ?_
    have hfin : (2 : ℝ) ^ (k + 2) ≤ 6.4e-5 * (150000 : ℝ) ^ k := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hj : (2 : ℝ) ^ j ≤ (150000 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have hj0 : 0 ≤ (150000 : ℝ) ^ j := by positivity
      calc (2 : ℝ) ^ (j + 1 + 2) = 8 * 2 ^ j := by ring
        _ ≤ 8 * (150000 : ℝ) ^ j := by linarith only [hj]
        _ ≤ 9.6 * (150000 : ℝ) ^ j := by linarith only [hj0]
        _ = 6.4e-5 * (150000 : ℝ) ^ (j + 1) := by ring
    have eL : ((150000 : ℝ) ^ k)⁻¹ * (1 / 6400) = 1 / (6400 * 150000 ^ k) := by norm_num
    have eR : 1e-8 * ((2 : ℝ) ^ (k + 2))⁻¹ = 1e-8 / 2 ^ (k + 2) := by rw [div_eq_mul_inv]
    rw [eL, eR, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hfin]
  obtain ⟨hA, hB⟩ := h
  have hA' : ∀ j, j + 1 ≤ k + 2 → 0 ≤ T.epsJ Cε j ∧
      T.epsJ Cε j ≤ 2.7e-4 * (Real.exp (-0.05) * T.psi0Sched (j + 1)) ^ 2 := by
    grind
  have hB' : ∀ j, j + 1 ≤ k + 2 → T.epsJ Cε j ≤ 1e-8 * (2 : ℝ) ^ (-((j : ℝ) + 1)) := by
    intro j hj
    by_cases hjk : j = k + 1
    · rw [hjk]; exact hclauseB
    · exact hB j (by omega)
  exact ⟨hA', hB'⟩

/-- The escalation condition at stage `n` only reads the sequences at index `n`. -/
theorem tower_prefixes_aux_esc (NStar : ℝ → ℝ) (κ : ℝ) (f f' r r' : ℕ → ℝ) (n : ℕ) (β : ℝ)
    (hf : f' n = f n) (hr : r' n = r n) (h : SolutionConstruction.Escalation.Esc NStar κ f r n β) :
    SolutionConstruction.Escalation.Esc NStar κ f' r' n β :=
  ⟨by rw [hf, hr]; exact h.a, by rw [hr]; exact h.b⟩

/-- The scheduled jet bounds up to `k + 1` only read the parameters, frequencies and scheduled tilts
of the layers concerned. -/
theorem tower_prefixes_aux_abs10 {κ : ℝ} {Pr : Profiles} (Cε : ℝ → ℝ)
    (T T' : TowerData κ Pr) (k : ℕ)
    (hP : ∀ i, i ≤ k → T'.P i = T.P i) (hN : ∀ i, i ≤ k → T'.N i = T.N i)
    (hψ : ∀ i, i ≤ k + 1 → T'.psi0Sched i = T.psi0Sched i) (h : T.Abs10Sched Cε (k + 1)) :
    T'.Abs10Sched Cε (k + 1) := by
  have hε : ∀ j, j ≤ k → T'.epsJ Cε j = T.epsJ Cε j := by
    intro j hj
    unfold TowerData.epsJ TowerData.gaugeJ
    rw [hP j hj, hN j hj]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hε j (by omega), hψ (j + 1) (by omega)]
    exact h.1 j hj
  · rw [hε j (by omega)]
    exact h.2 j hj

/-- The floor `2^(-(n - 1)) / 80` on `β` passes from stage `n` to stage `n + 1` when `β` is at most
halved. -/
theorem tower_prefixes_aux_floor (n : ℕ) (β β' : ℝ) (h : (2 : ℝ) ^ (-(((n : ℕ) : ℝ) - 1)) / 80 ≤ β)
    (h' : β / 2 ≤ β') : (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) - 1)) / 80 ≤ β' := by
  have h2 : (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) - 1)) = (2 : ℝ) ^ (-(((n : ℕ) : ℝ) - 1)) / 2 := by cas
  rw [h2]
  linarith

/-- One step of the prefix construction: from a prefix satisfying the induction hypothesis at stage
`n`, choose `β` by the halving rule, apply Theorem H, and return the landed member as the next
prefix, which agrees with the old one up to `t n`. -/
theorem tower_prefixes_aux_step {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNrow : ∀ β : ℝ, 0 < β → Nrow β ≤ NStar β)
    (hNabs : ∀ β : ℝ, 0 < β → NthrAbs β (Cε β) ≤ NStar β)
    (hCross : CrossRow (Pr := Pr) Cg NStar)
    (hCg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cg β) (hCε : ∀ β : ℝ, Cg β ≤ Cε β)
    (hRows : BackgroundGaugeRows (κ := κ) (Pr := Pr) Cg Nrow ∧ R1primeRow (κ := κ)
      (Pr := Pr) Cg Cε Nrow)
    (hTaylor : ∃ Ct : ℝ → ℝ, (∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 ≤ Ct β ∧ Tower.CgLower Ct β ≤ Cg β) ∧
      Tower.TaylorRows (κ := κ) (Pr := Pr) Cg Ct Nrow)
    (hP : PotentialTheoryR2) (hB : BogovskiiAnnulusR2)
    (hBump : tsupport Pr.χc ⊆ Metric.closedBall (0 : R2) 1)
    (hlogκ : |Real.log κ| ≤ 30) (hW : LandingWindowsW)
    (T : TowerData κ Pr) (n : ℕ) (β : ℝ) (hI : 1 ≤ n ∧ T.State Cg (n) ∧ T.BaseOK ∧
      T.base.firstFreeLength / Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1) ∧
      (T.base.N0 ≤ Real.log (T.N 1) ∧ T.base.A0 ≤ Real.log (T.N 1) ∧
        Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1)) ∧
      (β = (T.P (n)).β ∨ β = (T.P (n)).β / 2) ∧ (2 : ℝ) ^ (-(((n : ℕ) : ℝ) - 1)) / 80 ≤ β ∧
      SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho (n) β ∧
      (∀ m, 1 ≤ m → m ≤ n → NStar (T.P m).β ≤ T.N m) ∧ (∀ m, 1 ≤ m → m ≤ n → T.ChildBuiltAt Cg m) ∧
      T.SelfRun (n) ∧ (∀ i, i ≤ n → ∀ s ∈ Icc (T.t i) (T.t (n)), SiteJetBounds T (T.epsJ Cε) i s) ∧
      T.Abs10Sched Cε (n + 1) ∧
      (2 ≤ n →
        (SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho (n) ((T.P (n)).β / 2) →
          β = (T.P (n)).β / 2) ∧
        (¬ SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho (n) ((T.P (n)).β / 2) →
          β = (T.P (n)).β))) :
    ∃ T' : TowerData κ Pr, ∃ β' : ℝ,
      (1 ≤ n + 1 ∧ T'.State Cg (n + 1) ∧ T'.BaseOK ∧
      T'.base.firstFreeLength / Real.sqrt (κ * T'.base.A0) ≤ Real.log (T'.N 1) ∧
      (T'.base.N0 ≤ Real.log (T'.N 1) ∧ T'.base.A0 ≤ Real.log (T'.N 1) ∧
        Real.sqrt (κ * T'.base.A0) ≤ Real.log (T'.N 1)) ∧
      (β' = (T'.P (n + 1)).β ∨ β' = (T'.P (n + 1)).β / 2) ∧
      (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) - 1)) / 80 ≤ β' ∧
      SolutionConstruction.Escalation.Esc NStar κ T'.frakA T'.rho (n + 1) β' ∧
      (∀ m, 1 ≤ m → m ≤ n + 1 → NStar (T'.P m).β ≤ T'.N m) ∧
      (∀ m, 1 ≤ m → m ≤ n + 1 → T'.ChildBuiltAt Cg m) ∧
      T'.SelfRun (n + 1) ∧ (∀ i, i ≤ n + 1 → ∀ s ∈ Icc (T'.t i) (T'.t (n + 1)),
        SiteJetBounds T' (T'.epsJ Cε) i s) ∧
      T'.Abs10Sched Cε (n + 1 + 1) ∧
      (2 ≤ n + 1 →
        (SolutionConstruction.Escalation.Esc NStar κ T'.frakA T'.rho (n + 1)
          ((T'.P (n + 1)).β / 2) →
        β' = (T'.P (n + 1)).β / 2) ∧
        (¬ SolutionConstruction.Escalation.Esc NStar κ T'.frakA T'.rho (n + 1)
          ((T'.P (n + 1)).β / 2) →
          β' = (T'.P (n + 1)).β))) ∧
      T.AgreesUpTo T' n ∧ StageFacts NStar Cg Cε T' n ∧ (T'.P (n + 1)).β = β := by
  obtain ⟨hn, hS, hbase, hfree, hbasesmall, hβ, hβfloor, hEsc, hN, hbuilt,
      hself, hjets, habs, hrule⟩ := hI
  obtain ⟨run, hrun, hBrun, -, hwin, hold, hrec, hslot, hdressK, -, -, ⟨Dc, hD1, hD2⟩, hcD, hland,
      -, hNc, hlam, hgpos, hgain,
      hlen, hbuilt', hPDE, hSizes, hS', hsr, hself', hjets', hEsc', -, -, -, -⟩ :=
    theoremH NStar Cg Cε Nrow Kexp hNdom hNuni hNrow hNabs hCross hCg hCε hRows hTaylor hP hB hBump
      hlogκ T n hn hS hbase hfree
      hbasesmall β hβ
      hβfloor hEsc hN hbuilt hself hjets habs hW
  have hA : T.AgreesUpTo (run ⟨Dc, hD1, hD2⟩) n := (hrun ⟨Dc, hD1, hD2⟩).agrees
  obtain ⟨hsc, hss, hvs, hb⟩ :=
    BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars T (run ⟨Dc, hD1, hD2⟩) n hA hS.1.t_mono
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβfloor
  have hbn : ((run ⟨Dc, hD1, hD2⟩).P (n + 1)).β = β := hsr.beta
  have htn : (run ⟨Dc, hD1, hD2⟩).t n = T.t n := (hsc n le_rfl).1
  have hN1 : (run ⟨Dc, hD1, hD2⟩).N 1 = T.N 1 := (hsc 1 hn).2.2.2.1
  have hfA : (run ⟨Dc, hD1, hD2⟩).frakA n = T.frakA n := (hsc n le_rfl).2.2.2.2.2.1
  have hρ : (run ⟨Dc, hD1, hD2⟩).rho n = T.rho n := (hsc n le_rfl).2.2.2.2.2.2.1
  have hPn : (run ⟨Dc, hD1, hD2⟩).P n = T.P n := (hsc n le_rfl).2.2.1
  have hdsel : (run ⟨Dc, hD1, hD2⟩).Dsel n = Dc := hsr.dsel
  have htlt : T.t n ≤ (run ⟨Dc, hD1, hD2⟩).t (n + 1) :=
    ((hrun ⟨Dc, hD1, hD2⟩).tD_gt.1.trans (hrun ⟨Dc, hD1, hD2⟩).tD_gt.2).le
  obtain ⟨β', hβ'rule, hβ'cases, hEscβ'⟩ : ∃ β' : ℝ,
      ((SolutionConstruction.Escalation.Esc NStar κ (run ⟨Dc, hD1, hD2⟩).frakA
        (run ⟨Dc, hD1, hD2⟩).rho (n + 1)
        (β / 2) → β' = β / 2) ∧
        (¬ SolutionConstruction.Escalation.Esc NStar κ (run ⟨Dc, hD1, hD2⟩).frakA
          (run ⟨Dc, hD1, hD2⟩).rho
          (n + 1) (β / 2) → β' = β)) ∧
      (β' = β ∨ β' = β / 2) ∧
      SolutionConstruction.Escalation.Esc NStar κ (run ⟨Dc, hD1, hD2⟩).frakA
        (run ⟨Dc, hD1, hD2⟩).rho (n + 1) β' := by
    grind
  have habs' : (run ⟨Dc, hD1, hD2⟩).Abs10Sched Cε (n + 2) := by
    refine abs10_extend Cg Cε (run ⟨Dc, hD1, hD2⟩) n hn hS' ?_ ?_ hlam ?_ ?_ ?_
    · exact tower_prefixes_aux_abs10 Cε T _ n (fun i hi ↦ (hsc i hi).2.2.1)
          (fun i hi ↦ (hsc i hi).2.2.2.1)
        (fun i hi ↦ (hss i hi).2) habs
    · rw [hbn]; exact (hNabs β hβ0).trans hNc
    · rw [hρ]; exact hgain
    · rw [hbn]; exact hβfloor
    · rw [hsr.sched.1]
  refine ⟨run ⟨Dc, hD1, hD2⟩, β', ⟨by omega, hS', hBrun _, ?_, ?_, ?_, ?_, hEscβ', ?_, hbuilt',
      hself', hjets', habs', ?_⟩,
    hA, ?_, hbn⟩
  · rw [hb, hN1]; exact hfree
  · rw [hb, hN1]; exact hbasesmall
  · rw [hbn]; exact hβ'cases
  · refine tower_prefixes_aux_floor n β β' hβfloor ?_
    rcases hβ'cases with h | h <;> linarith
  · intro m hm1 hm2
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · rw [(hsc m (by omega)).2.2.1, (hsc m (by omega)).2.2.2.1]
      exact hN m hm1 (by omega)
    · have hm' : m = n + 1 := le_antisymm hm2 hm
      subst hm'
      rw [hbn]
      exact hNc
  · intro _
    rw [hbn]
    exact hβ'rule
  · refine ⟨hS', ⟨⟨by rw [hdsel]; exact hD1, by rw [hdsel]; exact hD2⟩, ?_⟩,
        ⟨?_, by rw [hdsel]; exact hcD⟩,
      ⟨hlam, hsr.sched.2, hsr.sched.1⟩,
      ⟨by rw [hρ]; exact hgain, hgpos⟩, ?_, by rw [hbn]; exact hNc, ?_, ?_, ?_, ?_, ?_,
        ?_, habs', hjets',
      ⟨hPDE, hSizes, ?_⟩, hbuilt', hself', hBrun _, ?_, hslot _, hdressK _⟩
    · convert hsr using 2
    · have h := hland
      unfold TowerData.landingFn at h
      rw [dite_eq_left ⟨hD1, hD2⟩] at h
      exact h
    · rw [htn, hvs n le_rfl]; exact hlen
    · rw [hbn]; exact tower_prefixes_aux_esc NStar κ _ _ _ _ n β hfA hρ hEsc
    · intro h2
      rw [hbn, hPn]
      refine ⟨fun h ↦ (hrule h2).1 (tower_prefixes_aux_esc NStar κ _ _ _ _ n _ hfA.symm hρ.symm h),
        fun h ↦ (hrule h2).2 (fun h' ↦ h (tower_prefixes_aux_esc NStar κ _ _ _ _ n _ hfA hρ h'))⟩
    · rw [htn]; exact hwin _
    · intro t' ht' m hm1 hm2
      rw [htn] at ht'
      obtain ⟨hL, hAb, -, -⟩ := hold _ t' ht' m hm1 hm2
      have hp := (hrec _ t' ⟨ht'.1, ht'.2.le⟩).2.2.1 m hm1 hm2
      exact ⟨hL, hAb, hp.1, hp.2⟩
    · intro t' ht'
      rw [htn] at ht'
      exact (hrec _ t' ⟨ht'.1, ht'.2.le⟩).2.2.2.1
    · intro t' ht'
      rw [htn] at ht'
      exact (hrec _ t' ht').2.2.2.2
    · intro m hm1 hm2
      exact ((hrec _ _ ⟨htlt, le_rfl⟩).1.2.2.1 m hm1 hm2).1
    · intro t' ht'
      rw [htn] at ht'
      have hσn : (run ⟨Dc, hD1, hD2⟩).sigmaFlat n = T.sigmaFlat n := (hsc n le_rfl).2.2.2.2.2.2.2.1
      have hσn1 : (run ⟨Dc, hD1, hD2⟩).sigmaFlat (n - 1) = T.sigmaFlat (n - 1) :=
        (hsc (n - 1) (by omega)).2.2.2.2.2.2.2.1
      exact ⟨stageCond_congr_left T _ _ n (fun i hi ↦ (hsc i hi).1) hσn t' (hrec _ t' ht').1,
        stageDrive_congr_left T _ _ n htn hσn1 t' (hrec _ t' ht').2.1⟩

/-- The prefixes of the tower: a sequence of towers, the `n`-th with layers `1` to `n` parked, each
agreeing with the next up to `t n`, with the base stage and the stage facts of every stage. -/
theorem tower_prefixes {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNrow : ∀ β : ℝ, 0 < β → Nrow β ≤ NStar β)
    (hNabs : ∀ β : ℝ, 0 < β → NthrAbs β (Cε β) ≤ NStar β)
    (hCross : CrossRow (Pr := Pr) Cg NStar)
    (hCg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cg β) (hCε : ∀ β : ℝ, Cg β ≤ Cε β)
    (hRows : BackgroundGaugeRows (κ := κ) (Pr := Pr) Cg Nrow ∧ R1primeRow (κ := κ)
      (Pr := Pr) Cg Cε Nrow)
    (hTaylor : ∃ Ct : ℝ → ℝ, (∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 ≤ Ct β ∧ Tower.CgLower Ct β ≤ Cg β) ∧
      Tower.TaylorRows (κ := κ) (Pr := Pr) Cg Ct Nrow)
    (hP : PotentialTheoryR2) (hB : BogovskiiAnnulusR2)
    (hBump : tsupport Pr.χc ⊆ Metric.closedBall (0 : R2) 1)
    (hlogκ : |Real.log κ| ≤ 30)
    (hBase : ∃ T₁ : TowerData κ Pr, T₁.BaseOK ∧ T₁.State Cg 1 ∧ NStar (T₁.P 1).β ≤ T₁.N 1 ∧
      T₁.ChildBuiltAt Cg 1 ∧ T₁.base.firstFreeLength / Real.sqrt (κ * T₁.base.A0) ≤
        Real.log (T₁.N 1) ∧
      (T₁.base.N0 ≤ Real.log (T₁.N 1) ∧ T₁.base.A0 ≤ Real.log (T₁.N 1) ∧
        Real.sqrt (κ * T₁.base.A0) ≤ Real.log (T₁.N 1)) ∧
      T₁.SelfRun 1 ∧ T₁.Abs10Sched Cε 2 ∧
      (∀ i, i ≤ 1 → ∀ s ∈ Icc (T₁.t i) (T₁.t 1), SiteJetBounds T₁ (T₁.epsJ Cε) i s) ∧
      SolutionConstruction.Escalation.Esc NStar κ T₁.frakA T₁.rho 1 (1 / 80) ∧
      (∃ c : ControlMember flatScheme, T₁.IsStageRun flatScheme T₁ 0 c (1 / 80)) ∧
      (∀ t' ∈ Icc (T₁.t 0) (T₁.t 1), StageDrive T₁ T₁ 0 t') ∧
      (∀ s ∈ Icc 0 (T₁.slow 0 (T₁.t 1)), |T₁.realEps1 0 s| ≤ 0.0015 ∧ |T₁.realEps2 0 s| ≤ 0.0015 ∧
        |T₁.realEps3 0 s| ≤ 0.0015 ∧ |T₁.realLam 0 s| ≤ 3.2e-4 ∧ |T₁.realEta 0 s| ≤ 1e-10) ∧
      ReducedSystem.SolvesDressedRs (T₁.psi0 1) ReducedSystem.Dressing.trivial (fun s ↦
            T₁.tauTilt 0 (T₁.ofSlow 0 s) / T₁.psi0 1)
        (T₁.zOf 0) 0 (T₁.slow 0 (T₁.t 1)))
    (hW : LandingWindowsW) :
    ∃ seq : ℕ → TowerData κ Pr,
      (seq 1).BaseOK ∧ (seq 1).State Cg 1 ∧ (seq 1).SelfRun 1 ∧ ((seq 1).P 1).β = 1 / 80 ∧
      ((seq 2).P 2).β = 1 / 80 ∧ NStar ((seq 1).P 1).β ≤ (seq 1).N 1 ∧ (seq 1).ChildBuiltAt Cg 1 ∧
      (∃ c : ControlMember flatScheme, (seq 1).IsStageRun flatScheme (seq 1) 0 c (1 / 80)) ∧
      (∀ t' ∈ Icc ((seq 1).t 0) ((seq 1).t 1), StageDrive (seq 1) (seq 1) 0 t') ∧
      (∀ s ∈ Icc 0 ((seq 1).slow 0 ((seq 1).t 1)), |(seq 1).realEps1 0 s| ≤ 0.0015 ∧
            |(seq 1).realEps2 0 s| ≤ 0.0015 ∧
        |(seq 1).realEps3 0 s| ≤ 0.0015 ∧ |(seq 1).realLam 0 s| ≤ 3.2e-4 ∧
            |(seq 1).realEta 0 s| ≤ 1e-10) ∧
      ReducedSystem.SolvesDressedRs ((seq 1).psi0 1) ReducedSystem.Dressing.trivial (fun s ↦
            (seq 1).tauTilt 0 ((seq 1).ofSlow 0 s) / (seq 1).psi0 1)
        ((seq 1).zOf 0) 0 ((seq 1).slow 0 ((seq 1).t 1)) ∧
      (∀ n, 1 ≤ n → (seq n).BaseOK) ∧
      (∀ n, 1 ≤ n → (seq n).AgreesUpTo (seq (n + 1)) n) ∧
      (∀ n, 1 ≤ n → (seq n).base = (seq 1).base ∧ (seq n).t 0 = 0) ∧
      (∀ n, 1 ≤ n → StageFacts NStar Cg Cε (seq (n + 1)) n) ∧
      (∀ n, 1 ≤ n → (seq n).base.firstFreeLength / Real.sqrt (κ * (seq n).base.A0) ≤
                Real.log ((seq n).N 1) ∧
        (seq n).base.N0 ≤ Real.log ((seq n).N 1) ∧ (seq n).base.A0 ≤ Real.log ((seq n).N 1) ∧
        Real.sqrt (κ * (seq n).base.A0) ≤ Real.log ((seq n).N 1)) := by
  classical
  obtain ⟨INV, hINV⟩ : ∃ INV : ℕ → TowerData κ Pr → ℝ → Prop,
      ∀ (n : ℕ) (T : TowerData κ Pr) (β : ℝ),
      INV n T β ↔ (1 ≤ n ∧ T.State Cg (n) ∧ T.BaseOK ∧
      T.base.firstFreeLength / Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1) ∧
      (T.base.N0 ≤ Real.log (T.N 1) ∧ T.base.A0 ≤ Real.log (T.N 1) ∧
        Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1)) ∧
      (β = (T.P (n)).β ∨ β = (T.P (n)).β / 2) ∧ (2 : ℝ) ^ (-(((n : ℕ) : ℝ) - 1)) / 80 ≤ β ∧
      SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho (n) β ∧
      (∀ m, 1 ≤ m → m ≤ n → NStar (T.P m).β ≤ T.N m) ∧ (∀ m, 1 ≤ m → m ≤ n → T.ChildBuiltAt Cg m) ∧
      T.SelfRun (n) ∧ (∀ i, i ≤ n → ∀ s ∈ Icc (T.t i) (T.t (n)), SiteJetBounds T (T.epsJ Cε) i s) ∧
      T.Abs10Sched Cε (n + 1) ∧
      (2 ≤ n →
        (SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho (n) ((T.P (n)).β / 2) →
          β = (T.P (n)).β / 2) ∧
        (¬ SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho (n) ((T.P (n)).β / 2) →
          β = (T.P (n)).β))) :=
    ⟨fun n T β ↦ 1 ≤ n ∧ T.State Cg (n) ∧ T.BaseOK ∧
      T.base.firstFreeLength / Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1) ∧
      (T.base.N0 ≤ Real.log (T.N 1) ∧ T.base.A0 ≤ Real.log (T.N 1) ∧
        Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1)) ∧
      (β = (T.P (n)).β ∨ β = (T.P (n)).β / 2) ∧ (2 : ℝ) ^ (-(((n : ℕ) : ℝ) - 1)) / 80 ≤ β ∧
      SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho (n) β ∧
      (∀ m, 1 ≤ m → m ≤ n → NStar (T.P m).β ≤ T.N m) ∧ (∀ m, 1 ≤ m → m ≤ n → T.ChildBuiltAt Cg m) ∧
      T.SelfRun (n) ∧ (∀ i, i ≤ n → ∀ s ∈ Icc (T.t i) (T.t (n)), SiteJetBounds T (T.epsJ Cε) i s) ∧
      T.Abs10Sched Cε (n + 1) ∧
      (2 ≤ n →
        (SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho (n) ((T.P (n)).β / 2) →
          β = (T.P (n)).β / 2) ∧
        (¬ SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho (n) ((T.P (n)).β / 2) →
          β = (T.P (n)).β)),
          fun _ _ _ ↦ Iff.rfl⟩
  have step : ∀ (n : ℕ) (T : TowerData κ Pr) (β : ℝ), INV n T β → ∃ T' : TowerData κ Pr, ∃ β' : ℝ,
      INV (n + 1) T' β' ∧ T.AgreesUpTo T' n ∧ StageFacts NStar Cg Cε T' n ∧
      (T'.P (n + 1)).β = β := by
    intro n T β h
    obtain ⟨T', β', h1, h2⟩ :=
      tower_prefixes_aux_step NStar Cg Cε Nrow Kexp hNdom hNuni hNrow hNabs hCross hCg hCε
          hRows hTaylor hP hB
      hBump hlogκ hW T n β ((hINV n T β).1 h)
    exact ⟨T', β', (hINV (n + 1) T' β').2 h1, h2⟩
  have step' : ∀ s : {q : ℕ × TowerData κ Pr × ℝ // INV q.1 q.2.1 q.2.2},
      ∃ s' : {q : ℕ × TowerData κ Pr × ℝ // INV q.1 q.2.1 q.2.2}, s'.1.1 = s.1.1 + 1 ∧
      s.1.2.1.AgreesUpTo s'.1.2.1 s.1.1 ∧
      StageFacts NStar Cg Cε s'.1.2.1 s.1.1 ∧ (s'.1.2.1.P (s.1.1 + 1)).β = s.1.2.2 := by
    intro s
    obtain ⟨T', β', h1, h2, h3, h4⟩ := step s.1.1 s.1.2.1 s.1.2.2 s.2
    exact ⟨⟨(s.1.1 + 1, T', β'), h1⟩, rfl, h2, h3, h4⟩
  choose g hg using step'
  obtain ⟨T₁, hB1, hS1, hN1, hC1, hfree1, hsmall1, hself1, habs1, hjets1, hEsc1, hrun0,
      hdrive0, hslot0, hdress0⟩ := hBase
  have hI1 : INV 1 T₁ (1 / 80) := by
    refine (hINV 1 T₁ (1 / 80)).2 ⟨le_rfl, hS1, hB1, hfree1, hsmall1, Or.inl hB1.beta1.symm,
        ?_, hEsc1, ?_, ?_,
      hself1, hjets1, habs1, fun h ↦ absurd h (by norm_num)⟩
    · rw [show -(((1 : ℕ) : ℝ) - 1) = 0 by norm_num, Real.rpow_zero]
    · intro m h1 h2
      obtain rfl : m = 1 := le_antisymm h2 h1
      exact hN1
    · intro m h1 h2
      obtain rfl : m = 1 := le_antisymm h2 h1
      exact hC1
  let s₁ : {q : ℕ × TowerData κ Pr × ℝ // INV q.1 q.2.1 q.2.2} := ⟨(1, T₁, 1 / 80), hI1⟩
  let a : ℕ → {q : ℕ × TowerData κ Pr × ℝ // INV q.1 q.2.1 q.2.2} := fun n ↦ g^[n] s₁
  have haS : ∀ n, a (n + 1) = g (a n) := fun n ↦ Function.iterate_succ_apply' g n s₁
  have hidx : ∀ n, (a n).1.1 = n + 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => rw [haS, (hg (a m)).1, ih]
  have hbq : ∀ m, (a m).1.2.1.base = T₁.base := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [haS]; exact (hg (a m)).2.1.base.trans ih
  refine ⟨fun n ↦ (a (n - 1)).1.2.1, hB1, hS1, hself1, hB1.beta1, ?_, hN1, hC1, hrun0, hdrive0,
      hslot0, hdress0,
    ?_, ?_, ?_, ?_, ?_⟩
  · change ((g s₁).1.2.1.P 2).β = 1 / 80
    exact (hg s₁).2.2.2
  · intro n _
    exact ((hINV _ _ _).1 (a (n - 1)).2).2.2.1
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    change (a m).1.2.1.AgreesUpTo (a (m + 1)).1.2.1 (m + 1)
    have h := (hg (a m)).2.1
    rw [hidx m, ← haS m] at h
    exact h
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    change (a m).1.2.1.base = T₁.base ∧ (a m).1.2.1.t 0 = 0
    exact ⟨hbq m, ((hINV _ _ _).1 (a m).2).2.2.1.t_zero⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    change StageFacts NStar Cg Cε (a (m + 1)).1.2.1 (m + 1)
    have h := (hg (a m)).2.2.1
    rw [hidx m, ← haS m] at h
    exact h
  · intro n _
    have h := (hINV _ _ _).1 (a (n - 1)).2
    exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

/-- There is an eventual value operator on sequences: it returns the eventual constant value of an
eventually constant sequence, and some term of index at least `1` in general. -/
theorem tower_glue_aux_ev :
    ∃ ev : (α : Type) → (ℕ → α) → α,
      (∀ (α : Type) (f : ℕ → α) (J : ℕ), (∀ j, J ≤ j → f j = f J) → ev α f = f J) ∧
      (∀ (α : Type) (f : ℕ → α), ∃ j, 1 ≤ j ∧ ev α f = f j) := by
  classical
  refine ⟨fun α f ↦ if h : ∃ J, ∀ j, J ≤ j → f j = f J then f (Classical.choose h) else f 1, ?_, ?_⟩
  · intro α f J hJ
    have h : ∃ J, ∀ j, J ≤ j → f j = f J := ⟨J, hJ⟩
    dsimp only
    rw [dite_eq_left h]
    have h1 := Classical.choose_spec h (max J (Classical.choose h)) (le_max_right _ _)
    have h2 := hJ (max J (Classical.choose h)) (le_max_left _ _)
    exact h1.symm.trans h2
  · intro α f
    dsimp only
    by_cases h : ∃ J, ∀ j, J ≤ j → f j = f J
    · rw [dite_eq_left h]
      exact ⟨max (Classical.choose h) 1, le_max_right _ _,
          (Classical.choose_spec h _ (le_max_left _ _)).symm⟩
    · rw [dite_eq_right h]
      exact ⟨1, le_rfl, rfl⟩

/-- A sequence that stops changing from index `J` on is constant from `J` on. -/
theorem tower_glue_aux_stable {α : Type} (f : ℕ → α) (J : ℕ)
    (h : ∀ j, J ≤ j → f (j + 1) = f j) : ∀ j, J ≤ j → f j = f J := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [h k hk, ih]

/-- Along a sequence of agreeing prefixes the last parking times `(seq i).t i` increase. -/
theorem tower_glue_aux_tmono {κ : ℝ} {Pr : Profiles} (seq : ℕ → TowerData κ Pr)
    (hagree : ∀ n, 1 ≤ n → (seq n).AgreesUpTo (seq (n + 1)) n)
    (hmono : ∀ n, 1 ≤ n → (seq (n + 1)).t n < (seq (n + 1)).t (n + 1))
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : (seq i).t i ≤ (seq j).t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have h1 : (seq (k + 1)).t k = (seq k).t k := ((hagree k (by omega)).times k le_rfl).1
    have h2 := hmono k (by omega)
    linarith

/-- The tower built from the eventual values of the prefixes agrees with every prefix up to its last
parking time and satisfies the base conditions. -/
private theorem tower_glue_aux_main {κ : ℝ} {Pr : Profiles} (seq : ℕ → TowerData κ Pr)
    (hagree : ∀ n, 1 ≤ n → (seq n).AgreesUpTo (seq (n + 1)) n)
    (hmono : ∀ n, 1 ≤ n → (seq (n + 1)).t n < (seq (n + 1)).t (n + 1))
    (hB : ∀ n, 1 ≤ n → (seq n).BaseOK)
    (ev : (α : Type) → (ℕ → α) → α)
    (hev1 : ∀ (α : Type) (f : ℕ → α) (J : ℕ), (∀ j, J ≤ j → f j = f J) → ev α f = f J)
    (hev2 : ∀ (α : Type) (f : ℕ → α), ∃ j, 1 ≤ j ∧ ev α f = f j)
    (T : TowerData κ Pr)
    (hbase : T.base = (seq 1).base)
    (hP : ∀ m, T.P m = ev _ (fun j ↦ (seq j).P m))
    (ht : ∀ m, T.t m = ev _ (fun j ↦ (seq j).t m))
    (hms : ∀ m, T.manStart m = ev _ (fun j ↦ (seq j).manStart m))
    (hD : ∀ m, T.Dsel m = ev _ (fun j ↦ (seq j).Dsel m))
    (hψ : ∀ t', T.ψ t' = ev _ (fun j ↦ (seq j).ψ t'))
    (hX : ∀ m t', T.X m t' = ev _ (fun j ↦ (seq j).X m t'))
    (hθ : ∀ m t', (m ≠ 0 ∨ t' < 0) → T.θL m t' = ev _ (fun j ↦ (seq j).θL m t'))
    (hom : ∀ m t', (m ≠ 0 ∨ t' < 0) → T.omL m t' = ev _ (fun j ↦ (seq j).omL m t'))
    (hu : ∀ m t', (m ≠ 0 ∨ t' < 0) → T.uL m t' = ev _ (fun j ↦ (seq j).uL m t'))
    (hθ0 : ∀ t', 0 ≤ t' → ∀ x,
      T.θL 0 t' x = T.base.Theta0 * Real.sin (inner ℝ (T.xi 0 t') x) * Pr.χ0 (rot (-(T.ψ t')) x))
    (hu0 : ∀ t', 0 ≤ t' → ∀ x, T.uL 0 t' x = perpGrad (T.basePsi t') x)
    (hom0 : ∀ t', 0 ≤ t' → ∀ x, T.omL 0 t' x = curl2 (T.uL 0 t') x)
    (hPhi : ∀ m t' s, T.Phi m t' s = ev _ (fun j ↦ (seq j).Phi m t' s))
    (hRhat : ∀ m t' s, T.Rhat m t' s = ev _ (fun j ↦ (seq j).Rhat m t' s)) :
    T.BaseOK ∧ ∀ n, 1 ≤ n → (seq n).AgreesUpTo T n := by
  have hev : ∀ (α : Type) (f : ℕ → α) (J : ℕ), (∀ j, J ≤ j → f (j + 1) = f j) → ev α f = f J :=
    fun α f J h ↦ hev1 α f J (tower_glue_aux_stable f J h)
  have hd := tower_glue_aux_tmono seq hagree hmono
  have hb : ∀ j, 1 ≤ j → (seq j).base = (seq 1).base := fun j hj ↦
    tower_glue_aux_stable (fun j ↦ (seq j).base) 1 (fun j hj ↦ (hagree j hj).base) j hj
  have hPn : ∀ n, 1 ≤ n → ∀ m, m ≤ n → T.P m = (seq n).P m := by
    intro n hn m hm
    rw [hP]
    exact hev _ (fun j ↦ (seq j).P m) n (fun j hj ↦ ((hagree j (by omega)).params m (by omega)).1)
  have htn : ∀ n, 1 ≤ n → ∀ m, m ≤ n → T.t m = (seq n).t m := by
    intro n hn m hm
    rw [ht]
    exact hev _ (fun j ↦ (seq j).t m) n (fun j hj ↦ ((hagree j (by omega)).times m (by omega)).1)
  have hmsn : ∀ n, 1 ≤ n → ∀ m, m ≤ n → T.manStart m = (seq n).manStart m := by
    intro n hn m hm
    rw [hms]
    exact hev _ (fun j ↦ (seq j).manStart m) n (fun j hj ↦
        ((hagree j (by omega)).times m (by omega)).2)
  have hDn : ∀ n, 1 ≤ n → ∀ m, m < n → T.Dsel m = (seq n).Dsel m := by
    intro n _ m hm
    rw [hD]
    exact hev _ (fun j ↦ (seq j).Dsel m) n
      (fun j hj ↦ ((hagree j (by omega)).params m (by omega)).2 (by omega))
  have hψn : ∀ n, 1 ≤ n → ∀ t', t' ≤ (seq n).t n → T.ψ t' = (seq n).ψ t' := by
    intro n hn t' ht'
    rw [hψ]
    exact hev _ (fun j ↦ (seq j).ψ t') n
      (fun j hj ↦ (hagree j (by omega)).control t' (ht'.trans (hd n j hn hj)))
  have hXn : ∀ n, 1 ≤ n → ∀ m, m ≤ n → ∀ t', t' ≤ (seq n).t n → T.X m t' = (seq n).X m t' := by
    intro n hn m hm t' ht'
    rw [hX]
    exact hev _ (fun j ↦ (seq j).X m t') n
      (fun j hj ↦ ((hagree j (by omega)).fields m (by omega) t' (ht'.trans (hd n j hn hj))).2.2.2)
  have hPhin : ∀ n, 1 ≤ n → ∀ m, m ≤ n → ∀ s, s ≤ (seq n).t n → ∀ t', t' ≤ (seq n).t n →
      T.Phi m t' s = (seq n).Phi m t' s := by
    intro n hn m hm s hs t' ht'
    rw [hPhi]
    exact hev _ (fun j ↦ (seq j).Phi m t' s) n (fun j hj ↦
      ((hagree j (by omega)).kin m (by omega) s (hs.trans (hd n j hn hj)) t'
        (ht'.trans (hd n j hn hj))).1)
  have hRhatn : ∀ n, 1 ≤ n → ∀ m, m ≤ n → ∀ s, s ≤ (seq n).t n → ∀ t', t' ≤ (seq n).t n →
      T.Rhat m t' s = (seq n).Rhat m t' s := by
    intro n hn m hm s hs t' ht'
    rw [hRhat]
    exact hev _ (fun j ↦ (seq j).Rhat m t' s) n (fun j hj ↦
      ((hagree j (by omega)).kin m (by omega) s (hs.trans (hd n j hn hj)) t'
        (ht'.trans (hd n j hn hj))).2)
  have hxi : ∀ n, 1 ≤ n → ∀ t', t' ≤ (seq n).t n → T.xi 0 t' = (seq n).xi 0 t' := by
    intro n hn t' ht'
    have h1 : T.ψ t' = (seq n).ψ t' := hψn n hn t' ht'
    have h2 : T.base = (seq n).base := by rw [hbase, hb n hn]
    simp only [TowerData.xi, TowerData.N, TowerData.xiN, h1, h2, ite_true]
  have hbasePsi : ∀ n, 1 ≤ n → ∀ t', 0 ≤ t' → t' ≤ (seq n).t n →
      T.basePsi t' = (seq n).basePsi t' := by
    intro n hn t' h0 ht'
    have hOm : T.Om0 t' = (seq n).Om0 t' := by
      unfold TowerData.Om0
      rw [hbase, hb n hn]
      congr 1
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [uIcc_of_le h0] at hτ
      change Real.sin (T.ψ τ) = Real.sin ((seq n).ψ τ)
      rw [hψn n hn τ (hτ.2.trans ht')]
    funext x
    unfold TowerData.basePsi
    rw [hOm, hxi n hn t' ht', hψn n hn t' ht', hbase, hb n hn]
  have hθn : ∀ n, 1 ≤ n → ∀ m, m ≤ n → ∀ t', t' ≤ (seq n).t n → T.θL m t' = (seq n).θL m t' := by
    intro n hn m hm t' ht'
    by_cases hc : m ≠ 0 ∨ t' < 0
    · rw [hθ m t' hc]
      exact hev _ (fun j ↦ (seq j).θL m t') n
        (fun j hj ↦ ((hagree j (by omega)).fields m (by omega) t' (ht'.trans (hd n j hn hj))).1)
    · push Not at hc
      obtain ⟨rfl, h0⟩ := hc
      funext x
      rw [hθ0 t' h0 x, (hB n hn).theta0 t' h0 x, hxi n hn t' ht', hψn n hn t' ht', hbase, hb n hn]
  have hun : ∀ n, 1 ≤ n → ∀ m, m ≤ n → ∀ t', t' ≤ (seq n).t n → T.uL m t' = (seq n).uL m t' := by
    intro n hn m hm t' ht'
    by_cases hc : m ≠ 0 ∨ t' < 0
    · rw [hu m t' hc]
      exact hev _ (fun j ↦ (seq j).uL m t') n
        (fun j hj ↦ ((hagree j (by omega)).fields m (by omega) t' (ht'.trans (hd n j hn hj))).2.2.1)
    · push Not at hc
      obtain ⟨rfl, h0⟩ := hc
      funext x
      rw [hu0 t' h0 x, (hB n hn).u0 t' h0 x, hbasePsi n hn t' h0 ht']
  have homn : ∀ n, 1 ≤ n → ∀ m, m ≤ n → ∀ t', t' ≤ (seq n).t n → T.omL m t' = (seq n).omL m t' := by
    intro n hn m hm t' ht'
    by_cases hc : m ≠ 0 ∨ t' < 0
    · rw [hom m t' hc]
      exact hev _ (fun j ↦ (seq j).omL m t') n
        (fun j hj ↦ ((hagree j (by omega)).fields m (by omega) t' (ht'.trans (hd n j hn hj))).2.1)
    · push Not at hc
      obtain ⟨rfl, h0⟩ := hc
      funext x
      rw [hom0 t' h0 x, (hB n hn).om0 t' h0 x, hun n hn 0 (Nat.zero_le _) t' ht']
  refine ⟨?_, fun n hn ↦ ?_⟩
  · have hB1 := hB 1 le_rfl
    have ht0 : T.t 0 = 0 := by rw [htn 1 le_rfl 0 (Nat.zero_le _)]; exact hB1.t_zero
    have ht1 : T.t 1 = (seq 1).t 1 := htn 1 le_rfl 1 le_rfl
    have hP1 : T.P 1 = (seq 1).P 1 := hPn 1 le_rfl 1 le_rfl
    have hms1 : T.manStart 1 = (seq 1).manStart 1 := hmsn 1 le_rfl 1 le_rfl
    have hψ0 : T.ψ 0 = 0 := by
      obtain ⟨j, hj, hjv⟩ := hev2 _ (fun j ↦ (seq j).ψ 0)
      rw [hψ, hjv]
      exact (hB j hj).rest.1
    refine ⟨ht0, ⟨hψ0, ?_⟩, ?_, ?_, ?_, hθ0, hu0, hom0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht1]
      have h1 : derivWithin T.ψ (Icc 0 ((seq 1).t 1)) 0 =
          derivWithin (seq 1).ψ (Icc 0 ((seq 1).t 1)) 0 := by
        apply derivWithin_congr
        · intro s hs
          exact hψn 1 le_rfl s hs.2
        · rw [hψ0, hB1.rest.1]
      rw [h1]
      exact hB1.rest.2
    · intro t' ht'
      obtain ⟨j, hj, hjv⟩ := hev2 _ (fun j ↦ (seq j).ψ t')
      rw [hψ, hjv]
      refine (hB j hj).free_window t' ?_
      rw [hb j hj, ← hbase]
      exact ht'
    · rw [hbase]; exact hB1.normalisation
    · rw [hbase]; exact hB1.N0_ge
    · rw [hP1]; exact hB1.beta1
    · rw [hP1]; exact hB1.steer1
    · rw [hP1, hbase]; exact hB1.units1
    · rw [hms1, hbase]; exact hB1.manStart1
    · intro t' ht'
      obtain ⟨j, hj, hjv⟩ := hev2 _ (fun j ↦ (seq j).Rhat 1 t' 0)
      have hmsj : (seq j).manStart 1 = T.manStart 1 := by grind
      have key := (hB j hj).free_growth t' (by rw [hmsj]; exact ht')
      have hTin : T.tIn 1 = 0 := by simp only [TowerData.tIn]; exact ht0
      have hjin : (seq j).tIn 1 = 0 := by simp only [TowerData.tIn]; exact (hB j hj).t_zero
      simp only [TowerData.growth, TowerData.whatD] at key ⊢
      rw [hTin, hRhat, hjv, hbase, ← hb j hj]
      rw [hjin] at key
      exact key
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hbase, hb n hn]
    · intro m hm
      exact ⟨hPn n hn m hm, fun hm' ↦ hDn n hn m hm'⟩
    · intro m hm
      exact ⟨htn n hn m hm, hmsn n hn m hm⟩
    · exact hψn n hn
    · have hlt : (seq n).t n < (seq (n + 1)).t (n + 1) := by grind
      have h2 : deriv T.ψ ((seq n).t n) = deriv (seq (n + 1)).ψ ((seq n).t n) := by
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [Iio_mem_nhds hlt] with u hu
        exact hψn (n + 1) (by omega) u (le_of_lt hu)
      rw [h2]
      exact (hagree n hn).control_deriv
    · intro m hm t' ht'
      exact ⟨hθn n hn m hm t' ht', homn n hn m hm t' ht', hun n hn m hm t' ht',
          hXn n hn m hm t' ht'⟩
    · intro m hm s hs t' ht'
      exact ⟨hPhin n hn m hm s hs t' ht', hRhatn n hn m hm s hs t' ht'⟩

/-- Gluing: a sequence of prefixes, each agreeing with the next and each with its base conditions,
has a single tower that agrees with all of them. -/
theorem tower_glue {κ : ℝ} {Pr : Profiles} (seq : ℕ → TowerData κ Pr)
    (hagree : ∀ n, 1 ≤ n → (seq n).AgreesUpTo (seq (n + 1)) n)
    (hmono : ∀ n, 1 ≤ n → (seq (n + 1)).t n < (seq (n + 1)).t (n + 1))
    (hB : ∀ n, 1 ≤ n → (seq n).BaseOK) :
    ∃ T : TowerData κ Pr, T.BaseOK ∧ ∀ n, 1 ≤ n → (seq n).AgreesUpTo T n := by
  obtain ⟨ev, hev1, hev2⟩ := tower_glue_aux_ev
  obtain ⟨T₀, h0b, h0P, h0t, h0ms, h0D, h0ψ, h0X, h0θ, h0om, h0u, h0Phi, h0R⟩ :
      ∃ T₀ : TowerData κ Pr, T₀.base = (seq 1).base ∧ (∀ m, T₀.P m = ev _ (fun j ↦ (seq j).P m)) ∧
        (∀ m, T₀.t m = ev _ (fun j ↦ (seq j).t m)) ∧
        (∀ m, T₀.manStart m = ev _ (fun j ↦ (seq j).manStart m)) ∧
        (∀ m, T₀.Dsel m = ev _ (fun j ↦ (seq j).Dsel m)) ∧
        (∀ t', T₀.ψ t' = ev _ (fun j ↦ (seq j).ψ t')) ∧
        (∀ m t', T₀.X m t' = ev _ (fun j ↦ (seq j).X m t')) ∧
        (∀ m t', T₀.θL m t' = ev _ (fun j ↦ (seq j).θL m t')) ∧
        (∀ m t', T₀.omL m t' = ev _ (fun j ↦ (seq j).omL m t')) ∧
        (∀ m t', T₀.uL m t' = ev _ (fun j ↦ (seq j).uL m t')) ∧
        (∀ m t' s, T₀.Phi m t' s = ev _ (fun j ↦ (seq j).Phi m t' s)) ∧
        (∀ m t' s, T₀.Rhat m t' s = ev _ (fun j ↦ (seq j).Rhat m t' s)) :=
    ⟨{ base := (seq 1).base
       P := fun m ↦ ev _ (fun j ↦ (seq j).P m)
       t := fun m ↦ ev _ (fun j ↦ (seq j).t m)
       manStart := fun m ↦ ev _ (fun j ↦ (seq j).manStart m)
       ψ := fun t' ↦ ev _ (fun j ↦ (seq j).ψ t')
       Dsel := fun m ↦ ev _ (fun j ↦ (seq j).Dsel m)
       θL := fun m t' ↦ ev _ (fun j ↦ (seq j).θL m t')
       omL := fun m t' ↦ ev _ (fun j ↦ (seq j).omL m t')
       uL := fun m t' ↦ ev _ (fun j ↦ (seq j).uL m t')
       X := fun m t' ↦ ev _ (fun j ↦ (seq j).X m t')
       Phi := fun m t' s ↦ ev _ (fun j ↦ (seq j).Phi m t' s)
       Rhat := fun m t' s ↦ ev _ (fun j ↦ (seq j).Rhat m t' s) },
     rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
     fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  let T : TowerData κ Pr :=
    { T₀ with
      θL := fun m t' ↦ if m = 0 ∧ 0 ≤ t' then
          fun x ↦ T₀.base.Theta0 * Real.sin (inner ℝ (T₀.xi 0 t') x) * Pr.χ0 (rot (-(T₀.ψ t')) x)
        else T₀.θL m t'
      uL := fun m t' ↦ if m = 0 ∧ 0 ≤ t' then perpGrad (T₀.basePsi t') else T₀.uL m t'
      omL := fun m t' ↦ if m = 0 ∧ 0 ≤ t' then curl2 (perpGrad (T₀.basePsi t')) else T₀.omL m t' }
  have hxi : ∀ t', T.xi 0 t' = T₀.xi 0 t' := fun _ ↦ rfl
  have hbp : ∀ t', T.basePsi t' = T₀.basePsi t' := fun _ ↦ rfl
  have hneg : ∀ (m : ℕ) (t' : ℝ), (m ≠ 0 ∨ t' < 0) → ¬ (m = 0 ∧ 0 ≤ t') := by
    rintro m t' hc ⟨rfl, h⟩
    rcases hc with h' | h'
    · exact h' rfl
    · linarith
  refine ⟨T, tower_glue_aux_main seq hagree hmono hB ev hev1 hev2 T h0b h0P h0t h0ms h0D h0ψ h0X
    ?_ ?_ ?_ ?_ ?_ ?_ h0Phi h0R⟩
  · intro m t' hc
    change (if m = 0 ∧ 0 ≤ t' then _ else T₀.θL m t') = _
    rw [ite_eq_right (hneg m t' hc), h0θ]
  · intro m t' hc
    change (if m = 0 ∧ 0 ≤ t' then _ else T₀.omL m t') = _
    rw [ite_eq_right (hneg m t' hc), h0om]
  · intro m t' hc
    change (if m = 0 ∧ 0 ≤ t' then _ else T₀.uL m t') = _
    rw [ite_eq_right (hneg m t' hc), h0u]
  · intro t' ht x
    change (if (0 : ℕ) = 0 ∧ 0 ≤ t' then
        (fun x ↦ T₀.base.Theta0 * Real.sin (inner ℝ (T₀.xi 0 t') x) * Pr.χ0 (rot (-(T₀.ψ t')) x))
      else T₀.θL 0 t') x = _
    rw [ite_eq_left ⟨rfl, ht⟩, hxi]
  · intro t' ht x
    change (if (0 : ℕ) = 0 ∧ 0 ≤ t' then perpGrad (T₀.basePsi t') else T₀.uL 0 t') x = _
    rw [ite_eq_left ⟨rfl, ht⟩, hbp]
  · intro t' ht x
    change (if (0 : ℕ) = 0 ∧ 0 ≤ t' then curl2 (perpGrad (T₀.basePsi t')) else T₀.omL 0 t') x =
      curl2 (if (0 : ℕ) = 0 ∧ 0 ≤ t' then perpGrad (T₀.basePsi t') else T₀.uL 0 t') x
    rw [ite_eq_left ⟨rfl, ht⟩, ite_eq_left ⟨rfl, ht⟩]

end Tower
end BoussinesqBlowup
