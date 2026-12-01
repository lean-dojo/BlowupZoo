/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import BoussinesqBlowup.StageStep.NextStage.Statement.Landing
public import BoussinesqBlowup.StageStep.Landing.PreCrossing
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

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `TowerSpec`: The specification of a finished tower: the bounds on `κ`, the base conditions, the
  state at every stage, every stage a landed run with its hump length in `[1.47, 1.60]`, the gain,
  length and threshold bounds, the escalation condition, the halving rule, and the windows and
  records on every stage.
* `TowerSpecCore`: The fields of a tower specification that the planar and the ring towers state in
  the same form.
* `TowerSpec.toCore`: The shared core of a planar tower specification.
* `stageCond_congr_left`: The stage conditions only read the parking times and the parent's rate of
  the reference tower.
* `stageDrive_congr_left`: The drive records only read `t k` and `sigmaFlat (k - 1)` of the
  reference tower.
* `abs10_extend_aux_betaL`: With the gain bound, the floor on `β` and the growth of the flat values,
  the child satisfies `12 k ≤ β log N`, the step that makes its jet error small.
* `tower_prefixes_aux_esc`: The escalation condition at stage `n` only reads the sequences at index
  `n`.
* `tower_prefixes_aux_abs10`: The scheduled jet bounds up to `k + 1` only read the parameters,
  frequencies and scheduled tilts of the layers concerned.
* `tower_prefixes_aux_floor`: The floor `2^(-(n - 1)) / 80` on `β` passes from stage `n` to stage `n
  + 1` when `β` is at most halved.
* `tower_glue_aux_ev`: There is an eventual value operator on sequences: it returns the eventual
  constant value of an eventually constant sequence, and some term of index at least `1` in general.
* `tower_glue_aux_stable`: A sequence that stops changing from index `J` on is constant from `J` on.
* `tower_glue_aux_tmono`: Along a sequence of agreeing prefixes the last parking times `(seq i).t i`
  increase.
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
`12 k ≤ β log N`, the step that makes its jet error small. -/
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

end Tower
end BoussinesqBlowup
