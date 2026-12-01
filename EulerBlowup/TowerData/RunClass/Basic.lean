/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import EulerBlowup.TowerData.Threshold
public import EulerBlowup.TowerData.Base
public import EulerBlowup.TowerData.Drift
public import BoussinesqBlowup.StageStep.NextStage.ChainStep
import CAS.CEGA
import Mathlib.Algebra.Order.Archimedean.Real.Hom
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
# Stage runs and stage records of the ring tower

`NodeKinematics` is the law of motion of the centre and the nodes in one ring stage: the centre
moves with the centre-weighted layer velocities at the centre, node `j` moves with the velocity
`Vlt j` of the steering and the older layers, and each node is born at the centre. `IsStageRun` and
`IsPartialRun` say that a tower `T'` continues `T` by a full or partial stage `k + 1` under the
flat steering scheme, with the steering law driven by the ring strain `StrueR`, and `RunRegular`
collects the smoothness of all fields along such a run. `SelfRun` says that the last stage of a
tower is such a run of itself.

We also define the per-layer bounds the ring step theorem carries: the landing facts `LandedR`,
the node bounds `LnodeGrow` from insertion to landing, the ring site jet bounds `SiteJetBoundsRing`
with the conjugation factor `conjFactor`, the stage records `StageRecords` and `StageCarried`, and
the hypotheses `HStageHyps` of the stage system, and `base_siteJets_along_run` proves the jet
bounds of the base layer along a run. For a continuation of a tower under `HStageHyps`,
`HStageHyps.nStar_le_N_succ` gives the frequency threshold `NStar β_j ≤ N_j` through stage
`k + 1`. For a continuation of a tower in the reduced state `StateRed` through stage `k`,
`StateRed.two_mul_log_N_le_succ` and `StateRed.N_sq_le_succ` give the growth
`N_n ^ 2 ≤ N_{n+1}` of the frequencies through stage `k`, and `StateRed.tIn_le_t` the entry
times `tIn m ≤ t_k` of the layers `m ≤ k + 1`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

/-- A velocity law on the half-plane: a map from vorticity fields to velocity fields. -/
abbrev KOp := (R2 → ℝ) → R2 → R2

namespace TowerData

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)

/-- Law of motion of the centre and the nodes up to time `τ` in stage `k`. The centre moves with
`∑_m w_m(t) u_{L,m}(t, 0)` over the inserted layers `m ≤ k + 1`, node `j` moves with the velocity
`Vlt j` of the steering and the layers older than `j` read at the node, and node `j ≥ 1` is born at
the centre at the insertion time of layer `j`. The velocities are continuous, the nodes `C¹`, and
the laws also hold one-sidedly at `τ`. -/
structure NodeKinematics (k : ℕ) (τ : ℝ) : Prop where
  /-- The centre moves with the centre-weighted velocities of the inserted layers at the centre. -/
  centre : ∀ t' ∈ Icc 0 τ,
    HasDerivWithinAt T.xc (∑ m ∈ Finset.range (k + 2), if T.pl.tIn m ≤
      t' then T.cwt m t' • T.pl.uL m t' 0 else 0) (Icc 0 τ) t'
  /-- Node `j` moves with the velocity beneath layer `j` read at the node. -/
  nodes : ∀ j, j ≤ k + 1 → ∀ t' ∈ Icc (T.pl.tIn j) τ, 0 ≤ t' →
    HasDerivWithinAt (T.node j) (T.Vlt j t' (T.nodeRel j t')) (Icc (T.pl.tIn j) τ) t'
  /-- Node `j ≥ 1` starts at the centre when layer `j` is inserted. -/
  insert : ∀ j, 1 ≤ j → j ≤ k + 1 → T.pl.tIn j ≤ τ → T.node j (T.pl.tIn j) = T.xc (T.pl.tIn j)
  /-- The centre velocity `xcDot` is continuous on `[0, τ]`. -/
  centre_cont : ContinuousOn T.xcDot (Icc 0 τ)
  /-- For `j ≤ k + 1`, the velocity `Vlt j` read at node `j` is continuous on `[tIn_j, τ]`. -/
  nodes_cont : ∀ j, j ≤ k + 1 →
    ContinuousOn (fun u ↦ T.Vlt j u (T.nodeRel j u)) (Icc (T.pl.tIn j) τ)
  /-- Each node `j ≤ k + 1` is `C¹` on `[tIn_j, τ]`. -/
  nodes_C1 : ∀ j, j ≤ k + 1 → ContDiffOn ℝ 1 (T.node j) (Icc (T.pl.tIn j) τ)
  /-- The law of the centre also holds at `τ`, as a derivative within `[0, ∞)`. -/
  centre_at : HasDerivWithinAt T.xc (∑ m ∈ Finset.range (k + 2), if T.pl.tIn m ≤
    τ then T.cwt m τ • T.pl.uL m τ 0 else 0) (Ici 0) τ
  /-- For `j ≤ k + 1` with `tIn_j < τ`, the law of node `j` also holds at `τ`, as a derivative
  within `[0, ∞)`. -/
  nodes_at : ∀ j, j ≤ k + 1 → T.pl.tIn j < τ →
    HasDerivWithinAt (T.node j) (T.Vlt j τ (T.nodeRel j τ)) (Ici 0) τ

/-- Ring strain that drives the steering law in stage `k`: the planar `Strue` for the base stage,
and for `k ≥ 1` the shear of the background velocity `Vlt k` at node `k` across the crests of layer
`k`, corrected by the steering rotation. -/
@[expose] def StrueR (k : ℕ) (t : ℝ) : ℝ :=
  if k = 0 then T.pl.Strue 0 t else
  -(inner ℝ (T.pl.xiN k t) ((fderiv ℝ (T.Vlt k t) (T.nodeRel k t)) (perp (T.pl.xiN k t)) -
      deriv T.pl.ψ t • perp (perp (T.pl.xiN k t)))) / ‖T.pl.xiN k t‖ ^ 2

/-- `T'` continues `T` by a full stage `k + 1` with control member `c` of the flat scheme. The
towers agree through stage `k`, the next layer gets the exponent `βnext`, the log-gain `Λnext`, the
scheduled steering factor and the tilt number `aPrevNext = frakAman k`, and the manoeuvre starts
strictly between `t_k` and `t_{k+1}`. Before the manoeuvre the steering angle follows `ψ' = -StrueR`
and the slope of the child goes from `-X ψ₀` at `t_k` to `X ψ₀` at the start of the manoeuvre, with
`X = Tower.TowerData.entryXOf (k + 1)`; after it the angle is a reference solution plus a flat
excursion of length `c.D`. The angle is smooth, the kinematic propagators are continuous and
invertible, and steering, realised fields, `NodeKinematics` and the velocity law `K` hold up to
`t_{k+1}`. -/
structure IsStageRun (pde : PDEIface g κc Pr) (K : KOp) (T' : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext : ℝ) : Prop where
  /-- `T` and `T'` agree through stage `k`. -/
  agrees : T.AgreesUpTo T' k
  /-- The manoeuvre of layer `k + 1` starts strictly between `t_k` and `t_{k+1}`. -/
  tD_gt : T.pl.t k < T'.pl.manStart (k + 1) ∧ T'.pl.manStart (k + 1) < T'.pl.t (k + 1)
  /-- The exponent of layer `k + 1` is `βnext`. -/
  beta : (T'.pl.P (k + 1)).β = βnext
  /-- The selected excursion length `Dsel k` is `c.D`. -/
  dsel : T'.pl.Dsel k = c.D
  /-- Layer `k + 1` has the scheduled steering factor `steerSched (k + 1)` of `T` and the tilt
  number `aPrevNext`. -/
  sched : (T'.pl.P (k + 1)).steer = T.pl.steerSched (k + 1) ∧ (T'.pl.P (k + 1)).aPrev = aPrevNext
  /-- The tilt number `aPrevNext` is `frakAman k` of `T'`. -/
  aman : aPrevNext = T'.pl.frakAman k
  /-- The log-gain of layer `k + 1` is `Λnext`. -/
  lam : (T'.pl.P (k + 1)).Λ = Λnext
  /-- Before the manoeuvre, on `[t_k, manStart (k + 1)]`, the angle `ψ` has the derivative
  `-StrueR k` within that interval. -/
  window_law : ∀ t' ∈ Icc (T.pl.t k) (T'.pl.manStart (k + 1)),
    HasDerivWithinAt T'.pl.ψ (-(T'.StrueR k t')) (Icc (T.pl.t k) (T'.pl.manStart (k + 1))) t'
  /-- At `t_k` the slope of the child is `childC k = -X ψ₀`, with `X = entryXOf (k + 1)` and
  `ψ₀ = psi0 (k + 1)`. -/
  slope_in : T'.pl.childC k (T.pl.t k) = -(Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1))
  /-- If `1 ≤ k`, the slope of the child is below `X ψ₀` on `[t_k, manStart (k + 1))`. -/
  slope_first : 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T'.pl.manStart (k + 1)),
    T'.pl.childC k t' < Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)
  /-- At the start of the manoeuvre the slope of the child is `X ψ₀`. -/
  slope_out : T'.pl.childC k (T'.pl.manStart (k + 1)) =
    Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)
  /-- Some solution `ψref` of `ψ' = -StrueR k` on `[manStart (k + 1), t_{k+1}]` equals `ψ` at the
  manoeuvre start, and in the slow time of layer `k` the difference `ψ - ψref` with the slope of
  the child is an excursion of the flat scheme for `ψ₀` of length `c.D` up to `slow k t_{k+1}`. -/
  manoeuvre : ∃ ψref : ℝ → ℝ, ψref (T'.pl.manStart (k + 1)) = T'.pl.ψ (T'.pl.manStart (k + 1)) ∧
    (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) (T'.pl.t (k + 1)),
      HasDerivWithinAt ψref (-(T'.StrueR k t'))
        (Icc (T'.pl.manStart (k + 1)) (T'.pl.t (k + 1))) t') ∧
    Tower.flatScheme.IsExcursion (T'.pl.psi0 (k + 1)) c.D
      (fun s ↦ T'.pl.ψ (T'.pl.ofSlow k s) - ψref (T'.pl.ofSlow k s))
      (fun s ↦ T'.pl.childC k (T'.pl.ofSlow k s)) (T'.pl.slow k (T'.pl.t (k + 1)))
  /-- The angle `ψ` is `C^∞` on `[0, t_{k+1}]`. -/
  smooth : ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 (T'.pl.t (k + 1)))
  /-- The angle `ψ` is differentiable at `t_k` and at `t_{k+1}`, and `ψ'(t_k) = -StrueR k t_k`. -/
  smooth_ends : DifferentiableAt ℝ T'.pl.ψ (T.pl.t k) ∧
    DifferentiableAt ℝ T'.pl.ψ (T'.pl.t (k + 1)) ∧
    deriv T'.pl.ψ (T.pl.t k) = -(T'.StrueR k (T.pl.t k))
  /-- For `1 ≤ m ≤ k + 1`, the propagators `Phi m` and `Rhat m` are continuous on
  `[tIn m, t_{k+1}]²`, and for `s, t'` in `[tIn m, t_{k+1}]` each of them is a unit at
  `(s, tIn m)` and satisfies `P t' s = P t' (tIn m) ∘ (P s (tIn m))⁻¹`. -/
  kin_cont : ∀ m, 1 ≤ m → m ≤ k + 1 →
    ContinuousOn (fun p : ℝ × ℝ ↦ T'.pl.Phi m p.1 p.2)
      (Icc (T'.pl.tIn m) (T'.pl.t (k + 1)) ×ˢ Icc (T'.pl.tIn m) (T'.pl.t (k + 1))) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ T'.pl.Rhat m p.1 p.2)
      (Icc (T'.pl.tIn m) (T'.pl.t (k + 1)) ×ˢ Icc (T'.pl.tIn m) (T'.pl.t (k + 1))) ∧
    (∀ s ∈ Icc (T'.pl.tIn m) (T'.pl.t (k + 1)), ∀ t' ∈ Icc (T'.pl.tIn m) (T'.pl.t (k + 1)),
      IsUnit (T'.pl.Phi m s (T'.pl.tIn m)) ∧
      T'.pl.Phi m t' s = (T'.pl.Phi m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Phi m s (T'.pl.tIn m))) ∧
      IsUnit (T'.pl.Rhat m s (T'.pl.tIn m)) ∧
      T'.pl.Rhat m t' s = (T'.pl.Rhat m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Rhat m s (T'.pl.tIn m))))
  /-- The steering condition `pde.steering` holds on `T'` up to `t_{k+1}`. -/
  steering : pde.steering T' (T'.pl.t (k + 1))
  /-- For `1 ≤ m ≤ k + 1`, the predicate `pde.realised` holds for layer `m` of `T'` at
  `t_{k+1}`. -/
  kin_realised : ∀ m, 1 ≤ m → m ≤ k + 1 → pde.realised T' m (T'.pl.t (k + 1))
  /-- The node kinematics `NodeKinematics k` of `T'` hold up to `t_{k+1}`. -/
  nodeKin : T'.NodeKinematics k (T'.pl.t (k + 1))
  /-- The velocity law `K` gives the layer velocities `m ≤ k + 1` and the steering velocity of
  `T'` on `[0, t_{k+1}]`. -/
  usesK : T'.UsesKOn K k (T'.pl.t (k + 1))

/-- `T'` continues `T` by a partial stage `k + 1` up to time `t₁`: the same conditions as
`IsStageRun` cut at `t₁`, with the excursion present only once the manoeuvre has started before
`t₁`, and with the landing condition only once `t_{k+1} < t₁`. -/
@[expose] def IsPartialRun (pde : PDEIface g κc Pr) (K : KOp) (T' : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext t₁ : ℝ) : Prop :=
  T.AgreesUpTo T' k ∧ (T'.pl.P (k + 1)).β = βnext ∧
  (T'.pl.P (k + 1)).steer = T.pl.steerSched (k + 1) ∧ T.pl.t k ≤ t₁ ∧
    T.pl.t k < T'.pl.manStart (k + 1) ∧
  (T'.pl.t (k + 1) < t₁ → Tower.TowerData.landingFn Tower.flatScheme k (fun _ ↦ T'.pl) c.D = 0) ∧
  (T'.pl.P (k + 1)).Λ = Λnext ∧ (T'.pl.P (k + 1)).aPrev = aPrevNext ∧
  T'.pl.childC k (T.pl.t k) = -(Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) ∧
  (1 ≤ k → ∀ t' ∈ Icc (T.pl.t k) t₁, t' < T'.pl.manStart (k + 1) →
    T'.pl.childC k t' < Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) ∧
  (T'.pl.manStart (k + 1) ≤ t₁ →
    T'.pl.childC k (T'.pl.manStart (k + 1)) =
      Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) ∧
  (∀ t' ∈ Icc (T.pl.t k) (min t₁ (T'.pl.manStart (k + 1))),
    HasDerivWithinAt T'.pl.ψ (-(T'.StrueR k t'))
      (Icc (T.pl.t k) (min t₁ (T'.pl.manStart (k + 1)))) t') ∧
  ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 t₁) ∧
  (DifferentiableAt ℝ T'.pl.ψ (T.pl.t k) ∧ DifferentiableAt ℝ T'.pl.ψ t₁ ∧
    deriv T'.pl.ψ (T.pl.t k) = -(T'.StrueR k (T.pl.t k))) ∧
  (∀ m, 1 ≤ m → m ≤ k + 1 →
    ContinuousOn (fun p : ℝ × ℝ ↦ T'.pl.Phi m p.1 p.2)
      (Icc (T'.pl.tIn m) t₁ ×ˢ Icc (T'.pl.tIn m) t₁) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ T'.pl.Rhat m p.1 p.2)
      (Icc (T'.pl.tIn m) t₁ ×ˢ Icc (T'.pl.tIn m) t₁) ∧
    (∀ s ∈ Icc (T'.pl.tIn m) t₁, ∀ t' ∈ Icc (T'.pl.tIn m) t₁,
      IsUnit (T'.pl.Phi m s (T'.pl.tIn m)) ∧
      T'.pl.Phi m t' s = (T'.pl.Phi m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Phi m s (T'.pl.tIn m))) ∧
      IsUnit (T'.pl.Rhat m s (T'.pl.tIn m)) ∧
      T'.pl.Rhat m t' s = (T'.pl.Rhat m t' (T'.pl.tIn m)).comp
        (Ring.inverse (T'.pl.Rhat m s (T'.pl.tIn m))))) ∧
  (T'.pl.manStart (k + 1) ≤ t₁ →
    ∃ ψref pe C : ℝ → ℝ, ∃ SD : ℝ, ψref (T'.pl.manStart (k + 1)) =
      T'.pl.ψ (T'.pl.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁,
        HasDerivWithinAt ψref (-(T'.StrueR k t')) (Icc (T'.pl.manStart (k + 1)) t₁) t') ∧
      Tower.flatScheme.IsExcursion (T'.pl.psi0 (k + 1)) c.D pe C SD ∧
      (∀ t' ∈ Icc (T'.pl.manStart (k + 1)) t₁, C (T'.pl.slow k t') = T'.pl.childC k t' ∧
        T'.pl.ψ t' = ψref t' + pe (T'.pl.slow k t'))) ∧
  pde.steering T' t₁ ∧ (∀ m, 1 ≤ m → m ≤ k + 1 → pde.realised T' m t₁) ∧ T'.NodeKinematics k t₁ ∧
    T'.UsesKOn K k t₁

/-- In the base stage the ring strain is the planar strain `Strue 0`. -/
@[simp] theorem StrueR_zero (t : ℝ) : T.StrueR 0 t = T.pl.Strue 0 t := by simp [StrueR]

/-- Smoothness of a run through stage `k + 1` up to time `t₁`: the layer fields, the steering fields
and the background swirl are `C^∞`, the centre and the nodes are `C^∞` and stay within `R₀/2` of the
middle of the core, the wave vectors are continuous, insertion times are nonnegative and ordered,
the vorticities are admissible sources for the axisymmetric velocity law, and the phases are
`C²`. -/
structure RunRegular (k : ℕ) (t₁ : ℝ) : Prop where
  /-- For `m ≤ k + 1`, the velocity `uL m` of layer `m` is `C^∞` in `(t, x)` for `t ∈ [tIn m, t₁]`
  and `x` in the half-plane `halfPlaneN g (xc t)`. -/
  uL : ∀ m, m ≤ k + 1 →
    ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T.pl.uL m p.1 p.2)
      {z : ℝ × R2 | z.1 ∈ Icc (T.pl.tIn m) t₁ ∧ z.2 ∈ Layer.halfPlaneN g (T.xc z.1)}
  /-- For `m ≤ k + 1`, the vorticity `omL m` of layer `m` is `C^∞` on `[tIn m, t₁] × R2`. -/
  omL : ∀ m, m ≤ k + 1 → ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T.pl.omL m p.1 p.2)
    (Icc (T.pl.tIn m) t₁ ×ˢ univ)
  /-- For `m ≤ k + 1`, the field `θL m` of layer `m` is `C^∞` on `[tIn m, t₁] × R2`. -/
  thL : ∀ m, m ≤ k + 1 → ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T.pl.θL m p.1 p.2)
    (Icc (T.pl.tIn m) t₁ ×ˢ univ)
  /-- The steering velocity `vSt` is `C^∞` in `(t, x)` for `t ∈ [0, t₁]` and `x` in the half-plane
  `halfPlaneN g 0`. -/
  vSt : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T.vSt p.1 p.2)
    {z : ℝ × R2 | z.1 ∈ Icc 0 t₁ ∧ z.2 ∈ Layer.halfPlaneN g 0}
  /-- The steering vorticity `omSt` is `C^∞` on `[0, t₁] × R2`. -/
  omSt : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ T.omSt p.1 p.2) (Icc 0 t₁ ×ˢ univ)
  /-- The background swirl `GamBar` is `C^∞`. -/
  gamBar : ContDiff ℝ ∞ T.GamBar
  /-- The centre `xc` is `C^∞` on `[0, t₁]`. -/
  site : ContDiffOn ℝ ∞ T.xc (Icc 0 t₁)
  /-- On `[0, t₁]`, the centre satisfies `‖xc u‖ ≤ R₀ / 2`. -/
  siteOK : ∀ u ∈ Icc 0 t₁, ‖T.xc u‖ ≤ g.R₀ / 2
  /-- For `m ≤ k + 1`, the node `node m` is `C^∞` on `[tIn m, t₁]`. -/
  nodes : ∀ m, m ≤ k + 1 → ContDiffOn ℝ ∞ (T.node m) (Icc (T.pl.tIn m) t₁)
  /-- For `m ≤ k + 1` and `u ∈ [tIn m, t₁]`, the node satisfies `‖node m u‖ ≤ R₀ / 2`. -/
  nodesOK : ∀ m, m ≤ k + 1 → ∀ u ∈ Icc (T.pl.tIn m) t₁, ‖T.node m u‖ ≤ g.R₀ / 2
  /-- For `1 ≤ m ≤ k + 1`, the wave vector `xi m` is continuous on `[tIn m, t₁]`. -/
  xi : ∀ m, 1 ≤ m → m ≤ k + 1 → ContinuousOn (T.pl.xi m) (Icc (T.pl.tIn m) t₁)
  /-- The insertion times `tIn i` with `i ≤ k + 1` are nonnegative. -/
  tIn_nonneg : ∀ i, i ≤ k + 1 → 0 ≤ T.pl.tIn i
  /-- The insertion times are monotone: `tIn i ≤ tIn j` for `i ≤ j ≤ k + 1`. -/
  tIn_mono : ∀ i j, i ≤ j → j ≤ k + 1 → T.pl.tIn i ≤ T.pl.tIn j
  /-- The stage times satisfy `t k < t (k + 1)`. -/
  t_next : T.pl.t k < T.pl.t (k + 1)
  /-- For `m ≤ k + 1` and `t ∈ [tIn m, t₁]`, the vorticity of layer `m` placed at the centre,
  `y ↦ omL m t (y - xc t)`, satisfies `Ring3D.AdmSrc g.r₀`. -/
  adm : ∀ m, m ≤ k + 1 → ∀ t ∈ Icc (T.pl.tIn m) t₁,
    Ring3D.AdmSrc g.r₀ (fun y ↦ T.pl.omL m t (y - T.xc t))
  /-- For `t ∈ [0, t₁]`, the steering vorticity `omSt t` satisfies `Ring3D.AdmSrc g.r₀`. -/
  admSt : ∀ t ∈ Icc 0 t₁, Ring3D.AdmSrc g.r₀ (T.omSt t)
  /-- For `1 ≤ m ≤ k + 1`, the phase `X m` is `C²` in `(t, x)` for `t ∈ [tIn m, t₁]`. -/
  X2 : ∀ m, 1 ≤ m → m ≤ k + 1 → ContDiffOn ℝ 2 (fun z : ℝ × R2 ↦ T.pl.X m z.1 z.2)
    {z : ℝ × R2 | z.1 ∈ Icc (T.pl.tIn m) t₁}

/-- Run regularity up to `t₁` restricts to earlier times. -/
theorem RunRegular.mono {Tr : TowerData g κc Pr} {kk : ℕ} {t₁ s : ℝ} (hreg : Tr.RunRegular kk t₁)
    (hs : s ≤ t₁) : Tr.RunRegular kk s := by
  have hI : ∀ a : ℝ, Icc a s ⊆ Icc a t₁ := fun a ↦ Icc_subset_Icc_right hs
  exact
    { uL := fun m hm ↦ (hreg.uL m hm).mono fun z hz ↦ ⟨hI _ hz.1, hz.2⟩
      omL := fun m hm ↦ (hreg.omL m hm).mono (Set.prod_mono (hI _) le_rfl)
      thL := fun m hm ↦ (hreg.thL m hm).mono (Set.prod_mono (hI _) le_rfl)
      vSt := hreg.vSt.mono fun z hz ↦ ⟨hI _ hz.1, hz.2⟩
      omSt := hreg.omSt.mono (Set.prod_mono (hI _) le_rfl)
      gamBar := hreg.gamBar
      site := hreg.site.mono (hI _)
      siteOK := fun u hu ↦ hreg.siteOK u (hI _ hu)
      nodes := fun m hm ↦ (hreg.nodes m hm).mono (hI _)
      nodesOK := fun m hm u hu ↦ hreg.nodesOK m hm u (hI _ hu)
      xi := fun m h1 hm ↦ (hreg.xi m h1 hm).mono (hI _)
      tIn_nonneg := hreg.tIn_nonneg
      tIn_mono := hreg.tIn_mono
      t_next := hreg.t_next
      adm := fun m hm t ht ↦ hreg.adm m hm t (hI _ ht)
      admSt := fun t ht ↦ hreg.admSt t (hI _ ht)
      X2 := fun m h1 hm ↦ (hreg.X2 m h1 hm).mono fun z hz ↦ hI _ hz }

/-- The last stage `k` of `T` is a stage run of `T` itself from stage `k - 1`, has the landing facts
with seed factor 31 and the landing condition, and extends a little past `t_k` as a regular partial
run with the steering law `ψ' = -StrueR` still in force. -/
@[expose] def SelfRun (pde : PDEIface g κc Pr) (K : KOp) (k : ℕ) : Prop :=
  ∃ c : Tower.ControlMember Tower.flatScheme,
    T.IsStageRun pde K T (k - 1) c (T.pl.P k).β (T.pl.P k).Λ (T.pl.P k).aPrev ∧
    Real.exp (T.pl.P k).Λ ≤ T.pl.growth k (T.pl.t k) ∧
    T.pl.growth k (T.pl.t k) * (T.pl.P k).thetaSeed ≤ 31 * (T.pl.P k).thetaPark ∧
    Tower.TowerData.landingFn Tower.flatScheme (k - 1) (fun _ ↦ T.pl) c.D = 0 ∧
    ∃ ε > 0, T.IsPartialRun pde K T (k - 1) c (T.pl.P k).β (T.pl.P k).Λ (T.pl.P k).aPrev
      (T.pl.t k + ε) ∧
      T.RunRegular (k - 1) (T.pl.t k + ε) ∧
      ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t k + ε)) ∧
      ∀ t' ∈ Icc (T.pl.t k) (T.pl.t k + ε),
        HasDerivWithinAt T.pl.ψ (-(T.StrueR k t')) (Icc (T.pl.t k) (T.pl.t k + ε)) t'

end TowerData

/-- Landing facts of layer `m`: its build window has length at least `N_{m-1}⁻¹`, the kinematic
propagator stays below `e³` early on, and after some time `tv` the growth increases while the drive
is positive, the drive vanishes at landing `t_m`, and `e^Λ ≤ growth(t_m)` with
`growth(t_m) θ_seed ≤ 31 θ_park`. -/
@[expose] def TowerData.LandedR {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)
    (m : ℕ) : Prop :=
  T.pl.tIn m + (T.pl.N (m - 1))⁻¹ ≤ T.pl.t m ∧
  ∃ tv : ℝ, T.pl.tIn m < tv ∧ tv < T.pl.t m ∧
    (∀ t' ∈ Icc (T.pl.tIn m) (T.pl.tIn m + (T.pl.N (m - 1))⁻¹),
      ‖T.pl.Rhat m t' (T.pl.tIn m)‖ ≤ Real.exp 3) ∧
    MonotoneOn (T.pl.growth m) (Icc tv (T.pl.t m)) ∧
    (∀ t' ∈ Ico tv (T.pl.t m), 0 < T.pl.whatD m t') ∧
    T.pl.whatD m (T.pl.t m) = 0 ∧ Real.exp (T.pl.P m).Λ ≤ T.pl.growth m (T.pl.t m) ∧
    T.pl.growth m (T.pl.t m) * (T.pl.P m).thetaSeed ≤ 31 * (T.pl.P m).thetaPark

/-- The landing facts of a layer `m ≤ k` are the same for two towers that agree through stage
`k`. -/
theorem TowerData.LandedR_transport {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T T' : TowerData g κc Pr) (k : ℕ)
    (h : T.AgreesUpTo T' k) (hmono : ∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) (m : ℕ) (hm : m ≤ k) :
    T.LandedR m ↔ T'.LandedR m := by
  have hA := h.pl
  have ht : T'.pl.t m = T.pl.t m := (hA.times m hm).1
  have htIn : T'.pl.tIn m = T.pl.tIn m := by
    unfold Tower.TowerData.tIn; exact (hA.times (m - 1) (by omega)).1
  have hP : T'.pl.P m = T.pl.P m := (hA.params m hm).1
  have hN : T'.pl.N (m - 1) = T.pl.N (m - 1) := by
    unfold Tower.TowerData.N
    rw [(hA.params (m - 1) (by omega)).1, hA.base]
  have htm : T.pl.t m ≤ T.pl.t k := hmono m hm
  have htInle : T.pl.tIn m ≤ T.pl.t k := hmono (m - 1) (by omega)
  have hR : ∀ t', t' ≤ T.pl.t k → T'.pl.Rhat m t' (T.pl.tIn m) = T.pl.Rhat m t' (T.pl.tIn m) :=
    fun t' ht' ↦ (hA.kin m hm _ htInle t' ht').2
  have hg : ∀ t', t' ≤ T.pl.t k → T'.pl.growth m t' = T.pl.growth m t' ∧
      T'.pl.whatD m t' = T.pl.whatD m t' := by
    intro t' ht'
    unfold Tower.TowerData.growth Tower.TowerData.whatD
    rw [htIn, hR t' ht']
    exact ⟨rfl, rfl⟩
  unfold TowerData.LandedR
  rw [ht, htIn, hN, hP]
  constructor
  · rintro ⟨hre, tv, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨hre, tv, h1, h2, fun t' ht' ↦ ?_, ?_, fun t' ht' ↦ ?_, ?_, ?_, ?_⟩
    · rw [hR t' (ht'.2.trans (hre.trans htm))]; exact h3 t' ht'
    · exact h4.congr fun t' ht' ↦ ((hg t' (ht'.2.trans htm)).1).symm
    · rw [(hg t' (ht'.2.le.trans htm)).2]; exact h5 t' ht'
    · rw [(hg _ htm).2]; exact h6
    · rw [(hg _ htm).1]; exact h7
    · rw [(hg _ htm).1]; exact h8
  · rintro ⟨hre, tv, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨hre, tv, h1, h2, fun t' ht' ↦ ?_, ?_, fun t' ht' ↦ ?_, ?_, ?_, ?_⟩
    · rw [← hR t' (ht'.2.trans (hre.trans htm))]; exact h3 t' ht'
    · exact h4.congr fun t' ht' ↦ (hg t' (ht'.2.trans htm)).1
    · rw [← (hg t' (ht'.2.le.trans htm)).2]; exact h5 t' ht'
    · rw [← (hg _ htm).2]; exact h6
    · rw [← (hg _ htm).1]; exact h7
    · rw [← (hg _ htm).1]; exact h8

/-- Node bounds for layer `m` on `[s, t']`, from insertion to landing and beyond. The node stays
within `N_m^(-2+2β) P_m` of the centre, and once the layer has landed its phase offset
`|⟪ξ_m, x_m - x_c⟫|` is at most `N_m^(-1+β) P_m` and its velocity at the node is at most
`σ N_m^(-2+3β/2) P_m`, with `σ N_m^(-2+β) P_m` and `σ N_m^(-2+β/2) P_m` across the crests. -/
structure TowerData.LnodeGrow {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)
    (Cx : ℝ → ℝ) (m : ℕ) (s t' : ℝ) : Prop where
  /-- If layer `m` has landed (`LandedR m`) and `t_m ≤ t'`, its velocity at its node is at most
  `σ N_m^(-2+3β/2) P_m` on `[s, t']`. -/
  vel : T.LandedR m → T.pl.t m ≤ t' → ∀ u ∈ Icc s t',
    ‖T.vNode m u‖ ≤ T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 / 2 * T.betaL m) * T.gaugeL Cx m
  /-- If layer `m` has landed and `t_m ≤ t'`, the component of its node velocity across the
  crests is at most `σ N_m^(-2+β) P_m` on `[s, t']`. -/
  vel_normal : T.LandedR m → T.pl.t m ≤ t' → ∀ u ∈ Icc s t',
    |inner ℝ (T.xiHat m u) (T.vNode m u)| ≤
        T.pl.sigmaFlat m * T.pl.N m ^ (-2 + T.betaL m) * T.gaugeL Cx m
  /-- If layer `m` has landed and `t_m ≤ t'`, the component of its node velocity across the
  crests is at most `σ N_m^(-2+β/2) P_m` on `[s, t']`. -/
  vel_normal_fine : T.LandedR m → T.pl.t m ≤ t' → ∀ u ∈ Icc s t',
    |inner ℝ (T.xiHat m u) (T.vNode m u)| ≤
        T.pl.sigmaFlat m * T.pl.N m ^ (-2 + T.betaL m / 2) * T.gaugeL Cx m
  /-- Throughout `[s, t']`, `‖x_m - x_c‖ ≤ N_m^(-2+2β) P_m`. -/
  dist : ∀ u ∈ Icc s t', ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cx m
  /-- If `t_m ≤ t'`, the phase offset `|⟪ξ_m, x_m - x_c⟫|` is at most `N_m^(-1+β) P_m` on
  `[s, t']`. -/
  phase : T.pl.t m ≤ t' → ∀ u ∈ Icc s t', |inner ℝ (T.pl.xi m u) (T.nodeRel m u)| ≤
        T.pl.N m ^ (-1 + T.betaL m) * T.gaugeL Cx m

/-- Jet bounds for the base background on `[s, t']`: the derivatives up to order `M₁` of the
steering vorticity, the background swirl and the relative steering velocity at the centre are at
most `P₁`. -/
@[expose]
def TowerData.LjetsBase {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr) (Cx : ℝ → ℝ)
    (s t' : ℝ) : Prop :=
  ∀ u ∈ Icc s t', ∀ j ≤ (T.pl.P 1).M,
    ‖iteratedFDeriv ℝ j (T.Wlt 0 u) 0‖ ≤ T.gaugeL Cx 1 ∧ ‖iteratedFDeriv ℝ j (T.GamFlat 0 u) 0‖ ≤
      T.gaugeL Cx 1 ∧
      ∀ i : Fin 2, ‖iteratedFDeriv ℝ j (fun x ↦ T.Vtil 0 u x i) 0‖ ≤ T.gaugeL Cx 1

/-- Conjugation factor of layer `i`: the distance of its node to the axis divided by that distance
at the insertion time, `r(x_i(u)) / r(x_i(t_in))`. -/
@[expose] def TowerData.conjFactor {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)
    (i : ℕ) (u : ℝ) : ℝ :=
  g.rad (T.node i u) / g.rad (T.node i (T.pl.tIn i))

/-- Ring site jet bounds for layer `i'` at time `t'`. At the centre the temperature gradient of the
layer is `Θ ξ` up to `eps i' · A_grad`, the conjugation factor lies in `[e^(-10⁻⁷), e^(10⁻⁷)]`, and
the velocity gradient is the shear `conjFactor · Ω ξ̂^⊥⟨ξ̂, ·⟩` up to `eps i' · σ`. No vanishing at
the centre is asked. -/
structure SiteJetBoundsRing {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)
    (eps : ℕ → ℝ) (i' : ℕ)
    (t' : ℝ) : Prop where
  /-- The profile `θL i' t'` of the layer is differentiable at the centre. -/
  diffθ : DifferentiableAt ℝ (T.pl.θL i' t') 0
  /-- The velocity `uL i' t'` of the layer is differentiable at the centre. -/
  diffu : DifferentiableAt ℝ (T.pl.uL i' t') 0
  /-- The swirl gradient at the centre is `Θ ξ` up to `eps · A_grad`. -/
  theta : ‖((pd 0 (T.pl.θL i' t') 0) • e 0 + (pd 1 (T.pl.θL i' t') 0) • e 1) -
    T.pl.Theta i' t' • T.pl.xi i' t'‖ ≤
    eps i' * T.pl.Agrad i' t'
  /-- The conjugation factor is within `e^(±10⁻⁷)` of 1. -/
  conj : Real.exp (-1e-7) ≤ T.conjFactor i' t' ∧ T.conjFactor i' t' ≤ Real.exp 1e-7
  /-- The velocity gradient at the centre is the scaled shear along the crests up to `eps · σ`. -/
  vel : ‖fderiv ℝ (T.pl.uL i' t') 0 -
      (T.conjFactor i' t' * T.pl.Omega i' t') •
        ContinuousLinearMap.smulRight (innerSL ℝ (‖T.pl.xi i' t'‖⁻¹ • T.pl.xi i' t'))
          (perp (‖T.pl.xi i' t'‖⁻¹ • T.pl.xi i' t'))‖ ≤ eps i' * T.pl.sigmaFlat i'

/-- The node kinematics up to `τ` imply the node kinematics up to any `τ' ≥ 0` between the insertion
of layer `k + 1` and `τ`. -/
theorem nodeKinematics_restrict {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)
    (k : ℕ) (τ τ' : ℝ)
    (h : T.NodeKinematics k τ) (hτ' : τ' ∈ Icc (T.pl.tIn (k + 1)) τ) (h0 : 0 ≤ τ') :
      T.NodeKinematics k τ' := by
  have hττ : τ' ≤ τ := hτ'.2
  have hsub0 : Icc 0 τ' ⊆ Icc 0 τ := Icc_subset_Icc le_rfl hττ
  have hsubj : ∀ j, Icc (T.pl.tIn j) τ' ⊆ Icc (T.pl.tIn j) τ := fun j ↦ Icc_subset_Icc le_rfl hττ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t' ht'
    exact (h.centre t' (hsub0 ht')).mono hsub0
  · intro j hj t' ht' ht0
    exact (h.nodes j hj t' (hsubj j ht') ht0).mono (hsubj j)
  · intro j hj1 hj ht
    exact h.insert j hj1 hj (ht.trans hττ)
  · exact h.centre_cont.mono hsub0
  · intro j hj
    exact (h.nodes_cont j hj).mono (hsubj j)
  · intro j hj
    exact (h.nodes_C1 j hj).mono (hsubj j)
  · rcases eq_or_lt_of_le hττ with hEq | hlt
    · rw [hEq]; exact h.centre_at
    · have hmem : Icc 0 τ ∈ nhdsWithin τ' (Ici 0) := by
        rw [← Set.Ici_inter_Iic]
        exact inter_mem_nhdsWithin _ (Iic_mem_nhds hlt)
      exact (h.centre τ' ⟨h0, hττ⟩).mono_of_mem_nhdsWithin hmem
  · intro j hj htIn
    rcases eq_or_lt_of_le hττ with hEq | hlt
    · rw [hEq] at htIn ⊢; exact h.nodes_at j hj htIn
    · have hmem : Icc (T.pl.tIn j) τ ∈ nhdsWithin τ' (Ici 0) :=
        mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds htIn hlt)
      exact (h.nodes j hj τ' ⟨htIn.le, hττ⟩ h0).mono_of_mem_nhdsWithin hmem

/-- The affine phase `y ↦ ⟪ξ, y - p⟫ + c` has derivative `innerSL ξ`, a step of the base jet
bounds. -/
private theorem base_siteJets_ring_affine_aux (ξ p : R2) (c : ℝ) (y : R2) :
    HasFDerivAt (fun y : R2 ↦ inner ℝ ξ (y - p) + c) (innerSL ℝ ξ) y := by
  have := ((innerSL ℝ ξ).hasFDerivAt (x := y - p)).comp y ((hasFDerivAt_id y).sub_const p)
  simp only [ContinuousLinearMap.comp_id] at this
  exact this.add_const c

/-- Derivative at `p` of the base wave `A sin(N(⟪ξ, y - p⟫ + c))`: `A N cos(N c) ⟪ξ, ·⟫`. -/
private theorem base_siteJets_ring_sin_aux (A N : ℝ) (ξ p : R2) (c : ℝ) :
    HasFDerivAt (fun y : R2 ↦ A * Real.sin (N * (inner ℝ ξ (y - p) + c)))
      ((A * N * Real.cos (N * c)) • innerSL ℝ ξ) p := by
  have hX := base_siteJets_ring_affine_aux ξ p c p
  have h := ((Real.hasDerivAt_sin (N * (inner ℝ ξ (p - p) + c))).comp_hasFDerivAt p
    ((hX.const_mul N))).const_mul A
  simp only [sub_self, inner_zero_right, zero_add] at h
  refine h.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Derivative of `B cos(N(⟪ξ, y - p⟫ + c))`, used for the base stream function. -/
private theorem base_siteJets_ring_cos_aux (B N : ℝ) (ξ p : R2) (c : ℝ) (y : R2) :
    HasFDerivAt (fun y : R2 ↦ B * Real.cos (N * (inner ℝ ξ (y - p) + c)))
      ((-(B * N * Real.sin (N * (inner ℝ ξ (y - p) + c)))) • innerSL ℝ ξ) y := by
  have hX := base_siteJets_ring_affine_aux ξ p c y
  have h := ((Real.hasDerivAt_cos (N * (inner ℝ ξ (y - p) + c))).comp_hasFDerivAt y
    ((hX.const_mul N))).const_mul B
  refine h.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Rotated gradient of `B cos(N(⟪ξ, y - p⟫ + c))`: `-B N sin(N(⟪ξ, y - p⟫ + c)) ξ^⊥`. -/
private theorem base_siteJets_ring_perpGrad_aux (B N : ℝ) (ξ p : R2) (c : ℝ) :
    perpGrad (fun y : R2 ↦ B * Real.cos (N * (inner ℝ ξ (y - p) + c))) =
      fun y ↦ (-(B * N * Real.sin (N * (inner ℝ ξ (y - p) + c)))) • perp ξ := by
  funext y
  have h := base_siteJets_ring_cos_aux B N ξ p c y
  have hpd : ∀ i : Fin 2, pd i (fun y : R2 ↦ B * Real.cos (N * (inner ℝ ξ (y - p) + c))) y =
      (-(B * N * Real.sin (N * (inner ℝ ξ (y - p) + c)))) * ξ i := by
    intro i
    unfold pd
    rw [h.fderiv]
    simp [e, EuclideanSpace.inner_single_right]
  unfold perpGrad
  rw [hpd 0, hpd 1]
  unfold perp
  rw [smul_add, smul_smul, smul_smul]
  congr 1
  ring_nf

/-- Derivative at `p` of the rotated gradient of the base stream function: the shear
`-B N² cos(N c) ξ^⊥⟨ξ, ·⟩`. -/
private theorem base_siteJets_ring_perpGrad_deriv_aux (B N : ℝ) (ξ p : R2) (c : ℝ) :
    HasFDerivAt (perpGrad (fun y : R2 ↦ B * Real.cos (N * (inner ℝ ξ (y - p) + c))))
      ((-(B * N ^ 2 * Real.cos (N * c))) • (innerSL ℝ ξ).smulRight (perp ξ)) p := by
  rw [base_siteJets_ring_perpGrad_aux]
  have hs : HasFDerivAt (fun y : R2 ↦ -(B * N * Real.sin (N * (inner ℝ ξ (y - p) + c))))
      (-((B * N * N * Real.cos (N * c)) • innerSL ℝ ξ)) p :=
    (base_siteJets_ring_sin_aux (B * N) N ξ p c).neg
  refine (hs.smul_const (perp ξ)).congr_fderiv ?_
  ext v i
  simp
  ring

/-- The radial coordinate projection has norm at most 1. -/
theorem base_siteJets_ring_proj_norm_aux : ‖EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact PiLp.norm_apply_le x 1

/-- Derivative of `1/r` on the half-plane: `-r(p)⁻² proj 1`. -/
private theorem base_siteJets_ring_rinv_aux (r₀ : ℝ) (p : R2) (hr : Ring3D.rr r₀ p ≠ 0) :
    HasFDerivAt (fun y : R2 ↦ (Ring3D.rr r₀ y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(Ring3D.rr r₀ p ^ 2)⁻¹)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) p := by
  have hlin : HasFDerivAt (fun y : R2 ↦ Ring3D.rr r₀ y)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p := by
    have : (fun y : R2 ↦ Ring3D.rr r₀ y) = fun y ↦
        r₀ + (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y := by
      rfl
    rw [this]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).const_add r₀
  exact (hasFDerivAt_inv hr).comp p hlin

/-- Derivative of the axisymmetric velocity `-r⁻¹ ∇^⊥Φ` of a stream function `Φ`, by the product
rule from the derivatives of `∇^⊥Φ` and `1/r`. -/
private theorem base_siteJets_ring_vel_aux (r₀ : ℝ) (Φ : R2 → ℝ) (G' : R2 →L[ℝ] R2) (p : R2)
    (hr : Ring3D.rr r₀ p ≠ 0) (hG : HasFDerivAt (perpGrad Φ) G' p) :
    HasFDerivAt (fun y ↦ Ring3D.streamVel r₀ Φ y)
      (-((Ring3D.rr r₀ p)⁻¹ • G' +
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(Ring3D.rr r₀ p ^ 2)⁻¹)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight (perpGrad Φ p))) p := by
  have h := ((base_siteJets_ring_rinv_aux r₀ p hr).smul hG).neg
  have hfun : (fun y ↦ Ring3D.streamVel r₀ Φ y) = fun y ↦ -((Ring3D.rr r₀ y)⁻¹ • perpGrad Φ y) := by
    funext y; simp [Ring3D.streamVel, neg_smul]
  rw [hfun]
  exact h

/-- Numerical step of the base jet bounds: a phase shift `|c| ≤ D` changes the swirl gradient
`|Θ₀| N₀` by at most `E |Θ₀| N₀` when `8(1 + N₀² + r₀⁻²) D ≤ E`. -/
private theorem base_siteJets_ring_num0_aux (Θ0 N0 D r0 cs E : ℝ) (hN0 : 0 < N0) (hD0 : 0 ≤ D)
    (hcs : |cs| ≤ D) (hE : 8 * (1 + N0 ^ 2 + r0⁻¹ ^ 2) * D ≤ E) :
    |Θ0| * N0 * |Real.cos (N0 * cs) - 1| ≤ E * (|Θ0| * N0) := by
  have hcos : |Real.cos (N0 * cs) - 1| ≤ N0 * D := by
    have h := Real.abs_cos_sub_cos_le (N0 * cs) 0
    rw [Real.cos_zero, sub_zero, abs_mul, abs_of_pos hN0] at h
    exact h.trans (mul_le_mul_of_nonneg_left hcs hN0.le)
  have hN0D : N0 * D ≤ E := by
    refine le_trans ?_ hE
    have : N0 ≤ 8 * (1 + N0 ^ 2 + r0⁻¹ ^ 2) := by nlinarith [sq_nonneg (N0 - 1), sq_nonneg r0⁻¹]
    exact mul_le_mul_of_nonneg_right this hD0
  calc |Θ0| * N0 * |Real.cos (N0 * cs) - 1| ≤ |Θ0| * N0 * (N0 * D) := by gcongr
    _ = (N0 * D) * (|Θ0| * N0) := by ring
    _ ≤ E * (|Θ0| * N0) := by gcongr

/-- Numerical step of the base jet bounds: the velocity gradient of the base layer at the shifted
centre differs from the conjugated shear `(r₀ + n₁)/r₀ · Ω` by at most `E σ`, for offsets of size
`D ≤ r₀/8`, `|Ω| ≤ 3.3 σ` and `N₀ r₀ ≥ 3·10⁴`. -/
private theorem base_siteJets_ring_num2_aux (Om D N0 r0 p1 n1 cs σ E : ℝ)
    (hr0 : 0 < r0) (hN0 : 1 ≤ N0)
    (hN0r0 : 3e4 ≤ N0 * r0) (hD0 : 0 ≤ D)
    (hcs : |cs| ≤ D) (hp1 : |p1| ≤ D) (hn1 : |n1| ≤ 3 * D) (hDr : D ≤ r0 / 8)
    (hOm : |Om| ≤ 3.3 * σ) (hσ : 0 ≤ σ)
    (hE : 8 * (1 + N0 ^ 2 + r0⁻¹ ^ 2) * D ≤ E) :
    |(r0 + p1)⁻¹ * (Om * r0 * Real.cos (N0 * cs)) - (r0 + n1) / r0 * Om| +
      ((r0 + p1) ^ 2)⁻¹ * (|Om| * r0 * |cs|) ≤ E * σ := by
  have hN0pos : 0 < N0 := by linarith
  have hrc_lo : 7 / 8 * r0 ≤ r0 + p1 := by linarith [neg_abs_le p1]
  have hrc_pos : 0 < r0 + p1 := by linarith
  have hrc_ne : r0 + p1 ≠ 0 := hrc_pos.ne'
  have hcos : |Real.cos (N0 * cs) - 1| ≤ N0 * D := by
    have h := Real.abs_cos_sub_cos_le (N0 * cs) 0
    rw [Real.cos_zero, sub_zero, abs_mul, abs_of_pos hN0pos] at h
    exact h.trans (mul_le_mul_of_nonneg_left hcs hN0pos.le)
  have e1 : (r0 + p1)⁻¹ * (Om * r0 * Real.cos (N0 * cs)) - (r0 + n1) / r0 * Om =
      Om * ((r0 + p1)⁻¹ * (r0 * (Real.cos (N0 * cs) - 1) - p1) - n1 / r0) := by grind
  have hinv : (r0 + p1)⁻¹ ≤ (8 / 7) / r0 := by
    rw [inv_le_comm₀ hrc_pos (by positivity)]
    calc ((8 : ℝ) / 7 / r0)⁻¹ = 7 / 8 * r0 := by field_simp
      _ ≤ r0 + p1 := hrc_lo
  have hnum : |r0 * (Real.cos (N0 * cs) - 1) - p1| ≤ r0 * (N0 * D) + D := by
    calc |r0 * (Real.cos (N0 * cs) - 1) - p1| ≤ |r0 * (Real.cos (N0 * cs) - 1)| +
          |p1| := abs_sub _ _
      _ = r0 * |Real.cos (N0 * cs) - 1| + |p1| := by rw [abs_mul, abs_of_pos hr0]
      _ ≤ r0 * (N0 * D) + D := add_le_add (mul_le_mul_of_nonneg_left hcos hr0.le) hp1
  have t1 : |(r0 + p1)⁻¹ * (Om * r0 * Real.cos (N0 * cs)) - (r0 + n1) / r0 * Om| ≤
      |Om| * ((8 / 7) * (N0 * D + D / r0) + 3 * D / r0) := by
    rw [e1, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_inv, abs_of_pos hrc_pos]
      calc (r0 + p1)⁻¹ * |r0 * (Real.cos (N0 * cs) - 1) - p1| ≤
            (8 / 7) / r0 * (r0 * (N0 * D) + D) :=
          mul_le_mul hinv hnum (abs_nonneg _) (by positivity)
        _ = (8 / 7) * (N0 * D + D / r0) := by field_simp
    · rw [abs_div, abs_of_pos hr0, div_le_div_iff_of_pos_right hr0]; exact hn1
  have hinv2 : ((r0 + p1) ^ 2)⁻¹ ≤ (64 / 49) / r0 ^ 2 := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    calc ((64 : ℝ) / 49 / r0 ^ 2)⁻¹ = (7 / 8 * r0) ^ 2 := by field_simp; ring
      _ ≤ (r0 + p1) ^ 2 := pow_le_pow_left₀ (by positivity) hrc_lo 2
  have t2 : ((r0 + p1) ^ 2)⁻¹ * (|Om| * r0 * |cs|) ≤ |Om| * ((64 / 49) * (D / r0)) := by
    calc ((r0 + p1) ^ 2)⁻¹ * (|Om| * r0 * |cs|) ≤ (64 / 49) / r0 ^ 2 * (|Om| * r0 * D) := by
          apply mul_le_mul hinv2 _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = |Om| * ((64 / 49) * (D / r0)) := by field_simp
  have hrinv : r0⁻¹ ≤ N0 / 3e4 := by
    rw [inv_le_iff_one_le_mul₀ hr0]
    have : (3e4 : ℝ) * 1 ≤ N0 * r0 := by linarith
    nlinarith
  have hcoefs : 3.3 * ((8 / 7) * N0 + (8 / 7 + 3 + 64 / 49) * r0⁻¹) ≤
      8 * (1 + N0 ^ 2 + r0⁻¹ ^ 2) := by
    nlinarith [hrinv, inv_nonneg.2 hr0.le, sq_nonneg r0⁻¹, hN0]
  calc |(r0 + p1)⁻¹ * (Om * r0 * Real.cos (N0 * cs)) - (r0 + n1) / r0 * Om| + ((r0 + p1) ^ 2)⁻¹ *
        (|Om| * r0 * |cs|)
      ≤ |Om| * ((8 / 7) * (N0 * D + D / r0) + 3 * D / r0) + |Om| * ((64 / 49) * (D / r0)) :=
        add_le_add t1 t2
    _ = |Om| * (D * ((8 / 7) * N0 + (8 / 7 + 3 + 64 / 49) * r0⁻¹)) := by field_simp; ring
    _ ≤ (3.3 * σ) * (D * ((8 / 7) * N0 + (8 / 7 + 3 + 64 / 49) * r0⁻¹)) :=
        mul_le_mul_of_nonneg_right hOm (by positivity)
    _ = σ * ((3.3 * ((8 / 7) * N0 + (8 / 7 + 3 + 64 / 49) * r0⁻¹)) * D) := by ring
    _ ≤ σ * (8 * (1 + N0 ^ 2 + r0⁻¹ ^ 2) * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoefs hD0) hσ
    _ ≤ σ * E := mul_le_mul_of_nonneg_left hE hσ
    _ = E * σ := mul_comm _ _

/-- The phase offset of the base layer is at most the distance travelled by the centre,
`|basePhaseOff s| ≤ dTot 0 s`. -/
theorem base_siteJets_ring_phaseOff_aux {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr)
    (s : ℝ) (hspos : 0 < s) (hψc : ContinuousOn T.pl.ψ (Icc 0 s))
    (hxc : ContDiffOn ℝ 1 T.xc (Icc 0 s)) :
    |T.basePhaseOff s| ≤ T.dTot 0 s := by
  set g1 : ℝ → R2 := derivWithin T.xc (Icc 0 s)
  have hg1c : ContinuousOn g1 (Icc 0 s) :=
    hxc.continuousOn_derivWithin (uniqueDiffOn_Icc hspos) le_rfl
  set f' : ℝ → ℝ := fun u ↦ inner ℝ (frameE2 (T.pl.ψ u)) (g1 u) with hf'
  have hf'c : ContinuousOn f' (Icc 0 s) := by
    have hfr : ContinuousOn (fun u ↦ frameE2 (T.pl.ψ u)) (Icc 0 s) := by
      have hcf : Continuous (fun ψ : ℝ ↦ frameE2 ψ) := by unfold frameE2; fun_prop
      exact hcf.comp_continuousOn hψc
    exact hfr.inner hg1c
  have heq : ∀ u ∈ Ioo 0 s, T.xcDot u = g1 u := by
    intro u hu
    change derivWithin T.xc (Ici 0) u = derivWithin T.xc (Icc 0 s) u
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hu.1),
        derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)]
  have hbound : ∀ u ∈ Icc 0 s, |f' u| ≤ ‖g1 u‖ := by
    intro u _
    simp only [hf']
    calc |inner ℝ (frameE2 (T.pl.ψ u)) (g1 u)| ≤
          ‖frameE2 (T.pl.ψ u)‖ * ‖g1 u‖ := abs_real_inner_le_norm _ _
      _ = ‖g1 u‖ := by
        rw [BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2, one_mul]
  have hae1 : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) s →
      inner ℝ (T.pl.xiN 0 u) (T.xcDot u) = f' u := by
    filter_upwards [MeasureTheory.Measure.ae_ne volume s] with u hus hu
    rw [Set.uIoc_of_le hspos.le] at hu
    have hxi : T.pl.xiN 0 u = frameE2 (T.pl.ψ u) := by simp [Tower.TowerData.xiN]
    simp only [hf']
    rw [hxi, heq u ⟨hu.1, lt_of_le_of_ne hu.2 hus⟩]
  have hae2 : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) s → ‖g1 u‖ = ‖T.xcDot u‖ := by
    filter_upwards [MeasureTheory.Measure.ae_ne volume s] with u hus hu
    rw [Set.uIoc_of_le hspos.le] at hu
    rw [heq u ⟨hu.1, lt_of_le_of_ne hu.2 hus⟩]
  calc |T.basePhaseOff s| = |∫ u in (0 : ℝ)..s, f' u| := by
        unfold Tower.TowerData.basePhaseOff; rw [intervalIntegral.integral_congr_ae hae1]
    _ ≤ ∫ u in (0 : ℝ)..s, |f' u| := intervalIntegral.abs_integral_le_integral_abs hspos.le
    _ ≤ ∫ u in (0 : ℝ)..s, ‖g1 u‖ := by
        apply intervalIntegral.integral_mono_on hspos.le
        · exact (continuous_abs.comp_continuousOn hf'c).intervalIntegrable_of_Icc hspos.le
        · exact (continuous_norm.comp_continuousOn hg1c).intervalIntegrable_of_Icc hspos.le
        · exact hbound
    _ = T.dTot 0 s := by
        unfold Tower.TowerData.dTot
        exact intervalIntegral.integral_congr_ae hae2

/-- Ring site jet bounds of the base layer at any time `s` of a base run: with the base conditions,
a bounded base shear `|Ω₀| ≤ 3.3 √(κ_c A₀)`, a centre that travels at most `N₁^(-2+2β₁) P₁`, a node
close to the centre and the conjugation factor near 1, the base layer satisfies `SiteJetBoundsRing`
with the tolerance `epsJRing Cε 0`. -/
theorem base_siteJets_along_run {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cn Cε : ℝ → ℝ)
    (b : RingBaseParams g)
    (T : TowerData g κc Pr) (hB : T.BaseOKRing Cn b) (s : ℝ) (hs0 : 0 ≤ s)
    (hψc : ContinuousOn T.pl.ψ (Icc 0 s))
    (hshear : |T.pl.Om0 s| ≤ 3.3 * Real.sqrt (κc * T.pl.base.A0))
    (hnode00 : T.node 0 0 = 0)
    (hxc : ContDiffOn ℝ 1 T.xc (Icc 0 s))
    (hdtot : T.dTot 0 s ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cn 1)
    (hcore : T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2))
    (hroom : 8 * (1 + T.pl.base.N0 ^ 2 + g.r₀⁻¹ ^ 2) * T.gaugeL Cn 1 ≤ T.gaugeL Cε 1)
    (hconj : Real.exp (-1e-7) ≤ T.conjFactor 0 s ∧ T.conjFactor 0 s ≤ Real.exp 1e-7)
    (hnode0 : ‖T.nodeRel 0 s‖ ≤ 2 * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cn 1)) :
    SiteJetBoundsRing T (T.epsJRing Cε) 0 s := by
  obtain ⟨hθf, huf, -⟩ := hB.layer0 s hs0
  beta_reduce at hθf huf
  set cs : ℝ := T.basePhaseOff s with hcsdef
  have hA0 : T.pl.Aflat 0 = T.pl.base.A0 := by
    have hA := T.pl.base.A0_ge
    have hNp := T.pl.base.N0_pos
    have h1 : T.pl.Aflat 0 = |T.pl.base.Theta0| * ‖T.pl.base.N0 • frameE2 (T.pl.ψ (T.pl.t 0))‖ := by
      rfl
    rw [h1, norm_smul, BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2,
        mul_one,
        Real.norm_eq_abs, abs_of_pos hNp,
      Tower.BaseParams.Theta0, abs_neg, abs_div, abs_of_pos hNp, abs_of_nonneg (by linarith)]
    field_simp
  set p : R2 := T.xc s with hp
  set ξ : R2 := T.pl.xiN 0 s with hξ
  set N0 : ℝ := T.pl.base.N0 with hN0
  set Θ0 : ℝ := T.pl.base.Theta0 with hΘ0
  set Om : ℝ := T.pl.Om0 s with hOm
  set D : ℝ := T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cn 1 with hDdef
  have hE : T.epsJRing Cε 0 = T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cε 1 := by rfl
  set Ψx : R2 → ℝ := fun y ↦
    Om / N0 ^ 2 * g.r₀ * Real.cos (N0 * (inner ℝ ξ (y - p) + cs)) * Pr.f (b.ell0⁻¹ • y) with hΨx
  have hpdef : p = T.xc s := hp
  clear_value Ψx cs Om Θ0 N0 ξ p
  have hN0pos : 0 < N0 := by rw [hN0]; exact T.pl.base.N0_pos
  have hξ1 : ‖ξ‖ = 1 := by
    rw [hξ]
    simp [Tower.TowerData.xiN,
        BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2]
  have hr0 := g.r₀_pos
  have hℓ0 := b.ell0_pos
  have hN1pos : 0 < T.pl.N 1 := by
    simp only [Tower.TowerData.N, one_ne_zero, ite_false]; exact Real.exp_pos _
  have hpow : 0 ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) := Real.rpow_nonneg hN1pos.le _
  have hdT0 : 0 ≤ T.dTot 0 s := by
    unfold Tower.TowerData.dTot; exact intervalIntegral.integral_nonneg hs0 fun u _ ↦ norm_nonneg _
  have hD0 : 0 ≤ D := hdT0.trans hdtot
  have hE8 : 8 * (1 + N0 ^ 2 + g.r₀⁻¹ ^ 2) * D ≤ T.epsJRing Cε 0 := by
    rw [hE]
    calc 8 * (1 + N0 ^ 2 + g.r₀⁻¹ ^ 2) * D
        = T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * (8 * (1 + N0 ^ 2 + g.r₀⁻¹ ^ 2) * T.gaugeL Cn 1) := by
          linarith
      _ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cε 1 := mul_le_mul_of_nonneg_left hroom hpow
  have hpn : ‖p‖ ≤ D := by rw [hpdef]; exact (site_within_dTot T s hs0 hB.xc_zero hxc).1.trans hdtot
  have hp1 : |p 1| ≤ D := by
    have := PiLp.norm_apply_le p 1
    rw [Real.norm_eq_abs] at this
    exact this.trans hpn
  have hDR : D ≤ g.R₀ / 2 := hcore.trans (min_le_right _ _)
  have hDℓ : D ≤ b.ell0 / 4 := hcore.trans (min_le_left _ _)
  have hR := g.R₀_le
  have hrc_lo : 7 / 8 * g.r₀ ≤ Ring3D.rr g.r₀ p := by
    unfold Ring3D.rr; have := neg_abs_le (p 1); linarith
  have hrc_pos : 0 < Ring3D.rr g.r₀ p := by linarith
  have hrc_ne : Ring3D.rr g.r₀ p ≠ 0 := hrc_pos.ne'
  have hc_le : |cs| ≤ T.dTot 0 s := by
    rcases eq_or_lt_of_le hs0 with h0 | hspos
    · have hz : cs = 0 := by
        rw [hcsdef]; unfold Tower.TowerData.basePhaseOff; rw [← h0, intervalIntegral.integral_same]
      rw [hz, abs_zero]; exact hdT0
    · rw [hcsdef]
      exact base_siteJets_ring_phaseOff_aux T s hspos hψc hxc
  have hcD : |cs| ≤ D := hc_le.trans hdtot
  have hF : ∀ y : R2, ‖y - p‖ < b.ell0 / 4 → Pr.f (b.ell0⁻¹ • y) = 1 := by
    intro y hy
    apply Pr.hf.eq_one
    have hy' : ‖y‖ ≤ b.ell0 / 2 := by
      have h2 : ‖y‖ ≤ ‖y - p‖ + ‖p‖ := by
        have := norm_add_le (y - p) p; rwa [sub_add_cancel] at this
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hℓ0, inv_mul_le_iff₀ hℓ0]
    linarith
  have hball : Metric.ball p (b.ell0 / 4) ∈ 𝓝 p := Metric.ball_mem_nhds p (by positivity)
  have hFev : ∀ y ∈ Metric.ball p (b.ell0 / 4), Pr.f (b.ell0⁻¹ • y) = 1 := fun y hy ↦
    hF y (by rwa [Metric.mem_ball, dist_eq_norm] at hy)
  have htrans : HasFDerivAt (fun x : R2 ↦ p + x) (ContinuousLinearMap.id ℝ R2) 0 :=
    (hasFDerivAt_id (0 : R2)).const_add p
  set Θfix : R2 → ℝ := fun y ↦ Θ0 * Real.sin (N0 * (inner ℝ ξ (y - p) + cs)) * Pr.f (b.ell0⁻¹ • y)
    with hΘfix
  set Lθ : R2 →L[ℝ] ℝ := (Θ0 * N0 * Real.cos (N0 * cs)) • innerSL ℝ ξ with hLθ
  have hΘev : Θfix =ᶠ[𝓝 p] fun y ↦ Θ0 * Real.sin (N0 * (inner ℝ ξ (y - p) + cs)) := by
    filter_upwards [hball] with y hy
    simp only [hΘfix, hFev y hy, mul_one]
  have hΘd : HasFDerivAt Θfix Lθ p :=
    (base_siteJets_ring_sin_aux Θ0 N0 ξ p (cs)).congr_of_eventuallyEq hΘev
  have hθfun : T.pl.θL 0 s = fun x ↦ Θfix (p + x) := by
    funext x
    have h := hθf (p + x)
    simp only [add_sub_cancel_left] at h
    simp only [hΘfix, add_sub_cancel_left]
    exact h
  have hθd : HasFDerivAt (T.pl.θL 0 s) Lθ 0 := by
    rw [hθfun]
    have hΘd' : HasFDerivAt Θfix Lθ (p + 0) := by rw [add_zero]; exact hΘd
    have := hΘd'.comp (0 : R2) htrans
    rwa [ContinuousLinearMap.comp_id] at this
  have hpdθ : ∀ i : Fin 2, pd i (T.pl.θL 0 s) 0 = Θ0 * N0 * Real.cos (N0 * cs) * ξ i := by
    intro i
    unfold pd
    rw [hθd.fderiv, hLθ]
    simp [e, EuclideanSpace.inner_single_right]
  have hTheta : T.pl.Theta 0 s = Θ0 := by
    rw [hΘ0]; simp [Tower.TowerData.Theta]
  have hxi : T.pl.xi 0 s = N0 • ξ := by
    rw [hN0, hξ]; simp [Tower.TowerData.xi, Tower.TowerData.N]
  have hAgrad : T.pl.Agrad 0 s = |Θ0| * N0 := by
    unfold Tower.TowerData.Agrad
    rw [hTheta, hxi, norm_smul, hξ1, mul_one, Real.norm_eq_abs, abs_of_pos hN0pos]
  have htheta : ‖((pd 0 (T.pl.θL 0 s) 0) • e 0 + (pd 1 (T.pl.θL 0 s) 0) • e 1) -
      T.pl.Theta 0 s • T.pl.xi 0 s‖ ≤ T.epsJRing Cε 0 * T.pl.Agrad 0 s := by
    have hvec : ((pd 0 (T.pl.θL 0 s) 0) • e 0 + (pd 1 (T.pl.θL 0 s) 0) • e 1) -
        T.pl.Theta 0 s • T.pl.xi 0 s = (Θ0 * N0 * (Real.cos (N0 * cs) - 1)) • ξ := by
      rw [hpdθ 0, hpdθ 1, hTheta, hxi, smul_smul]
      conv_rhs => rw [eq_smul_e_add_smul_e ξ]
      rw [eq_smul_e_add_smul_e ξ]
      simp only [smul_add, smul_smul]
      have e0 : (ξ 0 • e 0 + ξ 1 • e 1 : R2) 0 = ξ 0 := by simp [e]
      have e1 : (ξ 0 • e 0 + ξ 1 • e 1 : R2) 1 = ξ 1 := by simp [e]
      rw [e0, e1]
      module
    rw [hvec, norm_smul, hξ1, mul_one, hAgrad, Real.norm_eq_abs, abs_mul,
        abs_mul, abs_of_pos hN0pos]
    exact base_siteJets_ring_num0_aux Θ0 N0 D g.r₀ cs _ hN0pos hD0 hcD hE8
  set B : ℝ := Om / N0 ^ 2 * g.r₀ with hBdef
  set Φ : R2 → ℝ := fun y ↦ B * Real.cos (N0 * (inner ℝ ξ (y - p) + cs)) with hΦ
  set S : R2 →L[ℝ] R2 := (innerSL ℝ ξ).smulRight (perp ξ) with hSdef
  set rc : ℝ := Ring3D.rr g.r₀ p with hrc
  set ρ' : R2 →L[ℝ] ℝ := (ContinuousLinearMap.toSpanSingleton ℝ (-(rc ^ 2)⁻¹)).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) with hρ'
  set G' : R2 →L[ℝ] R2 := (-(B * N0 ^ 2 * Real.cos (N0 * cs))) • S with hG'
  have hΨball : ∀ y ∈ Metric.ball p (b.ell0 / 4), Ψx =ᶠ[𝓝 y] Φ := by
    intro y hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    simp only [hΨx, hΦ, hBdef, hFev z hz, mul_one]
  have hpg : ∀ y ∈ Metric.ball p (b.ell0 / 4), perpGrad Ψx y = perpGrad Φ y := by
    intro y hy
    unfold perpGrad pd
    rw [(hΨball y hy).fderiv_eq]
  have hG : HasFDerivAt (perpGrad Φ) G' p := base_siteJets_ring_perpGrad_deriv_aux B N0 ξ p (cs)
  have hGp : perpGrad Φ p = (-(B * N0 * Real.sin (N0 * cs))) • perp ξ := by
    have := congrFun (base_siteJets_ring_perpGrad_aux B N0 ξ p (cs)) p
    simp only [sub_self, inner_zero_right, zero_add] at this
    exact this
  set M : R2 →L[ℝ] R2 := -(rc⁻¹ • G' + ρ'.smulRight (perpGrad Φ p)) with hM
  have hV : HasFDerivAt (fun y ↦ Ring3D.streamVel g.r₀ Φ y) M p :=
    base_siteJets_ring_vel_aux g.r₀ Φ G' p hrc_ne hG
  have hsvev : (fun y ↦ Ring3D.streamVel g.r₀ Ψx y) =ᶠ[𝓝 p] fun y ↦ Ring3D.streamVel g.r₀ Φ y := by
    filter_upwards [hball] with y hy
    simp only [Ring3D.streamVel, hpg y hy]
  have hVx : HasFDerivAt (fun y ↦ Ring3D.streamVel g.r₀ Ψx y) M p := hV.congr_of_eventuallyEq hsvev
  have hufun : T.pl.uL 0 s = fun x ↦ Ring3D.streamVel g.r₀ Ψx (p + x) := by
    funext x
    have h := huf (p + x)
    rw [add_sub_cancel_left] at h
    exact h
  have hud : HasFDerivAt (T.pl.uL 0 s) M 0 := by
    rw [hufun]
    have hVx' : HasFDerivAt (fun y ↦ Ring3D.streamVel g.r₀ Ψx y) M (p + 0) := by
      rw [add_zero]; exact hVx
    have := hVx'.comp (0 : R2) htrans
    rwa [ContinuousLinearMap.comp_id] at this
  have hOmega : T.pl.Omega 0 s = Om := by
    rw [hOm]; simp [Tower.TowerData.Omega]
  have hxihat : ‖T.pl.xi 0 s‖⁻¹ • T.pl.xi 0 s = ξ := by
    rw [hxi, norm_smul, hξ1, mul_one, Real.norm_eq_abs, abs_of_pos hN0pos, smul_smul,
      inv_mul_cancel₀ hN0pos.ne', one_smul]
  have hσ0 : T.pl.sigmaFlat 0 = Real.sqrt (κc * T.pl.base.A0) := by
    unfold Tower.TowerData.sigmaFlat; rw [hA0]
  have hOm_le : |Om| ≤ 3.3 * T.pl.sigmaFlat 0 := by rw [hOm, hσ0]; rwa [hOm] at hshear
  have hσpos : 0 ≤ T.pl.sigmaFlat 0 := by rw [hσ0]; exact Real.sqrt_nonneg _
  have hN0ne : N0 ≠ 0 := hN0pos.ne'
  have hBN : B * N0 ^ 2 = Om * g.r₀ := by
    simp only [hBdef]; field_simp
  have hBN' : B * N0 = Om * g.r₀ / N0 := by
    simp only [hBdef]; field_simp
  have hS1 : ‖S‖ = 1 := by
    rw [hSdef, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
        Tower.frame2D_facts_aux_norm_perp, hξ1,
      mul_one]
  have hρ : ‖ρ'‖ ≤ (rc ^ 2)⁻¹ := by
    rw [hρ']
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity)]
    calc (rc ^ 2)⁻¹ * ‖EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)‖ ≤ (rc ^ 2)⁻¹ * 1 := by
          gcongr; exact base_siteJets_ring_proj_norm_aux
      _ = (rc ^ 2)⁻¹ := mul_one _
  have hW : ‖ρ'.smulRight (perpGrad Φ p)‖ ≤ (rc ^ 2)⁻¹ * (|Om| * g.r₀ * |cs|) := by
    rw [ContinuousLinearMap.norm_smulRight_apply, hGp, norm_smul,
        Tower.frame2D_facts_aux_norm_perp, hξ1, mul_one,
      Real.norm_eq_abs, abs_neg, hBN']
    refine mul_le_mul hρ ?_ (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_div, abs_of_pos hN0pos, abs_mul, abs_of_pos hr0]
    have hsin : |Real.sin (N0 * cs)| ≤ N0 * |cs| := by
      simpa [abs_mul, abs_of_pos hN0pos] using Real.abs_sin_sub_sin_le (N0 * cs) 0
    calc |Om| * g.r₀ / N0 * |Real.sin (N0 * cs)| ≤ |Om| * g.r₀ / N0 * (N0 * |cs|) := by gcongr
      _ = |Om| * g.r₀ * |cs| := by
          rw [show |Om| * g.r₀ / N0 * (N0 * |cs|) = |Om| * g.r₀ * |cs| * (N0 / N0) by ring,
              div_self hN0ne, mul_one]
  have hrcdef : rc = g.r₀ + p 1 := by rw [hrc]; rfl
  have hD8 : D ≤ g.r₀ / 8 := by linarith
  have ht0 : T.pl.tIn 0 = 0 := by change T.pl.t (0 - 1) = 0; exact hB.t_zero
  have hcf : T.conjFactor 0 s = (g.r₀ + (T.node 0 s) 1) / g.r₀ := by
    unfold TowerData.conjFactor RingGeom.rad
    rw [ht0, hnode00]
    simp [Ring3D.rr]
  have hn1 : |(T.node 0 s) 1| ≤ 3 * D := by
    have h1 : ‖T.node 0 s‖ ≤ 3 * D := by
      have e : T.node 0 s = T.nodeRel 0 s + T.xc s := by unfold Tower.TowerData.nodeRel; abel
      rw [e]; refine (norm_add_le _ _).trans ?_
      have := hpn; rw [hpdef] at this; linarith [hnode0]
    have := PiLp.norm_apply_le (T.node 0 s) 1
    rw [Real.norm_eq_abs] at this
    exact this.trans h1
  have hN0one : 1 ≤ N0 := by
    have h : Real.sqrt (κc * T.pl.base.A0) / 2 ≤ N0 := by rw [hN0]; exact hB.N0_ge
    have h2 : (2 : ℝ) ≤ Real.sqrt (κc * T.pl.base.A0) := by
      rw [hB.normalisation]; exact (Real.le_sqrt' (by norm_num)).2 (by norm_num)
    linarith
  have hN0r0 : 3e4 ≤ N0 * g.r₀ := by rw [hN0]; exact hB.N0r0
  have hnum := base_siteJets_ring_num2_aux Om D N0 g.r₀ (p 1) ((T.node 0 s) 1) cs (T.pl.sigmaFlat 0)
      (T.epsJRing Cε 0)
    hr0 hN0one hN0r0 hD0 hcD hp1 hn1 hD8 hOm_le hσpos hE8
  have hco : |rc⁻¹ * (B * N0 ^ 2 * Real.cos (N0 * cs)) - T.conjFactor 0 s * Om| =
      |(g.r₀ + p 1)⁻¹ * (Om * g.r₀ * Real.cos (N0 * cs)) - (g.r₀ + (T.node 0 s) 1) / g.r₀ *
          Om| := by rw [hBN, hrcdef, hcf]
  rw [hrcdef] at hW
  have hdiff' : M - (T.conjFactor 0 s * Om) • S =
      (rc⁻¹ * (B * N0 ^ 2 * Real.cos (N0 * cs)) - T.conjFactor 0 s * Om) • S +
      (-(1 : ℝ)) • ρ'.smulRight (perpGrad Φ p) := by
    rw [hM, hG']
    module
  have hvel : ‖fderiv ℝ (T.pl.uL 0 s) 0 -
      (T.conjFactor 0 s * T.pl.Omega 0 s) • ContinuousLinearMap.smulRight
        (innerSL ℝ (‖T.pl.xi 0 s‖⁻¹ • T.pl.xi 0 s))
        (perp (‖T.pl.xi 0 s‖⁻¹ • T.pl.xi 0 s))‖ ≤ T.epsJRing Cε 0 * T.pl.sigmaFlat 0 := by
    rw [hud.fderiv, hOmega, hxihat, ← hSdef, hdiff']
    have hmain : ‖(rc⁻¹ * (B * N0 ^ 2 * Real.cos (N0 * cs)) - T.conjFactor 0 s * Om) • S +
        (-(1 : ℝ)) • ρ'.smulRight (perpGrad Φ p)‖ ≤
        |rc⁻¹ * (B * N0 ^ 2 * Real.cos (N0 * cs)) - T.conjFactor 0 s * Om| +
            ‖ρ'.smulRight (perpGrad Φ p)‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, hS1, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_neg, abs_one, one_mul]
    linarith [hmain, hW, hnum, hco]
  exact ⟨hθd.differentiableAt, hud.differentiableAt, htheta, hconj, hvel⟩

/-- Every layer `1 ≤ m ≤ k` satisfies the stage PDE and force predicates of `pde` at time `s`. -/
@[expose] def StagePDE {g : RingGeom} {κc : ℝ} {Pr : Profiles} (pde : PDEIface g κc Pr) (Cr : ℝ → ℝ)
    (T' : TowerData g κc Pr) (k : ℕ)
    (s : ℝ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ k → pde.stagePDE T' Cr m s ∧ pde.forceOK T' m s

/-- Every layer `1 ≤ m ≤ k` satisfies the size predicate of `pde` at time `s`. -/
@[expose]
def StageSizes {g : RingGeom} {κc : ℝ} {Pr : Profiles} (pde : PDEIface g κc Pr) (Cr : ℝ → ℝ)
    (T' : TowerData g κc Pr) (k : ℕ)
    (s : ℝ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ k → pde.sizes T' Cr m s

/-- Every layer `i ≤ k` satisfies the ring site jet bounds at time `s` with tolerances
`epsJRing Cε`. -/
@[expose]
def StageJets {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cε : ℝ → ℝ) (T' : TowerData g κc Pr) (k : ℕ)
    (s : ℝ) : Prop :=
  ∀ i, i ≤ k → SiteJetBoundsRing T' (T'.epsJRing Cε) i s

/-- Gauge exponent `2 En + 40` used for the distance travelled by the centre. -/
@[expose] def excLetter (En : ℝ → ℝ) : ℝ → ℝ := fun β ↦ 2 * En β + 40

/-- Gauge exponent `En + 10` used for the speed of the centre. -/
@[expose] def speedLetter (En : ℝ → ℝ) : ℝ → ℝ := fun β ↦ En β + 10

/-- Gauge exponent `2 En + 8` used for the phase offset of the base layer. -/
@[expose] def phaseLetter (En : ℝ → ℝ) : ℝ → ℝ := fun β ↦ 2 * En β + 8

/-- Node records of a stage up to time `s`: `Lnode` for the landed layers, `LnodeGrow` for the new
layer `k + 1`, jet bounds `Ljets` for the inserted layers, the base node and base jet bounds, the
distance travelled by the centre, its speed bound `16 N₁^(-2+2β₁) P²` after `t_k`, and the phase
offset bound of the base layer. -/
@[expose]
def StageNodes {g : RingGeom} {κc : ℝ} {Pr : Profiles} (En : ℝ → ℝ) (T' : TowerData g κc Pr) (k : ℕ)
    (s : ℝ) : Prop :=
  (∀ m, 1 ≤ m → m ≤ k → T'.Lnode En m (T'.pl.tIn m) s) ∧
    T'.LnodeGrow En (k + 1) (T'.pl.tIn (k + 1)) s ∧
    (∀ m, 1 ≤ m → m ≤ k + 1 → T'.pl.tIn m ≤ s → T'.Ljets En m (T'.pl.tIn m) s) ∧
    T'.Lnode0 (excLetter En) 0 s ∧ T'.LjetsBase En 0 s ∧
    T'.dTot 0 s ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1 ∧
    (∀ u ∈ Icc (T'.pl.t k) s, ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) *
      T'.gaugeL (speedLetter En) 1 ^ 2) ∧
    (∀ u ∈ Icc (T'.pl.t k) s, |T'.basePhaseOff u| ≤
      u * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (phaseLetter En) 1))

/-- Records of a ring stage `k + 1` at time `s` in the run from `T` to `T'`: the planar stage
conditions and drive, the PDE, size and jet records, the node records and the layer proposition once
the run is past `t_k`, and the planar continuation records. -/
@[expose]
def StageRecords {g : RingGeom} {κc : ℝ} {Pr : Profiles} (pde : PDEIface g κc Pr) (Cr Cε En : ℝ → ℝ)
    (T T' : TowerData g κc Pr)
    (k : ℕ) (s : ℝ) : Prop :=
  Tower.StageCond T.pl T'.pl k s ∧ Tower.StageDrive T.pl T'.pl k s ∧ StagePDE pde Cr T' k s ∧
    StageSizes pde Cr T' k s ∧
    StageJets Cε T' k s ∧ (T.pl.t k < s → StageNodes En T' k s) ∧
    (T.pl.t k < s → pde.layerPropOn T' Cr k s) ∧
    min s (T'.pl.manStart (k + 1)) - T.pl.t k ≤ 0.96 / T.pl.sigmaFlat (k - 1) ∧
    (T'.pl.manStart (k + 1) ≤ s → T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤
      Real.exp 0.0064 * T.pl.Aflat k)

/-- What the ring stage carries forward at time `s`: the planar carried bounds, the node bounds of
the landed layers, the offset of node `k + 1` from the centre, jet bounds, base node bounds, the
distance and speed of the centre, a bound on the build time `≤ 0.96/σ_{k-1}` before the manoeuvre,
the gradient at the manoeuvre start, the `H1`/`H2` bounds of the new layer, and a bound on the
velocity gradient error of layer `k` across its crests. -/
@[expose]
def StageCarried {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cn : ℝ → ℝ) (T T' : TowerData g κc Pr)
    (k : ℕ) (s : ℝ) : Prop :=
  BoussinesqBlowup.Tower.StageCarried Cn T.pl T'.pl k s ∧
    (∀ m, 1 ≤ m → m ≤ k → T'.Lnode Cn m (T'.pl.tIn m) s) ∧
    (∀ u ∈ Icc (T'.pl.tIn (k + 1)) s, ‖T'.nodeRel (k + 1) u‖ ≤
      T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1)) ∧
    (∀ m, 1 ≤ m → m ≤ k + 1 → (m ≤ k ∨ T'.pl.tIn m < s) → T'.Ljets Cn m (T'.pl.tIn m) s) ∧
    T'.Lnode0 Cn 0 s ∧ T'.LjetsBase Cn 0 s ∧
    T'.dTot 0 s ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ∧
    (∀ u ∈ Icc (T'.pl.t k) s, ‖T'.xcDot u‖ ≤
      16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2) ∧
    (T.pl.t k < s → T'.pl.H2m (k + 1) s) ∧
    (T.pl.t k < s → T'.pl.H1m (k + 1) (1000 / T'.pl.psi0 (k + 1) ^ 2) s) ∧
    (T.pl.t k < s → ∀ v : R2,
      |inner ℝ (Tower.unitVec (T'.pl.xi k s))
        ((fderiv ℝ (T'.pl.uL k s) 0 -
          (T'.conjFactor k s * T'.pl.Omega k s) •
            ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k s)))
              (perp (Tower.unitVec (T'.pl.xi k s)))) v)| ≤
      2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) * T'.pl.sigmaFlat k * ‖v‖)

/-- The growth of layer `k + 1` stays in `(1/2, 2 e^Λnext)` on `[t_k, s]`. -/
@[expose]
def GwClause {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T T' : TowerData g κc Pr) (k : ℕ) (Λnext : ℝ)
    (s : ℝ) : Prop :=
  (∀ u ∈ Icc (T.pl.t k) s, (1 / 2 : ℝ) < T'.pl.growth (k + 1) u) ∧
    (∀ u ∈ Icc (T.pl.t k) s, T'.pl.growth (k + 1) u < 2 * Real.exp Λnext)

/-- A frequency threshold beyond which `N⁻¹ (log N)^(C β) ≤ 10⁻⁹`. -/
def NthrAbsTheta (C : ℝ → ℝ) (β : ℝ) : ℝ :=
  Classical.epsilon (fun N₀ : ℝ ↦ ∀ N : ℝ, N₀ ≤ N → N⁻¹ * Real.log N ^ (C β) ≤ 1e-9)

/-- Every `N` above `NthrAbsTheta C β` satisfies `N⁻¹ (log N)^(C β) ≤ 10⁻⁹`, for `β > 0`. -/
theorem nthrAbsTheta_spec (C : ℝ → ℝ) (β : ℝ) (hβ : 0 < β) :
    ∀ N : ℝ, NthrAbsTheta C β ≤ N → N⁻¹ * Real.log N ^ (C β) ≤ 1e-9 := by
  have _ := hβ
  have hex : ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → N⁻¹ * Real.log N ^ (C β) ≤ 1e-9 := by
    have h := (isLittleO_log_rpow_rpow_atTop (C β) one_pos).tendsto_div_nhds_zero
    have hev : ∀ᶠ N : ℝ in atTop, N⁻¹ * Real.log N ^ (C β) ≤ 1e-9 := by
      filter_upwards [h.eventually (eventually_le_nhds (show (0 : ℝ) < 1e-9 by norm_num))] with N hN
      rw [Real.rpow_one, div_eq_inv_mul] at hN
      exact hN
    exact Filter.eventually_atTop.mp hev
  intro N hN
  exact Classical.epsilon_spec hex N hN

/-- A frequency threshold beyond which every layer with exponent `β` and `N^(-β/2) ≤ ψ₀` has
`M ≥ 1`, `8 γ*² ℓ ≤ 1` and the nondegeneracy bound `P² · 2 C_M P² · 8 γ*² ℓ ≤ 1/32`. -/
def NthrNondeg (CM : ℕ → ℝ) (Cr : ℝ → ℝ) (β : ℝ) : ℝ :=
  Classical.epsilon fun N₀ : ℝ ↦ ∀ p : Layer.LayerParams, p.β = β → N₀ ≤ p.N →
    p.N ^ (-(p.β / 2)) ≤ p.psi0 →
    1 ≤ p.M ∧ 8 * p.gammaStar ^ 2 * p.ell ≤ 1 ∧
      p.gauge (Cr p.β) ^ 2 * (2 * CM p.M * p.gauge (Cr p.β) ^ 2 *
        (8 * p.gammaStar ^ 2 * p.ell)) ≤ 1 / 32

/-- For `β > 0` all large `N` satisfy `N ≥ 1`, `N^β ≥ 800` and `A (log N)^(4c) ≤ N^β`, the eventual
bounds behind `nthrNondeg_spec`. -/
private theorem nthrNondeg_spec_aux_evt (A c β : ℝ) (hβ : 0 < β) (hA : 0 ≤ A) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → 1 ≤ N ∧ 800 ≤ N ^ β ∧ A * Real.log N ^ (4 * c) ≤ N ^ β := by
  have h1 : ∀ᶠ N : ℝ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have h2 : ∀ᶠ N : ℝ in atTop, 800 ≤ N ^ β := (tendsto_rpow_atTop hβ).eventually_ge_atTop 800
  have h3 : ∀ᶠ N : ℝ in atTop, A * Real.log N ^ (4 * c) ≤ N ^ β := by
    have h := (isLittleO_log_rpow_rpow_atTop (4 * c) hβ).tendsto_div_nhds_zero
    have hA1 : (0 : ℝ) < 1 / (A + 1) := by positivity
    filter_upwards [h.eventually (eventually_le_nhds hA1), eventually_gt_atTop 0] with N hN hN0
    have hNβ : 0 < N ^ β := Real.rpow_pos_of_pos hN0 β
    rw [div_le_iff₀ hNβ] at hN
    calc A * Real.log N ^ (4 * c) ≤ A * (1 / (A + 1) * N ^ β) := mul_le_mul_of_nonneg_left hN hA
      _ ≤ N ^ β := by
          rw [← mul_assoc]
          have : A * (1 / (A + 1)) ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
          nlinarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
  exact ⟨N₀, fun N hN ↦ hN₀ N hN⟩

/-- A layer with `0 < β ≤ 1/80`, frequency above `NthrNondeg` and `N^(-β/2) ≤ ψ₀` has `M ≥ 1`,
`8 γ*² ℓ ≤ 1` and the nondegeneracy bound. -/
theorem nthrNondeg_spec (CM : ℕ → ℝ) (Cr : ℝ → ℝ) (p : Layer.LayerParams) (hβ : 0 < p.β)
    (hβ' : p.β ≤ 1 / 80)
    (hN : NthrNondeg CM Cr p.β ≤ p.N) (hψ : p.N ^ (-(p.β / 2)) ≤ p.psi0) :
    1 ≤ p.M ∧ 8 * p.gammaStar ^ 2 * p.ell ≤ 1 ∧
      p.gauge (Cr p.β) ^ 2 * (2 * CM p.M * p.gauge (Cr p.β) ^ 2 * (8 * p.gammaStar ^ 2 * p.ell)) ≤
        1 / 32 := by
  have _ := hβ'
  have hex : ∃ N₀ : ℝ, ∀ q : Layer.LayerParams, q.β = p.β → N₀ ≤ q.N → q.N ^ (-(q.β / 2)) ≤ q.psi0 →
      1 ≤ q.M ∧ 8 * q.gammaStar ^ 2 * q.ell ≤ 1 ∧
        q.gauge (Cr q.β) ^ 2 * (2 * CM q.M * q.gauge (Cr q.β) ^ 2 * (8 * q.gammaStar ^ 2 * q.ell)) ≤
          1 / 32 := by
    obtain ⟨N₀, hN₀⟩ := nthrNondeg_spec_aux_evt (51200 * |CM (Nat.ceil (1 / p.β ^ 2))|) (Cr p.β) p.β
        hβ (by positivity)
    refine ⟨N₀, fun q hqβ hqN hqψ ↦ ?_⟩
    obtain ⟨hN1, h800, hlog⟩ := hN₀ q.N hqN
    rw [hqβ] at hqψ
    have hNpos : 0 < q.N := by linarith
    have hpow : 0 < q.N ^ (-(p.β / 2)) := Real.rpow_pos_of_pos hNpos _
    have hψpos : 0 < q.psi0 := hpow.trans_le hqψ
    have hM : q.M = Nat.ceil (1 / p.β ^ 2) := by simp [Layer.LayerParams.M, hqβ]
    have hM1 : 1 ≤ q.M := by rw [hM]; exact Nat.ceil_pos.mpr (by positivity)
    have hγ : q.gammaStar ≤ 10 * q.N ^ (p.β / 2) := by
      unfold Layer.LayerParams.gammaStar
      rw [div_le_iff₀ hψpos]
      have : q.N ^ (p.β / 2) * q.N ^ (-(p.β / 2)) = 1 := by cas
      nlinarith [mul_le_mul_of_nonneg_left hqψ (Real.rpow_nonneg hNpos.le (p.β / 2))]
    have hγ0 : 0 ≤ q.gammaStar := by unfold Layer.LayerParams.gammaStar; positivity
    have hX : q.gammaStar ^ 2 * q.ell ≤ 100 * q.N ^ (-p.β) := by
      have hℓ : q.ell = q.N ^ (-(2 * p.β)) := by simp [Layer.LayerParams.ell, hqβ]
      have h2 : q.gammaStar ^ 2 ≤ 100 * (q.N ^ (p.β / 2)) ^ 2 := by nlinarith
      have h3 : (q.N ^ (p.β / 2)) ^ 2 * q.N ^ (-(2 * p.β)) = q.N ^ (-p.β) := by cas
      rw [hℓ]
      calc q.gammaStar ^ 2 * q.N ^ (-(2 * p.β)) ≤
            100 * (q.N ^ (p.β / 2)) ^ 2 * q.N ^ (-(2 * p.β)) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le _)
        _ = 100 * q.N ^ (-p.β) := by rw [mul_assoc, h3]
    have hX0 : 0 ≤ q.gammaStar ^ 2 * q.ell := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hNpos.le _)
    have hNβ : 0 < q.N ^ p.β := Real.rpow_pos_of_pos hNpos _
    have hinv : q.N ^ (-p.β) = (q.N ^ p.β)⁻¹ := Real.rpow_neg hNpos.le _
    refine ⟨hM1, ?_, ?_⟩
    · have : 800 * q.N ^ (-p.β) ≤ 1 := by
        rw [hinv, ← div_eq_mul_inv, div_le_one hNβ]; exact h800
      nlinarith
    · have hlog0 : 0 ≤ Real.log q.N := Real.log_nonneg hN1
      have hg : q.gauge (Cr q.β) = Real.log q.N ^ (Cr p.β) := by simp [Layer.LayerParams.gauge, hqβ]
      have hg4 : q.gauge (Cr q.β) ^ 2 * q.gauge (Cr q.β) ^ 2 = Real.log q.N ^ (4 * Cr p.β) := by
        rw [hg, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hlog0]; norm_num; ring_nf
      rw [hM]
      have hCM : CM (Nat.ceil (1 / p.β ^ 2)) ≤ |CM (Nat.ceil (1 / p.β ^ 2))| := le_abs_self _
      calc q.gauge (Cr q.β) ^ 2 * (2 * CM ⌈1 / p.β ^ 2⌉₊ * q.gauge (Cr q.β) ^ 2 *
          (8 * q.gammaStar ^ 2 * q.ell))
          = 16 * CM ⌈1 / p.β ^ 2⌉₊ * (q.gauge (Cr q.β) ^ 2 * q.gauge (Cr q.β) ^ 2) *
            (q.gammaStar ^ 2 * q.ell) := by ring
        _ ≤ 16 * |CM ⌈1 / p.β ^ 2⌉₊| * (q.gauge (Cr q.β) ^ 2 * q.gauge (Cr q.β) ^ 2) *
            (100 * q.N ^ (-p.β)) := by
            have hgg : 0 ≤ q.gauge (Cr q.β) ^ 2 * q.gauge (Cr q.β) ^ 2 := by positivity
            calc 16 * CM ⌈1 / p.β ^ 2⌉₊ * (q.gauge (Cr q.β) ^ 2 * q.gauge (Cr q.β) ^ 2) *
                  (q.gammaStar ^ 2 * q.ell)
                ≤ 16 * |CM ⌈1 / p.β ^ 2⌉₊| * (q.gauge (Cr q.β) ^ 2 * q.gauge (Cr q.β) ^ 2) *
                  (q.gammaStar ^ 2 * q.ell) := by
                  apply mul_le_mul_of_nonneg_right _ hX0
                  exact mul_le_mul_of_nonneg_right (by linarith) hgg
              _ ≤ _ := mul_le_mul_of_nonneg_left hX (by positivity)
        _ = 1600 * |CM ⌈1 / p.β ^ 2⌉₊| * Real.log q.N ^ (4 * Cr p.β) * (q.N ^ p.β)⁻¹ := by
          rw [hg4, hinv]; ring
        _ ≤ 1 / 32 := by
            rw [← div_eq_mul_inv, div_le_iff₀ hNβ]
            linarith
  exact Classical.epsilon_spec hex p rfl hN hψ

/-- In a ring state through stage `k` whose layers satisfy `32 log(1/β) + 80 ≤ β log N`, each flat
rate `σ_j` with `j + 1 ≤ k` is at most `N_{j+1}^(β_{j+1}/4)`. -/
theorem sigmaSmall_of_state {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)
    (pde : PDEIface g κc Pr) (Cn : ℝ → ℝ) (k : ℕ)
    (hS : T.State pde Cn k)
    (h14 : ∀ m, 1 ≤ m → m ≤ k → 32 * Real.log (1 / (T.pl.P m).β) + 80 ≤
      (T.pl.P m).β * Real.log (T.pl.N m)) :
    ∀ j, 1 ≤ j → j + 1 ≤ k → T.pl.sigmaFlat j ≤ T.pl.N (j + 1) ^ ((T.pl.P (j + 1)).β / 4) := by
  intro j hj hjk
  have hR := hS.1
  obtain ⟨hβpos, -, -⟩ := hR.beta_dyadic (j + 1) (j + 1) (by omega) le_rfl hjk
  have hN1 : T.pl.N (j + 1) = (T.pl.P (j + 1)).N := by simp [Tower.TowerData.N]
  have hNpos : 0 < T.pl.N (j + 1) := by rw [hN1]; exact Real.exp_pos _
  set β := (T.pl.P (j + 1)).β
  set N := T.pl.N (j + 1)
  have h14' : 32 * Real.log (1 / β) + 80 ≤ β * Real.log N := h14 (j + 1) (by omega) hjk
  obtain ⟨-, -, hc, -⟩ := hR.S7_gauge j hj hjk
  set t := β * Real.log N with ht
  have hlog1β : 0 ≤ Real.log (1 / β) := by
    obtain ⟨-, hβle, -⟩ := hR.beta_dyadic (j + 1) (j + 1) (by omega) le_rfl hjk
    exact Real.log_nonneg (by rw [le_div_iff₀ hβpos]; linarith)
  have htpos : 0 < t := by linarith
  have hlnN : 0 < Real.log N := by nlinarith
  have hlogNt : Real.log N = t / β := by rw [ht]; field_simp
  have hlogt : Real.log t ≤ t / 16 + 2.78 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < t / 16 by positivity)
    have h2 : Real.log (t / 16) = Real.log t - Real.log 16 := Real.log_div htpos.ne' (by norm_num)
    have h3 : Real.log 16 ≤ 2.78 := by cega
    linarith
  have hu : Real.log (Real.log N / (5 * β)) = Real.log t + 2 * Real.log (1 / β) - Real.log 5 := by
    rw [hlogNt, Real.log_div (by positivity) (by positivity), Real.log_div htpos.ne' hβpos.ne',
      Real.log_mul (by norm_num) hβpos.ne', Real.log_div one_ne_zero hβpos.ne', Real.log_one]
    ring
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hupos : 0 < Real.log N / (5 * β) := by positivity
  have hA : T.pl.frakA j ≤ N ^ (β / 2) := by
    refine hc.trans ?_
    rw [Real.rpow_def_of_pos hupos, Real.rpow_def_of_pos hNpos]
    apply Real.exp_le_exp.mpr
    have hr : Real.log N * (β / 2) = t / 2 := by rw [ht]; ring
    rw [hr]
    linarith
  have hσ : T.pl.sigmaFlat j = Real.sqrt (T.pl.frakA j) := rfl
  rw [hσ]
  calc Real.sqrt (T.pl.frakA j) ≤ Real.sqrt (N ^ (β / 2)) := Real.sqrt_le_sqrt hA
    _ = N ^ (β / 4) := by cas

/-- Hypotheses of the ring stage system at stage `k` with next exponent `βnext`: the velocity law
facts, the threshold functions and their order `Cr ≤ Cn ≤ Cε`, `Cr ≤ Cd ≤ En`, the landing windows,
the ring geometry and buoyancy, the ring state `State`, the base conditions and base inequalities,
base sizes at most `log N₁`, the exponent rule `βnext ∈ {β_k, β_k/2}` with floor `2^(-(k-1))/80`,
the escalation, the frequency thresholds, `SelfRun`, the jet bounds on the prefix, node and jet
bounds, the speed and distance of the centre, and the `H1`/`H2` bounds of the landed layers. -/
structure HStageHyps {g : RingGeom} {κc : ℝ} {Pr : Profiles} (pde : PDEIface g κc Pr) (K : KOp)
    (NStar Cr Cd Cn Cε En Nrow thr4 : ℝ → ℝ) (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ) : Prop where
  /-- The meridional velocity law `K` has the properties `KaxiFacts` at the ring radius `g.r₀`. -/
  kfacts : Ring3D.KaxiFacts g.r₀ K
  /-- For `0 < β ≤ 1/80`, `NStar β` dominates the ring thresholds `NStarRing thr4 Cr Kc β` and
  `NStarRing thr4 Cn Kc β`. -/
  ndom : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → NStarRing thr4 Cr Kc β ≤ NStar β ∧
    NStarRing thr4 Cn Kc β ≤ NStar β
  /-- For `β > 0`, `NStar β` dominates the jet threshold `NthrAbs β (Cε β)`. -/
  nabs : ∀ β : ℝ, 0 < β → Tower.NthrAbs β (Cε β) ≤ NStar β
  /-- For `0 < β ≤ 1/80`, the gauge exponent `Cr β` is at least `8 / β + 4`. -/
  cg : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β
  /-- `Cr β ≤ Cn β` for every `β`. -/
  cn : ∀ β : ℝ, Cr β ≤ Cn β
  /-- `Cn β ≤ Cε β` for every `β`. -/
  ceps : ∀ β : ℝ, Cn β ≤ Cε β
  /-- The row hypotheses `pde.rows` of the ring stage for the gauges `Cr`, `Cε` and the thresholds
  `Nrow`, `NStar`. -/
  rows : pde.rows Cr Cε Nrow NStar
  /-- For `β > 0`, `NStar β` dominates the row threshold `Nrow β`. -/
  nrow : ∀ β : ℝ, 0 < β → Nrow β ≤ NStar β
  /-- The correction bump is supported in the unit disc. -/
  bump : tsupport Pr.χc ⊆ Metric.closedBall (0 : R2) 1
  /-- The landing windows. -/
  lw : LandingWindowsW
  /-- The radii `r₀` and `R₀` of the constants `Kc` are those of the geometry `g`. -/
  kgeom : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀
  /-- The buoyancy constant `κc` is positive. -/
  kpos : 0 < κc
  /-- `|log κc| ≤ 30`. -/
  klog : |Real.log κc| ≤ 30
  /-- The stage index is at least `1`. -/
  hk : 1 ≤ k
  /-- The tower is in its state through stage `k` for the gauge `Cn`. -/
  state : T.State pde Cn k
  /-- The first stage satisfies `BaseOKRing` for the gauge `Cn` and the base parameters `b`. -/
  base : T.BaseOKRing Cn b
  /-- The base inequalities `Ineq911At` hold for the gauge `Cn` and the base parameters `b`. -/
  baseInequalities : T.Ineq911At Cn b
  /-- The free window `firstFreeLength / √(κc A0)` is at most `log N₁`. -/
  free : T.pl.base.firstFreeLength / Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N 1)
  /-- The base frequency `N0`, the base amplitude `A0`, the rate `√(κc A0)`, the swirl level
  `b.Gbar0`, the ring radius `r₀` and its inverse are at most `log N₁`. -/
  basesmall : T.pl.base.N0 ≤ Real.log (T.pl.N 1) ∧ T.pl.base.A0 ≤ Real.log (T.pl.N 1) ∧
    Real.sqrt (κc * T.pl.base.A0) ≤ Real.log (T.pl.N 1) ∧ b.Gbar0 ≤ Real.log (T.pl.N 1) ∧
    g.r₀⁻¹ ≤ Real.log (T.pl.N 1) ∧ g.r₀ ≤ Real.log (T.pl.N 1)
  /-- `βnext` keeps or halves the exponent `β_k` of layer `k`. -/
  beta : βnext = (T.pl.P k).β ∨ βnext = (T.pl.P k).β / 2
  /-- `βnext` is at least the floor `2^(-(k - 1)) / 80`. -/
  betafloor : (2 : ℝ) ^ (-((k : ℝ) - 1)) / 80 ≤ βnext
  /-- The escalation condition at stage `k` for `βnext`. -/
  esc : SolutionConstruction.Escalation.Esc NStar κc T.pl.frakA T.pl.rho k βnext
  /-- For `1 ≤ m ≤ k`, the frequency `N_m` is at least the threshold `NStar β_m`. -/
  thr : ∀ m, 1 ≤ m → m ≤ k → NStar (T.pl.P m).β ≤ T.pl.N m
  /-- For `1 ≤ m ≤ k`, `N_m` satisfies the largeness conditions `AbsExplicitRing` at the exponent
  `β_m` for the gauge constants `Cr β_m` and `Cn β_m`, and the separation condition
  `AbsDrift driftC driftK` for `Cr β_m`. -/
  absRing : ∀ m, 1 ≤ m → m ≤ k →
    AbsExplicitRing (T.pl.P m).β (Cr (T.pl.P m).β) (T.pl.N m) Kc ∧
    AbsExplicitRing (T.pl.P m).β (Cn (T.pl.P m).β) (T.pl.N m) Kc ∧
      AbsDrift driftC driftK (T.pl.P m).β (Cr (T.pl.P m).β) (T.pl.N m)
  /-- For `1 ≤ m ≤ k`, layer `m` is built (`pde.childBuilt`) for the gauge `Cr`. -/
  built : ∀ m, 1 ≤ m → m ≤ k → pde.childBuilt T Cr m
  /-- The last stage `k` is a stage run of the tower itself (`SelfRun`). -/
  self : T.SelfRun pde K k
  /-- Every layer `i ≤ k` has the ring site jet bounds with tolerance `epsJRing Cε i` at every time
  from `t_i` to `t_k`. -/
  jetsPrefix : ∀ i, i ≤ k → ∀ s ∈ Icc (T.pl.t i) (T.pl.t k), SiteJetBoundsRing T (T.epsJRing Cε) i s

  /-- The jet tolerance `ε₀ = epsJRing Cε 0` of the base layer satisfies `0 ≤ ε₀ ≤ 1e-10` and
  `ε₀ ≤ 2.7e-4 (e^(-0.05) psi0Sched 1)²`. -/
  eps0 : 0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
    T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T.pl.psi0Sched 1) ^ 2
  /-- For `1 ≤ m ≤ k`, `N_m^(-1) gaugeJ Cn m ≤ 1e-9`. -/
  absTheta : ∀ m, 1 ≤ m → m ≤ k → T.pl.N m ^ (-(1 : ℝ)) * T.pl.gaugeJ Cn m ≤ 1e-9
  /-- For `1 ≤ m ≤ k`, at `t_m` the node offset `x_m - x_c` has norm at most
  `N_m^(-2+2β_m) gaugeL Cd m`, and its inner product with `ξ_m` is at most
  `N_m^(-1+β_m) gaugeL Cd m` in absolute value. -/
  datum : ∀ m, 1 ≤ m → m ≤ k → ‖T.nodeRel m (T.pl.t m)‖ ≤
    T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cd m ∧
    |inner ℝ (T.pl.xi m (T.pl.t m)) (T.nodeRel m (T.pl.t m))| ≤
        T.pl.N m ^ (-1 + T.betaL m) * T.gaugeL Cd m
  /-- For `0 < β ≤ 1/80`, `Cr β ≤ Cd β ≤ En β`. -/
  cd : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cd β ∧ Cd β ≤ En β
  /-- For `1 ≤ m ≤ k`, layer `m` has the Jacobian and wave vector bounds `H2m` up to `t_k`. -/
  h2Park : ∀ m, 1 ≤ m → m ≤ k → T.pl.H2m m (T.pl.t k)
  /-- The base background has the jet bounds `LjetsBase` for the gauge `Cn` on `[0, t_k]`. -/
  ljetsBase0 : T.LjetsBase Cn 0 (T.pl.t k)
  /-- For `1 ≤ j` and `j + 1 ≤ k`, `N_j^(-β_j/2) ≤ psi0 (j + 1) · gaugeJ Cn j`. -/
  psi0Floor : ∀ j, 1 ≤ j → j + 1 ≤ k → T.pl.N j ^ (-((T.pl.P j).β) / 2) ≤
        T.pl.psi0 (j + 1) * T.pl.gaugeJ Cn j
  /-- For `1 ≤ j` and `j + 1 ≤ k`, the tilt sizes do not increase: `psi0 (j + 1) ≤ psi0 j`. -/
  psi0Mono : ∀ j, 1 ≤ j → j + 1 ≤ k → T.pl.psi0 (j + 1) ≤ T.pl.psi0 j
  /-- For `1 ≤ j` and `j + 1 ≤ k`, the rate `sigmaFlat j` is at most `N_{j+1}^(β_{j+1}/4)`. -/
  sigmaSmall : ∀ j, 1 ≤ j → j + 1 ≤ k → T.pl.sigmaFlat j ≤ T.pl.N (j + 1) ^ ((T.pl.P (j + 1)).β / 4)
  /-- For `1 ≤ m ≤ k`, the background of layer `m` has the jet bounds `Ljets` for the gauge `En`
  from its entry time `tIn m` to `t_k`. -/
  ljetsStrict : ∀ m, 1 ≤ m → m ≤ k → T.Ljets En m (T.pl.tIn m) (T.pl.t k)
  /-- For `1 ≤ m` and `m + 1 ≤ k`, layer `m` has the node bounds `Lnode` for the gauge `En` from its
  entry time `tIn m` to `t_k`. -/
  lnodeStrict : ∀ m, 1 ≤ m → m + 1 ≤ k → T.Lnode En m (T.pl.tIn m) (T.pl.t k)
  /-- If `1 ≤ k`, layer `k` has the node bounds `LnodeGrow` for the gauge `Cd` from its entry time
  `tIn k` to `t_k`. -/
  lnodeGrowStrict : 1 ≤ k → T.LnodeGrow Cd k (T.pl.tIn k) (T.pl.t k)
  /-- On `[0, t_k]` the centre moves with speed at most `16 N₁^(-2+2β₁) P²`, where
  `P = gaugeL (speedLetter En) 1`. -/
  siteSpeed : ∀ u ∈ Icc 0 (T.pl.t k), ‖T.xcDot u‖ ≤
        16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (speedLetter En) 1 ^ 2
  /-- The scheduled jet error bounds `Abs10Sched Cε (k + 1)`: for `j ≤ k`,
  `0 ≤ epsJ Cε j ≤ 2.7e-4 (e^(-0.05) psi0Sched (j + 1))²` and `epsJ Cε j ≤ 1e-8 · 2^(-(j + 1))`. -/
  abs10 : T.pl.Abs10Sched Cε (k + 1)
  /-- For `u ∈ [0, t_k]`, the phase offset `basePhaseOff u` of the base layer is at most
  `u N₁^(-2+2β₁) gaugeL (phaseLetter En) 1` in absolute value. -/
  phase : ∀ u ∈ Icc 0 (T.pl.t k), |T.basePhaseOff u| ≤
        u * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (phaseLetter En) 1)
  /-- For `u ∈ [0, t_k]`, the distance `dTot 0 u` travelled by the centre is at most
  `N₁^(-2+2β₁) gaugeL (excLetter En) 1`. -/
  excStrict : ∀ u ∈ Icc 0 (T.pl.t k), T.dTot 0 u ≤
        T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (excLetter En) 1
  /-- For `1 ≤ m ≤ k`, the tilt size satisfies `0 < psi0 m ≤ 1/100`, and the deformation bound
  `γ*_m` is at most `log(N_m)^(8/β_m+4)`. -/
  psiGamma : ∀ m, 1 ≤ m → m ≤ k → 0 < T.pl.psi0 m ∧ T.pl.psi0 m ≤ 1 / 100 ∧ (T.pl.P m).gammaStar ≤
        Real.log (T.pl.N m) ^ (8 / (T.pl.P m).β + 4)
  /-- For `1 ≤ m ≤ k`, there is `C > 0` with `2 C ≤ gaugeL Cr m` such that layer `m` has the
  propagator bound `H1m` with constant `C` up to `t_m` and with constant `1.05 C` up to `t_k`. -/
  h1Cr : ∀ m, 1 ≤ m → m ≤ k → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧
    T.pl.H1m m C (T.pl.t m) ∧ T.pl.H1m m (1.05 * C) (T.pl.t k)

/-- Under the stage hypotheses at stage `k`, the frequencies of a continuation `T'` of `T` are at
least the threshold `NStar` through stage `k + 1`: through stage `k` they are those of `T`
(`HStageHyps.thr`), and stage `k + 1` has an exponent `β` with `NStar β ≤ N_{k+1}`. -/
theorem HStageHyps.nStar_le_N_succ {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {pde : PDEIface g κc Pr} {K : KOp} {NStar Cr Cd Cn Cε En Nrow thr4 : ℝ → ℝ} {Kc : ThrConsts}
    {b : RingBaseParams g} {T : TowerData g κc Pr} {k : ℕ} {βnext : ℝ}
    (hD : HStageHyps pde K NStar Cr Cd Cn Cε En Nrow thr4 Kc b T k βnext)
    {T' : TowerData g κc Pr} {β : ℝ} (hag : T.pl.AgreesUpTo T'.pl k)
    (hβ : (T'.pl.P (k + 1)).β = β) (hNβ : NStar β ≤ (T'.pl.P (k + 1)).N) :
    ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j := by
  intro j hj1 hjk
  rcases Nat.lt_or_ge j (k + 1) with hlt | hge
  · have hjk' : j ≤ k := by omega
    obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hag
        hD.state.1.t_mono
    obtain ⟨-, -, hP, hN, -, -, -, -, -⟩ := hsc j hjk'
    rw [hP, hN]; exact hD.thr j hj1 hjk'
  · have hj : j = k + 1 := by omega
    subst hj
    have hNj : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
    rw [hβ, hNj]; exact hNβ

/-- For a ring tower `T` in the reduced state through stage `k`, a continuation `T'` of `T` has
`2 log N_n ≤ log N_{n+1}` for `1 ≤ n ≤ k`: below `k` from the state of `T`
(`StateCore.S7_gauge`), and at `n = k` from the growth `2 log N_k ≤ log N_{k+1}` of the new
stage. -/
theorem TowerData.StateRed.two_mul_log_N_le_succ {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {T : TowerData g κc Pr} {Cg : ℝ → ℝ} {k : ℕ} (hS : T.StateRed Cg k)
    {T' : TowerData g κc Pr} (hag : T.pl.AgreesUpTo T'.pl k)
    (hlog : 2 * Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N)) :
    ∀ n, 1 ≤ n → n ≤ k → 2 * Real.log (T'.pl.N n) ≤ Real.log (T'.pl.N (n + 1)) := by
  intro n hn1 hnk
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hag
      hS.t_mono
  rcases Nat.lt_or_ge n k with hlt | hge
  · rw [(hsc n hnk).2.2.2.1, (hsc (n + 1) hlt).2.2.2.1];
        exact (hS.S7_gauge n hn1 (by omega)).2.2.2
  · have hn : n = k := le_antisymm hnk hge
    subst hn
    have : T'.pl.N (n + 1) = (T'.pl.P (n + 1)).N := by simp [Tower.TowerData.N]
    rw [(hsc n le_rfl).2.2.2.1, this]; exact hlog

/-- For a ring tower `T` in the reduced state through stage `k`, a continuation `T'` of `T` has
`N_n ^ 2 ≤ N_{n+1}` for `1 ≤ n ≤ k`, the exponential form of `two_mul_log_N_le_succ`. -/
theorem TowerData.StateRed.N_sq_le_succ {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {T : TowerData g κc Pr} {Cg : ℝ → ℝ} {k : ℕ} (hS : T.StateRed Cg k)
    {T' : TowerData g κc Pr} (hag : T.pl.AgreesUpTo T'.pl k)
    (hlog : 2 * Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N)) :
    ∀ n, 1 ≤ n → n ≤ k → T'.pl.N n ^ 2 ≤ T'.pl.N (n + 1) := by
  intro n hn1 hnk
  have hpos := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl
  have h := Real.exp_le_exp.2 (hS.two_mul_log_N_le_succ hag hlog n hn1 hnk)
  rwa [Real.exp_log (hpos (n + 1)), show 2 * Real.log (T'.pl.N n) = Real.log (T'.pl.N n ^ 2) by
    rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos (hpos n) 2)] at h

/-- For a ring tower `T` in the reduced state through stage `k`, every layer `m ≤ k + 1` of a
continuation `T'` of `T` enters by `t_k`: its entry time `tIn m = t_{m-1}` is a stage time of
`T` up to `t_k`. -/
theorem TowerData.StateRed.tIn_le_t {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    {T : TowerData g κc Pr} {Cg : ℝ → ℝ} {k : ℕ} (hS : T.StateRed Cg k)
    {T' : TowerData g κc Pr} (hag : T.pl.AgreesUpTo T'.pl k) :
    ∀ m ≤ k + 1, T'.pl.tIn m ≤ T.pl.t k := by
  intro m hmk
  change T'.pl.t (m - 1) ≤ T.pl.t k
  rw [(hag.times (m - 1) (by omega)).1]
  exact hS.t_mono.monotoneOn (show m - 1 ∈ {i : ℕ | i ≤ k} from show m - 1 ≤ k by omega)
    (show k ∈ {i : ℕ | i ≤ k} from show k ≤ k from le_rfl) (by omega)

end Tower
end EulerBlowup.Ring
