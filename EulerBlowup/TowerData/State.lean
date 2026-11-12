/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Objects
import BoussinesqBlowup.TowerData.State
public import BoussinesqBlowup.TowerData.RunClass
public import EulerBlowup.Layer.Iteration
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
# The ring tower record and its state

We define `TowerData`, the data of a ring tower: a planar tower `pl` together with the background
swirl, the steering flow and its vorticity, a moving centre `xc` and one moving node per layer. From
it come the derived quantities the ring proof watches: node offsets `nodeRel`, separations of
consecutive nodes split across and along the crests (`sepPerp`, `sepPar`, `phaseOff`), the centre
weights `cwt`, and the backgrounds `GamFlat`, `Wlt`, `Vlt` that each layer is read against.

The second half states what a tower satisfies through stage `k`. `StateRed` is the planar state core
plus the ring bounds on clocks, gradients, amplitudes, strain, the steering rate and the distance
the centre travels. `StatePDE` collects the PDE facts per layer: recipes, carried rows, the interval
bounds `IntervalL`, the node bounds `Lnode` and jet bounds `Ljets`, and the birth facts of each
layer. `State` is their conjunction. `PDEIface` abstracts the PDE predicates so that the step
theorem can be stated before they are built.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower

/-- Data of a ring tower: a planar tower `pl` (stage times, frequencies, wave vectors, amplitudes
and layer fields), the background swirl `GamBar`, the steering velocity `vSt` and vorticity `omSt`,
the centre `xc t` the layers are placed around, and the node `node m t` of each layer. -/
structure TowerData (g : RingGeom) (κc : ℝ) (Pr : Profiles) where
  /-- The planar tower whose layers, read around the moving centre, make up the ring fields. -/
  pl : BoussinesqBlowup.Tower.TowerData κc Pr
  /-- Background swirl `Γ̄`. -/
  GamBar : R2 → ℝ
  /-- Steering velocity field at each time. -/
  vSt : ℝ → R2 → R2
  /-- Steering vorticity at each time. -/
  omSt : ℝ → R2 → ℝ
  /-- Centre the layers are placed around. -/
  xc : ℝ → R2
  /-- Node of layer `m`, the point its background is read from. -/
  node : ℕ → ℝ → R2

namespace TowerData

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)

/-- Offset `x_m - x_c` of node `m` from the centre. -/
@[expose] def nodeRel (m : ℕ) (t' : ℝ) : R2 := T.node m t' - T.xc t'
/-- Velocity of layer `m` at its own node, `u_{L,m}(t, x_m - x_c)`. -/
@[expose] def vNode (m : ℕ) (t' : ℝ) : R2 := T.pl.uL m t' (T.nodeRel m t')
/-- Length `|ξ_m(t)|` of the wave vector of layer `m`, its stretched frequency. -/
@[expose] def Nprime (m : ℕ) (t' : ℝ) : ℝ := ‖T.pl.xi m t'‖
/-- Unit normal `ξ_m / |ξ_m|` to the crests of layer `m`. -/
@[expose] def xiHat (m : ℕ) (t' : ℝ) : R2 := (T.Nprime m t')⁻¹ • T.pl.xi m t'
/-- Unit vector along the crests of layer `m`, the normal `xiHat` turned by a right angle. -/
@[expose] def xiHatPerp (m : ℕ) (t' : ℝ) : R2 := !₂[-(T.xiHat m t' 1), T.xiHat m t' 0]
/-- Separation `x_{m+1} - x_m` of consecutive nodes. -/
@[expose] def sepVec (m : ℕ) (t' : ℝ) : R2 := T.node (m + 1) t' - T.node m t'
/-- Component of the node separation across the crests of layer `m`, `⟪ξ̂_m, x_{m+1} - x_m⟫`. -/
@[expose] def sepPerp (m : ℕ) (t' : ℝ) : ℝ := inner ℝ (T.xiHat m t') (T.sepVec m t')
/-- Component of the node separation along the crests of layer `m`, `⟪ξ̂_m^⊥, x_{m+1} - x_m⟫`. -/
@[expose] def sepPar (m : ℕ) (t' : ℝ) : ℝ := inner ℝ (T.xiHatPerp m t') (T.sepVec m t')
/-- Phase offset `⟪ξ_m, x_{m+1} - x_m⟫` of wave `m` between consecutive nodes. -/
@[expose] def phaseOff (m : ℕ) (t' : ℝ) : ℝ := inner ℝ (T.pl.xi m t') (T.sepVec m t')
/-- Velocity of the centre. -/
@[expose] def xcDot (t' : ℝ) : R2 := nodeVel T.xc t'
/-- Smooth switch of the layer born in stage `k`: `flatStep((s - 8/5)/(1/4))` in the slow clock `s`
of stage `k`, 0 until `s = 8/5` and 1 from `s = 37/20` on. -/
@[expose] def chiK (k : ℕ) (t : ℝ) : ℝ := flatStep ((T.pl.slow k t - 8 / 5) / (1 / 4))
/-- Centre weight of layer `m`: 1 for the base layer, and the switch `chiK (m - 1)` of the stage it
is born in for `m ≥ 1`. -/
@[expose] def cwt (m : ℕ) (t : ℝ) : ℝ := if m = 0 then 1 else T.chiK (m - 1) t
/-- Distance travelled by the centre between times `a` and `b`, `∫_a^b ‖ẋ_c‖`. -/
@[expose] def dTot (a b : ℝ) : ℝ := ∫ u in a..b, ‖T.xcDot u‖
/-- Distance of the centre to the axis. -/
@[expose] def rc (t' : ℝ) : ℝ := g.rc T.xc t'
/-- Stretching rate `ṙ_c / r_c` of the centre. -/
@[expose] def mu (t' : ℝ) : ℝ := g.mu T.xc t'
/-- Bound `‖ẋ_c‖ / r_c` on the stretching rate, the speed of the centre over its distance to the
axis. -/
@[expose] def muBar (t' : ℝ) : ℝ := ‖T.xcDot t'‖ / T.rc t'

/-- Exponent `β_m` of layer `m`. -/
@[expose] def betaL (m : ℕ) : ℝ := (T.pl.P m).β
/-- Logarithmic gauge `P_m` of layer `m` for the exponent function `Cg`. -/
@[expose] def gaugeL (Cg : ℝ → ℝ) (m : ℕ) : ℝ := (T.pl.P m).gauge (Cg (T.pl.P m).β)

/-- Jet tolerance of layer `i` in the ring jet bounds: `N₁^(-2+2β₁) P₁` for the base layer and
`N_i^(-3β_i/2) P_i` for `i ≥ 1`. -/
@[expose] def epsJRing (Cε : ℝ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cε 1
  else T.pl.N i ^ (-(3 * (T.pl.P i).β / 2)) * T.gaugeL Cε i

/-- Background swirl seen from the centre, `Γ̄(x_c + x)`. -/
@[expose] def GamBarS (t' : ℝ) (x : R2) : ℝ := T.GamBar (T.xc t' + x)
/-- Steering velocity seen from the centre. -/
@[expose] def vStS (t' : ℝ) (x : R2) : R2 := T.vSt t' (T.xc t' + x)
/-- Steering vorticity seen from the centre. -/
@[expose] def omStS (t' : ℝ) (x : R2) : ℝ := T.omSt t' (T.xc t' + x)
/-- Swirl beneath layer `m` seen from the centre: the background swirl plus the swirl layers
`i < m`. -/
@[expose]
def GamFlat (m : ℕ) (t' : ℝ) (x : R2) : ℝ := T.GamBarS t' x + ∑ i ∈ Finset.range m, T.pl.θL i t' x
/-- Vorticity beneath layer `m` seen from the centre: the steering vorticity plus the vorticity
layers `i < m`. -/
@[expose]
def Wlt (m : ℕ) (t' : ℝ) (x : R2) : ℝ := T.omStS t' x + ∑ i ∈ Finset.range m, T.pl.omL i t' x
/-- Velocity beneath layer `m` seen from the centre: the steering velocity plus the velocity layers
`i < m`. -/
@[expose]
def Vlt (m : ℕ) (t' : ℝ) (x : R2) : R2 := T.vStS t' x + ∑ i ∈ Finset.range m, T.pl.uL i t' x
/-- Velocity beneath layer `m` relative to the moving centre, `Vlt m - ẋ_c`. -/
@[expose] def Vtil (m : ℕ) (t' : ℝ) (x : R2) : R2 := T.Vlt m t' x - T.xcDot t'

/-- Two ring towers agree through stage `k`: the planar towers agree, the background swirl is the
same, and steering, centre and the nodes `m ≤ k` (with their velocities at `t_k`) coincide up to
`t_k`, as does node `k + 1` at `t_k`. -/
structure AgreesUpTo (T' : TowerData g κc Pr) (k : ℕ) : Prop where
  /-- The planar towers agree through stage `k`. -/
  pl : T.pl.AgreesUpTo T'.pl k
  /-- The background swirl is the same. -/
  gamBar : T'.GamBar = T.GamBar
  /-- The steering velocity and vorticity coincide up to `t_k`. -/
  steer : ∀ t' ≤ T.pl.t k, T'.vSt t' = T.vSt t' ∧ T'.omSt t' = T.omSt t'
  /-- The centre coincides up to `t_k`. -/
  site : ∀ t' ≤ T.pl.t k, T'.xc t' = T.xc t'
  /-- The centre has the same velocity at `t_k`. -/
  site_deriv : nodeVel T'.xc (T.pl.t k) = nodeVel T.xc (T.pl.t k)
  /-- The nodes `m ≤ k` coincide up to `t_k`. -/
  nodes : ∀ m, m ≤ k → ∀ t' ≤ T.pl.t k, T'.node m t' = T.node m t'
  /-- The nodes `m ≤ k` inserted before `t_k` have the same velocity at `t_k`. -/
  nodes_deriv : ∀ m, m ≤ k → T.pl.tIn m < T.pl.t k → nodeVel (T'.node m) (T.pl.t k) =
    nodeVel (T.node m) (T.pl.t k)
  /-- Node `k + 1` is the same at `t_k`. -/
  node_succ : T'.node (k + 1) (T.pl.t k) = T.node (k + 1) (T.pl.t k)

/-- All velocities of the tower come from the velocity law `K`: on `[0, T*)` and on the half-plane
each inserted layer velocity is `K` of its vorticity, read around the centre, and the steering
velocity is `K` of the steering vorticity. -/
@[expose] def TowerUsesK (K : (R2 → ℝ) → (R2 → R2)) : Prop :=
  (∀ m : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t → ∀ y ∈ g.halfPlane,
      T.pl.uL m t (y - T.xc t) = K (fun y' ↦ T.pl.omL m t (y' - T.xc t)) y) ∧
    (∀ t ∈ Ico 0 T.pl.Tstar, ∀ y ∈ g.halfPlane, T.vSt t y = K (T.omSt t) y)

/-- The velocity law `K` gives the layer velocities `m ≤ k + 1` and the steering velocity on
`[0, τ]`, the version of `TowerUsesK` up to a time inside stage `k`. -/
@[expose] def UsesKOn (K : (R2 → ℝ) → (R2 → R2)) (k : ℕ) (τ : ℝ) : Prop :=
  (∀ m : ℕ, m ≤ k + 1 → ∀ t ∈ Icc 0 τ, T.pl.tIn m ≤ t → ∀ y ∈ g.halfPlane,
      T.pl.uL m t (y - T.xc t) = K (fun y' ↦ T.pl.omL m t (y' - T.xc t)) y) ∧
    (∀ t ∈ Icc 0 τ, ∀ y ∈ g.halfPlane, T.vSt t y = K (T.omSt t) y)

/-- Node bounds for layer `m` on `[s, t']`. Once the layer has landed, its velocity at its node is
at most `σ N_m^(-2+3β/2) P_m`, with `σ N_m^(-2+β) P_m` and `σ N_m^(-2+β/2) P_m` for the component
across the crests. After the next insertion `N'_m |δ_⊥| ≤ N_m^(-1+3β/2) P_m` and
`‖x_{m+1} - x_m‖ ≤ N_m^(-2+2β) P_m`, and throughout `‖x_m - x_c‖ ≤ N_m^(-2+2β) P_m`. -/
structure Lnode (Cg : ℝ → ℝ) (m : ℕ) (s t' : ℝ) : Prop where
  /-- Once the layer has landed (`t_m ≤ t'`), its velocity at its node is at most
  `σ N_m^(-2+3β/2) P_m` on `[s, t']`. -/
  vel : T.pl.t m ≤ t' → ∀ u ∈ Icc s t',
    ‖T.vNode m u‖ ≤ T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 3 / 2 * T.betaL m) * T.gaugeL Cg m
  /-- Once the layer has landed, the component of its node velocity across the crests is at
  most `σ N_m^(-2+β) P_m` on `[s, t']`. -/
  vel_normal : T.pl.t m ≤ t' → ∀ u ∈ Icc s t',
    |inner ℝ (T.xiHat m u) (T.vNode m u)| ≤
        T.pl.sigmaFlat m * T.pl.N m ^ (-2 + T.betaL m) * T.gaugeL Cg m
  /-- Once the layer has landed, the component of its node velocity across the crests is
  at most `σ N_m^(-2+β/2) P_m` on `[s, t']`. -/
  vel_normal_fine : T.pl.t m ≤ t' → ∀ u ∈ Icc s t',
    |inner ℝ (T.xiHat m u) (T.vNode m u)| ≤
        T.pl.sigmaFlat m * T.pl.N m ^ (-2 + T.betaL m / 2) * T.gaugeL Cg m
  /-- After the next insertion, `N'_m |δ_⊥| ≤ N_m^(-1+3β/2) P_m`. -/
  sep_normal : ∀ u ∈ Icc s t', T.pl.tIn (m + 1) ≤ u →
    T.Nprime m u * |T.sepPerp m u| ≤ T.pl.N m ^ (-1 + 3 / 2 * T.betaL m) * T.gaugeL Cg m
  /-- After the next insertion, `‖x_{m+1} - x_m‖ ≤ N_m^(-2+2β) P_m`. -/
  sep : ∀ u ∈ Icc s t', T.pl.tIn (m + 1) ≤ u →
    ‖T.sepVec m u‖ ≤ T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m
  /-- Throughout `[s, t']`, `‖x_m - x_c‖ ≤ N_m^(-2+2β) P_m`. -/
  dist : ∀ u ∈ Icc s t', ‖T.nodeRel m u‖ ≤ T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m

/-- Node bounds for the base layer on `[s, t']`: its velocity at the node is at most
`|Ω₀| N₁^(-4+4β₁) P₁³`, and its separation from node 1 and its offset from the centre are at most
`2 N₁^(-2+2β₁) P₁`. -/
structure Lnode0 (Cg : ℝ → ℝ) (s t' : ℝ) : Prop where
  /-- The velocity of the base layer at its node is at most `|Ω₀| N₁^(-4+4β₁) P₁³` on `[s, t']`. -/
  vel : ∀ u ∈ Icc s t', ‖T.vNode 0 u‖ ≤
    |T.pl.Om0 u| * (T.pl.N 1 ^ (-4 + 4 * T.betaL 1) * T.gaugeL Cg 1 ^ 3)
  /-- After the insertion of layer 1, the separation from node 1 is at most `2 N₁^(-2+2β₁) P₁`. -/
  sep : ∀ u ∈ Icc s t', T.pl.tIn 1 ≤ u →
    ‖T.sepVec 0 u‖ ≤ 2 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1
  /-- The offset of the base node from the centre is at most `2 N₁^(-2+2β₁) P₁` on `[s, t']`. -/
  dist : ∀ u ∈ Icc s t', ‖T.nodeRel 0 u‖ ≤ 2 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1

/-- Jet bounds for the background of layer `m` on `[s, t']`: at the centre the derivatives of order
`j ≤ M` of the vorticity `Wlt m`, the swirl `GamFlat m` and the relative velocity `Vtil m` are at
most the gauge `P_m`, and so is the Hessian of the phase `X_m`. -/
structure Ljets (Cg : ℝ → ℝ) (m : ℕ) (s t' : ℝ) : Prop where
  /-- At the centre the derivatives of order `j ≤ M` of the vorticity `Wlt m` are at most `P_m`. -/
  vort : ∀ u ∈ Icc s t', ∀ j ≤ (T.pl.P m).M, ‖iteratedFDeriv ℝ j (T.Wlt m u) 0‖ ≤ T.gaugeL Cg m
  /-- At the centre the derivatives of order `j ≤ M` of the swirl `GamFlat m` are at most `P_m`. -/
  swirl : ∀ u ∈ Icc s t', ∀ j ≤ (T.pl.P m).M, ‖iteratedFDeriv ℝ j (T.GamFlat m u) 0‖ ≤ T.gaugeL Cg m
  /-- At the centre the derivatives of order `j ≤ M` of each component of the relative velocity
  `Vtil m` are at most `P_m`. -/
  vel : ∀ u ∈ Icc s t', ∀ j ≤ (T.pl.P m).M, ∀ i : Fin 2,
    ‖iteratedFDeriv ℝ j (fun x ↦ T.Vtil m u x i) 0‖ ≤ T.gaugeL Cg m
  /-- The Hessian of the phase `X_m` at the centre is at most `P_m`. -/
  curv : ∀ u ∈ Icc s t', ‖iteratedFDeriv ℝ 2 (T.pl.X m u) 0‖ ≤ T.gaugeL Cg m

end TowerData

/-- Abstract PDE predicates the ring step theorem refers to: a built child layer, a smooth force,
the stage PDE, layer sizes, realised fields, the row bounds, the steering condition, carried pieces
and the layer proposition at a time. -/
structure PDEIface (g : RingGeom) (κc : ℝ) (Pr : Profiles) where
  /-- `childBuilt T Cg m`: layer `m` of the tower `T` is built, for the gauge `Cg`. -/
  childBuilt : TowerData g κc Pr → (ℝ → ℝ) → ℕ → Prop
  /-- `forceOK T m s`: the force condition on layer `m` of the tower `T` up to time `s`. -/
  forceOK : TowerData g κc Pr → ℕ → ℝ → Prop
  /-- `stagePDE T Cg m s`: the stage PDE facts of layer `m` at time `s`, for the gauge `Cg`. -/
  stagePDE : TowerData g κc Pr → (ℝ → ℝ) → ℕ → ℝ → Prop
  /-- `sizes T Cg m s`: the stage sizes of layer `m` up to time `s`, for the gauge `Cg`. -/
  sizes : TowerData g κc Pr → (ℝ → ℝ) → ℕ → ℝ → Prop
  /-- `realised T m τ`: layer `m` of the tower `T` is realised up to time `τ`. -/
  realised : TowerData g κc Pr → ℕ → ℝ → Prop
  /-- `rows Cr Cε Nrow NStar`: the row hypotheses of the ring stage for the gauges `Cr`, `Cε` and
  the thresholds `Nrow`, `NStar`. -/
  rows : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  /-- `steering T τ`: the steering condition on the tower `T` up to time `τ`. -/
  steering : TowerData g κc Pr → ℝ → Prop
  /-- `carriedPiece T Cg m r τ`: the row `r` of layer `m` is carried up to time `τ`, for the gauge
  `Cg`. -/
  carriedPiece : TowerData g κc Pr → (ℝ → ℝ) → ℕ → Layer.RowGamma ⊕ Layer.RowOmega → ℝ → Prop
  /-- `layerPropOn T Cg k τ`: the layer proposition for layer `k + 1` at time `τ`, for the gauge
  `Cg`. -/
  layerPropOn : TowerData g κc Pr → (ℝ → ℝ) → ℕ → ℝ → Prop

/-- Each predicate of a `PDEIface` only depends on the tower through stage `k`: it passes from `T`
to any `T'` that agrees with `T` through stage `k`, for layers `m ≤ k` and times `s ≤ t_k`. -/
structure PDEIface.IsLocal {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (pde : PDEIface g κc Pr) : Prop where
  /-- If `T'` agrees with `T` through stage `k` and `t_i ≤ t_k` for `i ≤ k`, then
  `childBuilt T Cg m` gives `childBuilt T' Cg m` for `m ≤ k`. -/
  childBuilt : ∀ (T T' : TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
    (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ (Cg : ℝ → ℝ) (m : ℕ), m ≤ k →
    pde.childBuilt T Cg m → pde.childBuilt T' Cg m
  /-- If `T'` agrees with `T` through stage `k` and `t_i ≤ t_k` for `i ≤ k`, then
  `forceOK T m s` gives `forceOK T' m s` for `m ≤ k` and `s ≤ t_k`. -/
  forceOK : ∀ (T T' : TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
    (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ (m : ℕ), m ≤ k → ∀ s ≤ T.pl.t k,
    pde.forceOK T m s → pde.forceOK T' m s
  /-- If `T'` agrees with `T` through stage `k` and `t_i ≤ t_k` for `i ≤ k`, then
  `stagePDE T Cg m s` gives `stagePDE T' Cg m s` for `m ≤ k` and `s ≤ t_k`. -/
  stagePDE : ∀ (T T' : TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
    (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ (Cg : ℝ → ℝ) (m : ℕ), m ≤ k → ∀ s ≤ T.pl.t k,
    pde.stagePDE T Cg m s → pde.stagePDE T' Cg m s
  /-- If `T'` agrees with `T` through stage `k` and `t_i ≤ t_k` for `i ≤ k`, then
  `sizes T Cg m s` gives `sizes T' Cg m s` for `m ≤ k` and `s ≤ t_k`. -/
  sizes : ∀ (T T' : TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
    (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ (Cg : ℝ → ℝ) (m : ℕ), m ≤ k → ∀ s ≤ T.pl.t k,
    pde.sizes T Cg m s → pde.sizes T' Cg m s
  /-- If `T'` agrees with `T` through stage `k` and `t_i ≤ t_k` for `i ≤ k`, then
  `realised T m s` gives `realised T' m s` for `m ≤ k` and `s ≤ t_k`. -/
  realised : ∀ (T T' : TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
    (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ (m : ℕ), m ≤ k → ∀ s ≤ T.pl.t k,
    pde.realised T m s → pde.realised T' m s
  /-- If `T'` agrees with `T` through stage `k` and `t_i ≤ t_k` for `i ≤ k`, then
  `steering T s` gives `steering T' s` for `s ≤ t_k`. -/
  steering : ∀ (T T' : TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
    (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ s ≤ T.pl.t k,
    pde.steering T s → pde.steering T' s
  /-- If `T'` agrees with `T` through stage `k` and `t_i ≤ t_k` for `i ≤ k`, then
  `carriedPiece T Cg m r s` gives `carriedPiece T' Cg m r s` for `m ≤ k`, every row `r` and
  `s ≤ t_k`. -/
  carriedPiece : ∀ (T T' : TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
    (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ (Cg : ℝ → ℝ) (m : ℕ), m ≤ k →
    ∀ (r : Layer.RowGamma ⊕ Layer.RowOmega), ∀ s ≤ T.pl.t k, pde.carriedPiece T Cg m r s →
    pde.carriedPiece T' Cg m r s
  /-- If `T'` agrees with `T` through stage `k` and `t_i ≤ t_k` for `i ≤ k`, then
  `layerPropOn T Cg k' s` gives `layerPropOn T' Cg k' s` for `k' + 1 ≤ k` and `s ≤ t_k`. -/
  layerPropOn : ∀ (T T' : TowerData g κc Pr) (k : ℕ), T.AgreesUpTo T' k →
    (∀ i, i ≤ k → T.pl.t i ≤ T.pl.t k) → ∀ (Cg : ℝ → ℝ) (k' : ℕ), k' + 1 ≤ k →
    ∀ s ≤ T.pl.t k, pde.layerPropOn T Cg k' s → pde.layerPropOn T' Cg k' s

namespace TowerData

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr)

/-- Relative slack `1.1·10⁻⁵` in the ring state bounds on clock, gradient, amplitude and strain
increments. -/
@[expose] def ηrelR : ℝ := 1.1e-5

/-- Reduced state of a ring tower through stage `k`: the planar `StateCore` plus the ring bounds.
Clock increments, gradient growth `A_grad/A_flat` and strain stay within `(1 + ηrelR)` times the
planar sums plus small slack, the gap `δ_m` keeps a lower bound, amplitudes `|Θ_m|` stay within a
factor `exp(±(10⁻⁸ + N_m⁻¹ P_m))` of their landing value, the steering rate is at most 1/2, and the
centre travels at most `N₁^(-2+2β₁) P₁`. The centre starts at 0 and is smooth, node 0 starts at 0,
node `j` is born at the centre, and each stage parks at slow time at least `37/20`. -/
structure StateRed (Cg : ℝ → ℝ) (k : ℕ) : Prop extends T.pl.StateCore k where
  /-- For each `m < k` and `t' ∈ [t_{m+1}, t_k]`, the clock increment of layer `m` from `t_{m+1}`
  to `t'` is nonnegative and at most `(1 + ηrelR) ∑ incrC m k' + 10⁻⁷`, the sum over
  `m < k' < k`. -/
  S2_incr : ∀ m, m < k → ∀ t' ∈ Icc (T.pl.t (m + 1)) (T.pl.t k),
    0 ≤ T.pl.clock m t' - T.pl.clock m (T.pl.t (m + 1)) ∧
    T.pl.clock m t' - T.pl.clock m (T.pl.t (m + 1)) ≤
      (1 + ηrelR) * (∑ k' ∈ Finset.Ico (m + 1) k, T.pl.incrC m k') + 1e-7
  /-- For each `m < k`, on `[t_{m+1}, t_k]` the gap `δ_m` is at least
  `(0.175 exp(-(0.008 (1 + 1.1·10⁻⁵) + 10⁻⁷)) - 10⁻⁴) ψ₀(m + 1)`. -/
  S3_lower : ∀ m, m < k → ∀ t' ∈ Icc (T.pl.t (m + 1)) (T.pl.t k),
    (0.175 * Real.exp (-(0.008 * (1 + 1.1e-5) + 1e-7)) - 1e-4) * T.pl.psi0 (m + 1) ≤ T.pl.delta m t'
  /-- For each `m ≤ k`, on `[t_m, t_k]`,
  `exp(-10⁻⁶) ≤ A_grad/A_flat ≤ exp((1 + ηrelR) ∑ incrA m k' + ηabs)`, the sum over
  `m ≤ k' < k`. -/
  S4_grad : ∀ m, m ≤ k → ∀ t' ∈ Icc (T.pl.t m) (T.pl.t k),
    Real.exp (-(1e-6 : ℝ)) ≤ T.pl.Agrad m t' / T.pl.Aflat m ∧
    T.pl.Agrad m t' / T.pl.Aflat m ≤
      Real.exp ((1 + ηrelR) * (∑ k' ∈ Finset.Ico m k, T.pl.incrA m k') + Tower.TowerData.ηabs)
  /-- For each `m ≤ k`, on `[t_m, t_k]` the amplitude `|Θ_m|` stays within a factor
  `exp(±(10⁻⁸ (1 + 1.1·10⁻⁵) + N_m⁻¹ P_m))` of `|Θ_m(t_m)|`, without the term `N_m⁻¹ P_m` for
  `m = 0`. -/
  S5_amp : ∀ m, m ≤ k → ∀ t' ∈ Icc (T.pl.t m) (T.pl.t k),
    Real.exp (-(1e-8 * (1 + 1.1e-5) +
      (if m = 0 then 0 else T.pl.N m ^ (-(1 : ℝ)) * T.gaugeL Cg m))) ≤
        |T.pl.Theta m t'| / |T.pl.Theta m (T.pl.t m)| ∧
    |T.pl.Theta m t'| / |T.pl.Theta m (T.pl.t m)| ≤
        Real.exp (1e-8 * (1 + 1.1e-5) +
          (if m = 0 then 0 else T.pl.N m ^ (-(1 : ℝ)) * T.gaugeL Cg m))
  /-- For each `1 ≤ m ≤ k`, the strain of layer `m` from its insertion to `t_k` is at most
  `2.2 + 5.7/ψ₀(m) + (1 + ηrelR) ∑ incrLambda m k' + 10⁻⁷`, the sum over `m ≤ k' < k`. -/
  S6_strain : ∀ m, 1 ≤ m → m ≤ k →
    T.pl.strain m (T.pl.tIn m) (T.pl.t k) ≤
      2.2 + 5.7 / T.pl.psi0 m + (1 + ηrelR) * (∑ k' ∈ Finset.Ico m k, T.pl.incrLambda m k') + 1e-7
  /-- The steering rate is at most `1/2`: `|ψ'(t_k)| ≤ 1/2`, the derivative within `[0, t_k]`. -/
  S9_half : |derivWithin T.pl.ψ (Icc 0 (T.pl.t k)) (T.pl.t k)| ≤ 1 / 2
  /-- The centre travels a distance at most `N₁^(-2+2β₁) P₁` in `[0, t_k]`. -/
  S7_dtot : T.dTot 0 (T.pl.t k) ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1
  /-- The centre starts at `0`. -/
  xc_zero : T.xc 0 = 0
  /-- The centre is smooth on `[0, t_k]`. -/
  xc_smooth : ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t k))
  /-- Node 0 starts at `0`. -/
  node_base : T.node 0 0 = 0
  /-- Each node `1 ≤ j ≤ k + 1` is born at the centre at its insertion time. -/
  node_ins : ∀ j, 1 ≤ j → j ≤ k + 1 → T.node j (T.pl.tIn j) = T.xc (T.pl.tIn j)
  /-- For each `1 ≤ m ≤ k`, the slow time of layer `m - 1` at `t_m` is at least `37/20`. -/
  S9_slowPark : ∀ m, 1 ≤ m → m ≤ k → (37 / 20 : ℝ) ≤ T.pl.slow (m - 1) (T.pl.t m)

/-- PDE part of the ring state through stage `k`: for every layer `1 ≤ m ≤ k` the stage PDE, sizes
and force predicates of `pde`, the carried rows, the interval bounds `IntervalL`, the node bounds
`Lnode` and jet bounds `Ljets` from insertion to `t_k`, a gauge with the `H1m` bounds, and the birth
facts (the seed grows monotonically from a time `tv` to landing with
`growth(t_m) θ_seed ≤ 31 θ_park`). Also the base node bounds `Lnode0` and that every finished layer
`m + 1 ≤ k` is abandoned. -/
structure StatePDE (pde : PDEIface g κc Pr) (Cg : ℝ → ℝ) (k : ℕ) : Prop where
  /-- For each layer `1 ≤ m ≤ k`, the predicates `stagePDE`, `sizes` and `forceOK` of `pde` hold
  for layer `m` at time `t_k`. -/
  recipes : ∀ m, 1 ≤ m → m ≤ k →
    pde.stagePDE T Cg m (T.pl.t k) ∧ pde.sizes T Cg m (T.pl.t k) ∧ pde.forceOK T m (T.pl.t k)
  /-- For each layer `1 ≤ m ≤ k`, every row of `Layer.carriedRows` is carried up to `t_k`. -/
  carried : ∀ m, 1 ≤ m → m ≤ k → ∀ r ∈ Layer.carriedRows, pde.carriedPiece T Cg m r (T.pl.t k)
  /-- For each layer `1 ≤ m ≤ k`, the layer bounds `IntervalL` hold from its insertion to `t_k`. -/
  L : ∀ m, 1 ≤ m → m ≤ k → T.pl.IntervalL m (T.pl.tIn m) (T.pl.t k)
  /-- For each layer `1 ≤ m ≤ k`, the node bounds `Lnode` hold from its insertion to `t_k`. -/
  Lnode : ∀ m, 1 ≤ m → m ≤ k → T.Lnode Cg m (T.pl.tIn m) (T.pl.t k)
  /-- For each layer `1 ≤ m ≤ k`, the jet bounds `Ljets` hold from its insertion to `t_k`. -/
  Ljets : ∀ m, 1 ≤ m → m ≤ k → T.Ljets Cg m (T.pl.tIn m) (T.pl.t k)
  /-- The base node bounds `Lnode0` hold on `[0, t_k]`. -/
  Lnode0 : T.Lnode0 Cg 0 (T.pl.t k)
  /-- For each layer `1 ≤ m ≤ k`, some `C > 0` with `2 C` at most the gauge of stage `m` gives
  the propagator bounds `H1m m C` up to `t_m` and `H1m m (1.05 C)` up to `t_k`. -/
  H1own : ∀ m, 1 ≤ m → m ≤ k → ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β) ∧
    T.pl.H1m m C (T.pl.t m) ∧ T.pl.H1m m (1.05 * C) (T.pl.t k)
  /-- For each layer `1 ≤ m ≤ k`, there is `tv ∈ (tIn_m, t_m)` such that
  `‖R̂_m(t', tIn_m)‖ ≤ e³` for `t' ∈ [tIn_m, tIn_m + N_{m-1}⁻¹]`, the growth is monotone on
  `[tv, t_m]`, `whatD` is positive on `[tv, t_m)` and vanishes at `t_m`, `exp Λ_m ≤ growth(t_m)`
  and `growth(t_m) θ_seed ≤ 31 θ_park`. -/
  birth : ∀ m, 1 ≤ m → m ≤ k → ∃ tv : ℝ, T.pl.tIn m < tv ∧ tv < T.pl.t m ∧
      (∀ t' ∈ Icc (T.pl.tIn m) (T.pl.tIn m + (T.pl.N (m - 1))⁻¹),
        ‖T.pl.Rhat m t' (T.pl.tIn m)‖ ≤ Real.exp 3) ∧
      MonotoneOn (T.pl.growth m) (Icc tv (T.pl.t m)) ∧
      (∀ t' ∈ Ico tv (T.pl.t m), 0 < T.pl.whatD m t') ∧
      T.pl.whatD m (T.pl.t m) = 0 ∧ Real.exp (T.pl.P m).Λ ≤ T.pl.growth m (T.pl.t m) ∧
      T.pl.growth m (T.pl.t m) * (T.pl.P m).thetaSeed ≤ 31 * (T.pl.P m).thetaPark
  /-- Every layer `m` with `m + 1 ≤ k` is abandoned on `[t_{m+1}, t_k]`. -/
  abandoned : ∀ m, m + 1 ≤ k → T.pl.Abandoned m (T.pl.t (m + 1)) (T.pl.t k)

variable {T} in
/-- The birth facts of `StatePDE` with the looser factor 32 in place of 31 in
`growth(t_m) θ_seed ≤ 32 θ_park`. -/
theorem StatePDE.birth32 {pde : PDEIface g κc Pr} {Cg : ℝ → ℝ} {k : ℕ} (h : T.StatePDE pde Cg k) :
    ∀ m, 1 ≤ m → m ≤ k → ∃ tv : ℝ, T.pl.tIn m < tv ∧ tv < T.pl.t m ∧
      (∀ t' ∈ Icc (T.pl.tIn m) (T.pl.tIn m + (T.pl.N (m - 1))⁻¹),
        ‖T.pl.Rhat m t' (T.pl.tIn m)‖ ≤ Real.exp 3) ∧
      MonotoneOn (T.pl.growth m) (Icc tv (T.pl.t m)) ∧
      (∀ t' ∈ Ico tv (T.pl.t m), 0 < T.pl.whatD m t') ∧
      T.pl.whatD m (T.pl.t m) = 0 ∧ Real.exp (T.pl.P m).Λ ≤ T.pl.growth m (T.pl.t m) ∧
      T.pl.growth m (T.pl.t m) * (T.pl.P m).thetaSeed ≤ 32 * (T.pl.P m).thetaPark := by
  intro m hm hmk
  obtain ⟨tv, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.birth m hm hmk
  have hθ : 0 ≤ (T.pl.P m).thetaPark := by
    change 0 ≤ (T.pl.P m).N ^ (-1 + (T.pl.P m).β)
    exact Real.rpow_nonneg (Real.exp_pos _).le _
  exact ⟨tv, h1, h2, h3, h4, h5, h6, h7, h8.trans (by nlinarith)⟩

/-- State of a ring tower through stage `k`: the reduced state `StateRed` and the PDE state
`StatePDE`. -/
@[expose] def State (pde : PDEIface g κc Pr) (Cg : ℝ → ℝ) (k : ℕ) : Prop :=
  T.StateRed Cg k ∧ T.StatePDE pde Cg k

/-- Ring interval bounds for layer `m` on `[s, t']`: the planar `IntervalL` together with the node
bounds `Lnode` and the jet bounds `Ljets`. -/
structure IntervalLRing (Cg : ℝ → ℝ) (m : ℕ) (s t' : ℝ) : Prop where
  /-- The planar layer bounds `IntervalL` of layer `m` on `[s, t']`. -/
  L : T.pl.IntervalL m s t'
  /-- The node bounds `Lnode` of layer `m` on `[s, t']`. -/
  Lnode : T.Lnode Cg m s t'
  /-- The jet bounds `Ljets` of layer `m` on `[s, t']`. -/
  Ljets : T.Ljets Cg m s t'

end TowerData

end Tower
end EulerBlowup.Ring
