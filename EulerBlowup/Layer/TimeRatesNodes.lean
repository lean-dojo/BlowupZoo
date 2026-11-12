/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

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
# Time-derivative data of a node background

The hypotheses on time derivatives of the background that the time rows of the ring layer read.
`BgTimeDataPlanarR` is the planar list (velocity, temperature, `D` and `G` with their time
derivatives up to order `j`, bounded by powers of `L` and of the constant `P`), and `BgTimeDataRing`
adds the vorticity, the stretching rate `μ`, the effective buoyancy `κ_C` and the node path `xc`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

variable {g : RingGeom}

/-- Time-derivative bounds of a node background up to order `j` at scale `L`: the `C^k` norms on the
ball of radius 2 of the `i`-th time derivatives of the velocity and temperature are at most
`L ^ (k + 1 + i)` and `P ^ (k + 1) L ^ i`, the same velocity bound holds on the half-plane
`r > r₀ / 2`, and the velocity gradient `D` and temperature gradient `G` at the node are smooth in
time with `i`-th derivatives at most `L ^ (i + 1)`. -/
structure BgTimeDataPlanarR (κ : ℝ) (p : Layer.LayerParams) (B : NodeBackground g)
    (K : Layer.S4Const)
    (j : ℕ) (L : ℝ) :
    Prop where
  /-- The background constant `P` is at most `L`. -/
  P_le : K.P ≤ L
  /-- Its square `P ^ 2` is at most `L`. -/
  P2_le : K.P ^ 2 ≤ L
  /-- Time derivatives of the background velocity: `C^k` norm on the ball of radius 2 at most
  `L ^ (k + 1 + i)`. -/
  dtU : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ (c : Fin 2), ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Metric.ball (0 : R2) 2) k
      (fun x ↦ iteratedDerivWithin i (fun s ↦ B.U s x c) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (L ^ (k + 1 + i))
  /-- Time derivatives of the background swirl: `C^k` norm on the ball of radius 2 at most
  `L ^ (k + 1 + i)`. -/
  dtTh : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Metric.ball (0 : R2) 2) k
      (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (L ^ (k + 1 + i))
  /-- The sharper velocity bound `P ^ (k + 1) L ^ i` on the ball of radius 2. -/
  dtU' : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ (c : Fin 2), ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Metric.ball (0 : R2) 2) k
      (fun x ↦ iteratedDerivWithin i (fun s ↦ B.U s x c) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i)
  /-- The sharper swirl bound `P ^ (k + 1) L ^ i` on the ball of radius 2. -/
  dtTh' : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Metric.ball (0 : R2) 2) k
      (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i)
  /-- The swirl bound `P ^ (k + 1) L ^ i` for the global `C^k` norm. -/
  dtThG : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Th s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (K.P ^ (k + 1) * L ^ i)
  /-- The velocity bound `P ^ (k + 1) L ^ i` on the half-plane `r > r₀ / 2`. -/
  dtUH : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ (c : Fin 2), ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Ring3D.halfPlane (g.r₀ / 2)) k
      (fun x ↦ iteratedDerivWithin i (fun s ↦ B.U s x c) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i)
  /-- The velocity gradient `D` at the node is smooth in time on the stage. -/
  smoothD : ContDiffOn ℝ ∞ (fun s ↦ B.D s) (Icc B.tIn B.τ)
  /-- Time derivatives of `D` are at most `L ^ (i + 1)`. -/
  dtD : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ‖iteratedDerivWithin i (fun s ↦ B.D s) (Icc B.tIn B.τ) t‖ ≤
    L ^ (i + 1)
  /-- The swirl gradient `G` at the node is smooth in time on the stage. -/
  smoothG : ContDiffOn ℝ ∞ (fun s ↦ B.G s) (Icc B.tIn B.τ)
  /-- Time derivatives of `G` are at most `L ^ (i + 1)`. -/
  dtG : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ‖iteratedDerivWithin i (fun s ↦ B.G s) (Icc B.tIn B.τ) t‖ ≤
    L ^ (i + 1)
  /-- Time derivatives of `G` are at most `4 P ^ 2 L ^ i`. -/
  dtG' : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ‖iteratedDerivWithin i (fun s ↦ B.G s) (Icc B.tIn B.τ) t‖ ≤
    4 * K.P ^ 2 * L ^ i

/-- Time-derivative data up to order `j` give the same data up to any lower order `j'`. -/
theorem bgTimeDataR_mono {κ : ℝ} {p : Layer.LayerParams} {B : NodeBackground g} {K : Layer.S4Const}
    {j j' : ℕ} {L : ℝ}
    (h : BgTimeDataPlanarR κ p B K j L) (hj : j' ≤ j) : BgTimeDataPlanarR κ p B K j' L :=
  ⟨h.P_le, h.P2_le, fun i hi ↦ h.dtU i (hi.trans hj), fun i hi ↦ h.dtTh i (hi.trans hj),
    fun i hi ↦ h.dtU' i (hi.trans hj), fun i hi ↦ h.dtTh' i (hi.trans hj), fun i hi ↦
      h.dtThG i (hi.trans hj),
    fun i hi ↦ h.dtUH i (hi.trans hj), h.smoothD, fun i hi ↦ h.dtD i (hi.trans hj),
    h.smoothG, fun i hi ↦ h.dtG i (hi.trans hj), fun i hi ↦ h.dtG' i (hi.trans hj)⟩

/-- The ring time-derivative data: the planar list `BgTimeDataPlanarR` plus bounds
`P ^ (k + 1) L ^ i` on the time derivatives of the background vorticity, and smoothness in time with
`i`-th derivatives at most `P L ^ i` for the stretching rate `μ`, the effective buoyancy `κ_C` and
the velocity of the node. -/
structure BgTimeDataRing (κ : ℝ) (p : Layer.LayerParams) (B : NodeBackground g) (K : Layer.S4Const)
    (j : ℕ) (L : ℝ) :
    Prop where
  /-- The planar part of the data. -/
  planar : BgTimeDataPlanarR κ p B K j L
  /-- Time derivatives of the background vorticity: `C^k` norm on the ball of radius 2 at most
  `P ^ (k + 1) L ^ i`. -/
  dtOm' : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnormOn (Metric.ball (0 : R2) 2) k
      (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Om s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k + 1) * L ^ i)
  /-- The same vorticity bound for the global `C^k` norm. -/
  dtOmG : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ B.Om s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (K.P ^ (k + 1) * L ^ i)
  /-- The stretching rate `μ` is smooth in time on the stage. -/
  smoothMu : ContDiffOn ℝ ∞ B.mu (Icc B.tIn B.τ)
  /-- Time derivatives of `μ` are at most `P L ^ i`. -/
  dtMu : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ, |iteratedDerivWithin i B.mu (Icc B.tIn B.τ) t| ≤ K.P * L ^ i
  /-- The effective buoyancy `κ_C` at the node is smooth in time on the stage. -/
  smoothKappaC : ContDiffOn ℝ ∞ B.kappaC (Icc B.tIn B.τ)
  /-- Time derivatives of `κ_C` are at most `P L ^ i`. -/
  dtKappaC : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ,
    |iteratedDerivWithin i B.kappaC (Icc B.tIn B.τ) t| ≤ K.P * L ^ i
  /-- The node path is smooth in time on the stage. -/
  smoothXc : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ)
  /-- Time derivatives of the node velocity are at most `P L ^ i`. -/
  dtXc : ∀ i ≤ j, ∀ t ∈ Icc B.tIn B.τ,
    ‖iteratedDerivWithin (i + 1) B.xc (Icc B.tIn B.τ) t‖ ≤ K.P * L ^ i

end Layer
end Ring
end EulerBlowup
