/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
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
# Accumulation, junctions, causality and the frame bound

We state four global facts about the protocol readout. The planting times increase to `T*` with
explicit bounds on the time left (`Accumulation`), every quantity is smooth across the junctions of
the stages up to `t_in(m + 1)` (`Junctions`), the protocol up to stage `m` depends only on the
orders `k j` for `j ≤ m` (`Causality`), and each flow map is bounded through Lemma 4.4 by the
symmetric strain below it (`KframeBound`). The closed forms `AccumulationClosed`,
`KframeBoundClosed` and `CausalityClosed` state three of them under the facts of the stage induction
that their proofs use.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace StageAnalysis

/-- The accumulation of the planting times. They increase and stay below `T*`, every `T < T*` is
passed by some planting time, `T* - t_in(m) ≤ CT / σ_{m-2}` for `m ≥ 2`, and
`T* - 1 ≤ (L₁ + 3)/Γ₁ + CT / σ₀`. -/
@[expose] def Accumulation (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop :=
  (∀ m : ℕ, 1 ≤ m → S.tIn m < S.tIn (m + 1) ∧ S.tIn m < S.Tstar) ∧
  (∀ T : ℝ, T < S.Tstar → ∃ m : ℕ, 1 ≤ m ∧ T < S.tIn m) ∧
  (∀ m : ℕ, 2 ≤ m → S.Tstar - S.tIn m ≤ W.CT / S.sigma (m - 2)) ∧
  S.Tstar - 1 ≤ (SkeletonReadout.L P N1 k 1 + 3) / S.Gam P N1 k 1 + W.CT / S.sigma 0

/-- Regularity across the junctions up to `t_in(m + 1)`. `ψ` and `ψ̇` are smooth there with `ψ = 0`
up to `t₁(1)`, the flow maps, covectors, angles, amplitudes, the strain and the gradient below of
every layer `j ≤ m` are smooth on `[t_in(j), t_in(m + 1)]`, the amplitude of layer `m` increases in
growth and crosses its target at `t_a` with positive speed, the layer below is flat in growth, and
`ζ_{m,0}` follows the steer prescription from `t₁(m)` to `t_a(m + 1)`. -/
@[expose]
def Junctions (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  ContDiffOn ℝ ∞ S.psi (Icc 0 (S.tIn (m + 1))) ∧
  ContDiffOn ℝ ∞ S.psidot (Icc 0 (S.tIn (m + 1))) ∧
  (∀ t ∈ Icc 0 (S.tOne 1), S.psi t = 0) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ m →
    ContDiffOn ℝ ∞ (S.M j) (Icc (S.tIn j) (S.tIn (m + 1))) ∧
    ContDiffOn ℝ ∞ (S.Minv j) (Icc (S.tIn j) (S.tIn (m + 1))) ∧
    ContDiffOn ℝ ∞ (S.zeta j) (Icc (S.tIn j) (S.tIn (m + 1))) ∧
    ContDiffOn ℝ ∞ (S.phi j) (Icc (S.tIn j) (S.tIn (m + 1))) ∧
    ContDiffOn ℝ ∞ (S.Theta j) (Icc (S.tIn j) (S.tIn (m + 1))) ∧
    ContDiffOn ℝ ∞ (S.Omega j) (Icc (S.tIn j) (S.tIn (m + 1))) ∧
    ContDiffOn ℝ ∞ (S.Dbelow P N1 k j) (Icc (S.tIn j) (S.tIn (m + 1))) ∧
    ContDiffOn ℝ ∞ (S.Gbelow P N1 k j) (Icc (S.tIn j) (S.tIn (m + 1)))) ∧
  (1 ≤ m →
    StrictMonoOn (S.Pamp m) (S.Gwin m) ∧ S.Pamp m (S.tA m) = N P N1 m ^ (-1 + beta) ∧
    (∀ t ∈ Ico (S.tIn m) (S.tA m), S.Pamp m t < N P N1 m ^ (-1 + beta)) ∧
    ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (S.Pamp m) d (S.Iwin m) (S.tA m)) ∧
  (2 ≤ m → ∀ t ∈ S.Gwin m, (S.zeta (m - 1) t) 0 = 0) ∧
  (1 ≤ m → ∀ t ∈ Icc (S.tOne m) (S.tA (m + 1)), (S.zeta m t) 0 = S.Zsteer P N1 k m t)

/-- Causality up to stage `m`. If two order sequences `k` and `k'` agree up to `m`, the protocol
readouts have the same times, kicks and scales up to stage `m` and the same angle, rate, flow maps,
covectors, polar angles and amplitudes up to `t_b(m)`. -/
@[expose]
def Causality (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k k' : ℕ → ℕ) (m : ℕ) : Prop :=
  (∀ j : ℕ, j ≤ m → k j = k' j) →
    let S : SkeletonReadout := Protocol.readout W P N1 k
    let S' : SkeletonReadout := Protocol.readout W P N1 k'
    (∀ j : ℕ, j ≤ m →
      S.tIn j = S'.tIn j ∧ S.tA j = S'.tA j ∧ S.tOne j = S'.tOne j ∧ S.tB j = S'.tB j ∧
        S.lam j = S'.lam j ∧ S.sigma j = S'.sigma j) ∧
    (∀ t ∈ Icc 0 (S.tB m), S.psi t = S'.psi t) ∧ (∀ t ∈ Ico 0 (S.tB m), S.psidot t = S'.psidot t) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ t ∈ Icc (S.tIn j) (S.tB m),
      S.M j t = S'.M j t ∧ S.zeta j t = S'.zeta j t ∧ S.phi j t = S'.phi j t ∧
        S.Theta j t = S'.Theta j t ∧ S.Omega j t = S'.Omega j t)

/-- The frame bound of layer `m`. Its flow map has determinant one and an inverse of the same norm,
the first one has norm one, and for `m ≥ 2` the integral `D` of the symmetric strain below satisfies
`D sin s_m ≤ 1/4 + kDsym εs + kD (1 + v̄ + ε + kOmegaLand εs) CT sin s_m`, the norm of `M_m` is at
most `zetaHi (1 + 2 D / zetaLo²) + 1/zetaLo`, and `‖M_m‖`, `‖Minv_m‖` are at most `CK / s_m`, with
`CK ≤ s_m σ_{m-1}`, `σ_{m-1} ≤ Π_m`, `CK² ≤ s_m² Π_m` and `CK ℓ_m ≤ s_m / 4`. -/
@[expose]
def KframeBound (W : StageWindows) (L : StageLetters) (P : DesignParams) (ε εs : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  (1 ≤ m → ∀ t ∈ S.Iwin m,
    Mat2.det (S.M m t) = 1 ∧ (S.M m t).comp (S.Minv m t) = ContinuousLinearMap.id ℝ R2 ∧
      (S.Minv m t).comp (S.M m t) = ContinuousLinearMap.id ℝ R2 ∧ ‖S.M m t‖ = ‖S.Minv m t‖) ∧
  (m = 1 → ∀ t ∈ S.Iwin 1, ‖S.M 1 t‖ = 1 ∧ ‖S.Minv 1 t‖ = 1) ∧
  (2 ≤ m → ∀ t ∈ S.Iwin m,
    let D : ℝ :=
      ∫ u in (S.tIn m)..t,
        ‖(2 : ℝ)⁻¹ • (S.Dbelow P N1 k m u + Mat2.transpose (S.Dbelow P N1 k m u))‖
    IntervalIntegrable
        (fun u ↦ ‖(2 : ℝ)⁻¹ • (S.Dbelow P N1 k m u + Mat2.transpose (S.Dbelow P N1 k m u))‖)
        volume (S.tIn m) t ∧
      D * Real.sin (S.sTilt P N1 k m) ≤
        1 / 4 + L.kDsym * εs +
          L.kD * (1 + W.vbar + ε + L.kOmegaLand * εs) * W.CT * Real.sin (S.sTilt P N1 k m) ∧
      ‖S.M m t‖ ≤ W.zetaHi * (1 + 2 * (W.zetaLo ^ 2)⁻¹ * D) + W.zetaLo⁻¹ ∧
      (‖S.M m t‖ * S.sTilt P N1 k m ≤ W.CK ∧ ‖S.Minv m t‖ * S.sTilt P N1 k m ≤ W.CK) ∧
      0 < S.sTilt P N1 k m ∧ W.CK ≤ S.sTilt P N1 k m * S.sigma (m - 1) ∧
      S.sigma (m - 1) ≤ gaugePi P N1 m ∧ W.CK ^ 2 ≤ S.sTilt P N1 k m ^ 2 * gaugePi P N1 m ∧
      W.CK * ell P N1 m ≤ S.sTilt P N1 k m / 4)

/-- The accumulation holds for the protocol readout under the standing hypotheses, for admissible
`k` with its schedule facts, when no stage defaults and (H), Step H (iv) and the clock step hold at
every stage. -/
@[expose] def AccumulationClosed : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦
    KAdmissible P k →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
    (∀ n : ℕ, 1 ≤ n →
      Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n - 1))) →
    (∀ n : ℕ, 2 ≤ n → hypH W L P ε εs N1 k (Protocol.readout W P N1 k) n) →
    (∀ n : ℕ, 2 ≤ n → HoldTimeline W L P εs N1 k (Protocol.readout W P N1 k) n) →
    (∀ n : ℕ, 2 ≤ n → ClockStep W L P ε εs N1 k (Protocol.readout W P N1 k) n) →
      Accumulation W P N1 k (Protocol.readout W P N1 k)

/-- The frame bound holds at every stage of the protocol readout under the standing hypotheses, when
no stage defaults and (H), Steps H (ii), (iii), (vi), (viii), the steer masses, the accumulation,
the loop equations and the junctions hold. -/
@[expose] def KframeBoundClosed : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦
    KAdmissible P k →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
    (∀ n : ℕ, 1 ≤ n →
      Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n - 1))) →
    (∀ n : ℕ, 2 ≤ n → hypH W L P ε εs N1 k (Protocol.readout W P N1 k) n) →
    (∀ n : ℕ, 2 ≤ n → HoldLengths W L P ε εs N1 k (Protocol.readout W P N1 k) n) →
    (∀ n : ℕ, 2 ≤ n → HoldFrames W L P ε εs N1 k (Protocol.readout W P N1 k) n) →
    (∀ n : ℕ, 2 ≤ n → HoldOlderLayers W L P ε εs N1 k (Protocol.readout W P N1 k) n) →
    (∀ n : ℕ, 2 ≤ n → HoldLayerBelow W L P εs N1 k (Protocol.readout W P N1 k) n) →
    (∀ n : ℕ, 2 ≤ n → SteerMasses W L P εs N1 k n) →
    Accumulation W P N1 k (Protocol.readout W P N1 k) →
    LoopEquations P N1 k (Protocol.readout W P N1 k) →
    (∀ n : ℕ, 1 ≤ n → Junctions P N1 k (Protocol.readout W P N1 k) n) →
      ∀ m : ℕ, 1 ≤ m → KframeBound W L P ε εs N1 k (Protocol.readout W P N1 k) m

/-- Causality holds for valid windows and an admissible compatible design, for any two admissible
order sequences with increasing planting times and their schedule facts, as long as neither protocol
defaults up to stage `m`. -/
@[expose] def CausalityClosed : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (εs N1 : ℝ) (k k' : ℕ → ℕ),
    W.Valid → P.Admissible → P.Compatible W → 0 < εs →
    KAdmissible P k → KAdmissible P k' →
    StrictMono (Protocol.readout W P N1 k).tIn → StrictMono (Protocol.readout W P N1 k').tIn →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
    ScheduleFacts W P εs N1 k' (Protocol.readout W P N1 k').sigma →
    ∀ m : ℕ,
      (∀ n : ℕ, 1 ≤ n → n ≤ m →
        Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
          (Protocol.protocolData W.CS P N1 k).th
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (n - 1)) ∧
        Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k').pr
          (Protocol.protocolData W.CS P N1 k').th
          (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k') (n - 1))) →
      Causality W P N1 k k' m

end StageAnalysis

end AffineCore
