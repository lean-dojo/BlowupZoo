/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Hypothesis
public import AffineCore.Skeleton.Statement.StageAnalysis.ModelLinks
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
# The stage induction of Lemma S

We state the clauses of Lemma S up to a time `T`, for the layers planted before `T`
(`StirringAngleSmoothUpTo` to `LoopEquationsUpTo`, collected in `ReadoutFactsUpTo`), and the
induction that proves them. `InductionBase` covers the first stage: it has no default, (H) holds at
stage two and the facts hold up to `t_in(2)`. `InductionStep` carries the facts from `t_in(m)` to
`t_b(m)` together with (H) at stage `m + 1`. `Induction` says that the base and the step give the
whole protocol: no default branch, (H) at every stage and the facts up to every `T < T*`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace StageAnalysis

/-- Every layer `i ≤ j` was planted before time `T`. -/
@[expose] def PlantedBefore (S : SkeletonReadout) (T : ℝ) (j : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ j → S.tIn i < T

/-- Lemma S (a) restricted to the times before `T` and the layers planted before `T`. -/
@[expose] def StirringAngleSmoothUpTo (S : SkeletonReadout) (T : ℝ) : Prop :=
  ContDiffOn ℝ ∞ S.psi (Ico 0 T) ∧
  (∀ t ∈ Ico 0 T, HasDerivWithinAt S.psi (S.psidot t) (Ico 0 T) t) ∧
  1 ≤ S.tOne 1 ∧ (∀ t ∈ Icc 0 (S.tOne 1), S.psi t = 0)

/-- Lemma S (c) restricted to the times before `T` and the layers planted before `T`. -/
@[expose] def CovectorAmplitudeBoundsUpTo (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ)
    (S : SkeletonReadout) (T : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → PlantedBefore S T j →
    S.tIn j + (S.Gam P N1 k j)⁻¹ ≤ S.tA j ∧ ∀ t ∈ Ico (S.tIn j) T, CovectorAmplitudeBoundsAt W P ε
        N1 k S j t

/-- Lemma S (d) restricted to the times before `T` and the layers planted before `T`. -/
@[expose]
def VorticityScaleBoundsUpTo (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ)
    (S : SkeletonReadout)
    (T : ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → PlantedBefore S T n → S.Omega n (S.tB n) = 0 ∧
    (PlantedBefore S T (n + 1) →
      ∀ t ∈ Icc (S.tB n) (S.tA (n + 1)), S.Omega n t = 0 ∧ (S.zeta n t) 0 = 0)) ∧
  (∀ j : ℕ, 1 ≤ j → PlantedBefore S T j →
    (PlantedBefore S T (j + 1) →
      (1 / 3 - ε) * S.sigma j ≤ S.Omega j (S.tB (j + 1)) ∧
      S.Omega j (S.tB (j + 1)) ≤ (1 + W.vbar + ε) * S.sigma j ∧
      MonotoneOn (S.Omega j) (Ico (S.tB (j + 1)) T) ∧
      (∀ t ∈ Ico (S.tB (j + 1)) T,
        S.Omega j t - S.Omega j (S.tB (j + 1)) ≤ ε * S.sigma j ∧
        (1 / 3 - ε) * S.sigma j ≤ S.Omega j t ∧ S.Omega j t ≤ (1 + W.vbar + 2 * ε) * S.sigma j ∧
        W.cW * S.sigma j ≤ S.Omega j t ∧ S.Omega j t ≤ W.CW * S.sigma j)) ∧
    (∀ t ∈ Ico (S.tB j) T,
      -(ε * S.sigma j) ≤ S.Omega j t ∧ S.Omega j t ≤ W.CW * S.sigma j)) ∧
  (∀ n : ℕ, 2 ≤ n → PlantedBefore S T n →
    ∑ j ∈ Finset.Icc 1 (n - 2), |S.Omega j (S.tB n)| ≤ (1 + 2 * ε) * W.CW * S.sigma (n - 2)) ∧
  (∀ j : ℕ, 1 ≤ j → PlantedBefore S T j →
    W.cSig * N P N1 j ^ beta ≤ S.sigma j ^ 2 ∧ S.sigma j ^ 2 ≤ W.CSig * N P N1 j ^ beta ∧
    (1 - ε) * S.sigma j ^ 2 ≤ S.Aamp P N1 j (S.tB j) ∧ S.Aamp P N1 j (S.tB j) ≤ S.sigma j ^ 2 ∧
    (∀ t ∈ Ico (S.tB j) T,
      (1 - ε) * S.sigma j ^ 2 ≤ S.Aamp P N1 j t ∧ S.Aamp P N1 j t ≤ (1 + ε) * S.sigma j ^ 2) ∧
    ε⁻¹ * S.sigma (j - 1) ≤ S.sigma j ∧ S.sigma (j - 1) ^ 3 ≤ S.sigma j) ∧
  S.sigma 0 = P.sigma0 ∧ (∀ j : ℕ, PlantedBefore S T j → 0 < S.sigma j)

/-- Lemma S (e) restricted to the times before `T` and the layers planted before `T`. -/
@[expose] def AngleBoundsUpTo (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (T : ℝ) : Prop :=
  (∀ t ∈ Ico (S.tIn 1) T, S.thetaPair 0 1 t = P.sStar) ∧
  (∀ l : ℕ, 2 ≤ l → PlantedBefore S T l → ∀ t ∈ Ico (S.tIn l) T,
    W.cvth * S.sTilt P N1 k l ≤ S.vartheta l t ∧ S.vartheta l t ≤ W.Cvth * S.sTilt P N1 k l ∧
    (2 / 3 - ε) * S.sTilt P N1 k l ≤ S.vartheta l t ∧ S.vartheta l t ≤ (1 + ε) * S.sTilt P N1 k l ∧
    0 < S.vartheta l t ∧ S.vartheta l t < π) ∧
  (∀ i l : ℕ, 1 ≤ i → 1 ≤ l → PlantedBefore S T i → PlantedBefore S T l → ∀ t : ℝ,
    t ∈ Ico (S.tIn i) T → t ∈ Ico (S.tIn l) T →
    |S.phi i t - S.phi l t| ≤ ε) ∧
  (∀ l : ℕ, 1 ≤ l → PlantedBefore S T l → ∀ t ∈ Ico (S.tIn l) T,
    P.sStar ≤ S.thetaPair 0 l t ∧ S.thetaPair 0 l t ≤ (1 + ε) * P.sStar) ∧
  (∀ t ∈ Ico 0 T, |S.psi t| ≤ P.psiPlus) ∧ P.psiPlus < 1 / 2 ∧
  (∀ t ∈ Ico (S.tIn 1) T, 0 ≤ S.psi t ∧ S.psi t ≤ P.psiPlus) ∧
  (∀ t ∈ Ico (S.tB 1) T, (1 - ε) * P.sStar ≤ S.psi t ∧ S.psi t ≤ (1 + ε) * P.sStar) ∧
  (PlantedBefore S T 2 → ∀ t ∈ Icc (S.tB 1) (S.tOne 2), S.psi t = P.sStar) ∧
  (∀ t ∈ Ico 0 T, |S.psidot t| ≤ P.Cpsi) ∧
  (∀ q : ℕ, 1 ≤ q → PlantedBefore S T q → ∀ t ∈ Ico (S.tIn q) T,
    0 < S.calG P N1 k q t ∧ S.calG P N1 k q t ≤ (1 + ε) * (S.sigma (q - 1) * S.Gam P N1 k q) ∧
    (q = 1 → S.calG P N1 k q t = S.sigma 0 * S.Gam P N1 k 1) ∧
    |S.rho q t| ≤ max W.rhoMinus W.rhoPlus)

/-- Lemma S (f) restricted to the times before `T` and the layers planted before `T`. -/
@[expose]
def FlowMapBoundsUpTo (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout)
    (T : ℝ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → PlantedBefore S T j → ∀ t ∈ Ico (S.tIn j) T,
    (S.M j t).comp (S.Minv j t) = ContinuousLinearMap.id ℝ R2 ∧
    (S.Minv j t).comp (S.M j t) = ContinuousLinearMap.id ℝ R2 ∧ (S.M j t).det = 1) ∧
  (∀ t ∈ Ico (S.tIn 1) T, ‖S.M 1 t‖ = 1 ∧ ‖S.Minv 1 t‖ = 1) ∧
  ∀ m : ℕ, 2 ≤ m → PlantedBefore S T m →
    W.CK / S.sTilt P N1 k m ≤ S.sigma (m - 1) ∧ S.sigma (m - 1) ≤ gaugePi P N1 m ∧
    ∀ t ∈ Ico (S.tIn m) T,
      ‖S.M m t‖ ≤ W.CK / S.sTilt P N1 k m ∧ ‖S.Minv m t‖ ≤ W.CK / S.sTilt P N1 k m ∧
      ‖S.M m t‖ ^ 2 ≤ gaugePi P N1 m ∧ ‖S.Minv m t‖ ^ 2 ≤ gaugePi P N1 m ∧
      ‖S.M m t‖ * ell P N1 m ≤ 1 / 4 ∧ ‖S.Minv m t‖ * ell P N1 m ≤ 1 / 4

/-- The per-stage landing clauses `PlusItem` for every stage planted before `T`. -/
@[expose] def LandingBoundsUpTo (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (T : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → PlantedBefore S T m → PlusItem W P ε N1 k S m

/-- The junction regularity of Lemma S restricted to the times before `T` and the layers planted
before `T`. -/
@[expose]
def JunctionRegularityUpTo (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (T : ℝ) : Prop :=
  (∀ j : ℕ, 1 ≤ j → PlantedBefore S T j →
    ContDiffOn ℝ ∞ (S.M j) (Ico (S.tIn j) T) ∧
    ContDiffOn ℝ ∞ (S.Minv j) (Ico (S.tIn j) T) ∧
    ContDiffOn ℝ ∞ (S.zeta j) (Ico (S.tIn j) T) ∧
    ContDiffOn ℝ ∞ (S.phi j) (Ico (S.tIn j) T) ∧
    ContDiffOn ℝ ∞ (S.Theta j) (Ico (S.tIn j) T) ∧
    ContDiffOn ℝ ∞ (S.Omega j) (Ico (S.tIn j) T)) ∧
  ContDiffOn ℝ ∞ S.psidot (Ico 0 T) ∧
  (∀ m : ℕ, 1 ≤ m → PlantedBefore S T m →
    ContDiffOn ℝ ∞ (fun t ↦ S.Dbelow P N1 k m t) (Ioo 0 T) ∧
    ContDiffOn ℝ ∞ (fun t ↦ S.Gbelow P N1 k m t) (Ioo 0 T)) ∧
  ∀ m : ℕ, 1 ≤ m → PlantedBefore S T m →
    (∀ t ∈ Ico (S.tIn m) (S.tA m), S.Pamp m t < N P N1 m ^ (-1 + beta)) ∧
    S.Pamp m (S.tA m) = N P N1 m ^ (-1 + beta) ∧
    ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (S.Pamp m) d (Ico (S.tIn m) T) (S.tA m)

/-- The coefficient bounds of Lemma S restricted to the times before `T` and the layers planted
before `T`. -/
@[expose] def CoefficientBoundsUpTo (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ)
    (S : SkeletonReadout) (T : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → PlantedBefore S T m →
    (∀ t ∈ S.Gwin m,
      0 < S.acoef P N1 k m t ∧ 0 < S.bcoef P N1 m t ∧
      (Window.relTol ε).MemScaled (S.Gam P N1 k m)
        (Real.sqrt (S.acoef P N1 k m t * S.bcoef P N1 m t)) ∧
      (Window.relTol ε).Mem
        (S.slope m t / Real.sqrt (S.bcoef P N1 m t / S.acoef P N1 k m t)) ∧
      (Window.relTol ε).Mem
        ((N P N1 m / S.sigma (m - 1)) / Real.sqrt (S.bcoef P N1 m t / S.acoef P N1 k m t)) ∧
      ∃ da db : ℝ, HasDerivWithinAt (S.acoef P N1 k m) da (S.Gwin m) t ∧
        HasDerivWithinAt (S.bcoef P N1 m) db (S.Gwin m) t ∧
        |da / S.acoef P N1 k m t| + |db / S.bcoef P N1 m t| ≤
            ε * S.Gam P N1 k m / logGain P N1 k m ∧
        (m ≤ 2 → da = 0 ∧ db = 0)) ∧
    S.tA m - S.tIn m ≤ (1 + ε) * logGain P N1 k m / S.Gam P N1 k m ∧
    S.Omega m (S.tIn m) =
      Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m)) * S.Theta m (S.tIn m) ∧
    (Window.relTol ε).Mem
      ((N P N1 m / S.sigma (m - 1)) /
        Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m))) ∧
    (m = 1 → N P N1 m / S.sigma (m - 1) =
      Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m))) ∧
    IntegrableOn (fun t ↦ |S.ahat P N1 k m t| + |S.bhat m t|) (Icc (S.tA m) (S.tB m)) ∧
    ∫ t in Icc (S.tA m) (S.tB m), (|S.ahat P N1 k m t| + |S.bhat m t|) ≤ W.Cst ∧
    (PlantedBefore S T (m + 1) →
      (∀ t ∈ Icc (S.tB m) (S.tA (m + 1)), (S.zeta m t) 0 = 0 ∧ S.Omega m t = 0 ∧ S.bhat m t = 0) ∧
      IntegrableOn (fun t ↦ |S.ahat P N1 k m t|) (Icc (S.tB m) (S.tA (m + 1))) ∧
      ∫ t in Icc (S.tB m) (S.tA (m + 1)), |S.ahat P N1 k m t| ≤ W.Ch ∧
      ∫ t in Icc (S.tB m) (S.tA (m + 1)), |S.ahat P N1 k m t| ≤
        (1 + ε) * Real.sin (S.sTilt P N1 k m) ∧
      IntegrableOn (fun t ↦ |S.ahat P N1 k m t| + |S.bhat m t|)
        (Ico (S.tA (m + 1)) T) ∧
      ∫ t in Ico (S.tA (m + 1)) T, (|S.ahat P N1 k m t| + |S.bhat m t|) ≤ ε ∧
      ∫ t in Ico (S.tA (m + 1)) T, (|S.ahat P N1 k m t| + |S.bhat m t|) ≤ W.Ctl)

/-- The core vorticity at each landing for the stages planted before `T`. -/
@[expose] def CoreVorticityLowerBoundUpTo (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ)
    (S : SkeletonReadout) (T : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → PlantedBefore S T n →
    W.cW * S.sigma (n - 1) ≤
      2 * S.feedback P N1 k n (S.tB n) +
        ∑ j ∈ Finset.Icc 1 n, S.ramp P N1 k j (S.tB n) * S.Omega j (S.tB n) ∧
    (1 / 3 - ε) * S.sigma (n - 1) ≤
      2 * S.feedback P N1 k n (S.tB n) +
        ∑ j ∈ Finset.Icc 1 n, S.ramp P N1 k j (S.tB n) * S.Omega j (S.tB n)

/-- The ramp-up bounds of Lemma S for the stages planted before `T`. -/
@[expose] def RampUpBoundsUpTo (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (T : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → PlantedBefore S T m → ∀ t ∈ Icc (S.tIn m) (S.tIn m + (S.Gam P N1 k m)⁻¹),
    S.Theta m t < 0 ∧ |S.Theta m t| ≤ Real.exp (1 + ε) * |thetaSeed P N1 k m| ∧
    |S.Omega m t| ≤ (1 + ε) * (N P N1 m / S.sigma (m - 1)) * |S.Theta m t|

/-- Lemma S (b), the timeline, for the stages planted before `T`. -/
@[expose] def TimelineUpTo (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (T : ℝ) : Prop :=
  S.tIn 1 = 1 ∧
  (∀ m : ℕ, 1 ≤ m → PlantedBefore S T m →
    S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧ S.tB m = S.tIn (m + 1) ∧
    0 < S.Gam P N1 k m ∧ 0 < SkeletonReadout.Lam P N1 k m ∧
    S.tOne m = S.tA m + (S.Gam P N1 k m)⁻¹ ∧
    S.tB m = S.tOne m + (S.Gam P N1 k m)⁻¹ * (1 + (SkeletonReadout.Lam P N1 k m)⁻¹)) ∧
  (PlantedBefore S T 1 → S.tA 1 = 1 + logGain P N1 k 1 / S.Gam P N1 k 1) ∧
  (∀ m : ℕ, 2 ≤ m → PlantedBefore S T m →
    (Window.relTol ε).MemScaled (logGain P N1 k m / S.Gam P N1 k m) (S.tA m - S.tIn m) ∧
    S.tIn (m + 1) - S.tIn m ≤ W.CS / S.sigma (m - 2))

/-- No growth step fails among the stages planted before `T`. -/
@[expose] def HitsBeforeHorizonUpTo (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (T : ℝ) : Prop :=
  (PlantedBefore S T 1 → S.tA 1 < S.tIn 1 + W.CS * logGain P N1 k 1 / S.Gam P N1 k 1) ∧
  ∀ m : ℕ, 2 ≤ m → PlantedBefore S T m → S.tA m < S.tIn m + W.CS / S.sigma (m - 2)

/-- The loop equations of Lemma S restricted to the times before `T` and the layers planted before
`T`. For each layer it also records that `t_in ≤ T`, the strain below is continuous and `M` solves
`M' = D M` from the identity on `[t_in, T]`. -/
@[expose] def LoopEquationsUpTo (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (T : ℝ) :
    Prop :=
  (∀ j : ℕ, 1 ≤ j → PlantedBefore S T j →
    S.M j (S.tIn j) = ContinuousLinearMap.id ℝ R2 ∧
    (∀ t ∈ Ico (S.tIn j) T,
      HasDerivWithinAt (S.M j) ((S.Dbelow P N1 k j t).comp (S.M j t)) (Ico (S.tIn j) T) t ∧
      S.zeta j t = Mat2.transpose (S.Minv j t) (S.p j) ∧
      HasDerivWithinAt (S.Theta j) (S.acoef P N1 k j t * S.Omega j t) (Ico (S.tIn j) T) t ∧
      HasDerivWithinAt (S.Omega j) (S.bcoef P N1 j t * S.Theta j t) (Ico (S.tIn j) T) t) ∧
    S.Theta j (S.tIn j) = thetaSeed P N1 k j ∧
    S.p j = Mat2.unitAt (S.sTilt P N1 k j) ∧
    (S.tIn j ≤ T ∧
      ContinuousOn (fun t ↦ S.Dbelow P N1 k j t) (Icc (S.tIn j) T) ∧
      ContinuousOn (S.M j) (Icc (S.tIn j) T) ∧
      (∀ t ∈ Ioo (S.tIn j) T, HasDerivAt (S.M j) ((S.Dbelow P N1 k j t).comp (S.M j t)) t) ∧
      S.M j (S.tIn j) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, S.psi t = 0) ∧
  (∀ m : ℕ, 1 ≤ m → PlantedBefore S T m →
    (∀ t ∈ S.Gwin m, S.psidot t = S.feedback P N1 k (m - 1) t) ∧
    (∀ t ∈ S.Blwin m, S.psidot t =
      (1 - S.etaBlend P N1 k m t) * S.feedback P N1 k (m - 1) t +
        S.etaBlend P N1 k m t * S.feedback P N1 k m t) ∧
    (∀ t ∈ S.Swin m, S.psidot t = S.feedback P N1 k m t - S.Zdot P N1 k m t / (S.zeta m t) 1) ∧
    (PlantedBefore S T (m + 1) →
      ∀ t ∈ Icc (S.tB m) (S.tA (m + 1)), S.psidot t = S.feedback P N1 k m t) ∧
    S.sigma m ^ 2 = ‖S.Gbelow P N1 k (m + 1) (S.tB m)‖)

/-- The facts of Lemma S up to time `T`, the thirteen clauses restricted to `T`. -/
structure ReadoutFactsUpTo (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (T : ℝ) : Prop where

  /-- Part (a), the angle `ψ`. -/
  a : StirringAngleSmoothUpTo S T

  /-- Part (c), covectors and amplitudes. -/
  c : CovectorAmplitudeBoundsUpTo W P ε N1 k S T

  /-- Part (d), vorticities and gradient scales. -/
  d : VorticityScaleBoundsUpTo W P ε N1 S T

  /-- Part (e), angles. -/
  e : AngleBoundsUpTo W P ε N1 k S T

  /-- Part (f), flow maps. -/
  f : FlowMapBoundsUpTo W P N1 k S T

  /-- The per-stage landing clauses. -/
  plus : LandingBoundsUpTo W P ε N1 k S T

  /-- Regularity at the junctions. -/
  junctions : JunctionRegularityUpTo P N1 k S T

  /-- The coefficient bounds. -/
  H4 : CoefficientBoundsUpTo W P ε N1 k S T

  /-- The core vorticity at each landing. -/
  witness : CoreVorticityLowerBoundUpTo W P ε N1 k S T

  /-- The ramp-up bounds. -/
  ramp : RampUpBoundsUpTo P ε N1 k S T

  /-- Part (b), the timeline. -/
  b : TimelineUpTo W P ε N1 k S T

  /-- No growth step fails. -/
  nodefault : HitsBeforeHorizonUpTo W P N1 k S T

  /-- The loop equations. -/
  loop : LoopEquationsUpTo P N1 k S T

/-- The base of the induction. Under the standing hypotheses, the model links and an admissible `k`
with its schedule facts, the first stage has no default, (H) holds at stage two and the facts of
Lemma S hold up to `t_in(2)`. -/
@[expose] def InductionBase : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦
    ModelLinks W L P εs →
    KAdmissible P k → ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) 0) ∧
      hypH W L P ε εs N1 k (Protocol.readout W P N1 k) 2 ∧
      ReadoutFactsUpTo W P ε N1 k (Protocol.readout W P N1 k) ((Protocol.readout W P N1 k).tIn 2)

/-- `C m` at every stage `m ≥ 2` under the standing hypotheses, the model links, an admissible `k`
with its schedule facts, setups without default before stage `m`, the hypotheses `hypH` up to
stage `m` and the facts of Lemma S up to `tIn m`. -/
@[expose] def ForallStageUpTo
    (C : StageWindows → StageLetters → DesignParams → ℝ → ℝ → ℝ → (ℕ → ℕ) → ℕ → Prop) : Prop :=
  ForallStanding fun W L P ε εs N1 k ↦
    ModelLinks W L P εs →
    KAdmissible P k → ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
    ∀ m : ℕ, 2 ≤ m →
    (∀ n : ℕ, n + 1 < m →
      Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n)) →
    (∀ n : ℕ, 2 ≤ n → n ≤ m → hypH W L P ε εs N1 k (Protocol.readout W P N1 k) n) →
    ReadoutFactsUpTo W P ε N1 k (Protocol.readout W P N1 k) ((Protocol.readout W P N1 k).tIn m) →
    C W L P ε εs N1 k m

/-- The step of the induction. If the stages before `m` have no default, (H) holds up to stage `m`
and the facts of Lemma S hold up to `t_in(m)`, then stage `m` has no default, (H) holds at stage
`m + 1` and the facts hold up to `t_b(m)`. -/
@[expose] def InductionStep : Prop :=
  ForallStageUpTo fun W L P ε εs N1 k m ↦
    Protocol.StageSetup.NoDefault (Protocol.protocolData W.CS P N1 k).pr
        (Protocol.protocolData W.CS P N1 k).th
        (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)) ∧
      hypH W L P ε εs N1 k (Protocol.readout W P N1 k) (m + 1) ∧
      ReadoutFactsUpTo W P ε N1 k (Protocol.readout W P N1 k) ((Protocol.readout W P N1 k).tB m)

/-- The base and the step give the whole protocol. Under the standing hypotheses, the model links
and an admissible `k` with its schedule facts, no step defaults, (H) holds at every stage `m ≥ 2`
and the facts of Lemma S hold up to every `T < T*`. -/
@[expose] def Induction : Prop :=
  InductionBase → InductionStep →
  ForallStanding fun W L P ε εs N1 k ↦
    ModelLinks W L P εs →
    KAdmissible P k → ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
    Protocol.NoDefaultBranchOf W P N1 k ∧
      (∀ m : ℕ, 2 ≤ m → hypH W L P ε εs N1 k (Protocol.readout W P N1 k) m) ∧
      ∀ T : ℝ, T < (Protocol.readout W P N1 k).Tstar →
        ReadoutFactsUpTo W P ε N1 k (Protocol.readout W P N1 k) T

end StageAnalysis

end AffineCore
