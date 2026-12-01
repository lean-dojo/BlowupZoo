/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Base
public import AffineCore.Assembly.Statement.Fields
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
# The assembled solution

Theorem 7.2 describes the solution assembled from the base and the layers. Part (o) says the sum is
locally finite in time, each layer starts at its planting time, the totals are smooth with the right
symmetries and supports, and they solve the forced Boussinesq system classically with the
Biot-Savart law. Part (a) splits each force into the base force and the forces owned by the layers,
which vanish before planting and are smooth. Part (b) bounds the `C^k` norm of each total force by
the base, the layers that do not control `k` derivatives, and the summable tail `∑ N_m^{-1/2}`. Part
(c) concludes that the forces are admissible smooth forces, odd, supported in a fixed ball and
extendable to `[0, T_*]`, with the weighted norms `XqNormST` controlled.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore

open BoussinesqBlowup

namespace Assembly

/-- The space-time norm of order `q` on `I`: the supremum over `a + r ≤ q` and `t ∈ I` of the sum of
the `C^r` norm, the `W^{r,1}` norm and the moment norm of the `a`-th time derivative. -/
@[expose] def XqNormST (I : Set ℝ) (q : ℕ) (h : ℝ → R2 → ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℕ) (r : ℕ) (_ : a + r ≤ q) (t : ℝ) (_ : t ∈ I),
    (cnorm r (Planar.mixedPartial a [] h t) +
      ENNReal.ofReal (Planar.sobolevW1 r (Planar.mixedPartial a [] h t)) +
      ENNReal.ofReal (Planar.momentNorm r (Planar.mixedPartial a [] h t)))

/-- The constant `(r + 2 choose 2) π R^2 (1 + max(1, R)^r)` that bounds the Sobolev and moment parts
of `XqNormST` by the `C^r` norm for functions supported in the ball of radius `R`. -/
@[expose] def CMconst (r : ℕ) (R : ℝ) : ℝ :=
  (Nat.choose (r + 2) 2 : ℝ) * Real.pi * R ^ 2 * (1 + (max 1 R) ^ r)

/-- Theorem 7.2(o): only finitely many layers are nonzero on each `[0, τ]` with `τ < T_*`, each
layer vanishes before its planting time, and the totals are smooth, the temperature odd and the
stream function even, supported in the ball of radius `R_H`, and form a classical solution of the
forced Boussinesq system with the Biot-Savart law, zero mean vorticity and an even pressure
normalised at the origin and constant far out. -/
@[expose]
def AssembledSolution (P : DesignParams) (S : SkeletonReadout) (θL ψL : ℕ → ℝ → R2 → ℝ) : Prop :=
  (∀ τ : ℝ, τ < S.Tstar → ∃ M : ℕ, ∀ m : ℕ, M < m → ∀ t ∈ Icc 0 τ, ∀ x : R2,
    θL m t x = 0 ∧ ψL m t x = 0) ∧
  (∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, t ≤ S.tIn m → ∀ x : R2, θL m t x = 0 ∧ ψL m t x = 0) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Fields.thetaTot P S θL z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Fields.PsiTot P S ψL z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) ∧
  Planar.OddOn (Ico 0 S.Tstar) (Fields.thetaTot P S θL) ∧
  (∀ t ∈ Ico 0 S.Tstar, tsupport (Fields.thetaTot P S θL t) ⊆
    Metric.ball (0 : R2) P.R0 ∪ Metric.closedBall (0 : R2) (1 / 4)) ∧
  Metric.ball (0 : R2) P.R0 ∪ Metric.closedBall (0 : R2) (1 / 4) ⊆ Metric.ball (0 : R2) P.RH ∧
  Planar.EvenOn (Ico 0 S.Tstar) (Fields.PsiTot P S ψL) ∧
  (∀ t ∈ Ico 0 S.Tstar, tsupport (Fields.PsiTot P S ψL t) ⊆ Metric.ball (0 : R2) P.RH) ∧
  Planar.SubstData (Ico 0 S.Tstar) P.phi0 (Fields.thetaTot P S θL) (Fields.PsiTot P S ψL) P.RH ∧
  ClassicalBoussinesq 1 S.Tstar (Fields.thetaTot P S θL) (Fields.pressure P S θL ψL)
    (Fields.uTot P S ψL) (Fields.forceU P S θL ψL) (Fields.forceTheta P S θL ψL) ∧
  (∀ t ∈ Ico 0 S.Tstar,
    ContDiff ℝ ∞ (Fields.thetaTot P S θL t) ∧ ContDiff ℝ ∞ (Fields.PsiTot P S ψL t) ∧
    Differentiable ℝ (Fields.uTot P S ψL t) ∧ Differentiable ℝ (Fields.omegaTot P S ψL t) ∧
    Differentiable ℝ (Fields.forceU P S θL ψL t) ∧
    (∀ x : R2, DifferentiableWithinAt ℝ (fun τ ↦ Fields.omegaTot P S ψL τ x) (Ici 0) t) ∧
    (∀ x : R2, Fields.omegaTot P S ψL t x = curl2 (Fields.uTot P S ψL t) x) ∧
    (∀ x : R2, pdt (Fields.omegaTot P S ψL) t x +
        advect (Fields.uTot P S ψL t) (Fields.omegaTot P S ψL t) x =
      pd 0 (Fields.thetaTot P S θL t) x + curl2 (Fields.forceU P S θL ψL t) x) ∧
    Differentiable ℝ (newtonPotential (curl2 (Fields.uTot P S ψL t))) ∧
    (∀ x : R2, Fields.uTot P S ψL t x = biotSavart (curl2 (Fields.uTot P S ψL t)) x) ∧
    Integrable (Fields.omegaTot P S ψL t) ∧ ∫ x, Fields.omegaTot P S ψL t x = 0 ∧
    Fields.pressure P S θL ψL t 0 = 0 ∧
    (∀ x y : R2, P.RH < ‖x‖ → P.RH < ‖y‖ →
      Fields.pressure P S θL ψL t x = Fields.pressure P S θL ψL t y)) ∧
  Planar.EvenOn (Ico 0 S.Tstar) (Fields.pressure P S θL ψL) ∧
  (∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, P.RH < ‖x‖ → Fields.uTot P S ψL t x = 0)

/-- Theorem 7.2(a): each total force is the base force plus the sum of the forces owned by the
layers, the layer forces vanish before planting and beyond some stage on each `[0, τ]`, the
vorticity forces of the layers are even with zero integral, and all base and layer forces are smooth
with finite `C^j` norms. -/
@[expose]
def ForceSplitting (P : DesignParams) (S : SkeletonReadout) (θL ψL : ℕ → ℝ → R2 → ℝ) : Prop :=
  (∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
    Fields.forceTheta P S θL ψL t x =
      forceThetaBase P S t x + Fields.layerSum (Fields.forceThetaLayer P S θL ψL) t x ∧
    Fields.forceOmega P S θL ψL t x =
      forceOmegaBase P S t x + Fields.layerSum (Fields.forceOmegaLayer P S θL ψL) t x ∧
    ∀ i : Fin 2, (Fields.forceU P S θL ψL t x) i =
      (forceUBase P S t x) i +
        Fields.layerSum (fun m τ y ↦ (Fields.forceULayer P S θL ψL m τ y) i) t x) ∧
  (∀ τ : ℝ, τ < S.Tstar → ∃ M : ℕ, ∀ m : ℕ, M < m → ∀ t ∈ Icc 0 τ, ∀ x : R2,
    Fields.forceThetaLayer P S θL ψL m t x = 0 ∧ Fields.forceOmegaLayer P S θL ψL m t x = 0 ∧
    Fields.forceULayer P S θL ψL m t x = 0) ∧
  (∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 S.Tstar, t ≤ S.tIn m → ∀ x : R2,
    Fields.forceThetaLayer P S θL ψL m t x = 0 ∧ Fields.forceOmegaLayer P S θL ψL m t x = 0 ∧
    Fields.forceULayer P S θL ψL m t x = 0) ∧
  (∀ m : ℕ, 1 ≤ m →
    Planar.EvenOn (Ico 0 S.Tstar) (Fields.forceOmegaLayer P S θL ψL m) ∧
    ∀ t ∈ Ico 0 S.Tstar, Integrable (Fields.forceOmegaLayer P S θL ψL m t) ∧
      ∫ x, Fields.forceOmegaLayer P S θL ψL m t x = 0) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ forceThetaBase P S z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ forceOmegaBase P S z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) ∧
  (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (forceUBase P S z.1 z.2) i)
    (Ico 0 S.Tstar ×ˢ univ)) ∧
  (∀ j : ℕ,
    Planar.cnormST (Ico 0 S.Tstar) j (forceThetaBase P S) < (⊤ : ℝ≥0∞) ∧
    Planar.cnormST (Ico 0 S.Tstar) j (forceOmegaBase P S) < (⊤ : ℝ≥0∞) ∧
    ∀ i : Fin 2, Planar.cnormST (Ico 0 S.Tstar) j (fun t x ↦ (forceUBase P S t x) i) < (⊤ : ℝ≥0∞)) ∧
  (∀ m : ℕ, 1 ≤ m →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Fields.forceThetaLayer P S θL ψL m z.1 z.2)
      (Ico 0 S.Tstar ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Fields.forceOmegaLayer P S θL ψL m z.1 z.2)
      (Ico 0 S.Tstar ×ˢ univ) ∧
    ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Fields.forceULayer P S θL ψL m z.1 z.2) i)
      (Ico 0 S.Tstar ×ˢ univ)) ∧
  (∀ m : ℕ, 1 ≤ m → ∀ j : ℕ,
    Planar.cnormST (Ico 0 S.Tstar) j (Fields.forceThetaLayer P S θL ψL m) < (⊤ : ℝ≥0∞) ∧
    Planar.cnormST (Ico 0 S.Tstar) j (Fields.forceOmegaLayer P S θL ψL m) < (⊤ : ℝ≥0∞) ∧
    ∀ i : Fin 2,
      Planar.cnormST (Ico 0 S.Tstar) j (fun t x ↦ (Fields.forceULayer P S θL ψL m t x) i) <
        (⊤ : ℝ≥0∞))

/-- Display (9) at order `k'`: the `C^{k'}` norm of the temperature force and of each velocity force
component is at most that of the base, plus the layers with `k_m < k'`, plus the tail `∑_m
N_m^{-1/2}`. -/
@[expose] def ForceNormHeadTail (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (θL ψL : ℕ → ℝ → R2 → ℝ) (k' : ℕ) : Prop :=
  Planar.cnormST (Ico 0 S.Tstar) k' (Fields.forceTheta P S θL ψL) ≤
    Planar.cnormST (Ico 0 S.Tstar) k' (forceThetaBase P S) +
      (∑' m : ℕ, if 1 ≤ m ∧ k m < k' then
        Planar.cnormST (Ico 0 S.Tstar) k' (Fields.forceThetaLayer P S θL ψL m) else 0) +
      (∑' m : ℕ, if 1 ≤ m then ENNReal.ofReal (N P N1 m ^ (-(1 / 2 : ℝ))) else 0) ∧
  ∀ i : Fin 2,
    Planar.cnormST (Ico 0 S.Tstar) k' (fun t x ↦ (Fields.forceU P S θL ψL t x) i) ≤
      Planar.cnormST (Ico 0 S.Tstar) k' (fun t x ↦ (forceUBase P S t x) i) +
        (∑' m : ℕ, if 1 ≤ m ∧ k m < k' then
          Planar.cnormST (Ico 0 S.Tstar) k' (fun t x ↦
              (Fields.forceULayer P S θL ψL m t x) i) else 0) +
        (∑' m : ℕ, if 1 ≤ m then ENNReal.ofReal (N P N1 m ^ (-(1 / 2 : ℝ))) else 0)

/-- Theorem 7.2(b): the tail `∑_m N_m^{-1/2}` is finite, and at every order the head and tail bounds
of display (9) hold for the temperature, velocity and vorticity forces with finite right sides. -/
@[expose] def ForceNormBounds (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (θL ψL : ℕ → ℝ → R2 → ℝ) : Prop :=
  (∑' m : ℕ, if 1 ≤ m then ENNReal.ofReal (N P N1 m ^ (-(1 / 2 : ℝ))) else 0) < (⊤ : ℝ≥0∞) ∧
  ∀ k' : ℕ,
    ForceNormHeadTail P N1 k S θL ψL k' ∧
    Planar.cnormST (Ico 0 S.Tstar) k' (forceThetaBase P S) +
        (∑' m : ℕ, if 1 ≤ m ∧ k m < k' then
          Planar.cnormST (Ico 0 S.Tstar) k' (Fields.forceThetaLayer P S θL ψL m) else 0) <
              (⊤ : ℝ≥0∞) ∧
    (∀ i : Fin 2,
      Planar.cnormST (Ico 0 S.Tstar) k' (fun t x ↦ (forceUBase P S t x) i) +
        (∑' m : ℕ, if 1 ≤ m ∧ k m < k' then
          Planar.cnormST (Ico 0 S.Tstar) k' (fun t x ↦ (Fields.forceULayer P S θL ψL m t x) i)
          else 0) < (⊤ : ℝ≥0∞)) ∧
    Planar.cnormST (Ico 0 S.Tstar) k' (Fields.forceOmega P S θL ψL) ≤
      Planar.cnormST (Ico 0 S.Tstar) k' (forceOmegaBase P S) +
        (∑' m : ℕ, if 1 ≤ m ∧ k m < k' + 1 then
          Planar.cnormST (Ico 0 S.Tstar) k' (Fields.forceOmegaLayer P S θL ψL m) else 0) +
        2 * (∑' m : ℕ, if 1 ≤ m then ENNReal.ofReal (N P N1 m ^ (-(1 / 2 : ℝ))) else 0) ∧
    Planar.cnormST (Ico 0 S.Tstar) k' (forceOmegaBase P S) +
        (∑' m : ℕ, if 1 ≤ m ∧ k m < k' + 1 then
          Planar.cnormST (Ico 0 S.Tstar) k' (Fields.forceOmegaLayer P S θL ψL m) else 0) <
              (⊤ : ℝ≥0∞)

/-- Theorem 7.2(c): the temperature and velocity forces are admissible smooth forces on `[0, T_*)`,
odd, supported in the closed ball of radius `R_H` inside the ball of radius `R_F`, extend smoothly
to `[0, T_*]` with the same symmetries and supports, and have finite `XqNormST` norms controlled by
their `C^q` norms. -/
@[expose]
def ForcesAdmissible (P : DesignParams) (S : SkeletonReadout) (θL ψL : ℕ → ℝ → R2 → ℝ) : Prop :=
  SmoothForce S.Tstar (fun z : ℝ × R2 ↦ Fields.forceTheta P S θL ψL z.1 z.2) ∧
  (∀ i : Fin 2, SmoothForce S.Tstar (fun z : ℝ × R2 ↦ (Fields.forceU P S θL ψL z.1 z.2) i)) ∧
  Planar.OddOn (Ico 0 S.Tstar) (Fields.forceTheta P S θL ψL) ∧
  (∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, Fields.forceU P S θL ψL t (-x) = -Fields.forceU P S θL ψL t x) ∧
  (∀ t ∈ Ico 0 S.Tstar,
    tsupport (Fields.forceTheta P S θL ψL t) ⊆ Metric.closedBall (0 : R2) P.RH ∧
    tsupport (Fields.forceU P S θL ψL t) ⊆ Metric.closedBall (0 : R2) P.RH) ∧
  Metric.closedBall (0 : R2) P.RH ⊆ Metric.ball (0 : R2) P.RF ∧
  (∃ gth : ℝ → R2 → ℝ, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gth z.1 z.2) (Icc 0 S.Tstar ×ˢ univ) ∧
    ∃ gu : ℝ → R2 → R2,
      (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (gu z.1 z.2) i) (Icc 0 S.Tstar ×ˢ univ)) ∧
    ∃ gE : ℝ → R2 → ℝ, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gE z.1 z.2) (Icc 0 S.Tstar ×ˢ univ) ∧
    (∀ t ∈ Ico 0 S.Tstar, gth t = Fields.forceTheta P S θL ψL t ∧ gu t = Fields.forceU P S θL ψL t ∧
      gE t = Fields.forceOmega P S θL ψL t) ∧
    (∀ t ∈ Icc 0 S.Tstar,
      (∀ x : R2, gth t (-x) = -gth t x ∧ gu t (-x) = -gu t x ∧ gE t (-x) = gE t x) ∧
      tsupport (gth t) ⊆ Metric.closedBall (0 : R2) P.RH ∧
      tsupport (gu t) ⊆ Metric.closedBall (0 : R2) P.RH ∧
      (∀ x : R2, curl2 (gu t) x = gE t x) ∧
      Integrable (gE t) ∧ ∫ x, gE t x = 0)) ∧
  (∀ q : ℕ,
    (XqNormST (Ico 0 S.Tstar) q (Fields.forceTheta P S θL ψL) ≤
        (1 + ENNReal.ofReal (CMconst q P.RH)) *
          Planar.cnormST (Ico 0 S.Tstar) q (Fields.forceTheta P S θL ψL) ∧
      Planar.cnormST (Ico 0 S.Tstar) q (Fields.forceTheta P S θL ψL) < (⊤ : ℝ≥0∞)) ∧
    ∀ i : Fin 2,
      XqNormST (Ico 0 S.Tstar) q (fun t x ↦ (Fields.forceU P S θL ψL t x) i) ≤
        (1 + ENNReal.ofReal (CMconst q P.RH)) *
          Planar.cnormST (Ico 0 S.Tstar) q (fun t x ↦ (Fields.forceU P S θL ψL t x) i) ∧
      Planar.cnormST (Ico 0 S.Tstar) q (fun t x ↦ (Fields.forceU P S θL ψL t x) i) < (⊤ : ℝ≥0∞))

/-- Part (o) holds for every readout satisfying `StdHypFull` and layer fields in `LayersOf`. -/
@[expose] def AssembledSolutionStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypFull W A C P B ε N1 k S →
      ∀ θL ψL : ℕ → ℝ → R2 → ℝ, Fields.LayersOf W P ε N1 k S θL ψL → AssembledSolution P S θL ψL

/-- Part (a) holds for every readout satisfying `StdHypFull` and layer fields in `LayersOf`. -/
@[expose] def ForceSplittingStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypFull W A C P B ε N1 k S →
      ∀ θL ψL : ℕ → ℝ → R2 → ℝ, Fields.LayersOf W P ε N1 k S θL ψL → ForceSplitting P S θL ψL

/-- Part (b) holds for every readout satisfying `StdHypFull` and layer fields in `LayersOf`. -/
@[expose] def ForceNormBoundsStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypFull W A C P B ε N1 k S →
      ∀ θL ψL : ℕ → ℝ → R2 → ℝ, Fields.LayersOf W P ε N1 k S θL ψL → ForceNormBounds P N1 k S θL ψL

/-- Part (c) holds for every readout satisfying `StdHypFull` and layer fields in `LayersOf`. -/
@[expose] def ForcesAdmissibleStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypFull W A C P B ε N1 k S →
      ∀ θL ψL : ℕ → ℝ → R2 → ℝ, Fields.LayersOf W P ε N1 k S θL ψL → ForcesAdmissible P S θL ψL

/-- Theorem 7.2, parts (o), (a), (b) and (c). -/
@[expose] def AssemblyFacts (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (θL ψL : ℕ → ℝ → R2 → ℝ) : Prop :=
  AssembledSolution P S θL ψL ∧ ForceSplitting P S θL ψL ∧ ForceNormBounds P N1 k S θL ψL ∧
    ForcesAdmissible P S θL ψL

/-- Theorem 7.2 holds for every readout satisfying `StdHypFull` and layer fields in `LayersOf`. -/
@[expose] def AssemblyFactsStatement : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypFull W A C P B ε N1 k S →
      ∀ θL ψL : ℕ → ℝ → R2 → ℝ, Fields.LayersOf W P ε N1 k S θL ψL → AssemblyFacts P N1 k S θL ψL

end Assembly

end AffineCore
