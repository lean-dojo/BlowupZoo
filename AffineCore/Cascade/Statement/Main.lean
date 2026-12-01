/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Main
import AffineCore.Design.Statement.Schedule
import AffineCore.Design.Statement.Readout
import AffineCore.Design.Statement.StageAnalysis
import AffineCore.Gauge.Statement.StdHyp
import AffineCore.Design.Statement.Profiles
import AffineCore.Design.Statement.TwoScale
import AffineCore.Design.Statement.Planar
import AffineCore.Design.Statement.CascadeClasses
import AffineCore.Cascade.Statement.Hypotheses
import AffineCore.Design.Statement.Protocol.Mat2
import AffineCore.Cascade.Statement.ClassAlgebra
import AffineCore.Cascade.Statement.LevelOps
import AffineCore.Cascade.Statement.Levels
import AffineCore.Cascade.Statement.Induction
public import AffineCore.Cascade.Statement.Composition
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The cascade lemma, Lemma 5.3

`CascadeLemma` is Lemma 5.3 of the manuscript at stage `m`. Under the cascade hypotheses, with the
master thresholds `masterK` in (H0'), and for levels in the `LevelSetting` of the layer, it has
three parts. Part (i), `CascadeLemmaI`, says that the layer fields are smooth, zero before the
planting time and outside the tube, odd or even in `x`, supported in the ball of radius `1/4`, with
vorticity of mean zero and finite `C^k` norms, that the forces of the layer have the same
properties, and that they are the residuals the layer adds to the equations on its background. Part
(ii), `CascadeLemmaIi`, is exactness on the core: on the flat core intersected with the cell the
layer temperature is `ρ_m Θ_m N_m ⟨ζ_m, x⟩`, the velocity is the shear `ρ_m Ω_m ⟨ζ̂_m, x⟩ ζ̂_m^⊥`
and the vorticity is the constant `ρ_m Ω_m`. Part (iii), `CascadeLemmaIii`, bounds the `C^k` norm
of the temperature force plus that of either component of the velocity force by `N_m^(-1/2)` for
every `k ≤ k_m`.

The `_closed` forms hold beyond a threshold for `N1` once the cascade letter satisfies
`2^10 C_Θ² ≤ c_K`. `CascadeHypH6AffineOfBelow` derives the affine background (H6) of stage `m`
from the base and from part (ii) of the lower layers, and `OrderChoiceStatement` is Lemma 5.9, the
choice of the number `k_m` of controlled derivatives from the master thresholds.

## How it works

We follow the high-order correction strategy of Córdoba and Martínez-Zoroa, which Alpöge and
Buckmaster carry over to the two Boussinesq equations. A layer is the sum of the levels `0, …, J`
with `J = 2 k_m + 8`: level zero is the planted wave `PΘ(t) F(s) f(a/ℓ)` with its vorticity part,
and level `n ≥ 1` solves the forced amplitude system `y' = [[0, â], [b̂, 0]] y + f` driven by what
the lower levels leave in the equations. Proposition 5.7 bounds level `n` by a constant times
`Y* δ^n`, with `Y*` the amplitude bound and `δ = Π_m^5 N_m^(-7/8)` the level gain. By Lemma 5.5 the
forces of the layer are then the ramp residual of level zero, small because the amplitude is still
at its seed size `N_m^(-k_m-6)` while the ramp climbs, the phase means of the sources up to level
`J`, and the sources of the levels above `J`, which carry `δ^(J+1)`. Lemma 5.8 (b) moves these
bounds to space at the cost of a factor `𝔛_n N_m Π_m²` per derivative, and with the bound on
`Planar.Rc` for the velocity force this gives part (iii) (`cascadeLemma_iii_closed`). Part (ii)
holds because level zero has the exact linear and shear form where `F(s) = s` and `f = 1`
(`TwoScale.LevelZeroShearStatement`) and the levels from one on vanish on the flat core
(`LevelFlatnessStatement`). Since `k_m` tends to infinity (`OrderChoiceStatement`), each derivative
of the layer forces is at most `N_m^(-1/2)` from some stage on, which is what lets the forces of all
the layers add up to a smooth force (`Assembly.ForcesAdmissibleStatement`).

## References

* D. Córdoba and L. Martínez-Zoroa, *Finite time singularities of smooth solutions for the 2D
  incompressible porous media (IPM) equation with a smooth source*,
  [arXiv:2410.22920v3](https://arxiv.org/abs/2410.22920v3).
  Section 1.2.4: the new layer is `S(f)` plus the terms `S(F_{j,bad})`, each the first order
  solution operator applied to the part of the previous error too large to go into the source,
  until that part is small enough; Section 1.2.2: the approximation order tends to infinity with
  the frequency, so that the source is smooth.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff ENNReal

namespace AffineCore

open BoussinesqBlowup CascadeClasses

namespace Cascade

namespace LevelTableCoeffs

/-- The largest table entry `calC n r + calCp n r + frakS n r + calC n 0` over the levels
`n < 4k + 21` and the orders `r ≤ k`. -/
@[expose] def calM (LC : LevelTableCoeffs) (k : ℕ) : ℝ :=
  (Finset.range (4 * k + 21)).sup' (by simp) fun n ↦
    (Finset.range (k + 1)).sup' (by simp) fun r ↦
      LC.calC n r + LC.calCp n r + LC.frakS n r + LC.calC n 0

/-- Every entry of the table is at most its maximum: for the levels `n < 4k + 21` and the orders
`r < k + 1`, `calC n r + calCp n r + frakS n r + calC n 0 ≤ calM k`. -/
theorem term_le_calM (LC : LevelTableCoeffs) {k n r : ℕ} (hn : n < 4 * k + 21)
    (hr : r < k + 1) : LC.calC n r + LC.calCp n r + LC.frakS n r + LC.calC n 0 ≤ LC.calM k := by
  unfold LevelTableCoeffs.calM
  exact (Finset.le_sup' (fun r ↦ LC.calC n r + LC.calCp n r + LC.frakS n r + LC.calC n 0)
    (Finset.mem_range.2 hr)).trans
    (Finset.le_sup' (fun n ↦ (Finset.range (k + 1)).sup' (by simp)
      fun r ↦ LC.calC n r + LC.calCp n r + LC.frakS n r + LC.calC n 0)
      (Finset.mem_range.2 hn))

/-- The table maximum `calM k` is nonnegative when the order zero entries `E0` are: its entry at
`n = r = 0` is `calC 0 0 + calC 0 0 = 2 E0 0`. -/
theorem calM_nonneg {LC : LevelTableCoeffs} (hE : ∀ r : ℕ, 0 ≤ LC.E0 r) (k : ℕ) :
    0 ≤ LC.calM k := by
  have h := LC.term_le_calM (k := k) (n := 0) (r := 0) (by omega) (by omega)
  have h0 : LC.calC 0 0 = LC.E0 0 := rfl
  have h1 : LC.calCp 0 0 = 0 := rfl
  have h2 : LC.frakS 0 0 = 0 := rfl
  linarith [hE 0]

end LevelTableCoeffs

/-- The master threshold `K_k`, the largest over `k' ≤ k` of
`K₀ (1 + CRc k') max(1, 𝔛_{k'})^{k'} (1 + rfrak k') (1 + calM k')`. Stage `m` controls the largest
number `k ≤ Q_m/120` of derivatives with `K_k ≤ log N_m` (`kOfMaster`). -/
@[expose] def masterK (K0 : ℝ) (CRc Cbar rfrak : ℕ → ℝ) (LC : LevelTableCoeffs) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' (by simp) fun k' ↦
    K0 * (1 + CRc k') * (max 1 (frakX Cbar k')) ^ k' * (1 + rfrak k') * (1 + LC.calM k')

/-- For nonnegative `K₀`, `CRc`, `rfrak` and table coefficients the master thresholds increase in
`k`, and when `K₀ ≥ 1` they dominate `1 + CRc k`. -/
@[expose] def MasterKIndependent : Prop :=
  ∀ (K0 : ℝ) (CRc Cbar rfrak : ℕ → ℝ) (LC : LevelTableCoeffs), 0 ≤ K0 → (∀ k : ℕ, 0 ≤ CRc k) →
    (∀ k : ℕ, 0 ≤ rfrak k) → LC.CoeffsNonneg →
    Monotone (masterK K0 CRc Cbar rfrak LC) ∧
      (1 ≤ K0 → ∀ k : ℕ, 1 + CRc k ≤ masterK K0 CRc Cbar rfrak LC k)

/-- The layer temperature and stream function are smooth on `[0, T*) × ℝ²`, vanish up to the
planting time, and vanish outside the tube. -/
@[expose]
def cascadeLemma_i_reg (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  let θ := layerTheta P N1 k S m Y
  let ψ := layerPsi P N1 k S m L Y
  let Tslab : Set ℝ := Ico 0 S.Tstar
  ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θ z.1 z.2) (Tslab ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ψ z.1 z.2) (Tslab ×ˢ univ) ∧
      (∀ t : ℝ, t ≤ S.tIn m → ∀ x : R2, θ t x = 0 ∧ ψ t x = 0) ∧
        ∀ t ∈ Tslab, ∀ x : R2, x ∉ TwoScale.tube (S.Minv m t) (ell P N1 m) → θ t x = 0 ∧ ψ t x = 0

/-- The layer temperature is odd in `x`, and its stream function and vorticity are even. -/
@[expose]
def cascadeLemma_i_par (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  Planar.OddOn (Ico 0 S.Tstar) (layerTheta P N1 k S m Y) ∧
    Planar.EvenOn (Ico 0 S.Tstar) (layerPsi P N1 k S m L Y) ∧
      Planar.EvenOn (Ico 0 S.Tstar) (layerOmega P N1 k S m L Y)

/-- At every time the layer vorticity is integrable with integral zero. -/
@[expose]
def cascadeLemma_i_mean (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  ∀ t ∈ Ico 0 S.Tstar,
    Integrable (layerOmega P N1 k S m L Y t) ∧ ∫ x, layerOmega P N1 k S m L Y t x = 0

/-- On the window the tube lies in the ball of radius `1/4`, and at every time the supports of the
layer temperature and stream function lie in that ball. -/
@[expose]
def cascadeLemma_i_geom (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  (∀ t ∈ S.Iwin m, TwoScale.tube (S.Minv m t) (ell P N1 m) ⊆ Metric.closedBall (0 : R2) (1 / 4)) ∧
    ∀ t ∈ Ico 0 S.Tstar, tsupport (layerTheta P N1 k S m Y t) ⊆ Metric.closedBall (0 : R2) (1 / 4) ∧
      tsupport (layerPsi P N1 k S m L Y t) ⊆ Metric.closedBall (0 : R2) (1 / 4)

/-- For every bound `B` on the profile `F`, the layer temperature is at most `2 B θ*_m` in absolute
value. -/
@[expose] def cascadeLemma_i_sup (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ)
    (_L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  ∀ B : ℝ, (∀ s : ℝ, |P.F s| ≤ B) →
    ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, |layerTheta P N1 k S m Y t x| ≤ 2 * B * thetaStar P N1 W.CTheta m

/-- The layer temperature and stream function have finite space-time `C^k` norms for `k ≤ k_m`. -/
@[expose]
def cascadeLemma_i_bdd_upto (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  ∀ kk : ℕ, kk ≤ k m → Planar.cnormST (Ico 0 S.Tstar) kk (layerTheta P N1 k S m Y) < ⊤ ∧
    Planar.cnormST (Ico 0 S.Tstar) kk (layerPsi P N1 k S m L Y) < ⊤

/-- The layer temperature and stream function have finite space-time `C^k` norms for every `k`. -/
@[expose]
def cascadeLemma_i_bdd (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  ∀ kk : ℕ, Planar.cnormST (Ico 0 S.Tstar) kk (layerTheta P N1 k S m Y) < ⊤ ∧
    Planar.cnormST (Ico 0 S.Tstar) kk (layerPsi P N1 k S m L Y) < ⊤

/-- The temperature force, the vorticity residual and the velocity force of the layer are smooth on
`[0, T*) × ℝ²` and vanish up to the planting time. -/
@[expose]
def cascadeLemma_i_forces_reg (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  let fθ := layerFTheta P N1 k S m L Y
  let E := layerE P N1 k S m L Y
  let fu := layerFu P N1 k S m L Y
  let Tslab : Set ℝ := Ico 0 S.Tstar
  ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ fθ z.1 z.2) (Tslab ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ E z.1 z.2) (Tslab ×ˢ univ) ∧
    (∀ j : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ fu z.1 z.2 j) (Tslab ×ˢ univ)) ∧
      ∀ t : ℝ, t ≤ S.tIn m → ∀ x : R2, fθ t x = 0 ∧ E t x = 0 ∧ fu t x = 0

/-- The temperature force and the vorticity residual vanish outside the tube, and their supports lie
in the ball of radius `1/4`. -/
@[expose]
def cascadeLemma_i_forces_supp (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  (∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, x ∉ TwoScale.tube (S.Minv m t) (ell P N1 m) →
      layerFTheta P N1 k S m L Y t x = 0 ∧ layerE P N1 k S m L Y t x = 0) ∧
    ∀ t ∈ Ico 0 S.Tstar, tsupport (layerFTheta P N1 k S m L Y t) ⊆
      Metric.closedBall (0 : R2) (1 / 4) ∧
      tsupport (layerE P N1 k S m L Y t) ⊆ Metric.closedBall (0 : R2) (1 / 4)

/-- The temperature force and the velocity force are odd in `x`, and the vorticity residual is
even. -/
@[expose]
def cascadeLemma_i_forces_par (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  Planar.OddOn (Ico 0 S.Tstar) (layerFTheta P N1 k S m L Y) ∧
    (∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, layerFu P N1 k S m L Y t (-x) = -layerFu P N1 k S m L Y t x) ∧
      Planar.EvenOn (Ico 0 S.Tstar) (layerE P N1 k S m L Y)

/-- At every time the vorticity residual is integrable with integral zero. -/
@[expose]
def cascadeLemma_i_forces_mean (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  ∀ t ∈ Ico 0 S.Tstar, Integrable (layerE P N1 k S m L Y t) ∧ ∫ x, layerE P N1 k S m L Y t x = 0

/-- The forces of the layer have finite space-time `C^k` norms for `k ≤ k_m`. -/
@[expose] def cascadeLemma_i_forces_bdd_upto (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  ∀ kk : ℕ, kk ≤ k m → Planar.cnormST (Ico 0 S.Tstar) kk (layerFTheta P N1 k S m L Y) < ⊤ ∧
    Planar.cnormST (Ico 0 S.Tstar) kk (layerE P N1 k S m L Y) < ⊤ ∧
      ∀ j : Fin 2, Planar.cnormST (Ico 0 S.Tstar) kk (fun t x ↦ layerFu P N1 k S m L Y t x j) < ⊤

/-- The forces of the layer have finite space-time `C^k` norms for every `k`. -/
@[expose]
def cascadeLemma_i_forces_bdd (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  ∀ kk : ℕ, Planar.cnormST (Ico 0 S.Tstar) kk (layerFTheta P N1 k S m L Y) < ⊤ ∧
    Planar.cnormST (Ico 0 S.Tstar) kk (layerE P N1 k S m L Y) < ⊤ ∧
      ∀ j : Fin 2, Planar.cnormST (Ico 0 S.Tstar) kk (fun t x ↦ layerFu P N1 k S m L Y t x j) < ⊤

/-- The properties of the forces in part (i): regularity, support, parity, mean and finite norms. -/
@[expose]
def cascadeLemma_i_forces (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  cascadeLemma_i_forces_reg P N1 k S m L Y ∧ cascadeLemma_i_forces_supp P N1 k S m L Y ∧
    cascadeLemma_i_forces_par P N1 k S m L Y ∧ cascadeLemma_i_forces_mean P N1 k S m L Y ∧
      cascadeLemma_i_forces_bdd_upto P N1 k S m L Y ∧ cascadeLemma_i_forces_bdd P N1 k S m L Y

/-- The forces are what the layer adds to the residuals on the background `(Θ_b, Ψ_b)`: the
temperature force is `Planar.ownedTheta`, the residual of background plus layer minus that of the
background, the vorticity residual is `Planar.ownedOmega`, and the velocity force is `Planar.Rc` of
it. -/
@[expose]
def cascadeLemma_i_owned (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
    layerFTheta P N1 k S m L Y t x
        = Planar.ownedTheta Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x ∧
      layerE P N1 k S m L Y t x
        = Planar.ownedOmega Θb Ψb (layerTheta P N1 k S m Y) (layerPsi P N1 k S m L Y) t x ∧
      layerFu P N1 k S m L Y t x
        = Planar.Rc P.phi0 (Planar.ownedOmega Θb Ψb (layerTheta P N1 k S m Y)
          (layerPsi P N1 k S m L Y) t) x

/-- Part (i) of Lemma 5.3: regularity, parity, mean, support, the sup bound and finite norms of the
layer, the properties of its forces, and the forces as owned residuals. -/
@[expose] def CascadeLemmaI (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ)
    (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  cascadeLemma_i_reg P N1 k S m L Y ∧ cascadeLemma_i_par P N1 k S m L Y ∧
    cascadeLemma_i_mean P N1 k S m L Y ∧ cascadeLemma_i_geom P N1 k S m L Y ∧
      cascadeLemma_i_sup W P N1 k S m L Y ∧ cascadeLemma_i_bdd_upto P N1 k S m L Y ∧
        cascadeLemma_i_bdd P N1 k S m L Y ∧ cascadeLemma_i_forces P N1 k S m L Y ∧
          cascadeLemma_i_owned P N1 k S m Θb Ψb L Y

/-- Part (ii) of Lemma 5.3, exactness on the core. On the window, on the flat core intersected with
the cell of layer `m`, the layer temperature is `ρ_m Θ_m N_m ⟨ζ_m, x⟩`, its velocity is
`ρ_m Ω_m ⟨ζ̂_m, x⟩ ζ̂_m^⊥` with `ζ̂_m = ζ_m / |ζ_m|`, and its vorticity is `ρ_m Ω_m`. -/
@[expose] def CascadeLemmaIi (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  ∀ t ∈ S.Iwin m, ∀ x : R2,
    x ∈ TwoScale.flatCore (S.Minv m t) (ell P N1 m) →
    x ∈ TwoScale.cell (N P N1 m) (S.zeta m t) P.s0 →
      layerTheta P N1 k S m Y t x
          = S.ramp P N1 k m t * S.Theta m t * (N P N1 m * inner ℝ (S.zeta m t) x) ∧
        layerU P N1 k S m L Y t x
            = (S.ramp P N1 k m t * S.Omega m t * inner ℝ (‖S.zeta m t‖⁻¹ • S.zeta m t) x) •
                Mat2.perp (‖S.zeta m t‖⁻¹ • S.zeta m t) ∧
          layerOmega P N1 k S m L Y t x = S.ramp P N1 k m t * S.Omega m t

/-- Part (iii) of Lemma 5.3. For every `k ≤ k_m` and each component `j`, the space-time `C^k` norm
of the temperature force plus that of component `j` of the velocity force is at most
`N_m^(-1/2)`. -/
@[expose] def CascadeLemmaIii (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  ∀ kk : ℕ, kk ≤ k m → ∀ j : Fin 2,
    Planar.cnormST (Ico 0 S.Tstar) kk (layerFTheta P N1 k S m L Y)
        + Planar.cnormST (Ico 0 S.Tstar) kk (fun t x ↦ layerFu P N1 k S m L Y t x j)
      ≤ ENNReal.ofReal ((N P N1 m) ^ (-(1 / 2 : ℝ)))

/-- The hypotheses of Lemma 5.3 at stage `m`: the cascade hypotheses with the master thresholds
`masterK c_K CRc C̄ rfrak LC` in (H0'), `7 K_0 δ ≤ s₀/2` for the level gain `δ`, scales of layer
`m`, pinned coefficients, `Y* ≤ θ*_m`, and levels in the `LevelSetting` of the layer. -/
@[expose] def CascadeLemmaHyp (W : StageWindows) (Lc : CascadeLetters) (P : DesignParams)
    (B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ)
    (Θb Ψb : ℝ → R2 → ℝ) (LC : LevelTableCoeffs) (rfrak : ℕ → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2)
    (ah bh : ℝ → ℝ) (Sc : Scales)
    (Y : ℕ → LevelPair) : Prop :=
  CascadeHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K (masterK Lc.cK CRc (Cbar Cb) rfrak LC) Θb Ψb ∧
  7 * masterK Lc.cK CRc (Cbar Cb) rfrak LC 0 * levelGain P N1 m ≤ P.s0 / 2 ∧
  IsLayerScales P N1 S m Sc ∧ LayerPins P N1 k S m L Minv ah bh ∧
    Sc.Ystar ≤ thetaStar P N1 W.CTheta m ∧
  LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y

/-- Lemma 5.3 at stage `m`: its hypotheses give parts (i), (ii) and (iii). -/
@[expose]
def CascadeLemma (W : StageWindows) (Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ)
    (Θb Ψb : ℝ → R2 → ℝ) (LC : LevelTableCoeffs) (rfrak : ℕ → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2)
    (ah bh : ℝ → ℝ) (Sc : Scales)
    (Y : ℕ → LevelPair) : Prop :=
  CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y →
  CascadeLemmaI W P N1 k S m Θb Ψb L Y ∧ CascadeLemmaIi P N1 k S m L Y ∧
    CascadeLemmaIii P N1 k S m L Y

/-- For all letters and constants there are nonnegative table coefficients, a nonnegative sequence
`rfrak` and a threshold `N*` such that, under `StdHypA`, a valid cascade letter with
`2^10 C_Θ² ≤ c_K` and `N* ≤ N1`, the hypotheses of Lemma 5.3 at any stage `m ≥ 1` give part (i). -/
@[expose] def cascadeLemma_i_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → CascadeLemmaI W P N1 k S m Θb Ψb L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `cascadeLemma_i_reg`. -/
@[expose] def cascadeLemma_i_reg_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → cascadeLemma_i_reg P N1 k S m L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `cascadeLemma_i_owned`. -/
@[expose] def cascadeLemma_i_owned_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → cascadeLemma_i_owned P N1 k S m Θb Ψb L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `cascadeLemma_i_par`. -/
@[expose] def cascadeLemma_i_par_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → cascadeLemma_i_par P N1 k S m L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `cascadeLemma_i_mean`. -/
@[expose] def cascadeLemma_i_mean_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → cascadeLemma_i_mean P N1 k S m L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `cascadeLemma_i_geom`. -/
@[expose] def cascadeLemma_i_geom_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → cascadeLemma_i_geom P N1 k S m L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `cascadeLemma_i_sup`. -/
@[expose] def cascadeLemma_i_sup_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → cascadeLemma_i_sup W P N1 k S m L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `cascadeLemma_i_bdd`. -/
@[expose] def cascadeLemma_i_bdd_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → cascadeLemma_i_bdd P N1 k S m L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `cascadeLemma_i_bdd_upto`. -/
@[expose] def cascadeLemma_i_bdd_upto_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → cascadeLemma_i_bdd_upto P N1 k S m L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `cascadeLemma_i_forces`. -/
@[expose] def cascadeLemma_i_forces_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → cascadeLemma_i_forces P N1 k S m L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `cascadeLemma_i_forces_reg`. -/
@[expose] def cascadeLemma_i_forces_reg_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → cascadeLemma_i_forces_reg P N1 k S m L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `cascadeLemma_i_forces_supp`. -/
@[expose] def cascadeLemma_i_forces_supp_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → cascadeLemma_i_forces_supp P N1 k S m L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `cascadeLemma_i_forces_par`. -/
@[expose] def cascadeLemma_i_forces_par_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → cascadeLemma_i_forces_par P N1 k S m L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `cascadeLemma_i_forces_mean`. -/
@[expose] def cascadeLemma_i_forces_mean_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → cascadeLemma_i_forces_mean P N1 k S m L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `cascadeLemma_i_forces_bdd`. -/
@[expose] def cascadeLemma_i_forces_bdd_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → cascadeLemma_i_forces_bdd P N1 k S m L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `cascadeLemma_i_forces_bdd_upto`. -/
@[expose] def cascadeLemma_i_forces_bdd_upto_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → cascadeLemma_i_forces_bdd_upto P N1 k S m L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `CascadeLemmaIi`. -/
@[expose] def cascadeLemma_ii_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → CascadeLemmaIi P N1 k S m L Y

/-- As `cascadeLemma_i_closed`, with the conclusion `CascadeLemmaIii`. -/
@[expose] def cascadeLemma_iii_closed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeLemmaHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc
              Y → CascadeLemmaIii P N1 k S m L Y

/-- The conclusions of Lemma 5.3 at stage `m` under the layer setting alone: scales of layer `m`,
pinned coefficients, `Y* ≤ θ*_m` and levels in the `LevelSetting` of the layer give parts (i), (ii)
and (iii) on the background `(Θ_b, Ψ_b)`. -/
@[expose]
def CascadeFacts (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) (Sc : Scales)
    (Y : ℕ → LevelPair) : Prop :=
  IsLayerScales P N1 S m Sc → LayerPins P N1 k S m L Minv ah bh →
  Sc.Ystar ≤ thetaStar P N1 W.CTheta m →
  LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) (S.ramp P N1 k m)
      (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
      (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y →
  CascadeLemmaI W P N1 k S m Θb Ψb L Y ∧ CascadeLemmaIi P N1 k S m L Y ∧
    CascadeLemmaIii P N1 k S m L Y

/-- Lemma 5.3 at every stage `m ≥ 1` and for all data, with fixed letters, constants, table
coefficients and `rfrak`. -/
@[expose] def CascadeLemmaWith (W : StageWindows) (Lc : CascadeLetters)
    (_A : TimeRegularity.Letters) (Cb Cprime cj CRc : ℕ → ℝ) (LC : LevelTableCoeffs) (rfrak : ℕ → ℝ)
    (P : DesignParams)
    (B : ProfileBounds) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∀ (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
    (Sc : Scales) (Y : ℕ → LevelPair),
    CascadeLemma W Lc P B ε N1 k S m Cb Cprime cj CRc K Θb Ψb LC rfrak L Minv ah bh Sc Y

/-- Lemma 5.3 in closed form. For all letters and constants there are nonnegative table
coefficients, a nonnegative sequence `rfrak` and a threshold `N*` such that, under `StdHypA`, a
valid cascade letter with `2^10 C_Θ² ≤ c_K` and `N* ≤ N1`, Lemma 5.3 holds at every stage
`m ≥ 1`. -/
@[expose] def CascadeLemmaClosed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ LC : LevelTableCoeffs, LC.CoeffsNonneg ∧
    ∃ rfrak : ℕ → ℝ,
    (∀ j : ℕ, 0 ≤ rfrak j) ∧ ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → (2 : ℝ) ^ 10 * W.CTheta ^ 2 ≤ Lc.cK → Nstar ≤ N1 →
        CascadeLemmaWith W Lc A Cb Cprime cj CRc LC rfrak P B ε N1 k S

/-- The affine background of stage `m` from below. Assume the nesting of (H6), a base that on the
ball of radius `K ℓ_m` has temperature `-A₀ ⟨ê₀, x⟩`, velocity `ψ̇ R x` and vorticity `2 ψ̇`, with
`Ψ_base` `C³` and `Θ_base` differentiable on an open neighbourhood, lower layers `1 ≤ j < m` that
satisfy the regularity clause of part (i) and part (ii) of Lemma 5.3, with `ζ_j = |ζ_j| ê_j ≠ 0` on
the window, and planting times `t_in,j ≤ t_in,m` with `1 ≤ t_in,m`. Then the base plus the lower
layers is the affine background of (H6) at stage `m`. -/
@[expose]
def CascadeHypH6AffineOfBelow (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (K : ℝ) (Θbase Ψbase : ℝ → R2 → ℝ) (Ls : ℕ → LayerCoeffs) (Ys : ℕ → ℕ → LevelPair) :
    Prop :=
  CascadeHypH6Nesting P N1 S m K →
  (∀ t ∈ S.Iwin m, ∃ O : Set R2, IsOpen O ∧ Metric.closedBall (0 : R2) (K * ell P N1 m) ⊆ O ∧
      ContDiffOn ℝ 3 (Ψbase t) O ∧ DifferentiableOn ℝ (Θbase t) O ∧
      ∀ x ∈ Metric.closedBall (0 : R2) (K * ell P N1 m),
        Θbase t x = -(P.A0 * inner ℝ (S.ehat 0 t) x) ∧
          perpGrad (Ψbase t) x = (S.psidot t • Mat2.rotGen) x ∧
            Laplacian.laplacian (Ψbase t) x = 2 * S.psidot t) →
  (∀ j : ℕ, 1 ≤ j → j < m →
      cascadeLemma_i_reg P N1 k S j (Ls j) (Ys j) ∧ CascadeLemmaIi P N1 k S j (Ls j) (Ys j)) →
  (∀ j : ℕ, 1 ≤ j → j < m → ∀ t ∈ S.Iwin m, 0 < ‖S.zeta j t‖ ∧
    S.zeta j t = ‖S.zeta j t‖ • S.ehat j t) →
  (∀ j : ℕ, 1 ≤ j → j < m → S.tIn j ≤ S.tIn m) → 1 ≤ S.tIn m →
  CascadeHypH6Affine P N1 k S m K
    (fun t x ↦ Θbase t x + ∑ j ∈ Finset.Ico 1 m, layerTheta P N1 k S j (Ys j) t x)
    (fun t x ↦ Ψbase t x + ∑ j ∈ Finset.Ico 1 m, layerPsi P N1 k S j (Ls j) (Ys j) t x)

/-- `CascadeHypH6AffineOfBelow` for all data and stages. -/
@[expose] def CascadeHypH6AffineOfBelowClosed : Prop :=
  ∀ (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (K : ℝ)
    (Θbase Ψbase : ℝ → R2 → ℝ) (Ls : ℕ → LayerCoeffs) (Ys : ℕ → ℕ → LevelPair),
    CascadeHypH6AffineOfBelow P N1 k S m K Θbase Ψbase Ls Ys

/-- Lemma 5.9, the choice of `k_m`. For `1 < N1` and master thresholds with `K₀ ≤ log N1`, at every
stage `m ≥ 1` the number `k_m` satisfies `K_{k_m} ≤ log N_m` and `k_m ≤ Q_m/120` and is the largest
such number. The sequence `k` is admissible, increases from stage `1` on, and tends to infinity. -/
@[expose] def OrderChoiceStatement : Prop :=
  ∀ (P : DesignParams) (N1 : ℝ) (K : ℕ → ℝ), 1 < N1 → K 0 ≤ Real.log N1 →
    (∀ m : ℕ, 1 ≤ m →
        K (kOfMaster P N1 K m) ≤ Real.log (N P N1 m) ∧ kOfMaster P N1 K m ≤ Q P m / 120 ∧
        ∀ j : ℕ, j ≤ Q P m / 120 → K j ≤ Real.log (N P N1 m) → j ≤ kOfMaster P N1 K m) ∧
    KAdmissible P (kOfMaster P N1 K) ∧
    (∀ m m' : ℕ, 1 ≤ m → m ≤ m' → kOfMaster P N1 K m ≤ kOfMaster P N1 K m') ∧
    Tendsto (fun m : ℕ ↦ kOfMaster P N1 K m) atTop atTop

end Cascade

end AffineCore
