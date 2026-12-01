/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Main
public import AffineCore.Cascade.Statement.LayerFields
public import AffineCore.Cascade.Statement.Induction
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
# The fields of a layer and Lemma 5.8

A layer of stage `m` is read off its levels. `layerTheta`, `layerPsi`, `layerU` and `layerOmega` are
its temperature, stream function, velocity and vorticity in space: the sums of the levels up to
`J = 2 k_m + 8`, read at the phase `N_m ⟨ζ_m, x⟩` and the slow variable `M_m⁻¹ x`. The forces are
residuals. `layerFTheta` is the temperature residual `Planar.Etheta` of the summed levels on the
gradient below, `layerE` the vorticity residual `Planar.Eomega`, and `layerFu` turns `layerE` into a
velocity force with `Planar.Rc`.

Lemma 5.8 moves bounds from the cascade variables to space. Part (a), `LayerComposition`, is the
chain rule for `x ↦ Φ(t, N ⟨ζ(t), x⟩, M⁻¹(t) x)` with the flow map extended to all of `(0, T*)`
(`HattedFrameAt`), together with the shape of the vorticity residual: even, supported in the tube
and of mean zero. Part (b), `StageLiftBound`, bounds the space-time `C^n` norm of the lift of a
function `G` of the class `YMem` by `(𝔛_n N_m Π_m²)^n` times its amplitude, without the factor `N_m`
when `G` does not depend on the phase. `frakX` is the constant `𝔛_n`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff ENNReal

namespace AffineCore

open BoussinesqBlowup CascadeClasses

namespace Cascade

/-- The constant `𝔛_n = 1 + 2^(n+1) 3^n n C̄_n³` of Lemma 5.8(b). -/
@[expose] def frakX (Cbar : ℕ → ℝ) (n : ℕ) : ℝ := 1 + 2 ^ (n + 1) * 3 ^ n * n * Cbar n ^ 3

/-- The temperature of layer `m`, from the temperature parts of its levels. -/
@[expose] def layerTheta (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Y : ℕ → LevelPair) : ℝ → R2 → ℝ :=
  Fields.thetaOfLevels P N1 k S m (lvV Y)

/-- The stream function of layer `m`, from its stream levels. -/
@[expose] def layerPsi (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : ℝ → R2 → ℝ :=
  Fields.psiOfLevels P N1 k S m (PsiLv L Y)

/-- The velocity of layer `m`, the rotated gradient of its stream function. -/
@[expose] def layerU (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : ℝ → R2 → R2 :=
  Fields.uOfLevels P N1 k S m (PsiLv L Y)

/-- The vorticity of layer `m`, the Laplacian of its stream function. -/
@[expose] def layerOmega (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : ℝ → R2 → ℝ :=
  Fields.omegaOfLevels P N1 k S m (PsiLv L Y)

/-- The temperature force of layer `m`: the temperature residual `Planar.Etheta` of the summed
levels, with the gradient below and the flow maps of the layer, read in space. -/
@[expose] def layerFTheta (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : ℝ → R2 → ℝ :=
  fun t x ↦ CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m)
    (Planar.Etheta (N P N1 m) (S.M m) (S.Minv m) (S.p m) (S.Gbelow P N1 k m)
      (Fields.sumUpTo (J k m) (lvV Y))
      (Fields.sumUpTo (J k m) (PsiLv L Y))) (t, x)

/-- The vorticity residual of layer `m`, `Planar.Eomega` of the summed levels read in space. -/
@[expose] def layerE (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : ℝ → R2 → ℝ :=
  fun t x ↦ CascadeClasses.natural (N P N1 m) (S.zeta m) (S.Minv m)
    (Planar.Eomega (N P N1 m) (S.Minv m) (S.p m) (Fields.sumUpTo (J k m) (lvV Y))
      (Fields.sumUpTo (J k m) (PsiLv L Y))) (t, x)

/-- The velocity force of layer `m`, the operator `Planar.Rc` applied to the vorticity residual. -/
@[expose] def layerFu (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : ℝ → R2 → R2 :=
  fun t x ↦ Planar.Rc P.phi0 (layerE P N1 k S m L Y t) x

section Composition
open CascadeClasses

/-- `M` and `Minv` extend the flow map of layer `m` and its inverse to `(0, T*)`: both are smooth
there, inverse to each other, solve `M' = D_below M` and `(M⁻¹)' = -M⁻¹ D_below`, and equal `S.M m`
and `S.Minv m` on the window. -/
@[expose] def HattedFrameAt (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (M Minv : ℝ → Mat2) : Prop :=
  ContDiffOn ℝ ∞ M (Ioo 0 S.Tstar) ∧ ContDiffOn ℝ ∞ Minv (Ioo 0 S.Tstar) ∧
    (∀ t ∈ Ioo 0 S.Tstar, TwoScale.IsTwoSidedInv (M t) (Minv t)) ∧
      (∀ t ∈ Ioo 0 S.Tstar, HasDerivAt M (S.Dbelow P N1 k m t ∘L M t) t) ∧
        (∀ t ∈ Ioo 0 S.Tstar, HasDerivAt Minv (-(Minv t ∘L S.Dbelow P N1 k m t)) t) ∧
          ∀ t ∈ S.Iwin m, M t = S.M m t ∧ Minv t = S.Minv m t

/-- Lemma 5.8(a), the chain rule. For an extended frame of layer `m` and `Φ` that is `C¹` on an open
set `U` of `(t, s, a)`, at times of the window and points `x` whose lift lies in `U`, the space
derivatives of `x ↦ Φ(t, N_m ⟨ζ(t), x⟩, M⁻¹(t) x)` are the lifts of `TwoScale.XiAt Φ` and its time
derivative is the lift of `TwoScale.X0At Φ`, with `ζ = M⁻ᵀ p_m`. -/
@[expose] def LiftChainRule (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (M Minv : ℝ → Mat2) : Prop :=
  let ζ : ℝ → R2 := fun τ ↦ TwoScale.covec (Minv τ) (S.p m)
  HattedFrameAt P N1 k S m M Minv →
  ∀ (Φ : P3 → ℝ) (U : Set P3), IsOpen U → ContDiffOn ℝ 1 Φ U →
    ∀ t ∈ S.Iwin m, ∀ x : R2,
      (t, N P N1 m * inner ℝ (ζ t) x, Minv t x) ∈ U →
      (∀ i : Fin 2,
          pd i (fun y ↦ CascadeClasses.natural (N P N1 m) ζ Minv Φ (t, y)) x
            = CascadeClasses.natural (N P N1 m) ζ Minv
                (TwoScale.XiAt (N P N1 m) (Minv t) (S.p m) i Φ) (t, x)) ∧
        pdt (fun τ y ↦ CascadeClasses.natural (N P N1 m) ζ Minv Φ (τ, y)) t x
          = CascadeClasses.natural (N P N1 m) ζ Minv
              (TwoScale.X0At (N P N1 m) (M t) (Minv t) (S.Dbelow P N1 k m t) (S.p m) Φ) (t, x)

/-- Lemma 5.8(a), the vorticity residual. On the window of stage `m` the residual `layerE` is even
in `x` and zero outside the tube, the tube lies in the ball of radius `1/4`, and the residual is
integrable with integral zero. -/
@[expose]
def LayerResidualShape (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  ∀ t ∈ S.Iwin m,
    (∀ x : R2, layerE P N1 k S m L Y t (-x) = layerE P N1 k S m L Y t x) ∧
      (∀ x : R2, x ∉ TwoScale.tube (S.Minv m t) (ell P N1 m) → layerE P N1 k S m L Y t x = 0) ∧
        TwoScale.tube (S.Minv m t) (ell P N1 m) ⊆ Metric.closedBall (0 : R2) (1 / 4) ∧
          Integrable (layerE P N1 k S m L Y t) ∧ ∫ x, layerE P N1 k S m L Y t x = 0

/-- The bound behind Lemma 5.8(b), for an abstract frame. Let `Π ≤ N`, `ℓ N + 1 ≤ N`, `C ≥ 1`,
`|p| = 1`, `M⁻¹` the inverse of `M` with `(M⁻¹)' = -M⁻¹ D`, and let `N ζ` with `ζ = M⁻ᵀ p`, the
entries of `M⁻¹` and those of `M⁻¹ D M` lie in the time class with amplitudes `2 C N Π`, `C Π` and
`3^n C³ Π²`. Then for `G` in `YMem` with amplitude `A` the space-time `C^n` norm of its lift is at
most `(𝔛_n N Π²)^n A`, and at most `(𝔛_n Π²)^n A` when `G` does not depend on the phase. -/
@[expose] def LiftBound : Prop :=
  ∀ (D : Frame) (N : ℝ) (p : R2) (M Minv Dm : ℝ → (R2 →L[ℝ] R2)) (n : ℕ) (Cb : ℝ),
    0 ≤ D.t0 → D.piL ≤ N → D.ell * N + 1 ≤ N → 1 ≤ Cb → ‖p‖ = 1 →
    (∀ t ∈ D.cdom, TwoScale.IsTwoSidedInv (M t) (Minv t)) →
    (∀ t ∈ D.cdom, HasDerivAt Minv (-(Minv t ∘L Dm t)) t) →
    (∀ i : Fin 2, TMem D (fun _ ↦ 1) (2 * Cb * N * D.piL) n
        (fun t ↦ N * (TwoScale.covec (Minv t) p) i)) →
    (∀ k i : Fin 2, TMem D (fun _ ↦ 1) (Cb * D.piL) n (fun t ↦ (Minv t (e i)) k)) →
    (∀ k l : Fin 2, TMem D (fun _ ↦ 1) (3 ^ n * Cb ^ 3 * D.piL ^ 2) n
        (fun t ↦ ((Minv t ∘L Dm t ∘L M t) (e l)) k)) →
    ∀ (A : ℝ) (G : P3 → ℝ), 0 ≤ A → YMem D (fun _ ↦ 1) A n G →
      Planar.cnormST D.I n
          (fun t x ↦ CascadeClasses.natural N (fun τ ↦ TwoScale.covec (Minv τ) p) Minv G (t, x))
        ≤ ENNReal.ofReal ((frakX (fun _ ↦ Cb) n * N * D.piL ^ 2) ^ n * A) ∧
      (SIndep G →
        Planar.cnormST D.I n
            (fun t x ↦ CascadeClasses.natural N (fun τ ↦ TwoScale.covec (Minv τ) p) Minv G (t, x))
          ≤ ENNReal.ofReal ((frakX (fun _ ↦ Cb) n * D.piL ^ 2) ^ n * A))

/-- Lemma 5.8(b) at stage `m`. Under the cascade hypotheses without (H6), for scales of layer `m`
and an extended frame, every `G` in `YMem` of the layer with amplitude `A` and order `n ≤ r*` has a
lift whose space-time `C^n` norm on the window is at most `(𝔛_n N_m Π_m²)^n A`, and at most
`(𝔛_n Π_m²)^n A` when `G` does not depend on the phase, with `𝔛_n` built from `C̄`. -/
@[expose]
def StageLiftBound (W : StageWindows) (Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ)
    (Kmaster : ℕ → ℝ) (M Minv : ℝ → Mat2) (Sc : Scales) : Prop :=
  CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster → IsLayerScales P N1 S m Sc →
  HattedFrameAt P N1 k S m M Minv →
  ∀ (n : ℕ) (Aamp : ℝ) (G : P3 → ℝ), n ≤ rStar k m → 0 ≤ Aamp →
    YMem Sc.toFrame (fun _ ↦ 1) Aamp n G →
    Planar.cnormST (S.Iwin m) n
        (fun t x ↦ CascadeClasses.natural (N P N1 m) (fun τ ↦
          TwoScale.covec (Minv τ) (S.p m)) Minv G (t, x))
      ≤ ENNReal.ofReal ((frakX (Cbar Cb) n * N P N1 m * gaugePi P N1 m ^ 2) ^ n * Aamp) ∧
    (SIndep G →
      Planar.cnormST (S.Iwin m) n
          (fun t x ↦ CascadeClasses.natural (N P N1 m) (fun τ ↦
            TwoScale.covec (Minv τ) (S.p m)) Minv G (t, x))
        ≤ ENNReal.ofReal ((frakX (Cbar Cb) n * gaugePi P N1 m ^ 2) ^ n * Aamp))

/-- Under the cascade hypotheses without (H6), the flow map of layer `m` and its inverse extend to
`(0, T*)` as in `HattedFrameAt`. -/
@[expose] def HattedFrameAtExists (W : StageWindows) (Lc : CascadeLetters) (P : DesignParams)
    (B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ)
    (Kmaster : ℕ → ℝ) : Prop :=
  CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster →
    ∃ M : ℝ → Mat2, ∃ Minv : ℝ → Mat2,
      ContDiffOn ℝ ∞ M (Ioo 0 S.Tstar) ∧ ContDiffOn ℝ ∞ Minv (Ioo 0 S.Tstar) ∧
        HattedFrameAt P N1 k S m M Minv ∧ ∀ t ∈ S.Iwin m, M t = S.M m t ∧ Minv t = S.Minv m t

/-- `HattedFrameAtExists` for all letters, data and stages. -/
@[expose] def HattedFrameAtExistsClosed : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ) (Kmaster : ℕ → ℝ),
    HattedFrameAtExists W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster

end Composition

section Closed
open CascadeClasses

/-- Lemma 5.8(a): the chain rule for an extended frame and the shape of the vorticity residual. -/
@[expose] def LayerComposition (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (M Minv : ℝ → Mat2) (Y : ℕ → LevelPair) : Prop :=
  LiftChainRule P N1 k S m M Minv ∧ LayerResidualShape P N1 k S m L Y

/-- For all letters and constants there is a threshold `N*` such that, under `StdHypA`, a valid
cascade letter and `N* ≤ N1`, at every stage `m ≥ 1` Lemma 5.8(a) holds for every family of levels
in the `LevelSetting` of the layer, under the cascade hypotheses, pinned coefficients and
`Y* ≤ θ*_m`. -/
@[expose] def LayerCompositionStatement : Prop :=
  ∀ (W : StageWindows) (Lc : CascadeLetters) (A : TimeRegularity.Letters) (Cb : ℕ → ℝ)
    (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (Cprime cj CRc : ℕ → ℝ),
    ∃ Nstar : ℝ, ∀ (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
      StdHypA W A Cb P B ε N1 k S → Lc.Valid → Nstar ≤ N1 →
        ∀ m : ℕ, 1 ≤ m →
        ∀ (K : ℝ) (Kmaster : ℕ → ℝ) (Θb Ψb : ℝ → R2 → ℝ) (L : LayerCoeffs) (M Minv : ℝ → Mat2)
        (ah bh : ℝ → ℝ)
          (Sc : Scales) (Y : ℕ → LevelPair),
            CascadeHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster Θb Ψb →
            IsLayerScales P N1 S m Sc → LayerPins P N1 k S m L Minv ah bh →
            Sc.Ystar ≤ thetaStar P N1 W.CTheta m →
            LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m)
                (S.ramp P N1 k m) (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦
                  S.ramp P N1 k m t * S.Theta m t)
                (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y →
            LayerComposition P N1 k S m L M Minv Y

/-- The abstract bound `LiftBound`, and Lemma 5.8(b) for all letters, data and stages. -/
@[expose] def LiftBoundStatement : Prop :=
  LiftBound ∧
    ∀ (W : StageWindows) (Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds) (ε N1 : ℝ)
      (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ) (Kmaster : ℕ → ℝ)
      (M Minv : ℝ → Mat2) (Sc : Scales),
        StageLiftBound W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster M Minv Sc

end Closed

end Cascade

end AffineCore
