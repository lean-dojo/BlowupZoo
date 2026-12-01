/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Interface.Statement.StdHypFull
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
# The assembled fields and forces

The solution of Theorem 1 is the base plus the sum of the layers. The sums are `layerSum`,
`layerBelow` and `layerTotal`, the total temperature `thetaTot` and stream function `PsiTot` come
with the velocity `uTot = ∇^⊥ Ψ` and vorticity `omegaTot = ΔΨ`, and the forces are residuals:
`forceTheta` and `forceOmega` are the residuals of the total fields in the temperature and vorticity
equations, `forceU` is the rotated Bogovskii image of the vorticity residual, and `pressure` closes
the momentum equation. The force owned by layer `m` is what adding it changes in the residual of the
fields below it.

`LayersOf` says that the layer fields are the level sums of the cascade with the readout's
amplitudes, and `IsAssembled` that the solution and its forces are the totals built from them.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace Fields

/-- The sum `∑_{j ≥ 1} g_j(t, x)` of a family of layer fields. -/
@[expose] def layerSum (gL : ℕ → ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  ∑' j : ℕ, if 1 ≤ j then gL j t x else 0

/-- The base field plus the layers `1 ≤ j < m`, the background seen by layer `m`. -/
@[expose] def layerBelow (gB : ℝ → R2 → ℝ) (gL : ℕ → ℝ → R2 → ℝ) (m : ℕ) (t : ℝ) (x : R2) : ℝ :=
  gB t x + ∑ j ∈ Finset.Ico 1 m, gL j t x

/-- The base field plus all layers. -/
@[expose] def layerTotal (gB : ℝ → R2 → ℝ) (gL : ℕ → ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  gB t x + layerSum gL t x

/-- The temperature below layer `m`: the base temperature plus the layers `j < m`. -/
@[expose]
def thetaBelow (P : DesignParams) (S : SkeletonReadout) (θL : ℕ → ℝ → R2 → ℝ) (m : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  layerBelow (baseTheta P S) θL m t x

/-- The stream function below layer `m`: the base stream function plus the layers `j < m`. -/
@[expose]
def PsiBelow (P : DesignParams) (S : SkeletonReadout) (ψL : ℕ → ℝ → R2 → ℝ) (m : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  layerBelow (basePsi P S) ψL m t x

/-- The total temperature, base plus all layers. -/
@[expose]
def thetaTot (P : DesignParams) (S : SkeletonReadout) (θL : ℕ → ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  layerTotal (baseTheta P S) θL t x

/-- The total stream function, base plus all layers. -/
@[expose]
def PsiTot (P : DesignParams) (S : SkeletonReadout) (ψL : ℕ → ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  layerTotal (basePsi P S) ψL t x

/-- The total velocity, the rotated gradient `∇^⊥ Ψ` of the total stream function. -/
@[expose]
def uTot (P : DesignParams) (S : SkeletonReadout) (ψL : ℕ → ℝ → R2 → ℝ) (t : ℝ) (x : R2) : R2 :=
  Planar.substU (PsiTot P S ψL) t x

/-- The total vorticity `ΔΨ`. -/
@[expose]
def omegaTot (P : DesignParams) (S : SkeletonReadout) (ψL : ℕ → ℝ → R2 → ℝ) (t : ℝ) (x : R2) :
    ℝ :=
  Planar.substOmega (PsiTot P S ψL) t x

/-- The temperature force: the residual `∂_t θ + u · ∇θ` of the total fields. -/
@[expose] def forceTheta (P : DesignParams) (S : SkeletonReadout) (θL ψL : ℕ → ℝ → R2 → ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  Planar.Rtheta (thetaTot P S θL) (PsiTot P S ψL) t x

/-- The vorticity force: the residual `∂_t ω + u · ∇ω - ∂_0 θ` of the total fields. -/
@[expose] def forceOmega (P : DesignParams) (S : SkeletonReadout) (θL ψL : ℕ → ℝ → R2 → ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  Planar.Romega (thetaTot P S θL) (PsiTot P S ψL) t x

/-- The velocity force, the rotated Bogovskii image `Planar.Rc` of the vorticity residual of the
total fields. -/
@[expose]
def forceU (P : DesignParams) (S : SkeletonReadout) (θL ψL : ℕ → ℝ → R2 → ℝ) (t : ℝ) (x : R2) :
    R2 :=
  Planar.substFu P.phi0 (thetaTot P S θL) (PsiTot P S ψL) t x

/-- The pressure that closes the momentum equation of the total fields with the force `forceU`. -/
@[expose] def pressure (P : DesignParams) (S : SkeletonReadout) (θL ψL : ℕ → ℝ → R2 → ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  Planar.substP P.phi0 (thetaTot P S θL) (PsiTot P S ψL) t x

/-- The temperature force owned by layer `m`: the change in the temperature residual when layer `m`
is added to the fields below it. -/
@[expose]
def forceThetaLayer (P : DesignParams) (S : SkeletonReadout) (θL ψL : ℕ → ℝ → R2 → ℝ) (m : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  Planar.ownedTheta (thetaBelow P S θL m) (PsiBelow P S ψL m) (θL m) (ψL m) t x

/-- The vorticity force owned by layer `m`: the change in the vorticity residual when layer `m` is
added to the fields below it. -/
@[expose]
def forceOmegaLayer (P : DesignParams) (S : SkeletonReadout) (θL ψL : ℕ → ℝ → R2 → ℝ) (m : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  Planar.ownedOmega (thetaBelow P S θL m) (PsiBelow P S ψL m) (θL m) (ψL m) t x

/-- The velocity force owned by layer `m`, the rotated Bogovskii image of its vorticity force. -/
@[expose] def forceULayer (P : DesignParams) (S : SkeletonReadout) (θL ψL : ℕ → ℝ → R2 → ℝ) (m : ℕ)
    (t : ℝ) (x : R2) : R2 :=
  Planar.Rc P.phi0 (forceOmegaLayer P S θL ψL m t) x

/-- The layer fields are those of the cascade: no layer at index `0`, and for every `m ≥ 1` there
are scales of layer `m` with `Y* ≤ θ*_m`, coefficients pinned to the readout and levels in the level
setting of the layer whose level sums give `θL m` and `ψL m`. -/
@[expose] def LayersOf (W : StageWindows) (P : DesignParams) (_ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (θL ψL : ℕ → ℝ → R2 → ℝ) : Prop :=
  θL 0 = 0 ∧ ψL 0 = 0 ∧
  ∀ m : ℕ, 1 ≤ m →
    ∃ (L : Cascade.LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ) (Sc : CascadeClasses.Scales)
    (Y : ℕ → Cascade.LevelPair),
      Cascade.IsLayerScales P N1 S m Sc ∧ Cascade.LayerPins P N1 k S m L Minv ah bh ∧
      Sc.Ystar ≤ thetaStar P N1 W.CTheta m ∧
      Cascade.LevelSetting Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m)
        (S.ramp P N1 k m)
        (S.Theta m) (S.OmegaHat P N1 m) (fun t ↦ S.ramp P N1 k m t * S.Theta m t)
        (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) P.F P.fBump ah bh (J k m) Y ∧
      θL m = thetaOfLevels P N1 k S m (Cascade.lvV Y) ∧
      ψL m = psiOfLevels P N1 k S m (Cascade.PsiLv L Y)

/-- The solution and its forces are assembled: for some layer fields in `LayersOf`, `θ`, `u`, `p`,
`fθ` and `fu` are `thetaTot`, `uTot`, `pressure`, `forceTheta` and `forceU`. -/
@[expose] def IsAssembled (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2) : Prop :=
  ∃ θL ψL : ℕ → ℝ → R2 → ℝ, LayersOf W P ε N1 k S θL ψL ∧
    θ = thetaTot P S θL ∧ u = uTot P S ψL ∧ p = pressure P S θL ψL ∧
    fθ = forceTheta P S θL ψL ∧ fu = forceU P S θL ψL

/-- Layer fields satisfying `LayersOf` exist for the readout. -/
@[expose] def LayersOfInhabited (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop :=
  ∃ θL ψL : ℕ → ℝ → R2 → ℝ, LayersOf W P ε N1 k S θL ψL

/-- Every readout satisfying `StdHypFull` has layer fields satisfying `LayersOf`. -/
@[expose] def LayersOfInhabitedClosed : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypFull W A C P B ε N1 k S →
    LayersOfInhabited W P ε N1 k S

/-- An assembled solution exists for the readout. -/
@[expose]
def IsAssembledInhabited (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop :=
  ∃ (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2), IsAssembled W P ε N1 k S θ p fθ u fu

/-- Every readout satisfying `StdHypFull` has an assembled solution. -/
@[expose] def IsAssembledInhabitedClosed : Prop :=
  ∀ (W : StageWindows) (A : TimeRegularity.Letters) (C : ℕ → ℝ) (P : DesignParams)
      (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout), StdHypFull W A C P B ε N1 k S →
    IsAssembledInhabited W P ε N1 k S

end Fields

end AffineCore
