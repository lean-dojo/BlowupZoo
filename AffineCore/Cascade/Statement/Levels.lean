/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Planar
public import AffineCore.Cascade.Statement.ClassAlgebra
public import AffineCore.Cascade.Statement.Duhamel
public import AffineCore.Cascade.Statement.LevelOps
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
# The level equations and Lemma 5.5

`LevelEqs` plants level zero as `PΘ(t) F(s) f(a/ℓ)` and `PΩ(t) F(s) f(a/ℓ)` and asks that levels
`1, …, J` solve their forced amplitude systems. `LevelDataOK` says what the time coefficients are:
the entries of `LayerCoeffs` are the covector, the metric, the background gradient and the
amplitude coefficients of the layer, the planted amplitudes are `w Θ` and `w Ω̂` with
`Θ' = â Ω̂` and `Ω̂' = b̂ Θ`, and the profile `F` and the bump `f` have the admissible shape.
`LevelSetting` adds `LevelFamilyOK`, the level equations with smooth periodic levels.

`LevelExpansionStatement` is Lemma 5.5, the expansion of the residuals. The temperature and
vorticity residuals of the summed levels are the ramp residual of level zero, plus the phase means
of the sources at levels `1, …, J`, plus the sources at levels `J + 1, …, 2J + 4` of the truncated
family.
-/

public section

noncomputable section
open Real Set MeasureTheory
open scoped ContDiff Topology

namespace AffineCore

open BoussinesqBlowup
open AffineCore.CascadeClasses

namespace Cascade

/-- Level zero is planted as `PΘ(t) F(s) f(a/ℓ)` and `PΩ(t) F(s) f(a/ℓ)`, and every level
`1 ≤ n ≤ J` solves its forced amplitude system with forcing `fPair` (`SolvesForced`). -/
@[expose] def LevelEqs (D : Frame) (L : LayerCoeffs) (PΘ PΩ : ℝ → ℝ) (F : ℝ → ℝ) (f : R2 → ℝ)
    (ah bh : ℝ → ℝ) (J : ℕ) (Y : ℕ → LevelPair) : Prop :=
  (lvV Y 0 = fun z ↦ PΘ z.1 * F z.2.1 * gLift D.ell f z) ∧
  (lvW Y 0 = fun z ↦ PΩ z.1 * F z.2.1 * gLift D.ell f z) ∧
  (∀ n : ℕ, 1 ≤ n → n ≤ J → SolvesForced D ah bh (fPair L Y n) (yPair Y n))

/-- The data hypotheses of the level construction. The frequency and the rate scale are nonzero,
`‖p‖ = 1`, every coefficient is smooth on `(t0, Tstar)` with `κ κ⁻¹ = 1`, and the planted
amplitudes vanish up to `tin`. On `[tin, Tstar)` the coefficients are those of the layer
(`ζ = M⁻ᵀ p`, `κ = |ζ|²`, the metric, `G̃ = Mᵀ G`, `M⁻¹ e₀`, `c₁ = ⟨ζ^⊥, G⟩`, `c₂ = ζ₀`,
`â κ σ = -c₁` and `b̂ = σ c₂`), the planted amplitudes are `w Θ` and `w Ω̂`, and `Θ' = â Ω̂`,
`Ω̂' = b̂ Θ`. The profile `F` is smooth, odd and `2π` periodic, and the bump `f` is smooth, even,
`1` on `|a| < 1/2` and `0` on `|a| > 1`. -/
@[expose]
def LevelDataOK (D : Frame) (L : LayerCoeffs) (M Minv : ℝ → Mat2) (ζ : ℝ → R2) (G : ℝ → R2)
    (w Θ Ωh PΘ PΩ : ℝ → ℝ) (F : ℝ → ℝ) (f : R2 → ℝ) (ah bh : ℝ → ℝ) : Prop :=
  L.N ≠ 0 ∧ L.sigma ≠ 0 ∧ ‖L.p‖ = 1 ∧
  ContDiffOn ℝ ∞ Minv D.cdom ∧ ContDiffOn ℝ ∞ L.kap D.cdom ∧ ContDiffOn ℝ ∞ L.kinv D.cdom ∧
  (∀ k, ContDiffOn ℝ ∞ (L.cp k) D.cdom ∧ ContDiffOn ℝ ∞ (L.Gt k) D.cdom ∧
    ContDiffOn ℝ ∞ (L.e1t k) D.cdom ∧ ∀ l, ContDiffOn ℝ ∞ (L.Cm k l) D.cdom) ∧
  ContDiffOn ℝ ∞ L.c1 D.cdom ∧ ContDiffOn ℝ ∞ L.c2 D.cdom ∧
  ContDiffOn ℝ ∞ ah D.cdom ∧ ContDiffOn ℝ ∞ bh D.cdom ∧
  ContDiffOn ℝ ∞ PΘ D.cdom ∧ ContDiffOn ℝ ∞ PΩ D.cdom ∧ ContDiff ℝ ∞ w ∧
  (∀ t ∈ D.cdom, L.kap t * L.kinv t = 1) ∧
  (∀ t : ℝ, t ≤ D.tin → PΘ t = 0 ∧ PΩ t = 0) ∧
  (∀ t ∈ D.I,
    ζ t = TwoScale.covec (Minv t) L.p ∧ L.kap t = ‖ζ t‖ ^ 2 ∧
    (∀ k, L.cp k t = (TwoScale.metricC (Minv t) L.p) k ∧
      L.Gt k t = (TwoScale.gTilde (M t) (G t)) k ∧ L.e1t k t = (TwoScale.eTilde (Minv t) 0) k ∧
      ∀ l, L.Cm k l t = (TwoScale.metricC (Minv t) (e l)) k) ∧
    L.c1 t = inner ℝ (Jrot (ζ t)) (G t) ∧ L.c2 t = (ζ t) 0 ∧
    ah t * (L.kap t * L.sigma) = -L.c1 t ∧ bh t = L.sigma * L.c2 t ∧
    PΘ t = w t * Θ t ∧ PΩ t = w t * Ωh t ∧
    HasDerivWithinAt Θ (ah t * Ωh t) D.I t ∧ HasDerivWithinAt Ωh (bh t * Θ t) D.I t) ∧
  ContDiff ℝ ∞ F ∧ (∀ s : ℝ, F (-s) = -F s) ∧ Function.Periodic F (2 * π) ∧
  ContDiff ℝ ∞ f ∧ (∀ a : R2, f (-a) = f a) ∧ (∀ a : R2, ‖a‖ < 1 / 2 → f a = 1) ∧
  (∀ a : R2, 1 < ‖a‖ → f a = 0)

/-- The level equations hold, and the levels `0, …, J` are smooth on the slab and `2π` periodic in
the phase. -/
@[expose] def LevelFamilyOK (D : Frame) (L : LayerCoeffs) (PΘ PΩ : ℝ → ℝ) (F : ℝ → ℝ) (f : R2 → ℝ)
    (ah bh : ℝ → ℝ) (J : ℕ) (Y : ℕ → LevelPair) : Prop :=
  LevelEqs D L PΘ PΩ F f ah bh J Y ∧
  (∀ n : ℕ, n ≤ J → ContDiffOn ℝ ∞ (lvV Y n) D.slab ∧ ContDiffOn ℝ ∞ (lvW Y n) D.slab ∧
    SPeriodic (lvV Y n) ∧ SPeriodic (lvW Y n))

/-- `LevelDataOK` and `LevelFamilyOK` together, the setting of Lemmas 5.5 and 5.6. -/
@[expose]
def LevelSetting (D : Frame) (L : LayerCoeffs) (M Minv : ℝ → Mat2) (ζ : ℝ → R2) (G : ℝ → R2)
    (w Θ Ωh PΘ PΩ : ℝ → ℝ) (F : ℝ → ℝ) (f : R2 → ℝ) (ah bh : ℝ → ℝ) (J : ℕ) (Y : ℕ → LevelPair) :
    Prop :=
  LevelDataOK D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh ∧ LevelFamilyOK D L PΘ PΩ F f ah bh J Y

/-- Lemma 5.5. In a `LevelSetting`, at points of the slab with `t ∈ [tin, Tstar)`, the residuals
`Planar.Etheta` and `Planar.Eomega` of the summed levels are the ramp residual of level zero plus
the phase means of the sources at levels `1, …, J` plus the sources of the truncated family at
levels `J + 1, …, 2J + 4`. The ramp residuals are `w' Θ F(s) f` and `w' (N/σ) Ω̂ F'(s) f`. Levels
`1, …, J` satisfy `∂_t V_n + N c₁ ∂_s Ψ_n = -Pne (Stheta n)` and
`∂_t (N² κ ∂_s² Ψ_n) - N c₂ ∂_s V_n = -Pne (Somega n)`, their parts `V_n`, `W_n` and `Ψ_n` have
zero phase mean, and `calZ = (σ/N) Zflat`. -/
@[expose] def LevelExpansionStatement : Prop :=
  ∀ (D : Frame) (L : LayerCoeffs) (M Minv : ℝ → Mat2) (ζ : ℝ → R2) (G : ℝ → R2)
    (w Θ Ωh PΘ PΩ : ℝ → ℝ) (F : ℝ → ℝ) (f : R2 → ℝ) (ah bh : ℝ → ℝ) (J : ℕ) (Y : ℕ → LevelPair),
    LevelSetting D L M Minv ζ G w Θ Ωh PΘ PΩ F f ah bh J Y →
      (∀ z ∈ D.slab, z.1 ∈ D.I →
        Planar.Etheta L.N M Minv L.p G (levelSum (lvV Y) J) (levelSum (PsiLv L Y) J) z
          = SthetaRamp L Y z
            + ∑ n ∈ Finset.Icc 1 J, smean (Stheta L (truncLv Y (J + 1)) n) z
            + ∑ g ∈ Finset.Ioc J (2 * J + 4), Stheta L (truncLv Y (J + 1)) g z ∧
        Planar.Eomega L.N Minv L.p (levelSum (lvV Y) J) (levelSum (PsiLv L Y) J) z
          = SomegaRamp L Y z
            + ∑ n ∈ Finset.Icc 1 J, smean (Somega L (truncLv Y (J + 1)) n) z
            + ∑ g ∈ Finset.Ioc J (2 * J + 4), Somega L (truncLv Y (J + 1)) g z) ∧
      (∀ z ∈ D.slab, z.1 ∈ D.I →
        SthetaRamp L Y z = deriv w z.1 * Θ z.1 * F z.2.1 * gLift D.ell f z ∧
        SomegaRamp L Y z = deriv w z.1 * (L.N / L.sigma * Ωh z.1) * deriv F z.2.1 *
          gLift D.ell f z) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ J → ∀ z ∈ D.slab, z.1 ∈ D.I →
        dd Ltr.t.vec (lvV Y n) z + L.N * L.c1 z.1 * dd Ltr.s.vec (PsiLv L Y n) z
          = -(Pne (Stheta L (truncLv Y (J + 1)) n) z) ∧
        dd Ltr.t.vec (fun y ↦ L.N ^ 2 * L.kap y.1 * dd Ltr.s.vec (dd Ltr.s.vec (PsiLv L Y n)) y) z
            - L.N * L.c2 z.1 * dd Ltr.s.vec (lvV Y n) z
          = -(Pne (Somega L (truncLv Y (J + 1)) n) z)) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ J → ∀ z ∈ D.slab,
        smean (lvV Y n) z = 0 ∧ smean (lvW Y n) z = 0 ∧ smean (PsiLv L Y n) z = 0) ∧
      (∀ q : ℕ, 1 ≤ q → ∀ z ∈ D.slab, z.1 ∈ D.I →
        calZ L (truncLv Y (J + 1)) q z = L.sigma / L.N * Zflat L (truncLv Y (J + 1)) q z)

end Cascade

end AffineCore
