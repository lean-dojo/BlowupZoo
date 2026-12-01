/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Main
public import BoussinesqBlowup.Hypotheses
public import Mathlib.Analysis.Distribution.Distribution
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
# The X class and uniqueness

We define the class `InXClass` in which the uniqueness clause of Theorem 1 is proved: locally
Lipschitz fields on `[0, τ] × ℝ²` that are divergence-free almost everywhere, with bounded energy
and bounded gradient. `SolvesX` is the weak formulation that goes with it: the temperature equation
almost everywhere (`InXClassX1`), the momentum equation tested against smooth vector fields with
some pressure distribution (`InXClassX2`), and the initial data taken in `L²` (`InXClassX3`).

`ClassicalInXClassStatement` puts the classical solution of Theorem 1 in the X class on every
`[0, τ]` with `τ < T`, with its own pressure as the distribution. `XClassSubLipschitzClass` moves an
X class solution into the Lipschitz class of the library, with the facts about Lipschitz fields of
Lemma 7.4 (`LipschitzFieldFactsStatement`), and `XClassUniquenessStatement`, Theorem 7.5, is
uniqueness: an X class solution with the same forces and data equals the classical solution.
-/

public section

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace Assembly

/-- The open slab `(0, τ) × ℝ²`, the domain of the test functions and of the pressure
distribution. -/
@[expose] def slabOpen (τ : ℝ) : TopologicalSpace.Opens (ℝ × R2) :=
  ⟨Ioo 0 τ ×ˢ univ, isOpen_Ioo.prod isOpen_univ⟩

/-- The X class on `[0, τ] × ℝ²`: a locally Lipschitz temperature and velocity, with the velocity
divergence-free almost everywhere, an energy bound and a gradient bound. -/
structure InXClass (τ : ℝ) (ϑ : ℝ → R2 → ℝ) (v : ℝ → R2 → R2) : Prop where

  /-- The pair `(ϑ, v)` is locally Lipschitz on `[0, τ] × ℝ²`. -/
  lip : LocallyLipschitzOn (Icc 0 τ ×ˢ univ) (fun z : ℝ × R2 ↦ (ϑ z.1 z.2, v z.1 z.2))

  /-- The velocity is divergence-free almost everywhere on the slab. -/
  divFree : ∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 τ ×ˢ univ)), div2 (v z.1) z.2 = 0

  /-- For almost every `t ∈ [0, τ]` both fields are in `L²` with `‖ϑ(t)‖₂ + ‖v(t)‖₂ ≤ M`. -/
  energy : ∃ M : ℝ, ∀ᵐ t : ℝ ∂(volume.restrict (Icc 0 τ)),
    MemLp (ϑ t) 2 (volume : Measure R2) ∧ MemLp (v t) 2 (volume : Measure R2) ∧
      (eLpNorm (ϑ t) 2 (volume : Measure R2)).toReal
        + (eLpNorm (v t) 2 (volume : Measure R2)).toReal ≤ M

  /-- The spatial gradients of both fields are bounded by `L` almost everywhere on the slab. -/
  gradBounded : ∃ L : ℝ, ∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 τ ×ˢ univ)),
    ‖fderiv ℝ (ϑ z.1) z.2‖ ≤ L ∧ ‖fderiv ℝ (v z.1) z.2‖ ≤ L

/-- The temperature equation `∂_t ϑ + v · ∇ϑ = f_θ` holds almost everywhere on the slab. -/
@[expose] def InXClassX1 (τ : ℝ) (ϑ : ℝ → R2 → ℝ) (v : ℝ → R2 → R2) (fθ : ℝ → R2 → ℝ) : Prop :=
  ∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 τ ×ˢ univ)),
    pdt ϑ z.1 z.2 + advect (v z.1) (ϑ z.1) z.2 = fθ z.1 z.2

/-- The weak momentum equation with the pressure distribution `pres`: for every smooth compactly
supported test field `Φ` in the open slab, the integral of `-v · ∂_t Φ + (v · ∇v - ϑ e₁ - f_u) · Φ`
equals `pres` applied to `div Φ`. -/
@[expose] def InXClassX2With (τ : ℝ) (ϑ : ℝ → R2 → ℝ) (v : ℝ → R2 → R2) (fu : ℝ → R2 → R2)
    (pres : Distribution (slabOpen τ) ℝ ⊤) : Prop :=
  ∀ Φ : ℝ × R2 → R2, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → tsupport Φ ⊆ Ioo 0 τ ×ˢ univ →
    ∀ dΦ : TestFunction (slabOpen τ) ℝ ⊤,
      (∀ z : ℝ × R2, dΦ z = div2 (fun y ↦ Φ (z.1, y)) z.2) →
        ∫ z : ℝ × R2, ∑ i : Fin 2,
            ( -((v z.1 z.2) i * deriv (fun s ↦ (Φ (s, z.2)) i) z.1)
              + (advect (v z.1) (fun y ↦ (v z.1 y) i) z.2
                  - ϑ z.1 z.2 * (if i = 1 then 1 else 0) - (fu z.1 z.2) i) * (Φ z) i )
          = pres dΦ

/-- The weak momentum equation holds with some pressure distribution on the open slab. -/
@[expose] def InXClassX2 (τ : ℝ) (ϑ : ℝ → R2 → ℝ) (v : ℝ → R2 → R2) (fu : ℝ → R2 → R2) : Prop :=
  ∃ pres : Distribution (slabOpen τ) ℝ ⊤, InXClassX2With τ ϑ v fu pres

/-- The initial data are taken in `L²`: `‖ϑ(t) - ϑ₀‖₂ → 0` and `‖v(t) - v₀‖₂ → 0` as `t → 0⁺`. -/
@[expose] def InXClassX3 (ϑ : ℝ → R2 → ℝ) (v : ℝ → R2 → R2) (ϑ₀ : R2 → ℝ) (v₀ : R2 → R2) : Prop :=
  Tendsto (fun t : ℝ ↦ eLpNorm (ϑ t - ϑ₀) 2 (volume : Measure R2)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ eLpNorm (v t - v₀) 2 (volume : Measure R2)) (𝓝[>] 0) (𝓝 0)

/-- `(ϑ, v)` solves the forced Boussinesq system in the sense of the X class, with forces `f_θ`,
`f_u` and initial data `ϑ₀`, `v₀`. -/
@[expose]
def SolvesX (τ : ℝ) (ϑ : ℝ → R2 → ℝ) (v : ℝ → R2 → R2) (fθ : ℝ → R2 → ℝ) (fu : ℝ → R2 → R2)
    (ϑ₀ : R2 → ℝ) (v₀ : R2 → R2) : Prop :=
  InXClassX1 τ ϑ v fθ ∧ InXClassX2 τ ϑ v fu ∧ InXClassX3 ϑ v ϑ₀ v₀

/-- An X class solution on `[0, τ]` whose velocity force is continuous on the slab lies in the
Lipschitz class `InLipschitzClass 1 τ` of the library, and takes its initial data at `t = 0` when
they are continuous. -/
@[expose] def XClassSubLipschitzClass : Prop :=
  ∀ τ : ℝ, 0 < τ →
    ∀ (ϑ fθ : ℝ → R2 → ℝ) (v fu : ℝ → R2 → R2) (ϑ₀ : R2 → ℝ) (v₀ : R2 → R2),
      ContinuousOn (fun z : ℝ × R2 ↦ fu z.1 z.2) (Icc 0 τ ×ˢ univ) →
      InXClass τ ϑ v → SolvesX τ ϑ v fθ fu ϑ₀ v₀ →
        InLipschitzClass 1 τ ϑ v fθ fu ∧
          (Continuous ϑ₀ → ϑ 0 = ϑ₀) ∧ (Continuous v₀ → v 0 = v₀)

/-- The velocity vanishes outside a fixed ball at all times of `[0, T)`. -/
@[expose] def VelSupported (T : ℝ) (u : ℝ → R2 → R2) : Prop :=
  ∃ R : ℝ, ∀ t ∈ Ico 0 T, ∀ x : R2, R < ‖x‖ → u t x = 0

/-- The classical solution of Theorem 1 lies in the X class. A classical solution with buoyancy
constant `1` and smooth forces, in the Lipschitz class below `T`, whose temperature, vorticity and
forces vanish outside a fixed ball and whose velocity is the compactly supported Biot-Savart
velocity of its vorticity, is in `InXClass` on every `[0, τ]` with `τ < T` and solves `SolvesX` with
its own data, with the pressure distribution given by integration against `p`. -/
@[expose] def ClassicalInXClassStatement : Prop :=
  ∀ (T : ℝ) (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2),
    ClassicalBoussinesq 1 T θ p u fu fθ →
    (∀ T' < T, 0 < T' → InLipschitzClass 1 T' θ u fθ fu) →
    SmoothForce T (fun z ↦ fθ z.1 z.2) → (∀ i : Fin 2, SmoothForce T (fun z ↦ (fu z.1 z.2) i)) →
    (∃ R : ℝ, ∀ t ∈ Ico 0 T, ∀ x : R2, R < ‖x‖ →
        θ t x = 0 ∧ curl2 (u t) x = 0 ∧ fθ t x = 0 ∧ fu t x = 0) →
    (∀ t ∈ Ico 0 T, Differentiable ℝ (newtonPotential (curl2 (u t))) ∧
        ∀ x : R2, u t x = biotSavart (curl2 (u t)) x) →
    VelSupported T u →
    ∀ τ : ℝ, 0 < τ → τ < T →
      InXClass τ θ u ∧ SolvesX τ θ u fθ fu (θ 0) (u 0) ∧
        ∃ pres : Distribution (slabOpen τ) ℝ ⊤, InXClassX2With τ θ u fu pres ∧
          ∀ g : TestFunction (slabOpen τ) ℝ ⊤, pres g = ∫ z : ℝ × R2, p z.1 z.2 * g z

/-- Lemma 7.4 (a), facts about Lipschitz fields. A locally Lipschitz function on `ℝ²` is
differentiable almost everywhere with a locally bounded gradient and can be integrated by parts
against test functions. On `[0, τ] × ℝ²`, a locally Lipschitz field with an almost everywhere
gradient bound `L` is `L`-Lipschitz at each time, one that is divergence-free almost everywhere is
weakly divergence-free at each time, and an `L²` bound at almost every time holds at every time. -/
@[expose] def LipschitzFieldFactsStatement : Prop :=
  (∀ g : R2 → ℝ, LocallyLipschitz g →
    (∀ᵐ x : R2, DifferentiableAt ℝ g x) ∧
    (∀ R : ℝ, ∃ C : ℝ, ∀ᵐ x : R2, ‖x‖ ≤ R → ‖fderiv ℝ g x‖ ≤ C) ∧
    (∀ φ : R2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i : Fin 2,
      ∫ x, g x * pd i φ x = -∫ x, pd i g x * φ x)) ∧
  (∀ (τ L : ℝ) (g : ℝ → R2 → ℝ), 0 < τ → 0 ≤ L →
    LocallyLipschitzOn (Icc 0 τ ×ˢ univ) (fun z : ℝ × R2 ↦ g z.1 z.2) →
    (∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 τ ×ˢ univ)), ‖fderiv ℝ (g z.1) z.2‖ ≤ L) →
    ∀ t ∈ Icc 0 τ, LipschitzWith (Real.toNNReal L) (g t)) ∧
  (∀ (τ L : ℝ) (w : ℝ → R2 → R2), 0 < τ → 0 ≤ L →
    LocallyLipschitzOn (Icc 0 τ ×ˢ univ) (fun z : ℝ × R2 ↦ w z.1 z.2) →
    (∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 τ ×ˢ univ)), ‖fderiv ℝ (w z.1) z.2‖ ≤ L) →
    ∀ t ∈ Icc 0 τ, LipschitzWith (Real.toNNReal L) (w t)) ∧
  (∀ (τ : ℝ) (v : ℝ → R2 → R2), 0 < τ →
    LocallyLipschitzOn (Icc 0 τ ×ˢ univ) (fun z : ℝ × R2 ↦ v z.1 z.2) →
    (∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 τ ×ˢ univ)), div2 (v z.1) z.2 = 0) →
    ∀ t ∈ Icc 0 τ, ∀ φ : R2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ((v t x) 0 * pd 0 φ x + (v t x) 1 * pd 1 φ x) = 0) ∧
  (∀ (τ m : ℝ) (g : ℝ → R2 → ℝ), 0 < τ →
    LocallyLipschitzOn (Icc 0 τ ×ˢ univ) (fun z : ℝ × R2 ↦ g z.1 z.2) →
    (∀ᵐ t : ℝ ∂(volume.restrict (Icc 0 τ)),
      MemLp (g t) 2 (volume : Measure R2) ∧ (eLpNorm (g t) 2 (volume : Measure R2)).toReal ≤ m) →
    ∀ t ∈ Icc 0 τ, MemLp (g t) 2 (volume : Measure R2) ∧
      (eLpNorm (g t) 2 (volume : Measure R2)).toReal ≤ m) ∧
  (∀ (τ m : ℝ) (w : ℝ → R2 → R2), 0 < τ →
    LocallyLipschitzOn (Icc 0 τ ×ˢ univ) (fun z : ℝ × R2 ↦ w z.1 z.2) →
    (∀ᵐ t : ℝ ∂(volume.restrict (Icc 0 τ)),
      MemLp (w t) 2 (volume : Measure R2) ∧ (eLpNorm (w t) 2 (volume : Measure R2)).toReal ≤ m) →
    ∀ t ∈ Icc 0 τ, MemLp (w t) 2 (volume : Measure R2) ∧
      (eLpNorm (w t) 2 (volume : Measure R2)).toReal ≤ m)

/-- Theorem 7.5, uniqueness in the X class. Let `(θ, u)` be a classical solution with buoyancy
constant `1`, in the Lipschitz class below `T`, with smooth forces and with temperature, vorticity
and forces vanishing outside a fixed ball. On every `[0, τ]` with `τ < T`, any X class solution with
the same forces and initial data equals `(θ, u)`. -/
@[expose] def XClassUniquenessStatement : Prop :=
  ∀ (T : ℝ) (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2),
    ClassicalBoussinesq 1 T θ p u fu fθ →
    (∀ T' < T, 0 < T' → InLipschitzClass 1 T' θ u fθ fu) →
    SmoothForce T (fun z ↦ fθ z.1 z.2) → (∀ i : Fin 2, SmoothForce T (fun z ↦ (fu z.1 z.2) i)) →
    (∃ R : ℝ, ∀ t ∈ Ico 0 T, ∀ x : R2, R < ‖x‖ →
        θ t x = 0 ∧ curl2 (u t) x = 0 ∧ fθ t x = 0 ∧ fu t x = 0) →
    ∀ τ : ℝ, 0 < τ → τ < T → ∀ (ϑ : ℝ → R2 → ℝ) (v : ℝ → R2 → R2),
      InXClass τ ϑ v → SolvesX τ ϑ v fθ fu (θ 0) (u 0) →
        ∀ t ∈ Icc 0 τ, ϑ t = θ t ∧ v t = u t

end Assembly

end AffineCore
