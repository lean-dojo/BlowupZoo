/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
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
# The statement of the planar Boussinesq blowup

The definitions in which the main theorem of the Boussinesq proof is stated: the partial
derivatives `pd` and `pdt`, the gradient size, curl, divergence and advection operators on the
plane, the oddness class `InClassP`, smooth compactly supported forces `SmoothForce`, classical
solutions of the forced Boussinesq system `ClassicalBoussinesq`, the Lipschitz solution class in
which they are unique `InLipschitzClass`, and the statement `GradientBlowup` itself. The
Comparator challenge `ComparatorChallenges/BoussinesqBlowup.lean` restates these definitions.

Chae and Nam proved local existence and uniqueness of smooth solutions of the Boussinesq equations
and showed that the maximum norm of the temperature gradient controls their breakdown.
`GradientBlowup` asks for that norm to become unbounded as the time approaches a finite `T`.

## References

* D. Chae and H.-S. Nam, *Local existence and blow-up criterion for the Boussinesq equations*,
  Proc. Roy. Soc. Edinburgh Sect. A 127 (1997), no. 5, 935–946,
  [doi:10.1017/S0308210500026810](https://doi.org/10.1017/S0308210500026810). The local theory and
  the blow-up criterion in terms of the temperature gradient.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup

/-- The Euclidean plane `ℝ²`, as `EuclideanSpace ℝ (Fin 2)`. The coordinate `x 1` is vertical, the
direction in which the buoyancy acts. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- The standard basis vector `e i` of `R2`. -/
@[expose] def e (i : Fin 2) : R2 := EuclideanSpace.single i (1 : ℝ)

/-- The partial derivative `pd i g x` of `g` at `x` in the direction of the basis vector `e i`,
which is `0` where `g` is not differentiable. -/
@[expose] def pd (i : Fin 2) (g : R2 → ℝ) (x : R2) : ℝ := fderiv ℝ g x (e i)

/-- The time derivative of `g` at `(t, x)`: the derivative of `τ ↦ g τ x` within `[0, ∞)`, one-sided
at `t = 0`. -/
@[expose] def pdt (g : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ := derivWithin (fun τ ↦ g τ x) (Ici 0) t

/-- The size of the gradient of `g` at `x`, the operator norm of its Fréchet derivative. -/
@[expose] def gradSize (g : R2 → ℝ) (x : R2) : ℝ := ‖fderiv ℝ g x‖

/-- The planar curl `∂₀u₁ - ∂₁u₀` of `u` at `x`, the vorticity of a planar flow. -/
@[expose] def curl2 (u : R2 → R2) (x : R2) : ℝ :=
  pd 0 (fun y ↦ (u y) 1) x - pd 1 (fun y ↦ (u y) 0) x

/-- The divergence `∂₀u₀ + ∂₁u₁` of `u` at `x`. -/
@[expose] def div2 (u : R2 → R2) (x : R2) : ℝ :=
  pd 0 (fun y ↦ (u y) 0) x + pd 1 (fun y ↦ (u y) 1) x

/-- The advective derivative `(u · ∇) g` of `g` along `u` at `x`. -/
@[expose]
def advect (u : R2 → R2) (g : R2 → ℝ) (x : R2) : ℝ := (u x) 0 * pd 0 g x + (u x) 1 * pd 1 g x

/-- The parity class: `θ` and `u` are both odd, `θ (-x) = -θ x` and `u (-x) = -u x` for every
`x`. -/
@[expose] def InClassP (θ : R2 → ℝ) (u : R2 → R2) : Prop :=
  (∀ x, θ (-x) = -θ x) ∧ (∀ x, u (-x) = -u x)

/-- An admissible force on `[0, T)`: `F` is smooth on `[0, T) × E`, vanishes outside a fixed ball at
all times, and each of its iterated derivatives is bounded there. -/
structure SmoothForce {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (F : ℝ × E → ℝ) : Prop where
  /-- `F` is smooth on `[0, T) × E`. -/
  smooth : ContDiffOn ℝ ∞ F (Ico 0 T ×ˢ univ)
  /-- There is a radius outside of which `F (t, ·)` vanishes for every `t ∈ [0, T)`. -/
  support : ∃ Rball : ℝ, ∀ t ∈ Ico 0 T, ∀ x : E, Rball < ‖x‖ → F (t, x) = 0
  /-- Each iterated derivative of `F` within `[0, T) × E` is bounded on `[0, T) × E`. -/
  bounded : ∀ k : ℕ, ∃ M : ℝ, ∀ z ∈ Ico 0 T ×ˢ (univ : Set E),
    ‖iteratedFDerivWithin ℝ k F (Ico 0 T ×ˢ univ) z‖ ≤ M

/-- A classical solution `(θ, p, u)` on `[0, T)` of the forced inviscid Boussinesq system with
buoyancy constant `κ` and forces `fθ`, `fu`: smooth fields, a divergence-free velocity, finite
energy, and the transport and momentum equations at every point. -/
structure ClassicalBoussinesq (κ T : ℝ) (θ p : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2)
    (fθ : ℝ → R2 → ℝ) : Prop where
  /-- `θ` is smooth on `[0, T) × ℝ²` as a function of `(t, x)`. -/
  smoothθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θ z.1 z.2) (Ico 0 T ×ˢ univ)
  /-- `u` is smooth on `[0, T) × ℝ²` as a function of `(t, x)`. -/
  smoothu : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ u z.1 z.2) (Ico 0 T ×ˢ univ)
  /-- `p` is smooth on `[0, T) × ℝ²` as a function of `(t, x)`. -/
  smoothp : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ p z.1 z.2) (Ico 0 T ×ˢ univ)
  /-- `u t` is divergence free at every point, for every `t ∈ [0, T)`. -/
  divFree : ∀ t ∈ Ico 0 T, ∀ x, div2 (u t) x = 0
  /-- `u t` and `θ t` are square integrable for every `t ∈ [0, T)`. -/
  finiteEnergy : ∀ t ∈ Ico 0 T, MemLp (u t) 2 volume ∧ MemLp (θ t) 2 volume
  /-- The temperature equation `∂ₜθ + (u · ∇)θ = fθ` holds at every point of `[0, T) × ℝ²`,
  with `∂ₜ` the time derivative `pdt`. -/
  eqθ : ∀ t ∈ Ico 0 T, ∀ x, pdt θ t x + advect (u t) (θ t) x = fθ t x
  /-- The momentum equation `∂ₜuᵢ + (u · ∇)uᵢ + ∂ᵢp = κ θ δᵢ₁ + (fu)ᵢ` holds for both components
  `i` at every point of `[0, T) × ℝ²`, with `∂ₜ` the time derivative `pdt`. -/
  equ : ∀ t ∈ Ico 0 T, ∀ x, ∀ i : Fin 2,
    pdt (fun τ y ↦ (u τ y) i) t x + advect (u t) (fun y ↦ (u t y) i) x + pd i (p t) x
      = κ * θ t x * (if i = 1 then 1 else 0) + (fu t x) i

/-- The Lipschitz class on `[0, T']`: `(θ, u)` is locally Lipschitz with bounded energy and
gradients, `u` is divergence free almost everywhere, the transport equation holds almost everywhere
and the momentum equation holds weakly against divergence-free test fields. -/
structure InLipschitzClass (κ T' : ℝ) (θ : ℝ → R2 → ℝ) (u : ℝ → R2 → R2)
    (fθ : ℝ → R2 → ℝ) (fu : ℝ → R2 → R2) : Prop where
  /-- The pair `(θ, u)` is locally Lipschitz on `[0, T'] × ℝ²` as a function of `(t, x)`. -/
  lip : LocallyLipschitzOn (Icc 0 T' ×ˢ univ) (fun z : ℝ × R2 ↦ (θ z.1 z.2, u z.1 z.2))
  /-- `u t` and `θ t` are square integrable with `L²` norms at most one constant `M`, for every
  `t ∈ [0, T']`. -/
  energy : ∃ M, ∀ t ∈ Icc 0 T', MemLp (u t) 2 volume ∧ MemLp (θ t) 2 volume ∧
    (eLpNorm (u t) 2 volume).toReal ≤ M ∧ (eLpNorm (θ t) 2 volume).toReal ≤ M
  /-- The Fréchet derivatives of `θ t` and `u t` have norm at most one constant `M` at every
  `t ∈ [0, T']` and `x`. -/
  gradBounded : ∃ M, ∀ t ∈ Icc 0 T', ∀ x, ‖fderiv ℝ (θ t) x‖ ≤ M ∧ ‖fderiv ℝ (u t) x‖ ≤ M
  /-- `u t` is divergence free at almost every point, for every `t ∈ [0, T']`. -/
  divFree : ∀ t ∈ Icc 0 T', ∀ᵐ x ∂(volume : Measure R2), div2 (u t) x = 0
  /-- The temperature equation `∂ₜθ + (u · ∇)θ = fθ` holds at almost every point of
  `[0, T'] × ℝ²`, with `∂ₜ` the time derivative `pdt`. -/
  solvesθAE : ∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 T' ×ˢ univ)),
    pdt θ z.1 z.2 + advect (u z.1) (θ z.1) z.2 = fθ z.1 z.2
  /-- The momentum equation holds weakly: for every smooth compactly supported test field `φ` with
  support in `(0, T') × ℝ²` and divergence free in space at each time, the integral over
  `ℝ × ℝ²` of `u · ∂ₜφ + ∑ᵢⱼ uᵢ uⱼ ∂ⱼφᵢ + (κ θ e₁ + fu) · φ` is `0`. -/
  solvesuWeak : ∀ φ : ℝ × R2 → R2, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo 0 T' ×ˢ univ → (∀ z : ℝ × R2, div2 (fun y ↦ φ (z.1, y)) z.2 = 0) →
    ∫ z : ℝ × R2, ∑ i : Fin 2,
      ( (u z.1 z.2) i * deriv (fun τ ↦ (φ (τ, z.2)) i) z.1
        + ∑ j : Fin 2, (u z.1 z.2) i * (u z.1 z.2) j * pd j (fun y ↦ (φ (z.1, y)) i) z.2
        + (κ * θ z.1 z.2 * (if i = 1 then 1 else 0) + (fu z.1 z.2) i) * (φ z) i ) = 0

/- `perpGrad` is not part of the challenge statement. It comes after the challenge's definitions so
that the first `Fin 2` literal of this module is in `curl2`, as in the challenge. Lean names the
auxiliary `NeZero 2` proof after that first declaration, and the comparator compares the names. -/
/-- The rotated gradient `∇^⊥ψ = (-∂₁ψ, ∂₀ψ)` of `ψ` at `x`. -/
@[expose] def perpGrad (ψ : R2 → ℝ) (x : R2) : R2 := -(pd 1 ψ x) • e 0 + (pd 0 ψ x) • e 1

/-- A staircase for the time `T`: step times `t n` increasing from `0` to `T`, and positive heights
`A n` that grow faster than any geometric sequence. -/
structure Staircase (T : ℝ) where
  /-- The step times, strictly increasing from `t 0 = 0` and converging to `T`. -/
  t : ℕ → ℝ
  /-- The heights of the steps. -/
  A : ℕ → ℝ
  /-- The first step time is `0`. -/
  t_zero : t 0 = 0
  /-- The step times are strictly increasing. -/
  t_strictMono : StrictMono t
  /-- Every step time is less than `T`. -/
  t_lt : ∀ n, t n < T
  /-- The step times converge to `T`. -/
  t_tendsto : Tendsto t atTop (𝓝 T)
  /-- Every height is positive. -/
  A_pos : ∀ n, 0 < A n
  /-- For every `q`, eventually `A (n + 1) ≥ q ^ n * A n`. -/
  superexp : ∀ q : ℝ, ∀ᶠ n in atTop, A (n + 1) ≥ q ^ n * A n

namespace Staircase
/-- The stage of a time `τ`: the largest `n` with `t n ≤ τ`, which exists for `0 ≤ τ < T`. -/
@[expose] def stage {T : ℝ} (S : Staircase T) (τ : ℝ) : ℕ := sSup {n | S.t n ≤ τ}
end Staircase

/-- Finite-time gradient blowup for the forced Boussinesq system. For every `κ > 0` there are
`T > 0`, a staircase `S` and an odd classical solution on `[0, T)` with smooth odd forces and
compactly supported data, in the Lipschitz class up to every `T' < T`, whose temperature gradient
reaches `S.A (S.stage τ) / 2` at every time `τ` while these heights tend to infinity, whose
temperature stays bounded and vorticity is unbounded near `T`, and which is unique in the Lipschitz
class with its forces and data. -/
@[expose] def GradientBlowup : Prop :=
  ∀ κ : ℝ, 0 < κ →
  ∃ (T : ℝ) (_ : 0 < T) (S : Staircase T)
    (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2),
    ClassicalBoussinesq κ T θ p u fu fθ ∧ (∀ t ∈ Ico 0 T, InClassP (θ t) (u t)) ∧
    (∀ t ∈ Ico 0 T, InClassP (fθ t) (fu t)) ∧
    (∀ T' < T, 0 < T' → InLipschitzClass κ T' θ u fθ fu) ∧
    HasCompactSupport (θ 0) ∧ HasCompactSupport (u 0) ∧
    SmoothForce T (fun z ↦ fθ z.1 z.2) ∧ (∀ i : Fin 2, SmoothForce T (fun z ↦ (fu z.1 z.2) i)) ∧
    (∀ τ ∈ Ico 0 T, ∃ x, gradSize (θ τ) x ≥ S.A (S.stage τ) / 2) ∧
    Tendsto (fun τ ↦ S.A (S.stage τ)) (𝓝[<] T) atTop ∧
    (∃ M, ∀ τ ∈ Ico 0 T, ∀ x, |θ τ x| ≤ M) ∧
    (∀ M : ℝ, ∃ᶠ τ in 𝓝[<] T, ∃ x, |curl2 (u τ) x| ≥ M) ∧
    (∀ T' < T, 0 < T' → ∀ θ' u', InLipschitzClass κ T' θ' u' fθ fu →
        θ' 0 = θ 0 → u' 0 = u 0 → ∀ t ∈ Icc 0 T', θ' t = θ t ∧ u' t = u t)

end BoussinesqBlowup
