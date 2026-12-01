/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib

/-!
# Definitions of the De Gregorio Comparator challenge

A copy of the definitions of `ComparatorChallenges/DeGregorioBlowup.lean`, without its
challenge theorem and without importing it, so that the solution's import closure contains no
`sorry`, together with the class `IsClassicalSolutionFrom` that
`ComparatorChallenges/DeGregorioBlowupExtended.lean` adds. Comparator checks these definitions
against the challenge files. The readings (R1)-(R9) behind them are explained in the challenge
files.

## How it works

Comparator checks that a solution module proves the theorems of a statement file, with the same
definitions, using no axioms beyond `propext`, `Quot.sound` and `Classical.choice`. The statement
files end with a `sorry` proof, so we copy their definitions here instead of importing them.
`Comparator.Solution` proves `DeGregorioBlowup.deGregorio_blowup` from `DeGregorio.blowup`, and
`Comparator.Extended` proves `DeGregorioBlowup.deGregorio_blowup_extended` from
`DeGregorio.blowup_unique`. `Comparator.PrincipalValue` identifies `HasHilbertTransformAt` with
LeanPDE's principal value `HasHilbertPV`, and `Comparator.Dilation` proves that `(1.4)` and
Definition 1.1 are invariant under positive dilation of the profile.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Equations (1.3) to (1.5) and Definition 1.1.
-/

open scoped ContDiff Topology ENNReal
open Filter Set MeasureTheory

namespace DeGregorioBlowup

/-- `v` is the Hilbert transform of `f` at `x`, as a principal value (Reading (R1)):
`H f (x) = (1/π) lim_{ε → 0⁺} ∫_{|x - y| > ε} f(y) / (x - y) dy`, where every truncated integral
exists as a Lebesgue integral. -/
def HasHilbertTransformAt (f : ℝ → ℝ) (x v : ℝ) : Prop :=
  (∀ ε > 0, IntegrableOn (fun y ↦ f y / (x - y)) {y | ε < |x - y|}) ∧
    Tendsto (fun ε ↦ (1 / Real.pi) * ∫ y in {y | ε < |x - y|}, f y / (x - y))
      (𝓝[>] 0) (𝓝 v)

/-- A classical solution of the De Gregorio model `(1.3)` with `a = 1` on `ℝ × [0, T)` (Readings
(R2), (R3)): `w` is `C¹` in `(x, t)`, compactly supported at every time, `u_x = H w` at every point,
`u(0, t) = 0`, and `w_t + u w_x = u_x w` at every point, the time derivative being one-sided at
`t = 0`. -/
structure IsClassicalSolution (T : ℝ) (w : ℝ → ℝ → ℝ) : Prop where
  regular : ContDiffOn ℝ 1 (Function.uncurry w) (univ ×ˢ Ico 0 T)
  compact_support : ∀ t ∈ Ico 0 T, HasCompactSupport (w · t)
  equation : ∃ u ux : ℝ → ℝ → ℝ,
    (∀ t ∈ Ico 0 T, ∀ x, HasHilbertTransformAt (w · t) x (ux x t)) ∧
    (∀ t ∈ Ico 0 T, u 0 t = 0 ∧ ∀ x, HasDerivAt (u · t) (ux x t) x) ∧
    (∀ t ∈ Ico 0 T, ∀ x,
      derivWithin (w x ·) (Ici 0) t + u x t * deriv (w · t) x = ux x t * w x t)

/-- `(w, u)` is a classical solution of `(1.3)` with `a = 1` on `ℝ × [0, T)` from the datum `w₀`
(Reading (R9)): `w` is `C¹` in `(x, t)` on `ℝ × [0, T)`; at every time of `[0, T)` the velocity is
differentiable in `x` with `u_x = H w` at every point and `u(0, t) = 0`; `w_t + u w_x = u_x w` at
every point of `ℝ × (0, T)`; on every `[0, T']` with `T' < T` the vorticity vanishes outside one
bounded interval; and `w(x, 0) = w₀(x)`. -/
structure IsClassicalSolutionFrom (w₀ : ℝ → ℝ) (T : ℝ) (w u : ℝ → ℝ → ℝ) : Prop where
  /-- The vorticity is `C¹` in `(x, t)` up to the initial line. -/
  regular : ContDiffOn ℝ 1 (Function.uncurry w) (univ ×ˢ Ico 0 T)
  /-- The velocity has a derivative in `x` at every point, the Hilbert transform of `w`. -/
  biotSavart : ∀ t ∈ Ico 0 T, ∀ x, ∃ v, HasDerivAt (u · t) v x ∧ HasHilbertTransformAt (w · t) x v
  /-- The velocity vanishes at the origin. -/
  velocity_zero : ∀ t ∈ Ico 0 T, u 0 t = 0
  /-- Equation `(1.3)` at every point of `ℝ × (0, T)`. -/
  equation : ∀ t ∈ Ioo 0 T, ∀ x,
    deriv (w x ·) t + u x t * deriv (w · t) x = deriv (u · t) x * w x t
  /-- On every `[0, T']` with `T' < T` the vorticity vanishes outside one bounded interval. -/
  support : ∀ T' < T, ∃ L, ∀ t ∈ Icc 0 T', ∀ x, L ≤ |x| → w x t = 0
  /-- The vorticity starts from the datum. -/
  initial : ∀ x, w x 0 = w₀ x

/-- `Ω ∈ H¹(ℝ)` with derivative `Ω'` (Reading (R5)): `Ω` and `Ω'` are square integrable and
`Ω b - Ω a = ∫ₐᵇ Ω'` for all `a, b`. -/
def HasH1Derivative (Ω Ω' : ℝ → ℝ) : Prop :=
  MemLp Ω 2 ∧ MemLp Ω' 2 ∧ ∀ a b : ℝ, Ω b - Ω a = ∫ x in a..b, Ω' x

/-- `(Ω, c_l, c_ω)` solves the self-similar equation `(1.4)` with `a = 1`,
`(c_l x + U) Ω_x = (c_ω + U_x) Ω`, `U_x = H Ω`, with `Ω ∈ H¹(ℝ)` (Readings (R2), (R5), (R6)). The
equation holds almost everywhere, with `Ω_x = Ω'` and `U(x) = ∫₀ˣ H Ω`. -/
def IsSelfSimilarProfile (Ω : ℝ → ℝ) (cl cω : ℝ) : Prop :=
  ∃ Ω' V : ℝ → ℝ, HasH1Derivative Ω Ω' ∧ LocallyIntegrable V ∧
    (∀ᵐ x, HasHilbertTransformAt Ω x (V x)) ∧
    ∀ᵐ x, (cl * x + ∫ y in (0 : ℝ)..x, V y) * Ω' x = (cω + V x) * Ω x

/-- The scaling exponent `γ = -c_l / c_ω` of the self-similar solution `(1.5)`,
`ω(x, t) = Ω(x / (T - t)^γ) / ((T - t) |c_ω|)`. -/
noncomputable def scalingExponent (cl cω : ℝ) : ℝ := -cl / cω

/-- The weight `1 + x⁻⁴` chosen in Reading (R7) for the convergence of Definition 1.1: the part
of the paper's weight `φ` that survives dilations. Its value at the null point `x = 0` is
irrelevant. -/
noncomputable def convergenceWeight (x : ℝ) : ℝ := 1 + 1 / x ^ 4

/-- Definition 1.1 for `a = 1`: `w` is a singular solution with blowup time `T` (Reading (R4)), and
`(Ω, c_l, c_ω)` is a solution of `(1.4)` with `Ω ≠ 0` and `c_ω < 0` such that, for some positive
scaling factors `C_ω(t), C_l(t)`, the rescaled solution `C_ω(t) w(C_l(t) x, t)` converges to `Ω`
in the weighted norm `L²((1 + x⁻⁴) dx)` as `t → T⁻` (Reading (R7)). -/
structure IsAsymptoticallySelfSimilarSingularity (T : ℝ) (w : ℝ → ℝ → ℝ) (Ω : ℝ → ℝ)
    (cl cω : ℝ) : Prop where
  blowup : ∀ M : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x, M < |w x t|
  profile : IsSelfSimilarProfile Ω cl cω
  profile_ne_zero : ¬ Ω =ᵐ[volume] 0
  cω_neg : cω < 0
  converges : ∃ Cω Cl : ℝ → ℝ, (∀ t ∈ Ico 0 T, 0 < Cω t ∧ 0 < Cl t) ∧
    Tendsto
      (fun t ↦ ∫⁻ x, ENNReal.ofReal (convergenceWeight x * (Cω t * w (Cl t * x) t - Ω x) ^ 2))
      (𝓝[<] T) (𝓝 0)

/-- Definition 1.1, expanding type: the scaling exponent of the profile is negative. -/
structure IsExpandingAsymptoticallySelfSimilarSingularity (T : ℝ) (w : ℝ → ℝ → ℝ) (Ω : ℝ → ℝ)
    (cl cω : ℝ) : Prop extends IsAsymptoticallySelfSimilarSingularity T w Ω cl cω where
  expanding : scalingExponent cl cω < 0

end DeGregorioBlowup
