/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib

/-!
# Comparator challenge: blowup of the De Gregorio model, with uniqueness, rate and form

Theorem 1 of J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model
for the 3D Euler equations*, arXiv:1905.06387v3: there exist some `C_c^∞` initial data on `ℝ` such
that the solution of the De Gregorio model `(1.3)` with `a = 1`,

  `ω_t + u ω_x = u_x ω`,  `u_x = H ω`,

develops an expanding and asymptotically self-similar singularity in finite time with scaling
exponent `γ = -1` and compactly supported self-similar profile `Ω ∈ H¹(ℝ)`.

The file is written from the paper alone and imports only Mathlib. Every notion is defined here:
the Hilbert transform as a principal value, a classical solution of `(1.3)` on `[0, T)`, the class
of classical solutions from a datum in which it is unique, the self-similar equation `(1.4)`, the
scaling exponent of `(1.5)`, and Definition 1.1. Functions of space and time take position before
time. The paper's vorticity `ω` is `w` in the code, since `ω` is a token in Mathlib.

## Readings

The paper leaves some points open. The choices made here are marked `Reading` below.

* (R1) Hilbert transform. `H f (x) = (1/π) p.v. ∫ f(y) / (x - y) dy`, the convention of the paper
  (Appendix A.1, proof of Lemma A.2, and the kernel `2y / (x² - y²)` for odd `ω` in Section 4.1).
  The principal value is the limit as `ε → 0⁺` of the integral over `|x - y| > ε`, and each
  truncated integral must exist as a Lebesgue integral.
* (R2) Velocity. `(1.3)` fixes only `u_x`. We take `u(0, t) = 0`, the paper's convention
  (`u(L) = ∫₀ᴸ u_x` in Section 4, and `u` odd for the odd solutions it constructs), and likewise
  `U(0) = 0` in `(1.4)`.
* (R3) "The solution". The paper speaks of the solution of `(1.3)` with the given data and
  relies on standard local well-posedness for its smoothness and uniqueness before the blowup time
  (Section 4.1.3); it does not prove them. The challenge asks for the existence of the data and of
  a classical solution with the singularity: `ω` is `C¹` in `(x, t)` on `ℝ × [0, T)`, compactly
  supported at every time, and satisfies `(1.3)` at every point, with the one-sided time derivative
  at `t = 0`. It also asks that this solution and its velocity be the only classical solution from
  the datum in the class of (R9), and that both be `C^∞` in `(x, t)` on `ℝ × [0, T)`.
* (R4) Singular solution with blowup time `T`. `sup_x |ω(x, t)| → ∞` as `t → T⁻`.
* (R5) Profile space. Definition 1.1 asks for `Ω ≠ 0` "in some weighted `H¹` space" that
  Remark 1.2 defers to later sections, and Theorem 1 itself names the space: a compactly supported
  `Ω ∈ H¹(ℝ)`. We require `Ω ∈ H¹(ℝ)` with compact support and `Ω ≠ 0` in `L²`. On the line,
  `Ω ∈ H¹` means that `Ω` and some `Ω' ∈ L²` satisfy `Ω b - Ω a = ∫ₐᵇ Ω'`, which also picks the
  continuous representative. Section 4 (through the argument of Proposition 3.2 and Section 3.3)
  additionally controls `Ω - ω̄` in `L²(φ)` and its derivative in `L²(ψ)`, for the numerical
  profile `ω̄` and the weights `φ` of (4.6) and `ψ` of (4.37). These are the stronger weighted
  conclusions that Remark 1.2 refers to. Theorem 1 states only their `H¹(ℝ)` consequence, and
  this challenge retains that consequence.
* (R6) Profile equation. The paper obtains `(1.4)` for the limit profile as an identity in
  `L²(φ)` (Section 3.3, invoked at the end of Section 4). We require `(1.4)` almost everywhere,
  with `Ω_x = Ω'`, `HΩ` the principal value of (R1) at almost every point, locally integrable, and
  `U(x) = ∫₀ˣ HΩ`.
* (R7) Convergence. Definition 1.1 asks that `C_ω(t) ω(C_l(t) x, t) → Ω` as `t → T⁻` "in some
  weighted `L²` norm", and Remark 1.2 says the norm is specified later for each theorem. For `a = 1`
  it is `L²(φ)` on `(0, L)`, `L = 10`, with the weight `φ` of (4.6), and the paper's rescaled
  solution and profile are odd and supported in `[-L, L]`. By formula (4.6) (with `ω̄_x(0) < 0` and
  `χ₁ = 1` on `[0, 4]`, `x⁴ φ(x)` tends to `5 / (4 |ω̄_x(0)|)` as `x → 0⁺`) and the paper's estimate
  `φ⁻¹ = O((x⁻⁴ + (x - L)⁻²)⁻¹)` in Section 4.4, `φ` is bounded below by a positive multiple of
  `1 + x⁻⁴` on `(0, L)`. We require convergence in `L²((1 + x⁻⁴) dx)` on `ℝ`, which the paper's
  convergence implies, with the paper's own scaling factors (3.1)-(3.3). This keeps less than
  `L²(φ)`: the edge singularity of `φ` at `±L` is left out. The profile equation is invariant under
  `Ω ↦ Ω(μ ·)` and `C_l` is existential, so for a solution like the paper's, whose rescaled support
  stays in a common interval, a dilation moves that support away from any prescribed nonzero point,
  and a fixed edge singularity would not constrain it. Keeping the edge information would need a
  formulation that ties the scaling factors to the support, as the paper's normalization (4.2)
  does; Definition 1.1 asks for no such normalization.
* (R8) Origin regularity. Near the origin `φ ≍ x⁻⁴` and `ψ ≍ x⁻²`, and `ω̄` is smooth with the
  slope of `Ω`, so the paper's `Ω - ω̄ ∈ L²(φ)`, `(Ω - ω̄)_x ∈ L²(ψ)` say near `0` that `Ω` has a
  slope `s` with `(Ω - s x) x⁻² ∈ L²` and `(Ω' - s) x⁻¹ ∈ L²`. The extended theorem states this on
  `(0, ∞)`, which is dilation invariant, with `s` the classical derivative of `Ω` at `0`. It does
  not state the numerical size of `Ω - ω̄`, which needs `ω̄`.
* (R9) Classical solutions from a datum. The paper does not define the class in which its
  solution is unique; this file states uniqueness in the following normalized classical class.
  The vorticity starts from `w₀` and is `C¹` in `(x, t)` on `ℝ × [0, T)`; at every time of
  `[0, T)` the velocity is differentiable in `x`, `u_x = H w` at every point in the sense of (R1),
  and `u(0, t) = 0`; `(1.3)` holds at every point of `ℝ × (0, T)`; and on every `[0, T']` with
  `T' < T` the vorticity vanishes outside one bounded interval, which may grow as `T' → T`. Two
  solutions on `[0, T)` and `[0, T')` are compared on `[0, min T T')`. Smoothness at `t = 0` is
  one-sided in time.

## Main results

* `deGregorio_blowup_extended`: Theorem 1 with the uniqueness and smoothness of the solution, the
  self-similar form `(1.5)`, the blowup rate, Remarks 1.3 and 1.4, and the weighted `H¹`
  regularity of the profile at the origin.

All problem-specific definitions are included here. The theorem's proof is the intentional
Comparator challenge placeholder.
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

/-- The weight `1 + x⁻⁴` chosen in Reading (R7) for the convergence of Definition 1.1, weaker
than the paper's weight `φ`: the part of `φ` that survives dilations. Its value at the null point
`x = 0` is irrelevant. -/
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

/-- Theorem 1 of Chen, Hou and Huang, in the readings (R1)-(R7), with further conclusions about
the same solution and profile: with its velocity `u`, the solution is the only classical solution
from `w₀` in the class of (R9) on the common time interval, and `w` and `u` are `C^∞` in `(x, t)`
on `ℝ × [0, T)`; the self-similar form `(1.5)` up to `o(1/(T - t))` uniformly in `x`; the blowup
rate `(T - t) ‖w(·, t)‖_∞ → ‖Ω‖_∞ / |c_ω|`; Remark 1.3 (`|w(x, t)| ≤ M |x|` on `ℝ × [0, T)`);
Remark 1.4 (boundedness on bounded sets), and moreover `w(x, t) → (s / |c_ω|) x` uniformly on
bounded intervals; and the weighted `H¹` regularity of `Ω` at the origin (a negative slope `s`
with `(Ω' - s)² / x²` and `(Ω - s x)² / x⁴` integrable on `(0, ∞)`, reading (R8)). -/
theorem deGregorio_blowup_extended :
    ∃ w₀ : ℝ → ℝ, ContDiff ℝ ∞ w₀ ∧ HasCompactSupport w₀ ∧
      ∃ T > 0, ∃ w : ℝ → ℝ → ℝ, IsClassicalSolution T w ∧ (∀ x, w x 0 = w₀ x) ∧
        ∃ u : ℝ → ℝ → ℝ, IsClassicalSolutionFrom w₀ T w u ∧
          (∀ (T' : ℝ) (w' u' : ℝ → ℝ → ℝ), IsClassicalSolutionFrom w₀ T' w' u' →
            ∀ t ∈ Ico 0 (min T T'), ∀ x, w' x t = w x t ∧ u' x t = u x t) ∧
          ContDiffOn ℝ ∞ (Function.uncurry w) (univ ×ˢ Ico 0 T) ∧
          ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Ico 0 T) ∧
        ∃ Ω : ℝ → ℝ, ∃ cl cω : ℝ,
          IsExpandingAsymptoticallySelfSimilarSingularity T w Ω cl cω ∧
          scalingExponent cl cω = -1 ∧ HasCompactSupport Ω ∧
          ∃ Ω', HasH1Derivative Ω Ω' ∧
            (∀ ε > 0, ∀ᶠ t in 𝓝[<] T, ∀ x,
              (T - t) * |w x t - Ω (x / (T - t) ^ scalingExponent cl cω) / ((T - t) * |cω|)| ≤
                ε) ∧
            Tendsto (fun t ↦ (T - t) * ⨆ x, |w x t|) (𝓝[<] T) (𝓝 ((⨆ x, |Ω x|) / |cω|)) ∧
            (∃ M, ∀ t ∈ Ico 0 T, ∀ x, |w x t| ≤ M * |x|) ∧
            (∀ R, ∃ M, ∀ t ∈ Ico 0 T, ∀ x ∈ Icc (-R) R, |w x t| ≤ M) ∧
            ∃ s < 0, HasDerivAt Ω s 0 ∧
              (∀ R, ∀ ε > 0, ∀ᶠ t in 𝓝[<] T, ∀ x ∈ Icc (-R) R, |w x t - s / |cω| * x| ≤ ε) ∧
              IntegrableOn (fun x ↦ (Ω' x - s) ^ 2 / x ^ 2) (Ioi 0) ∧
              IntegrableOn (fun x ↦ (Ω x - s * x) ^ 2 / x ^ 4) (Ioi 0) := by
  sorry

end DeGregorioBlowup
