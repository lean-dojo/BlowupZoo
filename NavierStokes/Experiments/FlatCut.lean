/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import NavierStokes.Experiments.Shift
import NavierStokes.Quantitative.Theorem
import Questions.NavierStokes

/-!
# A flat force cut off near the singular point

## Motivation

Can the force of the blowup be set to zero near the singular point at a small cost, and what is
then known about a flow of the cut force? This is a case of question `perturbation` (Hou's
first question: if the force or the starting velocity is changed a little, does the fluid still
blow up?) and of the thought experiment `perturb` of the site (perturb the force or the datum),
in the form "cut the force below a scale".

Theorem 1.1 gives, for every viscosity `ν > 0`, a smooth force `f` of compact support in positive
time and a flow from rest whose speed is unbounded as `t ↑ 1`. For the flows of
`NavierStokesR3.breakdown_refined` the force is flat at the singular point `(t, x) = (1, 0)`:
all its derivatives vanish there (`NavierStokes.FlatAt`, the field `force_flat` of
`NavierStokesR3.RefinedProperties`). The experiment sets the force to zero near the singular
point and asks whether the flow still blows up. This file proves its first step: such a force
can be set to zero in a small ball of space-time around the singular point, with a smooth
cutoff, at a cost that is smaller than every power of the radius in every `C^k` seminorm. The
statement is proved first for every smooth function that is flat at a point. The question of
the experiment, what the flow of the cut force does, is not answered.

## The idea

A function that is flat at a point is smaller than every power of the distance near the point,
and so are all its derivatives: the derivatives of a flat function are flat, and Taylor's
inequality applies to each of them. The part that a cut removes is the function times the
cutoff read at the scale `r`. It vanishes outside the ball of radius `2 r`. By the Leibniz rule
its derivative of order `k` is a sum of products of a derivative of order `i` of the scaled
cutoff, which is at most a constant times `r⁻ⁱ`, and a derivative of order `k - i` of the
function on the ball of radius `2 r`, which is at most `(2 r)^(m + k + 1)`. So the product is
at most a constant times `r · rᵐ`: flatness pays for the loss `r⁻ᵏ` of the cutoff, and one power
of `r` is left to absorb the constant. Finite dimension is used only to bound the derivatives of
the cutoff, whose support is then compact.

For the force, the cut force equals the force at the times `t ≤ 1 - 2 r`. So by uniqueness
before the forces differ, every solution for the cut force has the velocity of the flow until
that time. The force of a flow with the quantitative properties is bounded from below at a
point of every late band, and for a given radius the points of the late bands lie in the ball
in which the cut force vanishes. So the cut changes the force.

**Flat functions.** Let `E` and `F` be real normed spaces and `f : E → F`. The derivatives of a
function that is flat at `x₀` are flat at `x₀` (`flatAt_iteratedFDeriv`). No smoothness is
needed: `‖Dᵐ (Dᵏ f) x‖ = ‖Dᵐ⁺ᵏ f x‖` at every point, for every function
(`norm_iteratedFDeriv_iteratedFDeriv`). `Dᵏ f` is the Fréchet derivative of order `k`, with the
operator norm.

**The cut.** A cutoff is a smooth function `χ : E → ℝ` with `0 ≤ χ ≤ 1`, `χ = 1` on the closed
unit ball and `χ = 0` at the points of norm at least `2` (`Cutoff`). The function `f` cut at the
radius `r` around `x₀` is

`cut χ x₀ r f x = (1 - χ ((x - x₀) / r)) f x`.

For a cutoff `χ` and `r > 0` it vanishes where `‖x - x₀‖ ≤ r` and equals `f` where
`‖x - x₀‖ ≥ 2 r` (`cut_eq_zero`, `cut_eq_self`). It is smooth if `χ` and `f` are
(`contDiff_cut`), and its closed support lies in the closed support of `f`
(`tsupport_cut_subset`, `hasCompactSupport_cut`).

**The force.** Space-time is `ℝ × ℝ³` with the norm `max (|t|, ‖x‖)`, so the ball of radius `ρ`
around the singular point is the set `|t - 1| < ρ`, `‖x‖ < ρ`. The cut force is
`cutForce χ r f = cut χ (1, 0) r f`. For a cutoff `χ` and `r > 0` it vanishes where
`|t - 1| ≤ r` and `‖x‖ ≤ r`, it equals `f` where `max (|t - 1|, ‖x‖) ≥ 2 r`, so at the times
`t ≤ 1 - 2 r`, and it has compact support in positive time if `f` has (`cutForce_eq_zero`,
`cutForce_eq_of_le`, `cutForce_eq`, `cutForce_support`).

## Main results

The statements on flat functions hold for all real normed spaces `E`, `F`, every function with
the stated properties and every cutoff; finite dimension of `E` is asked where it is named. In
the estimates for the cut, `f` is smooth on a ball around `x₀`; for a function that is smooth on
the whole space every ball can be taken.

* **definition** `NavierStokes.Experiments.FlatCut.Cutoff`: `Cutoff χ` says that `χ : E → ℝ` is
  smooth, `0 ≤ χ ≤ 1`, `χ = 1` where `‖x‖ ≤ 1` and `χ = 0` where `‖x‖ ≥ 2`.
* **general lemma** `NavierStokes.Experiments.FlatCut.exists_cutoff` (the instance of the hypothesis
  `Cutoff χ`): a cutoff exists on every real normed space with smooth bump functions, so on
  every finite-dimensional space and on space-time.
* **definition** `NavierStokes.Experiments.FlatCut.cut`: `cut χ x₀ r f` is the function
  `x ↦ (1 - χ (r⁻¹ • (x - x₀))) • f x`.
* **definition** `NavierStokes.Experiments.FlatCut.cutForce`: `cutForce χ r f` is the force `f`
  cut at the radius `r` around the singular point `(1, 0)`.
* **general lemma** `NavierStokes.Experiments.FlatCut.norm_iteratedFDeriv_iteratedFDeriv`,
  `flatAt_iteratedFDeriv`: the two statements on the derivatives of a flat function above.
* **general lemma** `NavierStokes.Experiments.FlatCut.exists_norm_iteratedFDeriv_le`: if `f` is
  smooth on a ball around `x₀` and flat at `x₀`, then for all `k` and `m` there is a smaller ball on
  which `‖Dᵏ f x‖ ≤ ‖x - x₀‖ᵐ / m!`. For `k = 0` this is `NavierStokes.FlatAt.exists_norm_le`.
* **general lemma** `NavierStokes.Experiments.FlatCut.norm_iteratedFDeriv_scale_le`: if `g` is `i`
  times continuously differentiable and `‖Dⁱ g‖ ≤ C` everywhere, the derivative of order `i` of
  `y ↦ g ((y - x₀) / r)` has norm at most `C r⁻ⁱ`, for `r > 0`.
* **general lemma** `NavierStokes.Experiments.FlatCut.norm_iteratedFDeriv_sub_cut_le`: the explicit
  bound. For a cutoff `χ`, a function `f` that is smooth on the ball of radius `ρ₀` around `x₀`, and
  `0 < r ≤ 1` with `2 r < ρ₀`: if `C` bounds the derivatives of `χ` of the orders `i ≤ k` and `b`
  bounds the derivatives of `f` of the orders `j ≤ k` on the closed ball of radius `2 r` around
  `x₀`, then `‖Dᵏ (f - cut χ x₀ r f) x‖ ≤ 2ᵏ C r⁻ᵏ b` at every point `x`. No flatness is assumed.
* **general lemma** `NavierStokes.Experiments.FlatCut.exists_sub_cut_le_of_bound`: the main
  statement in every real normed space `E`, for a cutoff whose derivatives of the orders `i ≤ k` are
  bounded.
* **general lemma** `NavierStokes.Experiments.FlatCut.exists_sub_cut_le`: the main statement. Let
  `E` be finite-dimensional, `χ` a cutoff and `f` smooth on a ball around `x₀` and flat at `x₀`.
  Then for all `k` and `m` there is `r₀ > 0` such that for every `0 < r ≤ r₀`, every order `j ≤ k`
  and every point `x` of `E`, `‖Dʲ (f - cut χ x₀ r f) x‖ ≤ rᵐ`. The radius `r₀` depends on `k`,
  `m`, `f`, `x₀`, the ball and `χ`. It is not computed.
* **general lemma** `NavierStokes.Experiments.FlatCut.exists_iteratedFDeriv_sub_cut_le` is the
  statement for the one order `k`.
* **general lemma** `NavierStokes.Experiments.FlatCut.exists_norm_sub_cut_le`: the case `k = 0`,
  `‖f x - cut χ x₀ r f x‖ ≤ rᵐ`, in every real normed space.
* **family** `NavierStokes.Experiments.FlatCut.exists_cutForce_close`: let `(u, p, f)` have the
  properties of Theorem 1.1 at a viscosity `ν` and `RefinedProperties`, and let `χ` be a cutoff
  on space-time. For all `k` and `m` there is `r₀ > 0` such that for every `0 < r ≤ r₀` the cut
  force is smooth, has compact support in positive time, equals `f` at the times
  `t ≤ 1 - 2 r`, vanishes where `|t - 1| ≤ r` and `‖x‖ ≤ r`, and every derivative of
  `f - cutForce χ r f` of an order `j ≤ k` has norm at most `rᵐ` at every point of space-time.
* **all** `NavierStokes.Experiments.FlatCut.velocity_eq_of_cut`: for every flow with the
  properties of Theorem 1.1 at a viscosity `ν > 0`, every cutoff and every `r > 0`, every global
  smooth solution of bounded energy for the cut force, from rest, has the velocity `u` at the
  times `0 ≤ t ≤ 1 - 2 r`. The statement does not say that such a solution exists.
* **family** `NavierStokes.Experiments.FlatCut.velocity_origin_of_cut`: for the flows with
  `RefinedProperties` at a viscosity `ν > 0` and small `r`, the velocity of such a solution at
  the origin at the time `1 - 2 r` is `j (2 r)^(-(1/2 + h)) e_z`. The statement does not say
  that such a solution exists.
* **family** `NavierStokes.Experiments.FlatCut.exists_le_norm_sub_cutForce`: let `(u, p, f)`
  have `NavierStokesR3.QuantitativeProperties ν a₀ C`. These are the flows of
  `NavierStokesR3.breakdown_quantitative`, whose force oscillates in the angle in every band
  from some band on. There are `0 < h ≤ 1/1000`, `C₀ > 0` and `n₁` such that for every band
  `n ≥ n₁` and every `r ≥ C₀ 2^(-(1/2 - h) n)` the change `‖f - cutForce χ r f‖` is at least
  `√ν exp (-(C + 1) n²)` at a point with `0 < t < 1`.
* **family** `NavierStokes.Experiments.FlatCut.exists_cutForce_ne`: for the same flows, every
  cutoff `χ` and every `r > 0`, the cut force differs from `f` at a point with `0 < t < 1`.
* **construction** `NavierStokes.Experiments.FlatCut.exists_schedule_cutForce`: there is a
  schedule `a` such that for every `ν > 0`, the named fields `NavierStokesR3.scheduleVelocity ν a`,
  `schedulePressure ν a`, every force that gives them the properties of Theorem 1.1 and every
  cutoff: the force has no global smooth solution of bounded energy from rest, the cut force
  differs from the force for every `r > 0`, and the conclusions of `exists_cutForce_close` and
  `velocity_eq_of_cut` hold. So the hypotheses of these theorems hold for a flow.

So for a flow with the properties of Theorem 1.1 and `QuantitativeProperties`, the supremum over
space-time of `‖f - cutForce χ r f‖` at the radius `r = C₀ 2^(-(1/2 - h) n)` lies between
`√ν exp (-(C + 1) n²)` and `rᵐ`, for every `m` and every band `n` from some band on, which
depends on `m`.

## Relations

* Uses, of the older libraries: `NavierStokes.FlatAt.exists_norm_le` (Taylor's inequality for a
  flat function; `exists_norm_iteratedFDeriv_le` applies it to the derivatives), the theorem
  `NavierStokesR3.QuantitativeProperties.force_norm_ge` and
  `NavierStokes.ForceGevrey.norm_sub_singular_le_pow` (the lower bound for the force at a point
  of every late band, and the distance of that point from the singular point), and
  `NavierStokesR3.breakdown_quantitative` (the named fields).
* Uses `NavierStokes.Experiments.Shift.velocity_eq_of_scale` (uniqueness before the forces
  differ): `velocity_eq_of_cut` is its case `Q = 2 r` for the cut force.
* Inside the module: `exists_sub_cut_le` is the corollary of `exists_sub_cut_le_of_bound` for a
  finite-dimensional space, and that theorem follows from the explicit bound
  `norm_iteratedFDeriv_sub_cut_le` and `exists_norm_iteratedFDeriv_le`.
  `exists_iteratedFDeriv_sub_cut_le` is the order `j = k` of `exists_sub_cut_le`, and
  `exists_norm_sub_cut_le` is the case `k = 0` of `exists_sub_cut_le_of_bound`, for which the
  bound `χ ≤ 1` is the only bound for the cutoff that is needed. `exists_cutForce_close`
  is `exists_sub_cut_le` for the force of a flow. `velocity_origin_of_cut` is a corollary of
  `velocity_eq_of_cut` and of the property `origin` of `NavierStokesR3.RefinedProperties`.
  `exists_cutForce_ne` is a corollary of `exists_le_norm_sub_cutForce`.
  `exists_schedule_cutForce` is the instance of these theorems for the fields of
  `NavierStokesR3.breakdown_quantitative`.
* `flatAt_iteratedFDeriv` is the statement for the iterated derivatives `Dᵏ f`. The statement
  for the Fréchet derivative `fderiv ℝ f` is `NavierStokes.ForceCurl.flatAt_fderiv` of the
  folder `NavierStokes/ForceCurl`, which is not imported here. No theorem links the two.
* Used by `NavierStokes.Experiments.FlatAverage`: `exists_norm_iteratedFDeriv_le` gives the
  bounds of `NavierStokes.Experiments.FlatAverage.exists_sub_angularAverage_le`. That module
  treats another change of the force, the angular average, and shows with
  `NavierStokes.Experiments.FlatAverage.flat_change_not_decisive` that a change which is flat at
  the singular point does not decide whether the flow blows up.

## What stays open

Nothing is proved about a solution for the cut force after the time `1 - 2 r`. It is not proved
that the cut force has a global smooth solution of bounded energy, nor that it has none: whether
the flow of the cut force stays smooth is the open question of the experiment. What is proved is
that every such solution has the velocity of the flow of Theorem 1.1 until the time `1 - 2 r`.

The main estimate is an upper bound for the change of the force. The lower bound is proved for
the flows with `QuantitativeProperties` only, and for the values of the force, not for its
derivatives. For the flows of `NavierStokesR3.breakdown_refined` it is not proved that the cut
force differs from the force: a force that vanishes on a ball around the singular point is not
changed by the cut at small radii, and the force of that theorem is not shown to be nonzero near
the point. The two bounds are far apart, and the lower bound is itself smaller than every power
of the radius.

The cut is inside a ball of space-time around the one point `(1, 0)`. The force is not changed
outside the set `|t - 1| < 2 r`, `‖x‖ < 2 r`, so it is not changed at the times close to `1` away
from the origin. A force that is set to zero at all points with `1 - t < Q`, or at all points
where the similarity scale of the construction is below `Q` (`PhysicalWaveSum.physicalQ`; on the
plane `z = 0` this scale is `1 - t` for `t < 1`), is not treated. These sets are not contained in
a small ball around the singular point, and the properties used here give flatness at the one
point `(1, 0)`, not at the other points of the time slice `t = 1`. The ball contains points with
`t ≥ 1`. There the properties of Theorem 1.1 do not tie the force to the flow, and the cut
changes the force there as well.

The `C^k` seminorms are the suprema over the space of the operator norms of the Fréchet
derivatives of the orders `j ≤ k`; for the force these are derivatives in `(t, x)` together. No
other norm is treated. The proof of the statement for the force uses three properties of the
flow only: the force is smooth, has compact support in positive time and is flat at `(1, 0)`.

## Implementation notes

The proof of the main statement is the Leibniz bound `norm_iteratedFDerivWithin_smul_le` for
`f - cut χ x₀ r f = χ ((· - x₀) / r) • f`. With the bound `C` for the derivatives of the cutoff
the product of the idea is at most `2ᵏ C 2^(m + k + 1) r · rᵐ`. Finite dimension is used for the
bounds `C` only (`HasCompactSupport.exists_bound_iteratedFDeriv`). The function `f` is asked to
be smooth on a ball around `x₀` only, as in `NavierStokes.FlatAt.exists_norm_le`: outside the
ball of radius `2 r` the part that the cut removes vanishes. The lemmas on flat functions are
general and can move next to `NavierStokes.FlatAt`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Lemma 10.2, (10.6): the derivatives of the force vanish at the singular point;
  Lemma 10.5: the comparison with a solution of compact support.
-/

open Filter
open scoped Topology ContDiff Nat

namespace NavierStokes.Experiments.FlatCut

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## The derivatives of a flat function -/

/-- **A derivative of a derivative.** For every function `f` between real normed spaces, all
orders `k`, `m` and every point `x`: the derivative of order `m` of the function `Dᵏ f` has at
`x` the norm of `Dᵐ⁺ᵏ f x`. No smoothness is assumed.

Why it matters: it shows, without any smoothness, that the derivatives of a flat function are
flat (`flatAt_iteratedFDeriv`).
Proof idea: induction on `k`. The derivative of order `k + 1` is the Fréchet derivative of the
derivative of order `k`, read through a linear isometry equivalence, and such an equivalence
keeps the norms of the iterated derivatives. -/
theorem norm_iteratedFDeriv_iteratedFDeriv (f : E → F) (k m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m (iteratedFDeriv ℝ k f) x‖ = ‖iteratedFDeriv ℝ (m + k) f x‖ := by
  induction k generalizing m with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
      Nat.add_zero]
  | succ k ih =>
    have h1 := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := ℝ)
      (F := E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) F)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).symm
      (fderiv ℝ (iteratedFDeriv ℝ k f)) x m
    rw [iteratedFDeriv_succ_eq_comp_left (n := k), h1, norm_iteratedFDeriv_fderiv, ih (m + 1),
      show m + 1 + k = m + (k + 1) by omega]

/-- **The derivatives of a flat function are flat.** If `f` is flat at `x₀`, then for every `k`
the function `Dᵏ f`, with values in the `k`-linear maps, is flat at `x₀`. No smoothness is
assumed. The case of the Fréchet derivative `fderiv ℝ f` is `NavierStokes.ForceCurl.flatAt_fderiv`
in the folder `NavierStokes/ForceCurl`, which is not imported here.

Why it matters: Taylor's inequality for a flat function then applies to every derivative
(`exists_norm_iteratedFDeriv_le`).
Proof idea: the derivative of order `m` of `Dᵏ f` at `x₀` has the norm of `Dᵐ⁺ᵏ f x₀`
(`norm_iteratedFDeriv_iteratedFDeriv`), which is zero. -/
theorem flatAt_iteratedFDeriv {f : E → F} {x₀ : E} (hflat : FlatAt f x₀) (k : ℕ) :
    FlatAt (iteratedFDeriv ℝ k f) x₀ := fun m ↦
  norm_eq_zero.1 (by rw [norm_iteratedFDeriv_iteratedFDeriv, hflat (m + k), norm_zero])

/-- **Every derivative of a flat function is smaller than every power of the distance.** If `f`
is smooth on the ball of radius `ρ₀ > 0` around `x₀` and flat at `x₀`, then for all `k` and `m`
there is `0 < ρ ≤ ρ₀` with `‖Dᵏ f x‖ ≤ ‖x - x₀‖ᵐ / m!` for every `x` in the ball of radius `ρ`
around `x₀`. The radius `ρ` depends on `k`, `m` and `f`. For `k = 0` this is
`NavierStokes.FlatAt.exists_norm_le`.

Why it matters: this bound makes a cut near a flat point cheap (`exists_sub_cut_le_of_bound`),
and it bounds the change of a flat field under the angular average
(`NavierStokes.Experiments.FlatAverage.exists_sub_angularAverage_le`).
Proof idea: `Dᵏ f` is smooth on the ball and flat at `x₀` (`flatAt_iteratedFDeriv`), so
`NavierStokes.FlatAt.exists_norm_le` applies to it. -/
theorem exists_norm_iteratedFDeriv_le {f : E → F} {x₀ : E} (hflat : FlatAt f x₀) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hf : ContDiffOn ℝ ∞ f (Metric.ball x₀ ρ₀)) (k m : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ x ∈ Metric.ball x₀ ρ,
      ‖iteratedFDeriv ℝ k f x‖ ≤ ‖x - x₀‖ ^ m / m ! := by
  have hk : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ k f) (Metric.ball x₀ ρ₀) := fun x hx ↦
    (contDiffAt_infty.2 fun n ↦
      (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).iteratedFDeriv_right (m := n) (i := k)
        (mod_cast le_top)).contDiffWithinAt
  exact (flatAt_iteratedFDeriv hflat k).exists_norm_le hρ₀ hk m

/-! ## Cutoffs and the cut function -/

/-- A cutoff on the normed space `E`: a smooth function `χ : E → ℝ` with values in `[0, 1]` that
is `1` on the closed unit ball and `0` at every point of norm at least `2`. -/
structure Cutoff (χ : E → ℝ) : Prop where
  /-- The cutoff is smooth. -/
  smooth : ContDiff ℝ ∞ χ
  /-- The cutoff is `1` on the closed unit ball. -/
  eq_one : ∀ x : E, ‖x‖ ≤ 1 → χ x = 1
  /-- The cutoff is `0` at every point of norm at least `2`. -/
  eq_zero : ∀ x : E, 2 ≤ ‖x‖ → χ x = 0
  /-- The cutoff is nonnegative. -/
  nonneg : ∀ x : E, 0 ≤ χ x
  /-- The cutoff is at most `1`. -/
  le_one : ∀ x : E, χ x ≤ 1

variable (E) in
/-- **Cutoffs exist.** Every real normed space with smooth bump functions has a cutoff: the bump
function of Mathlib with the radii `1` and `2` around the origin. Finite-dimensional spaces and
inner product spaces have smooth bump functions.

Why it matters: the hypothesis `Cutoff χ` of the theorems of this file can be met; the `example`
at the end of the file applies this statement to space-time.
Proof idea: the bump function with the radii `1` and `2` is smooth, has values in `[0, 1]`, is
one on the closed unit ball and zero at the points of norm at least `2`. -/
theorem exists_cutoff [HasContDiffBump E] : ∃ χ : E → ℝ, Cutoff χ := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b, b.contDiff, fun x hx ↦ b.one_of_mem_closedBall ?_, fun x hx ↦ b.zero_of_le_dist ?_,
    fun _ ↦ b.nonneg, fun _ ↦ b.le_one⟩
  · exact mem_closedBall_zero_iff.2 hx
  · rw [dist_zero_right]
    exact hx

/-- A cutoff on a finite-dimensional space has compact support: it vanishes outside the closed
ball of radius `2`. -/
theorem Cutoff.hasCompactSupport [FiniteDimensional ℝ E] {χ : E → ℝ} (hχ : Cutoff χ) :
    HasCompactSupport χ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) 2) fun x hx ↦
    hχ.eq_zero x (not_le.1 fun h ↦ hx (mem_closedBall_zero_iff.2 h)).le

/-- The function `f` cut at the radius `r` around `x₀` with the function `χ`:
`cut χ x₀ r f x = (1 - χ (r⁻¹ • (x - x₀))) • f x`. For a cutoff `χ` and `r > 0` it vanishes on
the closed ball of radius `r` around `x₀` and equals `f` outside the open ball of radius `2 r`
(`cut_eq_zero`, `cut_eq_self`). -/
noncomputable def cut (χ : E → ℝ) (x₀ : E) (r : ℝ) (f : E → F) : E → F :=
  fun x ↦ (1 - χ (r⁻¹ • (x - x₀))) • f x

/-- The value of the cut function: `cut χ x₀ r f x = (1 - χ (r⁻¹ • (x - x₀))) • f x`. -/
theorem cut_apply (χ : E → ℝ) (x₀ : E) (r : ℝ) (f : E → F) (x : E) :
    cut χ x₀ r f x = (1 - χ (r⁻¹ • (x - x₀))) • f x := rfl

/-- For `r > 0` the point `r⁻¹ • (x - x₀)` has norm `‖x - x₀‖ / r`. -/
private theorem norm_inv_smul_sub {r : ℝ} (hr : 0 < r) (x x₀ : E) :
    ‖r⁻¹ • (x - x₀)‖ = ‖x - x₀‖ / r := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div]

/-- For a cutoff `χ` and `r > 0`, the cut function vanishes at every point `x` with
`‖x - x₀‖ ≤ r`. -/
theorem cut_eq_zero {χ : E → ℝ} (hχ : Cutoff χ) {x₀ x : E} {r : ℝ} (hr : 0 < r)
    (hx : ‖x - x₀‖ ≤ r) (f : E → F) : cut χ x₀ r f x = 0 := by
  have h1 : ‖r⁻¹ • (x - x₀)‖ ≤ 1 := by
    rw [norm_inv_smul_sub hr]
    exact (div_le_one hr).2 hx
  rw [cut_apply, hχ.eq_one _ h1, sub_self, zero_smul]

/-- For a cutoff `χ` and `r > 0`, the cut function equals `f` at every point `x` with
`2 r ≤ ‖x - x₀‖`. -/
theorem cut_eq_self {χ : E → ℝ} (hχ : Cutoff χ) {x₀ x : E} {r : ℝ} (hr : 0 < r)
    (hx : 2 * r ≤ ‖x - x₀‖) (f : E → F) : cut χ x₀ r f x = f x := by
  have h2 : 2 ≤ ‖r⁻¹ • (x - x₀)‖ := by
    rw [norm_inv_smul_sub hr]
    exact (le_div_iff₀ hr).2 hx
  rw [cut_apply, hχ.eq_zero _ h2, sub_zero, one_smul]

/-- For a smooth `χ`, the function `x ↦ χ (r⁻¹ • (x - x₀))` is smooth. -/
private theorem contDiff_scale {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (x₀ : E) (r : ℝ) :
    ContDiff ℝ ∞ fun x : E ↦ χ (r⁻¹ • (x - x₀)) :=
  hχ.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)

/-- The cut function is smooth if `χ` and `f` are, for every point `x₀` and every real `r`. -/
theorem contDiff_cut {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) {f : E → F} (hf : ContDiff ℝ ∞ f)
    (x₀ : E) (r : ℝ) : ContDiff ℝ ∞ (cut χ x₀ r f) :=
  (contDiff_const.sub (contDiff_scale hχ x₀ r)).smul hf

/-- The closed support of the cut function lies in the closed support of `f`, for every function
`χ`. -/
theorem tsupport_cut_subset (χ : E → ℝ) (x₀ : E) (r : ℝ) (f : E → F) :
    tsupport (cut χ x₀ r f) ⊆ tsupport f :=
  tsupport_smul_subset_right _ f

/-- If `f` has compact support, so has the cut function, for every function `χ`. -/
theorem hasCompactSupport_cut (χ : E → ℝ) (x₀ : E) (r : ℝ) {f : E → F}
    (hf : HasCompactSupport f) : HasCompactSupport (cut χ x₀ r f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_cut_subset χ x₀ r f)

/-- The part that the cut removes: `f x - cut χ x₀ r f x = χ (r⁻¹ • (x - x₀)) • f x`. -/
theorem sub_cut (χ : E → ℝ) (x₀ : E) (r : ℝ) (f : E → F) :
    (fun y ↦ f y - cut χ x₀ r f y) = fun y ↦ χ (r⁻¹ • (y - x₀)) • f y := by
  funext y
  rw [cut_apply, sub_smul, one_smul, sub_sub_cancel]

/-! ## The derivatives of the part that the cut removes -/

/-- **The derivatives of a function read at the scale `r`.** Let `g` be `i` times continuously
differentiable with `‖Dⁱ g y‖ ≤ C` at every point `y`, and let `r > 0`. Then the derivative of
order `i` of `y ↦ g (r⁻¹ • (y - x₀))` has norm at most `C r⁻ⁱ` at every point.

Why it matters: this is the loss `r⁻ⁱ` of the scaled cutoff in the Leibniz bound of
`norm_iteratedFDeriv_sub_cut_le`.
Proof idea: the function is `g` composed with the linear map `r⁻¹ • id`, of norm at most `r⁻¹`,
and a translation. The derivative of order `i` of a composition with a continuous linear map is
the derivative of `g` composed with the map in each of its `i` arguments. -/
theorem norm_iteratedFDeriv_scale_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → G} {i : ℕ} (hg : ContDiff ℝ i g) {C : ℝ}
    (hC : ∀ y : E, ‖iteratedFDeriv ℝ i g y‖ ≤ C) (x₀ : E) {r : ℝ} (hr : 0 < r) (x : E) :
    ‖iteratedFDeriv ℝ i (fun y ↦ g (r⁻¹ • (y - x₀))) x‖ ≤ C * r⁻¹ ^ i := by
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] E, L = r⁻¹ • ContinuousLinearMap.id ℝ E := ⟨_, rfl⟩
  have hfun : (fun y : E ↦ g (r⁻¹ • (y - x₀))) = fun y ↦ (g ∘ L) (y - x₀) := by
    funext y
    simp [hL]
  have hnorm : ‖L‖ ≤ r⁻¹ := by
    have h := norm_smul_le r⁻¹ (ContinuousLinearMap.id ℝ E)
    rw [Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← hL] at h
    exact h.trans (mul_le_of_le_one_right (inv_nonneg.2 hr.le) ContinuousLinearMap.norm_id_le)
  rw [hfun, iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := g ∘ L) i x₀ x,
    L.iteratedFDeriv_comp_right hg (x - x₀) le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (hC _) (pow_le_pow_left₀ (norm_nonneg _) hnorm i) (by positivity)
    ((norm_nonneg _).trans (hC x))

/-- **The explicit bound for the part that the cut removes.** Let `χ` be a cutoff, let `f` be
smooth on the ball of radius `ρ₀` around `x₀`, and let `0 < r ≤ 1` with `2 r < ρ₀`. Let `C` bound
the norms of the derivatives of `χ` of every order `i ≤ k` at every point, and let `b` bound the
norms of the derivatives of `f` of every order `j ≤ k` at the points `y` with `‖y - x₀‖ ≤ 2 r`.
Then at every point `x` of the space, `‖Dᵏ (f - cut χ x₀ r f) x‖ ≤ 2ᵏ C r⁻ᵏ b`. No flatness is
assumed, and nothing is assumed on `f` outside the ball: there the part that the cut removes
vanishes.

Why it matters: it is the estimate behind the main statement, with explicit constants and
without flatness: the cut costs the size `b` of `f` near `x₀` times `2ᵏ C r⁻ᵏ`.
Proof idea: the part that the cut removes is the scaled cutoff times `f`. It vanishes near every
point outside the ball of radius `2 r`. At a point of that ball the Leibniz rule bounds its
derivative of order `k` by the sum over `i ≤ k` of `(k choose i) C r⁻ⁱ b`, and the binomial
coefficients add up to `2ᵏ`. -/
theorem norm_iteratedFDeriv_sub_cut_le {χ : E → ℝ} (hχ : Cutoff χ) {f : E → F} {x₀ : E}
    {ρ₀ : ℝ} (hf : ContDiffOn ℝ ∞ f (Metric.ball x₀ ρ₀)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrρ : 2 * r < ρ₀) {k : ℕ} {C b : ℝ}
    (hC : ∀ i ≤ k, ∀ y : E, ‖iteratedFDeriv ℝ i χ y‖ ≤ C)
    (hb : ∀ j ≤ k, ∀ y : E, ‖y - x₀‖ ≤ 2 * r → ‖iteratedFDeriv ℝ j f y‖ ≤ b) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y ↦ f y - cut χ x₀ r f y) x‖ ≤ 2 ^ k * C * r⁻¹ ^ k * b := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le k) x)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb k le_rfl x₀ (by
    rw [sub_self, norm_zero]
    positivity))
  have hinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
  -- The part that the cut removes is the scaled cutoff times `f`.
  rw [sub_cut]
  rcases lt_or_ge (2 * r) ‖x - x₀‖ with hx | hx
  · -- Near such a point the scaled cutoff vanishes.
    have hopen : IsOpen {y : E | 2 * r < ‖y - x₀‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hev : (fun y ↦ χ (r⁻¹ • (y - x₀)) • f y) =ᶠ[𝓝 x] fun _ ↦ (0 : F) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      have h2 : 2 ≤ ‖r⁻¹ • (y - x₀)‖ := by
        rw [norm_inv_smul_sub hr]
        exact (le_div_iff₀ hr).2 (le_of_lt hy)
      rw [hχ.eq_zero _ h2, zero_smul]
    have h0 : iteratedFDeriv ℝ k (fun y ↦ χ (r⁻¹ • (y - x₀)) • f y) x = 0 :=
      (hev.iteratedFDeriv ℝ k).eq_of_nhds.trans (flatAt_zero x k)
    rw [h0, norm_zero]
    positivity
  · -- Such a point lies in the ball on which `f` is smooth.
    have hxs : x ∈ Metric.ball x₀ ρ₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    rw [← iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hxs]
    -- The Leibniz bound for the product of the scaled cutoff and `f`.
    refine (norm_iteratedFDerivWithin_smul_le (contDiff_scale hχ.smooth x₀ r).contDiffOn hf
      Metric.isOpen_ball.uniqueDiffOn hxs (n := k) (mod_cast le_top)).trans ?_
    -- Each term: the scaled cutoff costs `C r⁻ⁱ ≤ C r⁻ᵏ`, and `f` is at most `b` near `x₀`.
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) *
            ‖iteratedFDerivWithin ℝ i (fun y ↦ χ (r⁻¹ • (y - x₀))) (Metric.ball x₀ ρ₀) x‖ *
          ‖iteratedFDerivWithin ℝ (k - i) f (Metric.ball x₀ ρ₀) x‖ ≤
            (k.choose i : ℝ) * (C * r⁻¹ ^ k * b) := by
      intro i hi
      rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball hxs,
        iteratedFDerivWithin_of_isOpen (k - i) Metric.isOpen_ball hxs]
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have h1 := norm_iteratedFDeriv_scale_le (hχ.smooth.of_le (mod_cast le_top)) (hC i hik)
        x₀ hr x
      have h2 : C * r⁻¹ ^ i ≤ C * r⁻¹ ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hinv hik) hC0
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (h1.trans h2) (hb (k - i) (Nat.sub_le k i) x hx)
        (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _)
    -- The binomial coefficients add up to `2ᵏ`.
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    ring

/-- **A flat function cut near its flat point, with a cutoff of bounded derivatives.** Let `E` be
a real normed space, `χ` a cutoff on `E` and `C` a bound for the norms of the derivatives of `χ`
of every order `i ≤ k` at every point. Let `f` be smooth on the ball of radius `ρ₀ > 0` around
`x₀` and flat at `x₀`. Then for every `m` there is `r₀ > 0` such that for every `0 < r ≤ r₀`,
every order `j ≤ k` and every point `x` of `E`, `‖Dʲ (f - cut χ x₀ r f) x‖ ≤ rᵐ`. The radius `r₀`
depends on `k`, `m`, `C`, `f`, `x₀` and `ρ₀`.

Why it matters: it is the main statement without finite dimension: of the cutoff the estimate
needs only a bound for its derivatives up to the order `k`.
Proof idea: on a small ball the derivatives of `f` of the orders `j ≤ k` are at most
`‖y - x₀‖^(m + k + 1)` (`exists_norm_iteratedFDeriv_le`). The explicit bound
`norm_iteratedFDeriv_sub_cut_le` with `b = (2 r)^(m + k + 1)` gives `2ᵏ C 2^(m + k + 1) r · rᵐ`,
and `r₀` is so small that the factor in front of `rᵐ` is at most one. -/
theorem exists_sub_cut_le_of_bound {χ : E → ℝ} (hχ : Cutoff χ) {f : E → F} {x₀ : E}
    (hflat : FlatAt f x₀) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hf : ContDiffOn ℝ ∞ f (Metric.ball x₀ ρ₀))
    {k : ℕ} {C : ℝ} (hC : ∀ i ≤ k, ∀ y : E, ‖iteratedFDeriv ℝ i χ y‖ ≤ C) (m : ℕ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ j ≤ k, ∀ x : E,
      ‖iteratedFDeriv ℝ j (fun y ↦ f y - cut χ x₀ r f y) x‖ ≤ r ^ m := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le k) x₀)
  have hfac : (1 : ℝ) ≤ (m + k + 1)! := by exact_mod_cast (m + k + 1).factorial_pos
  -- A ball on which the derivatives of the orders `j ≤ k` are at most `‖y - x₀‖^(m + k + 1)`.
  have hev : ∀ᶠ y in 𝓝 x₀, ∀ j ∈ Finset.range (k + 1),
      ‖iteratedFDeriv ℝ j f y‖ ≤ ‖y - x₀‖ ^ (m + k + 1) := by
    rw [eventually_all_finset]
    intro j _
    obtain ⟨ρ, hρ, -, h⟩ := exists_norm_iteratedFDeriv_le hflat hρ₀ hf j (m + k + 1)
    exact Metric.eventually_nhds_iff_ball.2
      ⟨ρ, hρ, fun y hy ↦ (h y hy).trans (div_le_self (by positivity) hfac)⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  -- The constant `S` of the product bound. The radius `r₀` below gives `S r ≤ 1`.
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 ^ k * C * 2 ^ (m + k + 1) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    positivity
  refine ⟨min (min 1 (min ρ ρ₀ / 3)) (S + 1)⁻¹,
    lt_min (lt_min one_pos (div_pos (lt_min hρ hρ₀) (by norm_num))) (by positivity),
    fun r hr hr₀ j hj x ↦ ?_⟩
  have hr1 : r ≤ 1 := hr₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr3 : r ≤ min ρ ρ₀ / 3 := hr₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrρ : 2 * r < ρ := by linarith [min_le_left ρ ρ₀]
  have hrρ₀ : 2 * r < ρ₀ := by linarith [min_le_right ρ ρ₀]
  have hrS : r ≤ (S + 1)⁻¹ := hr₀.trans (min_le_right _ _)
  have hinv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
  -- On the ball of radius `2 r` the derivatives of `f` are at most `(2 r)^(m + k + 1)`.
  have hb : ∀ i ≤ j, ∀ y : E, ‖y - x₀‖ ≤ 2 * r →
      ‖iteratedFDeriv ℝ i f y‖ ≤ (2 * r) ^ (m + k + 1) := by
    intro i hi y hy
    have hmem : y ∈ Metric.ball x₀ ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    exact (hball y hmem i (Finset.mem_range.2 (Nat.lt_succ_of_le (hi.trans hj)))).trans
      (pow_le_pow_left₀ (norm_nonneg _) hy _)
  -- The explicit bound for the order `j ≤ k` is at most the one for the order `k`.
  have hmono : 2 ^ j * C * r⁻¹ ^ j * (2 * r) ^ (m + k + 1) ≤
      2 ^ k * C * r⁻¹ ^ k * (2 * r) ^ (m + k + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) hC0)
      (pow_le_pow_right₀ hinv hj) (by positivity) (by positivity)) (by positivity)
  have hrk : r⁻¹ ^ k * r ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  -- The bound for the order `k` is `S r · rᵐ`: the powers `r⁻ᵏ` and `rᵏ` cancel.
  have hid : 2 ^ k * C * r⁻¹ ^ k * (2 * r) ^ (m + k + 1) = S * r * r ^ m := by
    calc
      2 ^ k * C * r⁻¹ ^ k * (2 * r) ^ (m + k + 1) =
          2 ^ k * C * 2 ^ (m + k + 1) * r * r ^ m * (r⁻¹ ^ k * r ^ k) := by ring
      _ = S * r * r ^ m := by rw [hrk, mul_one, hS]
  have hSr : S * r ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hrS (by positivity : (0 : ℝ) ≤ S + 1)
    rw [inv_mul_cancel₀ (by positivity : S + 1 ≠ 0)] at h
    nlinarith
  -- The explicit bound for the order `j`, then `S r ≤ 1`.
  refine (norm_iteratedFDeriv_sub_cut_le hχ hf hr hr1 hrρ₀ (fun i hi ↦ hC i (hi.trans hj)) hb
    x).trans (hmono.trans ?_)
  rw [hid]
  exact mul_le_of_le_one_left (by positivity) hSr

/-- **A flat function cut near its flat point changes by less than every power of the radius, in
every `C^k` seminorm.** Let `E` be a finite-dimensional real normed space, `χ` a cutoff on `E`,
and let `f : E → F` be smooth on the ball of radius `ρ₀ > 0` around `x₀` and flat at `x₀`. Then
for all `k` and `m` there is `r₀ > 0` such that for every `0 < r ≤ r₀`, every order `j ≤ k` and
every point `x` of `E`, `‖Dʲ (f - cut χ x₀ r f) x‖ ≤ rᵐ`. The radius `r₀` depends on `k`, `m`,
`f`, `x₀`, `ρ₀` and `χ`; it is not computed. For a function that is smooth on the whole space,
every `ρ₀ > 0` can be taken.

Why it matters: a field that is flat at a point can be set to zero in a small ball around the
point at a cost below every power of the radius, in every `C^k` seminorm.
`exists_cutForce_close` is this statement for the force of the blowup.
Proof idea: on a finite-dimensional space a cutoff has compact support, so its derivatives up
to the order `k` are bounded (`HasCompactSupport.exists_bound_iteratedFDeriv`), and
`exists_sub_cut_le_of_bound` applies. -/
@[answers perturbation : lemma]
theorem exists_sub_cut_le [FiniteDimensional ℝ E] {χ : E → ℝ} (hχ : Cutoff χ) {f : E → F}
    {x₀ : E} (hflat : FlatAt f x₀) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball x₀ ρ₀)) (k m : ℕ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ j ≤ k, ∀ x : E,
      ‖iteratedFDeriv ℝ j (fun y ↦ f y - cut χ x₀ r f y) x‖ ≤ r ^ m := by
  obtain ⟨C, -, hC⟩ := hχ.hasCompactSupport.exists_bound_iteratedFDeriv hχ.smooth k
  exact exists_sub_cut_le_of_bound hχ hflat hρ₀ hf hC m

/-- **The statement for one order.** Let `E` be a finite-dimensional real normed space, `χ` a
cutoff on `E`, and let `f : E → F` be smooth on the ball of radius `ρ₀ > 0` around `x₀` and flat
at `x₀`. Then for all `k` and `m` there is `r₀ > 0` such that for every `0 < r ≤ r₀` and every
point `x`, `‖Dᵏ (f - cut χ x₀ r f) x‖ ≤ rᵐ`. This is the order `j = k` of `exists_sub_cut_le`.

Why it matters: it is the bound of `exists_sub_cut_le` for the derivative of the top order alone.
Proof idea: take `j = k` in `exists_sub_cut_le`. -/
theorem exists_iteratedFDeriv_sub_cut_le [FiniteDimensional ℝ E] {χ : E → ℝ} (hχ : Cutoff χ)
    {f : E → F} {x₀ : E} (hflat : FlatAt f x₀) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball x₀ ρ₀)) (k m : ℕ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ x : E,
      ‖iteratedFDeriv ℝ k (fun y ↦ f y - cut χ x₀ r f y) x‖ ≤ r ^ m := by
  obtain ⟨r₀, h0, h⟩ := exists_sub_cut_le hχ hflat hρ₀ hf k m
  exact ⟨r₀, h0, fun r hr hr₀ x ↦ h r hr hr₀ k le_rfl x⟩

/-- **The values.** Let `E` be a real normed space, `χ` a cutoff on `E`, and let `f : E → F` be
smooth on the ball of radius `ρ₀ > 0` around `x₀` and flat at `x₀`. Then for every `m` there is
`r₀ > 0` such that for every `0 < r ≤ r₀` and every point `x`, `‖f x - cut χ x₀ r f x‖ ≤ rᵐ`. No
finite dimension is needed: the bound `χ ≤ 1` is the only bound for the cutoff that this case
uses.

Why it matters: the bound for the values holds on every real normed space, where
`exists_sub_cut_le` asks for finite dimension.
Proof idea: `exists_sub_cut_le_of_bound` at the order `k = 0`, with the bound `χ ≤ 1`. -/
theorem exists_norm_sub_cut_le {χ : E → ℝ} (hχ : Cutoff χ) {f : E → F} {x₀ : E}
    (hflat : FlatAt f x₀) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hf : ContDiffOn ℝ ∞ f (Metric.ball x₀ ρ₀))
    (m : ℕ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ x : E,
      ‖f x - cut χ x₀ r f x‖ ≤ r ^ m := by
  have hC : ∀ i ≤ 0, ∀ y : E, ‖iteratedFDeriv ℝ i χ y‖ ≤ 1 := by
    intro i hi y
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hχ.nonneg y)]
    exact hχ.le_one y
  obtain ⟨r₀, h0, h⟩ := exists_sub_cut_le_of_bound hχ hflat hρ₀ hf hC m
  refine ⟨r₀, h0, fun r hr hr₀ x ↦ ?_⟩
  have h1 := h r hr hr₀ 0 le_rfl x
  rwa [norm_iteratedFDeriv_zero] at h1

/-! ## The force of Theorem 1.1 cut near the singular point -/

section Force

open NavierStokesR3 NavierStokesR3.ProblemStatement

variable {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set Space}

/-- The force `f` cut at the radius `r` around the singular point `(t, x) = (1, 0)` with the
function `χ` on space-time: `cutForce χ r f (t, x) = (1 - χ ((t - 1) / r, x / r)) f (t, x)`. -/
noncomputable abbrev cutForce (χ : SpaceTime → ℝ) (r : ℝ) (f : VelocityField) : VelocityField :=
  cut χ ((1 : ℝ), (0 : Space)) r f

/-- The distance of the point `(t, x)` of space-time from the singular point `(1, 0)` is
`max (|t - 1|, ‖x‖)`. -/
private theorem norm_sub_singular (t : ℝ) (x : Space) :
    ‖((t, x) : SpaceTime) - ((1 : ℝ), (0 : Space))‖ = max |t - 1| ‖x‖ := by
  rw [Prod.mk_sub_mk, sub_zero, Prod.norm_def, Real.norm_eq_abs]

/-- For a cutoff `χ` and `r > 0`, the cut force vanishes at every point `(t, x)` with
`|t - 1| ≤ r` and `‖x‖ ≤ r`, for every force `f`. For `r ≤ 1` this set contains the parabolic
cylinder `|t - 1| ≤ r²`, `‖x‖ ≤ r`. -/
theorem cutForce_eq_zero {χ : SpaceTime → ℝ} (hχ : Cutoff χ) {r : ℝ} (hr : 0 < r)
    (f : VelocityField) {t : ℝ} (ht : |t - 1| ≤ r) {x : Space} (hx : ‖x‖ ≤ r) :
    cutForce χ r f (t, x) = 0 :=
  cut_eq_zero hχ hr ((norm_sub_singular t x).trans_le (max_le ht hx)) f

/-- For a cutoff `χ` and `r > 0`, the cut force equals `f` at every point `(t, x)` with
`2 r ≤ max (|t - 1|, ‖x‖)`, for every force `f`. -/
theorem cutForce_eq_of_le {χ : SpaceTime → ℝ} (hχ : Cutoff χ) {r : ℝ} (hr : 0 < r)
    (f : VelocityField) {t : ℝ} {x : Space} (h : 2 * r ≤ max |t - 1| ‖x‖) :
    cutForce χ r f (t, x) = f (t, x) :=
  cut_eq_self hχ hr (h.trans_eq (norm_sub_singular t x).symm) f

/-- For a cutoff `χ` and `r > 0`, the cut force equals `f` at every time `t ≤ 1 - 2 r`, for every
force `f`. -/
theorem cutForce_eq {χ : SpaceTime → ℝ} (hχ : Cutoff χ) {r : ℝ} (hr : 0 < r)
    (f : VelocityField) {t : ℝ} (ht : t ≤ 1 - 2 * r) (x : Space) :
    cutForce χ r f (t, x) = f (t, x) :=
  cutForce_eq_of_le hχ hr f
    (le_max_of_le_left ((by linarith : 2 * r ≤ -(t - 1)).trans (neg_le_abs _)))

/-- If the force `f` has compact support in positive time, so has the cut force, for every
function `χ` and every real `r`. -/
theorem cutForce_support (χ : SpaceTime → ℝ) (r : ℝ) {f : VelocityField}
    (hf : CompactPositiveTimeSupport f) : CompactPositiveTimeSupport (cutForce χ r f) :=
  ⟨hasCompactSupport_cut χ _ r hf.1, (tsupport_cut_subset χ _ r f).trans hf.2⟩

/-- **The force of a flow of Theorem 1.1, cut near the singular point.** Let `(u, p, f)` have the
properties of Theorem 1.1 at a viscosity `ν` and `RefinedProperties`, and let `χ` be a cutoff on
space-time `ℝ × ℝ³` (with the norm `max (|t|, ‖x‖)`). Then for all `k` and `m` there is `r₀ > 0`
such that for every `0 < r ≤ r₀` the cut force `g = cutForce χ r f`

* is smooth and has compact support in positive time;
* equals `f` at every point `(t, x)` with `t ≤ 1 - 2 r`;
* vanishes at every point `(t, x)` with `|t - 1| ≤ r` and `‖x‖ ≤ r`;
* satisfies `‖Dʲ (f - g) z‖ ≤ rᵐ` for every order `j ≤ k` and every point `z` of space-time,
  with the derivatives in `(t, x)` together.

Only the last clause needs `r ≤ r₀`. The proof uses three properties of the flow: the force is
smooth, has compact support in positive time, and is flat at `(1, 0)`. The statement is an upper
bound; it does not say that `g` differs from `f`.

Why it matters: this is the first step of the thought experiment. The force of the blowup can
be set to zero in a ball around the singular point by a change of at most `rᵐ` in every
derivative up to the order `k`. What the flow of the cut force does is not answered.
Proof idea: `exists_sub_cut_le` on space-time for the force, which is smooth and flat at
`(1, 0)`. The other clauses are `contDiff_cut`, `cutForce_support`, `cutForce_eq` and
`cutForce_eq_zero`. -/
@[answers perturbation : family]
theorem exists_cutForce_close {χ : SpaceTime → ℝ} (hχ : Cutoff χ)
    (hc : CandidateProperties ν u p f K) (hr : RefinedProperties u p f) (k m : ℕ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ContDiff ℝ ∞ (cutForce χ r f) ∧ CompactPositiveTimeSupport (cutForce χ r f) ∧
      (∀ t : ℝ, t ≤ 1 - 2 * r → ∀ x : Space, cutForce χ r f (t, x) = f (t, x)) ∧
      (∀ t : ℝ, |t - 1| ≤ r → ∀ x : Space, ‖x‖ ≤ r → cutForce χ r f (t, x) = 0) ∧
      ∀ j ≤ k, ∀ z : SpaceTime,
        ‖iteratedFDeriv ℝ j (fun y ↦ f y - cutForce χ r f y) z‖ ≤ r ^ m := by
  obtain ⟨r₀, h0, h⟩ :=
    exists_sub_cut_le hχ hr.force_flat one_pos hc.force_smooth.contDiffOn k m
  exact ⟨r₀, h0, fun r hr0 hr₀ ↦ ⟨contDiff_cut hχ.smooth hc.force_smooth _ r,
    cutForce_support χ r hc.force_support, fun t ht x ↦ cutForce_eq hχ hr0 f ht x,
    fun t ht x hx ↦ cutForce_eq_zero hχ hr0 f ht hx, h r hr0 hr₀⟩⟩

/-- **A solution for the cut force has the velocity of the flow until the cut starts.** Let
`(u, p, f)` have the properties of Theorem 1.1 at a viscosity `ν > 0`, let `χ` be a cutoff on
space-time and `r > 0`. Then every global smooth solution of uniformly bounded energy for the cut
force `cutForce χ r f`, from rest, has the velocity `u` at the times `0 ≤ t ≤ 1 - 2 r`. This is
uniqueness before the forces differ (`Shift.velocity_eq_of_scale`). The statement does not say
that such a solution exists, nothing is said about the times after `1 - 2 r`, and the pressures
are not compared.

Why it matters: a solution for the cut force cannot leave the flow of the blowup before the cut
starts, so the two can differ only at the times after `1 - 2 r`.
Proof idea: `NavierStokes.Experiments.Shift.velocity_eq_of_scale` with `Q = 2 r`, because the
cut force equals `f` at the times `t ≤ 1 - 2 r` (`cutForce_eq`). -/
@[answers perturbation : all]
theorem velocity_eq_of_cut (hν : 0 < ν) (hc : CandidateProperties ν u p f K)
    {χ : SpaceTime → ℝ} (hχ : Cutoff χ) {r : ℝ} (hr : 0 < r)
    (v : GlobalFiniteEnergySolution ν (cutForce χ r f)) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ 1 - 2 * r) (x : Space) : v.velocity (t, x) = u (t, x) :=
  Shift.velocity_eq_of_scale hν hc (Q := 2 * r) (by positivity)
    (fun s _ hs y ↦ cutForce_eq hχ hr f (by linarith) y) v ht0 (by linarith) x

/-- **The speed of a solution for the cut force when the cut starts.** Let `(u, p, f)` have the
properties of Theorem 1.1 at a viscosity `ν > 0` and `RefinedProperties`, and let `χ` be a cutoff
on space-time. There are `0 < h ≤ 1/1000`, `j > 0` and `r₁ > 0` such that for every `0 < r < r₁`,
every global smooth solution of uniformly bounded energy for the cut force `cutForce χ r f`,
from rest, has the velocity `j (2 r)^(-(1/2 + h)) e_z` at the origin at the time `1 - 2 r`. The
statement does not say that such a solution exists. The numbers `h`, `j` are those of the
property `origin` of `RefinedProperties`; `r₁` is not computed.

Why it matters: if such solutions exist for radii `r` that tend to zero, their speeds are not
bounded uniformly in `r`.
Proof idea: `velocity_eq_of_cut` at the time `1 - 2 r`, and the exact velocity of the flow at
the origin at the late times (the property `origin` of `RefinedProperties`). -/
theorem velocity_origin_of_cut (hν : 0 < ν) (hc : CandidateProperties ν u p f K)
    (hr : RefinedProperties u p f) {χ : SpaceTime → ℝ} (hχ : Cutoff χ) :
    ∃ h j : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ 0 < j ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ →
      ∀ v : GlobalFiniteEnergySolution ν (cutForce χ r f),
        v.velocity (1 - 2 * r, 0) =
          (j * (2 * r) ^ (-(1 / 2 + h))) • NavierStokes.ProblemStatement.coordinateVector 2 := by
  obtain ⟨h, j, hh, hh', hj, T, hT, ho⟩ := hr.origin
  refine ⟨h, j, hh, hh', hj, min ((1 - T) / 2) (1 / 2), lt_min (by linarith) (by norm_num),
    fun r hr0 hr1 v ↦ ?_⟩
  have h1 : r < (1 - T) / 2 := hr1.trans_le (min_le_left _ _)
  have h2 : r < 1 / 2 := hr1.trans_le (min_le_right _ _)
  rw [velocity_eq_of_cut hν hc hχ hr0 v (by linarith) le_rfl 0,
    ho (1 - 2 * r) (by linarith) (by linarith), show 1 - (1 - 2 * r) = 2 * r by ring]

end Force

/-! ## The cut changes the force of the flows whose force oscillates -/

section Lower

open NavierStokesR3 NavierStokesR3.ProblemStatement
open NavierStokes.CorrectionInitialization

variable {ν C : ℝ} {a₀ : ℕ} {u f : VelocityField} {p : PressureField}

/-- **A lower bound for the change of the force.** Let `(u, p, f)` have
`QuantitativeProperties ν a₀ C` (the flows of `NavierStokesR3.breakdown_quantitative`), and let
`χ` be a cutoff on space-time. There are `0 < h ≤ 1/1000`, `C₀ > 0` and a band `n₁` such that for
every band `n ≥ n₁` and every radius `r ≥ C₀ 2^(-(1/2 - h) n)` there is a point `z = (t, x)` with
`0 < t < 1` at which `‖f z - cutForce χ r f z‖ ≥ √ν exp (-(C + 1) n²)`. The point is one at which
`QuantitativeProperties.force_norm_ge` bounds the force from below; it lies in the ball of
radius `r` around `(1, 0)`, where the cut force vanishes. Here `h` is the exponent of the
profile of the construction and `C₀ = √(2 ν X_b + 1) 2^(1/2 - h)`, with `X_b` the right end of
the active cone of the profile; `C₀` and `n₁` are not computed.

Why it matters: for these flows the cut changes the force by at least `√ν exp (-(C + 1) n²)`,
while `exists_cutForce_close` bounds the change from above by every power of `r`.
Proof idea: the point of band `n` at which
`NavierStokesR3.QuantitativeProperties.force_norm_ge` bounds the force from below lies within
`C₀ 2^(-(1/2 - h) n) ≤ r` of the singular point
(`NavierStokes.ForceGevrey.norm_sub_singular_le_pow`), and there the cut force vanishes
(`cut_eq_zero`). -/
theorem exists_le_norm_sub_cutForce (q : QuantitativeProperties ν a₀ C u p f)
    {χ : SpaceTime → ℝ} (hχ : Cutoff χ) :
    ∃ h C₀ : ℝ, 0 < h ∧ h ≤ 1 / 1000 ∧ 0 < C₀ ∧ ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∀ r : ℝ,
      C₀ * ((2 : ℝ) ^ (-(1 / 2 - h))) ^ n ≤ r →
      ∃ z : SpaceTime, 0 < z.1 ∧ z.1 < 1 ∧
        Real.sqrt ν * Real.exp (-((C + 1) * (n : ℝ) ^ 2)) ≤ ‖f z - cutForce χ r f z‖ := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have hX : 0 ≤ ν * NominalConeAssembly.activeRight SelectedPrimary.nominal :=
    mul_nonneg q.viscosity_pos.le
      (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le
  have hθ : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 - SelectedPrimary.h)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hC₀ : 0 < Real.sqrt
      (2 * (ν * NominalConeAssembly.activeRight SelectedPrimary.nominal) + 1) *
        (2 : ℝ) ^ (1 / 2 - SelectedPrimary.h) :=
    mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.rpow_pos_of_pos (by norm_num) _)
  -- The force is bounded from below at a point of every band from `n₁` on.
  obtain ⟨n₁, hlow⟩ := q.force_norm_ge
  refine ⟨SelectedPrimary.h, _, hh, SelectedPrimary.nominal.axis.small.h_le, hC₀, max n₁ 1,
    fun n hn r hr ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨t, ρ, θ, ht, -, hT, hcone, hbound⟩ := hlow n ((le_max_left _ _).trans hn)
  have hq2 : 1 - t ≤ 2 * ChartScales.Q n := by
    have h1 := (div_lt_iff₀ (ChartScales.Q_pos n)).1 hT.2
    linarith
  -- The point of band `n` lies within `C₀ 2^(-(1/2 - h) n)` of the singular point.
  have hdist := ForceGevrey.norm_sub_singular_le_pow hh hh1
    (w := PhysicalOscillation.point t ρ θ 0) ht hX hn1
    (by rw [StageWindow.physicalQ_point ht]; exact hq2)
    (by rw [StageWindow.physicalQ_point ht, StageWindow.radialEnergy_point]; exact hcone)
  -- So it lies in the ball of radius `r`, where the cut force vanishes.
  have hr0 : 0 < r := (mul_pos hC₀ (pow_pos hθ n)).trans_le hr
  have hz : cutForce χ r f (PhysicalOscillation.point t ρ θ 0) = 0 :=
    cut_eq_zero hχ hr0 (hdist.trans hr) f
  refine ⟨PhysicalOscillation.point t ρ θ 0, StageWindow.pos_of_mem_strip hn1 hT, ht, ?_⟩
  rw [hz, sub_zero]
  exact hbound

/-- **The cut changes the force.** Let `(u, p, f)` have `QuantitativeProperties ν a₀ C`, let `χ`
be a cutoff on space-time and `r > 0`. Then the cut force `cutForce χ r f` differs from `f` at a
point `(t, x)` with `0 < t < 1`. At these times a force with the properties of Theorem 1.1 is
the residual of the flow.

Why it matters: for these flows every cut, however small its radius, changes the force at a
time at which the equations determine it.
Proof idea: a corollary of `exists_le_norm_sub_cutForce`: for a given `r > 0` the number
`C₀ 2^(-(1/2 - h) n)` is below `r` for a late band `n`, and the lower bound in that band is
positive. -/
@[answers perturbation : family]
theorem exists_cutForce_ne (q : QuantitativeProperties ν a₀ C u p f) {χ : SpaceTime → ℝ}
    (hχ : Cutoff χ) {r : ℝ} (hr : 0 < r) :
    ∃ z : SpaceTime, 0 < z.1 ∧ z.1 < 1 ∧ cutForce χ r f z ≠ f z := by
  obtain ⟨h, C₀, -, hh', hC₀, n₁, hlow⟩ := exists_le_norm_sub_cutForce q hχ
  have hθ0 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 - h)) := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : (2 : ℝ) ^ (-(1 / 2 - h)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hr hC₀) hθ1
  have hle : C₀ * ((2 : ℝ) ^ (-(1 / 2 - h))) ^ max N n₁ ≤ r :=
    ((lt_div_iff₀' hC₀).1
      ((pow_le_pow_of_le_one hθ0.le hθ1.le (le_max_left N n₁)).trans_lt hN)).le
  obtain ⟨z, hz0, hz1, hbound⟩ := hlow (max N n₁) (le_max_right _ _) r hle
  refine ⟨z, hz0, hz1, fun heq ↦ ?_⟩
  rw [heq, sub_self, norm_zero] at hbound
  exact absurd hbound
    (not_le.2 (mul_pos (Real.sqrt_pos.2 q.viscosity_pos) (Real.exp_pos _)))

/-- **Named flows: the cut changes the force, by less than every power of the radius.** There is
a schedule `a` of cutoff scales such that for every viscosity `ν > 0`, with `u` and `p` the
compact fields of the stages of the proof of Theorem 1.1 summed with `a` and rescaled to the
viscosity `ν` (`NavierStokesR3.scheduleVelocity`, `schedulePressure`):

* some force gives `(u, p)` the properties of Theorem 1.1 at viscosity `ν`;
* EVERY force `f` that gives `(u, p)` the properties of Theorem 1.1 at viscosity `ν`, with any
  compact set, has no global smooth solution of bounded energy from rest, and for every cutoff
  `χ` on space-time: for every `r > 0` the cut force `cutForce χ r f` differs from `f` at a point
  `(t, x)` with `0 < t < 1`; and for all `k` and `m` there is `r₀ > 0` such that for every
  `0 < r ≤ r₀` the cut force is smooth, has compact support in positive time, equals `f` at the
  times `t ≤ 1 - 2 r`, vanishes where `|t - 1| ≤ r` and `‖x‖ ≤ r`, differs from `f` by at most
  `rᵐ` in the norm of every derivative of an order `j ≤ k` at every point of space-time, and
  every global smooth solution of uniformly bounded energy for the cut force, from rest, has the
  velocity `u` at the times `0 ≤ t ≤ 1 - 2 r`.

The schedule is one of `NavierStokesR3.breakdown_quantitative`; it is not computed. The named
fields satisfy the hypotheses of the cutoff estimate `exists_cutForce_close` and of
`exists_cutForce_ne`; a cutoff on space-time exists by `exists_cutoff`. The velocity comparison
`velocity_eq_of_cut` still assumes a global solution for the cut force, which is not supplied. The
first two theorems also apply to the flows of `NavierStokesR3.breakdown_refined`, for which the
cut force is not shown to differ from the force. Nothing is said about a solution for the cut force
after the time `1 - 2 r`, or about its existence: the force `f` has no global solution, and for the
cut forces, which differ from it by less than every power of `r`, the question is open.

Why it matters: the hypotheses of `exists_cutForce_close`, `velocity_eq_of_cut` and
`exists_cutForce_ne` hold together for a flow with named fields.
Proof idea: the fields of `NavierStokesR3.breakdown_quantitative`, for the lower bound zero
and the zero gap function, have `QuantitativeProperties` with every admissible force. -/
theorem exists_schedule_cutForce :
    ∃ a : ℕ → ℕ, ∀ ν : ℝ, 0 < ν →
      (∃ (f : VelocityField) (K : Set Space),
        CandidateProperties ν (scheduleVelocity ν a) (schedulePressure ν a) f K) ∧
      ∀ (f : VelocityField) (K : Set Space),
        CandidateProperties ν (scheduleVelocity ν a) (schedulePressure ν a) f K →
        ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧ ∀ χ : SpaceTime → ℝ, Cutoff χ →
          (∀ r : ℝ, 0 < r → ∃ z : SpaceTime, 0 < z.1 ∧ z.1 < 1 ∧ cutForce χ r f z ≠ f z) ∧
          ∀ k m : ℕ, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
            ContDiff ℝ ∞ (cutForce χ r f) ∧ CompactPositiveTimeSupport (cutForce χ r f) ∧
            (∀ t : ℝ, t ≤ 1 - 2 * r → ∀ x : Space, cutForce χ r f (t, x) = f (t, x)) ∧
            (∀ t : ℝ, |t - 1| ≤ r → ∀ x : Space, ‖x‖ ≤ r → cutForce χ r f (t, x) = 0) ∧
            (∀ j ≤ k, ∀ z : SpaceTime,
              ‖iteratedFDeriv ℝ j (fun y ↦ f y - cutForce χ r f y) z‖ ≤ r ^ m) ∧
            ∀ v : GlobalFiniteEnergySolution ν (cutForce χ r f), ∀ t : ℝ, 0 ≤ t →
              t ≤ 1 - 2 * r → ∀ x : Space, v.velocity (t, x) = scheduleVelocity ν a (t, x) := by
  obtain ⟨C, -, h⟩ := breakdown_quantitative
  obtain ⟨a, -, -, -, hall⟩ := h 0 fun _ _ ↦ 0
  refine ⟨a, fun ν hν ↦ ⟨(hall ν hν).1, fun f K hc ↦
    ⟨((hall ν hν).2 f K hc).1, fun χ hχ ↦ ?_⟩⟩⟩
  have q := ((hall ν hν).2 f K hc).2
  refine ⟨fun r hr ↦ exists_cutForce_ne q hχ hr, fun k m ↦ ?_⟩
  obtain ⟨r₀, h0, hclose⟩ := exists_cutForce_close hχ hc q.refined k m
  refine ⟨r₀, h0, fun r hr0 hr₀ ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hclose r hr0 hr₀
  exact ⟨h1, h2, h3, h4, h5, fun v t ht0 ht x ↦ velocity_eq_of_cut hν hc hχ hr0 v ht0 ht x⟩

-- A cutoff on space-time exists: space-time is finite-dimensional.
example : ∃ χ : SpaceTime → ℝ, Cutoff χ := exists_cutoff SpaceTime

end Lower

end NavierStokes.Experiments.FlatCut
