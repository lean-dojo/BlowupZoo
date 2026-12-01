/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Relax.LConvolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.LinearCombination
import Questions.NavierStokes

/-!
# Blowup for the cheap Navier-Stokes equation, in Fourier variables

## Motivation

Question `unforced` (from Hou's second question): what must be given up to get a blowup without
a force? This module gives up the structure of the nonlinear term and keeps the full
dissipation: does the cheap Navier-Stokes equation blow up? The thought experiment is `relax`,
with the option of the cheap equation.

The cheap Navier-Stokes equation of S. Montgomery-Smith is the scalar equation
`∂ₜ u = Δ u + √(-Δ) (u²)` on `ℝⁿ`. It has the dissipation and the scaling of the Navier-Stokes
equations, and its nonlinear term has the order and the homogeneity of theirs and none of their
cancellations: the unknown is a scalar, there is no divergence-free condition and no
cancellation of the Navier-Stokes energy identity. This module proves the Fourier-side estimates
of the proof of Theorem 1 of the paper, in every dimension and at every scale `ρ > 0`.

## The idea

In Fourier variables a mild solution satisfies

  `û(t, ξ) = e^{-t |ξ|²} û₀(ξ) + ∫₀ᵗ e^{-(t - s) |ξ|²} |ξ| (û(s) ⋆ û(s))(ξ) ds`,

and for `û ≥ 0` the right side is monotone in `û`. So a lower bound for the solution, put into
the right side, gives a new lower bound. The first lower bound is the heat flow of a part `V`
of the datum that sits in a convex subset of the shell `ρ / 2 ≤ |ξ| ≤ ρ`. One step replaces a
lower bound by a multiple of its convolution with itself, which sits in the shell of twice the
radius and whose mass is the square of the mass before. After `k` steps the solution is at
least a multiple `αₖ(t)` of the convolution `Vₖ` of `2^k` copies of `V`. The factor `αₖ(t)` is
`ρ 2^(k + 4)` times `(16 ρ e^{ρ² t})^(-2^k)`, and the mass of `Vₖ` is `(∫ V)^(2^k)`. The step
from `k` to `k + 1` needs a waiting time `log 2 / (4^(k + 1) ρ²)`; these times have the finite
sum `(log 2) / (3 ρ²)`. So if the mass of `V` is at least `16 ρ e^{ρ² t}` at a time
`t ≥ (log 2) / (3 ρ²)`, the mass of the solution in the `k`-th shell is at least `ρ 2^(k + 4)`
for every `k`, and the solution has infinite mass. If the mass of `V` is larger, the masses in
the shells grow like the power `2^k` of a number above `1`.

The statements are about functions `w : ℝ → E → ℝ≥0∞` on a real seminormed space `E` with a
measure `μ`. All integrals are lower Lebesgue integrals, so no integrability is assumed and every
expression is defined. The proof is the induction of the paper: with `V` a lower bound of the
datum that vanishes off the convex set, `Vₖ` the convolution of `2^k` copies of `V`
(`MeasureTheory.dyadicConv`, in `NavierStokes.Relax.LConvolution`),
`tₖ = log 2 · (4⁻¹ + ⋯ + 4⁻ᵏ)` and `αₖ(t) = ρ 2^(k + 4) / (16 ρ)^(2^k) · e^{-2^k ρ² t}`, one has
`w(t) ≥ αₖ(t) Vₖ` for `t ≥ tₖ / ρ²`; by convexity `Vₖ` vanishes off the `k`-th shell, and it has
mass `(∫ V)^(2^k)`. The result: if the datum `û₀ ≥ 0` has mass more than `2^(13/3) ρ` in a
convex subset of the shell `ρ / 2 ≤ |ξ| ≤ ρ`, then at the time `(log 2) / (3 ρ²)` every function
with values in `[0, ∞]` that satisfies this identity, or only the two inequalities
`IsSuperSolution`, has infinite mass, and the supremum over `k` of `2^(a k)` times its mass in
the dyadic shell `ρ 2^k / 2 ≤ |ξ| ≤ ρ 2^k` is infinite for every real `a`. The paper has `ρ = 1`
and the closed ball of radius `1/4` about `3 e₁ / 4`.

The class of these functions has trivial members: the constant `∞` satisfies the two
inequalities for every datum. The theorems say that no member of the class has finite mass at
the stated time, and they have content for members that are finite at first. This module
defines one member for every datum, the least solution of the identity (`leastSolution`). The
module `NavierStokes.Relax.CheapNSLeast` proves that it is finite and has finite mass on a short
time interval when the datum is below `C (1 + |ξ|)^(-p)` with `p` larger than the dimension, and
it exhibits smooth even data to which this and the blowup theorems apply.

## Main results

The results hold for every real seminormed space `E`, every measure `μ` with the stated
properties, every scale `ρ > 0` and every super-solution; none is about one example.
`exists_smooth_datum` is an existence statement on finite-dimensional normed spaces.
Where integrals over `E` are computed, `μ` is s-finite and translation-invariant and addition
and negation of `E` are measurable (`MeasurableAdd₂`, `MeasurableNeg`); this holds for the Borel
sets of a second-countable space. The finite-dimensional normed spaces with a Haar measure are
the instances in view, and no other instance of the general setting is exhibited.
Below, `S` is a convex subset of `shell E ρ`, measurable when its mass `m = ∫_S u₀ dμ` occurs.

* **definition** `NavierStokes.CheapNS.heatFlow u₀ t ξ`: the term `e^{-t |ξ|²} u₀(ξ)`.
* **definition** `NavierStokes.CheapNS.duhamel μ w t ξ`: the term
  `∫₀ᵗ e^{-(t - s) |ξ|²} |ξ| (w(s) ⋆ w(s))(ξ) ds`, with the convolution `⋆ₗ[μ]` of Mathlib.
* **definition** `NavierStokes.CheapNS.IsMildSolution μ T u₀ w`:
  `w = heatFlow u₀ + duhamel μ w` on `[0, T]`.
* **definition** `NavierStokes.CheapNS.IsSuperSolution μ T u₀ w`: `w ≥ heatFlow u₀` and
  `w ≥ duhamel μ w` on `[0, T]`. Every mild solution is a super-solution.
* **definition** `NavierStokes.CheapNS.picard μ u₀`: the monotone map
  `w ↦ heatFlow u₀ + duhamel μ w`, and `NavierStokes.CheapNS.leastSolution μ u₀`: its least
  fixed point.
* **definition** `NavierStokes.CheapNS.shell E r`: the set `{ξ | r / 2 ≤ ‖ξ‖ ≤ r}`.
* **definition** `NavierStokes.CheapNS.time k`, `NavierStokes.CheapNS.amp ρ k t`: the times
  `tₖ` and the amplitudes `αₖ(t)` above.
* **all** `NavierStokes.CheapNS.IsSuperSolution.dyadicConv_le`: the induction. For a
  super-solution `w` on `[0, T]` with a datum `V` that vanishes off `S` (any measure, no
  measurability), `αₖ(t) Vₖ(ξ) ≤ w(t, ξ)` for all `k`, all `t ∈ [tₖ / ρ², T]` and all `ξ`.
* **all** `NavierStokes.CheapNS.IsSuperSolution.le_lintegral_shell`: for any datum `u₀`, the
  mass of `w(t)` in `shell E (ρ 2^k)` is at least `αₖ(t) m^(2^k)` for `t ∈ [tₖ / ρ², T]`; by
  `NavierStokes.CheapNS.amp_mul_pow` this is `ρ 2^(k + 4) (m / (16 ρ e^{ρ² t}))^(2^k)`.
* **all** `NavierStokes.CheapNS.IsSuperSolution.iSup_shell_eq_top`: blowup. If
  `t ∈ [(log 2) / (3 ρ²), T]` and `m > 16 ρ e^{ρ² t}`, then
  `⨆ k, 2^(a k) ∫_{shell E (ρ 2^k)} w(t) dμ = ∞` for every real `a`.
* **all** `NavierStokes.CheapNS.IsSuperSolution.lintegral_eq_top`: `∫ w(t) dμ = ∞`, already for
  `m ≥ 16 ρ e^{ρ² t}`.
* **all** `NavierStokes.CheapNS.IsSuperSolution.iSup_shell_eq_top_of_rpow_lt`,
  `NavierStokes.CheapNS.IsSuperSolution.lintegral_eq_top_of_rpow_le`: the same at
  `t = (log 2) / (3 ρ²)`, where the threshold is `16 ρ e^{ρ² t} = 2^(13/3) ρ`
  (`NavierStokes.CheapNS.threshold_eq`).
* **family** `NavierStokes.CheapNS.isMildSolution_leastSolution`,
  `NavierStokes.CheapNS.leastSolution_le`: for every measure and every datum the least solution
  satisfies the identity at all times, and it is below every `w` with
  `heatFlow u₀ + duhamel μ w ≤ w` on `[0, T]`.
* **general lemma** `NavierStokes.CheapNS.support_dyadicConv_subset_shell`: if `V` vanishes off `S`,
  then `dyadicConv μ V k` vanishes off `shell E (ρ 2^k)`.
  `NavierStokes.CheapNS.closedBall_subset_shell`: the closed ball of radius `ρ / 4` about a
  point of norm `3 ρ / 4` is contained in `shell E ρ`.
* **general lemma** `NavierStokes.CheapNS.lintegral_kernel_le_sqrt`:
  `∫₀ᵗ e^{-(t - s) a²} a ds ≤ √t`, the bound of the kernel of the Duhamel term behind the local
  bound of `NavierStokes.Relax.CheapNSLeast`.
* **construction** `NavierStokes.CheapNS.exists_smooth_datum`: on a finite-dimensional real
  normed space with a locally finite measure that is positive on open sets there is, for every
  point `c` and every `ρ > 0`, a smooth `W₀ ≥ 0` with integral `1` that vanishes off the closed
  ball of radius `ρ / 4` about `c`. The witness is a normalized bump function.
* **general lemma** `NavierStokes.CheapNS.ofReal_le_setLIntegral`: a datum `u₀ ≥ A W₀` has mass at
  least `A` in a set off which `W₀` vanishes, when `W₀` has integral `1`. With
  `closedBall_subset_shell` and `exists_smooth_datum` this gives data that satisfy the
  hypotheses of the blowup theorems. The statements for these data are in
  `NavierStokes.Relax.CheapNSLeast`.

## Relations

* Uses `NavierStokes.Relax.LConvolution`: the convolution `MeasureTheory.dyadicConv` of `2^k`
  copies, `MeasureTheory.lconvolution_mono` and `MeasureTheory.mul_lconvolution_le` in the
  induction, `MeasureTheory.support_lconvolution_subset` for the supports and
  `MeasureTheory.lintegral_dyadicConv` for the masses.
* Inside the module: `IsSuperSolution.le_lintegral_shell` integrates
  `IsSuperSolution.dyadicConv_le` over the `k`-th shell, and `IsSuperSolution.iSup_shell_eq_top`
  and `IsSuperSolution.lintegral_eq_top` follow from it.
  `IsSuperSolution.iSup_shell_eq_top_of_rpow_lt` and `IsSuperSolution.lintegral_eq_top_of_rpow_le`
  are their corollaries at the time `(log 2) / (3 ρ²)`, by `threshold_eq`. The theorems apply to
  every solution of the identity, by `IsMildSolution.isSuperSolution`, and so to the least
  solution.
* Used by `NavierStokes.Relax.CheapNSLeast`: `leastSolution_le` and `lintegral_kernel_le_sqrt`
  give the local bound `NavierStokes.CheapNS.leastSolution_le_two_mul`.
  `NavierStokes.CheapNS.datum_blowup` applies `IsSuperSolution.iSup_shell_eq_top_of_rpow_lt` and
  `IsSuperSolution.lintegral_eq_top_of_rpow_le` to the data of `closedBall_subset_shell` and
  `ofReal_le_setLIntegral`. `NavierStokes.CheapNS.exists_datum_blowup` takes the function of
  `exists_smooth_datum`, and `NavierStokes.CheapNS.exists_datum_blowup_euclidean` is its case on
  `ℝⁿ` with `ρ = 1`.
* The statements are the Fourier side of Theorem 1 of the paper of Montgomery-Smith; the
  section "Paper and Lean" below compares the two. The section "The place of the result"
  compares the equation with the dyadic model of the folder `NavierStokes/Relax/Dyadic`
  (`NavierStokes.Relax.Dyadic.Basic`, `NavierStokes.Relax.Dyadic.Breakdown`).
* The tag `answers` on `IsSuperSolution.iSup_shell_eq_top` names the question `unforced` of
  `Questions.NavierStokes`.

## What stays open

* The passage between the equation in physical space and the Fourier-side identity (that the
  Fourier transform of a mild solution is a function and satisfies the identity), and the fact
  that an even function `û₀ ≥ 0` of the kind used here is the transform of a real function. The
  theorems are about the Fourier-side equation.
* The Besov spaces: the identity `‖φₖ ∗ u‖_{L^∞} = ‖φ̂ₖ û‖_{L¹}` for `û ≥ 0` and `φ̂ₖ ≥ 0`, by
  which the paper passes from the norm to the Fourier side, and the embeddings of the
  Triebel-Lizorkin and Besov spaces used in the last step of the paper.
* The reduction of a function that satisfies the identity or the two inequalities only for
  almost every `ξ` to one that satisfies them for every `ξ`, as the definitions require.
* Existence with finite values. Functions with values in `[0, ∞]` that satisfy the two
  inequalities or the identity exist for trivial reasons: the constant `∞` satisfies the two
  inequalities, and by a computation that is not formalized, on a normed space of positive
  dimension with a Haar measure the function that is `∞` for `t > 0` and `ξ ≠ 0` and equals the
  heat flow of the datum elsewhere satisfies the identity, for every datum. So the existence of
  the least solution carries no information by itself. What is proved about finite solutions is
  in `NavierStokes.Relax.CheapNSLeast`.
* A first time of blowup. For a datum with mass `m ≥ 2^(13/3) ρ` in `S` the theorems give
  infinite mass at the times `t` with `(log 2) / (3 ρ²) ≤ t ≤ ρ⁻² log (m / (16 ρ))`. It is not
  proved that the mass of a solution is finite up to a first time and tends to infinity there,
  and no such time is located. Uniqueness among finite solutions is not proved.
* A comparison principle for `IsSuperSolution`. The two inequalities are weaker than
  `w ≥ heatFlow u₀ + duhamel μ w`, and `leastSolution_le` asks for the latter.
* Corollary 2 (no mild solution in `C([0, T], Lⁿ)`) and Theorem 3 (a datum in the Besov space
  with indices `(-1, ∞, ∞)` without a solution) of the paper.

## Paper and Lean

| | Theorem 1 of the paper | this file |
|---|---|---|
| space | `ℝⁿ` with the Lebesgue measure | real seminormed space `E` with a measure `μ` |
| solution | mild solution `u` with `û ≥ 0` | `w : ℝ → E → [0, ∞]` with `IsSuperSolution` |
| datum | `u₀ = A w`, `ŵ ≥ 0` even, on two balls | any `u₀ : E → [0, ∞]`, even or not |
| region | ball of radius `1/4` about `3 e₁ / 4` | convex `S` in the shell `ρ / 2 ≤ ‖ξ‖ ≤ ρ` |
| threshold | `A > 2^(13/3)` | mass of `u₀` in `S` `> 16 ρ e^{ρ² t}` |
| time | `t = (log 2) / 3` | every `t ∈ [(log 2) / (3 ρ²), T]` |
| conclusion | `u(t)` in no Besov space | `⨆ k, 2^(a k) ∫_{shell k} w(t) dμ = ∞` |

In the paper `w` is a Schwartz function whose Fourier transform `ŵ ≥ 0` has `L¹` norm `2` and is
supported in the two closed balls of radius `1/4` about `± 3 e₁ / 4`, and the conclusion is that
`u(t)` is in no Triebel-Lizorkin or Besov space. The inverse Fourier transform of an integrable
function `û₀ ≥ 0` is real-valued if and only if `û₀` is even almost everywhere, and the `ŵ` of
the paper is even. The theorems of this file do not ask for an even datum. A datum `A W₀` with
`W₀ ≥ 0` of integral `1` that vanishes off the ball of radius `ρ / 4` about a point of norm
`3 ρ / 4` is not even almost everywhere, so its inverse transform is not real-valued. The even
datum `A (W₀(ξ) + W₀(-ξ))` has the form of the datum `A ŵ` of the paper: the function
`W₀(ξ) + W₀(-ξ) ≥ 0` has `L¹` norm `2` and is zero off the two balls, so the datum has mass
`2 A`. It is the transform of a Schwartz function, as the paper asks, only if `W₀` is smooth,
which the theorems do not assume. The even datum is at least `A W₀` and is covered by the same
theorems, and `NavierStokes.Relax.CheapNSLeast` states the results for it.
In this file `μ` is s-finite and translation-invariant, and at `t = (log 2) / (3 ρ²)` the
threshold `16 ρ e^{ρ² t}` is `2^(13/3) ρ`.

The Lean statement is more general in the space and the measure (seminorms, and every multiple
of the Lebesgue measure, which covers the normalizations of the Fourier transform in which `Δ`
has the symbol `-|ξ|²` and the transform of `u²` is a multiple of `û ⋆ û`), in the datum (the
datum of the paper has mass `A` in the ball, because `ŵ` is even), in the region and the scale,
and in the time. It is also more general in the class of solutions (inequalities instead of the
identity, values in `[0, ∞]`, no measurability or continuity in time), once the transform of a
solution of the paper is known to be a function that satisfies the identity for every `ξ`,
which is not proved here. With the Fourier transform of Mathlib, whose kernel is
`e^{-2πi⟨x, ξ⟩}`, the identity of this file is the one for the function `η ↦ û(t, η / (2π))` and
the measure `(2π)⁻ⁿ` times the Lebesgue measure; this computation is not formalized. The
threshold `2^(13/3) ρ` and the time `(log 2) / (3 ρ²)` are those that the scaling
`u(t, x) ↦ λ u(λ² t, λ x)` of the equation gives from the case `ρ = 1`; the scaling itself is
not formalized, the induction is carried out at every scale. The paper is stronger in two
respects that are not formalized: it is about the equation in physical space, and its
conclusion is about function spaces. For `û ≥ 0`, `ρ = 1` and a cutoff with `φ̂ₖ ≥ δ > 0` on the
`k`-th shell, `δ` times the supremum of this file is at most the expression
`supₖ 2^(a k) ‖φ̂ₖ û(t)‖_{L¹}` over all integers `k` that the paper uses for the norm of `u(t)`
in the homogeneous Besov space with indices `(a, ∞, ∞)`; this comparison is not formalized. So the
conclusion implies, by steps that are not formalized, that the function with Fourier transform
`w(t)` is in none of these spaces. For an integrable `û(t) ≥ 0` the total mass `∫ û(t) dμ` is,
by Fourier inversion and up to the normalization of the transform, the value `u(t, 0)`, which is
the supremum of `|u(t)|`; this is not formalized either, and it does not apply literally to a
function with values in `[0, ∞]` of infinite mass.

## The place of the result

The author states that the purpose of the paper is to show the limits of the semigroup method
(the fixed-point argument for mild solutions), whose arguments apply equally to this equation,
and not to suggest blowup for the Navier-Stokes equations, of which he believes the opposite.
The equation is scalar, has no divergence-free structure and no cancellation of the
Navier-Stokes energy identity: its energy balance has a nonlinear contribution. Compared with
other models of the Navier-Stokes equations, it keeps the full dissipation and gives up the
energy structure. The dyadic model of N. H. Katz and N. Pavlović keeps the energy structure and
weakens the dissipation: blowup is proved for dissipation of degree below `1/4` by them and
below `1/3` by A. Cheskidov. These degrees are in the normalization of the model, in which the
Laplacian has the degree `2/5` in one calibration and `1` in the other; the model and the two
calibrations are in the folder `NavierStokes/Relax/Dyadic`. The averaged equations of T. Tao
keep both structures and change the nonlinear term; they are not treated in this file.

## Implementation notes

PDEAtlas has mild solutions of semilinear equations for a strongly continuous semigroup and a
continuous nonlinearity (`PDE.Analysis.Evolution.StronglyContinuousSemigroup.IsMildSolutionOn`).
They are not used: the term `√(-Δ) (u²)` loses a derivative, and this file works with values in
`[0, ∞]` and lower Lebesgue integrals, where the semigroup is the factor `e^{-t |ξ|²}`. The
general lemmas on the convolution `MeasureTheory.lconvolution` of Mathlib are in
`NavierStokes.Relax.LConvolution`.

## References

* S. Montgomery-Smith, *Finite time blow up for a Navier-Stokes like equation*,
  Proc. Amer. Math. Soc. 129 (2001), 3025-3029, arXiv:math/9911223.
* N. H. Katz and N. Pavlović, *Finite time blow-up for a dyadic model of the Euler equations*,
  Trans. Amer. Math. Soc. 357 (2005), 695-708.
* A. Cheskidov, *Blow-up in finite time for the dyadic model of the Navier-Stokes equations*,
  Trans. Amer. Math. Soc. 360 (2008), 5101-5120, arXiv:math/0601074.
* T. Tao, *Finite time blowup for an averaged three-dimensional Navier-Stokes equation*,
  J. Amer. Math. Soc. 29 (2016), 601-674, arXiv:1402.0290.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Pointwise ContDiff

namespace NavierStokes.CheapNS

/-! ### Supports in dyadic shells -/

section Shell

variable {E : Type*}

/-- The shell `{ξ | r / 2 ≤ ‖ξ‖ ≤ r}`. The `k`-th dyadic shell at the scale `ρ` is
`shell E (ρ * 2 ^ k)`. -/
def shell (E : Type*) [Norm E] (r : ℝ) : Set E := {ξ | r / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r}

/-- Membership in the shell of outer radius `r`. -/
theorem mem_shell [Norm E] {r : ℝ} {ξ : E} : ξ ∈ shell E r ↔ r / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r := Iff.rfl

/-- The closed ball of radius `ρ / 4` about a point of norm `3 ρ / 4` lies in the shell of outer
radius `ρ`, in every seminormed group.

Why it matters: a ball is convex, so it is an admissible set `S` of the blowup theorems; for
`ρ = 1` and the point `3 e₁ / 4` it is the ball of the datum of the paper.
Proof idea: the triangle inequality, in both directions. -/
theorem closedBall_subset_shell [SeminormedAddCommGroup E] {c : E} {ρ : ℝ}
    (hc : ‖c‖ = 3 / 4 * ρ) : closedBall c (ρ / 4) ⊆ shell E ρ := by
  intro ξ hξ
  have h1 : ‖ξ - c‖ ≤ ρ / 4 := mem_closedBall_iff_norm.mp hξ
  have h3 : ‖c‖ - ‖ξ‖ ≤ ‖ξ - c‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  have h4 : ‖ξ‖ ≤ ‖c‖ + ‖ξ - c‖ := norm_le_norm_add_norm_sub' _ _
  exact mem_shell.mpr ⟨by linarith, by linarith⟩

/-- If `V` vanishes outside a convex set `S`, then the convolution of `2 ^ k` copies of `V`
vanishes outside `2 ^ k • S`. This holds for every measure and needs no measurability. -/
theorem support_dyadicConv_subset [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) {V : E → ℝ≥0∞} {S : Set E} (hS : Convex ℝ S)
    (hV : Function.support V ⊆ S) (k : ℕ) :
    Function.support (dyadicConv μ V k) ⊆ (2 : ℝ) ^ k • S := by
  induction k with
  | zero => simpa using hV
  | succ k ih =>
    have h : (2 : ℝ) ^ k • S + (2 : ℝ) ^ k • S = (2 : ℝ) ^ (k + 1) • S := by
      rw [← hS.add_smul (by positivity) (by positivity), ← mul_two, ← pow_succ]
    exact (support_lconvolution_subset μ _ _).trans ((Set.add_subset_add ih ih).trans h.subset)

/-- If `V` vanishes outside a convex subset `S` of the shell of outer radius `ρ`, then the
convolution of `2 ^ k` copies of `V` vanishes outside the `k`-th dyadic shell at the scale `ρ`.
This holds for every measure and needs no measurability.

Why it matters: the lower bound of step `k` of the induction lives where `‖ξ‖` is between
`ρ 2 ^ k / 2` and `ρ 2 ^ k`; these two bounds control the kernel of the Duhamel term.
Proof idea: the convolution vanishes outside `2 ^ k • S` (`support_dyadicConv_subset`, where
convexity gives `2 ^ k • S + 2 ^ k • S = 2 ^ (k + 1) • S`), and the multiple `2 ^ k • x` of a
point `x` of the shell has `2 ^ k` times its norm. -/
theorem support_dyadicConv_subset_shell [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) {V : E → ℝ≥0∞} {S : Set E} {ρ : ℝ} (hS : Convex ℝ S)
    (hSρ : S ⊆ shell E ρ) (hV : Function.support V ⊆ S) (k : ℕ) :
    Function.support (dyadicConv μ V k) ⊆ shell E (ρ * 2 ^ k) := by
  intro ξ hξ
  obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp (support_dyadicConv_subset μ hS hV k hξ)
  obtain ⟨h1, h2⟩ := mem_shell.mp (hSρ hx)
  have h3 : ‖(2 : ℝ) ^ k • x‖ = 2 ^ k * ‖x‖ := by
    rw [norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h4 : (0 : ℝ) ≤ 2 ^ k := by positivity
  have h5 := mul_le_mul_of_nonneg_left h1 h4
  have h6 := mul_le_mul_of_nonneg_left h2 h4
  exact mem_shell.mpr ⟨by linarith, by linarith⟩

end Shell

/-! ### The Fourier-side equation -/

section Equation

variable {E : Type*}

/-- The heat flow of the datum `u₀` in Fourier variables: `e^{-t |ξ|²} u₀(ξ)`, with values in
`[0, ∞]`. -/
noncomputable def heatFlow [Norm E] (u₀ : E → ℝ≥0∞) (t : ℝ) (ξ : E) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(t * ‖ξ‖ ^ 2))) * u₀ ξ

/-- The Duhamel term of the cheap Navier-Stokes equation in Fourier variables:
`∫₀ᵗ e^{-(t - s) |ξ|²} |ξ| (w(s) ⋆ w(s))(ξ) ds`, a lower Lebesgue integral over `[0, t]` with
values in `[0, ∞]`; the convolution is taken with respect to `μ`. -/
noncomputable def duhamel [SeminormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E)
    (w : ℝ → E → ℝ≥0∞) (t : ℝ) (ξ : E) : ℝ≥0∞ :=
  ∫⁻ s in Icc 0 t, ENNReal.ofReal (Real.exp (-((t - s) * ‖ξ‖ ^ 2)) * ‖ξ‖) * (w s ⋆ₗ[μ] w s) ξ

/-- `IsMildSolution μ T u₀ w`: the function `w` with values in `[0, ∞]` satisfies the
Fourier-side identity of the cheap Navier-Stokes equation with datum `u₀` on `[0, T]`:
`w(t, ξ) = e^{-t |ξ|²} u₀(ξ) + ∫₀ᵗ e^{-(t - s) |ξ|²} |ξ| (w(s) ⋆ w(s))(ξ) ds` for all
`t ∈ [0, T]` and all `ξ`. The identity allows the value `∞`: on a normed space of positive
dimension with a Haar measure it has, for every datum and every `T > 0`, a solution that is
infinite at all times in `(0, T]` and all `ξ ≠ 0` (see the module docstring; this is not
formalized). So a statement about all mild solutions has content only for those that are
finite somewhere; `leastSolution` is the one that this file and
`NavierStokes.Relax.CheapNSLeast` study. -/
def IsMildSolution [SeminormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E) (T : ℝ)
    (u₀ : E → ℝ≥0∞) (w : ℝ → E → ℝ≥0∞) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ ξ, w t ξ = heatFlow u₀ t ξ + duhamel μ w t ξ

/-- `IsSuperSolution μ T u₀ w`: for all `t ∈ [0, T]` and all `ξ`, the function `w` with values
in `[0, ∞]` is bounded below by the heat flow of the datum `u₀` and by its own Duhamel term.
Every nonnegative solution of the Fourier-side identity has both properties
(`IsMildSolution.isSuperSolution`), and so does every `w` with
`w ≥ heatFlow u₀ + duhamel μ w` (`isSuperSolution_of_add_le`). The constant `∞` has both
properties for every datum. The two inequalities are weaker than
`w ≥ heatFlow u₀ + duhamel μ w`, the usual notion of a super-solution: the comparison with the
least solution, `leastSolution_le`, asks for the sum, and no comparison is proved for this
class. The blowup theorems are the stronger for it. -/
structure IsSuperSolution [SeminormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E) (T : ℝ)
    (u₀ : E → ℝ≥0∞) (w : ℝ → E → ℝ≥0∞) : Prop where
  /-- `w` is bounded below by the heat flow of the datum. -/
  heatFlow_le : ∀ t ∈ Icc 0 T, ∀ ξ, heatFlow u₀ t ξ ≤ w t ξ
  /-- `w` is bounded below by its own Duhamel term. -/
  duhamel_le : ∀ t ∈ Icc 0 T, ∀ ξ, duhamel μ w t ξ ≤ w t ξ

/-- A function `w` with `heatFlow u₀ + duhamel μ w ≤ w` on `[0, T]` is a super-solution. -/
theorem isSuperSolution_of_add_le [SeminormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}
    {T : ℝ} {u₀ : E → ℝ≥0∞} {w : ℝ → E → ℝ≥0∞}
    (h : ∀ t ∈ Icc 0 T, ∀ ξ, heatFlow u₀ t ξ + duhamel μ w t ξ ≤ w t ξ) :
    IsSuperSolution μ T u₀ w :=
  ⟨fun t ht ξ => le_self_add.trans (h t ht ξ), fun t ht ξ => le_add_self.trans (h t ht ξ)⟩

/-- Every solution of the Fourier-side identity with values in `[0, ∞]` is a super-solution. -/
theorem IsMildSolution.isSuperSolution [SeminormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} {T : ℝ} {u₀ : E → ℝ≥0∞} {w : ℝ → E → ℝ≥0∞} (h : IsMildSolution μ T u₀ w) :
    IsSuperSolution μ T u₀ w :=
  isSuperSolution_of_add_le fun t ht ξ => (h t ht ξ).ge

/-- A super-solution for the datum `u₀` is a super-solution for every smaller datum. -/
theorem IsSuperSolution.mono [SeminormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}
    {T : ℝ} {u₀ v₀ : E → ℝ≥0∞} {w : ℝ → E → ℝ≥0∞} (h : IsSuperSolution μ T u₀ w)
    (hv : v₀ ≤ u₀) : IsSuperSolution μ T v₀ w where
  heatFlow_le t ht ξ := le_trans (mul_le_mul' le_rfl (hv ξ)) (h.heatFlow_le t ht ξ)
  duhamel_le := h.duhamel_le

/-- The Duhamel term at time `t` is monotone in `w`; only the values of `w` at the times in
`[0, t]` enter. No measurability is assumed. -/
theorem duhamel_mono [SeminormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E)
    {w w' : ℝ → E → ℝ≥0∞} {t : ℝ} (h : ∀ s ∈ Icc 0 t, w s ≤ w' s) (ξ : E) :
    duhamel μ w t ξ ≤ duhamel μ w' t ξ :=
  setLIntegral_mono' measurableSet_Icc fun s hs =>
    mul_le_mul' le_rfl (lconvolution_mono (h s hs) (h s hs) ξ)

/-- The right side of the Fourier-side identity, `w ↦ heatFlow u₀ + duhamel μ w`, as a monotone
map of the complete lattice of functions `ℝ → E → ℝ≥0∞`. -/
noncomputable def picard [SeminormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E)
    (u₀ : E → ℝ≥0∞) : (ℝ → E → ℝ≥0∞) →o (ℝ → E → ℝ≥0∞) where
  toFun w t ξ := heatFlow u₀ t ξ + duhamel μ w t ξ
  monotone' _ _ h _ ξ := add_le_add le_rfl (duhamel_mono μ (fun s _ => h s) ξ)

/-- The least solution of the Fourier-side identity with datum `u₀`: the least fixed point of
`picard μ u₀`, which exists by the Knaster-Tarski theorem. Its values are in `[0, ∞]`. The file
`NavierStokes.Relax.CheapNSLeast` proves that it has finite values on a short time interval when
the datum is below a suitable majorant (`leastSolution_le_two_mul`). -/
noncomputable def leastSolution [SeminormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E)
    (u₀ : E → ℝ≥0∞) : ℝ → E → ℝ≥0∞ :=
  OrderHom.lfp (picard μ u₀)

/-- For every measure `μ`, every datum `u₀` and every `T`, the least solution satisfies the
Fourier-side identity on `[0, T]`. By itself this is a weak statement, because the identity
allows the value `∞`; for a bound see `leastSolution_le_two_mul` in
`NavierStokes.Relax.CheapNSLeast`.

Why it matters: the blowup theorems are about all functions with the identity or with the two
inequalities; this names one such function for every datum, the one that the local bound
controls.
Proof idea: the least fixed point of the monotone map `picard μ u₀` is a fixed point
(Knaster-Tarski, `OrderHom.map_lfp`). -/
theorem isMildSolution_leastSolution [SeminormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (T : ℝ) (u₀ : E → ℝ≥0∞) : IsMildSolution μ T u₀ (leastSolution μ u₀) :=
  fun t _ ξ => (congrFun (congrFun (OrderHom.map_lfp (picard μ u₀)) t) ξ).symm

/-- The least solution is below every function `w` with `heatFlow u₀ + duhamel μ w ≤ w` on
`[0, T]`, at all times in `[0, T]`. In particular it is below every solution of the identity on
`[0, T]`. This holds for every measure and every datum.

Why it matters: an explicit `w` with this inequality bounds the least solution;
`leastSolution_le_two_mul` of `NavierStokes.Relax.CheapNSLeast` takes `w = 2 g`.
Proof idea: set `w` to `∞` at the times outside `[0, T]`. The Duhamel term at a time `t` uses
only the times in `[0, t]`, so the new function `w'` satisfies `picard μ u₀ w' ≤ w'`, and the
least fixed point is below every such function. -/
theorem leastSolution_le [SeminormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E} {T : ℝ}
    {u₀ : E → ℝ≥0∞} {w : ℝ → E → ℝ≥0∞}
    (h : ∀ t ∈ Icc 0 T, ∀ ξ, heatFlow u₀ t ξ + duhamel μ w t ξ ≤ w t ξ) :
    ∀ t ∈ Icc 0 T, ∀ ξ, leastSolution μ u₀ t ξ ≤ w t ξ := by
  obtain ⟨w', hw'⟩ : ∃ w' : ℝ → E → ℝ≥0∞, ∀ t ξ, w' t ξ = if t ∈ Icc 0 T then w t ξ else ⊤ :=
    ⟨fun t ξ => if t ∈ Icc 0 T then w t ξ else ⊤, fun _ _ => rfl⟩
  have hle : picard μ u₀ w' ≤ w' := by
    intro t ξ
    by_cases ht : t ∈ Icc 0 T
    · have h1 : duhamel μ w' t ξ ≤ duhamel μ w t ξ := by
        refine duhamel_mono μ (fun s hs η => ?_) ξ
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        rw [hw', ite_eq_left hsT]
      rw [hw' t ξ, ite_eq_left ht]
      exact (add_le_add le_rfl h1).trans (h t ht ξ)
    · rw [hw' t ξ, ite_eq_right ht]
      exact le_top
  intro t ht ξ
  have h2 := OrderHom.lfp_le (picard μ u₀) hle t ξ
  rw [hw' t ξ, ite_eq_left ht] at h2
  exact h2

end Equation

/-! ### Times and amplitudes of the induction -/

/-- The times `tₖ = log 2 · (4⁻¹ + ⋯ + 4⁻ᵏ)` of the induction at the scale `1`, in the closed
form `(log 2) / 3 · (1 - 4⁻ᵏ)`. They increase (`time_le_succ`) and are below
`(log 2) / 3` (`time_lt`), which is their limit.
At the scale `ρ` the times are `time k / ρ ^ 2`. -/
noncomputable def time (k : ℕ) : ℝ := Real.log 2 / 3 * (1 - (1 / 4) ^ k)

/-- `t₀ = 0`. -/
@[simp]
theorem time_zero : time 0 = 0 := by simp [time]

/-- `4 ^ (k + 1) (tₖ₊₁ - tₖ) = log 2`. -/
private theorem time_succ_sub (k : ℕ) : 4 ^ (k + 1) * (time (k + 1) - time k) = Real.log 2 := by
  have h1 : (4 : ℝ) ^ (k + 1) * (1 / 4) ^ (k + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have h2 : (1 / 4 : ℝ) ^ k = 4 * (1 / 4) ^ (k + 1) := by
    rw [pow_succ]
    ring
  rw [time, time, h2]
  linear_combination Real.log 2 * h1

/-- The times `tₖ` are nonnegative. -/
theorem time_nonneg (k : ℕ) : 0 ≤ time k :=
  mul_nonneg (div_nonneg (Real.log_pos (by norm_num)).le (by norm_num))
    (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))

/-- The times `tₖ` increase. -/
theorem time_le_succ (k : ℕ) : time k ≤ time (k + 1) := by
  have h := time_succ_sub k
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : (0 : ℝ) < 4 ^ (k + 1) := by positivity
  nlinarith

/-- The times `tₖ` are below `(log 2) / 3`. -/
theorem time_lt (k : ℕ) : time k < Real.log 2 / 3 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : (0 : ℝ) < (1 / 4) ^ k := by positivity
  rw [time]
  nlinarith [mul_pos hlog hq]

/-- The amplitudes of the induction at the scale `ρ`:
`αₖ(t) = ρ 2 ^ (k + 4) / (16 ρ) ^ (2 ^ k) · e^{-2 ^ k ρ² t}`. At the scale `ρ = 1` these are the
amplitudes `2 ^ (k - 4 (2 ^ k - 1)) e^{-2 ^ k t}` of the paper. -/
noncomputable def amp (ρ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ρ * 2 ^ (k + 4) / (16 * ρ) ^ 2 ^ k * Real.exp (-(2 ^ k * (ρ ^ 2 * t)))

/-- The amplitudes are positive. -/
theorem amp_pos {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) (t : ℝ) : 0 < amp ρ k t := by
  unfold amp
  positivity

/-- `α₀(t) = e^{-ρ² t}`. -/
theorem amp_zero {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) : amp ρ 0 t = Real.exp (-(ρ ^ 2 * t)) := by
  have h : ρ * 2 ^ (0 + 4) / (16 * ρ) ^ 2 ^ 0 = 1 := by
    rw [pow_zero, pow_one, div_eq_one_iff_eq (by positivity)]
    ring
  rw [amp, h, pow_zero, one_mul, one_mul]

/-- The arithmetic of the induction step: `αₖ₊₁(t) · 2 ρ² 4 ^ (k + 1) ≤ ρ 2 ^ k αₖ(s)²` for
`s ≤ t`. The factors are the lower bound `ρ 2 ^ k` of `|ξ|` in the shell `k + 1` and the lower
bound `1 / (2 ρ² 4 ^ (k + 1))` of the time integral. -/
private theorem amp_succ_mul_le {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    amp ρ (k + 1) t * (2 * (ρ ^ 2 * 4 ^ (k + 1))) ≤ ρ * 2 ^ k * amp ρ k s ^ 2 := by
  have h16 : (16 * ρ) ^ 2 ^ (k + 1) = ((16 * ρ) ^ 2 ^ k) ^ 2 := by rw [← pow_mul, pow_succ]
  have h4 : (4 : ℝ) ^ (k + 1) = 4 * (2 ^ k) ^ 2 := by
    rw [pow_succ, mul_comm, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have he : Real.exp (-(2 ^ k * (ρ ^ 2 * s))) ^ 2 =
      Real.exp (-(2 ^ (k + 1) * (ρ ^ 2 * s))) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hid : ρ * 2 ^ (k + 1 + 4) / (16 * ρ) ^ 2 ^ (k + 1) *
      Real.exp (-(2 ^ (k + 1) * (ρ ^ 2 * s))) * (2 * (ρ ^ 2 * 4 ^ (k + 1))) =
      ρ * 2 ^ k * amp ρ k s ^ 2 := by
    rw [amp, mul_pow (ρ * 2 ^ (k + 4) / (16 * ρ) ^ 2 ^ k), he, h16, h4]
    ring
  rw [← hid, amp]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hst (sq_nonneg ρ)) (by positivity))))
    (by positivity)) (by positivity)

/-- The lower bound of the shell masses in closed form:
`αₖ(t) M ^ (2 ^ k) = ρ 2 ^ (k + 4) (M / (16 ρ e^{ρ² t})) ^ (2 ^ k)`, for all real `ρ`, `t`, `M`
and every `k`.

Why it matters: it shows the threshold `16 ρ e^{ρ² t}`: for `M` at or above it the bound is
unbounded in `k`.
Proof idea: algebra, with `e^{-2 ^ k x} = (e^x) ^ (-2 ^ k)`. -/
theorem amp_mul_pow (ρ : ℝ) (k : ℕ) (t M : ℝ) :
    amp ρ k t * M ^ 2 ^ k =
      ρ * 2 ^ (k + 4) * (M / (16 * ρ * Real.exp (ρ ^ 2 * t))) ^ 2 ^ k := by
  have h : Real.exp (-(2 ^ k * (ρ ^ 2 * t))) = (Real.exp (ρ ^ 2 * t) ^ 2 ^ k)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [amp, h, div_pow, mul_pow (16 * ρ)]
  ring

/-- The threshold of the blowup theorem at the first time that the theorem covers:
`16 ρ e^{ρ² t} = 2 ^ (13/3) ρ` for `t = (log 2) / (3 ρ²)`. The first time of infinite mass is
not located.

Why it matters: for `ρ = 1` these are the constants `2 ^ (13/3)` and `(log 2) / 3` of Theorem 1
of the paper.
Proof idea: `e^{(log 2) / 3} = 2 ^ (1/3)` and `16 = 2 ^ 4`. -/
theorem threshold_eq {ρ : ℝ} (hρ : 0 < ρ) :
    16 * ρ * Real.exp (ρ ^ 2 * (Real.log 2 / (3 * ρ ^ 2))) = (2 : ℝ) ^ (13 / 3 : ℝ) * ρ := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h4 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h : ρ ^ 2 * (Real.log 2 / (3 * ρ ^ 2)) = Real.log 2 / 3 := by field_simp
  rw [h, show (13 / 3 : ℝ) = 4 + 1 / 3 by norm_num, Real.rpow_add h2, h4,
    Real.rpow_def_of_pos h2, mul_one_div]
  ring

/-- The time integral of the induction step and of the local bound, in closed form:
`∫_a^t e^{λ s - λ t} ds = (1 - e^{λ a - λ t}) / λ` for `λ ≠ 0` and `a ≤ t`, as a lower Lebesgue
integral over `[a, t]`. -/
private theorem lintegral_exp_mul_sub {lam a t : ℝ} (hlam : lam ≠ 0) (hat : a ≤ t) :
    ∫⁻ s in Icc a t, ENNReal.ofReal (Real.exp (lam * s - lam * t)) =
      ENNReal.ofReal (lam⁻¹ * (1 - Real.exp (lam * a - lam * t))) := by
  have hI : IntegrableOn (fun s => Real.exp (lam * s - lam * t)) (Ioc a t) volume :=
    (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).integrableOn_Ioc
  have hint : ∫ s in a..t, Real.exp (lam * s - lam * t) =
      lam⁻¹ * (1 - Real.exp (lam * a - lam * t)) := by
    rw [intervalIntegral.integral_comp_mul_sub Real.exp hlam (lam * t), integral_exp,
      sub_self, Real.exp_zero, smul_eq_mul]
  calc ∫⁻ s in Icc a t, ENNReal.ofReal (Real.exp (lam * s - lam * t))
      = ∫⁻ s in Ioc a t, ENNReal.ofReal (Real.exp (lam * s - lam * t)) :=
        setLIntegral_congr Ioc_ae_eq_Icc.symm
    _ = ENNReal.ofReal (∫ s in Ioc a t, Real.exp (lam * s - lam * t)) :=
        (ofReal_integral_eq_lintegral_ofReal hI
          (Eventually.of_forall fun s => (Real.exp_pos _).le)).symm
    _ = ENNReal.ofReal (lam⁻¹ * (1 - Real.exp (lam * a - lam * t))) := by
        rw [← hint, intervalIntegral.integral_of_le hat]

/-- The lower bound of the time integral in the induction step: if `λ (t - a) ≥ log 2` with
`λ > 0`, then `∫_a^t e^{λ s - λ t} ds ≥ 1 / (2 λ)`. -/
private theorem ofReal_le_lintegral_exp {lam a t : ℝ} (hlam : 0 < lam)
    (hat : Real.log 2 ≤ lam * (t - a)) :
    ENNReal.ofReal (1 / (2 * lam)) ≤
      ∫⁻ s in Icc a t, ENNReal.ofReal (Real.exp (lam * s - lam * t)) := by
  have hle : a ≤ t := by
    by_contra h
    have h1 : lam * (t - a) < 0 := mul_neg_of_pos_of_neg hlam (by linarith)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hexp : Real.exp (lam * a - lam * t) ≤ 1 / 2 := by
    have h3 : lam * a - lam * t ≤ -Real.log 2 := by linarith
    calc Real.exp (lam * a - lam * t) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr h3
      _ = 1 / 2 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
  rw [lintegral_exp_mul_sub hlam.ne' hle]
  apply ENNReal.ofReal_le_ofReal
  rw [one_div, mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hlam.le)

/-- The upper bound of the time integral of the Duhamel kernel:
`∫₀ᵗ e^{-(t - s) a²} a ds ≤ √t` for `a ≥ 0` and `t ≥ 0`. It gives the local bound
`leastSolution_le_two_mul` of `NavierStokes.Relax.CheapNSLeast`.

Why it matters: the bound does not depend on `a = |ξ|`. So the Duhamel term of a function `g`
with `g ⋆ g ≤ K g` is at most `√t K g`, which is small for small `t`.
Proof idea: the integral is `(1 - e^{-a² t}) / a`. Bound `1 - e^{-a² t}` by `1` if `a √t ≥ 1`
and by `a² t` otherwise. -/
theorem lintegral_kernel_le_sqrt {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    ∫⁻ s in Icc 0 t, ENNReal.ofReal (Real.exp (-((t - s) * a ^ 2)) * a) ≤
      ENNReal.ofReal (Real.sqrt t) := by
  -- for `a = 0` the integrand vanishes
  rcases ha.eq_or_lt with ha0 | ha0
  · simp [← ha0]
  have hlam : (0 : ℝ) < a ^ 2 := by positivity
  have hpt : ∀ s : ℝ, Real.exp (-((t - s) * a ^ 2)) * a =
      a * Real.exp (a ^ 2 * s - a ^ 2 * t) := by
    intro s
    rw [mul_comm]
    congr 2
    ring
  have hE1 : 1 - Real.exp (-(a ^ 2 * t)) ≤ 1 := by linarith [Real.exp_pos (-(a ^ 2 * t))]
  have hE2 : 1 - Real.exp (-(a ^ 2 * t)) ≤ a ^ 2 * t := by
    linarith [Real.add_one_le_exp (-(a ^ 2 * t))]
  have hs0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  -- the value of the integral, `(1 - e^{-a² t}) / a`, is at most `√t`
  have hreal : a * ((a ^ 2)⁻¹ * (1 - Real.exp (a ^ 2 * 0 - a ^ 2 * t))) ≤ Real.sqrt t := by
    have h2 : a * ((a ^ 2)⁻¹ * (1 - Real.exp (a ^ 2 * 0 - a ^ 2 * t))) =
        (1 - Real.exp (-(a ^ 2 * t))) / a := by
      rw [mul_zero, zero_sub]
      field_simp
    rw [h2, div_le_iff₀ ha0]
    -- two cases: `a √t ≥ 1`, and `a √t ≤ 1`, where `a² t ≤ a √t`
    rcases le_total 1 (a * Real.sqrt t) with h | h
    · linarith
    · have h3 : a ^ 2 * t = a * Real.sqrt t * (a * Real.sqrt t) := by
        calc a ^ 2 * t = a ^ 2 * (Real.sqrt t * Real.sqrt t) := by rw [Real.mul_self_sqrt ht]
          _ = a * Real.sqrt t * (a * Real.sqrt t) := by ring
      have h4 := mul_le_mul_of_nonneg_right h (mul_nonneg ha0.le hs0)
      linarith
  -- the integral is computed with the closed form of the exponential integral
  simp only [hpt]
  calc ∫⁻ s in Icc 0 t, ENNReal.ofReal (a * Real.exp (a ^ 2 * s - a ^ 2 * t))
      = ENNReal.ofReal a * ∫⁻ s in Icc 0 t, ENNReal.ofReal (Real.exp (a ^ 2 * s - a ^ 2 * t)) := by
        simp only [ENNReal.ofReal_mul ha]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (a * ((a ^ 2)⁻¹ * (1 - Real.exp (a ^ 2 * 0 - a ^ 2 * t)))) := by
        rw [lintegral_exp_mul_sub hlam.ne' ht, ← ENNReal.ofReal_mul ha]
    _ ≤ ENNReal.ofReal (Real.sqrt t) := ENNReal.ofReal_le_ofReal hreal

/-- For `r > 1` the sequence `2 ^ (a k) r ^ (2 ^ k)` is unbounded, for every real `a`. -/
private theorem exists_le_rpow_mul_pow (a : ℝ) {r : ℝ} (hr : 1 < r) (B : ℝ) :
    ∃ k : ℕ, B ≤ (2 : ℝ) ^ (a * k) * r ^ 2 ^ k := by
  obtain ⟨K, hK⟩ := exists_nat_ge (-a)
  have h1 : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ) ^ K / r ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_const_div_const_pow_of_one_lt K hr).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  have hpos : (0 : ℝ) < 1 / (|B| + 1) := by positivity
  obtain ⟨k, hk⟩ := (h1.eventually (gt_mem_nhds hpos)).exists
  refine ⟨k, ?_⟩
  have hR : (0 : ℝ) < r ^ 2 ^ k := by positivity
  have hPpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) ^ K := by positivity
  have hP : ((2 ^ k : ℕ) : ℝ) ^ K = (2 : ℝ) ^ ((K : ℝ) * k) := by
    have hc : ((K : ℝ) * k) = ((k * K : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hc, Real.rpow_natCast, pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (|B| + 1) * ((2 ^ k : ℕ) : ℝ) ^ K < r ^ 2 ^ k := by
    have h := (div_lt_div_iff₀ hR (by positivity : (0 : ℝ) < |B| + 1)).mp hk
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : (2 : ℝ) ^ (-((K : ℝ) * k)) ≤ (2 : ℝ) ^ (a * k) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a + K) hk0])
  calc B ≤ |B| + 1 := by linarith [le_abs_self B]
    _ = (|B| + 1) * ((2 ^ k : ℕ) : ℝ) ^ K * (((2 ^ k : ℕ) : ℝ) ^ K)⁻¹ :=
        (mul_inv_cancel_right₀ hPpos.ne' _).symm
    _ ≤ r ^ 2 ^ k * (((2 ^ k : ℕ) : ℝ) ^ K)⁻¹ :=
        mul_le_mul_of_nonneg_right h2.le (inv_nonneg.mpr hPpos.le)
    _ = (2 : ℝ) ^ (-((K : ℝ) * k)) * r ^ 2 ^ k := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← hP, mul_comm]
    _ ≤ (2 : ℝ) ^ (a * k) * r ^ 2 ^ k := mul_le_mul_of_nonneg_right h3 hR.le

/-! ### The induction and the blowup -/

section Blowup

variable {E : Type*}

/-- **The induction of the paper, at the scale `ρ`.** Let `ρ > 0` and let `w` be a
super-solution on `[0, T]` whose datum `V` vanishes outside a convex subset `S` of the shell
`ρ / 2 ≤ ‖ξ‖ ≤ ρ` (in the paper `ρ = 1` and `S` is the closed ball of radius `1/4` about
`3 e₁ / 4`). Then for every `k`, every `t ∈ [tₖ / ρ², T]` and every `ξ`,
`αₖ(t) Vₖ(ξ) ≤ w(t, ξ)`, where `Vₖ` is the convolution of `2 ^ k` copies of `V` and
`αₖ(t) = amp ρ k t`. This holds for every measure `μ` and needs no measurability.

Why it matters: this is the mechanism of the blowup. It bounds every super-solution from below
by functions whose masses are `(∫ V) ^ (2 ^ k)`.
Proof idea: induction on `k`. The case `k = 0` is the heat flow of the datum. In the step the
bound at the times `s ∈ [tₖ / ρ², t]` is put into the Duhamel term: the convolution of the bound
with itself is `αₖ(s)² Vₖ₊₁`, on the support of `Vₖ₊₁` the kernel is at least
`ρ 2 ^ k e^{-(t - s) ρ² 4 ^ (k + 1)}`, and the time integral of this exponential over a window
of length at least `log 2 / (ρ² 4 ^ (k + 1))` is at least `1 / (2 ρ² 4 ^ (k + 1))`. -/
theorem IsSuperSolution.dyadicConv_le [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {T : ℝ} {V : E → ℝ≥0∞} {w : ℝ → E → ℝ≥0∞}
    {S : Set E} {ρ : ℝ} (hw : IsSuperSolution μ T V w) (hρ : 0 < ρ) (hS : Convex ℝ S)
    (hSρ : S ⊆ shell E ρ) (hV : Function.support V ⊆ S) (k : ℕ) :
    ∀ t ∈ Icc (time k / ρ ^ 2) T, ∀ ξ,
      ENNReal.ofReal (amp ρ k t) * dyadicConv μ V k ξ ≤ w t ξ := by
  induction k with
  | zero =>
    -- `k = 0`: where `V` does not vanish, `‖ξ‖ ≤ ρ`, so `α₀(t) = e^{-ρ² t}` is at most the
    -- factor `e^{-t ‖ξ‖²}` of the heat flow, and the heat flow is below `w`
    intro t ht ξ
    rw [time_zero, zero_div] at ht
    by_cases h0 : dyadicConv μ V 0 ξ = 0
    · rw [h0, mul_zero]
      exact zero_le
    · have hξ : ‖ξ‖ ≤ ρ := by
        simpa using (mem_shell.mp (support_dyadicConv_subset_shell μ hS hSρ hV 0 h0)).2
      have h1 : t * ‖ξ‖ ^ 2 ≤ ρ ^ 2 * t := by
        have h2 : ‖ξ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) hξ 2
        have h4 := mul_le_mul_of_nonneg_left h2 ht.1
        linarith
      have h3 : amp ρ 0 t ≤ Real.exp (-(t * ‖ξ‖ ^ 2)) := by
        rw [amp_zero hρ]
        exact Real.exp_le_exp.mpr (neg_le_neg h1)
      rw [dyadicConv_zero]
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal h3) le_rfl).trans (hw.heatFlow_le t ht ξ)
  | succ k ih =>
    intro t ht ξ
    -- where `Vₖ₊₁` vanishes there is nothing to prove; elsewhere `ξ` lies in the shell `k + 1`
    by_cases h0 : dyadicConv μ V (k + 1) ξ = 0
    · rw [h0, mul_zero]
      exact zero_le
    obtain ⟨hlo, hhi⟩ := mem_shell.mp (support_dyadicConv_subset_shell μ hS hSρ hV (k + 1) h0)
    have hρ2 : (0 : ℝ) < ρ ^ 2 := by positivity
    have hk0 : 0 ≤ time k / ρ ^ 2 := div_nonneg (time_nonneg k) hρ2.le
    have hkt : time k / ρ ^ 2 ≤ t :=
      (div_le_div_of_nonneg_right (time_le_succ k) hρ2.le).trans ht.1
    -- the window `[tₖ / ρ², t]` has length at least `log 2 / (ρ² 4 ^ (k + 1))`
    have hlog : Real.log 2 ≤ ρ ^ 2 * 4 ^ (k + 1) * (t - time k / ρ ^ 2) :=
      calc Real.log 2 = 4 ^ (k + 1) * (time (k + 1) - time k) := (time_succ_sub k).symm
        _ = ρ ^ 2 * 4 ^ (k + 1) * (time (k + 1) / ρ ^ 2 - time k / ρ ^ 2) := by field_simp
        _ ≤ ρ ^ 2 * 4 ^ (k + 1) * (t - time k / ρ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity)
    have hne : (2 * (ρ ^ 2 * 4 ^ (k + 1)) : ℝ) ≠ 0 := by positivity
    have hreal : 1 / (2 * (ρ ^ 2 * 4 ^ (k + 1))) *
        (amp ρ (k + 1) t * (2 * (ρ ^ 2 * 4 ^ (k + 1)))) = amp ρ (k + 1) t := by
      rw [one_div, mul_comm (amp ρ (k + 1) t), inv_mul_cancel_left₀ hne]
    -- at each time `s` of the window the integrand of the Duhamel term at `ξ` is bounded below
    have hpt : ∀ s ∈ Icc (time k / ρ ^ 2) t,
        ENNReal.ofReal (Real.exp (ρ ^ 2 * 4 ^ (k + 1) * s - ρ ^ 2 * 4 ^ (k + 1) * t)) *
          (ENNReal.ofReal (amp ρ (k + 1) t * (2 * (ρ ^ 2 * 4 ^ (k + 1)))) *
            dyadicConv μ V (k + 1) ξ) ≤
        ENNReal.ofReal (Real.exp (-((t - s) * ‖ξ‖ ^ 2)) * ‖ξ‖) * (w s ⋆ₗ[μ] w s) ξ := by
      intro s hs
      have hsT : s ∈ Icc (time k / ρ ^ 2) T := ⟨hs.1, hs.2.trans ht.2⟩
      -- the convolution of the bound of step `k` with itself is `αₖ(s)² Vₖ₊₁`
      have hconv : ENNReal.ofReal (amp ρ k s ^ 2) * dyadicConv μ V (k + 1) ξ ≤
          (w s ⋆ₗ[μ] w s) ξ :=
        calc ENNReal.ofReal (amp ρ k s ^ 2) * dyadicConv μ V (k + 1) ξ
            = ENNReal.ofReal (amp ρ k s) * ENNReal.ofReal (amp ρ k s) *
                (dyadicConv μ V k ⋆ₗ[μ] dyadicConv μ V k) ξ := by
              rw [pow_two, ENNReal.ofReal_mul (amp_pos hρ k s).le, dyadicConv_succ]
          _ ≤ ((fun η => ENNReal.ofReal (amp ρ k s) * dyadicConv μ V k η) ⋆ₗ[μ]
                fun η => ENNReal.ofReal (amp ρ k s) * dyadicConv μ V k η) ξ :=
              mul_lconvolution_le μ _ _ _ _ ξ
          _ ≤ (w s ⋆ₗ[μ] w s) ξ :=
              lconvolution_mono (fun η => ih s hsT η) (fun η => ih s hsT η) ξ
      -- the kernel in the shell `k + 1`, where `ρ 2 ^ k ≤ ‖ξ‖ ≤ ρ 2 ^ (k + 1)`
      have hK : Real.exp (ρ ^ 2 * 4 ^ (k + 1) * s - ρ ^ 2 * 4 ^ (k + 1) * t) * (ρ * 2 ^ k) ≤
          Real.exp (-((t - s) * ‖ξ‖ ^ 2)) * ‖ξ‖ := by
        have h1 : ‖ξ‖ ^ 2 ≤ ρ ^ 2 * 4 ^ (k + 1) :=
          calc ‖ξ‖ ^ 2 ≤ (ρ * 2 ^ (k + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) hhi 2
            _ = ρ ^ 2 * 4 ^ (k + 1) := by
              rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul]
              norm_num
        have h2 : ρ * 2 ^ k ≤ ‖ξ‖ := by
          have h5 : ρ * (2 : ℝ) ^ (k + 1) / 2 = ρ * 2 ^ k := by
            rw [pow_succ]
            ring
          linarith
        have h3 : ρ ^ 2 * 4 ^ (k + 1) * s - ρ ^ 2 * 4 ^ (k + 1) * t ≤
            -((t - s) * ‖ξ‖ ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs.2)]
        exact mul_le_mul (Real.exp_le_exp.mpr h3) h2 (by positivity) (Real.exp_pos _).le
      -- the arithmetic of the amplitudes
      have hA : amp ρ (k + 1) t * (2 * (ρ ^ 2 * 4 ^ (k + 1))) ≤ ρ * 2 ^ k * amp ρ k s ^ 2 :=
        amp_succ_mul_le hρ k hs.2
      calc ENNReal.ofReal (Real.exp (ρ ^ 2 * 4 ^ (k + 1) * s - ρ ^ 2 * 4 ^ (k + 1) * t)) *
            (ENNReal.ofReal (amp ρ (k + 1) t * (2 * (ρ ^ 2 * 4 ^ (k + 1)))) *
              dyadicConv μ V (k + 1) ξ)
          ≤ ENNReal.ofReal (Real.exp (ρ ^ 2 * 4 ^ (k + 1) * s - ρ ^ 2 * 4 ^ (k + 1) * t)) *
              (ENNReal.ofReal (ρ * 2 ^ k * amp ρ k s ^ 2) * dyadicConv μ V (k + 1) ξ) :=
            mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hA) le_rfl)
        _ = ENNReal.ofReal
              (Real.exp (ρ ^ 2 * 4 ^ (k + 1) * s - ρ ^ 2 * 4 ^ (k + 1) * t) * (ρ * 2 ^ k)) *
              (ENNReal.ofReal (amp ρ k s ^ 2) * dyadicConv μ V (k + 1) ξ) := by
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ρ * 2 ^ k),
              ENNReal.ofReal_mul (Real.exp_pos _).le]
            ring
        _ ≤ ENNReal.ofReal (Real.exp (-((t - s) * ‖ξ‖ ^ 2)) * ‖ξ‖) * (w s ⋆ₗ[μ] w s) ξ :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hK) hconv
    -- integrate over the window, where the exponential has integral at least
    -- `1 / (2 ρ² 4 ^ (k + 1))`; the result is below the Duhamel term, which is below `w`
    calc ENNReal.ofReal (amp ρ (k + 1) t) * dyadicConv μ V (k + 1) ξ
        = ENNReal.ofReal (1 / (2 * (ρ ^ 2 * 4 ^ (k + 1)))) *
            (ENNReal.ofReal (amp ρ (k + 1) t * (2 * (ρ ^ 2 * 4 ^ (k + 1)))) *
              dyadicConv μ V (k + 1) ξ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hreal]
      _ ≤ (∫⁻ s in Icc (time k / ρ ^ 2) t,
              ENNReal.ofReal (Real.exp (ρ ^ 2 * 4 ^ (k + 1) * s - ρ ^ 2 * 4 ^ (k + 1) * t))) *
            (ENNReal.ofReal (amp ρ (k + 1) t * (2 * (ρ ^ 2 * 4 ^ (k + 1)))) *
              dyadicConv μ V (k + 1) ξ) :=
          mul_le_mul' (ofReal_le_lintegral_exp (by positivity) hlog) le_rfl
      _ ≤ ∫⁻ s in Icc (time k / ρ ^ 2) t,
            ENNReal.ofReal (Real.exp (ρ ^ 2 * 4 ^ (k + 1) * s - ρ ^ 2 * 4 ^ (k + 1) * t)) *
              (ENNReal.ofReal (amp ρ (k + 1) t * (2 * (ρ ^ 2 * 4 ^ (k + 1)))) *
                dyadicConv μ V (k + 1) ξ) :=
          lintegral_mul_const_le _ _
      _ ≤ ∫⁻ s in Icc (time k / ρ ^ 2) t,
            ENNReal.ofReal (Real.exp (-((t - s) * ‖ξ‖ ^ 2)) * ‖ξ‖) * (w s ⋆ₗ[μ] w s) ξ :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ ≤ ∫⁻ s in Icc 0 t,
            ENNReal.ofReal (Real.exp (-((t - s) * ‖ξ‖ ^ 2)) * ‖ξ‖) * (w s ⋆ₗ[μ] w s) ξ :=
          lintegral_mono_set (Icc_subset_Icc_left hk0)
      _ ≤ w t ξ := hw.duhamel_le t ⟨hk0.trans hkt, ht.2⟩ ξ

section Mass

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableAdd₂ E]
  [MeasurableNeg E] {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant] {T : ℝ} {u₀ : E → ℝ≥0∞}
  {w : ℝ → E → ℝ≥0∞} {S : Set E} {ρ : ℝ}

/-- **Lower bound for the shell masses.** Let `μ` be an s-finite translation-invariant measure
on a real seminormed space with measurable addition and negation, `ρ > 0`, `S` a measurable
convex subset of the shell `ρ / 2 ≤ ‖ξ‖ ≤ ρ`, and `w` a super-solution on `[0, T]` with an
arbitrary datum `u₀`. Then for every `k` and every `t ∈ [tₖ / ρ², T]` the mass of `w(t)` in the
`k`-th dyadic shell at the scale `ρ` is at least `αₖ(t) m ^ (2 ^ k)`, where `m` is the mass of
`u₀` in `S`. No measurability of `u₀` or `w` is assumed.

Why it matters: both blowup theorems read off this bound, which is `ρ 2 ^ (k + 4)` times the
power `2 ^ k` of `m / (16 ρ e^{ρ² t})` (`amp_mul_pow`).
Proof idea: take a measurable `V ≤ u₀` that vanishes off `S` and has the integral `m`. Integrate
the bound of `IsSuperSolution.dyadicConv_le` over the `k`-th shell, outside which `Vₖ` vanishes;
the integral of `Vₖ` is `m ^ (2 ^ k)`. -/
theorem IsSuperSolution.le_lintegral_shell (hw : IsSuperSolution μ T u₀ w) (hρ : 0 < ρ)
    (hS : Convex ℝ S) (hSρ : S ⊆ shell E ρ) (hSm : MeasurableSet S) (k : ℕ) {t : ℝ}
    (ht : t ∈ Icc (time k / ρ ^ 2) T) :
    ENNReal.ofReal (amp ρ k t) * (∫⁻ ξ in S, u₀ ξ ∂μ) ^ 2 ^ k ≤
      ∫⁻ ξ in shell E (ρ * 2 ^ k), w t ξ ∂μ := by
  obtain ⟨V, hVm, hVle, hVint⟩ :=
    exists_measurable_le_lintegral_eq μ (S.indicator u₀)
  have hsupp : Function.support V ⊆ S :=
    Function.support_subset_iff'.mpr fun ξ hξ =>
      le_antisymm ((hVle ξ).trans (Set.indicator_of_notMem hξ u₀).le) zero_le
  have hw' : IsSuperSolution μ T V w :=
    hw.mono fun ξ => (hVle ξ).trans (Set.indicator_le_self _ _ ξ)
  rw [← lintegral_indicator hSm, hVint]
  calc ENNReal.ofReal (amp ρ k t) * (∫⁻ ξ, V ξ ∂μ) ^ 2 ^ k
      = ENNReal.ofReal (amp ρ k t) * ∫⁻ ξ in shell E (ρ * 2 ^ k), dyadicConv μ V k ξ ∂μ := by
        rw [setLIntegral_eq_of_support_subset (support_dyadicConv_subset_shell μ hS hSρ hsupp k),
          lintegral_dyadicConv μ hVm k]
    _ = ∫⁻ ξ in shell E (ρ * 2 ^ k), ENNReal.ofReal (amp ρ k t) * dyadicConv μ V k ξ ∂μ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ ξ in shell E (ρ * 2 ^ k), w t ξ ∂μ :=
        lintegral_mono fun ξ => hw'.dyadicConv_le hρ hS hSρ hsupp k t ht ξ

/-- **Blowup for the cheap Navier-Stokes equation, in Fourier variables.** Let `μ` be an s-finite
translation-invariant measure on a real seminormed space with measurable addition and negation,
`ρ > 0`, `S` a measurable convex subset of the shell `ρ / 2 ≤ ‖ξ‖ ≤ ρ`, and `w` a super-solution
on `[0, T]` with datum `u₀`. If `t ∈ [(log 2) / (3 ρ²), T]` and the mass of `u₀` in `S` is more
than `16 ρ e^{ρ² t}`, then the supremum over `k` of `2 ^ (a k)` times the mass of `w(t)` in the
`k`-th dyadic shell at the scale `ρ` is infinite, for every real `a`.

Why it matters: on the Fourier side this is the conclusion of Theorem 1 of the paper, for every
super-solution and every index `a`. The step from this supremum to the Besov norms of the paper
is not formalized (see the module docstring).
Proof idea: by `IsSuperSolution.le_lintegral_shell` the mass in the `k`-th shell is at least
`ρ 2 ^ (k + 4) r ^ (2 ^ k)` with a number `r > 1`, and `2 ^ (a k) r ^ (2 ^ k)` is unbounded in
`k` for every real `a`. -/
@[answers unforced : all]
theorem IsSuperSolution.iSup_shell_eq_top (hw : IsSuperSolution μ T u₀ w) (hρ : 0 < ρ)
    (hS : Convex ℝ S) (hSρ : S ⊆ shell E ρ) (hSm : MeasurableSet S) {t : ℝ}
    (ht : t ∈ Icc (Real.log 2 / (3 * ρ ^ 2)) T)
    (hm : ENNReal.ofReal (16 * ρ * Real.exp (ρ ^ 2 * t)) < ∫⁻ ξ in S, u₀ ξ ∂μ) (a : ℝ) :
    ⨆ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (a * k)) *
      ∫⁻ ξ in shell E (ρ * 2 ^ k), w t ξ ∂μ = ⊤ := by
  -- a real number `M` between the threshold and the mass; the ratio `r = M / threshold` is `> 1`
  obtain ⟨M, hM0, hM1, hM2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hm
  have hMlt : 16 * ρ * Real.exp (ρ ^ 2 * t) < M :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hM1
  have hr : 1 < M / (16 * ρ * Real.exp (ρ ^ 2 * t)) := (one_lt_div (by positivity)).mpr hMlt
  -- for every bound `B` there is a `k` with `B / ρ ≤ 2 ^ (a k) r ^ (2 ^ k)`
  refine ENNReal.eq_top_of_forall_nnreal_le fun B => ?_
  obtain ⟨k, hk⟩ := exists_le_rpow_mul_pow a hr (B / ρ)
  -- the time `t` is after the `k`-th time of the induction
  have hkt : t ∈ Icc (time k / ρ ^ 2) T := by
    have h := div_le_div_of_nonneg_right (time_lt k).le (sq_nonneg ρ)
    rw [div_div] at h
    exact ⟨h.trans ht.1, ht.2⟩
  have hr0 : 0 ≤ (M / (16 * ρ * Real.exp (ρ ^ 2 * t))) ^ 2 ^ k := pow_nonneg (by linarith) _
  have hB : ρ * ((B : ℝ) / ρ) = B := by field_simp
  -- the weighted mass of the `k`-th shell is at least `B`
  refine le_iSup_of_le k ?_
  calc (B : ℝ≥0∞) = ENNReal.ofReal B := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (a * k) * (amp ρ k t * M ^ 2 ^ k)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [amp_mul_pow]
        calc (B : ℝ) = ρ * (B / ρ) := hB.symm
          _ ≤ ρ * ((2 : ℝ) ^ (a * k) * (M / (16 * ρ * Real.exp (ρ ^ 2 * t))) ^ 2 ^ k) :=
              mul_le_mul_of_nonneg_left hk hρ.le
          _ ≤ 2 ^ (k + 4) *
                (ρ * ((2 : ℝ) ^ (a * k) * (M / (16 * ρ * Real.exp (ρ ^ 2 * t))) ^ 2 ^ k)) :=
              le_mul_of_one_le_left (mul_nonneg hρ.le (mul_nonneg (by positivity) hr0))
                (one_le_pow₀ (by norm_num))
          _ = (2 : ℝ) ^ (a * k) *
                (ρ * 2 ^ (k + 4) * (M / (16 * ρ * Real.exp (ρ ^ 2 * t))) ^ 2 ^ k) := by ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ (a * k)) *
          (ENNReal.ofReal (amp ρ k t) * ENNReal.ofReal M ^ 2 ^ k) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (amp_pos hρ k t).le,
          ENNReal.ofReal_pow hM0]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (a * k)) *
          (ENNReal.ofReal (amp ρ k t) * (∫⁻ ξ in S, u₀ ξ ∂μ) ^ 2 ^ k) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.pow_le_pow_left hM2.le))
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (a * k)) * ∫⁻ ξ in shell E (ρ * 2 ^ k), w t ξ ∂μ :=
        mul_le_mul' le_rfl (hw.le_lintegral_shell hρ hS hSρ hSm k hkt)

/-- **Infinite total mass.** Under the hypotheses of `IsSuperSolution.iSup_shell_eq_top`, with
the mass of `u₀` in `S` at least `16 ρ e^{ρ² t}` (equality allowed), the function `w(t)` has
infinite integral.

Why it matters: no super-solution has finite mass at such a time. For an integrable transform
`û(t) ≥ 0` the mass is, up to the normalization, the supremum of `|u(t)|` in physical space;
that step is not formalized.
Proof idea: at the threshold the bound of `IsSuperSolution.le_lintegral_shell` for the `k`-th
shell is `ρ 2 ^ (k + 4)`, which is unbounded in `k`. -/
theorem IsSuperSolution.lintegral_eq_top (hw : IsSuperSolution μ T u₀ w) (hρ : 0 < ρ)
    (hS : Convex ℝ S) (hSρ : S ⊆ shell E ρ) (hSm : MeasurableSet S) {t : ℝ}
    (ht : t ∈ Icc (Real.log 2 / (3 * ρ ^ 2)) T)
    (hm : ENNReal.ofReal (16 * ρ * Real.exp (ρ ^ 2 * t)) ≤ ∫⁻ ξ in S, u₀ ξ ∂μ) :
    ∫⁻ ξ, w t ξ ∂μ = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun B => ?_
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((B : ℝ) / (16 * ρ)) (by norm_num : (1 : ℝ) < 2)
  have hkt : t ∈ Icc (time k / ρ ^ 2) T := by
    have h := div_le_div_of_nonneg_right (time_lt k).le (sq_nonneg ρ)
    rw [div_div] at h
    exact ⟨h.trans ht.1, ht.2⟩
  have hθ : (0 : ℝ) < 16 * ρ * Real.exp (ρ ^ 2 * t) := by positivity
  have hB : (B : ℝ) ≤ amp ρ k t * (16 * ρ * Real.exp (ρ ^ 2 * t)) ^ 2 ^ k := by
    rw [amp_mul_pow, div_self hθ.ne', one_pow, mul_one]
    have h1 : (B : ℝ) < 2 ^ k * (16 * ρ) := (div_lt_iff₀ (by positivity)).mp hk
    have h2 : ρ * 2 ^ (k + 4) = 2 ^ k * (16 * ρ) := by ring
    linarith
  calc (B : ℝ≥0∞) = ENNReal.ofReal B := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (amp ρ k t * (16 * ρ * Real.exp (ρ ^ 2 * t)) ^ 2 ^ k) :=
        ENNReal.ofReal_le_ofReal hB
    _ = ENNReal.ofReal (amp ρ k t) * ENNReal.ofReal (16 * ρ * Real.exp (ρ ^ 2 * t)) ^ 2 ^ k := by
        rw [ENNReal.ofReal_mul (amp_pos hρ k t).le, ENNReal.ofReal_pow hθ.le]
    _ ≤ ENNReal.ofReal (amp ρ k t) * (∫⁻ ξ in S, u₀ ξ ∂μ) ^ 2 ^ k :=
        mul_le_mul' le_rfl (ENNReal.pow_le_pow_left hm)
    _ ≤ ∫⁻ ξ in shell E (ρ * 2 ^ k), w t ξ ∂μ := hw.le_lintegral_shell hρ hS hSρ hSm k hkt
    _ ≤ ∫⁻ ξ, w t ξ ∂μ := setLIntegral_le_lintegral _ _

/-- **Blowup at the time `(log 2) / (3 ρ²)`.** Let `μ` be an s-finite translation-invariant
measure on a real seminormed space with measurable addition and negation, `ρ > 0`, `S` a
measurable convex subset of the shell `ρ / 2 ≤ ‖ξ‖ ≤ ρ`, and `w` a super-solution on `[0, T]`,
`T ≥ (log 2) / (3 ρ²)`, with datum `u₀`. If the mass of `u₀` in `S` is more than `2 ^ (13/3) ρ`,
then at the time `(log 2) / (3 ρ²)` the supremum over `k` of `2 ^ (a k)` times the mass of `w`
in the `k`-th dyadic shell at the scale `ρ` is infinite, for every real `a`.

Why it matters: this is the form with the constants of the paper: for `ρ = 1` the threshold is
`2 ^ (13/3)` and the time is `(log 2) / 3`.
Proof idea: `IsSuperSolution.iSup_shell_eq_top` at `t = (log 2) / (3 ρ²)`, where
`16 ρ e^{ρ² t} = 2 ^ (13/3) ρ` (`threshold_eq`). -/
theorem IsSuperSolution.iSup_shell_eq_top_of_rpow_lt (hw : IsSuperSolution μ T u₀ w)
    (hρ : 0 < ρ) (hS : Convex ℝ S) (hSρ : S ⊆ shell E ρ) (hSm : MeasurableSet S)
    (hT : Real.log 2 / (3 * ρ ^ 2) ≤ T)
    (hm : ENNReal.ofReal ((2 : ℝ) ^ (13 / 3 : ℝ) * ρ) < ∫⁻ ξ in S, u₀ ξ ∂μ) (a : ℝ) :
    ⨆ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (a * k)) *
      ∫⁻ ξ in shell E (ρ * 2 ^ k), w (Real.log 2 / (3 * ρ ^ 2)) ξ ∂μ = ⊤ :=
  hw.iSup_shell_eq_top hρ hS hSρ hSm ⟨le_rfl, hT⟩ (by rwa [threshold_eq hρ]) a

/-- **Infinite total mass at the time `(log 2) / (3 ρ²)`.** Under the hypotheses of
`IsSuperSolution.iSup_shell_eq_top_of_rpow_lt`, with the mass of `u₀` in `S` at least
`2 ^ (13/3) ρ` (equality allowed), the function `w` has infinite integral at the time
`(log 2) / (3 ρ²)`.

Why it matters: `NavierStokes.CheapNS.datum_blowup` applies it to the least solution and to
every super-solution.
Proof idea: `IsSuperSolution.lintegral_eq_top` at `t = (log 2) / (3 ρ²)`, with `threshold_eq`. -/
theorem IsSuperSolution.lintegral_eq_top_of_rpow_le (hw : IsSuperSolution μ T u₀ w)
    (hρ : 0 < ρ) (hS : Convex ℝ S) (hSρ : S ⊆ shell E ρ) (hSm : MeasurableSet S)
    (hT : Real.log 2 / (3 * ρ ^ 2) ≤ T)
    (hm : ENNReal.ofReal ((2 : ℝ) ^ (13 / 3 : ℝ) * ρ) ≤ ∫⁻ ξ in S, u₀ ξ ∂μ) :
    ∫⁻ ξ, w (Real.log 2 / (3 * ρ ^ 2)) ξ ∂μ = ⊤ :=
  hw.lintegral_eq_top hρ hS hSρ hSm ⟨le_rfl, hT⟩ (by rwa [threshold_eq hρ])

end Mass

end Blowup

/-! ### Data that satisfy the hypotheses -/

section Instance

variable {E : Type*}

/-- On a finite-dimensional real normed space with a locally finite measure `μ` that is positive
on nonempty open sets (for instance a Haar measure), for every point `c` and every `ρ > 0` there
is a smooth nonnegative function that vanishes outside the closed ball of radius `ρ / 4` about
`c` and has integral `1`: a normalized bump function. A smooth function with compact support is
the Fourier transform of a Schwartz function, as the data of the paper are; that fact is not
formalized. A nonnegative function is the transform of a real function only if it is even. For
`‖c‖ > ρ / 4` the function `W₀` is not even; the even function `W₀(ξ) + W₀(-ξ)` is of the kind
of the paper, and the theorems for it are in `NavierStokes.Relax.CheapNSLeast`.

Why it matters: the hypotheses on `W₀` in the data theorems of
`NavierStokes.Relax.CheapNSLeast` are met by a smooth function, so those theorems are not empty.
Proof idea: Mathlib's normalized bump function about `c` with the radii `ρ / 8` and `ρ / 4`. -/
theorem exists_smooth_datum [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (c : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ W₀ : E → ℝ, ContDiff ℝ ∞ W₀ ∧ (∀ ξ, 0 ≤ W₀ ξ) ∧
      Function.support W₀ ⊆ closedBall c (ρ / 4) ∧ ∫⁻ ξ, ENNReal.ofReal (W₀ ξ) ∂μ = 1 := by
  let f : ContDiffBump c := ⟨ρ / 8, ρ / 4, by positivity, by linarith⟩
  refine ⟨f.normed μ, f.contDiff_normed, f.nonneg_normed, ?_, ?_⟩
  · rw [f.support_normed_eq]
    exact ball_subset_closedBall
  · rw [← ofReal_integral_eq_lintegral_ofReal f.integrable_normed
      (Eventually.of_forall f.nonneg_normed), f.integral_normed, ENNReal.ofReal_one]

/-- If `u₀ ≥ A W₀` pointwise, where `A ≥ 0` and the real function `W₀` vanishes outside a set
`s` and has integral `1` (as a lower Lebesgue integral of its positive part), then the mass of
`u₀` in `s` is at least `A`. No measurability is assumed.

Why it matters: it turns the pointwise bound `u₀ ≥ A W₀` into the hypothesis on the mass of the
blowup theorems.
Proof idea: integrate the pointwise bound over `s`; the integral of the positive part of `W₀`
over `s` is its integral over the whole space, which is `1`. -/
theorem ofReal_le_setLIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {W₀ : α → ℝ}
    {s : Set α} {A : ℝ} (hA : 0 ≤ A) (hsupp : Function.support W₀ ⊆ s)
    (hint : ∫⁻ x, ENNReal.ofReal (W₀ x) ∂μ = 1) {u₀ : α → ℝ≥0∞}
    (hu : ∀ x, ENNReal.ofReal (A * W₀ x) ≤ u₀ x) :
    ENNReal.ofReal A ≤ ∫⁻ x in s, u₀ x ∂μ := by
  have hsupp' : Function.support (fun x => ENNReal.ofReal (W₀ x)) ⊆ s :=
    fun x hx => hsupp fun h0 => hx (by simp [h0])
  calc ENNReal.ofReal A = ENNReal.ofReal A * ∫⁻ x in s, ENNReal.ofReal (W₀ x) ∂μ := by
        rw [setLIntegral_eq_of_support_subset hsupp', hint, mul_one]
    _ = ∫⁻ x in s, ENNReal.ofReal A * ENNReal.ofReal (W₀ x) ∂μ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ x in s, u₀ x ∂μ :=
        lintegral_mono fun x => by
          rw [← ENNReal.ofReal_mul hA]
          exact hu x

end Instance

end NavierStokes.CheapNS
