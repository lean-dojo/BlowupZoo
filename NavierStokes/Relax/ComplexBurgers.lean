/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Questions.NavierStokes

/-!
# Complex-valued viscous Burgers equation: blowup at a prescribed time

## Motivation

Question `unforced` (from Hou's second question): what must be given up to get a blowup without
a force? This module gives up real values, in a model equation in one space dimension: can a
complex-valued solution of the viscous Burgers equation with a smooth bounded datum blow up?
The thought experiment is `relax`, with the option of complex values.

For real-valued solutions the viscous Burgers equation `u_t + u u_x = ν u_xx`, `ν > 0`, has a
maximum principle and an energy estimate, and smooth bounded real data on the line have global
smooth solutions. The maximum principle and the energy estimate are lost when the solution is
allowed to take complex values. This module proves that for every viscosity `ν > 0` and every
time `T > 0` there is a complex-valued function `u` of `(t, x)`, `2π`-periodic in `x`, with
smooth bounded datum `u (0, ·)`, that is smooth and solves the equation at every `(t, x)` other
than one point in each period at the time `T`, and whose modulus at that point and whose energy
`∫ |u|² dx` over a period tend to infinity as `t → T`. The equation is not modified: no force
is added and the viscous term is `ν u_xx`.

## The idea

The transformation of Cole and Hopf turns a solution `θ` of the heat equation `θ_t = ν θ_xx`
that has no zero into the solution `u = -2 ν θ_x / θ` of the viscous Burgers equation. A
positive solution of the heat equation stays positive. A complex solution can reach the value
zero, and there `u` has a pole. Take `θ = 1 + E` with one complex wave. The modulus of the wave
is the same at all points `x`, and for `ν > 0` it decays in time. If it is above `1` at the
start, it is `1` at exactly one time `T`, and at that time `θ` vanishes at one point of each
period. Before `T` the function `u` is smooth, bounded and periodic. As `t → T` its modulus at
that point and its energy over a period grow like `1 / |t - T|`.

In formulas, the wave is `E (t, x) = a exp (-ν k² t + i k x)`, with `a` complex and `k` real,
and `u = -2 ν i k E / (1 + E)`. The modulus `r = |a| exp (-ν k² t)` of `E` does not depend on
`x`, so `θ` has no zero at a time with `r ≠ 1`. For `ν k ≠ 0` and `a ≠ 0` the modulus is `1` at
exactly one time, `T = log |a| / (ν k²)`, and `θ` vanishes exactly at the points
`(T, x⋆ + 2π n / k)`, `n` an integer, `x⋆ = (π - arg a) / k`. At `x⋆` the wave is `E = -r`, so
`|u (t, x⋆)| = 2 |ν| |k| r / |1 - r|`, which for `r ≠ 1` is the largest value of `|u (t, ·)|`. It
tends to infinity as `t → T`, at the rate `2 / (|k| |t - T|)`. For `ν > 0` the time `T` is
positive exactly when `|a| > 1`, and `|a| = exp (ν k² T)` gives any prescribed `T`. For `k ≠ 0`
the integral of `u (t, ·)` from `x₀` to `x₀ + 2π / k` is `-4π ν i` at the times with `r > 1` and
`0` at the times with `r < 1`, so for `ν k ≠ 0`, `a ≠ 0` it jumps at `T`. For `ν > 0`, `k ≠ 0`
the members of the family that blow up at a positive time are those with `|a| > 1`, and their
datum has mean `-2 ν i k` over a period; for `|a| < 1` the datum has mean `0`. For `k ≠ 0` and
`r ≠ 1` the energy of `u (t, ·)` over a period is `8π ν² |k| r² / |1 - r²|`; for `ν k ≠ 0`,
`a ≠ 0` it tends to infinity as `t → T`, at the rate `4π |ν| / (|k| |t - T|)`.

The results are of three kinds. The Cole-Hopf statement is proved at a point for every function
`θ` with the stated derivatives. The statements about `sol ν k a` hold for the whole family, that
is all real `ν`, `k` and complex `a` under the stated conditions (for `ν = 0`, `k = 0` or `a = 0`
the function is `0`); `blowup_sol` collects them for `ν > 0`, `k ≠ 0`, `|a| > 1`. The theorem
`exists_blowup` is the existence statement for a prescribed `T`, with the period `2π`; its proof
takes the member `k = 1`, `a = exp (ν T)` of the family.

## Main results

The names are in the namespace `NavierStokes.ComplexBurgers`. Below, `E = wave ν k a`,
`r = |a| exp (-ν k² t)` is its modulus and `u = sol ν k a`.

* **definition** `NavierStokes.ComplexBurgers.SolvesAt ν u t x`: the function `u` of `(t, x)`
  solves `u_t + u u_x = ν u_xx` at `(t, x)` in the classical sense, with the differentiability
  of `u` that the equation needs as part of the statement.
* **definition** `NavierStokes.ComplexBurgers.wave ν k a`: the wave
  `E (t, x) = a exp (-ν k² t + i k x)`. `NavierStokes.ComplexBurgers.amp ν k a t`: its modulus
  `|a| exp (-ν k² t)`.
* **definition** `NavierStokes.ComplexBurgers.singTime ν k a`: the time `log |a| / (ν k²)`.
  `NavierStokes.ComplexBurgers.peak k a`: the point `(π - arg a) / k`.
* **definition** `NavierStokes.ComplexBurgers.sol ν k a`: the function `-2 ν i k E / (1 + E)`.
* **family** `NavierStokes.ComplexBurgers.solvesAt_coleHopf`: the Cole-Hopf transformation at a
  point, for functions of two variables in a nontrivially normed field `𝕜` with values in a
  normed field over `𝕜`, and a viscosity `ν` in the field of values. If `θ (t, x) ≠ 0`, the
  slice `θ (t, ·)` has derivatives `θ₁`, `θ₂` near `x` and a third derivative `θ₃` at `x`, and
  `∂_t θ = ν θ₂`, `∂_t θ₁ = ν θ₃` at `(t, x)`, then `-2 ν θ₁ / θ` solves the viscous Burgers
  equation at `(t, x)`. For `𝕜 = ℝ` and values in `ℂ` this is the complex-valued equation in
  real variables.
* **family** `NavierStokes.ComplexBurgers.one_add_wave_ne_zero`,
  `NavierStokes.ComplexBurgers.amp_eq_one_iff`: `1 + E` has no zero at a time with `|E| ≠ 1`;
  for `ν k ≠ 0`, `a ≠ 0` the modulus is `1` exactly at the time `singTime ν k a`.
* **family** `NavierStokes.ComplexBurgers.singTime_pos_iff`,
  `NavierStokes.ComplexBurgers.singTime_eq_of_norm_eq`: for `ν > 0`, `k ≠ 0` the time
  `singTime ν k a` is positive exactly when `|a| > 1`; for `ν k ≠ 0` every `a` with
  `|a| = exp (ν k² T)` has `singTime ν k a = T`.
* **family** `NavierStokes.ComplexBurgers.one_add_wave_eq_zero_iff`: for `ν k ≠ 0`, `a ≠ 0` the
  zeros of `1 + E` are the points `(singTime ν k a, peak k a + 2π n / k)`, `n` an integer.
* **family** `NavierStokes.ComplexBurgers.solvesAt_sol`,
  `NavierStokes.ComplexBurgers.contDiffAt_sol`, `NavierStokes.ComplexBurgers.contDiff_sol_slice`,
  `NavierStokes.ComplexBurgers.periodic_sol`: at every point with `1 + E ≠ 0` the function
  `sol ν k a` solves the viscous Burgers equation and is `C^n` in `(t, x)` for every `n`,
  real-analyticity included; its time slices at times with `|E| ≠ 1` are `C^n`, and every time
  slice is periodic with period `2π / |k|`.
* **family** `NavierStokes.ComplexBurgers.norm_sol_le`,
  `NavierStokes.ComplexBurgers.norm_sol_peak`: at a time with `|E| ≠ 1` the largest value of
  `|u (t, ·)|` is `2 |ν| |k| r / |1 - r|`, attained at `peak k a`.
* **family** `NavierStokes.ComplexBurgers.tendsto_mul_norm_sol_peak`,
  `NavierStokes.ComplexBurgers.tendsto_norm_sol_peak`: for `ν k ≠ 0`, `a ≠ 0` and
  `T = singTime ν k a`, `|t - T| |u (t, peak k a)| → 2 / |k|` as `t → T`, `t ≠ T`; hence the
  modulus of `sol ν k a` at `peak k a` tends to infinity, from both sides.
* **family** `NavierStokes.ComplexBurgers.integral_sol_of_one_lt_amp`,
  `NavierStokes.ComplexBurgers.integral_sol_of_amp_lt_one`: the integral of `u (t, ·)` from
  `x₀` to `x₀ + 2π / k` is `-4π ν i` if `r > 1` and `k ≠ 0`, and `0` if `r < 1`.
* **family** `NavierStokes.ComplexBurgers.norm_sol_sq_mul`,
  `NavierStokes.ComplexBurgers.integral_norm_sol_sq`: at every point with `1 + E ≠ 0`,
  `|u|² (1 - r²) = 4 ν k r² (ν k + Im u)`; for `k ≠ 0` and `r ≠ 1` the energy
  `∫ |u (t, x)|² dx` over a period `[x₀, x₀ + 2π / |k|]` is `8π ν² |k| r² / |1 - r²|`.
* **family** `NavierStokes.ComplexBurgers.tendsto_mul_integral_norm_sol_sq`,
  `NavierStokes.ComplexBurgers.tendsto_integral_norm_sol_sq`: for `ν k ≠ 0`, `a ≠ 0` and
  `T = singTime ν k a`, `|t - T|` times the energy per period tends to `4π |ν| / |k|` as
  `t → T`, `t ≠ T`; hence the energy per period tends to infinity.
* **family** `NavierStokes.ComplexBurgers.blowup_sol`: for `ν > 0`, `k ≠ 0`, `|a| > 1`, in one
  statement about `u = sol ν k a` and `T = singTime ν k a > 0`: real-analytic bounded datum with
  integral `-4π ν i` from `0` to `2π / k`, periodic time slices, real-analytic solution at every
  point other than the points `(T, peak k a + 2π n / k)`, blowup at `T` of the modulus at
  `peak k a` and of the energy per period.
* **construction** `NavierStokes.ComplexBurgers.exists_blowup`: for every `ν > 0` and every
  `T > 0` there is a function with the properties of the section "Motivation", with the bound
  `2 ν exp (ν T) / (exp (ν T) - 1)` and the integral `-4π ν i` over `[0, 2π]` for the datum and
  the singular points `(T, π + 2π n)`. The witness is the member `k = 1`, `a = exp (ν T)` of the
  family.

## Relations

* The mathematics uses Mathlib only.
* Inside the module: `solvesAt_sol` is `solvesAt_coleHopf` for `θ = 1 + E`.
  `tendsto_norm_sol_peak` follows from the rate `tendsto_mul_norm_sol_peak`, and
  `tendsto_integral_norm_sol_sq` from the rate `tendsto_mul_integral_norm_sol_sq`.
  `integral_norm_sol_sq` integrates `norm_sol_sq_mul` with the two period integrals
  `integral_sol_of_amp_lt_one` and `integral_sol_of_one_lt_amp`. `blowup_sol` collects the
  statements about the family for `ν > 0`, `k ≠ 0`, `|a| > 1`, and `exists_blowup` is its
  corollary for the member `k = 1`, `a = exp (ν T)`.
* PDEAtlas has the theory for real values:
  `BurgersEquation.ColeHopf.coleHopfTransform_solvesViscousBurgersOn` (the Cole-Hopf
  transformation for a real `C³` solution of the heat equation without zero on an open subset of
  `ℝ^2`) and `BurgersEquation.ColeHopf.exists_viscousBurgersCauchySolution` (for `ν > 0`, a
  classical solution for every bounded continuous real datum). They are stated for real-valued
  functions on `ℝ^2` with `partialDeriv` and the predicate `SolvesViscousBurgersOn`, so they
  cannot be used at complex values, and this module does not import them. `SolvesAt` is a second
  solution predicate, for curried functions and `deriv` of the slices; it asks for no regularity
  beyond the derivatives in the equation. No bridge between the two predicates is proved, so
  "global for real data" and "blowup for complex data" are theorems about two different
  predicates.
* No other module of the libraries imports this one.
* The tag `answers` on `exists_blowup` names the question `unforced` of
  `Questions.NavierStokes`.

## What stays open

The statements about the family, `blowup_sol` included, are about the explicit function
`sol ν k a`; `exists_blowup` asserts existence only. Uniqueness of the solution with the datum
`sol ν k a 0` in a class of functions is not proved here, so the file does not show that every
solution with this datum, in a given class, ceases to exist at time `T`. For smooth periodic
complex-valued solutions uniqueness follows from the `L²` estimate for the difference of two
solutions, which solves a linear equation with bounded coefficients; what is missing is its
formalization. Only the direction from the heat equation to the Burgers equation is proved, not
that a solution of the Burgers equation comes from a solution of the heat equation.

The function solves the equation at every point with `t > T`, and it is real-analytic in
`(t, x)` at every point other than the zeros of `θ` (`contDiffAt_sol`,
`one_add_wave_eq_zero_iff`); that this makes it the analytic continuation of the solution before
`T` around the singular points is not formalized, and no other notion of continuation is
discussed. For `ν > 0` the jump `4π ν i` at `T` of the integral from `x₀` to `x₀ + 2π / k`
corresponds to the point source `± 4π i δ` that Poláčik and Šverák find, for `ν = 1` and with the
interpretation of the weak form that they propose, at a simple zero of `θ` (their Section 4);
they conclude that the function cannot be interpreted as a global weak solution. No weak
formulation is formalized here. That the integral over a period of a smooth periodic solution
does not depend on time is a general fact that is not proved here; the file computes the integral
of the explicit function on each side of the singular time.

The maximum principle and the energy estimate for real-valued solutions are the known background
of the section "Motivation" and are not formalized here; in particular the file does not prove
that the energy of a real-valued smooth periodic solution does not increase. The loss of the
two bounds is proved for this family only (`tendsto_norm_sol_peak`,
`tendsto_integral_norm_sol_sq`).

Complex values alone do not give blowup. Poláčik and Šverák also prove (Proposition 2.1, `ν = 1`,
integrable data on the line) that the solution is global and smooth if `∫ |Im u₀| ≤ 2π`, for
every real part; so on the line there is no blowup from small complex perturbations of real data,
and what is loosened is real-valuedness together with a bound on the imaginary part. In this
family, for `ν > 0` and `k ≠ 0`, every member that blows up at a positive time has
`∫ Im u₀ = ∓ 4π ν` over a period (`integral_sol_of_one_lt_amp`) and every member with `|a| < 1`
has `∫ u₀ = 0`; the family has nothing in between and locates no threshold. For `ν > 0` the file
has no blowup from data of mean zero. For `ν < 0`, the backward equation, the members with
`k ≠ 0` and `0 < |a| < 1` blow up at a positive time from a datum of mean zero, which is small
when `|a|` is small.

Not formalized, checked by hand: with the formula of `sol` read at complex `x`,
`sol ν k a (t, x) = -2 ν i k + sol ν (-k) a⁻¹ (t, x + 2 i ν k t)` for `a ≠ 0`, at the points
where both denominators are nonzero; as an identity of the totalized formulas it fails at
`a = 0` if `ν k ≠ 0` (the left side is `0`, the right side `-2 ν i k`). A member with `|a| > 1`
is the Galilean transform, with the imaginary speed `-2 ν i k`, of the member `(-k, a⁻¹)`, which
is global on the real line for `ν > 0`.

The equation is one-dimensional and scalar, with no pressure and no divergence condition. The
result is a model for the loss of the maximum principle and of the energy bound under
complexification, and is not a statement about the Navier-Stokes equations. Li and Sinai prove
that some complex-valued initial data for the three-dimensional Navier-Stokes equations lead to
blowup in finite time; this is not formalized. Poláčik and Šverák prove, for `ν = 1` on the line,
that some smooth data of compact support lead to blowup in finite time and that the singularities
of the Cole-Hopf solution for integrable data are isolated; the file has neither result, only the
periodic family above.

## References

* E. Hopf, *The partial differential equation `u_t + u u_x = μ u_xx`*, Comm. Pure Appl. Math. 3
  (1950), 201-230.
* J. D. Cole, *On a quasi-linear parabolic equation occurring in aerodynamics*, Quart. Appl.
  Math. 9 (1951).
* P. Poláčik and V. Šverák, *Zeros of complex caloric functions and singularities of complex
  viscous Burgers equation*, J. reine angew. Math. 616 (2008), arXiv:math/0612506.
* D. Li and Ya. G. Sinai, *Blow ups of complex solutions of the 3D Navier-Stokes system and
  renormalization group method*, J. Eur. Math. Soc. 10 (2008), arXiv:physics/0610101.
-/

open Complex (I)
open Filter Topology
open scoped ContDiff Real

noncomputable section

namespace NavierStokes.ComplexBurgers

section ColeHopf

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField F]
  [NormedAlgebra 𝕜 F]

/-- `SolvesAt ν u t x` says that the function `u` of `(t, x)` solves the viscous Burgers equation
`u_t + u u_x = ν u_xx` at the point `(t, x)` in the classical sense: `s ↦ u s x` is
differentiable at `t`, the slice `u t` is differentiable at every point near `x`, its derivative
is differentiable at `x`, and these derivatives satisfy the equation. The differentiability
clauses are part of the definition because `deriv` is zero where a function is not
differentiable. -/
def SolvesAt (ν : F) (u : 𝕜 → 𝕜 → F) (t x : 𝕜) : Prop :=
  DifferentiableAt 𝕜 (fun s ↦ u s x) t ∧ (∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 (u t) y) ∧
    DifferentiableAt 𝕜 (deriv (u t)) x ∧
    deriv (fun s ↦ u s x) t + u t x * deriv (u t) x = ν * deriv (deriv (u t)) x

/-- A function `u` of `(t, x)` solves the viscous Burgers equation at `(t, x)` if it has a time
derivative `ut` at `(t, x)`, a space derivative `ux y` at `(t, y)` for every `y` near `x`, the
function `ux` has derivative `uxx` at `x`, and `ut + u ux = ν uxx` at `(t, x)`. -/
theorem SolvesAt.of_hasDerivAt {ν : F} {u : 𝕜 → 𝕜 → F} {t x : 𝕜} {ut uxx : F} {ux : 𝕜 → F}
    (ht : HasDerivAt (fun s ↦ u s x) ut t) (hx : ∀ᶠ y in 𝓝 x, HasDerivAt (u t) (ux y) y)
    (hxx : HasDerivAt ux uxx x) (h : ut + u t x * ux x = ν * uxx) : SolvesAt ν u t x := by
  have hd : deriv (u t) =ᶠ[𝓝 x] ux := hx.mono fun y hy ↦ hy.deriv
  have hxx' : HasDerivAt (deriv (u t)) uxx x := hxx.congr_of_eventuallyEq hd
  refine ⟨ht.differentiableAt, hx.mono fun y hy ↦ hy.differentiableAt, hxx'.differentiableAt, ?_⟩
  rw [ht.deriv, hx.self_of_nhds.deriv, hxx'.deriv, h]

/-- **The Cole-Hopf transformation at a point.** Let `θ` and `θ₁` be functions of `(t, x)` with
values in a normed field `F` over `𝕜`, and let `ν` be in `F`. Assume that `θ t x ≠ 0`, that
`θ₁ t y` is the derivative of the slice `θ t` at every `y` near `x`, that `θ₂ y` is the
derivative of `θ₁ t` at every `y` near `x`, that `θ₃` is the derivative of `θ₂` at `x`, and that
at `(t, x)` the time derivative of `θ` is `ν θ₂` and the time derivative of `θ₁` is `ν θ₃` (the
heat equation and its space derivative at this point). Then `u = -2 ν θ₁ / θ` solves
`u_t + u u_x = ν u_xx` at `(t, x)`. No joint regularity of `θ` is assumed, and the values of
`θ₁` at other times enter only through `s ↦ θ₁ s x`.

Why it matters: it carries a solution of the heat equation to a solution of the Burgers
equation at complex values, and it is local: zeros of `θ` at other points do no harm.
Proof idea: differentiate the quotient `-2 ν θ₁ / θ` once in time and twice in space. With
`∂_t θ = ν θ₂` and `∂_t θ₁ = ν θ₃` the equation becomes an identity of rational expressions. -/
theorem solvesAt_coleHopf (ν : F) {θ θ₁ : 𝕜 → 𝕜 → F} {θ₂ : 𝕜 → F} {θ₃ : F} {t x : 𝕜}
    (h0 : θ t x ≠ 0) (hx : ∀ᶠ y in 𝓝 x, HasDerivAt (θ t) (θ₁ t y) y)
    (hxx : ∀ᶠ y in 𝓝 x, HasDerivAt (θ₁ t) (θ₂ y) y) (hxxx : HasDerivAt θ₂ θ₃ x)
    (ht : HasDerivAt (fun s ↦ θ s x) (ν * θ₂ x) t)
    (hxt : HasDerivAt (fun s ↦ θ₁ s x) (ν * θ₃) t) :
    SolvesAt ν (fun s y ↦ -2 * ν * θ₁ s y / θ s y) t x := by
  have hx0 : HasDerivAt (θ t) (θ₁ t x) x := hx.self_of_nhds
  have hxx0 : HasDerivAt (θ₁ t) (θ₂ x) x := hxx.self_of_nhds
  have hne : ∀ᶠ y in 𝓝 x, θ t y ≠ 0 := hx0.continuousAt.eventually_ne h0
  have hux : ∀ᶠ y in 𝓝 x, HasDerivAt (fun z ↦ -2 * ν * θ₁ t z / θ t z)
      (-2 * ν * (θ₂ y * θ t y - θ₁ t y * θ₁ t y) / (θ t y * θ t y)) y := by
    filter_upwards [hx, hxx, hne] with y h1 h2 h3
    exact ((h2.const_mul (-2 * ν)).fun_div h1 h3).congr_deriv (by ring)
  have hnum : HasDerivAt (fun y ↦ -2 * ν * (θ₂ y * θ t y - θ₁ t y * θ₁ t y))
      (-2 * ν * (θ₃ * θ t x + θ₂ x * θ₁ t x - (θ₂ x * θ₁ t x + θ₁ t x * θ₂ x))) x :=
    ((hxxx.fun_mul hx0).fun_sub (hxx0.fun_mul hxx0)).const_mul (-2 * ν)
  have hden : HasDerivAt (fun y ↦ θ t y * θ t y) (θ₁ t x * θ t x + θ t x * θ₁ t x) x :=
    hx0.fun_mul hx0
  have hut : HasDerivAt (fun s ↦ -2 * ν * θ₁ s x / θ s x)
      (-2 * ν * (ν * θ₃ * θ t x - θ₁ t x * (ν * θ₂ x)) / θ t x ^ 2) t :=
    ((hxt.const_mul (-2 * ν)).fun_div ht h0).congr_deriv (by ring)
  refine SolvesAt.of_hasDerivAt hut hux (hnum.fun_div hden (mul_ne_zero h0 h0)) ?_
  field_simp
  ring

end ColeHopf

section Wave

variable {ν k : ℝ} {a : ℂ} {t x : ℝ}

/-- The wave `E (t, x) = a exp (-ν k² t + i k x)`, a complex-valued solution of the heat equation
`E_t = ν E_xx` for every real `ν`, `k` and complex `a`. -/
def wave (ν k : ℝ) (a : ℂ) (t x : ℝ) : ℂ :=
  a * Complex.exp (((-(ν * k ^ 2 * t) : ℝ) : ℂ) + ((k * x : ℝ) : ℂ) * I)

/-- The modulus `|a| exp (-ν k² t)` of the wave `wave ν k a` at time `t`, see `norm_wave`. -/
def amp (ν k : ℝ) (a : ℂ) (t : ℝ) : ℝ :=
  ‖a‖ * Real.exp (-(ν * k ^ 2 * t))

/-- The time `log |a| / (ν k²)`. For `ν k ≠ 0` and `a ≠ 0` it is the only time at which the
modulus of the wave is `1`, see `amp_eq_one_iff`. For `ν k = 0` or `a = 0` its value is `0`, by
the conventions for division by zero and for `log 0`, and it has no such meaning. -/
def singTime (ν k : ℝ) (a : ℂ) : ℝ :=
  Real.log ‖a‖ / (ν * k ^ 2)

/-- The point `(π - arg a) / k`. For `k ≠ 0` the wave is real and nonpositive there, see
`wave_peak`. For `k = 0` its value is `0`, by the convention for division by zero. -/
def peak (k : ℝ) (a : ℂ) : ℝ :=
  (π - a.arg) / k

/-- The Cole-Hopf transform `-2 ν θ_x / θ` of `θ = 1 + E`, `E = wave ν k a`, with `θ_x = i k E`:
the function `u (t, x) = -2 ν i k E / (1 + E)`. Where `1 + E = 0` its value is `0`, by the
convention for division by zero. For `ν = 0`, `k = 0` or `a = 0` the function is identically
`0`. -/
def sol (ν k : ℝ) (a : ℂ) (t x : ℝ) : ℂ :=
  -2 * ν * (I * k * wave ν k a t x) / (1 + wave ν k a t x)

/-- The modulus of the wave is `|a| exp (-ν k² t)` at every point `x`. -/
theorem norm_wave (ν k : ℝ) (a : ℂ) (t x : ℝ) : ‖wave ν k a t x‖ = amp ν k a t := by
  rw [wave, norm_mul, Complex.norm_exp, amp, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero]

/-- The modulus `amp ν k a t` is nonnegative. -/
theorem amp_nonneg (ν k : ℝ) (a : ℂ) (t : ℝ) : 0 ≤ amp ν k a t :=
  mul_nonneg (norm_nonneg a) (Real.exp_pos _).le

/-- At time `0` the modulus of the wave is `|a|`. -/
theorem amp_zero (ν k : ℝ) (a : ℂ) : amp ν k a 0 = ‖a‖ := by
  rw [amp, mul_zero, neg_zero, Real.exp_zero, mul_one]

/-- The polar form of the wave: `E (t, x) = r exp (i (k x + arg a))` with the modulus
`r = |a| exp (-ν k² t)`. -/
theorem wave_eq_amp_mul (ν k : ℝ) (a : ℂ) (t x : ℝ) :
    wave ν k a t x = amp ν k a t * Complex.exp ((k * x + a.arg : ℝ) * I) := by
  rw [wave, amp, Complex.ofReal_mul ‖a‖, Complex.ofReal_exp, Complex.exp_add, Complex.ofReal_add,
    add_mul, Complex.exp_add]
  linear_combination (-(Complex.exp ((-(ν * k ^ 2 * t) : ℝ) : ℂ) *
    Complex.exp (((k * x : ℝ) : ℂ) * I))) * Complex.norm_mul_exp_arg_mul_I a

/-- For `ν k ≠ 0` and `a ≠ 0` the modulus of the wave is `exp (ν k² (T - t))` with
`T = singTime ν k a`. -/
theorem amp_eq_exp (hν : ν ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0) (t : ℝ) :
    amp ν k a t = Real.exp (ν * k ^ 2 * (singTime ν k a - t)) := by
  have h : ν * k ^ 2 * (singTime ν k a - t) = Real.log ‖a‖ + -(ν * k ^ 2 * t) := by
    rw [singTime, mul_sub, mul_div_cancel₀ _ (mul_ne_zero hν (pow_ne_zero 2 hk)), sub_eq_add_neg]
  rw [h, Real.exp_add, Real.exp_log (norm_pos_iff.mpr ha), amp]

/-- For `ν k ≠ 0` and `a ≠ 0` the modulus of the wave is `1` at the time `singTime ν k a` and at
no other time.

Why it matters: a member of the family has exactly one singular time, and `singTime` is its
name.
Proof idea: the modulus is `exp (ν k² (T - t))` with `T = singTime ν k a` (`amp_eq_exp`), which
is `1` only for `t = T`. -/
theorem amp_eq_one_iff (hν : ν ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0) :
    amp ν k a t = 1 ↔ t = singTime ν k a := by
  rw [amp_eq_exp hν hk ha, Real.exp_eq_one_iff, mul_eq_zero,
    or_iff_right (mul_ne_zero hν (pow_ne_zero 2 hk)), sub_eq_zero]
  exact eq_comm

/-- For `ν > 0` and `k ≠ 0` the time `singTime ν k a` is positive exactly when `|a| > 1` (for
`a = 0` both sides are false, `singTime ν k 0` being `0` by the convention `log 0 = 0`).

Why it matters: for `ν > 0` the members of the family whose singular time lies after the start
are exactly those with `|a| > 1`.
Proof idea: `log |a| / (ν k²)` has the sign of `log |a|`. -/
theorem singTime_pos_iff (hν : 0 < ν) (hk : k ≠ 0) (a : ℂ) : 0 < singTime ν k a ↔ 1 < ‖a‖ := by
  have hpos : 0 < ν * k ^ 2 := by positivity
  rw [singTime, div_pos_iff_of_pos_right hpos, Real.log_pos_iff (norm_nonneg a)]

/-- For `ν k ≠ 0`, every `a` with `|a| = exp (ν k² T)` has `singTime ν k a = T`; so every real
`T` occurs.

Why it matters: the singular time can be prescribed; `exists_blowup` uses this.
Proof idea: `log (exp (ν k² T)) = ν k² T`. -/
theorem singTime_eq_of_norm_eq (hν : ν ≠ 0) (hk : k ≠ 0) {T : ℝ}
    (h : ‖a‖ = Real.exp (ν * k ^ 2 * T)) : singTime ν k a = T := by
  rw [singTime, h, Real.log_exp, mul_div_cancel_left₀ _ (mul_ne_zero hν (pow_ne_zero 2 hk))]

/-- At a time at which the modulus of the wave is not `1` the function `θ = 1 + E` has no zero.
The hypothesis holds for `t ≠ singTime ν k a` when `ν k ≠ 0` and `a ≠ 0` (`amp_eq_one_iff`).

Why it matters: at such a time the function `sol ν k a` has no pole, so its time slice is
smooth and it solves the equation at every point of the slice.
Proof idea: at a zero of `1 + E` the wave is `-1`, of modulus `1`. -/
theorem one_add_wave_ne_zero (h : amp ν k a t ≠ 1) (x : ℝ) : 1 + wave ν k a t x ≠ 0 := by
  intro h0
  apply h
  rw [← norm_wave ν k a t x, eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]

/-- **The zero set of `θ = 1 + E`.** For `ν k ≠ 0` and `a ≠ 0` the function `1 + E` vanishes at
`(t, x)` exactly when `t = singTime ν k a` and `x` is the point `peak k a` moved by an integer
multiple of `2π / k`. By `solvesAt_sol` and `contDiffAt_sol` the function `sol ν k a` is a smooth
solution at every other point.

Why it matters: it locates the singular set of `sol ν k a`: one point in each period, at the
one time `singTime ν k a`.
Proof idea: a zero needs the modulus `1`, which fixes the time. Then
`exp (i (k x + arg a)) = exp (i π)`, which fixes `x` up to multiples of `2π / k`. -/
theorem one_add_wave_eq_zero_iff (hν : ν ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0) :
    1 + wave ν k a t x = 0 ↔
      t = singTime ν k a ∧ ∃ n : ℤ, x = peak k a + n * (2 * π / k) := by
  constructor
  · intro h
    have hamp : amp ν k a t = 1 := by
      by_contra h'
      exact one_add_wave_ne_zero h' x h
    refine ⟨(amp_eq_one_iff hν hk ha).mp hamp, ?_⟩
    have hE : Complex.exp ((k * x + a.arg : ℝ) * I) = Complex.exp (π * I) := by
      rw [Complex.exp_pi_mul_I, ← eq_neg_of_add_eq_zero_right h, wave_eq_amp_mul, hamp,
        Complex.ofReal_one, one_mul]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE
    have h2 : ((k * x + a.arg : ℝ) : ℂ) = ((π + n * (2 * π) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn]
      push_cast
      ring
    have h3 : k * x + a.arg = π + n * (2 * π) := Complex.ofReal_injective h2
    refine ⟨n, ?_⟩
    rw [peak]
    field_simp
    linarith
  · rintro ⟨rfl, n, hx⟩
    have h1 : k * x + a.arg = π + n * (2 * π) := by
      rw [hx, peak, mul_add, mul_div_cancel₀ _ hk, mul_left_comm, mul_div_cancel₀ _ hk]
      ring
    have hE : Complex.exp ((k * x + a.arg : ℝ) * I) = Complex.exp (π * I) := by
      refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨n, ?_⟩
      rw [h1]
      push_cast
      ring
    rw [wave_eq_amp_mul, (amp_eq_one_iff hν hk ha).mpr rfl, hE, Complex.exp_pi_mul_I,
      Complex.ofReal_one, one_mul, add_neg_cancel]

/-- The space derivative of the wave: `E_x = i k E`. -/
theorem hasDerivAt_wave_space (ν k : ℝ) (a : ℂ) (t x : ℝ) :
    HasDerivAt (wave ν k a t) (I * k * wave ν k a t x) x := by
  have h := (((((hasDerivAt_id' x).const_mul k).ofReal_comp.mul_const I).const_add
    ((-(ν * k ^ 2 * t) : ℝ) : ℂ)).cexp).const_mul a
  refine h.congr_deriv ?_
  rw [wave]
  push_cast
  ring

/-- The time derivative of the wave: `E_t = -ν k² E`. Together with `hasDerivAt_wave_space` this
is the heat equation `E_t = ν E_xx`. -/
theorem hasDerivAt_wave_time (ν k : ℝ) (a : ℂ) (t x : ℝ) :
    HasDerivAt (fun s ↦ wave ν k a s x) (-(ν * k ^ 2) * wave ν k a t x) t := by
  have h := (((((hasDerivAt_id' t).const_mul (ν * k ^ 2)).fun_neg.ofReal_comp).add_const
    (((k * x : ℝ) : ℂ) * I)).cexp).const_mul a
  refine h.congr_deriv ?_
  rw [wave]
  push_cast
  ring

/-- At every point `(t, x)` with `1 + E (t, x) ≠ 0` the function `sol ν k a` solves the viscous
Burgers equation `u_t + u u_x = ν u_xx` in the classical sense, for every real `ν`, `k` and
complex `a`.

Why it matters: the function of the family solves the equation itself, with no force and with
the viscous term `ν u_xx`, at every point that is not a zero of `θ`.
Proof idea: apply `solvesAt_coleHopf` to `θ = 1 + E`, `θ₁ = i k E`, `θ₂ = -k² E`,
`θ₃ = -i k³ E`; the wave solves the heat equation. -/
theorem solvesAt_sol (h : 1 + wave ν k a t x ≠ 0) : SolvesAt (ν : ℂ) (sol ν k a) t x := by
  have hx : ∀ y, HasDerivAt (fun y ↦ 1 + wave ν k a t y) (I * k * wave ν k a t y) y :=
    fun y ↦ (hasDerivAt_wave_space ν k a t y).const_add 1
  have hxx : ∀ y, HasDerivAt (fun y ↦ I * k * wave ν k a t y)
      (-(k : ℂ) ^ 2 * wave ν k a t y) y := fun y ↦
    ((hasDerivAt_wave_space ν k a t y).const_mul (I * k)).congr_deriv
      (by linear_combination ((k : ℂ) ^ 2 * wave ν k a t y) * Complex.I_mul_I)
  have hxxx : HasDerivAt (fun y ↦ -(k : ℂ) ^ 2 * wave ν k a t y)
      (-(I * (k : ℂ) ^ 3) * wave ν k a t x) x :=
    ((hasDerivAt_wave_space ν k a t x).const_mul (-(k : ℂ) ^ 2)).congr_deriv (by ring)
  have ht : HasDerivAt (fun s ↦ 1 + wave ν k a s x) (ν * (-(k : ℂ) ^ 2 * wave ν k a t x)) t :=
    ((hasDerivAt_wave_time ν k a t x).const_add 1).congr_deriv (by ring)
  have hxt : HasDerivAt (fun s ↦ I * k * wave ν k a s x)
      (ν * (-(I * (k : ℂ) ^ 3) * wave ν k a t x)) t :=
    ((hasDerivAt_wave_time ν k a t x).const_mul (I * k)).congr_deriv (by ring)
  exact solvesAt_coleHopf (ν : ℂ) (θ := fun s y ↦ 1 + wave ν k a s y)
    (θ₁ := fun s y ↦ I * k * wave ν k a s y) h (.of_forall hx) (.of_forall hxx) hxxx ht hxt

/-- The wave is `C^n` as a function of `(t, x)`, for every `n`, real-analyticity included. -/
theorem contDiff_wave (ν k : ℝ) (a : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ wave ν k a p.1 p.2) := by
  have hc : ContDiff ℝ n ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ ((-(ν * k ^ 2 * p.1) : ℝ) : ℂ)) :=
    hc.comp (contDiff_const.mul contDiff_fst).neg
  have h2 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ ((k * p.2 : ℝ) : ℂ)) :=
    hc.comp (contDiff_const.mul contDiff_snd)
  unfold wave
  exact contDiff_const.mul (h1.add (h2.mul contDiff_const)).cexp

/-- At every point `(t, x)` with `1 + E (t, x) ≠ 0` the function `sol ν k a` is `C^n` in `(t, x)`
jointly, for every `n`: smooth for `n = ∞` and real-analytic for `n = ω`.

Why it matters: regularity is lost only at the zeros of `θ`; at every other point, after the
singular time as well, the function is real-analytic.
Proof idea: the wave is the exponential of a linear function of `(t, x)`, and the denominator
`1 + E` does not vanish at the point. -/
theorem contDiffAt_sol {n : WithTop ℕ∞} (h : 1 + wave ν k a t x ≠ 0) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ sol ν k a p.1 p.2) (t, x) := by
  have hE : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ wave ν k a p.1 p.2) (t, x) :=
    (contDiff_wave ν k a).contDiffAt
  have hden : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ (1 + wave ν k a p.1 p.2)⁻¹) (t, x) :=
    (contDiffAt_const.add hE).fun_inv h
  have hnum : ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ -2 * (ν : ℂ) * (I * k * wave ν k a p.1 p.2))
      (t, x) := contDiffAt_const.mul (contDiffAt_const.mul hE)
  simpa only [sol, div_eq_mul_inv] using hnum.mul hden

/-- At a time at which the modulus of the wave is not `1` the time slice `sol ν k a t` is `C^n`
on the real line, for every `n`.

Why it matters: the datum `sol ν k a 0` of a member with `|a| ≠ 1` is smooth, and so is every
time slice at a time other than the singular time.
Proof idea: `contDiffAt_sol` at every point of the slice; `1 + E` has no zero there by
`one_add_wave_ne_zero`. -/
theorem contDiff_sol_slice {n : WithTop ℕ∞} (h : amp ν k a t ≠ 1) :
    ContDiff ℝ n (sol ν k a t) :=
  contDiff_iff_contDiffAt.mpr fun x ↦
    (contDiffAt_sol (one_add_wave_ne_zero h x)).comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- For `k ≠ 0` the wave has period `2π / k` in `x`. -/
theorem wave_add_period (ν : ℝ) {k : ℝ} (hk : k ≠ 0) (a : ℂ) (t x : ℝ) :
    wave ν k a t (x + 2 * π / k) = wave ν k a t x := by
  have h : k * (x + 2 * π / k) = k * x + 2 * π := by rw [mul_add, mul_div_cancel₀ _ hk]
  have h' : ((-(ν * k ^ 2 * t) : ℝ) : ℂ) + ((k * x + 2 * π : ℝ) : ℂ) * I =
      ((-(ν * k ^ 2 * t) : ℝ) : ℂ) + ((k * x : ℝ) : ℂ) * I + 2 * π * I := by
    push_cast
    ring
  rw [wave, wave, h, h', Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Every time slice of `sol ν k a` is periodic with period `2π / |k|`, for every real `ν`, `k`
and complex `a` (for `k = 0` the statement is trivial, the period being `0`).

Why it matters: the solution is periodic in space, so the energy is measured over one period.
Proof idea: the wave has the period `2π / k` (`wave_add_period`). -/
theorem periodic_sol (ν k : ℝ) (a : ℂ) (t : ℝ) :
    Function.Periodic (sol ν k a t) (2 * π / |k|) := by
  rcases eq_or_ne k 0 with rfl | hk
  · intro x
    simp
  · have h : Function.Periodic (sol ν k a t) (2 * π / k) := fun x ↦ by
      rw [sol, sol, wave_add_period ν hk]
    rcases abs_choice k with h' | h' <;> rw [h']
    · exact h
    · rw [div_neg]
      exact h.neg

/-- **The integral over a period, modulus below `1`.** At a time at which the modulus of the wave
is smaller than `1`, the integral of `sol ν k a t` from any `x₀` to `x₀ + 2π / k` is `0`, for all
real `ν`, `k` and complex `a` (for `k = 0` the interval is a point).

Why it matters: with `integral_sol_of_one_lt_amp` it shows that the integral of the solution
over a period jumps at the singular time; it also enters the energy `integral_norm_sol_sq`.
Proof idea: for `|E| < 1` the function `-2 ν log (1 + E)` is a primitive, and it has the
period of the wave. -/
theorem integral_sol_of_amp_lt_one (h : amp ν k a t < 1) (x₀ : ℝ) :
    ∫ x in x₀..x₀ + 2 * π / k, sol ν k a t x = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hF : ∀ x, HasDerivAt (fun y ↦ -2 * (ν : ℂ) * Complex.log (1 + wave ν k a t y))
      (sol ν k a t x) x := fun x ↦ by
    have hmem : 1 + wave ν k a t x ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_of_norm_lt_one (by rwa [norm_wave])
    refine ((((hasDerivAt_wave_space ν k a t x).const_add 1).clog_real hmem).const_mul
      (-2 * (ν : ℂ))).congr_deriv ?_
    rw [sol]
    ring
  have hc : Continuous (sol ν k a t) := (contDiff_sol_slice (n := 0) h.ne).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x) (hc.intervalIntegrable _ _),
    wave_add_period ν hk, sub_self]

/-- **The integral over a period, modulus above `1`.** At a time at which the modulus of the wave
is larger than `1`, the integral of `sol ν k a t` from any `x₀` to `x₀ + 2π / k` is `-4π ν i`,
for all real `ν`, `k ≠ 0` and complex `a` (for `k < 0` this is minus the integral over the period
`[x₀ + 2π / k, x₀]`); the mean of `u (t, ·)` over a period is `-2 ν i k`.

Why it matters: for `ν ≠ 0` a datum with `|a| > 1` has a mean that is not real. So for `ν > 0`
the members of the family that blow up at a positive time do not have real data.
Proof idea: for `|E| > 1` the function `-2 ν (i k x + log (1 + 1 / E))` is a primitive. Over a
period the logarithm returns to its value and the linear term changes by `-4π ν i`. -/
theorem integral_sol_of_one_lt_amp (hk : k ≠ 0) (h : 1 < amp ν k a t) (x₀ : ℝ) :
    ∫ x in x₀..x₀ + 2 * π / k, sol ν k a t x = -(4 * π * ν) * I := by
  have hG : ∀ x, HasDerivAt
      (fun y : ℝ ↦ -2 * (ν : ℂ) * (I * k * y + Complex.log (1 + (wave ν k a t y)⁻¹)))
      (sol ν k a t x) x := fun x ↦ by
    have hw : wave ν k a t x ≠ 0 := by
      rw [← norm_pos_iff, norm_wave]
      exact zero_lt_one.trans h
    have h1 : 1 + wave ν k a t x ≠ 0 := one_add_wave_ne_zero h.ne' x
    have h1' : wave ν k a t x + 1 ≠ 0 := by rwa [add_comm]
    have hmem : 1 + (wave ν k a t x)⁻¹ ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_of_norm_lt_one (by
        rw [norm_inv, norm_wave]
        exact inv_lt_one_of_one_lt₀ h)
    have hlin : HasDerivAt (fun y : ℝ ↦ I * k * (y : ℂ)) (I * k * ((1 : ℝ) : ℂ)) x :=
      (hasDerivAt_id' x).ofReal_comp.const_mul (I * k)
    have hlog := (((hasDerivAt_wave_space ν k a t x).fun_inv hw).const_add 1).clog_real hmem
    refine ((hlin.fun_add hlog).const_mul (-2 * (ν : ℂ))).congr_deriv ?_
    rw [sol]
    push_cast
    field_simp
    ring
  have hc : Continuous (sol ν k a t) := (contDiff_sol_slice (n := 0) h.ne').continuous
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hG x) (hc.intervalIntegrable _ _),
    wave_add_period ν hk]
  push_cast
  field_simp
  ring

/-- The modulus of `sol ν k a` is `2 |ν| |k| r / |1 + E|` with `r = |a| exp (-ν k² t)`, at every
point (both sides are `0` where `1 + E = 0`). -/
theorem norm_sol (ν k : ℝ) (a : ℂ) (t x : ℝ) :
    ‖sol ν k a t x‖ = 2 * |ν| * |k| * amp ν k a t / ‖1 + wave ν k a t x‖ := by
  rw [sol, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_wave, Complex.norm_I,
    Complex.norm_real, Complex.norm_real, Complex.norm_two, Real.norm_eq_abs, Real.norm_eq_abs]
  ring

/-- At a time at which the modulus `r = |a| exp (-ν k² t)` of the wave is not `1`,
`|u (t, x)| ≤ 2 |ν| |k| r / |1 - r|` for every `x`, with `u = sol ν k a`. At `t = 0` this bounds
the datum by `2 |ν| |k| |a| / | 1 - |a| |`.

Why it matters: at a time with `r ≠ 1` the solution is bounded; at `t = 0` this is the bound
for the datum in `blowup_sol`.
Proof idea: `|1 + E| ≥ |1 - |E||` in the formula `norm_sol` for the modulus. -/
theorem norm_sol_le (h : amp ν k a t ≠ 1) (x : ℝ) :
    ‖sol ν k a t x‖ ≤ 2 * |ν| * |k| * amp ν k a t / |1 - amp ν k a t| := by
  have h1 : |1 - amp ν k a t| ≤ ‖1 + wave ν k a t x‖ := by
    have h2 := abs_norm_sub_norm_le (1 : ℂ) (-wave ν k a t x)
    rwa [norm_one, norm_neg, norm_wave, sub_neg_eq_add] at h2
  rw [norm_sol]
  exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (amp_nonneg ν k a t))
    (abs_pos.mpr (sub_ne_zero.mpr h.symm)) h1

/-- For `k ≠ 0` the wave at the point `peak k a = (π - arg a) / k` is `-|a| exp (-ν k² t)`. -/
theorem wave_peak (ν : ℝ) {k : ℝ} (hk : k ≠ 0) (a : ℂ) (t : ℝ) :
    wave ν k a t (peak k a) = -(amp ν k a t : ℂ) := by
  have hx : k * peak k a + a.arg = π := by rw [peak, mul_div_cancel₀ _ hk, sub_add_cancel]
  rw [wave_eq_amp_mul, hx, Complex.exp_pi_mul_I, mul_neg_one]

/-- At the point `peak k a` the modulus of `sol ν k a` is `2 |ν| |k| r / |1 - r|` with
`r = |a| exp (-ν k² t)`, at every time `t` and for all real `ν`, `k` and complex `a` (both sides
are `0` when `r = 1` or `k = 0`).

Why it matters: the bound of `norm_sol_le` is attained, so `2 |ν| |k| r / |1 - r|` is the
largest value of `|u (t, ·)|`. This is the quantity that blows up.
Proof idea: at `peak k a` the wave is `-r` (`wave_peak`), so `|1 + E| = |1 - r|`. -/
theorem norm_sol_peak (ν k : ℝ) (a : ℂ) (t : ℝ) :
    ‖sol ν k a t (peak k a)‖ = 2 * |ν| * |k| * amp ν k a t / |1 - amp ν k a t| := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [sol]
  · have h : (1 : ℂ) + -(amp ν k a t : ℂ) = ((1 - amp ν k a t : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_eq_add_neg]
    rw [norm_sol, wave_peak ν hk, h, Complex.norm_real, Real.norm_eq_abs]

/-- At every point with `1 + E ≠ 0` the squared modulus of `u = sol ν k a` is an affine function
of `Im u`: `|u|² (1 - r²) = 4 ν k r² (ν k + Im u)` with `r = |a| exp (-ν k² t)`, for all real
`ν`, `k` and complex `a`.

Why it matters: it expresses `|u|²` by `Im u`, whose integral over a period is known. This
gives the energy in closed form (`integral_norm_sol_sq`).
Proof idea: write the value of the wave in real and imaginary parts. Both sides are rational
functions of them, and the identity is checked after multiplying by `|1 + E|²`. -/
theorem norm_sol_sq_mul (h : 1 + wave ν k a t x ≠ 0) :
    ‖sol ν k a t x‖ ^ 2 * (1 - amp ν k a t ^ 2) =
      4 * ν * k * amp ν k a t ^ 2 * (ν * k + (sol ν k a t x).im) := by
  obtain ⟨e, he⟩ : ∃ e : ℂ, e = wave ν k a t x := ⟨_, rfl⟩
  rw [← he] at h
  have hr : amp ν k a t ^ 2 = e.re * e.re + e.im * e.im := by
    rw [← norm_wave ν k a t x, ← he, Complex.sq_norm, Complex.normSq_apply]
  have hN : ‖1 + e‖ ^ 2 = (1 + e.re) * (1 + e.re) + e.im * e.im := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, zero_add]
  have hN0 : (1 + e.re) * (1 + e.re) + e.im * e.im ≠ 0 := by
    rw [← hN]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
  have hu : ‖sol ν k a t x‖ ^ 2 = 4 * ν ^ 2 * k ^ 2 * (e.re * e.re + e.im * e.im) /
      ((1 + e.re) * (1 + e.re) + e.im * e.im) := by
    rw [norm_sol, ← he, div_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, hr, hN]
    norm_num
  have him : (sol ν k a t x).im = -2 * ν * k *
      ((e.re * (1 + e.re) + e.im * e.im) / ((1 + e.re) * (1 + e.re) + e.im * e.im)) := by
    have hs : sol ν k a t x = ((-2 * ν * k : ℝ) : ℂ) * (I * (e / (1 + e))) := by
      rw [sol, ← he]
      push_cast
      ring
    rw [hs, Complex.im_ofReal_mul, Complex.I_mul_im, Complex.div_re, Complex.normSq_apply,
      Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add, ← add_div]
  have hu' : ‖sol ν k a t x‖ ^ 2 * ((1 + e.re) * (1 + e.re) + e.im * e.im) =
      4 * ν ^ 2 * k ^ 2 * (e.re * e.re + e.im * e.im) := (eq_div_iff hN0).mp hu
  have him' : (sol ν k a t x).im * ((1 + e.re) * (1 + e.re) + e.im * e.im) =
      -2 * ν * k * (e.re * (1 + e.re) + e.im * e.im) := by
    rw [him, mul_assoc, div_mul_cancel₀ _ hN0]
  rw [hr]
  apply mul_right_cancel₀ hN0
  linear_combination (1 - (e.re * e.re + e.im * e.im)) * hu' -
    4 * ν * k * (e.re * e.re + e.im * e.im) * him'

/-- The integral of `|u (t, x)|²`, `u = sol ν k a`, from `x₀` to `x₀ + 2π / k`, for `k ≠ 0` and
`r = |a| exp (-ν k² t) ≠ 1`. The interval is oriented, so the value has the sign of `k`. -/
private theorem integral_norm_sol_sq_aux (hk : k ≠ 0) (h : amp ν k a t ≠ 1) (x₀ : ℝ) :
    ∫ x in x₀..x₀ + 2 * π / k, ‖sol ν k a t x‖ ^ 2 =
      8 * π * ν ^ 2 * k * amp ν k a t ^ 2 / |1 - amp ν k a t ^ 2| := by
  have hc : Continuous (sol ν k a t) := (contDiff_sol_slice (n := 0) h).continuous
  have hpos : 0 < 1 + amp ν k a t := by linarith [amp_nonneg ν k a t]
  have hfac : 1 - amp ν k a t ^ 2 = (1 - amp ν k a t) * (1 + amp ν k a t) := by ring
  have hr : 1 - amp ν k a t ^ 2 ≠ 0 := by
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr h.symm) hpos.ne'
  have hpt : ∀ x, ‖sol ν k a t x‖ ^ 2 = 4 * ν * k * amp ν k a t ^ 2 / (1 - amp ν k a t ^ 2) *
      (ν * k + Complex.imCLM (sol ν k a t x)) := fun x ↦ by
    rw [Complex.imCLM_apply, div_mul_eq_mul_div, eq_div_iff hr]
    exact norm_sol_sq_mul (one_add_wave_ne_zero h x)
  have hfi : IntervalIntegrable (fun _ : ℝ ↦ ν * k) MeasureTheory.volume x₀ (x₀ + 2 * π / k) :=
    intervalIntegrable_const
  have hgi : IntervalIntegrable (fun x ↦ Complex.imCLM (sol ν k a t x)) MeasureTheory.volume x₀
      (x₀ + 2 * π / k) := (Complex.imCLM.continuous.comp hc).intervalIntegrable _ _
  have hint : ∫ x in x₀..x₀ + 2 * π / k, Complex.imCLM (sol ν k a t x) =
      Complex.imCLM (∫ x in x₀..x₀ + 2 * π / k, sol ν k a t x) :=
    Complex.imCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_congr (fun x _ ↦ hpt x), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hfi hgi, intervalIntegral.integral_const, hint, smul_eq_mul,
    add_sub_cancel_left]
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : 0 < 1 - amp ν k a t ^ 2 := by
      rw [hfac]
      exact mul_pos (sub_pos.mpr h1) hpos
    rw [integral_sol_of_amp_lt_one h1, map_zero, abs_of_pos h2]
    field_simp
    ring
  · have h2 : 1 - amp ν k a t ^ 2 < 0 := by
      rw [hfac]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr h1) hpos
    have hI : (-(4 * (π : ℂ) * ν) * I).im = -(4 * π * ν) := by simp
    rw [integral_sol_of_one_lt_amp hk h1, abs_of_neg h2, Complex.imCLM_apply, hI]
    field_simp
    ring

/-- **The energy per period.** For `k ≠ 0`, at a time at which the modulus
`r = |a| exp (-ν k² t)` of the wave is not `1`, the integral of `|u (t, x)|²`, `u = sol ν k a`,
over a period `[x₀, x₀ + 2π / |k|]` is `8π ν² |k| r² / |1 - r²|`, for all real `ν` and complex
`a`.

Why it matters: the energy per period is explicit, and for `ν ≠ 0` it is unbounded as `r → 1`.
The energy bound of the real equation is lost.
Proof idea: integrate the identity `norm_sol_sq_mul`, with the two period integrals of `u`
(`integral_sol_of_amp_lt_one`, `integral_sol_of_one_lt_amp`). -/
theorem integral_norm_sol_sq (hk : k ≠ 0) (h : amp ν k a t ≠ 1) (x₀ : ℝ) :
    ∫ x in x₀..x₀ + 2 * π / |k|, ‖sol ν k a t x‖ ^ 2 =
      8 * π * ν ^ 2 * |k| * amp ν k a t ^ 2 / |1 - amp ν k a t ^ 2| := by
  rcases abs_choice k with h' | h' <;> rw [h']
  · exact integral_norm_sol_sq_aux hk h x₀
  · have h1 := integral_norm_sol_sq_aux hk h (x₀ - 2 * π / k)
    rw [sub_add_cancel] at h1
    rw [div_neg, ← sub_eq_add_neg, intervalIntegral.integral_symm, h1]
    ring

/-- **The blowup rate of the family.** For `ν k ≠ 0` and `a ≠ 0`, with `T = singTime ν k a` and
`u = sol ν k a`, the product `|t - T| |u (t, peak k a)|` tends to `2 / |k|` as `t → T`, `t ≠ T`.
By `norm_sol_le` and `norm_sol_peak` the second factor is the largest value of `|u (t, ·)|`.
The rate `|t - T|⁻¹` is faster than the rate `|t - T|^(-1/2)`, which is the one invariant under the
scaling `u (t, x) ↦ λ u (λ² t, λ x)` of the equation.

Why it matters: it is the rate of the blowup of the largest modulus, `2 / (|k| |t - T|)`;
`tendsto_norm_sol_peak` follows from it.
Proof idea: by `norm_sol_peak` and `amp_eq_exp` the modulus is `2 |ν| |k| e^s / |e^s - 1|` with
`s = ν k² (T - t)`, and `(e^s - 1) / s → 1` as `s → 0`. -/
theorem tendsto_mul_norm_sol_peak (hν : ν ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0) :
    Tendsto (fun t ↦ |t - singTime ν k a| * ‖sol ν k a t (peak k a)‖) (𝓝[≠] singTime ν k a)
      (𝓝 (2 / |k|)) := by
  have hν' : |ν| ≠ 0 := abs_ne_zero.mpr hν
  have hk' : |k| ≠ 0 := abs_ne_zero.mpr hk
  -- `(e^s - 1) / s → 1` as `s → 0`, `s ≠ 0`
  have h0 : Tendsto (fun s : ℝ ↦ s⁻¹ * (Real.exp s - 1)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (Real.hasDerivAt_exp 0).tendsto_slope_zero
  -- the exponent `s = ν k² (T - t)` tends to `0` and is not `0` for `t ≠ T`
  have hs : Tendsto (fun t ↦ ν * k ^ 2 * (singTime ν k a - t)) (𝓝[≠] singTime ν k a)
      (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun t : ℝ ↦ ν * k ^ 2 * (singTime ν k a - t) := by fun_prop
      have h : Tendsto (fun t ↦ ν * k ^ 2 * (singTime ν k a - t)) (𝓝 (singTime ν k a))
          (𝓝 (ν * k ^ 2 * (singTime ν k a - singTime ν k a))) := hc.tendsto _
      rw [sub_self, mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Set.mem_compl_singleton_iff.mpr (mul_ne_zero (mul_ne_zero hν (pow_ne_zero 2 hk))
        (sub_ne_zero.mpr fun h ↦ ht h.symm))
  -- so `e^s → 1` and `|s / (e^s - 1)| → 1` as `t → T`
  have h1 : Tendsto (fun t ↦ Real.exp (ν * k ^ 2 * (singTime ν k a - t)))
      (𝓝[≠] singTime ν k a) (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp (hs.mono_right nhdsWithin_le_nhds)
  have h2 : Tendsto (fun t ↦ |(ν * k ^ 2 * (singTime ν k a - t))⁻¹ *
      (Real.exp (ν * k ^ 2 * (singTime ν k a - t)) - 1)|⁻¹) (𝓝[≠] singTime ν k a)
      (𝓝 |1|⁻¹) := (h0.comp hs).abs.inv₀ (abs_ne_zero.mpr one_ne_zero)
  -- the product `2 |ν| |k| e^s · (|ν| k²)⁻¹ · |s / (e^s - 1)|` tends to `2 / |k|`
  have h3 := ((h1.const_mul (2 * |ν| * |k|)).mul_const (|ν| * k ^ 2)⁻¹).mul h2
  have hval : 2 * |ν| * |k| * Real.exp 0 * (|ν| * k ^ 2)⁻¹ * |1|⁻¹ = 2 / |k| := by
    rw [Real.exp_zero, abs_one, inv_one, mul_one, mul_one, ← sq_abs k]
    field_simp
  rw [hval] at h3
  -- for `t ≠ T` this product is `|t - T|` times the modulus at the peak
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hs0 : ν * k ^ 2 * (singTime ν k a - t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hν (pow_ne_zero 2 hk)) (sub_ne_zero.mpr fun h ↦ ht h.symm)
  have hd : |singTime ν k a - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ ht h.symm)
  have he : |Real.exp (ν * k ^ 2 * (singTime ν k a - t)) - 1| ≠ 0 :=
    abs_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hs0 ((Real.exp_eq_one_iff _).mp h))
  rw [norm_sol_peak, amp_eq_exp hν hk ha, abs_sub_comm t, abs_sub_comm 1, abs_mul, abs_inv,
    abs_mul, abs_mul, abs_sq]
  field_simp

/-- If `|t - T| f (t)` tends to a positive limit as `t → T`, `t ≠ T`, then `f (t)` tends to
infinity. -/
private theorem tendsto_atTop_of_abs_sub_mul {f : ℝ → ℝ} {T c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun t ↦ |t - T| * f t) (𝓝[≠] T) (𝓝 c)) : Tendsto f (𝓝[≠] T) atTop := by
  have h0 : Tendsto (fun t : ℝ ↦ t - T) (𝓝[≠] T) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h' : Tendsto (fun t : ℝ ↦ t - T) (𝓝 T) (𝓝 (T - T)) :=
        (continuous_id.sub continuous_const).tendsto _
      rw [sub_self] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Set.mem_compl_singleton_iff.mpr
        (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht))
  have h1 : Tendsto (fun t : ℝ ↦ ‖(t - T)⁻¹‖) (𝓝[≠] T) atTop :=
    tendsto_norm_inv_nhdsNE_zero_atTop.comp h0
  refine (h.pos_mul_atTop hc h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hd : |t - T| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht))
  rw [norm_inv, Real.norm_eq_abs, mul_assoc, mul_comm, mul_assoc, inv_mul_cancel₀ hd, mul_one]

/-- **Blowup of the family.** For `ν k ≠ 0` and `a ≠ 0` the modulus of `sol ν k a` at the point
`peak k a` tends to infinity as `t` tends to `singTime ν k a`, `t ≠ singTime ν k a`, so from both
sides.

Why it matters: the maximum principle of the real equation fails at complex values: the
largest modulus of a smooth bounded periodic solution tends to infinity at a finite time.
Proof idea: by the rate `tendsto_mul_norm_sol_peak` the product of `|t - T|` and the modulus
has a positive limit, so the modulus tends to infinity. -/
theorem tendsto_norm_sol_peak (hν : ν ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0) :
    Tendsto (fun t ↦ ‖sol ν k a t (peak k a)‖) (𝓝[≠] singTime ν k a) atTop :=
  tendsto_atTop_of_abs_sub_mul (div_pos two_pos (abs_pos.mpr hk))
    (tendsto_mul_norm_sol_peak hν hk ha)

/-- **The rate of the energy.** For `ν k ≠ 0` and `a ≠ 0`, with `T = singTime ν k a` and
`u = sol ν k a`, the product of `|t - T|` and the energy `∫ |u (t, x)|² dx` over a period
`[x₀, x₀ + 2π / |k|]` tends to `4π |ν| / |k|` as `t → T`, `t ≠ T`.

Why it matters: it is the rate of the blowup of the energy per period,
`4π |ν| / (|k| |t - T|)`; `tendsto_integral_norm_sol_sq` follows from it.
Proof idea: by `integral_norm_sol_sq` and `norm_sol_peak` the energy is the largest modulus
times `4π |ν| r / (1 + r)`, and `r → 1` as `t → T`; use the rate `tendsto_mul_norm_sol_peak`. -/
theorem tendsto_mul_integral_norm_sol_sq (hν : ν ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0) (x₀ : ℝ) :
    Tendsto (fun t ↦ |t - singTime ν k a| * ∫ x in x₀..x₀ + 2 * π / |k|, ‖sol ν k a t x‖ ^ 2)
      (𝓝[≠] singTime ν k a) (𝓝 (4 * π * |ν| / |k|)) := by
  have hc : Continuous fun t ↦ amp ν k a t := by
    unfold amp
    fun_prop
  have h1 : Tendsto (fun t ↦ amp ν k a t) (𝓝[≠] singTime ν k a) (𝓝 1) := by
    have h : Tendsto (fun t ↦ amp ν k a t) (𝓝 (singTime ν k a))
        (𝓝 (amp ν k a (singTime ν k a))) := hc.tendsto _
    rw [(amp_eq_one_iff hν hk ha).mpr rfl] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t ↦ 4 * π * |ν| * amp ν k a t / (1 + amp ν k a t))
      (𝓝[≠] singTime ν k a) (𝓝 (4 * π * |ν| * 1 / (1 + 1))) :=
    (h1.const_mul _).div (tendsto_const_nhds.add h1) (by norm_num)
  have h3 := (tendsto_mul_norm_sol_peak hν hk ha).mul h2
  have hval : 2 / |k| * (4 * π * |ν| * 1 / (1 + 1)) = 4 * π * |ν| / |k| := by ring
  rw [hval] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : amp ν k a t ≠ 1 := fun h ↦ ht ((amp_eq_one_iff hν hk ha).mp h)
  have hpos : 0 < 1 + amp ν k a t := by linarith [amp_nonneg ν k a t]
  have hp' : 1 + amp ν k a t ≠ 0 := hpos.ne'
  have hfac : 1 - amp ν k a t ^ 2 = (1 - amp ν k a t) * (1 + amp ν k a t) := by ring
  have hd : |1 - amp ν k a t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne.symm)
  rw [integral_norm_sol_sq hk hne, norm_sol_peak, hfac, abs_mul, abs_of_pos hpos, ← sq_abs ν]
  field_simp
  ring

/-- **Blowup of the energy.** For `ν k ≠ 0` and `a ≠ 0` the energy `∫ |u (t, x)|² dx` of
`u = sol ν k a` over a period `[x₀, x₀ + 2π / |k|]`, which is `8π ν² |k| r² / |1 - r²|` at every
time `t ≠ singTime ν k a` (`integral_norm_sol_sq`), tends to infinity as `t` tends to
`singTime ν k a`, `t ≠ singTime ν k a`. For a real-valued smooth periodic solution and `ν > 0`
the energy does not increase; that known fact is not formalized here.

Why it matters: the energy estimate of the real equation fails at complex values: the energy
per period of a smooth periodic solution tends to infinity at a finite time.
Proof idea: by the rate `tendsto_mul_integral_norm_sol_sq` the product of `|t - T|` and the
energy has a positive limit. -/
theorem tendsto_integral_norm_sol_sq (hν : ν ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0) (x₀ : ℝ) :
    Tendsto (fun t ↦ ∫ x in x₀..x₀ + 2 * π / |k|, ‖sol ν k a t x‖ ^ 2) (𝓝[≠] singTime ν k a)
      atTop :=
  tendsto_atTop_of_abs_sub_mul
    (div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (abs_pos.mpr hν)) (abs_pos.mpr hk))
    (tendsto_mul_integral_norm_sol_sq hν hk ha x₀)

/-- **Blowup of the members with `|a| > 1`.** Let `ν > 0`, `k ≠ 0`, `|a| > 1`, `u = sol ν k a`
and `T = singTime ν k a`. Then `T > 0`; the datum `u (0, ·)` is real-analytic, bounded by
`2 ν |k| |a| / (|a| - 1)`, and its integral from `0` to `2π / k` is `-4π ν i`, which is not
real, so the datum is not real-valued; every time slice has period `2π / |k|`; at every point
`(t, x)` other than the points `(T, peak k a + 2π n / k)`, `n` an integer (one point in each
period), the function `u` is real-analytic in `(t, x)` and solves `u_t + u u_x = ν u_xx` in the
classical sense; `|u (t, peak k a)|` tends to infinity as `t → T`, `t ≠ T`; and so does the
energy `∫ |u (t, x)|² dx` over the period `[0, 2π / |k|]`. The statement is about this function:
uniqueness of the solution with the datum `u (0, ·)` in a class of functions is not part of
it.

Why it matters: it states the blowup of the explicit family with all clauses in one place;
`exists_blowup` is its case `k = 1`, `a = exp (ν T)`.
Proof idea: collect `singTime_pos_iff`, `contDiff_sol_slice`, `norm_sol_le`,
`integral_sol_of_one_lt_amp`, `periodic_sol`, `tendsto_norm_sol_peak` and
`tendsto_integral_norm_sol_sq`; away from the zeros of `1 + E`
(`one_add_wave_eq_zero_iff`) use `contDiffAt_sol` and `solvesAt_sol`. -/
theorem blowup_sol (hν : 0 < ν) (hk : k ≠ 0) (ha : 1 < ‖a‖) :
    0 < singTime ν k a ∧ ContDiff ℝ ω (sol ν k a 0) ∧
      (∀ x, ‖sol ν k a 0 x‖ ≤ 2 * ν * |k| * ‖a‖ / (‖a‖ - 1)) ∧
      (∫ x in (0 : ℝ)..2 * π / k, sol ν k a 0 x = -(4 * π * ν) * I) ∧
      (∀ t, Function.Periodic (sol ν k a t) (2 * π / |k|)) ∧
      (∀ t x, ¬(t = singTime ν k a ∧ ∃ n : ℤ, x = peak k a + n * (2 * π / k)) →
        ContDiffAt ℝ ω (fun p : ℝ × ℝ ↦ sol ν k a p.1 p.2) (t, x)) ∧
      (∀ t x, ¬(t = singTime ν k a ∧ ∃ n : ℤ, x = peak k a + n * (2 * π / k)) →
        SolvesAt (ν : ℂ) (sol ν k a) t x) ∧
      Tendsto (fun t ↦ ‖sol ν k a t (peak k a)‖) (𝓝[≠] singTime ν k a) atTop ∧
      Tendsto (fun t ↦ ∫ x in (0 : ℝ)..2 * π / |k|, ‖sol ν k a t x‖ ^ 2)
        (𝓝[≠] singTime ν k a) atTop := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans ha)
  have hT : 0 < singTime ν k a := (singTime_pos_iff hν hk a).mpr ha
  have h0 : amp ν k a 0 ≠ 1 := fun h ↦ hT.ne ((amp_eq_one_iff hν.ne' hk ha0).mp h)
  have hz : ∀ t x, ¬(t = singTime ν k a ∧ ∃ n : ℤ, x = peak k a + n * (2 * π / k)) →
      1 + wave ν k a t x ≠ 0 := fun t x h h' ↦
    h ((one_add_wave_eq_zero_iff hν.ne' hk ha0).mp h')
  have he := tendsto_integral_norm_sol_sq hν.ne' hk ha0 0
  rw [zero_add] at he
  refine ⟨hT, contDiff_sol_slice h0, fun x ↦ ?_, ?_, periodic_sol ν k a,
    fun t x h ↦ contDiffAt_sol (hz t x h), fun t x h ↦ solvesAt_sol (hz t x h),
    tendsto_norm_sol_peak hν.ne' hk ha0, he⟩
  · have hb := norm_sol_le h0 x
    rwa [amp_zero, abs_of_pos hν, abs_sub_comm, abs_of_pos (sub_pos.mpr ha)] at hb
  · have hi := integral_sol_of_one_lt_amp (ν := ν) (a := a) (t := 0) hk (by rwa [amp_zero]) 0
    rwa [zero_add] at hi

/-- **Blowup at a prescribed time for complex-valued viscous Burgers.** For every viscosity
`ν > 0` and every time `T > 0` there is a complex-valued function `u` of `(t, x)` such that the
datum `u (0, ·)` is smooth, bounded by `2 ν exp (ν T) / (exp (ν T) - 1)` and has integral
`-4π ν i` over `[0, 2π]` (which is not real, so the datum is not real-valued); every time slice
is `2π`-periodic; `u` is smooth in `(t, x)` and solves `u_t + u u_x = ν u_xx` in the classical
sense at every point other than the points `(T, π + 2π n)`, `n` an integer; and the modulus
`|u (t, π)|` and the energy `∫ |u (t, x)|² dx` over `[0, 2π]` tend to infinity as `t → T`,
`t ≠ T`. The statement asserts existence only and does not name the function. Uniqueness of the
solution with the datum `u (0, ·)` in a class of functions is not part of it.

Why it matters: with complex values the viscous Burgers equation, with no force and with the
viscous term `ν u_xx`, has a solution from a smooth bounded periodic datum whose modulus and
energy blow up at any prescribed time. This is a statement about a model in one dimension and
not about the Navier-Stokes equations.
Proof idea: take `u = sol ν 1 a` with `a = exp (ν T)`, for which `singTime ν 1 a = T` and
`peak 1 a = π`, and apply `blowup_sol`. -/
@[answers unforced : construction]
theorem exists_blowup {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    ∃ u : ℝ → ℝ → ℂ,
      ContDiff ℝ ∞ (u 0) ∧
      (∀ x, ‖u 0 x‖ ≤ 2 * ν * Real.exp (ν * T) / (Real.exp (ν * T) - 1)) ∧
      (∫ x in (0 : ℝ)..2 * π, u 0 x = -(4 * π * ν) * I) ∧
      (∀ t, Function.Periodic (u t) (2 * π)) ∧
      (∀ t x, ¬(t = T ∧ ∃ n : ℤ, x = π + n * (2 * π)) →
        ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ u p.1 p.2) (t, x)) ∧
      (∀ t x, ¬(t = T ∧ ∃ n : ℤ, x = π + n * (2 * π)) → SolvesAt (ν : ℂ) u t x) ∧
      Tendsto (fun t ↦ ‖u t π‖) (𝓝[≠] T) atTop ∧
      Tendsto (fun t ↦ ∫ x in (0 : ℝ)..2 * π, ‖u t x‖ ^ 2) (𝓝[≠] T) atTop := by
  obtain ⟨a, hn, harg⟩ : ∃ a : ℂ, ‖a‖ = Real.exp (ν * T) ∧ a.arg = 0 :=
    ⟨(Real.exp (ν * T) : ℂ), Complex.norm_of_nonneg (Real.exp_pos _).le,
      Complex.arg_ofReal_of_nonneg (Real.exp_pos _).le⟩
  have h1 : 1 < ‖a‖ := by
    rw [hn]
    exact Real.one_lt_exp_iff.mpr (mul_pos hν hT)
  have hTs : singTime ν 1 a = T :=
    singTime_eq_of_norm_eq hν.ne' one_ne_zero (by rw [hn, one_pow, mul_one])
  have hpk : peak 1 a = π := by rw [peak, harg, sub_zero, div_one]
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9⟩ := blowup_sol hν one_ne_zero h1
  rw [hTs, hpk, div_one] at h6 h7
  rw [hTs, hpk] at h8
  rw [abs_one, div_one, hTs] at h9
  rw [abs_one, mul_one, hn] at h3
  rw [div_one] at h4
  exact ⟨sol ν 1 a, h2.of_le le_top, h3, h4, fun t ↦ by simpa using h5 t,
    fun t x h ↦ (h6 t x h).of_le le_top, h7, h8, h9⟩

end Wave

end NavierStokes.ComplexBurgers

end
