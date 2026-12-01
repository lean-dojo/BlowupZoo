/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.SphericalBessel.IntegralRepresentation
public import Upstream.PDEAtlas.Analysis.Calculus.Taylor.GlobalRemainder
public import Upstream.PDEAtlas.Analysis.Calculus.SeparatedDerivativeBounds
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Derivative bounds for spherical Bessel functions of a scaled argument

## Motivation

The radial factors of the Stokes modes of a ball are combinations of `j_{l-1}(α r)`,
`j_{l+1}(α r)` and a power `r^(l-1)`, or a multiple of `j_l(α r)`, with `α` a root of a boundary
equation. Quadrature and interpolation of these modes need bounds of every derivative in `r`. Which
bounds follow from `|j_l⁽ᵏ⁾| ≤ 1/√((2k+1)(2l+1))`?

## The idea

Each derivative of `r ↦ j_l(α r)` brings down a factor `α`, so the `k`-th derivative is at most
`|α|ᵏ/√((2k+1)(2l+1))`. A combination `a j_m(α r) + b j_n(α r) + c r^p` is differentiated term by
term. The Bessel terms are bounded in this way and the power by its falling factorial, on a disc
`|r| ≤ ρ`. The function `√α · √(2/π) j_l(α r)`, which is `J_{l+1/2}(α r)/√r` for `r > 0`, gets the
factor `α^(k+1/2)`.

## Main results

* `Real.rpow_natCast_add_half` (all `x ≥ 0`, all `n`): `x^(n+1/2) = xⁿ √x`.
* `abs_iteratedDeriv_sphericalBesselJ_comp_mul_le_div_sqrt` (all `l`, `k`, all real `a`, `x`):
  `|dᵏ/drᵏ j_l(a r)| ≤ |a|ᵏ/√((2k+1)(2l+1))`.
* `abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_comp_mul_le` and its form
  `abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_comp_mul_le_rpow` (all `l`, `k`, all `α ≥ 0`, all
  real `x`): the `k`-th derivative of `r ↦ √α · √(2/π) j_l(α r)` is at most
  `√2 α^(k+1/2)/√(π(2k+1)(2l+1))`.
* `contDiff_sphericalBesselJ_add_monomial`,
  `abs_iteratedDeriv_sphericalBesselJ_add_monomial_le` (all indices, all real coefficients, all
  `|x| ≤ ρ`): `a j_m(α r) + b j_n(α r) + c r^p` is smooth, and its `k`-th derivative is at most
  `|α|ᵏ/√(2k+1) (|a|/√(2m+1) + |b|/√(2n+1)) + |c| p(p-1)⋯(p-k+1) ρ^(p-k)`.

* `abs_sphericalBesselJ_sub_taylor_le` (all `l`, `d`, all real `a`, `x`): the Taylor polynomial of
  degree `d` of `j_l` at `a` is within `|x - a|^(d+1)/((d + 1)! √((2d + 3)(2l + 1)))` of `j_l(x)`.

* `sphericalBesselLadder`, `iteratedDeriv_sphericalBesselJ_eq_ladder` (all `k`, `l`, all real
  `x`): `j_l⁽ᵏ⁾(x)` is a rational combination of `j_{l-k}(x), …, j_{l+k}(x)`, by the ladder
  `(2l + 1) j_l' = l j_{l-1} - (l + 1) j_{l+1}` applied `k` times.

* `abs_sum_iterate_sphericalBesselLadder_sub_le` (all `l`, `d`, all real `a`, `h`, all sequences
  within `ε` of the centre values of the degrees `l - d, …, l + d`): the polynomial built by the
  ladder from approximate centre values is within
  `ε ∑_{k ≤ d} |h|ᵏ/k! + |h|^(d+1)/((d + 1)! √((2d + 3)(2l + 1)))` of `j_l(a + h)`.

## Relations

The bound of `j_l⁽ᵏ⁾` is `abs_iteratedDeriv_sphericalBesselJ_le_one_div_sqrt` of
`IntegralRepresentation`, and the scaling is Mathlib's `iteratedDeriv_comp_const_mul`.
`abs_iteratedDeriv_sphericalBesselJ_comp_mul_le_div_sqrt` strengthens
`abs_iteratedDeriv_sphericalBesselJ_comp_mul_le` of `SphericalBessel.Bounds` (the bound `|a|ᵏ`).
`abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_comp_mul_le` is the general form of
`abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_le` of `IntegralRepresentation`, the case `α = 1`,
and is proved from it. The power is bounded by `abs_iteratedDeriv_pow_le` of
`Calculus.SeparatedDerivativeBounds`. `NavierStokes.Nonuniqueness.Exact.Numerics.Bessel` applies
these to the radial factors `U^Y`, `U^X`, `U^Z` of Section 7.5 of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 69). The case `n = 1` of `Real.rpow_natCast_add_half` is
`PDE.Analysis.rpow_three_halves_eq_mul_sqrt` of `Scalar.Powers.ThreeHalves`.

## What stays open

The bounds are uniform in the argument. They do not use the decay of `j_l` near the origin for
large `l`, nor at infinity. Combinations of more than two Bessel functions are not written; they
follow in the same way.
-/

@[expose] public section

open Real

namespace Real

/-- `x ^ (n + 1/2) = x ^ n √x` for `x ≥ 0` and a natural number `n`. -/
theorem rpow_natCast_add_half {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ ((n : ℝ) + 1 / 2) = x ^ n * √x := by
  rw [rpow_add' hx (by positivity), rpow_natCast, sqrt_eq_rpow]

end Real

namespace PDE.Analysis.SpecialFunctions

/-! ### One spherical Bessel function of a scaled argument -/

/-- **The derivatives of `r ↦ j_l(a r)`.** For all `l`, `k` and all real `a`, `x`,
`|dᵏ/drᵏ j_l(a r)| ≤ |a|ᵏ / √((2k+1)(2l+1))` at `r = x`. Each derivative brings down a factor
`a`, and the derivatives of `j_l` are bounded by `1/√((2k+1)(2l+1))`. -/
theorem abs_iteratedDeriv_sphericalBesselJ_comp_mul_le_div_sqrt (l k : ℕ) (a x : ℝ) :
    |iteratedDeriv k (fun r ↦ sphericalBesselJ l (a * r)) x| ≤
      |a| ^ k / √((2 * k + 1) * (2 * l + 1)) := by
  rw [iteratedDeriv_comp_const_mul (contDiff_sphericalBesselJ l) a, abs_mul, abs_pow,
    div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_sphericalBesselJ_le_one_div_sqrt l k _)
    (by positivity)

/-- **The derivatives of `r ↦ √α · √(2/π) j_l(α r)`.** For all `l`, `k`, every `α ≥ 0` and every
real `x`, the `k`-th derivative at `x` is at most `√2 αᵏ √α / √(π (2k+1)(2l+1))` in absolute
value. For `α > 0` and `r > 0` the function is `J_{l+1/2}(α r)/√r`, the radial factor of the
toroidal modes of a ball. The case `α = 1` is `abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_le`,
and the general case follows from it by the chain rule. -/
theorem abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_comp_mul_le (l k : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (x : ℝ) :
    |iteratedDeriv k (fun r ↦ √α * (√(2 / π) * sphericalBesselJ l (α * r))) x| ≤
      √2 * (α ^ k * √α) / √(π * ((2 * k + 1) * (2 * l + 1))) := by
  have hg : ContDiff ℝ k (fun r ↦ √(2 / π) * sphericalBesselJ l r) :=
    contDiff_const.mul (contDiff_sphericalBesselJ l)
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hg α, abs_mul, abs_mul,
    abs_pow, abs_of_nonneg (Real.sqrt_nonneg α), abs_of_nonneg hα]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_le l k (α * x)) (pow_nonneg hα k))
    (Real.sqrt_nonneg α)).trans_eq ?_
  ring

/-- **The derivatives of `r ↦ √α · √(2/π) j_l(α r)`, with a real power.** The bound of
`abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_comp_mul_le` written as
`√2 α^(k+1/2) / √(π (2k+1)(2l+1))`. -/
theorem abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_comp_mul_le_rpow (l k : ℕ) {α : ℝ}
    (hα : 0 ≤ α) (x : ℝ) :
    |iteratedDeriv k (fun r ↦ √α * (√(2 / π) * sphericalBesselJ l (α * r))) x| ≤
      √2 * α ^ ((k : ℝ) + 1 / 2) / √(π * ((2 * k + 1) * (2 * l + 1))) := by
  rw [Real.rpow_natCast_add_half hα]
  exact abs_iteratedDeriv_sqrt_mul_sphericalBesselJ_comp_mul_le l k hα x

/-! ### Two spherical Bessel functions and a power -/

/-- A combination `a j_m(α r) + b j_n(α r) + c r^p` of two spherical Bessel functions of a scaled
argument and a power is smooth on the line. -/
theorem contDiff_sphericalBesselJ_add_monomial (m n p : ℕ) (a b c α : ℝ) {N : WithTop ℕ∞} :
    ContDiff ℝ N (fun r ↦ a * sphericalBesselJ m (α * r) + b * sphericalBesselJ n (α * r) +
      c * r ^ p) := by
  have hJ (i : ℕ) : ContDiff ℝ N (fun r ↦ sphericalBesselJ i (α * r)) :=
    (contDiff_sphericalBesselJ i).fun_comp (contDiff_const.mul contDiff_fun_id)
  exact ((contDiff_const.mul (hJ m)).add (contDiff_const.mul (hJ n))).add
    (contDiff_const.mul (contDiff_fun_id.pow p))

/-- **The derivatives of a combination of two spherical Bessel functions and a power.** For all
indices `m`, `n`, `p`, all real `a`, `b`, `c`, `α` and all `|x| ≤ ρ`, the `k`-th derivative of
`r ↦ a j_m(α r) + b j_n(α r) + c r^p` at `x` is at most

`|α|ᵏ/√(2k+1) · (|a|/√(2m+1) + |b|/√(2n+1)) + |c| · p (p-1) ⋯ (p-k+1) ρ^(p-k)`.

The radial factors of the poloidal modes of a ball have this form with `m = l - 1`, `n = l + 1`
and `p = l - 1`. The three terms are differentiated separately. The Bessel terms are bounded by
`abs_iteratedDeriv_sphericalBesselJ_comp_mul_le_div_sqrt` and the power by
`abs_iteratedDeriv_pow_le`. -/
theorem abs_iteratedDeriv_sphericalBesselJ_add_monomial_le (k m n p : ℕ) (a b c α : ℝ)
    {x ρ : ℝ} (hx : |x| ≤ ρ) :
    |iteratedDeriv k (fun r ↦ a * sphericalBesselJ m (α * r) + b * sphericalBesselJ n (α * r) +
        c * r ^ p) x| ≤
      |α| ^ k / √(2 * k + 1) * (|a| / √(2 * m + 1) + |b| / √(2 * n + 1)) +
        |c| * (p.descFactorial k * ρ ^ (p - k)) := by
  have hJ (i : ℕ) : ContDiffAt ℝ k (fun r ↦ sphericalBesselJ i (α * r)) x :=
    ((contDiff_sphericalBesselJ i).fun_comp (contDiff_const.mul contDiff_fun_id)).contDiffAt
  have ha : ContDiffAt ℝ k (fun r ↦ a * sphericalBesselJ m (α * r)) x :=
    contDiffAt_const.mul (hJ m)
  have hb : ContDiffAt ℝ k (fun r ↦ b * sphericalBesselJ n (α * r)) x :=
    contDiffAt_const.mul (hJ n)
  have hc : ContDiffAt ℝ k (fun r : ℝ ↦ c * r ^ p) x :=
    contDiffAt_const.mul (contDiffAt_fun_id.pow p)
  -- the bounds of the three terms
  have hm := mul_le_mul_of_nonneg_left
    (abs_iteratedDeriv_sphericalBesselJ_comp_mul_le_div_sqrt m k α x) (abs_nonneg a)
  have hn := mul_le_mul_of_nonneg_left
    (abs_iteratedDeriv_sphericalBesselJ_comp_mul_le_div_sqrt n k α x) (abs_nonneg b)
  have hp := mul_le_mul_of_nonneg_left (PDE.Analysis.abs_iteratedDeriv_pow_le p k hx)
    (abs_nonneg c)
  rw [← abs_mul] at hm hn hp
  -- differentiate term by term
  rw [iteratedDeriv_fun_add (ha.add hb) hc, iteratedDeriv_fun_add ha hb]
  simp only [iteratedDeriv_const_mul_field]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add hm hn) hp).trans_eq ?_)
  rw [Real.sqrt_mul (by positivity) (2 * (m : ℝ) + 1),
    Real.sqrt_mul (by positivity) (2 * (n : ℝ) + 1)]
  ring

/-- **The Taylor cell bound for the spherical Bessel functions.** For every degree `l`, every
order `d` and all real `a`, `x`, the Taylor polynomial of degree `d` of `j_l` at `a` is within
`|x - a|^(d+1) / ((d + 1)! √((2d + 3)(2l + 1)))` of `j_l(x)`. So one centre serves a whole cell
of nodes, with an error that does not depend on the centre: on a cell of half-width `H` it is at
most `H^(d+1)/(d + 1)!`. This is the error bound of a program that evaluates `j_l` at all nodes
of a cell from one centre. -/
theorem abs_sphericalBesselJ_sub_taylor_le (l d : ℕ) (a x : ℝ) :
    |sphericalBesselJ l x - ∑ i ∈ Finset.range (d + 1),
        iteratedDeriv i (sphericalBesselJ l) a * (x - a) ^ i / (i.factorial : ℝ)| ≤
      1 / √((2 * ((d + 1 : ℕ) : ℝ) + 1) * (2 * l + 1)) * |x - a| ^ (d + 1) /
        ((d + 1).factorial : ℝ) :=
  abs_sub_taylor_le_of_abs_iteratedDeriv_le (contDiff_sphericalBesselJ l)
    (fun t ↦ abs_iteratedDeriv_sphericalBesselJ_le_one_div_sqrt l (d + 1) t) a x

/-! ### The derivatives at a point from the values of the neighbours -/

/-- The ladder of the spherical Bessel functions on a sequence of values:
`(D a)_l = (l a_{l-1} - (l + 1) a_{l+1}) / (2l + 1)`. For `a_l = j_l(x)` it gives `j_l'(x)`
(`deriv_sphericalBesselJ_eq_ladder`). At `l = 0` the first term is absent. -/
noncomputable def sphericalBesselLadder (a : ℕ → ℝ) (l : ℕ) : ℝ :=
  (l * a (l - 1) - (l + 1) * a (l + 1)) / (2 * l + 1)

/-- `(2l + 1) j_l' = l j_{l-1} - (l + 1) j_{l+1}` for every `l`, in the form of the ladder. -/
theorem deriv_sphericalBesselJ_eq_ladder (l : ℕ) :
    deriv (sphericalBesselJ l) =
      fun x ↦ sphericalBesselLadder (fun n ↦ sphericalBesselJ n x) l := by
  rcases l with _ | l
  · rw [deriv_sphericalBesselJ_zero]
    funext x
    simp [sphericalBesselLadder]
  · rw [deriv_sphericalBesselJ_succ]
    funext x
    simp only [sphericalBesselLadder, Nat.add_sub_cancel]
    rw [show l + 1 + 1 = l + 2 from rfl]
    push_cast
    ring

/-- **Every derivative of `j_l` at a point from the values `j_{l-k}, …, j_{l+k}` at that point.**
For all `k`, `l` and every real `x`, `j_l⁽ᵏ⁾(x)` is the entry `l` of the ladder applied `k` times
to the sequence `n ↦ j_n(x)`. The coefficients are rational, so the Taylor polynomial of
`abs_sphericalBesselJ_sub_taylor_le` at a centre is computed exactly from the values of the
neighbouring degrees at the centre. -/
theorem iteratedDeriv_sphericalBesselJ_eq_ladder (k l : ℕ) (x : ℝ) :
    iteratedDeriv k (sphericalBesselJ l) x =
      (sphericalBesselLadder^[k] fun n ↦ sphericalBesselJ n x) l := by
  induction k generalizing l with
  | zero => rw [iteratedDeriv_zero, Function.iterate_zero, id]
  | succ k ih =>
    have hcd : ∀ n, ContDiffAt ℝ k (sphericalBesselJ n) x := fun n ↦
      (contDiff_sphericalBesselJ n).contDiffAt
    have h1 : iteratedDeriv k
        (fun y ↦ sphericalBesselLadder (fun n ↦ sphericalBesselJ n y) l) x =
        (l * iteratedDeriv k (sphericalBesselJ (l - 1)) x -
          (l + 1) * iteratedDeriv k (sphericalBesselJ (l + 1)) x) / (2 * l + 1) := by
      simp only [sphericalBesselLadder]
      rw [iteratedDeriv_div_const,
        iteratedDeriv_fun_sub (contDiffAt_const.mul (hcd _)) (contDiffAt_const.mul (hcd _)),
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    rw [iteratedDeriv_succ', deriv_sphericalBesselJ_eq_ladder, Function.iterate_succ_apply', h1,
      ih, ih]
    rfl

/-- The ladder is linear: it maps a difference of sequences to the difference. -/
theorem sphericalBesselLadder_sub (a b : ℕ → ℝ) (l : ℕ) :
    sphericalBesselLadder (fun n ↦ a n - b n) l =
      sphericalBesselLadder a l - sphericalBesselLadder b l := by
  simp only [sphericalBesselLadder]
  ring

/-- The iterated ladder maps a difference of sequences to the difference. -/
theorem iterate_sphericalBesselLadder_sub (k : ℕ) (a b : ℕ → ℝ) :
    sphericalBesselLadder^[k] (fun n ↦ a n - b n) =
      fun l ↦ (sphericalBesselLadder^[k] a) l - (sphericalBesselLadder^[k] b) l := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,
      show sphericalBesselLadder (fun n ↦ a n - b n) =
        fun l ↦ sphericalBesselLadder a l - sphericalBesselLadder b l from
        funext (sphericalBesselLadder_sub a b), ih]
    rfl

/-- The ladder does not increase the size: if `|w n| ≤ ε` for `n` between `l - 1` and `l + 1`,
then `|(D w)_l| ≤ ε`. The two weights `l/(2l + 1)` and `(l + 1)/(2l + 1)` add up to `1`. -/
theorem abs_sphericalBesselLadder_le {w : ℕ → ℝ} {ε : ℝ} {l : ℕ}
    (h : ∀ n, l - 1 ≤ n → n ≤ l + 1 → |w n| ≤ ε) : |sphericalBesselLadder w l| ≤ ε := by
  have h1 := h (l - 1) le_rfl (by omega)
  have h2 := h (l + 1) (by omega) le_rfl
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  rw [sphericalBesselLadder, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * l + 1),
    div_le_iff₀ (by positivity)]
  calc |(l : ℝ) * w (l - 1) - (l + 1) * w (l + 1)|
      ≤ |(l : ℝ) * w (l - 1)| + |((l : ℝ) + 1) * w (l + 1)| := abs_sub _ _
    _ = l * |w (l - 1)| + (l + 1) * |w (l + 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg (by positivity : (0 : ℝ) ≤ l + 1)]
    _ ≤ l * ε + (l + 1) * ε :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hl)
          (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = ε * (2 * l + 1) := by ring

/-- The ladder applied `k` times does not increase the size: if `|w n| ≤ ε` for `n` between
`l - k` and `l + k`, then `|(Dᵏ w)_l| ≤ ε`. -/
theorem abs_iterate_sphericalBesselLadder_le {ε : ℝ} (k : ℕ) {w : ℕ → ℝ} {l : ℕ}
    (h : ∀ n, l - k ≤ n → n ≤ l + k → |w n| ≤ ε) : |(sphericalBesselLadder^[k] w) l| ≤ ε := by
  induction k generalizing w l with
  | zero => exact h l (by omega) (by omega)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih fun n hn hn' ↦ abs_sphericalBesselLadder_le fun m hm hm' ↦
      h m (by omega) (by omega)

/-- **Values of `j_l` on a cell from approximate values at the centre.** Let `v n` be within `ε`
of `j_n(a)` for every degree `n` between `l - d` and `l + d`. Then the polynomial
`∑_{k ≤ d} (Dᵏ v)_l hᵏ/k!`, built from these numbers alone by the ladder `D`, is within
`ε ∑_{k ≤ d} |h|ᵏ/k! + |h|^(d+1)/((d + 1)! √((2d + 3)(2l + 1)))` of `j_l(a + h)`, for every real
`h`. The first term is at most `ε e^{|h|}`. This is the error bound of a program that evaluates
`j_l` at all nodes of a cell from enclosures at one centre. -/
theorem abs_sum_iterate_sphericalBesselLadder_sub_le (l d : ℕ) (a h : ℝ) {ε : ℝ} {v : ℕ → ℝ}
    (hv : ∀ n, l - d ≤ n → n ≤ l + d → |v n - sphericalBesselJ n a| ≤ ε) :
    |∑ k ∈ Finset.range (d + 1), (sphericalBesselLadder^[k] v) l * h ^ k / (k.factorial : ℝ) -
        sphericalBesselJ l (a + h)| ≤
      ε * ∑ k ∈ Finset.range (d + 1), |h| ^ k / (k.factorial : ℝ) +
        1 / √((2 * ((d + 1 : ℕ) : ℝ) + 1) * (2 * l + 1)) * |h| ^ (d + 1) /
          ((d + 1).factorial : ℝ) := by
  set J : ℕ → ℝ := fun n ↦ sphericalBesselJ n a with hJ
  have hT := abs_sphericalBesselJ_sub_taylor_le l d a (a + h)
  rw [add_sub_cancel_left] at hT
  have hsum : ∑ i ∈ Finset.range (d + 1),
      iteratedDeriv i (sphericalBesselJ l) a * h ^ i / (i.factorial : ℝ) =
      ∑ k ∈ Finset.range (d + 1), (sphericalBesselLadder^[k] J) l * h ^ k / (k.factorial : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDeriv_sphericalBesselJ_eq_ladder]
  rw [hsum] at hT
  -- The centre error passes through the ladder without growing.
  have hδ : |∑ k ∈ Finset.range (d + 1),
      ((sphericalBesselLadder^[k] v) l - (sphericalBesselLadder^[k] J) l) * h ^ k /
        (k.factorial : ℝ)| ≤ ε * ∑ k ∈ Finset.range (d + 1), |h| ^ k / (k.factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hle : |(sphericalBesselLadder^[k] v) l - (sphericalBesselLadder^[k] J) l| ≤ ε := by
      have h1 := abs_iterate_sphericalBesselLadder_le (ε := ε) k (w := fun n ↦ v n - J n) (l := l)
        fun n hn hn' ↦ hv n (by omega) (by omega)
      rwa [iterate_sphericalBesselLadder_sub] at h1
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ)),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  calc |∑ k ∈ Finset.range (d + 1), (sphericalBesselLadder^[k] v) l * h ^ k / (k.factorial : ℝ) -
        sphericalBesselJ l (a + h)|
      = |(∑ k ∈ Finset.range (d + 1),
          ((sphericalBesselLadder^[k] v) l - (sphericalBesselLadder^[k] J) l) * h ^ k /
            (k.factorial : ℝ)) -
          (sphericalBesselJ l (a + h) - ∑ k ∈ Finset.range (d + 1),
            (sphericalBesselLadder^[k] J) l * h ^ k / (k.factorial : ℝ))| := by
        congr 1
        simp only [sub_mul, sub_div, Finset.sum_sub_distrib]
        ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hδ hT)

end PDE.Analysis.SpecialFunctions
