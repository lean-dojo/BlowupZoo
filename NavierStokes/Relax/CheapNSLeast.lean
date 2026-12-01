/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Relax.CheapNS
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Questions.NavierStokes

/-!
# The least solution of the cheap Navier-Stokes equation in Fourier variables

## Motivation

Question `unforced` (from Hou's second question): what must be given up to get a blowup without
a force? For the cheap Navier-Stokes equation this module asks: is there a solution in Fourier
variables that is finite at first and has infinite mass later? The thought experiment is
`relax`, with the option of the cheap equation.

`NavierStokes.Relax.CheapNS` proves that, for a datum with enough mass in a shell, every
function with values in `[0, ∞]` that satisfies the Fourier-side identity of the cheap
Navier-Stokes equation of S. Montgomery-Smith, or only two inequalities, has infinite mass at
an explicit time. That class contains the constant `∞`. This module is about one member of the
class, `NavierStokes.CheapNS.leastSolution μ u₀`: the least fixed point of the map
`w ↦ heatFlow u₀ + duhamel μ w` (`picard μ u₀`) among all functions `ℝ → E → ℝ≥0∞`.

## The idea

The least solution lies below every function `w` that is at least the right side of the
identity evaluated at `w`. So one such function bounds it. Let the datum be at most `g`, and
let the convolution of `g` with itself be at most `K g`. Then the function `2 g`, constant in
time, is such a function for a short time: the heat flow of the datum is at most `g`, and the
Duhamel term of `2 g` is at most `4 K √t g`, which is at most `g` as long as
`t ≤ 1 / (16 K²)`. The functions `g(ξ) = C (1 + ‖ξ‖)^(-p)` with `p` larger than the dimension
have this property: they are integrable, and `1 + ‖ξ‖` is at most twice the larger of
`1 + ‖η‖` and `1 + ‖ξ - η‖`. Every bounded datum that vanishes off a bounded set is below such
a function, so its least solution has finite values and finite mass for a short time. If the
datum also has enough mass in a ball inside a shell, the blowup theorem of
`NavierStokes.Relax.CheapNS` applies to the least solution and gives infinite mass at a later
time.

The module has two parts.

**A local bound.** If the datum is at most `g` and `g ⋆ g ≤ K g` with a constant `K > 0`, then
the least solution is at most `2 g` on the time interval `[0, 1 / (16 K²)]`. On a
finite-dimensional space with a Haar measure the function `g(ξ) = C (1 + ‖ξ‖)^(-p)` has this
property when `p` is larger than the dimension, with `K = 2^(p + 1) ∫ g dμ + 1`. So for every
datum below such a function, and in particular for every bounded datum that vanishes off a
bounded set, the least solution has finite values and finite mass on that interval.

**Data.** Let `ρ > 0` and let `W₀` be bounded above and zero off a ball of radius `ρ / 4` in
the shell `ρ / 2 ≤ ‖ξ‖ ≤ ρ`, and let the lower integral of its positive part be `1`. Then for
every `A > 2^(13/3) ρ` there is `τ > 0` such that for every datum between `A W₀` and the even
datum `A (W₀(ξ) + W₀(-ξ))`: the least solution satisfies the identity at all times, it has
finite values and finite mass on `[0, τ]`, and it has infinite mass at the time
`(log 2) / (3 ρ²)`. On `ℝⁿ` with the Lebesgue measure, `ρ = 1` and the ball about `(3/4) e₁`,
the even data include the data of Theorem 1 of the paper for real `w` (`ŵ ≥ 0` even with `L¹`
norm `2`, zero off two balls). The inverse Fourier transform of an integrable function `û₀ ≥ 0`
is real-valued if and only if `û₀` is even almost everywhere; for `W₀ ≥ 0` the datum `A W₀` is
not. Smooth functions `W₀ ≥ 0` of this kind exist, and on `EuclideanSpace ℝ (Fin n)` the
statement is given for one smooth even datum, in the normalization of the paper.

## Main results

The results on the majorant and on the data are for every finite-dimensional real normed space
with its Borel sets and a Haar measure. None is about one example. The statements
`exists_datum_blowup` and `exists_datum_blowup_euclidean` are existence statements for data:
they assert one function `W₀` for each space, scale and centre, and hold for every amplitude
`A` above the threshold.

* **definition** `NavierStokes.CheapNS.majorant C p`: the function `ξ ↦ C (1 + ‖ξ‖)^(-p)` with
  values in `[0, ∞]`, and `NavierStokes.CheapNS.majorantConst μ C p`: the constant
  `K = 2^(p + 1) ∫ majorant C p dμ + 1`.
* **family** `NavierStokes.CheapNS.leastSolution_le_two_mul`: if `u₀ ≤ g` and `g ⋆ g ≤ K g` with
  `K > 0`, then the least solution is at most `2 g` for `t ∈ [0, 1 / (16 K²)]` (any measure, no
  measurability).
* **general lemma** `NavierStokes.CheapNS.lconvolution_majorant_le`: for `C ≥ 0`, `p ≥ 0` and a
  translation-invariant measure for which `g = majorant C p` has finite integral,
  `g ⋆ g ≤ K g` with `K = majorantConst μ C p`.
* **general lemma** `NavierStokes.CheapNS.lintegral_majorant_lt_top`: for a Haar measure on a
  finite-dimensional space the integral of `majorant C p` is finite when `p` is larger than the
  dimension.
* **family** `NavierStokes.CheapNS.leastSolution_le_two_mul_majorant`: the local theorem. For
  every datum `u₀ ≤ majorant C p` with `C ≥ 0` and `p` larger than the dimension, the least
  solution is at most `2 majorant C p` at all times in `[0, 1 / (16 K²)]`,
  `K = majorantConst μ C p`.
* **family** `NavierStokes.CheapNS.leastSolution_lt_top_of_le_majorant`: so the least solution
  has finite values and finite integral at these times.
* **general lemma** `NavierStokes.CheapNS.exists_majorant`: a function that is bounded above and
  vanishes off a closed ball is below `majorant C p` for every `p ≥ 0` and a suitable `C`.
* **family** `NavierStokes.CheapNS.exists_leastSolution_lt_top`: so the least solution of a datum
  that is bounded and vanishes off a closed ball has finite values and finite integral on an
  interval `[0, τ]`, `τ > 0`.
* **family** `NavierStokes.CheapNS.datum_blowup`: the statement on data described above, for
  every `ρ > 0`, every `c` with `‖c‖ = 3 ρ / 4`, every `W₀` that is bounded above, vanishes off
  the closed ball of radius `ρ / 4` about `c` and whose positive part has lower integral `1`,
  and every `A > 2^(13/3) ρ`. It also has the clause that every super-solution on `[0, T]`,
  `T ≥ (log 2) / (3 ρ²)`, with a datum `≥ A W₀` has infinite mass and unbounded weighted shell
  masses at the time `(log 2) / (3 ρ²)`.
* **construction** `NavierStokes.CheapNS.exists_datum_blowup`: there is a smooth `W₀ ≥ 0` with
  these properties, chosen before `A`. The witness is a normalized bump function.
* **construction** `NavierStokes.CheapNS.exists_datum_blowup_euclidean`: the same on
  `EuclideanSpace ℝ (Fin n)`, `n ≥ 1`, with the Lebesgue measure, `ρ = 1`, `c = (3/4) e₁`, for
  the even datum `A (W₀(ξ) + W₀(-ξ))` with `A > 2^(13/3)`: the least solution is finite with
  finite mass on an interval `[0, τ]`, `τ > 0`, and has infinite mass at the time `(log 2) / 3`,
  and every super-solution with a datum at least this one has infinite mass at that time.

## Relations

* Uses `NavierStokes.Relax.CheapNS`: `NavierStokes.CheapNS.leastSolution_le` and
  `NavierStokes.CheapNS.lintegral_kernel_le_sqrt` for the local bound;
  `NavierStokes.CheapNS.isMildSolution_leastSolution`,
  `NavierStokes.CheapNS.IsSuperSolution.iSup_shell_eq_top_of_rpow_lt` and
  `NavierStokes.CheapNS.IsSuperSolution.lintegral_eq_top_of_rpow_le` for the infinite mass;
  `NavierStokes.CheapNS.closedBall_subset_shell`, `NavierStokes.CheapNS.ofReal_le_setLIntegral`
  and `NavierStokes.CheapNS.exists_smooth_datum` for the data. The integrability of the majorant
  is Mathlib's `finite_integral_one_add_norm`.
* Inside the module: `leastSolution_le_two_mul_majorant` is `leastSolution_le_two_mul` with
  `lconvolution_majorant_le` and `lintegral_majorant_lt_top`, and
  `leastSolution_lt_top_of_le_majorant` is its corollary. `exists_leastSolution_lt_top` is the
  case `p = n + 1` with `exists_majorant`. `exists_datum_blowup` is `datum_blowup` for the
  function of `exists_smooth_datum`, and `exists_datum_blowup_euclidean` is the corollary of
  `exists_datum_blowup` with `ρ = 1`, `c = (3/4) e₁` and the Lebesgue measure, for the even
  datum.
* `datum_blowup` is the case, for the least solution and for the data of the kind of the paper,
  of the blowup theorems of `NavierStokes.Relax.CheapNS`, which hold for all super-solutions
  (`NavierStokes.CheapNS.IsSuperSolution.iSup_shell_eq_top`,
  `NavierStokes.CheapNS.IsSuperSolution.lintegral_eq_top`).
* No other module of the libraries imports this one.
* The tag `answers` on `exists_datum_blowup_euclidean` names the question `unforced` of
  `Questions.NavierStokes`.

## What stays open

* That the least solution has finite mass up to a first time at which its mass tends to
  infinity, and where that time is. An estimate of the mass alone would give finite mass on
  `[0, e / (32 m²)]` for a measurable datum of mass `m`: about `2 · 10⁻⁴` for `m = 2^(13/3)`,
  and about `5 · 10⁻⁵` for the even datum, whose mass is `2 A`. This estimate is not formalized.
* Uniqueness of finite solutions of the identity, and the comparison of the least solution with
  the mild solutions of the paper in physical space.
* That a smooth even function with compact support is the Fourier transform of a real Schwartz
  function.
* Theorem 3 of the paper (a datum in the homogeneous Besov space with indices `(-1, ∞, ∞)`
  without a solution, for any `T > 0`; the theorem needs `w ≠ 0`, which its printed hypotheses
  do not say). No function space is formalized.
* The physical-space theorem of the paper: the statements are about the equation in Fourier
  variables (see `NavierStokes.Relax.CheapNS`).

## How short the interval is

The interval `[0, τ]` of the data theorems is the one of the local theorem: `τ = 1 / (16 K²)`
with `K = 2^(p + 1) ∫ g dμ + 1`, `p = n + 1`, and `g = C (1 + ‖ξ‖)^(-p)` a bound of the datum.
For `n = 1`, `ρ = 1`, the Lebesgue measure and `A` near `2^(13/3)`, the function `W₀` has
supremum at least `2`, the proof bounds the even datum by a constant that is at least `80`, and
this gives `C ≥ 324`, `∫ g ≥ 648`, `K ≥ 5185` and `τ < 3 · 10⁻⁹`, against the time
`(log 2) / 3 ≈ 0.231` of infinite mass. The clauses of the data theorems force
`τ < (log 2) / (3 ρ²)` in every case. The constant `K` is at least `1`, so the local theorem
never gives more than `τ = 1/16`. Nothing is proved about the least solution at the times
between `τ` and `(log 2) / (3 ρ²)`.

## Implementation notes

The inequality `g ⋆ g ≤ K g` of the local bound is related to the majorizing kernels of
Bhattacharya et al., functions `h` with `h ⋆ h ≤ B |ξ| h`, which abstract the method of Le Jan
and Sznitman for the Navier-Stokes equations in Fourier variables. The inequality used here has
no factor `|ξ|`; this is why the bound is local in time, through the factor `√t`. PDEAtlas has
the weight `PDE.polynomialWeight` on `ℝⁿ` with Peetre's inequality
(`PDE/Analysis/Distribution/Schwartz/KernelConvolution.lean`), which is a different inequality
with a natural exponent, so it is not used.

## References

* S. Montgomery-Smith, *Finite time blow up for a Navier-Stokes like equation*,
  Proc. Amer. Math. Soc. 129 (2001), 3025-3029, arXiv:math/9911223.
* Y. Le Jan and A. S. Sznitman, *Stochastic cascades and 3-dimensional Navier-Stokes
  equations*, Probab. Theory Related Fields 109 (1997), 343-366.
* R. N. Bhattacharya, L. Chen, S. Dobson, R. B. Guenther, C. Orum, M. Ossiander, E. Thomann and
  E. C. Waymire, *Majorizing kernels and stochastic cascades with applications to incompressible
  Navier-Stokes equations*, Trans. Amer. Math. Soc. 355 (2003), 5003-5040.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Pointwise ContDiff

namespace NavierStokes.CheapNS

/-! ### A local bound for the least solution -/

section LocalBound

variable {E : Type*}

/-- **A local bound for the least solution.** If the datum is at most `g` and `g ⋆ g ≤ K g`
pointwise for a constant `K > 0`, then the least solution is at most `2 g` at all times
`t ∈ [0, 1 / (16 K²)]`. This holds for every measure and needs no measurability.

Why it matters: the least solution is not the trivial solution `∞`. For a datum below such a
`g` with finite values it is finite for a short time.
Proof idea: the function `2 g`, constant in time, satisfies
`heatFlow u₀ + duhamel μ (2 g) ≤ 2 g` on this interval: the heat flow is at most `g`, and the
Duhamel term is at most `√t · 4 K g ≤ g` by `lintegral_kernel_le_sqrt`. Then `leastSolution_le`
applies. -/
theorem leastSolution_le_two_mul [SeminormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}
    {u₀ g : E → ℝ≥0∞} {K : ℝ} (hK : 0 < K) (hu : u₀ ≤ g)
    (hg : ∀ ξ, (g ⋆ₗ[μ] g) ξ ≤ ENNReal.ofReal K * g ξ) :
    ∀ t ∈ Icc 0 (1 / (16 * K ^ 2)), ∀ ξ, leastSolution μ u₀ t ξ ≤ 2 * g ξ := by
  -- it is enough that `w = 2 g` satisfies `heatFlow u₀ + duhamel μ w ≤ w` on the interval
  refine leastSolution_le (w := fun _ ξ => 2 * g ξ) fun t ht ξ => ?_
  -- the heat flow of the datum is at most `g`
  have h1 : heatFlow u₀ t ξ ≤ g ξ := by
    unfold heatFlow
    have h0 : ENNReal.ofReal (Real.exp (-(t * ‖ξ‖ ^ 2))) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.1 (sq_nonneg _))))
    calc ENNReal.ofReal (Real.exp (-(t * ‖ξ‖ ^ 2))) * u₀ ξ ≤ 1 * g ξ := mul_le_mul' h0 (hu ξ)
      _ = g ξ := one_mul _
  -- the convolution of `2 g` with itself is at most `4 K g`
  have hconv : ((fun η => 2 * g η) ⋆ₗ[μ] fun η => 2 * g η) ξ ≤ 4 * (ENNReal.ofReal K * g ξ) := by
    have h4 : ((fun η => 2 * g η) ⋆ₗ[μ] fun η => 2 * g η) ξ = 4 * (g ⋆ₗ[μ] g) ξ := by
      simp only [lconvolution_def]
      rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      exact lintegral_congr fun η => by ring
    rw [h4]
    exact mul_le_mul' le_rfl (hg ξ)
  -- on the interval, `√t · 4 K ≤ 1`
  have hx : Real.sqrt t * (4 * K) ≤ 1 := by
    have h5 : t * (16 * K ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).mp ht.2
    have h6 : Real.sqrt t * (4 * K) * (Real.sqrt t * (4 * K)) = t * (16 * K ^ 2) := by
      calc Real.sqrt t * (4 * K) * (Real.sqrt t * (4 * K))
          = Real.sqrt t * Real.sqrt t * (16 * K ^ 2) := by ring
        _ = t * (16 * K ^ 2) := by rw [Real.mul_self_sqrt ht.1]
    have h7 : 0 ≤ Real.sqrt t * (4 * K) := by positivity
    nlinarith
  -- so the Duhamel term of `2 g` is at most `√t · 4 K g ≤ g`
  have h2 : duhamel μ (fun _ ξ => 2 * g ξ) t ξ ≤ g ξ :=
    calc duhamel μ (fun _ ξ => 2 * g ξ) t ξ
        ≤ ∫⁻ s in Icc 0 t, ENNReal.ofReal (Real.exp (-((t - s) * ‖ξ‖ ^ 2)) * ‖ξ‖) *
            (4 * (ENNReal.ofReal K * g ξ)) :=
          lintegral_mono fun s => mul_le_mul' le_rfl hconv
      _ = (∫⁻ s in Icc 0 t, ENNReal.ofReal (Real.exp (-((t - s) * ‖ξ‖ ^ 2)) * ‖ξ‖)) *
            (4 * (ENNReal.ofReal K * g ξ)) :=
          lintegral_mul_const _ (by fun_prop)
      _ ≤ ENNReal.ofReal (Real.sqrt t) * (4 * (ENNReal.ofReal K * g ξ)) :=
          mul_le_mul' (lintegral_kernel_le_sqrt (norm_nonneg ξ) ht.1) le_rfl
      _ = ENNReal.ofReal (Real.sqrt t * (4 * K)) * g ξ := by
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg t),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
          ring
      _ ≤ 1 * g ξ := by
          refine mul_le_mul' ?_ le_rfl
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hx
      _ = g ξ := one_mul _
  calc heatFlow u₀ t ξ + duhamel μ (fun _ ξ => 2 * g ξ) t ξ ≤ g ξ + g ξ := add_le_add h1 h2
    _ = 2 * g ξ := (two_mul _).symm

/-- `majorant C p ξ = C (1 + ‖ξ‖) ^ (-p)`, as a function of `ξ` with values in `[0, ∞]`; `C` and
`p` are real numbers. For `C ≥ 0`, `p ≥ 0` and a translation-invariant measure `μ` for which it
has finite integral, `majorant C p ⋆ majorant C p ≤ K majorant C p` with
`K = majorantConst μ C p` (`lconvolution_majorant_le`). -/
noncomputable def majorant [Norm E] (C p : ℝ) (ξ : E) : ℝ≥0∞ :=
  ENNReal.ofReal (C * (1 + ‖ξ‖) ^ (-p))

/-- The constant `K = 2 ^ (p + 1) ∫ majorant C p dμ + 1` of the inequality
`majorant C p ⋆ majorant C p ≤ K majorant C p`. The integral enters through `ENNReal.toReal`,
so the constant has this meaning when the integral is finite (`lintegral_majorant_lt_top`).
Because of the term `+ 1` the constant is at least `1`, so the time `1 / (16 K²)` of
`leastSolution_le_two_mul_majorant` is at most `1/16`, however small the datum is. -/
noncomputable def majorantConst [Norm E] [MeasurableSpace E] (μ : Measure E) (C p : ℝ) : ℝ :=
  2 ^ (p + 1) * (∫⁻ ξ, majorant C p ξ ∂μ).toReal + 1

/-- The values of `majorant C p` are finite. -/
theorem majorant_lt_top [Norm E] (C p : ℝ) (ξ : E) : majorant C p ξ < ⊤ := by
  unfold majorant
  exact ENNReal.ofReal_lt_top

/-- The constant `majorantConst μ C p` is positive. -/
theorem majorantConst_pos [Norm E] [MeasurableSpace E] (μ : Measure E) (C p : ℝ) :
    0 < majorantConst μ C p := by
  unfold majorantConst
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) ENNReal.toReal_nonneg) one_pos

/-- The function `majorant C p` is measurable when the open sets are. -/
theorem measurable_majorant [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (C p : ℝ) : Measurable (majorant C p : E → ℝ≥0∞) := by
  change Measurable fun ξ : E => ENNReal.ofReal (C * (1 + ‖ξ‖) ^ (-p))
  exact ENNReal.measurable_ofReal.comp
    ((((continuous_norm : Continuous fun ξ : E => ‖ξ‖).measurable.const_add 1).pow_const
      (-p)).const_mul C)

/-- On a finite-dimensional real normed space with a Haar measure, `majorant C p` has finite
integral when `p` is larger than the dimension, for every real `C`.

Why it matters: it is the hypothesis of `lconvolution_majorant_le`, and it gives the finite
mass of the least solution in `leastSolution_lt_top_of_le_majorant`.
Proof idea: `(1 + ‖ξ‖) ^ (-p)` has finite integral for `p` larger than the dimension (Mathlib's
`finite_integral_one_add_norm`), and `majorant C p` is at most `|C|` times it. -/
theorem lintegral_majorant_lt_top [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (C : ℝ) {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) < p) :
    ∫⁻ ξ, majorant C p ξ ∂μ < ⊤ := by
  have h1 : ∀ ξ : E, majorant C p ξ ≤
      ENNReal.ofReal |C| * ENNReal.ofReal ((1 + ‖ξ‖) ^ (-p)) := fun ξ => by
    rw [majorant, ← ENNReal.ofReal_mul (abs_nonneg C)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  calc ∫⁻ ξ, majorant C p ξ ∂μ
      ≤ ∫⁻ ξ, ENNReal.ofReal |C| * ENNReal.ofReal ((1 + ‖ξ‖) ^ (-p)) ∂μ := lintegral_mono h1
    _ = ENNReal.ofReal |C| * ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ (-p)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (finite_integral_one_add_norm hp)

/-- If `0 < x ≤ 2 b` and `p ≥ 0` then `b ^ (-p) ≤ 2 ^ p x ^ (-p)`. -/
private theorem rpow_neg_le_two_rpow_mul_rpow_neg {x b p : ℝ} (hx : 0 < x) (hxb : x ≤ 2 * b)
    (hp : 0 ≤ p) : b ^ (-p) ≤ 2 ^ p * x ^ (-p) := by
  have hb : 0 < b := by linarith
  have h1 : x ^ p ≤ 2 ^ p * b ^ p := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hb.le]
    exact Real.rpow_le_rpow hx.le hxb hp
  rw [Real.rpow_neg hb.le, Real.rpow_neg hx.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hx p), inv_mul_le_iff₀ (Real.rpow_pos_of_pos hb p)]
  exact h1.trans_eq (mul_comm _ _)

/-- If `Z ≤ T X` or `Y ≤ T X`, all the numbers being nonnegative, then
`(C Y) (C Z) ≤ T (C X) (C Y + C Z)`. -/
private theorem mul_mul_le_of_le_or_le {C T X Y Z : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (h : Z ≤ T * X ∨ Y ≤ T * X) :
    C * Y * (C * Z) ≤ T * (C * X) * (C * Y + C * Z) := by
  have hYZ : Y * Z ≤ T * X * (Y + Z) := by
    rcases h with h | h
    · linarith [mul_le_mul_of_nonneg_left h hY, mul_nonneg (mul_nonneg hT hX) hZ]
    · linarith [mul_le_mul_of_nonneg_right h hZ, mul_nonneg (mul_nonneg hT hX) hY]
  linarith [mul_le_mul_of_nonneg_left hYZ (mul_nonneg hC hC)]

/-- The pointwise inequality behind `g ⋆ g ≤ K g` for `g ξ = C (1 + ‖ξ‖) ^ (-p)` with `C ≥ 0`
and `p ≥ 0`: with `ζ = -η + ξ`, `g η * g ζ ≤ 2 ^ p * g ξ * (g η + g ζ)`, because `1 + ‖ξ‖` is at
most twice the larger of `1 + ‖η‖` and `1 + ‖ζ‖`. -/
private theorem mul_rpow_neg_mul_le [SeminormedAddCommGroup E] {C p : ℝ} (hC : 0 ≤ C)
    (hp : 0 ≤ p) (ξ η : E) :
    C * (1 + ‖η‖) ^ (-p) * (C * (1 + ‖-η + ξ‖) ^ (-p)) ≤
      2 ^ p * (C * (1 + ‖ξ‖) ^ (-p)) *
        (C * (1 + ‖η‖) ^ (-p) + C * (1 + ‖-η + ξ‖) ^ (-p)) := by
  have hξ : ‖ξ‖ ≤ ‖η‖ + ‖-η + ξ‖ := by
    calc ‖ξ‖ = ‖η + (-η + ξ)‖ := by rw [add_neg_cancel_left]
      _ ≤ ‖η‖ + ‖-η + ξ‖ := norm_add_le _ _
  have hξ0 : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  have hη0 : 0 ≤ ‖η‖ := norm_nonneg η
  have hζ0 : 0 ≤ ‖-η + ξ‖ := norm_nonneg _
  refine mul_mul_le_of_le_or_le hC (by positivity) (by positivity) (by positivity)
    (by positivity) ?_
  rcases le_total ‖η‖ ‖-η + ξ‖ with h | h
  · exact Or.inl (rpow_neg_le_two_rpow_mul_rpow_neg (by linarith) (by linarith) hp)
  · exact Or.inr (rpow_neg_le_two_rpow_mul_rpow_neg (by linarith) (by linarith) hp)

/-- For `I < ∞` in `[0, ∞]` and real `p`: `2 ^ p (I + I) ≤ 2 ^ (p + 1) I + 1`, with the real
constants embedded by `ENNReal.ofReal`. -/
private theorem ofReal_two_rpow_mul_add_self_le {I : ℝ≥0∞} (hI : I ≠ ⊤) (p : ℝ) :
    ENNReal.ofReal (2 ^ p) * (I + I) ≤ ENNReal.ofReal (2 ^ (p + 1) * I.toReal + 1) := by
  have h1 : ENNReal.ofReal (2 ^ p) * (I + I) = ENNReal.ofReal (2 ^ (p + 1) * I.toReal) := by
    have h2 : (2 : ℝ) ^ (p + 1) * I.toReal = 2 ^ p * (I.toReal + I.toReal) := by
      rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [h2, ENNReal.ofReal_mul (q := I.toReal + I.toReal) (by positivity),
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hI]
  rw [h1]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

/-- **The majorant is stable under convolution.** On a normed group with its Borel sets and a
translation-invariant measure `μ`, for `C ≥ 0` and `p ≥ 0` such that `g = majorant C p` has
finite integral: `g ⋆ g ≤ K g` pointwise, with
`K = majorantConst μ C p = 2 ^ (p + 1) ∫ g dμ + 1`.

Why it matters: it gives the hypothesis `g ⋆ g ≤ K g` of the local bound
`leastSolution_le_two_mul` for an explicit family of functions `g`.
Proof idea: with `ζ = ξ - η`, the number `1 + ‖ξ‖` is at most twice the larger of `1 + ‖η‖` and
`1 + ‖ζ‖`, so `g(η) g(ζ) ≤ 2 ^ p g(ξ) (g(η) + g(ζ))`. Integrate in `η`: both terms on the right
have the integral of `g`, because the measure is invariant under translations and
`g(-x) = g(x)`. -/
theorem lconvolution_majorant_le [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddLeftInvariant] {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hI : ∫⁻ η, majorant C p η ∂μ ≠ ⊤) (ξ : E) :
    (majorant C p ⋆ₗ[μ] majorant C p) ξ ≤
      ENNReal.ofReal (majorantConst μ C p) * majorant C p ξ := by
  have h0 : ∀ ζ : E, 0 ≤ C * (1 + ‖ζ‖) ^ (-p) := fun ζ => by positivity
  have hgm : Measurable (majorant C p : E → ℝ≥0∞) := measurable_majorant C p
  have hsymm : ∀ η : E, majorant C p (-η + ξ) = majorant C p (-ξ + η) := fun η => by
    simp only [majorant]
    rw [← norm_neg (-η + ξ), neg_add_rev, neg_neg]
  have hint : ∫⁻ η, majorant C p (-η + ξ) ∂μ = ∫⁻ η, majorant C p η ∂μ :=
    (lintegral_congr hsymm).trans (lintegral_add_left_eq_self (majorant C p) (-ξ))
  have hpt : ∀ η : E, majorant C p η * majorant C p (-η + ξ) ≤
      ENNReal.ofReal (2 ^ p) * majorant C p ξ * (majorant C p η + majorant C p (-η + ξ)) :=
    fun η => by
      simp only [majorant]
      rw [← ENNReal.ofReal_mul (h0 η), ← ENNReal.ofReal_add (h0 η) (h0 _),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_rpow_neg_mul_le hC hp ξ η)
  have hfin : ENNReal.ofReal (2 ^ p) * majorant C p ξ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (majorant_lt_top C p ξ).ne
  have hK : ENNReal.ofReal (2 ^ p) * (∫⁻ η, majorant C p η ∂μ + ∫⁻ η, majorant C p η ∂μ) ≤
      ENNReal.ofReal (majorantConst μ C p) := ofReal_two_rpow_mul_add_self_le hI p
  calc (majorant C p ⋆ₗ[μ] majorant C p) ξ
      = ∫⁻ η, majorant C p η * majorant C p (-η + ξ) ∂μ := lconvolution_def
    _ ≤ ∫⁻ η, ENNReal.ofReal (2 ^ p) * majorant C p ξ *
          (majorant C p η + majorant C p (-η + ξ)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ p) * majorant C p ξ *
          (∫⁻ η, majorant C p η ∂μ + ∫⁻ η, majorant C p η ∂μ) := by
        rw [lintegral_const_mul' _ _ hfin, lintegral_add_left hgm, hint]
    _ = ENNReal.ofReal (2 ^ p) * (∫⁻ η, majorant C p η ∂μ + ∫⁻ η, majorant C p η ∂μ) *
          majorant C p ξ := mul_right_comm _ _ _
    _ ≤ ENNReal.ofReal (majorantConst μ C p) * majorant C p ξ := mul_le_mul' hK le_rfl

/-- **The local theorem.** On a finite-dimensional real normed space with a Haar measure `μ`,
let the datum `u₀` be at most `g = majorant C p`, that is `u₀(ξ) ≤ C (1 + ‖ξ‖) ^ (-p)`, with
`C ≥ 0` and `p` larger than the dimension. Then the least solution with datum `u₀` is at most
`2 g` at all times `t ∈ [0, 1 / (16 K²)]`, where `K = majorantConst μ C p`, that is
`K = 2 ^ (p + 1) ∫ g dμ + 1`. No measurability of the datum is assumed. Every bounded datum that
vanishes off a bounded set is of this kind (`exists_majorant`). The interval is short when `K`
is large; nothing is proved here about the least solution after the time `1 / (16 K²)`.

Why it matters: it is the local existence statement of this module: an explicit bound for the
least solution of every datum with this decay, on an explicit interval of time.
Proof idea: `leastSolution_le_two_mul` with `g = majorant C p` and `K = majorantConst μ C p`;
its hypothesis is `lconvolution_majorant_le`, with `lintegral_majorant_lt_top`. -/
theorem leastSolution_le_two_mul_majorant [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {u₀ : E → ℝ≥0∞} {C p : ℝ} (hC : 0 ≤ C)
    (hp : (Module.finrank ℝ E : ℝ) < p) (hu : ∀ ξ, u₀ ξ ≤ majorant C p ξ) :
    ∀ t ∈ Icc 0 (1 / (16 * majorantConst μ C p ^ 2)), ∀ ξ,
      leastSolution μ u₀ t ξ ≤ 2 * majorant C p ξ :=
  leastSolution_le_two_mul (majorantConst_pos μ C p) hu
    (lconvolution_majorant_le μ hC ((Nat.cast_nonneg _).trans hp.le)
      (lintegral_majorant_lt_top μ C hp).ne)

/-- **A finite local solution.** Under the hypotheses of `leastSolution_le_two_mul_majorant`
(a Haar measure on a finite-dimensional real normed space, a datum `u₀ ≤ majorant C p` with
`C ≥ 0` and `p` larger than the dimension), the least solution with datum `u₀` has finite values
and finite integral at every time `t ∈ [0, 1 / (16 K²)]`, `K = majorantConst μ C p`.

Why it matters: on this interval the least solution is a function with finite values and
finite mass. So the infinite mass at a later time is the blowup of a solution that was finite.
Proof idea: the bound `2 majorant C p` of `leastSolution_le_two_mul_majorant` has finite values
and, by `lintegral_majorant_lt_top`, finite integral. -/
theorem leastSolution_lt_top_of_le_majorant [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {u₀ : E → ℝ≥0∞} {C p : ℝ} (hC : 0 ≤ C)
    (hp : (Module.finrank ℝ E : ℝ) < p) (hu : ∀ ξ, u₀ ξ ≤ majorant C p ξ) {t : ℝ}
    (ht : t ∈ Icc 0 (1 / (16 * majorantConst μ C p ^ 2))) :
    (∀ ξ, leastSolution μ u₀ t ξ < ⊤) ∧ ∫⁻ ξ, leastSolution μ u₀ t ξ ∂μ < ⊤ := by
  have h := leastSolution_le_two_mul_majorant μ hC hp hu t ht
  refine ⟨fun ξ => lt_of_le_of_lt (h ξ)
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (majorant_lt_top C p ξ)), ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun ξ => h ξ) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (lintegral_majorant_lt_top μ C hp)

/-- A real function `f` that is bounded above by `B` and vanishes outside the closed ball of
radius `R` about `c` is at most `majorant C p`, for every `p ≥ 0` and a constant `C > 0`: one
can take `C = (|B| + 1) (1 + ‖c‖ + |R|) ^ p`. This holds on every seminormed group.

Why it matters: the data of the paper are bounded and vanish off a ball, so the local theorem
`leastSolution_le_two_mul_majorant` covers them.
Proof idea: on the ball `1 + ‖ξ‖ ≤ 1 + ‖c‖ + |R|`, so
`(1 + ‖c‖ + |R|) ^ p (1 + ‖ξ‖) ^ (-p) ≥ 1`; off the ball the function vanishes. -/
theorem exists_majorant [SeminormedAddCommGroup E] {f : E → ℝ} {B : ℝ} (hf : ∀ ξ, f ξ ≤ B)
    {c : E} {R : ℝ} (hsupp : Function.support f ⊆ closedBall c R) {p : ℝ} (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ, ENNReal.ofReal (f ξ) ≤ majorant C p ξ := by
  refine ⟨(|B| + 1) * (1 + ‖c‖ + |R|) ^ p, by positivity,
    fun ξ => ENNReal.ofReal_le_ofReal ?_⟩
  have hξ0 : 0 < 1 + ‖ξ‖ := by positivity
  by_cases hξ : ξ ∈ closedBall c R
  · have h1 : ‖ξ‖ - ‖c‖ ≤ R := (norm_sub_norm_le ξ c).trans (mem_closedBall_iff_norm.1 hξ)
    have h2 : 1 + ‖ξ‖ ≤ 1 + ‖c‖ + |R| := by linarith [le_abs_self R]
    have h3 : (1 + ‖ξ‖) ^ p ≤ (1 + ‖c‖ + |R|) ^ p := Real.rpow_le_rpow hξ0.le h2 hp
    calc f ξ ≤ |B| + 1 := by linarith [hf ξ, le_abs_self B]
      _ = (|B| + 1) * ((1 + ‖ξ‖) ^ p * (1 + ‖ξ‖) ^ (-p)) := by
          rw [← Real.rpow_add hξ0, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ (|B| + 1) * ((1 + ‖c‖ + |R|) ^ p * (1 + ‖ξ‖) ^ (-p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by positivity))
            (by positivity)
      _ = (|B| + 1) * (1 + ‖c‖ + |R|) ^ p * (1 + ‖ξ‖) ^ (-p) := (mul_assoc _ _ _).symm
  · have h0 : f ξ = 0 := by
      by_contra h
      exact hξ (hsupp h)
    rw [h0]
    positivity

/-- **A finite local solution for bounded data that vanish off a bounded set.** On a
finite-dimensional real normed space with a Haar measure `μ`, let `f` be a real function that is
bounded above and vanishes outside a closed ball. Then there is `τ > 0` such that for every
datum `u₀` that is at most the positive part of `f` (`u₀ ξ ≤ ENNReal.ofReal (f ξ)`) and all
times `t ∈ [0, τ]` the least solution with datum `u₀` has finite values and finite integral;
`τ` does not depend on the datum. This is the case `p = n + 1`, `n` the dimension, of
`leastSolution_lt_top_of_le_majorant`, with the constant `C` of `exists_majorant` and
`τ = 1 / (16 K²)`, `K = majorantConst μ C (n + 1)`. No continuity or measurability of the
datum is assumed.

Why it matters: one time `τ > 0` serves all data below a fixed bounded function that vanishes
off a ball; `datum_blowup` uses it for all data between `A W₀` and the even datum.
Proof idea: `exists_majorant` with `p = n + 1`, then `leastSolution_lt_top_of_le_majorant`. -/
theorem exists_leastSolution_lt_top [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → ℝ} {B : ℝ} (hf : ∀ ξ, f ξ ≤ B) {c : E} {R : ℝ}
    (hsupp : Function.support f ⊆ closedBall c R) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ u₀ : E → ℝ≥0∞, (∀ ξ, u₀ ξ ≤ ENNReal.ofReal (f ξ)) → ∀ t ∈ Icc 0 τ,
      (∀ ξ, leastSolution μ u₀ t ξ < ⊤) ∧ ∫⁻ ξ, leastSolution μ u₀ t ξ ∂μ < ⊤ := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Module.finrank ℝ E + 1 := ⟨_, rfl⟩
  have hd : (Module.finrank ℝ E : ℝ) < p := by
    rw [hp]
    exact lt_add_one _
  obtain ⟨C, hC, hfC⟩ := exists_majorant hf hsupp ((Nat.cast_nonneg _).trans hd.le)
  have hK := majorantConst_pos μ C p
  exact ⟨1 / (16 * majorantConst μ C p ^ 2),
    div_pos one_pos (mul_pos (by norm_num) (pow_pos hK 2)), fun u₀ hu t ht =>
    leastSolution_lt_top_of_le_majorant μ hC.le hd (fun ξ => (hu ξ).trans (hfC ξ)) ht⟩

end LocalBound

/-! ### Data with a finite local solution and infinite mass later -/

section Data

variable {E : Type*}

/-- **A finite local solution and infinite mass at the time `(log 2) / (3 ρ²)`, for every datum
of the kind of the paper.** On a finite-dimensional real normed space with a Haar measure `μ`,
let `ρ > 0`, let `c` be a point of norm `3 ρ / 4`, and let `W₀` be a real function that is
bounded above, vanishes outside the closed ball of radius `ρ / 4` about `c` and has integral `1`
(as the lower integral of its positive part). Then for every `A > 2 ^ (13/3) ρ`:
* there is `τ > 0` such that for every datum `u₀` with `A W₀(ξ) ≤ u₀(ξ) ≤ A (W₀(ξ) + W₀(-ξ))`
  the least solution with datum `u₀` satisfies the Fourier-side identity on `[0, T]` for every
  `T`, has finite values and finite integral at all times `t ∈ [0, τ]`, and has infinite
  integral at the time `(log 2) / (3 ρ²)`;
* for every `T ≥ (log 2) / (3 ρ²)`, every datum `u₀ ≥ A W₀` and every super-solution `w` on
  `[0, T]` with datum `u₀`: at the time `(log 2) / (3 ρ²)` the supremum over `k` of `2 ^ (a k)`
  times the mass of `w` in the `k`-th dyadic shell at the scale `ρ` is infinite for every real
  `a`, and `w` has infinite integral.
The bounds on the data are stated with `ENNReal.ofReal`, that is with positive parts where
`W₀` is negative. For `W₀ ≥ 0` the class of the first item contains `u₀ = A W₀` and the even
datum `u₀(ξ) = A (W₀(ξ) + W₀(-ξ))`. On `ℝⁿ` with the Lebesgue measure, `ρ = 1`, `c = (3/4) e₁`
and `W₀` the part of `ŵ` in the ball about `c`, the even datum is the datum `A ŵ` of Theorem 1
of the paper, for every real `w` of that theorem (then `ŵ` is bounded and even, with integral
`1` over each ball). The inverse Fourier transform of an integrable function `û₀ ≥ 0` is
real-valued if and only if `û₀` is even almost everywhere, and for `W₀ ≥ 0` the datum `A W₀` is
not. The clause on the identity holds for every datum (`isMildSolution_leastSolution`); it
is repeated so that the statement can be read alone. The class of super-solutions contains the
constant `∞`; the second item has content for members that are finite
at first, and the least solution of the first item is one. The integrals are
lower integrals. The time `τ` is the one of `leastSolution_le_two_mul_majorant` for a majorant
of the even datum. It is small (see the module docstring), and nothing is proved about the
least solution at the times between `τ` and `(log 2) / (3 ρ²)`.

Why it matters: it joins the two halves. For data of the kind of the paper the least solution
is finite with finite mass on `[0, τ]` and has infinite mass at the time `(log 2) / (3 ρ²)`,
so the infinite mass is not that of the trivial solution `∞`.
Proof idea: the even datum is bounded and vanishes off the ball of radius `ρ` about the origin,
so `exists_leastSolution_lt_top` gives `τ`. The ball about `c` is a convex subset of the shell
in which every datum `≥ A W₀` has mass at least `A > 2 ^ (13/3) ρ`. So the blowup theorems of
`NavierStokes.Relax.CheapNS` apply to the least solution, which satisfies the identity, and to
every super-solution. -/
theorem datum_blowup [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : ℝ}
    (hρ : 0 < ρ) {c : E} (hc : ‖c‖ = 3 / 4 * ρ) {W₀ : E → ℝ} {B : ℝ} (hB : ∀ ξ, W₀ ξ ≤ B)
    (hsupp : Function.support W₀ ⊆ closedBall c (ρ / 4))
    (hint : ∫⁻ ξ, ENNReal.ofReal (W₀ ξ) ∂μ = 1) {A : ℝ}
    (hA : (2 : ℝ) ^ (13 / 3 : ℝ) * ρ < A) :
    (∃ τ : ℝ, 0 < τ ∧ ∀ u₀ : E → ℝ≥0∞, (∀ ξ, ENNReal.ofReal (A * W₀ ξ) ≤ u₀ ξ) →
        (∀ ξ, u₀ ξ ≤ ENNReal.ofReal (A * (W₀ ξ + W₀ (-ξ)))) →
        (∀ T, IsMildSolution μ T u₀ (leastSolution μ u₀)) ∧
        (∀ t ∈ Icc 0 τ,
          (∀ ξ, leastSolution μ u₀ t ξ < ⊤) ∧ ∫⁻ ξ, leastSolution μ u₀ t ξ ∂μ < ⊤) ∧
        ∫⁻ ξ, leastSolution μ u₀ (Real.log 2 / (3 * ρ ^ 2)) ξ ∂μ = ⊤) ∧
      ∀ (T : ℝ) (u₀ : E → ℝ≥0∞) (w : ℝ → E → ℝ≥0∞), Real.log 2 / (3 * ρ ^ 2) ≤ T →
        (∀ ξ, ENNReal.ofReal (A * W₀ ξ) ≤ u₀ ξ) → IsSuperSolution μ T u₀ w →
        (∀ a : ℝ, ⨆ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (a * k)) *
          ∫⁻ ξ in shell E (ρ * 2 ^ k), w (Real.log 2 / (3 * ρ ^ 2)) ξ ∂μ = ⊤) ∧
        ∫⁻ ξ, w (Real.log 2 / (3 * ρ ^ 2)) ξ ∂μ = ⊤ := by
  have hA0 : 0 < A := lt_trans (by positivity) hA
  -- the ball about `c` is a convex subset of the shell
  have hS := convex_closedBall c (ρ / 4)
  have hSρ : closedBall c (ρ / 4) ⊆ shell E ρ := closedBall_subset_shell hc
  have hρle : ∀ ξ, W₀ ξ ≠ 0 → ‖ξ‖ ≤ ρ := fun ξ h => (mem_shell.mp (hSρ (hsupp h))).2
  -- every datum `≥ A W₀` has mass more than `2 ^ (13/3) ρ` in the ball
  have hmass : ∀ u₀ : E → ℝ≥0∞, (∀ ξ, ENNReal.ofReal (A * W₀ ξ) ≤ u₀ ξ) →
      ENNReal.ofReal ((2 : ℝ) ^ (13 / 3 : ℝ) * ρ) < ∫⁻ ξ in closedBall c (ρ / 4), u₀ ξ ∂μ :=
    fun u₀ hu => lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hA0).mpr hA)
      (ofReal_le_setLIntegral hA0.le hsupp hint hu)
  -- the even datum is bounded and vanishes off the ball of radius `ρ` about the origin
  have hfb : ∀ ξ, A * (W₀ ξ + W₀ (-ξ)) ≤ A * (B + B) := fun ξ =>
    mul_le_mul_of_nonneg_left (add_le_add (hB ξ) (hB (-ξ))) hA0.le
  have hfs : Function.support (fun ξ => A * (W₀ ξ + W₀ (-ξ))) ⊆ closedBall (0 : E) ρ := by
    intro ξ hξ
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    have h1 : W₀ ξ = 0 := by
      by_contra h
      exact hlt (hρle ξ h)
    have h2 : W₀ (-ξ) = 0 := by
      by_contra h
      exact hlt ((norm_neg ξ).symm.trans_le (hρle (-ξ) h))
    apply hξ
    change A * (W₀ ξ + W₀ (-ξ)) = 0
    rw [h1, h2, add_zero, mul_zero]
  -- so the least solution of every datum below it is finite, with finite mass, on `[0, τ]`
  obtain ⟨τ, hτ, hfin⟩ := exists_leastSolution_lt_top μ hfb hfs
  -- the blowup theorems, for the least solution and for every super-solution
  refine ⟨⟨τ, hτ, fun u₀ hu hu' =>
    ⟨fun T => isMildSolution_leastSolution μ T u₀, hfin u₀ hu', ?_⟩⟩,
    fun T u₀ w hT hu hw => ?_⟩
  · exact (isMildSolution_leastSolution μ (Real.log 2 / (3 * ρ ^ 2))
      u₀).isSuperSolution.lintegral_eq_top_of_rpow_le hρ hS hSρ measurableSet_closedBall le_rfl
      (hmass u₀ hu).le
  · exact ⟨fun a => hw.iSup_shell_eq_top_of_rpow_lt hρ hS hSρ measurableSet_closedBall hT
        (hmass u₀ hu) a,
      hw.lintegral_eq_top_of_rpow_le hρ hS hSρ measurableSet_closedBall hT (hmass u₀ hu).le⟩

/-- **Smooth data for `datum_blowup`.** On a finite-dimensional real normed space with a Haar
measure `μ`, for every `ρ > 0` and every point `c` of norm `3 ρ / 4` (there is one when the
space is not zero) there is a smooth function `W₀ ≥ 0` with integral `1` that vanishes outside
the closed ball of radius `ρ / 4` about `c`, such that the two items of `datum_blowup` hold for
every `A > 2 ^ (13/3) ρ`: a time `τ > 0` up to which the least solution is finite with finite
integral, for every datum between `A W₀` and the even datum `A (W₀(ξ) + W₀(-ξ))`, together
with the identity and the infinite integral at the time `(log 2) / (3 ρ²)`; and the infinite
supremum of the weighted shell masses and the infinite integral of every super-solution with a
datum `≥ A W₀`. The function `W₀` is a normalized bump function and does not depend on `A`.
This shows that the hypotheses of `datum_blowup` are satisfied by a smooth function; the
remarks made there apply.

Why it matters: the statement `datum_blowup` is not empty, and its data can be taken smooth,
as the data of the paper are.
Proof idea: the normalized bump function of `exists_smooth_datum` is continuous and vanishes
off a compact ball, so it is bounded; apply `datum_blowup`. -/
theorem exists_datum_blowup [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : ℝ}
    (hρ : 0 < ρ) {c : E} (hc : ‖c‖ = 3 / 4 * ρ) :
    ∃ W₀ : E → ℝ, ContDiff ℝ ∞ W₀ ∧ (∀ ξ, 0 ≤ W₀ ξ) ∧
      Function.support W₀ ⊆ closedBall c (ρ / 4) ∧ ∫⁻ ξ, ENNReal.ofReal (W₀ ξ) ∂μ = 1 ∧
      ∀ A : ℝ, (2 : ℝ) ^ (13 / 3 : ℝ) * ρ < A →
        (∃ τ : ℝ, 0 < τ ∧ ∀ u₀ : E → ℝ≥0∞, (∀ ξ, ENNReal.ofReal (A * W₀ ξ) ≤ u₀ ξ) →
          (∀ ξ, u₀ ξ ≤ ENNReal.ofReal (A * (W₀ ξ + W₀ (-ξ)))) →
          (∀ T, IsMildSolution μ T u₀ (leastSolution μ u₀)) ∧
          (∀ t ∈ Icc 0 τ,
            (∀ ξ, leastSolution μ u₀ t ξ < ⊤) ∧ ∫⁻ ξ, leastSolution μ u₀ t ξ ∂μ < ⊤) ∧
          ∫⁻ ξ, leastSolution μ u₀ (Real.log 2 / (3 * ρ ^ 2)) ξ ∂μ = ⊤) ∧
        ∀ (T : ℝ) (u₀ : E → ℝ≥0∞) (w : ℝ → E → ℝ≥0∞), Real.log 2 / (3 * ρ ^ 2) ≤ T →
          (∀ ξ, ENNReal.ofReal (A * W₀ ξ) ≤ u₀ ξ) → IsSuperSolution μ T u₀ w →
          (∀ a : ℝ, ⨆ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (a * k)) *
            ∫⁻ ξ in shell E (ρ * 2 ^ k), w (Real.log 2 / (3 * ρ ^ 2)) ξ ∂μ = ⊤) ∧
          ∫⁻ ξ, w (Real.log 2 / (3 * ρ ^ 2)) ξ ∂μ = ⊤ := by
  obtain ⟨W₀, hsm, hnn, hsupp, hint⟩ := exists_smooth_datum μ c hρ
  obtain ⟨C, hC⟩ := (isCompact_closedBall c (ρ / 4)).exists_bound_of_continuousOn
    hsm.continuous.continuousOn
  have hWC : ∀ ξ, W₀ ξ ≤ |C| := fun ξ => by
    by_cases hξ : ξ ∈ closedBall c (ρ / 4)
    · exact ((Real.le_norm_self _).trans (hC ξ hξ)).trans (le_abs_self C)
    · have h0 : W₀ ξ = 0 := by
        by_contra h
        exact hξ (hsupp h)
      rw [h0]
      exact abs_nonneg C
  exact ⟨W₀, hsm, hnn, hsupp, hint, fun A hA => datum_blowup μ hρ hc hWC hsupp hint hA⟩

/-- **Cheap Navier-Stokes equation (Montgomery-Smith), Fourier side, even datum on `ℝⁿ`: a finite
local solution, then infinite mass at the time `(log 2) / 3`.** For every `n ≥ 1` there is a
smooth function `W₀ ≥ 0` on `EuclideanSpace ℝ (Fin n)` with integral `1` that vanishes outside
the closed ball of radius `1/4` about `(3/4) e₁`, such that for every `A > 2 ^ (13/3)` the datum
`u₀(ξ) = A (W₀(ξ) + W₀(-ξ))` has the following properties, with the Lebesgue measure:
* `u₀` is even;
* the least solution with datum `u₀` satisfies the Fourier-side identity on `[0, T]` for every
  `T`, has finite values and finite integral at all times of an interval `[0, τ]`, `τ > 0`, and
  has infinite integral at the time `(log 2) / 3`;
* for every `T ≥ (log 2) / 3`, every datum `v₀ ≥ u₀` and every super-solution `w` on `[0, T]`
  with datum `v₀`: at the time `(log 2) / 3` the supremum over `k` of `2 ^ (a k)` times the mass
  of `w` in the shell `2 ^ k / 2 ≤ ‖ξ‖ ≤ 2 ^ k` is infinite for every real `a`, and `w` has
  infinite integral.
This is `exists_datum_blowup` with `ρ = 1` and `c = (3/4) e₁`, the normalization of the paper,
for a datum of the kind of Theorem 1 of the paper: the function `W₀(ξ) + W₀(-ξ)` is smooth,
nonnegative and even and vanishes outside the two closed balls of radius `1/4` about
`± (3/4) e₁`, and its integral is `2` (this last fact is not a clause of the statement). The
statement for every datum of the paper is `datum_blowup`. That such a function is the Fourier
transform of a real Schwartz function is not formalized. The remarks of `datum_blowup` on the
clause on the identity, on the constant `∞` and on the interval `[0, τ]` apply: for `n = 1` the
proof gives `τ < 3 · 10⁻⁹`, against `(log 2) / 3 ≈ 0.231`, and nothing is proved in between.

Why it matters: of the statements of the library this is the nearest to Theorem 1 of the
paper: on `ℝⁿ`, in the normalization of the paper, for an even datum with an amplitude `A`
above the threshold `2 ^ (13/3)` and for a solution that is finite at first. It is a statement
about the equation in Fourier variables; the theorem of the paper in physical space is not
formalized.
Proof idea: `exists_datum_blowup` with `ρ = 1`, `c = (3/4) e₁` and the Lebesgue measure. The
even datum lies between `A W₀` and itself, so both items of that theorem apply to it. -/
@[answers unforced : construction]
theorem exists_datum_blowup_euclidean (n : ℕ) [NeZero n] :
    ∃ W₀ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ W₀ ∧ (∀ ξ, 0 ≤ W₀ ξ) ∧
      Function.support W₀ ⊆
        closedBall (EuclideanSpace.single (0 : Fin n) (3 / 4 : ℝ)) (1 / 4) ∧
      ∫⁻ ξ, ENNReal.ofReal (W₀ ξ) = 1 ∧
      ∀ (A : ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞), (2 : ℝ) ^ (13 / 3 : ℝ) < A →
        (∀ ξ, u₀ ξ = ENNReal.ofReal (A * (W₀ ξ + W₀ (-ξ)))) →
        (∀ ξ, u₀ (-ξ) = u₀ ξ) ∧
        (∀ T, IsMildSolution volume T u₀ (leastSolution volume u₀)) ∧
        (∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Icc 0 τ,
          (∀ ξ, leastSolution volume u₀ t ξ < ⊤) ∧ ∫⁻ ξ, leastSolution volume u₀ t ξ < ⊤) ∧
        ∫⁻ ξ, leastSolution volume u₀ (Real.log 2 / 3) ξ = ⊤ ∧
        ∀ (T : ℝ) (v₀ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
          (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞), Real.log 2 / 3 ≤ T →
          (∀ ξ, u₀ ξ ≤ v₀ ξ) → IsSuperSolution volume T v₀ w →
          (∀ a : ℝ, ⨆ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (a * k)) *
            ∫⁻ ξ in shell (EuclideanSpace ℝ (Fin n)) (2 ^ k), w (Real.log 2 / 3) ξ = ⊤) ∧
          ∫⁻ ξ, w (Real.log 2 / 3) ξ = ⊤ := by
  obtain ⟨W₀, h1, h2, h3, h4, h5⟩ :=
    exists_datum_blowup (volume : Measure (EuclideanSpace ℝ (Fin n))) one_pos
      (c := EuclideanSpace.single (0 : Fin n) (3 / 4 : ℝ))
      (by rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num), mul_one])
  refine ⟨W₀, h1, h2, h3, h4, fun A u₀ hA hu₀ => ?_⟩
  have hA0 : 0 < A := lt_trans (by positivity) hA
  obtain ⟨⟨τ, hτ, h6⟩, h7⟩ := h5 A (by rwa [mul_one])
  have hle : ∀ ξ, ENNReal.ofReal (A * W₀ ξ) ≤ u₀ ξ := fun ξ => by
    rw [hu₀ ξ]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (h2 (-ξ))) hA0.le)
  obtain ⟨h8, h9, h10⟩ := h6 u₀ hle fun ξ => (hu₀ ξ).le
  refine ⟨fun ξ => ?_, h8, ⟨τ, hτ, h9⟩, ?_, fun T v₀ w hT hv hw => ?_⟩
  · rw [hu₀ ξ, hu₀ (-ξ), neg_neg, add_comm (W₀ (-ξ))]
  · simpa only [one_pow, mul_one] using h10
  · have h := h7 T v₀ w (by rwa [one_pow, mul_one]) (fun ξ => (hle ξ).trans (hv ξ)) hw
    simpa only [one_mul, one_pow, mul_one] using h

end Data

end NavierStokes.CheapNS
