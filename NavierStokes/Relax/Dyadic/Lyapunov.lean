/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Relax.Dyadic.Basic
import PDE.Solution.Singularity.FiniteTime.Comparison.QuadraticGrowth
import Questions.NavierStokes

/-!
# The dyadic model: the Lyapunov function of Cheskidov

## Motivation

Question `unforced` (from Hou's second question; thought experiment `relax`): why can a solution
of the dyadic model with large nonnegative data not keep its bounds for a long time when the
dissipation is weak? This module proves the inequality for the Lyapunov function of
A. Cheskidov that answers it, and the breakdown that follows, in a form with ratios in place of
exponents. The breakdown theorem `NavierStokes.Dyadic.IsSolution.lt_lifespanBound` of
`NavierStokes.Relax.Dyadic.Breakdown` follows from the case `θ = lam ^ (2 α)`, `w = lam ^ (2 γ)`.

## The idea

For nonnegative shells the nonlinear terms move energy from each shell to the next one. An
energy with weights that grow along the shells therefore grows, and, as long as the
dissipation is weaker than this transport, it grows at least like its own power `3 / 2`, up to
a constant loss. A function with `y' ≥ k y √y - K` that starts above the level at which the
right side is positive cannot exist for a long time.

For the dyadic model of `NavierStokes.Relax.Dyadic.Basic`, with dissipation coefficients
`ν θ ^ j` (`θ = lam ^ (2 α)` in the model) and a weight ratio `w` (`w = lam ^ (2 γ)` in
`NavierStokes.Relax.Dyadic.Breakdown`), this file treats the function

`H = lyap lam w a N = ∑ j < N, w ^ j (a_j² + c a_j a_{j+1})`, `c = cross lam w`,

of A. Cheskidov. The proof follows his, with Young's inequality on each shell in place of his
Lemma 5.1 and finite partial sums in place of his series.

On each shell the derivative of `w ^ j (a_j² + c a_j a_{j+1})` along the equations is at least
`(c lam / 8) g_j - K_j + Φ_j - Φ_{j+1}`, with the cubic term `g_j = (lam w) ^ j a_j³`, a flux
`Φ_j ≥ 0`, and the remainders `K_j` of Young's inequality for the dissipation, which form a
geometric sequence of ratio `θ³ w / lam²`. The fluxes telescope. Young's inequality on each
shell also bounds `H` by the cubic terms; here `w < lam²` is used. Together they give the
inequality between finite sums

`k H √H - K - edge lam w * (g_{N-1} + g_N + g_{N+1}) ≤ lyapDeriv lam w θ ν a N t`

at every time at which the shells are nonnegative (`lyapunov_ineq`), where the right-hand side
is the derivative of `H` along the vector field of the model without force. Along a solution
with a force `f` the derivative of `H` has the additional term
`∑ j < N, w ^ j (2 a_j f_j + c (f_j a_{j+1} + a_j f_{j+1}))`, which is nonnegative for nonnegative
shells and a nonnegative force. If the time integrals over `[0, T]` of the `g_j`
tend to zero as `j → ∞`, the inequality is integrated in time: for a suitable `s₁² < H₀` and a
large `N`, `H (t) ≥ W (t) = s₁² + ∫ τ in 0..t, (k H √H - K)` on `[0, T]`, and `W` satisfies
`W' ≥ k W √W - K` with `2 K < k W (0) √(W (0))`. The comparison lemma
`lt_of_three_halves_growth` then gives `T < 2 / (k₁ √(W (0)))` with
`k₁ = k - K / (W (0) √(W (0)))`, and `s₁` is chosen so that this is at most `4 / (k √H₀)`.

## Main results

All names are in the namespace `NavierStokes.Dyadic`. The statements hold for every family of
functions with the stated properties and for all parameters in the stated ranges.

* **definition** `young A B`: the constant `4 A³ / (27 B²)` of Young's inequality
  `A x² ≤ B x³ + young A B`, which holds for `A ≥ 0`, `x ≥ 0` and `B > 0`.
* **definition** `cross lam w`, `rate lam w`, `loss lam w θ ν`, `bound lam w θ ν`,
  `horizon lam w H₀`: the constants `c`, `k`, `K`, the threshold `M = (2 K / k)^(1/3)` and the
  time `4 / (k √H₀)` as functions of the shell ratio `lam`, the weight ratio `w`, the
  dissipation ratio `θ` and the viscosity `ν`. They have this meaning in the admissible range
  `lam > 1`, `1 < w < lam²`, `θ ≥ 0`, `ν ≥ 0`, `ν = 0` or `θ³ w < lam²`, and for `H₀ > 0`;
  outside it they are total functions without it.
* **definition** `field lam θ ν a j t`: the right-hand side of the model without force, with
  dissipation coefficients `ν θ ^ j`.
* **definition** `cubic lam w a j t`, `lyap lam w a N t`, `lyapDeriv lam w θ ν a N t`,
  `edge lam w`: the cubic terms `g_j`, the Lyapunov function `H`, its derivative along the
  vector field without force, and the constant of the boundary terms.
* **general lemma** `mul_sq_le`, `mul_mul_le`: Cheskidov's inequalities (5.3) and (5.4).
  `sq_le_cube_add`: Young's inequality with exponents `3 / 2` and `3`.
* **general lemma** `monotoneOn_of_three_halves_growth`, `lt_of_three_halves_growth`: for `k > 0`
  and `K ≥ 0`, a function `y` continuous on `[0, T]` with `y' ≥ k y √y - K` on `(0, T)` and
  `2 K < k y (0) √(y (0))` is nondecreasing on `[0, T]`, and `T < 2 / (k₁ √(y 0))` with
  `k₁ = k - K / (y (0) √(y (0))) > k / 2`.
* **general lemma** `lyapunov_ineq`: the inequality between finite sums displayed above, for
  `lam > 1`, `1 < w < lam²`, `θ ≥ 0`, `ν ≥ 0`, and `ν = 0` or `θ³ w < lam²`, at a time at which all
  shells of a family are nonnegative. No equation is used.
* **all** `NavierStokes.Dyadic.lt_horizon_of_integral`: for the same parameters and a force
  with `g_j (t) ≥ 0` on `(0, T)`, a family of functions that are continuous on `[0, T]`,
  satisfy the equations `a_j' = field lam θ ν a j + g_j` on `(0, T)`, are nonnegative on
  `[0, T]` and have cubic terms that tend to zero in the mean in time as `j → ∞`, with
  `H₀ = ∑ j < N₀, w ^ j a_j (0)² > M²`, has `T < horizon lam w H₀`. The force only increases
  the derivative of `H`. This is a statement about every such family; no family is
  constructed in this file.

## Relations

* Used here: `below`, `geom_sum_le`, `mul_sqrt_le_mul_sqrt` and `hasDerivAt_sq` of
  `NavierStokes.Relax.Dyadic.Basic`, and the comparison for quadratic growth
  `PDE.Solution.Singularity.FiniteTime.QuadraticGrowth.right_endpoint_lt_riccati_horizon`, which
  `lt_of_three_halves_growth` applies to `√y`.
* Inside the module: `lt_horizon_of_integral` integrates `lyapunov_ineq` in time and applies
  `lt_of_three_halves_growth`, which uses `monotoneOn_of_three_halves_growth`. `lyapunov_ineq`
  uses `mul_sq_le`, `mul_mul_le` and `sq_le_cube_add` on each shell.
* Used later: `IsSolution.lt_lifespanBound_of_integral` of
  `NavierStokes.Relax.Dyadic.Breakdown` is `lt_horizon_of_integral` for `θ = lam ^ (2 α)` and
  `w = lam ^ (2 γ)`, and `threshold` and `lifespanBound` there are `bound` and `horizon` for
  these ratios. The other breakdown theorems of that module, among them
  `NavierStokes.Dyadic.IsSolution.lt_lifespanBound`, are corollaries of it.
* The theorem and the Lyapunov function are Cheskidov's (Theorem 5.3 and the inequalities
  (5.2) to (5.7) of his paper). The differences are named under "The idea" and "What stays
  open".

## What stays open

The existence of a family that satisfies the hypotheses of `lt_horizon_of_integral` with
`T > 0` is not proved in this file (`NavierStokes.Relax.Dyadic.Breakdown` has one with a force,
`exists_forced_above_threshold`, and none without force). Sharpness of the constants is not
claimed: the cross constant `2 (w - 1) / (w + 2 + lam / 2)` is
smaller than Cheskidov's `c₂ = 2 (w - 1) / (1 / w + 2 + lam / 2)`; the threshold and the time
were not compared with his.

## References

* A. Cheskidov, *Blow-up in finite time for the dyadic model of the Navier-Stokes equations*,
  Trans. Amer. Math. Soc. 360 (2008), 5101-5120, arXiv:math/0601074. Lemma 5.1, the
  inequalities (5.2) to (5.7) and Theorem 5.3. Numbering of arXiv:math/0601074v2; the journal
  version was not consulted.
-/

namespace NavierStokes.Dyadic

open Set

/-! ### Elementary inequalities -/

/-- Cheskidov's inequality (5.3): `x y² ≤ y³ / 2 + 2 x² y` for `y ≥ 0` and every real `x`.

Why it matters: it bounds one of the two cross terms in the derivative of the Lyapunov function
by a cubic term and a term of the flux.
Proof idea: `y (y - x)² ≥ 0` and `x² y ≥ 0`. -/
theorem mul_sq_le {x y : ℝ} (hy : 0 ≤ y) : x * y ^ 2 ≤ y ^ 3 / 2 + 2 * x ^ 2 * y := by
  linarith [mul_nonneg hy (sq_nonneg (y - x)), mul_nonneg hy (sq_nonneg x)]

/-- Cheskidov's inequality (5.4): `x y z ≤ x² y / 2 + z³ / 4 + y² z` for `y, z ≥ 0` and every
real `x`.

Why it matters: it bounds the other cross term in the derivative of the Lyapunov function.
Proof idea: `y (x - z)² ≥ 0`, and `mul_sq_le` for the term `y z²`. -/
theorem mul_mul_le {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ x ^ 2 * y / 2 + z ^ 3 / 4 + y ^ 2 * z := by
  linarith [mul_nonneg hy (sq_nonneg (x - z)), mul_sq_le (x := y) hz]

/-- Young's inequality with exponents `3 / 2` and `3`, in polynomial form: for `x ≥ 0`, `A ≥ 0`
and `B > 0`, `A x² ≤ B x³ + K` as soon as `4 A³ ≤ 27 B² K`.

Why it matters: it bounds the dissipation of a shell, which is quadratic, by the cubic term of
the shell and a constant. The degree of the dissipation enters through the sum of these
constants over the shells.
Proof idea: `(3 B x + A) (3 B x - 2 A)² ≥ 0`. -/
theorem sq_le_cube_add {A B K x : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hx : 0 ≤ x)
    (hK : 4 * A ^ 3 ≤ 27 * B ^ 2 * K) : A * x ^ 2 ≤ B * x ^ 3 + K := by
  have h1 : 0 ≤ (3 * B * x + A) * (3 * B * x - 2 * A) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have h2 : 0 < 27 * B ^ 2 := by positivity
  by_contra h
  have h3 := mul_lt_mul_of_pos_left (not_le.mp h) h2
  linarith

/-- The constant `K` in Young's inequality `A x² ≤ B x³ + K` for `x ≥ 0`, `A ≥ 0`, `B > 0`:
`young A B = 4 A³ / (27 B²)`. -/
noncomputable def young (A B : ℝ) : ℝ := 4 * A ^ 3 / (27 * B ^ 2)

/-- `young A B ≥ 0` for `A ≥ 0`. -/
private theorem young_nonneg {A : ℝ} (hA : 0 ≤ A) (B : ℝ) : 0 ≤ young A B := by
  unfold young
  positivity

/-- `young 0 B = 0`. -/
private theorem young_zero (B : ℝ) : young 0 B = 0 := by
  rw [young, zero_pow three_ne_zero, mul_zero, zero_div]

/-- Young's inequality on one shell. Let `A ≥ 0`, `B, L, W > 0` and `Θ ≥ 0`. If
`Q L² = Θ³ W`, then for `x ≥ 0`
`A (Θ W x²) ≤ B (L W x³) + young A B * Q`. With `L = lam ^ j`, `W = w ^ j`, `Θ = θ ^ j` and
`Q = (θ³ w / lam²) ^ j` this bounds the dissipation of shell `j` by its cubic term and a
geometric remainder. -/
private theorem shell_young {A B L W Θ Q x : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hL : 0 < L) (hW : 0 < W)
    (hΘ : 0 ≤ Θ) (hQ : Q * L ^ 2 = Θ ^ 3 * W) (hx : 0 ≤ x) :
    A * (Θ * W * x ^ 2) ≤ B * (L * W * x ^ 3) + young A B * Q := by
  have hy : 27 * B ^ 2 * young A B = 4 * A ^ 3 := by
    rw [young]
    exact mul_div_cancel₀ _ (by positivity)
  have hK : 4 * (A * (Θ * W)) ^ 3 = 27 * (B * (L * W)) ^ 2 * (young A B * Q) := by
    calc 4 * (A * (Θ * W)) ^ 3 = 4 * A ^ 3 * (Θ ^ 3 * W) * W ^ 2 := by ring
      _ = 27 * B ^ 2 * young A B * (Q * L ^ 2) * W ^ 2 := by rw [hy, hQ]
      _ = 27 * (B * (L * W)) ^ 2 * (young A B * Q) := by ring
  have h := sq_le_cube_add (mul_nonneg hA (mul_nonneg hΘ hW.le)) (mul_pos hB (mul_pos hL hW)) hx
    hK.le
  linarith

/-! ### Algebra on one shell of the Lyapunov function -/

/-- The lower bound for the time derivative of one shell `w ^ j (a_j² + c a_j a_{j+1})` of the
Lyapunov function, as an inequality between real numbers. Here `L = lam ^ j`, `W = w ^ j`,
`Θ = θ ^ j`, and `x₀, x₁, x₂, x₃` are the values of the shells `j - 1, j, j + 1, j + 2`, the last
three nonnegative. The right-hand side is the derivative computed from the equations. The
left-hand side is `(c lam / 8) g_j - (Ka + Kb) + Φ_j - Φ_{j+1}` with `g_j = (lam w) ^ j a_j³` and
the flux `Φ_j = 2 e_j + c e_{j+1} + (3 c / 4 + c lam / 16) g_j + (c / 4) g_{j+1}`,
`e_j = (lam w) ^ j a_{j-1}² a_j`. The hypotheses `hKa`, `hKb` are Young's inequality for the
two dissipation terms, and `hcw` is the choice of the cross constant `c`. -/
private theorem shell_bound {lam w θ ν c L W Θ x₀ x₁ x₂ x₃ Ka Kb : ℝ} (hlam : 1 ≤ lam) (hw : 1 ≤ w)
    (hθ : 0 ≤ θ) (hν : 0 ≤ ν) (hc : 0 ≤ c) (hcw : c * (w + 2 + lam / 2) = 2 * (w - 1))
    (hL : 0 ≤ L) (hW : 0 ≤ W) (hΘ : 0 ≤ Θ) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃)
    (hKa : ν * (2 + c * (1 + θ) / 2) * (Θ * W * x₁ ^ 2) ≤ c * lam / 16 * (L * W * x₁ ^ 3) + Ka)
    (hKb : ν * (c * (1 + θ) / 2) * (Θ * W * x₂ ^ 2) ≤
      c * lam / 16 * (lam * w) * (L * W * x₂ ^ 3) + Kb) :
    c * lam / 8 * (L * W * x₁ ^ 3) - (Ka + Kb) +
        (2 * (L * W * (x₀ ^ 2 * x₁)) + c * (lam * w * (L * W) * (x₁ ^ 2 * x₂)) +
          (3 * c / 4 + c * lam / 16) * (L * W * x₁ ^ 3) +
          c / 4 * (lam * w * (L * W) * x₂ ^ 3)) -
        (2 * (lam * w * (L * W) * (x₁ ^ 2 * x₂)) +
          c * ((lam * w) ^ 2 * (L * W) * (x₂ ^ 2 * x₃)) +
          (3 * c / 4 + c * lam / 16) * (lam * w * (L * W) * x₂ ^ 3) +
          c / 4 * ((lam * w) ^ 2 * (L * W) * x₃ ^ 3)) ≤
      W * (2 * x₁ * (-(ν * Θ) * x₁ + L * x₀ ^ 2 - lam * L * x₁ * x₂) +
        c * ((-(ν * Θ) * x₁ + L * x₀ ^ 2 - lam * L * x₁ * x₂) * x₂ +
          x₁ * (-(ν * (θ * Θ)) * x₂ + lam * L * x₁ ^ 2 - lam * (lam * L) * x₂ * x₃))) := by
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam
  have hw1 : 0 ≤ w ^ 2 - 1 := by nlinarith
  have s0 : 0 ≤ c * W * L * (x₀ ^ 2 * x₂) := by positivity
  have s1 : 0 ≤ c * W * (lam * L) * (x₂ ^ 3 / 2 + 2 * x₁ ^ 2 * x₂ - x₁ * x₂ ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (mul_sq_le h₂))
  have s2 : 0 ≤ c * W * (lam * (lam * L)) *
      (x₁ ^ 2 * x₂ / 2 + x₃ ^ 3 / 4 + x₂ ^ 2 * x₃ - x₁ * x₂ * x₃) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (mul_mul_le h₂ h₃))
  have s3 : 0 ≤ c * ν * (1 + θ) * (Θ * W) * (x₁ - x₂) ^ 2 := by positivity
  have s4 : 0 ≤ 3 * c / 4 * (lam - 1) * (L * W * x₁ ^ 3) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hlam)) (by positivity)
  have s5 : 0 ≤ c * lam ^ 2 * (w ^ 2 - 1) * (L * W * (x₂ ^ 2 * x₃)) :=
    mul_nonneg (mul_nonneg (by positivity) hw1) (by positivity)
  have s6 : 0 ≤ c * lam / 2 * (w - 1) * (L * W * x₂ ^ 3) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hw)) (by positivity)
  have s7 : 0 ≤ c * lam ^ 2 / 4 * (w ^ 2 - 1) * (L * W * x₃ ^ 3) :=
    mul_nonneg (mul_nonneg (by positivity) hw1) (by positivity)
  have s8 : c * (w + 2 + lam / 2) * (lam * (L * W) * (x₁ ^ 2 * x₂)) =
      2 * (w - 1) * (lam * (L * W) * (x₁ ^ 2 * x₂)) := by rw [hcw]
  linarith

/-- The upper bound for one shell `w ^ j (a_j² + c a_j a_{j+1})` of the Lyapunov function by the
cubic terms, as an inequality between real numbers: for every `m ≥ 0`,
`3 m W (x₁² + c x₁ x₂) ≤ (2 + 2 c) g_j - c (g_j - g_{j+1}) + m³ (1 + c) P`. Here `L = lam ^ j`,
`W = w ^ j`, `P = p ^ j` with `p = w / lam²`, and `g_j = L W x₁³`, `g_{j+1} = lam w L W x₂³`.
This is Young's inequality `3 m x² ≤ 2 x³ + m³` on the shells `j` and `j + 1`. -/
private theorem shell_upper {lam w c p m L W P x₁ x₂ : ℝ} (hlam : 0 < lam) (hw : 1 ≤ w) (hc : 0 ≤ c)
    (hm : 0 ≤ m) (hL : 0 < L) (hW : 0 < W) (hP : P * L ^ 2 = W) (hP0 : 0 ≤ P)
    (hp : p * lam ^ 2 = w) (hp1 : p ≤ 1) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) :
    3 * m * (W * (x₁ ^ 2 + c * (x₁ * x₂))) ≤
      (2 + 2 * c) * (L * W * x₁ ^ 3) - c * (L * W * x₁ ^ 3 - lam * w * (L * W) * x₂ ^ 3) +
        m ^ 3 * ((1 + c) * P) := by
  have hw0 : 0 < w := one_pos.trans_le hw
  have e1 : 4 * (3 * m * W) ^ 3 = 27 * (2 * (L * W)) ^ 2 * (m ^ 3 * P) := by
    rw [← hP]
    ring
  have e2 : 4 * (3 * m * (w * W)) ^ 3 =
      27 * (2 * (lam * w * (L * W))) ^ 2 * (m ^ 3 * (p * P)) := by
    rw [← hP, ← hp]
    ring
  have y1 := sq_le_cube_add (x := x₁) (by positivity) (by positivity) h₁ e1.le
  have y2 := sq_le_cube_add (x := x₂) (by positivity) (by positivity) h₂ e2.le
  have y1' := mul_le_mul_of_nonneg_left y1 (by positivity : 0 ≤ 1 + c / 2)
  have y2' := mul_le_mul_of_nonneg_left y2 (by positivity : 0 ≤ c / 2)
  have t1 : 0 ≤ 3 * m * c / 2 * W * (x₁ - x₂) ^ 2 := by positivity
  have t2 : 0 ≤ 3 * m * c / 2 * (w - 1) * (W * x₂ ^ 2) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hw)) (by positivity)
  have t3 : 0 ≤ c / 2 * (1 - p) * (m ^ 3 * P) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hp1)) (by positivity)
  linarith

/-- The terms that the truncation of the Lyapunov function at shell `N` leaves at the boundary
are bounded by the cubic terms of the shells near `N`: for `μ, Λ, c, e ≥ 0` and `x, y, z ≥ 0`,
`2 μ Λ x² y + c μ² Λ y² z + e μ Λ y³ + (c / 4) μ² Λ z³ ≤
(2 μ + 2 + c μ + 5 c / 4 + e) (Λ x³ + μ Λ y³ + μ² Λ z³)`. -/
private theorem bdry_le {μ Λ c e x y z : ℝ} (hμ : 0 ≤ μ) (hΛ : 0 ≤ Λ) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    2 * (μ * Λ * (x ^ 2 * y)) + c * (μ ^ 2 * Λ * (y ^ 2 * z)) + e * (μ * Λ * y ^ 3) +
        c / 4 * (μ ^ 2 * Λ * z ^ 3) ≤
      (2 * μ + 2 + c * μ + 5 * c / 4 + e) *
        (Λ * x ^ 3 + μ * Λ * y ^ 3 + μ ^ 2 * Λ * z ^ 3) := by
  have h1 : x ^ 2 * y ≤ x ^ 3 + y ^ 3 := by
    linarith [mul_nonneg (add_nonneg (mul_nonneg two_pos.le hx) hy) (sq_nonneg (x - y)),
      pow_nonneg hx 3, pow_nonneg hy 3]
  have h2 : y ^ 2 * z ≤ y ^ 3 + z ^ 3 := by
    linarith [mul_nonneg (add_nonneg (mul_nonneg two_pos.le hy) hz) (sq_nonneg (y - z)),
      pow_nonneg hy 3, pow_nonneg hz 3]
  have m1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ μ * Λ)
  have m2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c * (μ ^ 2 * Λ))
  have a1 : 0 ≤ (2 + c * μ + 5 * c / 4 + e) * (Λ * x ^ 3) := by positivity
  have a2 : 0 ≤ (2 * μ + 5 * c / 4) * (μ * Λ * y ^ 3) := by positivity
  have a3 : 0 ≤ (2 * μ + 2 + c * μ + e) * (μ ^ 2 * Λ * z ^ 3) := by positivity
  linarith

/-- The best choice of `m` in the family of lower bounds `3 m y - m³ G`: for `G > 0` and
`y ≥ 0`, `m = √y / √G` gives `3 m y - m³ G = (2 / √G) y √y`. -/
private theorem exists_opt {G y : ℝ} (hG : 0 < G) (hy : 0 ≤ y) :
    ∃ m, 0 ≤ m ∧ 3 * m * y - m ^ 3 * G = 2 / √G * (y * √y) := by
  refine ⟨√y / √G, by positivity, ?_⟩
  have h1 : √y / √G * √G = √y := div_mul_cancel₀ _ (Real.sqrt_pos.mpr hG).ne'
  have h2 : (√y / √G) ^ 3 * G = √y / √G * y :=
    calc (√y / √G) ^ 3 * G = (√y / √G) ^ 3 * √G ^ 2 := by rw [Real.sq_sqrt hG.le]
      _ = √y / √G * (√y / √G * √G) ^ 2 := by ring
      _ = √y / √G * √y ^ 2 := by rw [h1]
      _ = √y / √G * y := by rw [Real.sq_sqrt hy]
  rw [h2]
  ring

/-! ### Comparison for growth of degree `3 / 2` -/

/-- If `y' ≥ k y √y - K` on `(0, b)` and `y > M²` on `(0, b)`, where `2 K ≤ k M³`, then `y` is
nondecreasing on `[0, b]`. -/
private theorem monotoneOn_aux {y : ℝ → ℝ} {k K M b : ℝ} (hk : 0 < k) (hM : 0 ≤ M)
    (hKM : 2 * K ≤ k * M ^ 3) (hc : ContinuousOn y (Icc 0 b))
    (hd : ∀ t ∈ Ioo 0 b, ∃ y', HasDerivAt y y' t ∧ k * (y t * √(y t)) - K ≤ y')
    (hgt : ∀ t ∈ Ioo 0 b, M ^ 2 < y t) : MonotoneOn y (Icc 0 b) := by
  have hnn : ∀ t ∈ Ioo 0 b, ∃ y', HasDerivAt y y' t ∧ 0 ≤ y' := by
    intro t ht
    have hyt := hgt t ht
    obtain ⟨y', hy', hle⟩ := hd t ht
    refine ⟨y', hy', ?_⟩
    have h3 : M ^ 2 * M ≤ y t * √(y t) :=
      mul_le_mul hyt.le (Real.le_sqrt_of_sq_le hyt.le) hM ((sq_nonneg M).trans hyt.le)
    have h4 := mul_le_mul_of_nonneg_left h3 hk.le
    have h5 : 0 ≤ k * (M ^ 2 * M) := by positivity
    linarith
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hc ?_ ?_
  · rw [interior_Icc]
    intro u hu
    obtain ⟨y', hy', -⟩ := hnn u hu
    exact hy'.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro u hu
    obtain ⟨y', hy', hle⟩ := hnn u hu
    rw [hy'.deriv]
    exact hle

/-- If `y' ≥ k y √y - K` on `(0, T)`, `2 K ≤ k M³` and `y 0 > M²`, then `y > M²` on `[0, T]`. -/
private theorem barrier_aux {y : ℝ → ℝ} {k K M T : ℝ} (hk : 0 < k) (hM : 0 ≤ M)
    (hKM : 2 * K ≤ k * M ^ 3) (hc : ContinuousOn y (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∃ y', HasDerivAt y y' t ∧ k * (y t * √(y t)) - K ≤ y')
    (h0 : M ^ 2 < y 0) : ∀ t ∈ Icc 0 T, M ^ 2 < y t := by
  by_contra hne
  push Not at hne
  obtain ⟨t₁, ht₁, hyt₁⟩ := hne
  have hS : IsCompact (Icc 0 T ∩ y ⁻¹' Iic (M ^ 2)) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t₀, ht₀, hleast⟩ := hS.exists_isLeast ⟨t₁, ht₁, hyt₁⟩
  have hy₀ : y t₀ ≤ M ^ 2 := ht₀.2
  have ht₀T : t₀ ≤ T := ht₀.1.2
  have hmono : MonotoneOn y (Icc 0 t₀) :=
    monotoneOn_aux hk hM hKM (hc.mono (Icc_subset_Icc_right ht₀T))
      (fun t ht ↦ hd t ⟨ht.1, ht.2.trans_le ht₀T⟩) fun u hu ↦ by
        by_contra hle
        exact absurd (hleast ⟨⟨hu.1.le, hu.2.le.trans ht₀T⟩, not_lt.mp hle⟩) (not_le.mpr hu.2)
  have h6 := hmono (left_mem_Icc.mpr ht₀.1.1) (right_mem_Icc.mpr ht₀.1.1) ht₀.1.1
  linarith

/-- Growth of degree `3 / 2` keeps a function nondecreasing. Let `y` be continuous on `[0, T]`
with `y' ≥ k y √y - K` on `(0, T)`, where `k > 0` and `K ≥ 0`. If `2 K < k y (0) √(y (0))`, then
`y` is nondecreasing on `[0, T]`.

Why it matters: a function that starts above the level at which `k y √y - K` is positive stays
above it. The loss `K` can then be absorbed into the rate.
Proof idea: there is a level `M` with `2 K ≤ k M³` and `M² < y (0)`. As long as `y > M²` the
derivative of `y` is nonnegative, so `y` never comes down to `M²` (`barrier_aux`). -/
theorem monotoneOn_of_three_halves_growth {y : ℝ → ℝ} {k K T : ℝ} (hk : 0 < k) (hK : 0 ≤ K)
    (hc : ContinuousOn y (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∃ y', HasDerivAt y y' t ∧ k * (y t * √(y t)) - K ≤ y')
    (h0 : 2 * K < k * (y 0 * √(y 0))) : MonotoneOn y (Icc 0 T) := by
  have hy0 : 0 < y 0 := by
    by_contra h
    rw [Real.sqrt_eq_zero'.mpr (not_lt.mp h), mul_zero, mul_zero] at h0
    linarith
  -- `s = √(y 0)`, so that the hypothesis reads `2 K < k s³`
  obtain ⟨s, hsdef⟩ : ∃ s, s = √(y 0) := ⟨_, rfl⟩
  have hs : 0 < s := by
    rw [hsdef]
    exact Real.sqrt_pos.mpr hy0
  have hs2 : s ^ 2 = y 0 := by
    rw [hsdef]
    exact Real.sq_sqrt hy0.le
  have h0' : 2 * K < k * s ^ 3 := by
    rw [← hsdef, ← hs2] at h0
    linarith
  -- the ratio `ρ = 2 K / (k s³) < 1` and the level `M = s (2 + ρ) / 3`, with `2 K ≤ k M³`
  -- and `M² < y (0)`
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = 2 * K / (k * s ^ 3) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by
    rw [hρdef]
    positivity
  have hρ1 : ρ < 1 := by
    rw [hρdef]
    exact (div_lt_one (by positivity)).mpr h0'
  have hρK : ρ * (k * s ^ 3) = 2 * K := by
    rw [hρdef]
    exact div_mul_cancel₀ _ (by positivity)
  have h2 : ρ ≤ ((2 + ρ) / 3) ^ 3 := by
    have h1 : 0 ≤ (ρ - 1) ^ 2 * (ρ + 8) := by positivity
    linarith
  have hKM : 2 * K ≤ k * (s * (2 + ρ) / 3) ^ 3 :=
    calc 2 * K = ρ * (k * s ^ 3) := hρK.symm
      _ ≤ ((2 + ρ) / 3) ^ 3 * (k * s ^ 3) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = k * (s * (2 + ρ) / 3) ^ 3 := by ring
  have hMs : s * (2 + ρ) / 3 < s := by
    have h3 := mul_pos hs (sub_pos.mpr hρ1)
    linarith
  have hM2 : (s * (2 + ρ) / 3) ^ 2 < y 0 := by
    rw [← hs2]
    exact pow_lt_pow_left₀ hMs (by positivity) two_ne_zero
  -- `y` stays above `M²`, and above this level its derivative is nonnegative
  exact monotoneOn_aux hk (by positivity) hKM hc hd fun t ht ↦
    barrier_aux hk (by positivity) hKM hc hd hM2 t (Ioo_subset_Icc_self ht)

/-- Comparison for growth of degree `3 / 2`. Let `y` be continuous on `[0, T]` with
`y' ≥ k y √y - K` on `(0, T)`, where `k > 0` and `K ≥ 0`. If `2 K < k y (0) √(y (0))`, then
`T < 2 / (k₁ √(y 0))` with `k₁ = k - K / (y (0) √(y (0))) > k / 2`; in particular
`T < 4 / (k √(y 0))`.

Why it matters: it is the comparison that turns the inequality for the Lyapunov function into
a bound for the time of existence.
Proof idea: the function `y` is nondecreasing, hence `y' ≥ k₁ y √y`, and `√y`
satisfies the quadratic inequality of
`PDE.Solution.Singularity.FiniteTime.QuadraticGrowth.right_endpoint_lt_riccati_horizon`. -/
theorem lt_of_three_halves_growth {y : ℝ → ℝ} {k K T : ℝ} (hk : 0 < k) (hK : 0 ≤ K)
    (hc : ContinuousOn y (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∃ y', HasDerivAt y y' t ∧ k * (y t * √(y t)) - K ≤ y')
    (h0 : 2 * K < k * (y 0 * √(y 0))) :
    T < 2 / ((k - K / (y 0 * √(y 0))) * √(y 0)) := by
  -- `y` is nondecreasing and positive at `0`, and `k₁ = k - K / (y (0) √(y (0)))` is positive
  have hmono := monotoneOn_of_three_halves_growth hk hK hc hd h0
  have hy0 : 0 < y 0 := by
    by_contra h
    rw [Real.sqrt_eq_zero'.mpr (not_lt.mp h), mul_zero, mul_zero] at h0
    linarith
  have hs0 : 0 < √(y 0) := Real.sqrt_pos.mpr hy0
  have hY : 0 < y 0 * √(y 0) := mul_pos hy0 hs0
  have hk₁ : 0 < k - K / (y 0 * √(y 0)) := by
    rw [sub_pos, div_lt_iff₀ hY]
    linarith
  rcases le_or_gt T 0 with hT | hT
  · exact hT.trans_lt (by positivity)
  -- `z = √y` satisfies `z' ≥ (k₁ / 2) z²` on `(0, T)`
  have hzd : ∀ t ∈ Ioo 0 T, ∃ z', HasDerivAt (fun u ↦ √(y u)) z' t ∧
      (k - K / (y 0 * √(y 0))) / 2 * √(y t) ^ 2 ≤ z' := by
    intro t ht
    have hyt : y 0 ≤ y t := hmono (left_mem_Icc.mpr hT.le) (Ioo_subset_Icc_self ht) ht.1.le
    have hpos : 0 < y t := hy0.trans_le hyt
    obtain ⟨y', hy', hle⟩ := hd t ht
    refine ⟨y' / (2 * √(y t)), hy'.sqrt hpos.ne', ?_⟩
    rw [Real.sq_sqrt hpos.le, le_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr hpos))]
    have h2 := mul_le_mul_of_nonneg_left (mul_sqrt_le_mul_sqrt hpos.le hyt)
      (div_nonneg hK hY.le)
    rw [div_mul_cancel₀ _ hY.ne'] at h2
    linarith
  -- the comparison for quadratic growth bounds `T`
  have h : T < 0 + ((k - K / (y 0 * √(y 0))) / 2 * √(y 0))⁻¹ :=
    PDE.Solution.Singularity.FiniteTime.QuadraticGrowth.right_endpoint_lt_riccati_horizon
      (y := fun u ↦ √(y u)) (a := (k - K / (y 0 * √(y 0))) / 2) (t₀ := 0) (T := T)
      (by positivity) hs0 (Real.continuous_sqrt.comp_continuousOn hc)
      (fun t ht ↦ (hzd t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        obtain ⟨z', hz', hle⟩ := hzd t ht
        rw [hz'.deriv]
        exact hle)
  rw [zero_add, inv_eq_one_div, div_mul_eq_mul_div, one_div_div] at h
  exact h

/-! ### The constants -/

/-- The cross constant `c = 2 (w - 1) / (w + 2 + lam / 2)` of the Lyapunov function
`∑ w ^ j (a_j² + c a_j a_{j+1})`, for the shell ratio `lam` and the weight ratio `w`. It is
used for `lam > 0` and `w > 1`, where it is positive and a little smaller than Cheskidov's
`c₂ = 2 (w - 1) / (1 / w + 2 + lam / 2)`. -/
noncomputable def cross (lam w : ℝ) : ℝ := 2 * (w - 1) / (w + 2 + lam / 2)

/-- The cross constant is positive for `lam > 0` and `w > 1`. -/
theorem cross_pos {lam w : ℝ} (hlam : 0 < lam) (hw : 1 < w) : 0 < cross lam w :=
  div_pos (mul_pos two_pos (sub_pos.mpr hw)) (by linarith)

/-- The equation that defines the cross constant. -/
private theorem cross_mul {lam w : ℝ} (hlam : 0 < lam) (hw : 1 < w) :
    cross lam w * (w + 2 + lam / 2) = 2 * (w - 1) :=
  div_mul_cancel₀ _ (by linarith : (0 : ℝ) < w + 2 + lam / 2).ne'

/-- The rate `k` of the inequality `H' ≥ k H √H - K` for the Lyapunov function `H`:
`k = c lam / (8 (1 + c) √((1 + c) / (1 - w / lam²)))` with `c = cross lam w`. It depends on the
shell ratio `lam` and the weight ratio `w` only. -/
noncomputable def rate (lam w : ℝ) : ℝ :=
  cross lam w * lam / (16 * (1 + cross lam w)) *
    (2 / √((1 + cross lam w) / (1 - w / lam ^ 2)))

/-- The rate is positive for `lam > 0` and `1 < w < lam²`. -/
theorem rate_pos {lam w : ℝ} (hlam : 0 < lam) (hw : 1 < w) (hw2 : w < lam ^ 2) :
    0 < rate lam w := by
  have hc := cross_pos hlam hw
  have hp : 0 < 1 - w / lam ^ 2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr hw2)
  unfold rate
  positivity

/-- The loss `K` of the inequality `H' ≥ k H √H - K` that is due to the dissipation: the sum
over the shells of the remainders of Young's inequality, a geometric series of ratio
`θ³ w / lam²`, where `θ` is the ratio of the dissipation coefficients. It vanishes for `ν = 0`.
It has this meaning when the ratio is less than `1`; otherwise it is a number without it. -/
noncomputable def loss (lam w θ ν : ℝ) : ℝ :=
  (young (ν * (2 + cross lam w * (1 + θ) / 2)) (cross lam w * lam / 16) +
      young (ν * (cross lam w * (1 + θ) / 2)) (cross lam w * lam / 16 * (lam * w))) /
    (1 - θ ^ 3 * w / lam ^ 2)

/-- There is no loss without viscosity. -/
theorem loss_zero (lam w θ : ℝ) : loss lam w θ 0 = 0 := by
  rw [loss, zero_mul, zero_mul, young_zero, young_zero, add_zero, zero_div]

/-- The remainders of Young's inequality on the shells `j < N` add up to at most `loss`, if
`ν = 0` or `θ³ w < lam²`. -/
private theorem young_sum_le {lam w θ ν : ℝ} (hlam : 0 < lam) (hw : 1 < w) (hθ : 0 ≤ θ) (hν : 0 ≤ ν)
    (hq : ν = 0 ∨ θ ^ 3 * w < lam ^ 2) (N : ℕ) :
    (young (ν * (2 + cross lam w * (1 + θ) / 2)) (cross lam w * lam / 16) +
        young (ν * (cross lam w * (1 + θ) / 2)) (cross lam w * lam / 16 * (lam * w))) *
      ∑ j ∈ Finset.range N, (θ ^ 3 * w / lam ^ 2) ^ j ≤ loss lam w θ ν := by
  rcases hq with rfl | hq
  · simp [loss_zero, young_zero]
  · have hc := cross_pos hlam hw
    have hw0 : 0 < w := one_pos.trans hw
    have h := mul_le_mul_of_nonneg_left
      (geom_sum_le (q := θ ^ 3 * w / lam ^ 2) (by positivity)
        ((div_lt_one (by positivity)).mpr hq) N)
      (add_nonneg (young_nonneg (A := ν * (2 + cross lam w * (1 + θ) / 2)) (by positivity)
        (cross lam w * lam / 16))
        (young_nonneg (A := ν * (cross lam w * (1 + θ) / 2)) (by positivity)
          (cross lam w * lam / 16 * (lam * w))))
    rw [mul_one_div] at h
    exact h

/-- The loss is nonnegative, if `ν = 0` or `θ³ w < lam²`. -/
theorem loss_nonneg {lam w θ ν : ℝ} (hlam : 0 < lam) (hw : 1 < w) (hθ : 0 ≤ θ) (hν : 0 ≤ ν)
    (hq : ν = 0 ∨ θ ^ 3 * w < lam ^ 2) : 0 ≤ loss lam w θ ν := by
  simpa using young_sum_le hlam hw hθ hν hq 0

/-- The threshold of the breakdown theorem in ratio form: the size `M = (2 K / k)^(1/3)` above
which the Lyapunov function grows, `k M³ = 2 K`, with the rate `k` and the loss `K`, as a
function of the weight ratio `w` and the dissipation ratio `θ`. For `ν = 0` the loss is zero
(`loss_zero`), so the threshold is zero. It has this meaning when `k > 0` and `K ≥ 0`, that is in
the admissible range of `lyapunov_ineq`. -/
noncomputable def bound (lam w θ ν : ℝ) : ℝ := (2 * loss lam w θ ν / rate lam w) ^ (3⁻¹ : ℝ)

/-- `bound` is nonnegative when the rate is positive and the loss nonnegative. -/
theorem bound_nonneg {lam w θ ν : ℝ} (hk : 0 < rate lam w) (hl : 0 ≤ loss lam w θ ν) :
    0 ≤ bound lam w θ ν := by
  unfold bound
  exact Real.rpow_nonneg (by positivity) _

/-- The equation that defines `bound`: `k M³ = 2 K`. -/
private theorem rate_mul_bound_cube {lam w θ ν : ℝ} (hk : 0 < rate lam w)
    (hl : 0 ≤ loss lam w θ ν) :
    rate lam w * bound lam w θ ν ^ 3 = 2 * loss lam w θ ν := by
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have h : bound lam w θ ν ^ 3 = 2 * loss lam w θ ν / rate lam w := by
    rw [bound, ← h3]
    exact Real.rpow_inv_natCast_pow (by positivity) three_ne_zero
  rw [h, mul_div_cancel₀ _ hk.ne']

/-- A size `H₀ > bound²` satisfies `2 K < k H₀ √H₀`. -/
private theorem two_mul_loss_lt {lam w θ ν H₀ : ℝ} (hk : 0 < rate lam w) (hl : 0 ≤ loss lam w θ ν)
    (h : bound lam w θ ν ^ 2 < H₀) : 2 * loss lam w θ ν < rate lam w * (H₀ * √H₀) := by
  have hH : 0 < H₀ := (sq_nonneg _).trans_lt h
  have h2 := pow_lt_pow_left₀ (Real.lt_sqrt_of_sq_lt h) (bound_nonneg hk hl) three_ne_zero
  have h3 : √H₀ ^ 3 = H₀ * √H₀ :=
    calc √H₀ ^ 3 = √H₀ ^ 2 * √H₀ := by ring
      _ = H₀ * √H₀ := by rw [Real.sq_sqrt hH.le]
  rw [h3] at h2
  have h4 := mul_lt_mul_of_pos_left h2 hk
  rw [rate_mul_bound_cube hk hl] at h4
  exact h4

/-- The time `4 / (k √H₀)` of the breakdown theorem in ratio form: a family as in
`lt_horizon_of_integral` with data of size `H₀ > M²` lives on `[0, T]` only for `T` below it. -/
noncomputable def horizon (lam w H₀ : ℝ) : ℝ := 4 / (rate lam w * √H₀)

/-! ### The Lyapunov function -/

/-- The right-hand side of the dyadic model without force, with dissipation coefficients
`ν θ ^ j`: `field lam θ ν a j t = -ν θ ^ j a_j + lam ^ j a_{j-1}² - lam ^ (j + 1) a_j a_{j+1}`. -/
noncomputable def field (lam θ ν : ℝ) (a : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  -(ν * θ ^ j) * a j t + lam ^ j * below a j t ^ 2 - lam ^ (j + 1) * a j t * a (j + 1) t

/-- The cubic term of shell `j`: `cubic lam w a j t = (lam w) ^ j a_j (t)³`. -/
noncomputable def cubic (lam w : ℝ) (a : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (lam * w) ^ j * a j t ^ 3

/-- The Lyapunov function `lyap lam w a N t = ∑ j < N, w ^ j (a_j² + c a_j a_{j+1})` at time
`t`, with the cross constant `c = cross lam w`. -/
noncomputable def lyap (lam w : ℝ) (a : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, w ^ j * (a j t ^ 2 + cross lam w * (a j t * a (j + 1) t))

/-- The derivative of the Lyapunov function along the vector field of the model without force,
with dissipation coefficients `ν θ ^ j`: the sum over `j < N` of
`w ^ j (2 a_j F_j + c (F_j a_{j+1} + a_j F_{j+1}))` with `F_j = field lam θ ν a j t`. Along a
solution with a force `f` the derivative of `lyap` is this plus
`∑ j < N, w ^ j (2 a_j f_j + c (f_j a_{j+1} + a_j f_{j+1}))`. -/
noncomputable def lyapDeriv (lam w θ ν : ℝ) (a : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, w ^ j * (2 * a j t * field lam θ ν a j t +
    cross lam w * (field lam θ ν a j t * a (j + 1) t + a j t * field lam θ ν a (j + 1) t))

/-- The constant in front of the boundary terms in `lyapunov_ineq`:
`2 lam w + 2 + c lam w + 5 c / 4 + e` with `c = cross lam w` and
`e = 3 c / 4 + c lam / 16 + c² lam / (16 (1 + c))`, the constant of `bdry_le` for `μ = lam w`. -/
noncomputable def edge (lam w : ℝ) : ℝ :=
  2 * (lam * w) + 2 + cross lam w * (lam * w) + 5 * cross lam w / 4 +
    (3 * cross lam w / 4 + cross lam w * lam / 16 +
      cross lam w * lam / (16 * (1 + cross lam w)) * cross lam w)

/-- The constant `edge` is positive for `lam > 0` and `w > 1`. -/
theorem edge_pos {lam w : ℝ} (hlam : 0 < lam) (hw : 1 < w) : 0 < edge lam w := by
  have hc := cross_pos hlam hw
  have hw0 : 0 < w := one_pos.trans hw
  unfold edge
  positivity

/-- The Lyapunov function of a family of functions that are continuous on `[0, T]` is
continuous on `[0, T]`. -/
private theorem continuousOn_lyap {lam w T : ℝ} {a : ℕ → ℝ → ℝ}
    (hc : ∀ j, ContinuousOn (a j) (Icc 0 T)) (N : ℕ) :
    ContinuousOn (lyap lam w a N) (Icc 0 T) := by
  have h : lyap lam w a N = fun u ↦ ∑ j ∈ Finset.range N,
      w ^ j * (a j u ^ 2 + cross lam w * (a j u * a (j + 1) u)) := funext fun _ ↦ rfl
  rw [h]
  exact continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul
    (((hc j).pow 2).add (continuousOn_const.mul ((hc j).mul (hc (j + 1)))))

/-- Along a family that satisfies the equations with a force, `a_j' = field lam θ ν a j + g_j`
on `(0, T)`, at a time `t` at which the shells and the force are nonnegative, the Lyapunov
function has a derivative that is at least `lyapDeriv`: the force adds
`∑ j < N, w ^ j (2 a_j g_j + c (g_j a_{j+1} + a_j g_{j+1})) ≥ 0`. -/
private theorem hasDerivAt_lyap {lam w θ ν T : ℝ} {g a : ℕ → ℝ → ℝ} (hlam : 0 < lam)
    (hw : 1 < w) (hd : ∀ j, ∀ t ∈ Ioo 0 T, HasDerivAt (a j) (field lam θ ν a j t + g j t) t)
    (N : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) (hg : ∀ j, 0 ≤ g j t) (hpos : ∀ j, 0 ≤ a j t) :
    ∃ y', HasDerivAt (lyap lam w a N) y' t ∧ lyapDeriv lam w θ ν a N t ≤ y' := by
  have h : lyap lam w a N = fun u ↦ ∑ j ∈ Finset.range N,
      w ^ j * (a j u ^ 2 + cross lam w * (a j u * a (j + 1) u)) := funext fun _ ↦ rfl
  rw [h, lyapDeriv]
  refine ⟨_, HasDerivAt.fun_sum fun j _ ↦
    ((hasDerivAt_sq (hd j t ht)).fun_add
      (((hd j t ht).fun_mul (hd (j + 1) t ht)).const_mul (cross lam w))).const_mul (w ^ j),
    Finset.sum_le_sum fun j _ ↦ ?_⟩
  have hc := cross_pos hlam hw
  have hw0 : 0 < w := one_pos.trans hw
  have h1 := hg j
  have h2 := hg (j + 1)
  have h3 := hpos j
  have h4 := hpos (j + 1)
  have h5 : 0 ≤ w ^ j * (2 * (a j t * g j t) +
      cross lam w * (g j t * a (j + 1) t + a j t * g (j + 1) t)) := by positivity
  linarith

/-- The Lyapunov function is nonnegative at a time at which all shells are nonnegative. -/
private theorem lyap_nonneg {lam w t : ℝ} {a : ℕ → ℝ → ℝ} (hlam : 0 < lam) (hw : 1 < w)
    (hpos : ∀ j, 0 ≤ a j t) (N : ℕ) : 0 ≤ lyap lam w a N t := by
  have hc := cross_pos hlam hw
  have hw0 : 0 < w := one_pos.trans hw
  unfold lyap
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have h1 := hpos j
  have h2 := hpos (j + 1)
  positivity

/-- At a time at which all shells are nonnegative, the Lyapunov function with `N` shells is at
least the weighted energy `∑ j < N₀, w ^ j a_j²` of the first `N₀ ≤ N` shells. -/
private theorem sum_le_lyap {lam w t : ℝ} {a : ℕ → ℝ → ℝ} (hlam : 0 < lam) (hw : 1 < w)
    (hpos : ∀ j, 0 ≤ a j t) {N₀ N : ℕ} (hN : N₀ ≤ N) :
    ∑ j ∈ Finset.range N₀, w ^ j * a j t ^ 2 ≤ lyap lam w a N t := by
  have hc := cross_pos hlam hw
  have hw0 : 0 < w := one_pos.trans hw
  unfold lyap
  calc ∑ j ∈ Finset.range N₀, w ^ j * a j t ^ 2
      ≤ ∑ j ∈ Finset.range N, w ^ j * a j t ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun j _ _ ↦ by positivity
    _ ≤ ∑ j ∈ Finset.range N, w ^ j * (a j t ^ 2 + cross lam w * (a j t * a (j + 1) t)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 := hpos j
        have h2 := hpos (j + 1)
        have h3 : 0 ≤ w ^ j * (cross lam w * (a j t * a (j + 1) t)) := by positivity
        linarith

/-- The right-hand side `field` of a family of functions continuous on `[0, T]` is
continuous. -/
private theorem continuousOn_field {lam θ ν T : ℝ} {a : ℕ → ℝ → ℝ}
    (hc : ∀ j, ContinuousOn (a j) (Icc 0 T)) (j : ℕ) :
    ContinuousOn (field lam θ ν a j) (Icc 0 T) := by
  have h : field lam θ ν a j = fun t ↦ -(ν * θ ^ j) * a j t + lam ^ j * below a j t ^ 2 -
      lam ^ (j + 1) * a j t * a (j + 1) t := funext fun _ ↦ rfl
  rw [h]
  exact ((continuousOn_const.mul (hc j)).add
    (continuousOn_const.mul ((continuousOn_below hc j).pow 2))).sub
      ((continuousOn_const.mul (hc j)).mul (hc (j + 1)))

/-- The cubic terms of a family of functions continuous on `[0, T]` are continuous. -/
private theorem continuousOn_cubic {lam w T : ℝ} {a : ℕ → ℝ → ℝ}
    (hc : ∀ j, ContinuousOn (a j) (Icc 0 T)) (j : ℕ) :
    ContinuousOn (cubic lam w a j) (Icc 0 T) := by
  have h : cubic lam w a j = fun t ↦ (lam * w) ^ j * a j t ^ 3 := funext fun _ ↦ rfl
  rw [h]
  exact continuousOn_const.mul ((hc j).pow 3)

/-- The cubic term of a nonnegative shell is nonnegative. -/
private theorem cubic_nonneg {lam w t : ℝ} {a : ℕ → ℝ → ℝ} {j : ℕ} (hlam : 0 ≤ lam) (hw : 0 ≤ w)
    (h : 0 ≤ a j t) : 0 ≤ cubic lam w a j t := by
  unfold cubic
  positivity

/-- The function `lyapDeriv` of a family of functions continuous on `[0, T]` is continuous. -/
private theorem continuousOn_lyapDeriv {lam w θ ν T : ℝ} {a : ℕ → ℝ → ℝ}
    (hc : ∀ j, ContinuousOn (a j) (Icc 0 T)) (N : ℕ) :
    ContinuousOn (lyapDeriv lam w θ ν a N) (Icc 0 T) := by
  have h : lyapDeriv lam w θ ν a N = fun t ↦ ∑ j ∈ Finset.range N,
      w ^ j * (2 * a j t * field lam θ ν a j t + cross lam w *
        (field lam θ ν a j t * a (j + 1) t + a j t * field lam θ ν a (j + 1) t)) :=
    funext fun _ ↦ rfl
  rw [h]
  exact continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul
    (((continuousOn_const.mul (hc j)).mul (continuousOn_field hc j)).add
      (continuousOn_const.mul (((continuousOn_field hc j).mul (hc (j + 1))).add
        ((hc j).mul (continuousOn_field hc (j + 1))))))

/-- **The Lyapunov inequality.** Let `lam > 1`, `1 < w < lam²`, `θ ≥ 0`, `ν ≥ 0`, and `ν = 0` or
`θ³ w < lam²`. At a time `t` at which all shells of a family `a` are nonnegative, for every `M`
the Lyapunov function `H = lyap lam w a (M + 1) t` satisfies
`k H √H - K - edge lam w * (g_M + g_{M+1} + g_{M+2}) ≤ lyapDeriv lam w θ ν a (M + 1) t`,
with `k = rate lam w`, `K = loss lam w θ ν` and the cubic terms `g_j = cubic lam w a j t`. This
is an inequality between finite sums of real numbers. No equation is used.

Why it matters: it is the inequality `H' ≥ k H √H - K` for the Lyapunov function, up to the
cubic terms of three shells at the truncation. The rest of the breakdown is a comparison.
Proof idea: on each shell Young's inequality bounds the dissipation, and the transport terms
give a cubic term and a difference of fluxes (`shell_bound`). The fluxes telescope. Young's
inequality on each shell also bounds `H` by the cubic terms (`shell_upper`), and the best
choice of its parameter gives `H √H` (`exists_opt`). -/
theorem lyapunov_ineq {lam w θ ν t : ℝ} {a : ℕ → ℝ → ℝ} (hlam : 1 < lam) (hw : 1 < w)
    (hw2 : w < lam ^ 2) (hθ : 0 ≤ θ) (hν : 0 ≤ ν) (hq : ν = 0 ∨ θ ^ 3 * w < lam ^ 2)
    (hpos : ∀ j, 0 ≤ a j t) (M : ℕ) :
    rate lam w * (lyap lam w a (M + 1) t * √(lyap lam w a (M + 1) t)) - loss lam w θ ν -
        edge lam w *
          (cubic lam w a M t + cubic lam w a (M + 1) t + cubic lam w a (M + 2) t) ≤
      lyapDeriv lam w θ ν a (M + 1) t := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  have hw0 : 0 < w := one_pos.trans hw
  have hHnn := lyap_nonneg hlam0 hw hpos (M + 1)
  have hM2 : M + 2 = M + 1 + 1 := rfl
  rw [hM2]
  -- the constants
  obtain ⟨c, hcdef⟩ : ∃ c, c = cross lam w := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hcdef]
    exact cross_pos hlam0 hw
  have hcw : c * (w + 2 + lam / 2) = 2 * (w - 1) := by
    rw [hcdef]
    exact cross_mul hlam0 hw
  unfold lyap at hHnn ⊢
  unfold lyapDeriv edge
  rw [← hcdef] at hHnn ⊢
  obtain ⟨Ya, hYa⟩ : ∃ Ya, Ya = young (ν * (2 + c * (1 + θ) / 2)) (c * lam / 16) := ⟨_, rfl⟩
  obtain ⟨Yb, hYb⟩ : ∃ Yb, Yb = young (ν * (c * (1 + θ) / 2)) (c * lam / 16 * (lam * w)) :=
    ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = θ ^ 3 * w / lam ^ 2 := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p, p = w / lam ^ 2 := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁def⟩ : ∃ k₁, k₁ = c * lam / (16 * (1 + c)) := ⟨_, rfl⟩
  obtain ⟨e, hedef⟩ : ∃ e, e = 3 * c / 4 + c * lam / 16 + k₁ * c := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C, C = 2 * (lam * w) + 2 + c * (lam * w) + 5 * c / 4 + e := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G, G = (1 + c) / (1 - p) := ⟨_, rfl⟩
  rw [← hk₁def, ← hedef, ← hCdef]
  obtain ⟨H, hH⟩ : ∃ H, H = ∑ j ∈ Finset.range (M + 1),
      w ^ j * (a j t ^ 2 + c * (a j t * a (j + 1) t)) := ⟨_, rfl⟩
  rw [← hH] at hHnn ⊢
  have hKsum : ∀ N : ℕ, (Ya + Yb) * ∑ j ∈ Finset.range N, q ^ j ≤ loss lam w θ ν := by
    intro N
    rw [hYa, hYb, hqdef, hcdef]
    exact young_sum_le hlam0 hw hθ hν hq N
  have hql : q * lam ^ 2 = θ ^ 3 * w := by
    rw [hqdef]
    exact div_mul_cancel₀ _ (by positivity)
  have hpl : p * lam ^ 2 = w := by
    rw [hpdef]
    exact div_mul_cancel₀ _ (by positivity)
  have hp0 : 0 ≤ p := by
    rw [hpdef]
    positivity
  have hp1 : p < 1 := by
    rw [hpdef]
    exact (div_lt_one (by positivity)).mpr hw2
  have hQ : ∀ j : ℕ, q ^ j * (lam ^ j) ^ 2 = (θ ^ j) ^ 3 * w ^ j := by
    intro j
    calc q ^ j * (lam ^ j) ^ 2 = (q * lam ^ 2) ^ j := by ring
      _ = (θ ^ j) ^ 3 * w ^ j := by
        rw [hql]
        ring
  have hP : ∀ j : ℕ, p ^ j * (lam ^ j) ^ 2 = w ^ j := by
    intro j
    calc p ^ j * (lam ^ j) ^ 2 = (p * lam ^ 2) ^ j := by ring
      _ = w ^ j := by rw [hpl]
  have hk₁ : 0 ≤ k₁ := by
    rw [hk₁def]
    positivity
  have hk₁c : k₁ * (2 + 2 * c) = c * lam / 8 := by
    rw [hk₁def, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  have he0 : 0 ≤ e := by
    rw [hedef]
    positivity
  have hG : 0 < G := by
    rw [hGdef]
    exact div_pos (by positivity) (sub_pos.mpr hp1)
  have hk : rate lam w = k₁ * (2 / √G) := by
    rw [hk₁def, hGdef, hpdef, hcdef, rate]
  -- the fluxes
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, ∀ j, E j = (lam * w) ^ j * (below a j t ^ 2 * a j t) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ, ∀ j, Φ j = 2 * E j + c * E (j + 1) +
      (3 * c / 4 + c * lam / 16) * cubic lam w a j t + c / 4 * cubic lam w a (j + 1) t :=
    ⟨_, fun _ ↦ rfl⟩
  have hg0 : ∀ j, 0 ≤ cubic lam w a j t := by
    intro j
    unfold cubic
    have h := hpos j
    positivity
  have hE0 : ∀ j, 0 ≤ E j := by
    intro j
    rw [hE]
    have h := hpos j
    positivity
  have hΦ0 : ∀ j, 0 ≤ Φ j := by
    intro j
    rw [hΦ]
    have h1 := hE0 j
    have h2 := hE0 (j + 1)
    have h3 := hg0 j
    have h4 := hg0 (j + 1)
    positivity
  -- the lower bound for the derivative of one shell
  have hshell : ∀ j : ℕ,
      c * lam / 8 * cubic lam w a j t - (Ya + Yb) * q ^ j + (Φ j - Φ (j + 1)) ≤
        w ^ j * (2 * a j t * field lam θ ν a j t +
          c * (field lam θ ν a j t * a (j + 1) t + a j t * field lam θ ν a (j + 1) t)) := by
    intro j
    have h₁ := hpos j
    have h₂ := hpos (j + 1)
    have h₃ := hpos (j + 1 + 1)
    have ya : ν * (2 + c * (1 + θ) / 2) * (θ ^ j * w ^ j * a j t ^ 2) ≤
        c * lam / 16 * (lam ^ j * w ^ j * a j t ^ 3) + Ya * q ^ j := by
      rw [hYa]
      exact shell_young (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (hQ j) h₁
    have yb : ν * (c * (1 + θ) / 2) * (θ ^ j * w ^ j * a (j + 1) t ^ 2) ≤
        c * lam / 16 * (lam * w) * (lam ^ j * w ^ j * a (j + 1) t ^ 3) + Yb * q ^ j := by
      rw [hYb]
      exact shell_young (by positivity) (by positivity) (by positivity) (by positivity)
        (by positivity) (hQ j) h₂
    have sb := shell_bound (x₀ := below a j t) hlam.le hw.le hθ hν hc0.le hcw
      (by positivity : (0 : ℝ) ≤ lam ^ j) (by positivity : (0 : ℝ) ≤ w ^ j)
      (by positivity : (0 : ℝ) ≤ θ ^ j) h₁ h₂ h₃ ya yb
    refine le_trans (le_of_eq ?_) (sb.trans (le_of_eq ?_))
    · simp only [hΦ, hE, cubic, below_succ]
      ring
    · simp only [field, below_succ]
      ring
  -- summation: the fluxes telescope
  have hlower : c * lam / 8 * ∑ j ∈ Finset.range (M + 1), cubic lam w a j t -
      loss lam w θ ν - Φ (M + 1) ≤
        ∑ j ∈ Finset.range (M + 1), w ^ j * (2 * a j t * field lam θ ν a j t +
          c * (field lam θ ν a j t * a (j + 1) t + a j t * field lam θ ν a (j + 1) t)) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (M + 1)) ↦ hshell j
    rw [Finset.sum_add_distrib, Finset.sum_range_sub', Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at h
    have h1 := hKsum (M + 1)
    have h2 := hΦ0 0
    linarith
  -- the Lyapunov function is bounded by the cubic terms
  have hupper : ∀ m : ℝ, 0 ≤ m → 3 * m * H ≤
      (2 + 2 * c) * ∑ j ∈ Finset.range (M + 1), cubic lam w a j t +
        c * cubic lam w a (M + 1) t + m ^ 3 * G := by
    intro m hm
    have hterm : ∀ j ∈ Finset.range (M + 1),
        3 * m * (w ^ j * (a j t ^ 2 + c * (a j t * a (j + 1) t))) ≤
          (2 + 2 * c) * cubic lam w a j t -
            c * (cubic lam w a j t - cubic lam w a (j + 1) t) + m ^ 3 * (1 + c) * p ^ j := by
      intro j _
      have su := shell_upper (L := lam ^ j) (W := w ^ j) (P := p ^ j) hlam0 hw.le hc0.le hm
        (by positivity) (by positivity) (hP j) (by positivity) hpl hp1.le (hpos j)
        (hpos (j + 1))
      refine su.trans (le_of_eq ?_)
      simp only [cubic]
      ring
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub'] at h
    have h1 := mul_le_mul_of_nonneg_left (geom_sum_le hp0 hp1 (M + 1))
      (by positivity : 0 ≤ m ^ 3 * (1 + c))
    have h2 := mul_nonneg hc0.le (hg0 0)
    have h3 : m ^ 3 * (1 + c) * (1 / (1 - p)) = m ^ 3 * G := by
      rw [hGdef]
      ring
    rw [hH]
    linarith
  -- the terms at the boundary
  have hbdry : Φ (M + 1) + k₁ * c * cubic lam w a (M + 1) t ≤
      C * (cubic lam w a M t + cubic lam w a (M + 1) t + cubic lam w a (M + 1 + 1) t) := by
    have h := bdry_le (μ := lam * w) (Λ := (lam * w) ^ M) (c := c) (e := e) (by positivity)
      (by positivity) hc0.le he0 (hpos M) (hpos (M + 1)) (hpos (M + 1 + 1))
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · simp only [hΦ, hE, cubic, below_succ, hedef]
      ring
    · rw [hCdef]
      simp only [cubic]
      ring
  -- the best choice of `m`
  obtain ⟨m, hm, hopt⟩ := exists_opt hG hHnn
  have h2 := mul_le_mul_of_nonneg_left (hupper m hm) hk₁
  have h5 : k₁ * ((2 + 2 * c) * ∑ j ∈ Finset.range (M + 1), cubic lam w a j t +
      c * cubic lam w a (M + 1) t + m ^ 3 * G) =
      c * lam / 8 * ∑ j ∈ Finset.range (M + 1), cubic lam w a j t +
        k₁ * c * cubic lam w a (M + 1) t + k₁ * (m ^ 3 * G) := by
    rw [← hk₁c]
    ring
  have h6 : rate lam w * (H * √H) = k₁ * (3 * m * H - m ^ 3 * G) := by
    rw [hk, hopt]
    ring
  linarith

/-! ### Breakdown in ratio form -/

/-- The last step of `lt_horizon_of_integral`: the time `2 / ((r - L / s₁³) s₁)` of the comparison
function is at most `4 / (r s)` when `r s / 2 · s₁² ≤ r s₁³ - L`. -/
private theorem two_div_le_horizon {r L s s₁ : ℝ} (hr : 0 < r) (hs : 0 < s) (hs₁ : 0 < s₁)
    (hfinal : r * s / 2 * s₁ ^ 2 ≤ r * s₁ ^ 3 - L) :
    2 / ((r - L / (s₁ ^ 2 * s₁)) * s₁) ≤ 4 / (r * s) := by
  have h3 : (r - L / (s₁ ^ 2 * s₁)) * s₁ * s₁ ^ 2 = r * s₁ ^ 3 - L := by
    have h4 : L / (s₁ ^ 2 * s₁) * (s₁ ^ 2 * s₁) = L := div_mul_cancel₀ _ (by positivity)
    calc (r - L / (s₁ ^ 2 * s₁)) * s₁ * s₁ ^ 2
        = r * s₁ ^ 3 - L / (s₁ ^ 2 * s₁) * (s₁ ^ 2 * s₁) := by ring
      _ = r * s₁ ^ 3 - L := by rw [h4]
  have hX : r * s / 2 ≤ (r - L / (s₁ ^ 2 * s₁)) * s₁ := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hs₁ 2)
    rw [h3]
    exact hfinal
  calc 2 / ((r - L / (s₁ ^ 2 * s₁)) * s₁)
      ≤ 2 / (r * s / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hX
    _ = 4 / (r * s) := by
        rw [div_div_eq_mul_div]
        norm_num

/-- **Breakdown in ratio form, with a condition in the mean in time.** Consider the dyadic
model with shell ratio `lam > 1`, dissipation coefficients `ν θ ^ j`, `ν ≥ 0`, `θ ≥ 0`, and a
force `g` with `g_j (t) ≥ 0` on `(0, T)`. Let `1 < w < lam²` and let `ν = 0` or `θ³ w < lam²`.
Let `a` be a family of functions that are continuous on `[0, T]`, satisfy the equations
`a_j' = field lam θ ν a j + g_j` on `(0, T)`, are nonnegative on `[0, T]`, and whose cubic terms
have time integrals `∫ t in 0..T, (lam w) ^ j a_j (t)³` that tend to zero as `j → ∞`. If
`H₀ = ∑ j < N₀, w ^ j a_j (0)² > M²` with `M = bound lam w θ ν`, then `T < horizon lam w H₀`.
Nothing but the sign is asked of the force. This is a statement about every such family.

Why it matters: with `θ = lam ^ (2 α)` and `w = lam ^ (2 γ)` this is
`IsSolution.lt_lifespanBound_of_integral`, from which the breakdown theorems of
`NavierStokes.Relax.Dyadic.Breakdown` follow. It is conditional: it bounds the time of
existence of every such family and constructs none.
Proof idea: the proof follows Cheskidov's, with finite sums. It
integrates `lyapunov_ineq` in time: `H = lyap lam w a N` satisfies
`H (t) ≥ W (t) := s₁² + ∫ τ in 0..t, (k H √H - K)` for a suitable `s₁² < H₀` and for `N` so
large that the time integral of the boundary terms is at most `H₀ - s₁²`, and `W` satisfies
`W' ≥ k W √W - K`, so that `lt_of_three_halves_growth` applies to `W`. The force only
increases the derivative of `H`. -/
@[answers unforced : all]
theorem lt_horizon_of_integral {lam w θ ν T : ℝ} {g a : ℕ → ℝ → ℝ} {N₀ : ℕ} (hlam : 1 < lam)
    (hw : 1 < w) (hw2 : w < lam ^ 2) (hθ : 0 ≤ θ) (hν : 0 ≤ ν)
    (hq : ν = 0 ∨ θ ^ 3 * w < lam ^ 2) (hc : ∀ j, ContinuousOn (a j) (Icc 0 T))
    (hd : ∀ j, ∀ t ∈ Ioo 0 T, HasDerivAt (a j) (field lam θ ν a j t + g j t) t)
    (hg : ∀ j, ∀ t ∈ Ioo 0 T, 0 ≤ g j t) (hpos : ∀ t ∈ Icc 0 T, ∀ j, 0 ≤ a j t)
    (htail : ∀ ε > 0, ∃ J : ℕ, ∀ j, J ≤ j → ∫ t in (0 : ℝ)..T, cubic lam w a j t ≤ ε)
    (hbig : bound lam w θ ν ^ 2 < ∑ j ∈ Finset.range N₀, w ^ j * a j 0 ^ 2) :
    T < horizon lam w (∑ j ∈ Finset.range N₀, w ^ j * a j 0 ^ 2) := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  have hw0 : 0 < w := one_pos.trans hw
  have hrate := rate_pos hlam0 hw hw2
  have hloss := loss_nonneg hlam0 hw hθ hν hq
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ j ∈ Finset.range N₀, w ^ j * a j 0 ^ 2 := ⟨_, rfl⟩
  rw [← hSdef] at hbig ⊢
  have hS0 : 0 < S := (sq_nonneg _).trans_lt hbig
  rcases le_or_gt T 0 with hT | hT
  · exact hT.trans_lt (div_pos four_pos (mul_pos hrate (Real.sqrt_pos.mpr hS0)))
  have hT0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hE := edge_pos hlam0 hw
  -- the size `s₁² < S` from which the comparison function starts
  have h2K := two_mul_loss_lt hrate hloss hbig
  obtain ⟨s, hsdef⟩ : ∃ s, s = √S := ⟨_, rfl⟩
  have hs : 0 < s := by
    rw [hsdef]
    exact Real.sqrt_pos.mpr hS0
  have hs2 : s ^ 2 = S := by
    rw [hsdef]
    exact Real.sq_sqrt hS0.le
  rw [← hsdef, ← hs2] at h2K
  have hks : 0 < rate lam w * s ^ 3 := by positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = (rate lam w * s ^ 3 - 2 * loss lam w θ ν) /
      (4 * (rate lam w * s ^ 3)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact div_pos (by linarith) (by positivity)
  have hδK : δ * (4 * (rate lam w * s ^ 3)) = rate lam w * s ^ 3 - 2 * loss lam w θ ν := by
    rw [hδdef]
    exact div_mul_cancel₀ _ (by positivity)
  have hδ1 : δ ≤ 1 / 4 := by
    rw [hδdef, div_le_iff₀ (by positivity)]
    linarith
  have hδ2 : δ * δ ≤ δ * (1 / 4) := mul_le_mul_of_nonneg_left hδ1 hδ0.le
  obtain ⟨s₁, hs₁def⟩ : ∃ s₁, s₁ = (1 - δ) * s := ⟨_, rfl⟩
  have hs₁ : 0 < s₁ := by
    rw [hs₁def]
    exact mul_pos (by linarith) hs
  have hs₁S : s₁ ^ 2 < S := by
    have h1 : 0 < s ^ 2 * (δ * (2 - δ)) := mul_pos (pow_pos hs 2) (mul_pos hδ0 (by linarith))
    rw [hs₁def, ← hs2]
    linarith
  have hK₁ : 2 * loss lam w θ ν < rate lam w * s₁ ^ 3 := by
    have h1 : 0 < rate lam w * s ^ 3 * (δ * (1 + 3 * δ - δ ^ 2)) :=
      mul_pos hks (mul_pos hδ0 (by linarith))
    rw [hs₁def]
    linarith
  have hfinal : rate lam w * s / 2 * s₁ ^ 2 ≤ rate lam w * s₁ ^ 3 - loss lam w θ ν := by
    have h1 : 0 ≤ rate lam w * s ^ 3 / 2 * (δ ^ 2 * (5 - 2 * δ)) :=
      mul_nonneg (by positivity) (mul_nonneg (sq_nonneg δ) (by linarith))
    rw [hs₁def]
    linarith
  have hSS : 0 < S - s₁ ^ 2 := sub_pos.mpr hs₁S
  -- the truncation index and the functions of time
  obtain ⟨J, hJ⟩ := htail ((S - s₁ ^ 2) / (3 * edge lam w)) (by positivity)
  obtain ⟨y, hy⟩ : ∃ y : ℝ → ℝ, y = lyap lam w a (J + N₀ + 1) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = lyapDeriv lam w θ ν a (J + N₀ + 1) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, ∀ t, β t = edge lam w * (cubic lam w a (J + N₀) t +
      cubic lam w a (J + N₀ + 1) t + cubic lam w a (J + N₀ + 2) t) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ∀ t, ψ t = rate lam w * (y t * √(y t)) - loss lam w θ ν :=
    ⟨_, fun _ ↦ rfl⟩
  have hyc : ContinuousOn y (Icc 0 T) := by
    rw [hy]
    exact continuousOn_lyap hc _
  have hDc : ContinuousOn D (Icc 0 T) := by
    rw [hD]
    exact continuousOn_lyapDeriv hc _
  have hβc : ContinuousOn β (Icc 0 T) := by
    rw [funext hβ]
    exact continuousOn_const.mul (((continuousOn_cubic hc _).add (continuousOn_cubic hc _)).add
      (continuousOn_cubic hc _))
  have hψc : ContinuousOn ψ (Icc 0 T) := by
    rw [funext hψ]
    exact (continuousOn_const.mul (hyc.mul (Real.continuous_sqrt.comp_continuousOn hyc))).sub
      continuousOn_const
  have hynn : ∀ t ∈ Icc 0 T, 0 ≤ y t := by
    intro t ht
    rw [hy]
    exact lyap_nonneg hlam0 hw (hpos t ht) _
  have hβnn : ∀ t ∈ Icc 0 T, 0 ≤ β t := by
    intro t ht
    rw [hβ]
    have h1 := cubic_nonneg (j := J + N₀) hlam0.le hw0.le (hpos t ht _)
    have h2 := cubic_nonneg (j := J + N₀ + 1) hlam0.le hw0.le (hpos t ht _)
    have h3 := cubic_nonneg (j := J + N₀ + 2) hlam0.le hw0.le (hpos t ht _)
    positivity
  have hineq : ∀ t ∈ Icc 0 T, ψ t - β t ≤ D t := by
    intro t ht
    rw [hψ, hβ, hD, hy]
    exact lyapunov_ineq hlam hw hw2 hθ hν hq (hpos t ht) (J + N₀)
  have hy0 : S ≤ y 0 := by
    rw [hy, hSdef]
    exact sum_le_lyap hlam0 hw (hpos 0 hT0) (by omega)
  -- the time integral of the boundary terms
  have hβT : ∫ τ in (0 : ℝ)..T, β τ ≤ S - s₁ ^ 2 := by
    have hi : ∀ j, IntervalIntegrable (cubic lam w a j) MeasureTheory.volume 0 T := fun j ↦
      (continuousOn_cubic hc j).intervalIntegrable_of_Icc hT.le
    have h1 := hJ (J + N₀) (by omega)
    have h2 := hJ (J + N₀ + 1) (by omega)
    have h3 := hJ (J + N₀ + 2) (by omega)
    rw [funext hβ, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hi _).add (hi _)) (hi _),
      intervalIntegral.integral_add (hi _) (hi _)]
    calc edge lam w * ((∫ τ in (0 : ℝ)..T, cubic lam w a (J + N₀) τ) +
          (∫ τ in (0 : ℝ)..T, cubic lam w a (J + N₀ + 1) τ) +
          ∫ τ in (0 : ℝ)..T, cubic lam w a (J + N₀ + 2) τ)
        ≤ edge lam w * (3 * ((S - s₁ ^ 2) / (3 * edge lam w))) :=
          mul_le_mul_of_nonneg_left (by linarith) hE.le
      _ = (S - s₁ ^ 2) / (3 * edge lam w) * (3 * edge lam w) := by ring
      _ = S - s₁ ^ 2 := div_mul_cancel₀ _ (by positivity)
  -- the Lyapunov function is above `s₁²` plus the integral of `ψ`
  have hkey : ∀ t ∈ Icc 0 T, s₁ ^ 2 + ∫ τ in (0 : ℝ)..t, ψ τ ≤ y t := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hDi : IntervalIntegrable D MeasureTheory.volume 0 t :=
      (hDc.mono hsub).intervalIntegrable_of_Icc ht.1
    have hψi : IntervalIntegrable ψ MeasureTheory.volume 0 t :=
      (hψc.mono hsub).intervalIntegrable_of_Icc ht.1
    have hβi : IntervalIntegrable β MeasureTheory.volume 0 t :=
      (hβc.mono hsub).intervalIntegrable_of_Icc ht.1
    have hβi' : IntervalIntegrable β MeasureTheory.volume t T :=
      (hβc.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
    have hder : ∀ τ ∈ Ioo 0 t, ∃ y', HasDerivAt y y' τ ∧ D τ ≤ y' := fun τ hτ ↦ by
      have hτT : τ ∈ Ioo 0 T := ⟨hτ.1, hτ.2.trans_le ht.2⟩
      rw [hy, hD]
      exact hasDerivAt_lyap hlam0 hw hd _ hτT (fun j ↦ hg j τ hτT)
        (hpos τ (Ioo_subset_Icc_self hτT))
    have hftc : ∫ τ in (0 : ℝ)..t, D τ ≤ y t - y 0 :=
      intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le ht.1 (hyc.mono hsub)
        (g' := deriv y) (fun τ hτ ↦ by
          obtain ⟨y', hy', -⟩ := hder τ hτ
          exact hy'.differentiableAt.hasDerivAt.hasDerivWithinAt)
        (hDc.mono hsub).integrableOn_Icc (fun τ hτ ↦ by
          obtain ⟨y', hy', hle⟩ := hder τ hτ
          rw [hy'.deriv]
          exact hle)
    have hmono : ∫ τ in (0 : ℝ)..t, (ψ τ - β τ) ≤ ∫ τ in (0 : ℝ)..t, D τ :=
      intervalIntegral.integral_mono_on ht.1 (hψi.sub hβi) hDi fun τ hτ ↦ hineq τ (hsub hτ)
    have hsplit : ∫ τ in (0 : ℝ)..t, (ψ τ - β τ) =
        (∫ τ in (0 : ℝ)..t, ψ τ) - ∫ τ in (0 : ℝ)..t, β τ :=
      intervalIntegral.integral_sub hψi hβi
    have hadd := intervalIntegral.integral_add_adjacent_intervals hβi hβi'
    have hrest : 0 ≤ ∫ τ in t..T, β τ :=
      intervalIntegral.integral_nonneg ht.2 fun τ hτ ↦ hβnn τ ⟨ht.1.trans hτ.1, hτ.2⟩
    linarith
  -- the comparison function
  have hclamp : Continuous fun x : ℝ ↦ max 0 (min x T) := by fun_prop
  have hψt : Continuous fun x ↦ ψ (max 0 (min x T)) :=
    hψc.comp_continuous hclamp fun x ↦ ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ,
      ∀ t, W t = s₁ ^ 2 + ∫ τ in (0 : ℝ)..t, ψ (max 0 (min τ T)) := ⟨_, fun _ ↦ rfl⟩
  have hWd : ∀ t, HasDerivAt W (ψ (max 0 (min t T))) t := by
    intro t
    rw [funext hW]
    exact (hψt.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (s₁ ^ 2)
  have hWle : ∀ t ∈ Icc 0 T, W t ≤ y t := by
    intro t ht
    have hcongr : ∫ τ in (0 : ℝ)..t, ψ (max 0 (min τ T)) = ∫ τ in (0 : ℝ)..t, ψ τ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hτ
      simp only [min_eq_left (hτ.2.trans ht.2), max_eq_right hτ.1]
    rw [hW, hcongr]
    exact hkey t ht
  have hWode : ∀ t ∈ Ioo 0 T, ∃ W', HasDerivAt W W' t ∧
      rate lam w * (W t * √(W t)) - loss lam w θ ν ≤ W' := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    refine ⟨_, hWd t, ?_⟩
    rw [min_eq_left ht.2.le, max_eq_right ht.1.le, hψ]
    have h1 := mul_le_mul_of_nonneg_left (mul_sqrt_le_mul_sqrt (hynn t htI) (hWle t htI))
      hrate.le
    linarith
  have hW0 : W 0 = s₁ ^ 2 := by
    rw [hW, intervalIntegral.integral_same, add_zero]
  have h0 : 2 * loss lam w θ ν < rate lam w * (W 0 * √(W 0)) := by
    rw [hW0, Real.sqrt_sq hs₁.le]
    linarith
  have hfin := lt_of_three_halves_growth hrate hloss
    (continuous_iff_continuousAt.mpr fun t ↦ (hWd t).continuousAt).continuousOn hWode h0
  rw [hW0, Real.sqrt_sq hs₁.le] at hfin
  -- the time of the comparison function is at most the horizon of `S`
  refine hfin.trans_le ?_
  unfold horizon
  rw [← hsdef]
  exact two_div_le_horizon hrate hs hs₁ hfinal

end NavierStokes.Dyadic
