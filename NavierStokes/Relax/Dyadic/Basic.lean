/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The dyadic model: solutions and positivity

## Motivation

Question `unforced` (from Hou's second question; thought experiment `relax`): what is known
about breakdown without a force when the nonlinear term and the degree of the dissipation are
changed? The dyadic model of the Navier-Stokes equations is the model equation of this folder
for that question. This module defines the model and proves the general lemmas. They are used
by the results that answer the question: the breakdown theorem
`NavierStokes.Dyadic.IsSolution.lt_lifespanBound` and the statement on small data
`NavierStokes.Dyadic.exists_regular_of_index_ge`.

## The idea

The dyadic model of the Navier-Stokes equations (Katz and Pavlović; Cheskidov) is the infinite
system of ordinary differential equations

`a_j' = -ν lam ^ (2 α j) a_j + lam ^ j a_{j-1}² - lam ^ (j + 1) a_j a_{j+1} + g_j`, `j ≥ 0`,
`a_{-1} = 0`,

for the sizes `a_j (t)` of the shells of a function, with shell ratio `lam`, viscosity `ν`,
dissipation degree `α` and a force `g_j (t)`; the model without force is the case `g = 0`.
This file defines the model, its solutions on a time interval `[0, T]` and a weighted sup bound
for families of functions, and proves a property of solutions with nonnegative data
that does not depend on the degree of the dissipation: for `lam ≥ 0`, nonnegative data stay
nonnegative if the force is nonnegative. The reason is that on each shell the equation gives
`a_j' ≥ -(ν lam ^ (2 α j) + lam ^ (j + 1) a_{j+1}) a_j`, a linear differential inequality, which
keeps the sign. The model has a scaling: the shells from a shell `m` on, moved down and
rescaled, solve the model again, with the inflow from the shell below `m` as an additional
force on shell `0`. Two explicit families solve the model with a nonnegative force. They give
instances for the hypotheses of the breakdown theorems. They are supersolutions of the model
without force and, for a positive amplitude, do not solve it.

The other files of the folder: `NavierStokes.Relax.Dyadic.SmallData` (small data keep a
weighted sup bound), `NavierStokes.Relax.Dyadic.Lyapunov` (the Lyapunov function of Cheskidov
and its inequality) and `NavierStokes.Relax.Dyadic.Breakdown` (for `α < 1 / 3`, no solution
with large nonnegative data keeps a weighted sup bound of a weight `s > (1 + 2 γ) / 3` up to an
explicit time; `γ` is the index of the norm that measures the data).

## Main results

All names are in the namespace `NavierStokes.Dyadic`. All statements are about every solution,
or every family with the stated bound, for all parameters in the stated ranges, except the two
existence statements, whose witnesses are explicit families with a force.

* **definition** `below a j t`: the value `a (j - 1) t` of the shell below shell `j`, and `0`
  for `j = 0`.
* **definition** `rhs lam ν α g a j t`: the right-hand side of the model with the force `g` for
  shell `j` at time `t`.
* **definition** `IsSolution lam ν α g T a`: every `a j` is continuous on `[0, T]` and has the
  derivative `rhs lam ν α g a j t` at every time `t` of `(0, T)`. Nothing is asked of `g`
  directly. Since the equation is asked at every time of `(0, T)`, each `g_j` is a derivative
  on `(0, T)` and has no jump there: forces that are continuous in time are covered, also when
  they are switched on or off continuously; a force with a jump at a time of `(0, T)` is not.
  The model without force is `IsSolution lam ν α 0 T a`.
* **definition** `Regular lam s B T a`: the weighted sup bound `|a j t| ≤ B lam ^ (-s j)` for
  all `j` and all `t` in `[0, T]`. It is a bound on a family of functions, not a notion of
  solution and not a smoothness condition: it gives decay of the weight `s` and of no larger
  weight. It is not the "strong (or regular)" solution of Cheskidov's paper, which is a
  solution whose norm of index `α`, `(∑ lam ^ (2 α j) a_j²)^(1/2)`, is bounded. For `lam > 1`
  and `s > α` a solution with this bound is strong in his sense, because the bound controls the
  norms of every index strictly below `s` (`Regular.sum_sq_le`); a bound for the norm of index
  `α` does not give it.
* **definition** `shift lam α m a`, `shiftForce lam α m g a`: the family
  `b_j (t) = lam ^ ((1 - 2 α) m) a_{m+j} (lam ^ (-2 α m) t)`, the shells from `m` on moved down
  and rescaled, and the force `lam ^ ((1 - 4 α) m) g_{m+j} (lam ^ (-2 α m) t)` of its equations,
  to which the inflow `lam ^ ((2 - 4 α) m) a_{m-1} (lam ^ (-2 α m) t)²` from the shell below
  `m` is added on shell `0`.
* **all** `IsSolution.nonneg`: for `lam ≥ 0`, all real `ν`, `α` and a force with `g_j (t) ≥ 0` on
  `(0, T)`, a solution with nonnegative data is nonnegative on `[0, T]` (Cheskidov,
  Theorem 4.2).
* **general lemma** `Regular.sum_sq_le`, `Regular.integral_norm_cube_le`: for `lam > 1`, a weighted
  sup bound of weight `s` bounds the weighted `ℓ²` norms of every index `σ < s` of the first `N`
  shells, uniformly in `N` and in time, and, for a family continuous on `[0, T]` with `T ≥ 0`,
  the time integrals of their cubes.
* **all** `IsSolution.shift`, `shiftForce_nonneg`: the scaling of the model. For
  `lam > 0`, if `a` solves the model with the force `g` on `[0, T]`, then `shift lam α m a`
  solves it with the same `ν` and `α` and the force `shiftForce lam α m g a` on
  `[0, lam ^ (2 α m) T]`; the shifted force is nonnegative if `g` is.
* **construction** `exists_forced_solution`: for `lam ≥ 1`, `ν ≥ 0`, `s ≥ 1`, `A > 0` and
  `c = e A lam ^ (1 + s)` there are a force `g ≥ 0` and a family with the data
  `a_j (0) = A lam ^ (-s j)` that solves the model with this force on `[0, 1 / c]` and has
  `Regular lam s (e A)`. The proof takes `a_j (t) = A lam ^ (-s j) exp (c t)` and its residual
  as the force. One explicit family for each choice of the parameters; it is a supersolution of
  the model without force, not a solution without force.
* **family** `isSolution_of_const`: a family that is constant in time solves the model on every
  interval with the force that is minus the right-hand side without force.
* **construction** `exists_stationary_solution`: for `lam ≥ 1`, `ν ≥ 0`, `w ≤ 1 / 3` and
  `A ≥ 0` this force is nonnegative for the family `a_j = A lam ^ (-w j)`, which has
  `Regular lam w A` on every interval. One explicit family for each choice of the parameters.
* **general lemma** `exists_shell_of_sum_lt`: nonnegative numbers `d_j` with
  `∑ j < N₀, lam ^ (2 γ' j) d_j² > M² / (1 - lam ^ (-2 (p - γ')))`, `γ' < p`, `lam > 1`, have a
  shell `m < N₀` with `lam ^ (p m) d_m > M`.
* **general lemma** `nonneg_of_neg_mul_le_deriv`: a function `f` continuous on `[0, T]` with
  `f' ≥ -p f` on `(0, T)`, `p` continuous on `[0, T]`, and `f 0 ≥ 0` is nonnegative on `[0, T]`.

## Relations

* Used here: Mathlib only. No module of the tree is imported.
* Inside the module: `IsSolution.nonneg` is `nonneg_of_neg_mul_le_deriv` on each shell.
  `Regular.integral_norm_cube_le` integrates `Regular.sum_sq_le`. `exists_stationary_solution`
  is `isSolution_of_const` for the family `a_j = A lam ^ (-w j)`, with the sign of the force.
* Used later, in `NavierStokes.Relax.Dyadic.Breakdown`: `IsSolution.nonneg` in
  `IsSolution.lt_lifespanBound_of_integral` and in the breakdown theorems derived from it;
  `IsSolution.shift` and `shiftForce_nonneg` in
  `IsSolution.lt_lifespanBound_of_shift_of_norm_integral`; `Regular.integral_norm_cube_le` in
  `IsSolution.lt_lifespanBound_of_shell`; `exists_shell_of_sum_lt` in
  `IsSolution.exists_shell_lt`; `exists_forced_solution` in `exists_forced_above_threshold`;
  `exists_stationary_solution` in `exists_stationary_above_threshold`; `isSolution_of_const` in
  `div_le_threshold`.
* Used later, in `NavierStokes.Relax.Dyadic.SmallData`: `IsSolution.nonneg` and
  `nonneg_of_neg_mul_le_deriv` in `IsSolution.le_of_barrier`, and
  `Regular.integral_norm_cube_le` in `exists_bounded_norm_integral`.
* Used later, in `NavierStokes.Relax.Dyadic.Lyapunov`: `below`, `geom_sum_le`,
  `mul_sqrt_le_mul_sqrt` and `hasDerivAt_sq`.

## What stays open

The existence of solutions without force (Cheskidov, Theorem 4.1): without force no solution
is constructed, so every statement is about the solutions that exist. The energy inequality of
Cheskidov's Theorem 4.2. A coupling constant `κ > 0` in front of the two nonlinear terms is not
carried; it is removed by the substitution `a ↦ κ a`.

## References

* A. Cheskidov, *Blow-up in finite time for the dyadic model of the Navier-Stokes equations*,
  Trans. Amer. Math. Soc. 360 (2008), 5101-5120, arXiv:math/0601074. The system (3.1);
  Theorem 4.1: existence; Theorem 4.2: positivity and the energy inequality. Numbering of
  arXiv:math/0601074v2; the journal version was not consulted.
* N. H. Katz and N. Pavlović, *Finite time blow-up for a dyadic model of the Euler equations*,
  Trans. Amer. Math. Soc. 357 (2005), 695-708.
-/

namespace NavierStokes.Dyadic

open Set

/-! ### Elementary lemmas -/

/-- A partial geometric sum of ratio `0 ≤ q < 1` is at most `1 / (1 - q)`: Mathlib's
`geom_sum_Ico_le_of_lt_one` for the sums over `Finset.range N`. -/
theorem geom_sum_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ j ≤ 1 / (1 - q) := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hq hq1
  rwa [← Finset.range_eq_Ico, pow_zero] at h

/-- If `x ≤ y` and `0 ≤ y`, then `x √x ≤ y √y`. -/
theorem mul_sqrt_le_mul_sqrt {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y) : x * √x ≤ y * √y := by
  rcases le_or_gt x 0 with hx | hx
  · rw [Real.sqrt_eq_zero'.mpr hx, mul_zero]
    exact mul_nonneg hy (Real.sqrt_nonneg _)
  · exact mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) hy

/-- The derivative of a square in the form `2 f f'`: `HasDerivAt.fun_pow` for the exponent
`2`, with the derivative simplified. -/
theorem hasDerivAt_sq {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun u ↦ f u ^ 2) (2 * f t * f') t := by
  simpa using h.fun_pow 2

/-- A function `f` that is continuous on `[0, T]`, has `f 0 ≥ 0` and satisfies `f' ≥ -p f` on
`(0, T)`, for a function `p` continuous on `[0, T]`, is nonnegative on `[0, T]`.

Why it matters: it is the comparison behind the positivity of the shells
(`IsSolution.nonneg`) and behind the invariant region for small data
(`IsSolution.le_of_barrier` in `NavierStokes.Relax.Dyadic.SmallData`).
Proof idea: for a primitive `G` of `p` the function `f exp G` has a nonnegative derivative. So
it is nondecreasing, and it is nonnegative at `0`. -/
theorem nonneg_of_neg_mul_le_deriv {f p : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hp : ContinuousOn p (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, ∃ f', HasDerivAt f f' t ∧ -(p t * f t) ≤ f') (h0 : 0 ≤ f 0) {t : ℝ}
    (ht : t ∈ Icc 0 T) : 0 ≤ f t := by
  have hT : (0 : ℝ) ≤ T := ht.1.trans ht.2
  -- a primitive `G` of `p`, with `p` extended continuously outside `[0, T]`
  have hc : Continuous fun x : ℝ ↦ max 0 (min x T) := by fun_prop
  have hpc : Continuous fun x ↦ p (max 0 (min x T)) :=
    hp.comp_continuous hc fun x ↦ ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ u, HasDerivAt G (p (max 0 (min u T))) u :=
    ⟨_, fun u ↦ (hpc.integral_hasStrictDerivAt 0 u).hasDerivAt⟩
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun u ↦ (hG u).continuousAt
  -- `f exp G` is continuous on `[0, T]` and has a nonnegative derivative on `(0, T)`
  have hFc : ContinuousOn (fun u ↦ f u * Real.exp (G u)) (Icc 0 T) :=
    hf.mul (Real.continuous_exp.comp hGc).continuousOn
  have hFd : ∀ u ∈ Ioo 0 T,
      ∃ F', HasDerivAt (fun u ↦ f u * Real.exp (G u)) F' u ∧ 0 ≤ F' := by
    intro u hu
    obtain ⟨f', hf', hle⟩ := hd u hu
    have hGu := hG u
    rw [max_eq_right (le_min hu.1.le hT), min_eq_left hu.2.le] at hGu
    refine ⟨_, hf'.fun_mul hGu.exp, ?_⟩
    have h2 : 0 ≤ (f' + p u * f u) * Real.exp (G u) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  -- so `f exp G` is nondecreasing on `[0, T]`, and it is nonnegative at `0`
  have hmono : MonotoneOn (fun u ↦ f u * Real.exp (G u)) (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hFc ?_ ?_
    · rw [interior_Icc]
      intro u hu
      obtain ⟨F', hF', -⟩ := hFd u hu
      exact hF'.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      obtain ⟨F', hF', hle⟩ := hFd u hu
      rw [hF'.deriv]
      exact hle
  have h := hmono (left_mem_Icc.mpr hT) ht ht.1
  have h1 : 0 ≤ f t * Real.exp (G t) := (mul_nonneg h0 (Real.exp_pos _).le).trans h
  exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp h1

/-- A datum that is large in a weighted norm of an index `γ'` below `p` has a large shell in
the weight `p`: for `lam > 1`, `γ' < p`, every real `M` and nonnegative `d_j`, if
`∑ j < N₀, lam ^ (2 γ' j) d_j² > M² / (1 - lam ^ (-2 (p - γ')))`, then some shell `m < N₀` has
`lam ^ (p m) d_m > M`.

Why it matters: it turns "the datum is large in a norm of index `γ'`" into "one shell is large
in the weight `p`". With `p = 1 - 2 α` this is the hypothesis of the breakdown from one shell
(`IsSolution.exists_shell_lt` in `NavierStokes.Relax.Dyadic.Breakdown`).
Proof idea: otherwise the term of shell `j` is at most `M² lam ^ (-2 (p - γ') j)`, and the sum
is at most `M²` times a geometric series. -/
theorem exists_shell_of_sum_lt {lam p γ' M : ℝ} {d : ℕ → ℝ} {N₀ : ℕ} (hlam : 1 < lam)
    (hγ' : γ' < p) (hd : ∀ j, 0 ≤ d j)
    (hbig : M ^ 2 / (1 - lam ^ (-(2 * (p - γ')))) <
      ∑ j ∈ Finset.range N₀, lam ^ (2 * γ' * (j : ℝ)) * d j ^ 2) :
    ∃ m, m < N₀ ∧ M < lam ^ (p * (m : ℝ)) * d m := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  -- suppose that every shell `j < N₀` has `lam ^ (p j) d_j ≤ M`
  by_contra hne
  push Not at hne
  have hq0 : 0 ≤ lam ^ (-(2 * (p - γ'))) := Real.rpow_nonneg hlam0.le _
  have hq1 : lam ^ (-(2 * (p - γ'))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hlam (by linarith)
  -- then the term of shell `j` is at most `M²` times the `j`-th power of `lam ^ (-2 (p - γ'))`
  have hterm : ∀ j ∈ Finset.range N₀, lam ^ (2 * γ' * (j : ℝ)) * d j ^ 2 ≤
      M ^ 2 * (lam ^ (-(2 * (p - γ')))) ^ j := by
    intro j hj
    have h1 := hne j (Finset.mem_range.mp hj)
    have h2 : 0 ≤ lam ^ (p * (j : ℝ)) * d j :=
      mul_nonneg (Real.rpow_nonneg hlam0.le _) (hd j)
    have h3 : (lam ^ (p * (j : ℝ)) * d j) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h2 h1 2
    have h4 : lam ^ (2 * γ' * (j : ℝ)) =
        (lam ^ (-(2 * (p - γ')))) ^ j * (lam ^ (p * (j : ℝ))) ^ 2 := by
      rw [← Real.rpow_mul_natCast hlam0.le, ← Real.rpow_mul_natCast hlam0.le,
        ← Real.rpow_add hlam0]
      congr 1
      push_cast
      ring
    have h5 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hq0 j)
    calc lam ^ (2 * γ' * (j : ℝ)) * d j ^ 2
        = (lam ^ (-(2 * (p - γ')))) ^ j * (lam ^ (p * (j : ℝ)) * d j) ^ 2 := by
          rw [h4]
          ring
      _ ≤ (lam ^ (-(2 * (p - γ')))) ^ j * M ^ 2 := h5
      _ = M ^ 2 * (lam ^ (-(2 * (p - γ')))) ^ j := by ring
  -- and the sum is at most `M²` times a geometric series, against the hypothesis
  have hsum : ∑ j ∈ Finset.range N₀, lam ^ (2 * γ' * (j : ℝ)) * d j ^ 2 ≤
      M ^ 2 / (1 - lam ^ (-(2 * (p - γ')))) :=
    calc ∑ j ∈ Finset.range N₀, lam ^ (2 * γ' * (j : ℝ)) * d j ^ 2
        ≤ ∑ j ∈ Finset.range N₀, M ^ 2 * (lam ^ (-(2 * (p - γ')))) ^ j :=
          Finset.sum_le_sum hterm
      _ = M ^ 2 * ∑ j ∈ Finset.range N₀, (lam ^ (-(2 * (p - γ')))) ^ j := by
          rw [Finset.mul_sum]
      _ ≤ M ^ 2 * (1 / (1 - lam ^ (-(2 * (p - γ'))))) :=
          mul_le_mul_of_nonneg_left (geom_sum_le hq0 hq1 N₀) (sq_nonneg M)
      _ = M ^ 2 / (1 - lam ^ (-(2 * (p - γ')))) := by rw [mul_one_div]
  linarith

/-! ### The model -/

/-- `below a j t` is the value at time `t` of the shell below shell `j`: `a (j - 1) t` for
`j ≥ 1`, and `0` for `j = 0`. -/
def below (a : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j + 1, t => a j t

/-- There is no shell below shell `0`. -/
@[simp]
theorem below_zero (a : ℕ → ℝ → ℝ) (t : ℝ) : below a 0 t = 0 := rfl

/-- The shell below shell `j + 1` is shell `j`. -/
@[simp]
theorem below_succ (a : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) : below a (j + 1) t = a j t := rfl

/-- The shell below shell `j` of a family of functions continuous on `[0, T]` is continuous. -/
theorem continuousOn_below {T : ℝ} {a : ℕ → ℝ → ℝ} (hc : ∀ j, ContinuousOn (a j) (Icc 0 T))
    (j : ℕ) : ContinuousOn (below a j) (Icc 0 T) := by
  cases j with
  | zero =>
    have h : below a 0 = fun _ ↦ 0 := funext fun _ ↦ rfl
    rw [h]
    exact continuousOn_const
  | succ j =>
    have h : below a (j + 1) = a j := funext fun _ ↦ rfl
    rw [h]
    exact hc j

/-- The right-hand side of the dyadic model with the force `g` for shell `j` at time `t`:
`-ν lam ^ (2 α j) a_j + lam ^ j a_{j-1}² - lam ^ (j + 1) a_j a_{j+1} + g_j (t)`, with
`a_{-1} = 0`. The model without force is the case `g = 0`. -/
noncomputable def rhs (lam ν α : ℝ) (g a : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  -(ν * lam ^ (2 * α * (j : ℝ))) * a j t + lam ^ j * below a j t ^ 2 -
    lam ^ (j + 1) * a j t * a (j + 1) t + g j t

/-- `IsSolution lam ν α g T a`: every shell `a j` is continuous on `[0, T]` and satisfies the
dyadic model with the force `g`, `a_j' = rhs lam ν α g a j`, at every time of `(0, T)`. Nothing
is asked of `g` directly; since the equation holds at every time of `(0, T)`, each `g_j` is a
derivative there and has no jump. The model without force is `IsSolution lam ν α 0 T a`. -/
def IsSolution (lam ν α : ℝ) (g : ℕ → ℝ → ℝ) (T : ℝ) (a : ℕ → ℝ → ℝ) : Prop :=
  ∀ j, ContinuousOn (a j) (Icc 0 T) ∧ ∀ t ∈ Ioo 0 T, HasDerivAt (a j) (rhs lam ν α g a j t) t

/-- `Regular lam s B T a`: the weighted sup bound `|a_j (t)| ≤ B lam ^ (-s j)` for all shells
`j` and all times `t` of `[0, T]`. This is a bound on a family of functions, not a notion of
solution or of smoothness. It is not the "strong (or regular)" solution of Cheskidov's paper,
which is a solution with a bounded norm of index `α`; for `lam > 1` and `s > α` a solution with
this bound is strong in his sense (`Regular.sum_sq_le`), and not conversely. -/
def Regular (lam s B T : ℝ) (a : ℕ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ j : ℕ, |a j t| ≤ B * lam ^ (-(s * (j : ℝ)))

/-- A weighted sup bound of weight `s` bounds the weighted `ℓ²` norms of every smaller index:
for `lam > 1` and `σ < s`, `Regular lam s B T a` gives
`∑ j < N, (lam ^ (σ j) a_j (t))² ≤ B² / (1 - lam ^ (-2 (s - σ)))` for all `N` and all `t` in
`[0, T]`.

Why it matters: a weighted sup bound controls the norms of every smaller index, uniformly in
the number of shells and in time.
Proof idea: the term of shell `j` is at most `B² lam ^ (-2 (s - σ) j)`, the term of a geometric
series. -/
theorem Regular.sum_sq_le {lam s σ B T : ℝ} {a : ℕ → ℝ → ℝ} (hlam : 1 < lam) (hσ : σ < s)
    (h : Regular lam s B T a) {t : ℝ} (ht : t ∈ Icc 0 T) (N : ℕ) :
    ∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2 ≤
      B ^ 2 / (1 - lam ^ (-(2 * (s - σ)))) := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  have hq0 : 0 ≤ lam ^ (-(2 * (s - σ))) := Real.rpow_nonneg hlam0.le _
  have hq1 : lam ^ (-(2 * (s - σ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hlam (by linarith)
  have hterm : ∀ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2 ≤
      B ^ 2 * (lam ^ (-(2 * (s - σ)))) ^ j := by
    intro j _
    have h1 : a j t ^ 2 ≤ (B * lam ^ (-(s * (j : ℝ)))) ^ 2 := by
      rw [← sq_abs (a j t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h t ht j) 2
    have h2 : (lam ^ (σ * (j : ℝ))) ^ 2 * (lam ^ (-(s * (j : ℝ)))) ^ 2 =
        (lam ^ (-(2 * (s - σ)))) ^ j := by
      rw [← mul_pow, ← Real.rpow_add hlam0, ← Real.rpow_mul_natCast hlam0.le,
        ← Real.rpow_mul_natCast hlam0.le]
      congr 1
      push_cast
      ring
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (lam ^ (σ * (j : ℝ))))
    calc (lam ^ (σ * (j : ℝ)) * a j t) ^ 2 = (lam ^ (σ * (j : ℝ))) ^ 2 * a j t ^ 2 := by ring
      _ ≤ (lam ^ (σ * (j : ℝ))) ^ 2 * (B * lam ^ (-(s * (j : ℝ)))) ^ 2 := h3
      _ = B ^ 2 * ((lam ^ (σ * (j : ℝ))) ^ 2 * (lam ^ (-(s * (j : ℝ)))) ^ 2) := by ring
      _ = B ^ 2 * (lam ^ (-(2 * (s - σ)))) ^ j := by rw [h2]
  calc ∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2
      ≤ ∑ j ∈ Finset.range N, B ^ 2 * (lam ^ (-(2 * (s - σ)))) ^ j := Finset.sum_le_sum hterm
    _ = B ^ 2 * ∑ j ∈ Finset.range N, (lam ^ (-(2 * (s - σ)))) ^ j := by rw [Finset.mul_sum]
    _ ≤ B ^ 2 * (1 / (1 - lam ^ (-(2 * (s - σ))))) :=
        mul_le_mul_of_nonneg_left (geom_sum_le hq0 hq1 N) (sq_nonneg B)
    _ = B ^ 2 / (1 - lam ^ (-(2 * (s - σ)))) := by rw [mul_one_div]

/-- For `lam > 1`, `σ < s` and `T ≥ 0`, a family of functions continuous on `[0, T]` with the
weighted sup bound `Regular lam s B T a` has bounded time integrals of the cubes of the norms
of index `σ` of its first `N` shells: with `C = B² / (1 - lam ^ (-2 (s - σ)))`,
`∫ t in 0..T, S_N (t) √(S_N (t)) ≤ T C √C`, `S_N (t) = ∑ j < N, (lam ^ (σ j) a_j (t))²`.

Why it matters: from a weighted sup bound it gives the hypothesis in the mean in time of the
breakdown theorems (`IsSolution.lt_lifespanBound_of_shell` in
`NavierStokes.Relax.Dyadic.Breakdown`).
Proof idea: `Regular.sum_sq_le` bounds the integrand by `C √C` at every time of `[0, T]`. -/
theorem Regular.integral_norm_cube_le {lam s σ B T : ℝ} {a : ℕ → ℝ → ℝ} (hlam : 1 < lam)
    (hσ : σ < s) (hc : ∀ j, ContinuousOn (a j) (Icc 0 T)) (h : Regular lam s B T a)
    (hT : 0 ≤ T) (N : ℕ) :
    ∫ t in (0 : ℝ)..T, (∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2) *
        √(∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2) ≤
      T * (B ^ 2 / (1 - lam ^ (-(2 * (s - σ)))) *
        √(B ^ 2 / (1 - lam ^ (-(2 * (s - σ)))))) := by
  have hq1 : lam ^ (-(2 * (s - σ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hlam (by linarith)
  have hC : 0 ≤ B ^ 2 / (1 - lam ^ (-(2 * (s - σ)))) :=
    div_nonneg (sq_nonneg B) (sub_nonneg.mpr hq1.le)
  have hS : ContinuousOn (fun t ↦ ∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2)
      (Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ ↦ (continuousOn_const.mul (hc j)).pow 2
  have h1 : ∫ t in (0 : ℝ)..T, (∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2) *
        √(∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2) ≤
      ∫ _ in (0 : ℝ)..T, B ^ 2 / (1 - lam ^ (-(2 * (s - σ)))) *
        √(B ^ 2 / (1 - lam ^ (-(2 * (s - σ))))) :=
    intervalIntegral.integral_mono_on hT
      ((hS.mul (Real.continuous_sqrt.comp_continuousOn hS)).intervalIntegrable_of_Icc hT)
      intervalIntegrable_const fun t ht ↦ mul_sqrt_le_mul_sqrt hC (h.sum_sq_le hlam hσ ht N)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  exact h1

/-! ### Positivity -/

/-- **Positivity.** For `lam ≥ 0`, all real `ν`, `α` and a force with `g_j (t) ≥ 0` on
`(0, T)`, a solution of the dyadic model on `[0, T]` whose shells are all nonnegative at time
`0` has nonnegative shells on `[0, T]`.

Why it matters: the breakdown theorems and the invariant region for small data are statements
about nonnegative shells, and they use this sign at every time.
Proof idea: `a_j' ≥ -(ν lam ^ (2 α j) + lam ^ (j + 1) a_{j+1}) a_j`, because the inflow
`lam ^ j a_{j-1}²` and the force are nonnegative. So `nonneg_of_neg_mul_le_deriv` applies on
each shell. -/
theorem IsSolution.nonneg {lam ν α T : ℝ} {g a : ℕ → ℝ → ℝ} (hlam : 0 ≤ lam)
    (hg : ∀ j, ∀ t ∈ Ioo 0 T, 0 ≤ g j t) (ha : IsSolution lam ν α g T a)
    (h0 : ∀ j, 0 ≤ a j 0) {t : ℝ} (ht : t ∈ Icc 0 T) (j : ℕ) : 0 ≤ a j t := by
  refine nonneg_of_neg_mul_le_deriv
    (p := fun u ↦ ν * lam ^ (2 * α * (j : ℝ)) + lam ^ (j + 1) * a (j + 1) u) (ha j).1
    (continuousOn_const.add (continuousOn_const.mul (ha (j + 1)).1)) (fun u hu ↦ ?_) (h0 j) ht
  refine ⟨_, (ha j).2 u hu, ?_⟩
  have h : 0 ≤ lam ^ j * below a j u ^ 2 := by positivity
  rw [rhs]
  linarith [hg j u hu]

/-! ### The shift of the shells -/

/-- The family `a` moved down by `m` shells and rescaled:
`shift lam α m a j t = lam ^ ((1 - 2 α) m) a_{m+j} (lam ^ (-2 α m) t)`. -/
noncomputable def shift (lam α : ℝ) (m : ℕ) (a : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  lam ^ ((1 - 2 * α) * (m : ℝ)) * a (m + j) (lam ^ (-(2 * α * (m : ℝ))) * t)

/-- The force of the shifted family: `lam ^ ((1 - 4 α) m) g_{m+j} (lam ^ (-2 α m) t)`, plus on
shell `0` the inflow `lam ^ ((2 - 4 α) m) a_{m-1} (lam ^ (-2 α m) t)²` from the shell below
shell `m` (no inflow for `m = 0`). -/
noncomputable def shiftForce (lam α : ℝ) (m : ℕ) (g a : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => lam ^ ((1 - 4 * α) * (m : ℝ)) * (g m (lam ^ (-(2 * α * (m : ℝ))) * t) +
      lam ^ m * below a m (lam ^ (-(2 * α * (m : ℝ))) * t) ^ 2)
  | j + 1, t => lam ^ ((1 - 4 * α) * (m : ℝ)) *
      g (m + (j + 1)) (lam ^ (-(2 * α * (m : ℝ))) * t)

/-- The shifted force on shell `0`. -/
theorem shiftForce_zero (lam α : ℝ) (m : ℕ) (g a : ℕ → ℝ → ℝ) (t : ℝ) :
    shiftForce lam α m g a 0 t = lam ^ ((1 - 4 * α) * (m : ℝ)) *
      (g m (lam ^ (-(2 * α * (m : ℝ))) * t) +
        lam ^ m * below a m (lam ^ (-(2 * α * (m : ℝ))) * t) ^ 2) := rfl

/-- The shifted force on shell `j + 1`. -/
theorem shiftForce_succ (lam α : ℝ) (m : ℕ) (g a : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :
    shiftForce lam α m g a (j + 1) t = lam ^ ((1 - 4 * α) * (m : ℝ)) *
      g (m + (j + 1)) (lam ^ (-(2 * α * (m : ℝ))) * t) := rfl

/-- The shifted force is nonnegative at a time `t` if `lam > 0` and the force is nonnegative on
the shells from `m` on at the time `lam ^ (-2 α m) t`.

Why it matters: the shift of a solution whose force is nonnegative on the shells from `m` on
has a nonnegative force, so the breakdown theorems apply to it.
Proof idea: both terms of the shifted force are nonnegative: the rescaled force, and on shell
`0` the square of the shell below `m`. -/
theorem shiftForce_nonneg {lam α t : ℝ} {m : ℕ} {g a : ℕ → ℝ → ℝ} (hlam : 0 < lam)
    (hg : ∀ j, 0 ≤ g (m + j) (lam ^ (-(2 * α * (m : ℝ))) * t)) (j : ℕ) :
    0 ≤ shiftForce lam α m g a j t := by
  have hρ : 0 ≤ lam ^ ((1 - 4 * α) * (m : ℝ)) := Real.rpow_nonneg hlam.le _
  cases j with
  | zero =>
    rw [shiftForce_zero]
    have h := hg 0
    rw [Nat.add_zero] at h
    positivity
  | succ j =>
    rw [shiftForce_succ]
    exact mul_nonneg hρ (hg (j + 1))

/-- For `lam > 0` the rescaled time `lam ^ (-2 α m) t` of a time `t` of
`[0, lam ^ (2 α m) T]` is in `[0, T]`. -/
theorem shift_time_mem_Icc {lam α T t : ℝ} (hlam : 0 < lam) (m : ℕ)
    (ht : t ∈ Icc 0 (lam ^ (2 * α * (m : ℝ)) * T)) :
    lam ^ (-(2 * α * (m : ℝ))) * t ∈ Icc 0 T := by
  have hμ0 : 0 < lam ^ (-(2 * α * (m : ℝ))) := Real.rpow_pos_of_pos hlam _
  refine ⟨mul_nonneg hμ0.le ht.1, ?_⟩
  have h := mul_le_mul_of_nonneg_left ht.2 hμ0.le
  rwa [← mul_assoc, ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero, one_mul] at h

/-- For `lam > 0` the rescaled time `lam ^ (-2 α m) t` of a time `t` of
`(0, lam ^ (2 α m) T)` is in `(0, T)`. -/
theorem shift_time_mem_Ioo {lam α T t : ℝ} (hlam : 0 < lam) (m : ℕ)
    (ht : t ∈ Ioo 0 (lam ^ (2 * α * (m : ℝ)) * T)) :
    lam ^ (-(2 * α * (m : ℝ))) * t ∈ Ioo 0 T := by
  have hμ0 : 0 < lam ^ (-(2 * α * (m : ℝ))) := Real.rpow_pos_of_pos hlam _
  refine ⟨mul_pos hμ0 ht.1, ?_⟩
  have h := mul_lt_mul_of_pos_left ht.2 hμ0
  rwa [← mul_assoc, ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero, one_mul] at h

/-- The right-hand side of the model for the shifted family and the shifted force is the
right-hand side for the family itself, rescaled. -/
private theorem rhs_shift {lam : ℝ} (hlam : 0 < lam) (ν α : ℝ) (m : ℕ) (g a : ℕ → ℝ → ℝ)
    (j : ℕ) (t : ℝ) :
    rhs lam ν α (shiftForce lam α m g a) (shift lam α m a) j t =
      lam ^ ((1 - 2 * α) * (m : ℝ)) *
        (rhs lam ν α g a (m + j) (lam ^ (-(2 * α * (m : ℝ))) * t) *
          lam ^ (-(2 * α * (m : ℝ)))) := by
  have hP : lam ^ (-(2 * α * (m : ℝ))) * lam ^ (2 * α * ((m + j : ℕ) : ℝ)) =
      lam ^ (2 * α * (j : ℝ)) := by
    rw [← Real.rpow_add hlam]
    congr 1
    push_cast
    ring
  have hκ : lam ^ (-(2 * α * (m : ℝ))) * lam ^ m = lam ^ ((1 - 2 * α) * (m : ℝ)) := by
    rw [← Real.rpow_natCast lam m, ← Real.rpow_add hlam]
    congr 1
    ring
  have hρ : lam ^ ((1 - 4 * α) * (m : ℝ)) =
      lam ^ ((1 - 2 * α) * (m : ℝ)) * lam ^ (-(2 * α * (m : ℝ))) := by
    rw [← Real.rpow_add hlam]
    congr 1
    ring
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = lam ^ (-(2 * α * (m : ℝ))) := ⟨_, rfl⟩
  obtain ⟨κ, hκ'⟩ : ∃ κ, κ = lam ^ ((1 - 2 * α) * (m : ℝ)) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ'⟩ : ∃ ρ, ρ = lam ^ ((1 - 4 * α) * (m : ℝ)) := ⟨_, rfl⟩
  rw [← hμ, ← hκ'] at hκ
  rw [← hμ, ← hκ', ← hρ'] at hρ
  rw [← hμ] at hP
  cases j with
  | zero =>
    rw [rhs, rhs, below_zero, shiftForce_zero, shift, shift, ← hμ, ← hκ', ← hρ', hρ, ← hP,
      ← hκ]
    simp only [Nat.add_zero, Nat.zero_add]
    ring
  | succ i =>
    have hb : below a (m + (i + 1)) (μ * t) = a (m + i) (μ * t) := rfl
    rw [rhs, rhs, below_succ, shiftForce_succ, shift, shift, shift, ← hμ, ← hκ', ← hρ', hρ,
      ← hP, ← hκ, hb, ← Nat.add_assoc m (i + 1) 1]
    ring

/-- The shells of the shift of a family of functions continuous on `[0, T]` are continuous on
`[0, lam ^ (2 α m) T]`, for `lam > 0`. -/
theorem continuousOn_shift {lam α T : ℝ} {a : ℕ → ℝ → ℝ} (hlam : 0 < lam)
    (hc : ∀ j, ContinuousOn (a j) (Icc 0 T)) (m j : ℕ) :
    ContinuousOn (shift lam α m a j) (Icc 0 (lam ^ (2 * α * (m : ℝ)) * T)) := by
  have hf : shift lam α m a j = fun t ↦ lam ^ ((1 - 2 * α) * (m : ℝ)) *
      a (m + j) (lam ^ (-(2 * α * (m : ℝ))) * t) := funext fun _ ↦ rfl
  rw [hf]
  exact continuousOn_const.mul ((hc (m + j)).comp
    (continuous_const.mul continuous_id').continuousOn fun t ht ↦ shift_time_mem_Icc hlam m ht)

/-- **The shift of a solution is a solution.** For `lam > 0`, if `a` solves the dyadic model
with the force `g` on `[0, T]`, then the family `shift lam α m a`,
`b_j (t) = lam ^ ((1 - 2 α) m) a_{m+j} (lam ^ (-2 α m) t)`, solves the model with the same
`ν` and `α` on `[0, lam ^ (2 α m) T]` with the force `shiftForce lam α m g a`: the force of
`a`, moved and rescaled, plus on shell `0` the inflow from the shell below shell `m`.

Why it matters: it is the scaling of the model. It leaves the weight `1 - 2 α` invariant, and
it moves the breakdown theorem from the shells `0, 1, …` to the shells `m, m + 1, …`
(`IsSolution.lt_lifespanBound_of_shift_of_norm_integral` in
`NavierStokes.Relax.Dyadic.Breakdown`).
Proof idea: the chain rule, and the identity `rhs_shift` between the right-hand side for the
shifted family and the right-hand side for the family itself. -/
theorem IsSolution.shift {lam ν α T : ℝ} {g a : ℕ → ℝ → ℝ} (hlam : 0 < lam)
    (ha : IsSolution lam ν α g T a) (m : ℕ) :
    IsSolution lam ν α (shiftForce lam α m g a) (lam ^ (2 * α * (m : ℝ)) * T)
      (Dyadic.shift lam α m a) := by
  intro j
  refine ⟨continuousOn_shift hlam (fun i ↦ (ha i).1) m j, fun t ht ↦ ?_⟩
  have hf : Dyadic.shift lam α m a j = fun t ↦ lam ^ ((1 - 2 * α) * (m : ℝ)) *
      a (m + j) (lam ^ (-(2 * α * (m : ℝ))) * t) := funext fun _ ↦ rfl
  rw [hf]
  have h1 : HasDerivAt (fun t : ℝ ↦ lam ^ (-(2 * α * (m : ℝ))) * t)
      (lam ^ (-(2 * α * (m : ℝ)))) t := by
    simpa using (hasDerivAt_id t).const_mul (lam ^ (-(2 * α * (m : ℝ))))
  have h2 := (((ha (m + j)).2 _ (shift_time_mem_Ioo hlam m ht)).comp t h1).const_mul
    (lam ^ ((1 - 2 * α) * (m : ℝ)))
  rw [rhs_shift hlam]
  exact h2

/-! ### Explicit families with a force -/

/-- **A solution with a nonnegative force and a weighted sup bound, from data of any size.**
Let `lam ≥ 1`, `ν ≥ 0`, `s ≥ 1`, `A > 0`, and `c = e A lam ^ (1 + s)`. There are a force `g`
and a family `a` such that `a` is a solution of the dyadic model with the force `g` on
`[0, 1 / c]`, `g_j (t) ≥ 0` on `(0, 1 / c)`, `a_j (0) = A lam ^ (-s j)`, and
`|a_j (t)| ≤ e A lam ^ (-s j)` on `[0, 1 / c]`. The proof takes
`a_j (t) = A lam ^ (-s j) exp (c t)` and, as the force, the residual of the equations without
force. Under the parameter conditions of `IsSolution.lt_lifespanBound` (`lam > 1`,
`0 < γ < 1`, and `ν = 0` or `γ < 1 - 3 α`) the choice `A > threshold lam ν α γ` and `N₀ = 1`
gives `H₀ = A² > M²`, and `s ≥ 1 > (1 + 2 γ) / 3`; with `T = 1 / c > 0` this is an instance of
all premises of that result (`exists_forced_above_threshold` in
`NavierStokes.Relax.Dyadic.Breakdown`). The family is a supersolution of the model without
force; it is not a solution without force. This is one explicit family for each choice of
the parameters.

Why it matters: the premises of the breakdown theorem hold together, for a family with a force
on an interval of positive length. So that theorem is not empty.
Proof idea: for `a_j (t) = A lam ^ (-s j) exp (c t)` the inflow `lam ^ j a_{j-1}²` is at most
`c a_j` on `[0, 1 / c]`, because `s ≥ 1` and `exp (c t) ≤ e` there. So the residual of the
equations without force, which is taken as the force, is nonnegative. -/
theorem exists_forced_solution {lam ν α s A : ℝ} (hlam : 1 ≤ lam) (hν : 0 ≤ ν) (hs : 1 ≤ s)
    (hA : 0 < A) :
    ∃ g a : ℕ → ℝ → ℝ,
      IsSolution lam ν α g (1 / (Real.exp 1 * A * lam ^ (1 + s))) a ∧
      (∀ j, ∀ t ∈ Ioo 0 (1 / (Real.exp 1 * A * lam ^ (1 + s))), 0 ≤ g j t) ∧
      (∀ j, a j 0 = A * lam ^ (-(s * (j : ℝ)))) ∧
      Regular lam s (Real.exp 1 * A) (1 / (Real.exp 1 * A * lam ^ (1 + s))) a := by
  have hlam0 : 0 < lam := one_pos.trans_le hlam
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp 1 * A * lam ^ (1 + s) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact mul_pos (mul_pos (Real.exp_pos 1) hA) (Real.rpow_pos_of_pos hlam0 _)
  rw [← hc]
  -- the family `a_j (t) = A lam ^ (-s j) exp (c t)` and, as the force, its residual
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ → ℝ,
      ∀ j t, a j t = A * lam ^ (-(s * (j : ℝ))) * Real.exp (c * t) := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ → ℝ, ∀ j t, g j t = c * a j t -
      (-(ν * lam ^ (2 * α * (j : ℝ))) * a j t + lam ^ j * below a j t ^ 2 -
        lam ^ (j + 1) * a j t * a (j + 1) t) := ⟨_, fun _ _ ↦ rfl⟩
  have hapos : ∀ j t, 0 < a j t := by
    intro j t
    rw [ha]
    exact mul_pos (mul_pos hA (Real.rpow_pos_of_pos hlam0 _)) (Real.exp_pos _)
  -- on `[0, 1 / c]` the factor `exp (c t)` is at most `e`
  have hE : ∀ t ∈ Icc 0 (1 / c), Real.exp (c * t) ≤ Real.exp 1 := by
    intro t ht
    have h1 := mul_le_mul_of_nonneg_left ht.2 hc0.le
    rw [mul_one_div_cancel hc0.ne'] at h1
    exact Real.exp_le_exp.mpr h1
  refine ⟨g, a, fun j ↦ ⟨?_, fun t _ ↦ ?_⟩, fun j t ht ↦ ?_, fun j ↦ ?_, fun t ht j ↦ ?_⟩
  -- the shells are continuous
  · rw [funext (ha j)]
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id'))).continuousOn
  -- the equation: with this force the right-hand side of shell `j` is `c a_j`
  · have h2 : HasDerivAt (fun t : ℝ ↦ c * t) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h1 : HasDerivAt (fun t ↦ A * lam ^ (-(s * (j : ℝ))) * Real.exp (c * t))
        (A * lam ^ (-(s * (j : ℝ))) * (Real.exp (c * t) * c)) t := h2.exp.const_mul _
    have key : rhs lam ν α g a j t = c * a j t := by
      rw [rhs, hg]
      ring
    rw [funext (ha j), key, ha]
    convert h1 using 1
    ring
  -- the force is nonnegative: the inflow `lam ^ j a_{j-1}²` is at most `c a_j`
  · have htI := Ioo_subset_Icc_self ht
    have h2 : 0 ≤ ν * lam ^ (2 * α * (j : ℝ)) * a j t :=
      mul_nonneg (mul_nonneg hν (Real.rpow_nonneg hlam0.le _)) (hapos j t).le
    have h3 : 0 ≤ lam ^ (j + 1) * a j t * a (j + 1) t :=
      mul_nonneg (mul_nonneg (pow_nonneg hlam0.le _) (hapos j t).le) (hapos (j + 1) t).le
    have h4 : lam ^ j * below a j t ^ 2 ≤ c * a j t := by
      cases j with
      | zero =>
        rw [below_zero]
        have h5 := mul_nonneg hc0.le (hapos 0 t).le
        linarith
      | succ i =>
        have hexp : ((i + 1 : ℕ) : ℝ) + -(s * (i : ℝ)) * ((2 : ℕ) : ℝ) ≤
            1 + s + -(s * ((i + 1 : ℕ) : ℝ)) := by
          push_cast
          linarith [mul_nonneg (sub_nonneg.mpr hs) (Nat.cast_nonneg (α := ℝ) i)]
        have hpow : lam ^ (i + 1) * (lam ^ (-(s * (i : ℝ)))) ^ 2 ≤
            lam ^ (1 + s) * lam ^ (-(s * ((i + 1 : ℕ) : ℝ))) := by
          rw [← Real.rpow_natCast lam (i + 1),
            ← Real.rpow_mul_natCast hlam0.le (-(s * (i : ℝ))) 2, ← Real.rpow_add hlam0,
            ← Real.rpow_add hlam0]
          exact Real.rpow_le_rpow_of_exponent_le hlam hexp
        have hY : 0 ≤ lam ^ (1 + s) * lam ^ (-(s * ((i + 1 : ℕ) : ℝ))) :=
          mul_nonneg (Real.rpow_nonneg hlam0.le _) (Real.rpow_nonneg hlam0.le _)
        obtain ⟨E, hEd⟩ : ∃ E, E = Real.exp (c * t) := ⟨_, rfl⟩
        have hEp : 0 < E := by
          rw [hEd]
          exact Real.exp_pos _
        have hEle : E ≤ Real.exp 1 := by
          rw [hEd]
          exact hE t htI
        have h5 := mul_le_mul_of_nonneg_left hpow (mul_nonneg (sq_nonneg A) (sq_nonneg E))
        have h6 := mul_le_mul_of_nonneg_left hEle
          (mul_nonneg (mul_nonneg (sq_nonneg A) hEp.le) hY)
        rw [below_succ, ha, ha, ← hEd, hc]
        linarith
    rw [hg]
    linarith
  -- the data, and the weighted sup bound with the constant `e A`
  · rw [ha, mul_zero, Real.exp_zero, mul_one]
  · rw [abs_of_pos (hapos j t), ha]
    have h1 := mul_le_mul_of_nonneg_left (hE t ht)
      (mul_nonneg hA.le (Real.rpow_nonneg hlam0.le (-(s * (j : ℝ)))))
    linarith

/-- **A family that is constant in time solves the model with the force that balances it.**
For all parameters, every `T` and every family `a` with `a_j (t) = a_j (0)` for all `j` and
`t`, the family is a solution of the dyadic model on `[0, T]` with the force
`g_j = -rhs lam ν α 0 a j`, which is minus the right-hand side of the model without force.
Nothing is said about the sign of this force.

Why it matters: it gives the stationary solutions with a force that are used as instances
(`exists_stationary_solution`) and for the lower bound of the threshold (`div_le_threshold` in
`NavierStokes.Relax.Dyadic.Breakdown`).
Proof idea: with this force the right-hand side of the model vanishes, and a constant has
derivative zero. -/
theorem isSolution_of_const {a : ℕ → ℝ → ℝ} (lam ν α T : ℝ) (h : ∀ j t, a j t = a j 0) :
    IsSolution lam ν α (fun j t ↦ -rhs lam ν α 0 a j t) T a := by
  intro j
  have hf : a j = fun _ ↦ a j 0 := funext (h j)
  refine ⟨?_, fun t _ ↦ ?_⟩
  · rw [hf]
    exact continuousOn_const
  · have key : rhs lam ν α (fun j t ↦ -rhs lam ν α 0 a j t) a j t = 0 := by
      simp only [rhs, Pi.zero_apply]
      ring
    rw [key, hf]
    exact hasDerivAt_const t (a j 0)

/-- **A stationary solution with a nonnegative force and a weighted sup bound of a weight at
most `1 / 3`, from data of any size.** Let `lam ≥ 1`, `ν ≥ 0`, `w ≤ 1 / 3` and `A ≥ 0`. There
are a force `g` with `g_j (t) ≥ 0` for all `j` and `t` and a family `a`, with
`a_j (t) = A lam ^ (-w j)` for all `t`, such that `a` is a solution of the dyadic model with
the force `g` on `[0, T]` for every `T`, and `|a_j (t)| ≤ A lam ^ (-w j)`. The force is minus
the right-hand side of the model without force (`isSolution_of_const`); it is nonnegative
because for `w ≤ 1 / 3` the transport out of each shell `j ≥ 1` is at least the transport into
it. The statement gives the sign of the force; its values at `t > 0` follow from the equation,
by hand: for `w = 1 / 3` the two transports are equal, and the force is
`ν A lam ^ ((2 α - 1 / 3) j)` on the shells `j ≥ 1` and `ν A + lam ^ (2 / 3) A²` on shell `0`; so
for `ν = 0` it acts on shell `0` only, and for `ν > 0`, `lam > 1`, `A > 0` it is square summable
in `j` only if `α < 1 / 6`. For `w < 1 / 3`, `lam > 1` and `A > 0` the force grows at least like
`lam ^ ((1 - 2 w) j)`. The family is a supersolution of the model without force; for `A > 0` it
is not a solution without force. One explicit family for each choice of the parameters.

Why it matters: with a force, every premise of the breakdown theorem except the condition on
the weight holds for all time (`exists_stationary_above_threshold` in
`NavierStokes.Relax.Dyadic.Breakdown`). So, with a force, that condition cannot be weakened to
`s ≥ 1 / 3`.
Proof idea: `isSolution_of_const` for `a_j = A lam ^ (-w j)`. For `w ≤ 1 / 3` the inflow
`lam ^ j a_{j-1}²` is at most the outflow `lam ^ (j + 1) a_j a_{j+1}`, so the force is
nonnegative. -/
theorem exists_stationary_solution {lam ν α w A : ℝ} (hlam : 1 ≤ lam) (hν : 0 ≤ ν)
    (hw : w ≤ 1 / 3) (hA : 0 ≤ A) :
    ∃ g a : ℕ → ℝ → ℝ, (∀ T, IsSolution lam ν α g T a) ∧ (∀ j t, 0 ≤ g j t) ∧
      (∀ j t, a j t = A * lam ^ (-(w * (j : ℝ)))) ∧ ∀ T, Regular lam w A T a := by
  have hlam0 : 0 < lam := one_pos.trans_le hlam
  -- the stationary family `a_j = A lam ^ (-w j)`, which is nonnegative
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ → ℝ, ∀ j t, a j t = A * lam ^ (-(w * (j : ℝ))) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hanon : ∀ j t, 0 ≤ a j t := by
    intro j t
    rw [ha]
    exact mul_nonneg hA (Real.rpow_nonneg hlam0.le _)
  refine ⟨fun j t ↦ -rhs lam ν α 0 a j t, a,
    fun T ↦ isSolution_of_const lam ν α T fun j t ↦ by rw [ha, ha], fun j t ↦ ?_, ha,
    fun T t _ j ↦ ?_⟩
  -- the force is nonnegative: the inflow is at most the outflow, because `w ≤ 1 / 3`
  · have h2 : 0 ≤ ν * lam ^ (2 * α * (j : ℝ)) * a j t :=
      mul_nonneg (mul_nonneg hν (Real.rpow_nonneg hlam0.le _)) (hanon j t)
    have h3 : 0 ≤ lam ^ (j + 1) * a j t * a (j + 1) t :=
      mul_nonneg (mul_nonneg (pow_nonneg hlam0.le _) (hanon j t)) (hanon (j + 1) t)
    have h4 : lam ^ j * below a j t ^ 2 ≤ lam ^ (j + 1) * a j t * a (j + 1) t := by
      cases j with
      | zero =>
        rw [below_zero]
        linarith
      | succ i =>
        have hexp : ((i + 1 : ℕ) : ℝ) + -(w * (i : ℝ)) * ((2 : ℕ) : ℝ) ≤
            ((i + 1 + 1 : ℕ) : ℝ) + -(w * ((i + 1 : ℕ) : ℝ)) +
              -(w * ((i + 1 + 1 : ℕ) : ℝ)) := by
          push_cast
          linarith
        have hpow : lam ^ (i + 1) * (lam ^ (-(w * (i : ℝ)))) ^ 2 ≤
            lam ^ (i + 1 + 1) * lam ^ (-(w * ((i + 1 : ℕ) : ℝ))) *
              lam ^ (-(w * ((i + 1 + 1 : ℕ) : ℝ))) := by
          rw [← Real.rpow_natCast lam (i + 1), ← Real.rpow_natCast lam (i + 1 + 1),
            ← Real.rpow_mul_natCast hlam0.le (-(w * (i : ℝ))) 2, ← Real.rpow_add hlam0,
            ← Real.rpow_add hlam0, ← Real.rpow_add hlam0]
          exact Real.rpow_le_rpow_of_exponent_le hlam hexp
        have h5 := mul_le_mul_of_nonneg_left hpow (sq_nonneg A)
        rw [below_succ, ha, ha, ha]
        linarith
    change 0 ≤ -rhs lam ν α 0 a j t
    rw [rhs, Pi.zero_apply, Pi.zero_apply]
    linarith
  · rw [abs_of_nonneg (hanon j t), ha]

end NavierStokes.Dyadic
