/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Relax.Dyadic.Lyapunov
import Questions.NavierStokes

/-!
# The dyadic model: breakdown of weighted sup bounds for large nonnegative data

## Motivation

Question `unforced` (from Hou's second question; thought experiment `relax`): does a model of
the Navier-Stokes equations break down without a force when the nonlinear term is simplified
and the dissipation is weakened? For the dyadic model with dissipation degree `α < 1 / 3` this
module proves a conditional breakdown: no solution with large nonnegative data keeps a
weighted sup bound up to an explicit time. The statements are about a model equation. At the
degree that stands for the Navier-Stokes equations in one calibration, the literature proves
that the model is regular for nonnegative data (see "What stays open").

## The idea

The dyadic model of the Navier-Stokes equations (Katz and Pavlović; Cheskidov) is the infinite
system of ordinary differential equations

`a_j' = -ν lam ^ (2 α j) a_j + lam ^ j a_{j-1}² - lam ^ (j + 1) a_j a_{j+1} + g_j`, `j ≥ 0`,
`a_{-1} = 0`,

for the sizes `a_j (t)` of the shells of a function, with shell ratio `lam > 1`, viscosity
`ν ≥ 0`, dissipation degree `α` and a force `g_j (t)` (`NavierStokes.Relax.Dyadic.Basic`). The
nonlinear terms cancel formally in the energy `∑ a_j²`, as the nonlinear term of the
Navier-Stokes equations does. For nonnegative `a_j` they move energy from shell
`j - 1` to shell `j`. The coefficients `ν lam ^ (2 α j)` stand for the dissipation.

Because of this transport an energy with the growing weights `lam ^ (2 γ j)` grows at least
like its own power `3 / 2`, up to a constant loss from the dissipation, which is finite when
`γ < 1 - 3 α` (`NavierStokes.Relax.Dyadic.Lyapunov`). Above a threshold such a quantity cannot
exist beyond an explicit time. The inequality is proved for finitely many shells, with terms
at the truncation that tend to zero if the solution keeps a weighted sup bound. So a solution
with large data cannot keep such a bound for long. The scaling of the model moves the
statement from the whole datum to one large shell.

In the breakdown theorems the force is nonnegative, `g_j (t) ≥ 0` on `(0, T)`; `g = 0` is the
model without force. Nothing else is asked of the force directly. But the equations are asked
at every time of `(0, T)`, so each `g_j` is a derivative on `(0, T)` and has no jump: forces
that are continuous in time are covered, also when they are switched on or off continuously;
a force with a jump at a time of `(0, T)` is not.
A solution with a nonnegative force is the same as a supersolution of the model without
force, `a_j' ≥ -ν lam ^ (2 α j) a_j + lam ^ j a_{j-1}² - lam ^ (j + 1) a_j a_{j+1}` on `(0, T)`.

This file proves, for every `lam > 1` and `ν ≥ 0`, that no solution with large nonnegative
data keeps a weighted sup bound up to an explicit time when the dissipation has degree
`α < 1 / 3` (Cheskidov, Theorem 5.3; Katz and Pavlović for `α < 1 / 4`), and for every `α` when
`ν = 0` (finite-time blowup for the inviscid model is due to Friedlander and Pavlović and to
Katz and Pavlović; Kiselev and Zlatoš proved it for every nonzero datum with finite norm of
index `1`; see Theorems 3.1 and 3.2 in the survey of Cheskidov, Dai and Friedlander).

Let `0 < γ < 1`, and `γ < 1 - 3 α` if `ν > 0`. Let `M = threshold lam ν α γ` and
`k = rate lam (lam ^ (2 γ))`; these are explicit constants, and `M = 0` for `ν = 0`. Let `a` be
a solution on `[0, T]` with a force `g_j (t) ≥ 0` and with nonnegative data.

* Uniform form (`IsSolution.lt_lifespanBound`): if `H₀ = ∑ j < N₀, lam ^ (2 γ j) a_j (0)² > M²`
  for some `N₀` and `|a_j (t)| ≤ B lam ^ (-s j)` on `[0, T]` for some `B` and some
  `s > (1 + 2 γ) / 3`, then `T < T* = lifespanBound lam γ H₀ = 4 / (k √H₀)`.
* Form in the mean in time (`IsSolution.lt_lifespanBound_of_norm_integral`): if `H₀ > M²` and the
  time integrals over `[0, T]` of the cubes of the norms `(∑ j < N, lam ^ (2 σ j) a_j²)^(1/2)` of
  an index `σ ≥ (1 + 2 γ) / 3` are bounded in `N`, then `T < T*`. Its contrapositive, for
  `σ = 1 / 3 + γ` and these `γ`, is Cheskidov's Theorem 5.3 in the form with partial sums and with
  the time `T*`.
* One large shell (`IsSolution.lt_lifespanBound_of_shell` and its form `_of_norm_integral`): if
  some shell `m` has `lam ^ ((1 - 2 α) m) a_m (0) > M`, and if `|a_j (t)| ≤ B lam ^ (-s j)` on
  `[0, T]` for some `B` and some `s > (1 + 2 γ) / 3`, or if the time integrals over `[0, T]` of
  the cubes of the norms of an index `σ ≥ (1 + 2 γ) / 3` of the first `N` shells are bounded in
  `N`, then `T < 4 / (k lam ^ m a_m (0))`. The weight `1 - 2 α` is the one that the scaling of
  the model (`IsSolution.shift`) leaves invariant.
* Data that are large in a norm of index `γ' < 1 - 2 α`, for every real `γ'`
  (`IsSolution.exists_shell_lt`): if
  `∑ j < N₀, lam ^ (2 γ' j) a_j (0)² > M² / (1 - lam ^ (-2 (1 - 2 α - γ')))` and
  `|a_j (t)| ≤ B lam ^ (-s j)` on `[0, T]` for some `B` and some `s > (1 + 2 γ) / 3`, then some
  shell `m < N₀` is large in the sense of the previous item, and `T < 4 / (k lam ^ m a_m (0))`.

## Main results

All names are in the namespace `NavierStokes.Dyadic`. All statements are about every solution
of the dyadic model with the stated bounds, for all parameters in the stated ranges, except the
statements about explicit families with a force at the end of the list. The ranges are
`lam > 1`, `ν ≥ 0`, `0 < γ < 1`, and `ν = 0` or `γ < 1 - 3 α`. The theorems in the namespace
`IsSolution` hold for every force with `g_j (t) ≥ 0` on `(0, T)`.

* **definition** `threshold lam ν α γ`, `lifespanBound lam γ H₀`: the threshold `M` and the
  time `T*`, an upper bound for the lifespan of a solution in the class; they are `bound` and
  `horizon` of `NavierStokes.Relax.Dyadic.Lyapunov` for the weight ratio `w = lam ^ (2 γ)` and
  the dissipation ratio `θ = lam ^ (2 α)`.
* **all** `NavierStokes.Dyadic.IsSolution.lt_lifespanBound`: the uniform form of the breakdown
  theorem. A solution on `[0, T]` with a force `g_j (t) ≥ 0`, nonnegative data with
  `H₀ = ∑ j < N₀, lam ^ (2 γ j) a_j (0)² > M²` and a weighted sup bound of a weight
  `s > (1 + 2 γ) / 3` has `T < T* = 4 / (k √H₀)`. Conditional on the existence of a solution.
* **all** `IsSolution.lt_lifespanBound_of_tail`: the same with the weighted sup bound replaced
  by the weaker hypothesis that `lam ^ ((1 + 2 γ) j) a_j (t)³ → 0` as `j → ∞` uniformly on
  `[0, T]`.
* **all** `IsSolution.lt_lifespanBound_of_integral`,
  `IsSolution.lt_lifespanBound_of_sum_integral`, `IsSolution.lt_lifespanBound_of_norm_integral`:
  a solution on `[0, T]` with nonnegative data and `H₀ > M²` has `T < T*` if the time integrals
  `∫ t in 0..T, lam ^ ((1 + 2 γ) j) a_j (t)³` tend to zero as `j → ∞`, in particular if their
  partial sums are bounded, in particular if the time integrals of the cubes of the norms of
  an index `σ ≥ (1 + 2 γ) / 3` of the first `N` shells are bounded in `N`.
* **all** `IsSolution.lt_lifespanBound_of_shift_of_norm_integral`: the general form in the mean
  in time, by the shift of the shells: if the time integrals of the cubes of the norms of an
  index `σ ≥ (1 + 2 γ) / 3` of the first `N` shells are bounded in `N` and
  `H = ∑ j < N₀, lam ^ (2 γ j) (lam ^ ((1 - 2 α) m) a_{m+j} (0))² > M²`, then
  `lam ^ (2 α m) T < 4 / (k √H)`. Signs are asked of the data and of the force on the shells
  `j ≥ m` only. `m = 0` is `IsSolution.lt_lifespanBound_of_norm_integral`.
* **all** `IsSolution.lt_lifespanBound_of_shell_of_norm_integral`: the case `N₀ = 1`, the
  breakdown from one large shell. `IsSolution.lt_lifespanBound_of_shell`: its uniform form, with
  a weighted sup bound of a weight `s > (1 + 2 γ) / 3` in place of the bounded integrals.
* **all** `NavierStokes.Dyadic.IsSolution.exists_shell_lt`: a datum that is large in a norm of
  index `γ' < 1 - 2 α` has a large shell (`exists_shell_of_sum_lt` in
  `NavierStokes.Relax.Dyadic.Basic`); hence the breakdown in the uniform form.
* **construction** `exists_forced_solution` (in `NavierStokes.Relax.Dyadic.Basic`): for
  `lam ≥ 1`, `ν ≥ 0`, `s ≥ 1`, `A > 0` and `c = e A lam ^ (1 + s)` there are a nonnegative force
  and a family with the data `A lam ^ (-s j)` that solves the model on `[0, 1 / c]` and has the
  weighted sup bound of weight `s` with the constant `e A`. One explicit family for each choice
  of the parameters.
* **construction** `exists_forced_above_threshold`: for all parameters in the stated ranges,
  every `s ≥ 1` and every `A > M`, the premises of `IsSolution.lt_lifespanBound` hold together,
  with `N₀ = 1`, for a family with a force on an interval `[0, T]` with `T > 0` (the family
  above).
* **construction** `exists_stationary_above_threshold`: for every weight `w ≤ 1 / 3` and every
  `A > M` all premises of `IsSolution.lt_lifespanBound` except the weight condition hold, with
  a force, on every interval `[0, T]` (the stationary family of `exists_stationary_solution`).
* **general lemma** `div_le_threshold`: `M ≥ ν / (lam ^ (2 - 4 α) - lam ^ (2 α))` for `ν > 0`, from
  an explicit stationary family with a force. No existence hypothesis.

**What the theorems say and what they do not say.**
The theorems are conditional: they are statements about the solutions that exist, and say
that no solution with these data keeps the bound up to the stated time. They do not say that
a norm tends to infinity. Without force no solution is constructed in Lean.
With a force the hypotheses are satisfied by explicit families: for every `A > 0`,
`exists_forced_solution` gives a solution on an interval `[0, T]` with `T > 0`, with a
nonnegative force, nonnegative data with `H₀ ≥ A²` and a weighted sup bound of a weight
`s ≥ 1`; for all parameters in the range of the theorem, every `s ≥ 1` and every `A` above the
threshold this family satisfies all its premises (`exists_forced_above_threshold`). It is a
supersolution of the model without force, not a solution without force. With a force the
weights of the theorem, `s > (1 + 2 γ) / 3 > 1 / 3`, cannot be extended to `s = 1 / 3`: for
every `w ≤ 1 / 3` and every `A ≥ 0` the family `a_j = A lam ^ (-w j)`, constant in time, solves
the model for all time with a nonnegative force and has the bound of weight `w`
(`exists_stationary_solution` in `NavierStokes.Relax.Dyadic.Basic`). So for `A` above the
threshold every premise except the weight condition holds on every interval
(`exists_stationary_above_threshold`). The theorem covers every weight `s > 1 / 3`, with a
small `γ` and the threshold of that `γ` (which for `ν > 0` grows without bound as `γ → 0`; by
hand). So, for the model with a force, `1 / 3` is the border of the weights of the theorem.
The theorem asks only the sign of the force. For `A > 0` the force of the stationary family
is square summable in `j` exactly when `w = 1 / 3` and either `ν = 0` or `α < 1 / 6` (by hand:
for `w = 1 / 3` it is `g_0 = ν A + lam ^ (2 / 3) A²`, `g_j = ν A lam ^ ((2 α - 1 / 3) j)`, `j ≥ 1`);
so for `ν > 0`, `1 / 6 ≤ α < 1 / 3` it says nothing about forces in `ℓ²`, the class of the paper.

What is excluded is a solution with a weighted sup bound of one weight `s > (1 + 2 γ) / 3`
(`Regular` is this bound; it is not a notion of solution or of smoothness, and it gives decay
of the weight `s` only). So the obstruction also excludes solutions that are smooth in the
sense of Barbato, Morandin and Romito and of Zhang, which have such bounds. It is not about
the "strong (or regular)" solutions of Cheskidov's paper, which have a bounded norm of index
`α`: for `lam > 1` and `α < 1 / 3 < s` a solution with the bound of weight `s` is strong in his
sense and not conversely, so the theorems say nothing about strong solutions in his sense.
Below, "a solution in the class" is short for a solution with a weighted sup bound of one
weight `s > (1 + 2 γ) / 3` and some constant `B`.

## Relations

* Used here: the breakdown in ratio form `lt_horizon_of_integral` and the constants `bound`,
  `horizon` and `rate` of `NavierStokes.Relax.Dyadic.Lyapunov`; `IsSolution.nonneg`,
  `IsSolution.shift`, `shiftForce_nonneg`, `Regular.integral_norm_cube_le`,
  `exists_shell_of_sum_lt`, `exists_forced_solution`, `exists_stationary_solution` and
  `isSolution_of_const` of `NavierStokes.Relax.Dyadic.Basic`.
* Inside the module every breakdown theorem is a corollary of
  `IsSolution.lt_lifespanBound_of_integral`, which is `lt_horizon_of_integral` for the ratios
  `θ = lam ^ (2 α)` and `w = lam ^ (2 γ)`. `IsSolution.lt_lifespanBound_of_tail` and
  `IsSolution.lt_lifespanBound_of_sum_integral` are cases of it. `IsSolution.lt_lifespanBound`
  follows from the first and `IsSolution.lt_lifespanBound_of_norm_integral` from the second.
  `IsSolution.lt_lifespanBound_of_shift_of_norm_integral` is
  `IsSolution.lt_lifespanBound_of_norm_integral` for the shifted solution (`IsSolution.shift`),
  and `IsSolution.lt_lifespanBound_of_shell_of_norm_integral` is its case `N₀ = 1`.
  `IsSolution.lt_lifespanBound_of_shell` follows from that with
  `Regular.integral_norm_cube_le`, and `IsSolution.exists_shell_lt` applies it to the shell
  that `exists_shell_of_sum_lt` gives. `exists_forced_above_threshold` and
  `exists_stationary_above_threshold` are the families of `exists_forced_solution` and
  `exists_stationary_solution` with an amplitude above the threshold, and `div_le_threshold`
  applies `IsSolution.lt_lifespanBound_of_shell` to a stationary family.
* In the opposite direction, for `ν > 0` and without force, every solution with nonnegative
  data that vanish from a shell `N` on and satisfy `a_j (0) ≤ B lam ^ (-(1 - 2 α) j)` below it,
  with `B ≥ 0` and `B lam ^ (1 - 2 α + s) ≤ ν`, keeps a weighted sup bound of weight
  `s ≥ 1 - 2 α` (`IsSolution.regular_of_flat` in `NavierStokes.Relax.Dyadic.SmallData`). So,
  since solutions exist on paper for `α > 0`, the largeness of the data cannot be dropped, and
  for `0 < α < 1 / 3` the index of the norm that measures it must be below `1 - 2 α`; see "The
  range of `γ`" below.
* Used later: no module imports this one.

**Comparison with the paper.**
Cheskidov's Theorem 5.3 in arXiv:math/0601074v2 (the journal version was not consulted) is in
the setting `ν > 0`, `α > 0`, with a force in `ℓ²` that is constant in time and has `g_n ≥ 0`,
and with the norms `‖u‖_σ² = ∑ lam ^ (2 σ n) u_n²`. It first takes a solution `u (t)` of the
system (3.1) with `u_n (0) ≥ 0`, for `α < 1 / 3`, and then says: "for every γ > 0, there exists
a constant M(γ), such that ‖u(t)‖³_{1/3+γ} is not locally integrable on [0, ∞), provided
‖u(0)‖_γ > M(γ)." Read literally, the constant `M (γ)` comes after the solution and may depend
on it; the Lean results do not touch that reading. The proof gives an explicit `M (γ)` that
does not depend on the solution, and the introduction of the paper reads the theorem so
(every solution with a large norm of index `γ`). The comparison below is with this reading: a
threshold that depends on `γ` and on the parameters of the model only.

| | Cheskidov, Theorem 5.3 | this file |
|---|---|---|
| viscosity, degree | `ν > 0`, `0 < α < 1 / 3` | `ν ≥ 0`, `α < 1 / 3`; every `α` for `ν = 0` |
| force | `g_n ≥ 0`, constant in time, in `ℓ²` | `g_j (t) ≥ 0` on `(0, T)`, may depend on time |
| index of the data, statement | every `γ > 0` | every real `γ' < 1 - 2 α` |
| index of the data, proof | `0 < γ < min (1 / 3, 1 - 3 α)` | the range of the statement |
| threshold | `M (γ)`, proportional to `ν` | `M = (2 K / k)^(1/3)`, proportional to `ν` |
| norm in the conclusion | index `1 / 3 + γ` | index `σ ≥ (1 + 2 γ) / 3`; sup norm of weight `s` |
| time | not stated; implicit in the proof | `4 / (k √H₀)`, `4 / (k lam ^ m a_m (0))` |
| sums | series | partial sums, bounds uniform in the number of shells |

What the paper has and this file does not: the statement for the series itself (equivalent
to the form with partial sums by monotone convergence, which is not formalized). Where this
file is stronger than the proof of the paper: the times are explicit, the weight `γ` of the
Lyapunov function is not restricted to `γ < 1 / 3` (the paper needs this bound for its force),
the force may depend on time and only its sign is used, the norm may have any index
`σ ≥ (1 + 2 γ) / 3` (the inequality (5.2) of the paper gives this index too), there is a uniform
form with a weighted sup bound, the data may be large in any norm of index below `1 - 2 α`
(the statement of the paper claims every `γ > 0`), and the cases `ν = 0` and `α ≤ 0` are
included. So the Lean statements are not a verbatim formalization of his theorem.

The range of `γ`: a question about a threshold that does not depend on the solution. Under
such a threshold, the range of the index `γ` of the data in Theorem 5.3 of arXiv v2, and in
Theorem 3.10 of the survey of Cheskidov, Dai and Friedlander (arXiv:2209.10203v2), which states
it for zero force and every index, appears too broad. The proof for small `γ` remains valid:
it covers `0 < γ < min (1 / 3, 1 - 3 α)`. Its first sentence, the monotonicity of the norms in
`γ`, extends the conclusion to larger `γ`, but not the hypothesis on the datum. For `ν > 0`,
`0 < α < 1 / 3` and zero force, the hypothesis "the datum is large in the norm of index `γ`",
with a threshold that does not depend on the solution, gives the conclusion exactly for
`γ < 1 - 2 α`:

* For every real `γ' < 1 - 2 α`, a nonnegative datum with
  `‖a (0)‖_γ'² > M² / (1 - lam ^ (-2 (1 - 2 α - γ')))` has a shell `m` with
  `lam ^ ((1 - 2 α) m) a_m (0) > M`, and no solution from it, up to the time
  `4 / (k lam ^ m a_m (0))`, keeps a weighted sup bound of weight `s > (1 + 2 γ) / 3` or has
  bounded time integrals of the cubes of the norms of an index `σ ≥ (1 + 2 γ) / 3`
  (`IsSolution.exists_shell_lt`; for the integrals, `exists_shell_of_sum_lt` and
  `IsSolution.lt_lifespanBound_of_shell_of_norm_integral` for the shell `m`; `M` and `k`
  belong to an auxiliary `γ` with `0 < γ < min (1, 1 - 3 α)`). For `0 < γ' < 1 - 2 α`, with
  `σ = 1 / 3 + γ'` and `γ ≤ 3 γ' / 2`, this is the statement of Theorem 5.3 in the form with
  partial sums.
* For every `γ ≥ 1 - 2 α` and every candidate threshold there are nonnegative data with
  finitely many nonzero shells, above the threshold in the norm of index `γ`, all of whose
  solutions keep for all time a weighted sup bound of a weight `s` that is prescribed before
  the datum is chosen, and have bounded time integrals of the cubes of the norms of a
  prescribed index (`exists_regular_of_index_ge`, `exists_bounded_norm_integral` in
  `NavierStokes.Relax.Dyadic.SmallData`). No single datum is shown to have solutions that are
  bounded in every weight.

Both implications are checked in Lean for every solution. On paper and not formalized: the
change of variables between the equations of the paper and of this file (the survey writes the
model as this file does); the existence of solutions, which Theorem 4.1 of the paper gives for
`ν > 0`, `α > 0` and data of finite energy; the passage from partial sums to the series; and the
identity between the norms of the paper and of this file, which differ by a constant factor.
For `α ≤ 0` the Lean implications hold as well, but that theorem does not cover
existence. The breakdown for `α < 1 / 3` from data that are large in the norm of a small index
`γ` is not affected. This observation concerns the two versions that were read, arXiv v2 and
the survey; the Trans. AMS version was not seen, and another intended hypothesis or dependence
of the threshold may explain the wording. Neither implication is claimed as new: the first is
an elementary consequence of the proof of the paper and of the scaling of the model, the second
of a comparison with a stationary barrier (`NavierStokes.Relax.Dyadic.SmallData`).

For `ν = 0` the threshold is zero and the model does not depend on `α`, so
`IsSolution.lt_lifespanBound_of_shell` gives `T < 4 / (k lam ^ m a_m (0))` for every shell `m`
with `a_m (0) > 0`.

The threshold. For `ν > 0` it is positive: `div_le_threshold` proves
`M ≥ ν / (lam ^ (2 - 4 α) - lam ^ (2 α))`, with no existence hypothesis, from a family that is
constant in time and has a force on shell `0` only. The threshold `M` of this file is not
claimed to be optimal.

The cases `ν = 0` and `α ≤ 0` are not part of his theorem, whose setting has `ν > 0` and
`α > 0`. They are proved here by the same argument. The statements for `ν = 0` have not been
compared with those of Katz and Pavlović and of Kiselev and Zlatoš for the inviscid model.

Status. This is known mathematics, formalized: the theorem is Cheskidov's and the proof follows
his, with Young's inequality on each shell in place of his Lemma 5.1
(`NavierStokes.Relax.Dyadic.Lyapunov`). The explicit times, the bookkeeping with finite sums,
the time-dependent force and the cases `ν = 0` and `α ≤ 0` come out of the same argument and
are not claimed as new results. The shift, the statements about small data and the range of
`γ` are elementary: they follow from the scaling of the model and from comparisons with
explicit barriers.

Normalization. Cheskidov's system (3.1) is
`u_n' + ν lam ^ (2 α n) u_n - lam ^ n u_{n-1}² + lam ^ (n + 1) u_n u_{n+1} = g_n`, `n ≥ 1`,
`u_0 = 0`. The shift `a_j = lam u_{j+1}` maps it to the system of this file with viscosity
`ν lam ^ (2 α)` and force `lam g_{j+1}` (by hand). The survey writes the
model as this file does. A coupling constant `κ > 0` in front of the two nonlinear terms is
removed by the substitution `a ↦ κ a`.

## What stays open

On paper the class is not empty, and the following is not formalized. For `ν > 0` and `α > 0`
Cheskidov's Theorem 4.1 gives a global solution for every datum of finite energy (Galerkin
approximation). Without force, solutions with the bound exist on a short interval for large
data: for the norm of index `1` and zero force the energy identity with weights gives
`(‖a‖₁²)' ≤ 2 (lam² - 1) ‖a‖₁³`, so the datum `a_0 (0) = A`, `a_j (0) = 0` for `j ≥ 1`, has a
solution with `‖a (t)‖₁ ≤ A / (1 - (lam² - 1) A t)`, with a bound of weight `1`, for
`t < 1 / ((lam² - 1) A)` (an estimate that is not checked in Lean; for the
inviscid model the survey of Cheskidov, Dai and Friedlander attributes local existence, in
norms of index above `5 / 2` in the normalization of its model (2.4), to Friedlander and
Pavlović).

No sharpness of the times is claimed.

The infinite number of shells is essential: a system truncated to finitely many shells has a
nonincreasing energy, hence global solutions that are bounded in every weighted norm (a remark;
truncated systems are not treated in this file).

Not proved:

* The existence of solutions without force, global (Cheskidov's Theorem 4.1) or local with a
  weighted sup bound. The theorems are statements of nonexistence, as on levels 2 and 4.5 of
  the ladder (`Heat/Blowup.lean`, `HouLuo/Blowup.lean`). For `T ≤ 0` their conclusions are
  trivial because the time bounds are positive, and for `T < 0` every family satisfies
  `IsSolution` and `Regular`. Without force no solution is exhibited; with a force,
  `exists_forced_solution` exhibits solutions with large data on a short interval and
  `exists_stationary_solution` stationary ones for all time.
* That a norm of a solution tends to infinity at some time, and any statement about a solution
  after it has left the class.
* Anything for `ν > 0` and `α ≥ 1 / 3` beyond the small data of
  `NavierStokes.Relax.Dyadic.SmallData`. Regularity is known there in several cases. Cheskidov
  proves that for `α ≥ 1 / 2` every datum with finite norm `‖·‖_α` has a global strong solution
  (Theorem 4.4). Barbato, Morandin and Romito prove that nonnegative data of finite energy have
  smooth global solutions for their parameter `β` in `(2, 5 / 2]`, which is `α = 1 / β` in
  `[2 / 5, 1 / 2)` with shell ratio `2 ^ β` here. For `β = 5 / 2`, that is `lam = 2 ^ (5 / 2)`
  and `α = 2 / 5`, the nonlinear term scales against the dissipation as in the
  three-dimensional Navier-Stokes equations. So for the shell ratio `2 ^ (5 / 2)` and
  nonnegative data the model does not break down at the Navier-Stokes degree. Zhang proves
  regularity for nonnegative smooth data when `α ≥ 1 / 3` and
  `4 α - 1 > log 2 / (2 log lam)`; this reaches `α = 1 / 3` only for `lam > 2 ^ (3 / 2)`.
* A statement about a fluid equation. Two calibrations of `α` are in use. If shell `j` stands
  for one wavelet coefficient at the frequency `2 ^ j` and the shell ratio is
  `lam = 2 ^ (5 / 2)`, the coefficient of the cascade operator of Katz and Pavlović in three
  dimensions, then `lam ^ (2 α j) = (2 ^ j) ^ (5 α)` is the symbol of `(-Δ) ^ (5 α / 2)` at that
  frequency, so `α = 2 / 5` stands for `-Δ` and `α < 1 / 3` for `(-Δ) ^ β` with `β < 5 / 6`.
  Cheskidov (Section 2) instead reduces the equation of Katz and Pavlović with the dissipation
  `ν (-Δ) ^ α`, for functions with equal coefficients on all cubes of the same level, to the
  model with shell ratio `2` and the same `α`; there `-Δ` is `α = 1`. Neither calibration turns
  the theorem into a theorem about the Navier-Stokes equations with fractional dissipation.

## References

* A. Cheskidov, *Blow-up in finite time for the dyadic model of the Navier-Stokes equations*,
  Trans. Amer. Math. Soc. 360 (2008), 5101-5120, arXiv:math/0601074. The system (3.1);
  Lemma 5.1, the inequalities (5.2), (5.3), (5.4) and Theorem 5.3: the breakdown for
  `α < 1 / 3`; Theorem 4.1: existence; Theorem 4.4: regularity for `α ≥ 1 / 2`. Numbering of
  arXiv:math/0601074v2; the journal version was not consulted.
* A. Cheskidov, M. Dai and S. Friedlander, *Dyadic models for fluid equations: a survey*,
  arXiv:2209.10203. Theorems 3.1 and 3.2 (the inviscid model; Theorem 3.2 is due to Kiselev
  and Zlatoš), Theorem 3.10 (Cheskidov).
* N. H. Katz and N. Pavlović, *Finite time blow-up for a dyadic model of the Euler equations*,
  Trans. Amer. Math. Soc. 357 (2005), 695-708.
* A. Kiselev and A. Zlatoš, *On discrete models of the Euler equation*, Int. Math. Res. Not.
  2005, no. 38, 2315-2339.
* D. Barbato, F. Morandin and M. Romito, *Smooth solutions for the dyadic model*,
  Nonlinearity 24 (2011), 3083-3097, arXiv:1007.3401. Theorem A.
* Z. Zhang, *Sharp regularity thresholds for viscous Katz-Pavlović dyadic models*,
  arXiv:2609.21312 (2026, preprint). Theorem 1.2.
-/

namespace NavierStokes.Dyadic

open Set

/-! ### The threshold and the bound for the lifespan -/

/-- The threshold `M (lam, ν, α, γ)` of the breakdown theorem: `bound` for the weight ratio
`lam ^ (2 γ)` and the dissipation ratio `lam ^ (2 α)`. -/
noncomputable def threshold (lam ν α γ : ℝ) : ℝ := bound lam (lam ^ (2 * γ)) (lam ^ (2 * α)) ν

/-- The time `T* = 4 / (k √H₀)` of the breakdown theorem, for the weight ratio `lam ^ (2 γ)`,
as a function of the size `H₀ = ∑ j < N₀, lam ^ (2 γ j) a_j (0)²` of the datum: an upper bound
for the lifespan of a solution in the class, not the lifespan itself. It does not depend on
`ν` and `α`. -/
noncomputable def lifespanBound (lam γ H₀ : ℝ) : ℝ := horizon lam (lam ^ (2 * γ)) H₀

/-- The weight ratio `lam ^ (2 γ)` is larger than `1` for `lam > 1` and `γ > 0`. -/
private theorem one_lt_weight {lam γ : ℝ} (hlam : 1 < lam) (hγ : 0 < γ) : 1 < lam ^ (2 * γ) :=
  Real.one_lt_rpow hlam (by positivity)

/-- The weight ratio `lam ^ (2 γ)` is smaller than `lam²` for `lam > 1` and `γ < 1`. -/
private theorem weight_lt_sq {lam γ : ℝ} (hlam : 1 < lam) (hγ1 : γ < 1) :
    lam ^ (2 * γ) < lam ^ 2 := by
  have h := Real.rpow_lt_rpow_of_exponent_lt hlam (by linarith : 2 * γ < 2)
  rwa [Real.rpow_two] at h

/-- For `lam > 1` and `γ < 1 - 3 α` the ratio `lam ^ (6 α + 2 γ - 2)` of the Young remainders is
smaller than `1`. -/
private theorem diss_weight_lt {lam α γ : ℝ} (hlam : 1 < lam) (hγα : γ < 1 - 3 * α) :
    (lam ^ (2 * α)) ^ 3 * lam ^ (2 * γ) < lam ^ 2 := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  rw [← Real.rpow_mul_natCast hlam0.le, ← Real.rpow_add hlam0, ← Real.rpow_natCast lam 2]
  refine Real.rpow_lt_rpow_of_exponent_lt hlam ?_
  push_cast
  linarith

/-- The threshold is nonnegative. -/
theorem threshold_nonneg {lam ν α γ : ℝ} (hlam : 1 < lam) (hν : 0 ≤ ν) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hγα : ν = 0 ∨ γ < 1 - 3 * α) : 0 ≤ threshold lam ν α γ :=
  bound_nonneg (rate_pos (one_pos.trans hlam) (one_lt_weight hlam hγ) (weight_lt_sq hlam hγ1))
    (loss_nonneg (one_pos.trans hlam) (one_lt_weight hlam hγ)
      (Real.rpow_nonneg (one_pos.trans hlam).le _) hν (hγα.imp id (diss_weight_lt hlam)))

/-- The time `T*` is positive for a positive size of the datum. -/
theorem lifespanBound_pos {lam γ H₀ : ℝ} (hlam : 1 < lam) (hγ : 0 < γ) (hγ1 : γ < 1) (hH : 0 < H₀) :
    0 < lifespanBound lam γ H₀ := by
  unfold lifespanBound horizon
  exact div_pos four_pos (mul_pos
    (rate_pos (one_pos.trans hlam) (one_lt_weight hlam hγ) (weight_lt_sq hlam hγ1))
    (Real.sqrt_pos.mpr hH))

/-- For `lam ≥ 0` the right-hand side `rhs lam ν α g` is `field lam θ ν` with
`θ = lam ^ (2 α)`, plus the force. -/
private theorem rhs_eq_field {lam : ℝ} (hlam : 0 ≤ lam) (ν α : ℝ) (g a : ℕ → ℝ → ℝ) (j : ℕ)
    (t : ℝ) : rhs lam ν α g a j t = field lam (lam ^ (2 * α)) ν a j t + g j t := by
  rw [rhs, field, Real.rpow_mul_natCast hlam]

/-- A solution of the dyadic model satisfies the equations in ratio form, with the dissipation
ratio `lam ^ (2 α)`. -/
private theorem IsSolution.hasDerivAt_field {lam ν α T : ℝ} {g a : ℕ → ℝ → ℝ} (hlam : 0 ≤ lam)
    (ha : IsSolution lam ν α g T a) (j : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (a j) (field lam (lam ^ (2 * α)) ν a j t + g j t) t := by
  rw [← rhs_eq_field hlam]
  exact (ha j).2 t ht

/-- For the weight ratio `lam ^ (2 γ)` the cubic term of shell `j` is
`lam ^ ((1 + 2 γ) j) a_j (t)³`. -/
private theorem cubic_eq {lam : ℝ} (hlam : 0 < lam) (γ : ℝ) (a : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :
    cubic lam (lam ^ (2 * γ)) a j t = lam ^ ((1 + 2 * γ) * (j : ℝ)) * a j t ^ 3 := by
  rw [cubic, Real.rpow_mul_natCast hlam.le, Real.rpow_add hlam, Real.rpow_one]

/-- The weighted energy `∑ j < N, lam ^ (2 γ j) x_j²` in ratio form. -/
private theorem weight_sum_eq {lam : ℝ} (hlam : 0 ≤ lam) (γ : ℝ) (x : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, lam ^ (2 * γ * (j : ℝ)) * x j ^ 2 =
      ∑ j ∈ Finset.range N, (lam ^ (2 * γ)) ^ j * x j ^ 2 :=
  Finset.sum_congr rfl fun j _ ↦ by rw [Real.rpow_mul_natCast hlam]

/-- For `0 ≤ ρ < 1` and `D ≥ 0` the numbers `D ρ ^ M` are at most `1` from some index on. -/
private theorem exists_mul_pow_le_one {ρ D : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hD : 0 ≤ D) :
    ∃ n : ℕ, ∀ M, n ≤ M → D * ρ ^ M ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := 1 / (D + 1)) (by positivity) hρ1
  refine ⟨n, fun M hM ↦ ?_⟩
  have h2 : ρ ^ M < 1 / (D + 1) := (pow_le_pow_of_le_one hρ0 hρ1.le hM).trans_lt hn
  rw [lt_div_iff₀ (by positivity)] at h2
  linarith [pow_nonneg hρ0 M]

/-- The terms of a series of nonnegative numbers with bounded partial sums are at most `ε` from
some index on, for every `ε > 0`. -/
private theorem exists_le_of_sum_le {u : ℕ → ℝ} {C : ℝ} (hu : ∀ j, 0 ≤ u j)
    (h : ∀ N, ∑ j ∈ Finset.range N, u j ≤ C) :
    ∀ ε > 0, ∃ J : ℕ, ∀ j, J ≤ j → u j ≤ ε := by
  intro ε hε
  obtain ⟨J, hJ⟩ := Filter.mem_atTop_sets.mp
    ((summable_of_sum_range_le hu h).tendsto_atTop_zero (Iic_mem_nhds hε))
  exact ⟨J, fun j hj ↦ hJ j hj⟩

/-- The sum of the cubes of real numbers is at most the `3 / 2` power of the sum of their
squares: `∑ j < N, y_j³ ≤ S √S` with `S = ∑ j < N, y_j²`. -/
private theorem sum_cube_le (y : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, y j ^ 3 ≤
      (∑ j ∈ Finset.range N, y j ^ 2) * √(∑ j ∈ Finset.range N, y j ^ 2) := by
  rw [mul_comm (∑ j ∈ Finset.range N, y j ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have h1 : y j ≤ √(∑ i ∈ Finset.range N, y i ^ 2) :=
    Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun i : ℕ ↦ y i ^ 2) (fun _ _ ↦ sq_nonneg _) hj)
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (y j))
  linarith

/-! ### The breakdown theorem -/

/-- **Breakdown with a condition in the mean in time, general form.** Let `lam > 1`, `ν ≥ 0`,
`0 < γ < 1`, and let `ν = 0` or `γ < 1 - 3 α`. Let `a` be a solution of the dyadic model on
`[0, T]` with a force `g_j (t) ≥ 0` on `(0, T)`, with nonnegative data, such that the time
integrals `∫ t in 0..T, lam ^ ((1 + 2 γ) j) a_j (t)³` of the cubic terms tend to zero as
`j → ∞`. If
`H₀ = ∑ j < N₀, lam ^ (2 γ j) a_j (0)²` exceeds `M²`, `M = threshold lam ν α γ`, for some `N₀`,
then `T < lifespanBound lam γ H₀ = 4 / (k √H₀)`.

Why it matters: every breakdown theorem of this file is a corollary of this one.
Proof idea: this is `lt_horizon_of_integral` of `NavierStokes.Relax.Dyadic.Lyapunov` for the
weight ratio `lam ^ (2 γ)` and the dissipation ratio `lam ^ (2 α)`. The shells stay nonnegative
by `IsSolution.nonneg`. -/
theorem IsSolution.lt_lifespanBound_of_integral {lam ν α γ T : ℝ} {g a : ℕ → ℝ → ℝ} {N₀ : ℕ}
    (hlam : 1 < lam)
    (hν : 0 ≤ ν) (hγ : 0 < γ) (hγ1 : γ < 1) (hγα : ν = 0 ∨ γ < 1 - 3 * α)
    (hg : ∀ j, ∀ t ∈ Ioo 0 T, 0 ≤ g j t) (ha : IsSolution lam ν α g T a)
    (h0 : ∀ j, 0 ≤ a j 0)
    (htail : ∀ ε > 0, ∃ J : ℕ, ∀ j, J ≤ j →
      ∫ t in (0 : ℝ)..T, lam ^ ((1 + 2 * γ) * (j : ℝ)) * a j t ^ 3 ≤ ε)
    (hbig : threshold lam ν α γ ^ 2 <
      ∑ j ∈ Finset.range N₀, lam ^ (2 * γ * (j : ℝ)) * a j 0 ^ 2) :
    T < lifespanBound lam γ (∑ j ∈ Finset.range N₀, lam ^ (2 * γ * (j : ℝ)) * a j 0 ^ 2) := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  rw [weight_sum_eq hlam0.le, threshold] at hbig
  rw [weight_sum_eq hlam0.le, lifespanBound]
  refine lt_horizon_of_integral hlam (one_lt_weight hlam hγ) (weight_lt_sq hlam hγ1)
    (Real.rpow_nonneg hlam0.le _) hν (hγα.imp id (diss_weight_lt hlam)) (fun j ↦ (ha j).1)
    (fun j t ht ↦ ha.hasDerivAt_field hlam0.le j ht) hg
    (fun t ht j ↦ ha.nonneg hlam0.le hg h0 ht j) (fun ε hε ↦ ?_) hbig
  obtain ⟨J, hJ⟩ := htail ε hε
  refine ⟨J, fun j hj ↦ ?_⟩
  simp only [cubic_eq hlam0]
  exact hJ j hj

/-- **Breakdown for large nonnegative data, general form.** Let `lam > 1`,
`ν ≥ 0`, `0 < γ < 1`, and let `ν = 0` or `γ < 1 - 3 α` (so `α < 1 / 3` when `ν > 0`). Let `a` be
a solution of the dyadic model on `[0, T]` with a force `g_j (t) ≥ 0` on `(0, T)`, with
nonnegative data, whose cubic terms `lam ^ ((1 + 2 γ) j) a_j (t)³` tend to zero as `j → ∞`
uniformly on `[0, T]`. If
`H₀ = ∑ j < N₀, lam ^ (2 γ j) a_j (0)²` exceeds `M²`, `M = threshold lam ν α γ`, for some `N₀`,
then `T < lifespanBound lam γ H₀ = 4 / (k √H₀)`.

This is a statement about every solution with these properties. It does not say that a
solution exists on any interval.

Why it matters: it is the form with a hypothesis at every time. The form with a weighted sup
bound, `IsSolution.lt_lifespanBound`, is a case of it.
Proof idea: a bound for the cubic terms that is uniform on `[0, T]` bounds their time
integrals, so `IsSolution.lt_lifespanBound_of_integral` applies. -/
theorem IsSolution.lt_lifespanBound_of_tail {lam ν α γ T : ℝ} {g a : ℕ → ℝ → ℝ} {N₀ : ℕ}
    (hlam : 1 < lam)
    (hν : 0 ≤ ν) (hγ : 0 < γ) (hγ1 : γ < 1) (hγα : ν = 0 ∨ γ < 1 - 3 * α)
    (hg : ∀ j, ∀ t ∈ Ioo 0 T, 0 ≤ g j t) (ha : IsSolution lam ν α g T a)
    (h0 : ∀ j, 0 ≤ a j 0)
    (htail : ∀ ε > 0, ∃ J : ℕ, ∀ j, J ≤ j → ∀ t ∈ Icc 0 T,
      lam ^ ((1 + 2 * γ) * (j : ℝ)) * a j t ^ 3 ≤ ε)
    (hbig : threshold lam ν α γ ^ 2 <
      ∑ j ∈ Finset.range N₀, lam ^ (2 * γ * (j : ℝ)) * a j 0 ^ 2) :
    T < lifespanBound lam γ (∑ j ∈ Finset.range N₀, lam ^ (2 * γ * (j : ℝ)) * a j 0 ^ 2) := by
  rcases le_or_gt T 0 with hT | hT
  · exact hT.trans_lt (lifespanBound_pos hlam hγ hγ1 ((sq_nonneg _).trans_lt hbig))
  refine ha.lt_lifespanBound_of_integral hlam hν hγ hγ1 hγα hg h0 (fun ε hε ↦ ?_) hbig
  obtain ⟨J, hJ⟩ := htail (ε / T) (div_pos hε hT)
  refine ⟨J, fun j hj ↦ ?_⟩
  have h1 : ∫ t in (0 : ℝ)..T, lam ^ ((1 + 2 * γ) * (j : ℝ)) * a j t ^ 3 ≤
      ∫ _ in (0 : ℝ)..T, ε / T :=
    intervalIntegral.integral_mono_on hT.le
      ((continuousOn_const.mul ((ha j).1.pow 3)).intervalIntegrable_of_Icc hT.le)
      intervalIntegrable_const fun t ht ↦ hJ j hj t ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel₀ _ hT.ne'] at h1
  exact h1

/-- **Breakdown in the mean in time, for the sum of the cubic terms.** Let `lam > 1`, `ν ≥ 0`,
`0 < γ < 1`, and let `ν = 0` or `γ < 1 - 3 α`. Let `a` be a solution of the dyadic model on
`[0, T]` with a force `g_j (t) ≥ 0` on `(0, T)`, with nonnegative data, for which the partial
sums of the series `∑ j, ∫ t in 0..T, lam ^ ((1 + 2 γ) j) a_j (t)³` are bounded. If
`H₀ = ∑ j < N₀, lam ^ (2 γ j) a_j (0)²` exceeds `M²`, `M = threshold lam ν α γ`, for some `N₀`,
then `T < lifespanBound lam γ H₀`. The series is the time integral of the sum of the cubic terms,
the quantity that Cheskidov bounds by the cube of the norm in his inequality (5.2).

Why it matters: the hypothesis is a bound for one series, and a norm of the solution controls
that series (`IsSolution.lt_lifespanBound_of_norm_integral`).
Proof idea: the terms of a series of nonnegative numbers with bounded partial sums tend to
zero, so `IsSolution.lt_lifespanBound_of_integral` applies. -/
theorem IsSolution.lt_lifespanBound_of_sum_integral {lam ν α γ T : ℝ} {g a : ℕ → ℝ → ℝ} {N₀ : ℕ}
    (hlam : 1 < lam) (hν : 0 ≤ ν) (hγ : 0 < γ) (hγ1 : γ < 1) (hγα : ν = 0 ∨ γ < 1 - 3 * α)
    (hg : ∀ j, ∀ t ∈ Ioo 0 T, 0 ≤ g j t) (ha : IsSolution lam ν α g T a)
    (h0 : ∀ j, 0 ≤ a j 0)
    (hsum : ∃ C, ∀ N : ℕ, ∑ j ∈ Finset.range N,
      ∫ t in (0 : ℝ)..T, lam ^ ((1 + 2 * γ) * (j : ℝ)) * a j t ^ 3 ≤ C)
    (hbig : threshold lam ν α γ ^ 2 <
      ∑ j ∈ Finset.range N₀, lam ^ (2 * γ * (j : ℝ)) * a j 0 ^ 2) :
    T < lifespanBound lam γ (∑ j ∈ Finset.range N₀, lam ^ (2 * γ * (j : ℝ)) * a j 0 ^ 2) := by
  rcases le_or_gt T 0 with hT | hT
  · exact hT.trans_lt (lifespanBound_pos hlam hγ hγ1 ((sq_nonneg _).trans_lt hbig))
  obtain ⟨C, hC⟩ := hsum
  refine IsSolution.lt_lifespanBound_of_integral hlam hν hγ hγ1 hγα hg ha h0
    (exists_le_of_sum_le (fun j ↦ ?_) hC) hbig
  exact intervalIntegral.integral_nonneg hT.le fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (one_pos.trans hlam).le _)
      (pow_nonneg (ha.nonneg (one_pos.trans hlam).le hg h0 ht j) 3)

/-- **Breakdown in the mean in time, with a norm of index `σ ≥ (1 + 2 γ) / 3`.** Let `lam > 1`,
`ν ≥ 0`, `0 < γ < 1`, and let `ν = 0` or `γ < 1 - 3 α`. Let `a` be a solution of the dyadic
model on `[0, T]` with a force `g_j (t) ≥ 0` on `(0, T)` and with nonnegative data. Write
`S_N (t) = ∑ j < N, (lam ^ (σ j) a_j (t))²` for the squares of the norms of index
`σ ≥ (1 + 2 γ) / 3` of the first `N` shells, and suppose that
the time integrals `∫ t in 0..T, S_N (t) √(S_N (t))` of their cubes are bounded in `N`. If
`H₀ = ∑ j < N₀, lam ^ (2 γ j) a_j (0)²` exceeds `M²`, `M = threshold lam ν α γ`, for some `N₀`,
then `T < lifespanBound lam γ H₀`. Cheskidov's index is `σ = 1 / 3 + γ`.

Why it matters: its contrapositive, for `σ = 1 / 3 + γ`, is Cheskidov's Theorem 5.3 in the form
with partial sums and with the time `lifespanBound lam γ H₀`.
Proof idea: the sum of the cubic terms is at most the cube of the norm of index
`(1 + 2 γ) / 3` of the same shells, which is at most that of index `σ`. So
`IsSolution.lt_lifespanBound_of_sum_integral` applies. -/
theorem IsSolution.lt_lifespanBound_of_norm_integral {lam ν α γ σ T : ℝ} {g a : ℕ → ℝ → ℝ} {N₀ : ℕ}
    (hlam : 1 < lam) (hν : 0 ≤ ν) (hγ : 0 < γ) (hγ1 : γ < 1) (hγα : ν = 0 ∨ γ < 1 - 3 * α)
    (hσ : (1 + 2 * γ) / 3 ≤ σ) (hg : ∀ j, ∀ t ∈ Ioo 0 T, 0 ≤ g j t)
    (ha : IsSolution lam ν α g T a) (h0 : ∀ j, 0 ≤ a j 0)
    (hnorm : ∃ C, ∀ N : ℕ, ∫ t in (0 : ℝ)..T,
      (∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2) *
        √(∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2) ≤ C)
    (hbig : threshold lam ν α γ ^ 2 <
      ∑ j ∈ Finset.range N₀, lam ^ (2 * γ * (j : ℝ)) * a j 0 ^ 2) :
    T < lifespanBound lam γ (∑ j ∈ Finset.range N₀, lam ^ (2 * γ * (j : ℝ)) * a j 0 ^ 2) := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  rcases le_or_gt T 0 with hT | hT
  · exact hT.trans_lt (lifespanBound_pos hlam hγ hγ1 ((sq_nonneg _).trans_lt hbig))
  obtain ⟨C, hC⟩ := hnorm
  refine ha.lt_lifespanBound_of_sum_integral hlam hν hγ hγ1 hγα hg h0 ⟨C, fun N ↦ ?_⟩ hbig
  have hcube : ∀ (j : ℕ) (t : ℝ), lam ^ ((1 + 2 * γ) * (j : ℝ)) * a j t ^ 3 =
      (lam ^ ((1 + 2 * γ) / 3 * (j : ℝ)) * a j t) ^ 3 := by
    intro j t
    have he : (1 + 2 * γ) * (j : ℝ) = (1 + 2 * γ) / 3 * (j : ℝ) * ((3 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [mul_pow, ← Real.rpow_natCast (lam ^ ((1 + 2 * γ) / 3 * (j : ℝ))) 3,
      ← Real.rpow_mul hlam0.le, ← he]
  have hgi : ∀ j ∈ Finset.range N, IntervalIntegrable
      (fun t ↦ lam ^ ((1 + 2 * γ) * (j : ℝ)) * a j t ^ 3) MeasureTheory.volume 0 T :=
    fun j _ ↦ (continuousOn_const.mul ((ha j).1.pow 3)).intervalIntegrable_of_Icc hT.le
  have hS : ContinuousOn
      (fun t ↦ ∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2) (Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ ↦ (continuousOn_const.mul (ha j).1).pow 2
  rw [← intervalIntegral.integral_finsetSum hgi]
  refine (intervalIntegral.integral_mono_on hT.le ?_ ?_ fun t ht ↦ ?_).trans (hC N)
  · exact (continuousOn_finsetSum _ fun j _ ↦
      continuousOn_const.mul ((ha j).1.pow 3)).intervalIntegrable_of_Icc hT.le
  · exact (hS.mul (Real.continuous_sqrt.comp_continuousOn hS)).intervalIntegrable_of_Icc hT.le
  · simp only [hcube]
    refine (sum_cube_le (fun j ↦ lam ^ ((1 + 2 * γ) / 3 * (j : ℝ)) * a j t) N).trans
      (mul_sqrt_le_mul_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        (Finset.sum_le_sum fun j _ ↦ ?_))
    have h1 := ha.nonneg hlam0.le hg h0 ht j
    exact pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hlam0.le _) h1)
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hlam.le
        (mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg j))) h1) 2

/-- For `lam > 1`, a nonnegative family with the weighted sup bound `|a_j (t)| ≤ B lam ^ (-s j)`
on `[0, T]` of weight `s > (1 + 2 γ) / 3` has cubic terms `lam ^ ((1 + 2 γ) j) a_j (t)³` that
tend to zero as `j → ∞` uniformly on `[0, T]`. -/
private theorem tail_of_regular {lam γ s B T : ℝ} {a : ℕ → ℝ → ℝ} (hlam : 1 < lam)
    (hs : (1 + 2 * γ) / 3 < s) (hpos : ∀ t ∈ Icc 0 T, ∀ j, 0 ≤ a j t)
    (hreg : Regular lam s B T a) :
    ∀ ε > 0, ∃ J : ℕ, ∀ j, J ≤ j → ∀ t ∈ Icc 0 T,
      lam ^ ((1 + 2 * γ) * (j : ℝ)) * a j t ^ 3 ≤ ε := by
  intro ε hε
  have hlam0 : 0 < lam := one_pos.trans hlam
  obtain ⟨J, hJ⟩ := exists_mul_pow_le_one (ρ := lam ^ (1 + 2 * γ - 3 * s)) (D := |B| ^ 3 / ε)
    (Real.rpow_nonneg hlam0.le _) (Real.rpow_lt_one_of_one_lt_of_neg hlam (by linarith))
    (by positivity)
  refine ⟨J, fun j hj t ht ↦ ?_⟩
  have h1 : a j t ≤ |B| * lam ^ (-(s * (j : ℝ))) :=
    ((le_abs_self _).trans (hreg t ht j)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.rpow_nonneg hlam0.le _))
  have h2 : a j t ^ 3 ≤ (|B| * lam ^ (-(s * (j : ℝ)))) ^ 3 :=
    pow_le_pow_left₀ (hpos t ht j) h1 3
  have h3 := hJ j hj
  rw [div_mul_eq_mul_div, div_le_one hε] at h3
  have e : lam ^ ((1 + 2 * γ) * (j : ℝ)) * (lam ^ (-(s * (j : ℝ)))) ^ 3 =
      (lam ^ (1 + 2 * γ - 3 * s)) ^ j := by
    rw [← Real.rpow_natCast (lam ^ (-(s * (j : ℝ)))) 3, ← Real.rpow_mul hlam0.le,
      ← Real.rpow_add hlam0, ← Real.rpow_mul_natCast hlam0.le]
    congr 1
    push_cast
    ring
  calc lam ^ ((1 + 2 * γ) * (j : ℝ)) * a j t ^ 3
      ≤ lam ^ ((1 + 2 * γ) * (j : ℝ)) * (|B| * lam ^ (-(s * (j : ℝ)))) ^ 3 :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hlam0.le _)
    _ = |B| ^ 3 * (lam ^ ((1 + 2 * γ) * (j : ℝ)) * (lam ^ (-(s * (j : ℝ)))) ^ 3) := by ring
    _ = |B| ^ 3 * (lam ^ (1 + 2 * γ - 3 * s)) ^ j := by rw [e]
    _ ≤ ε := h3

/-- **Breakdown of a weighted sup bound for large nonnegative data** (after Cheskidov,
Theorem 5.3).
Let `lam > 1`, `ν ≥ 0`, `0 < γ < 1`, `s > (1 + 2 γ) / 3`, and let `ν = 0` or `γ < 1 - 3 α` (so
`α < 1 / 3` when `ν > 0`). Let `a` be a solution of the dyadic model on `[0, T]` with a force
`g_j (t) ≥ 0` on `(0, T)`, with nonnegative data, that satisfies the weighted sup bound
`|a_j (t)| ≤ B lam ^ (-s j)` on `[0, T]` for some `B`. If
`H₀ = ∑ j < N₀, lam ^ (2 γ j) a_j (0)²` exceeds `M²`,
`M = threshold lam ν α γ`, for some `N₀`, then `T < lifespanBound lam γ H₀ = 4 / (k √H₀)`.

This is a statement about every solution in the class. It does not say that a solution exists
on any interval. In words: no solution with these data keeps the weighted sup bound up to the
time `lifespanBound lam γ H₀`.

Why it matters: in the dyadic model with a dissipation of degree `α < 1 / 3`, or without
viscosity, large nonnegative data exclude a weighted sup bound beyond an explicit time, with
any nonnegative force and without force. The statement is about a model equation and is
conditional on the existence of a solution.
Proof idea: the weighted sup bound of a weight `s > (1 + 2 γ) / 3` makes the cubic terms
`lam ^ ((1 + 2 γ) j) a_j (t)³` tend to zero uniformly on `[0, T]`, so
`IsSolution.lt_lifespanBound_of_tail` applies. -/
@[answers unforced : all]
theorem IsSolution.lt_lifespanBound {lam ν α γ s B T : ℝ} {g a : ℕ → ℝ → ℝ} {N₀ : ℕ}
    (hlam : 1 < lam)
    (hν : 0 ≤ ν) (hγ : 0 < γ) (hγ1 : γ < 1) (hγα : ν = 0 ∨ γ < 1 - 3 * α)
    (hs : (1 + 2 * γ) / 3 < s) (hg : ∀ j, ∀ t ∈ Ioo 0 T, 0 ≤ g j t)
    (ha : IsSolution lam ν α g T a) (h0 : ∀ j, 0 ≤ a j 0) (hreg : Regular lam s B T a)
    (hbig : threshold lam ν α γ ^ 2 <
      ∑ j ∈ Finset.range N₀, lam ^ (2 * γ * (j : ℝ)) * a j 0 ^ 2) :
    T < lifespanBound lam γ (∑ j ∈ Finset.range N₀, lam ^ (2 * γ * (j : ℝ)) * a j 0 ^ 2) :=
  ha.lt_lifespanBound_of_tail hlam hν hγ hγ1 hγα hg h0
    (tail_of_regular hlam hs (fun _ ht j ↦ ha.nonneg (one_pos.trans hlam).le hg h0 ht j) hreg)
    hbig

/-! ### Breakdown from one large shell -/

/-- If the time integrals over `[0, T]` of the cubes of the norms of index `σ` of the first `N`
shells of a family are bounded in `N`, the same holds for its shift on
`[0, lam ^ (2 α m) T]`. -/
private theorem norm_integral_shift {lam α σ T : ℝ} {a : ℕ → ℝ → ℝ} (hlam : 0 < lam)
    (hT : 0 ≤ T) (hc : ∀ j, ContinuousOn (a j) (Icc 0 T)) (m : ℕ)
    (hnorm : ∃ C, ∀ N : ℕ, ∫ t in (0 : ℝ)..T,
      (∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2) *
        √(∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2) ≤ C) :
    ∃ C, ∀ N : ℕ, ∫ t in (0 : ℝ)..(lam ^ (2 * α * (m : ℝ)) * T),
      (∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * shift lam α m a j t) ^ 2) *
        √(∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * shift lam α m a j t) ^ 2) ≤ C := by
  obtain ⟨C, hC⟩ := hnorm
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = lam ^ (-(2 * α * (m : ℝ))) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = lam ^ ((1 - 2 * α) * (m : ℝ)) * lam ^ (-(σ * (m : ℝ))) :=
    ⟨_, rfl⟩
  have hμ0 : 0 < μ := by
    rw [hμ]
    exact Real.rpow_pos_of_pos hlam _
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    exact mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.rpow_nonneg hlam.le _)
  have hT' : 0 ≤ lam ^ (2 * α * (m : ℝ)) * T := mul_nonneg (Real.rpow_nonneg hlam.le _) hT
  have hμT : μ * (lam ^ (2 * α * (m : ℝ)) * T) = T := by
    rw [hμ, ← mul_assoc, ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero, one_mul]
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ → ℝ, ∀ N u, F N u =
      (∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j u) ^ 2) *
        √(∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j u) ^ 2) := ⟨_, fun _ _ ↦ rfl⟩
  have hFc : ∀ N, ContinuousOn (F N) (Icc 0 T) := by
    intro N
    have hS : ContinuousOn
        (fun u ↦ ∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j u) ^ 2) (Icc 0 T) :=
      continuousOn_finsetSum _ fun j _ ↦ (continuousOn_const.mul (hc j)).pow 2
    rw [funext (hF N)]
    exact hS.mul (Real.continuous_sqrt.comp_continuousOn hS)
  refine ⟨c ^ 3 * (μ⁻¹ * C), fun N ↦ ?_⟩
  have hpt : ∀ t ∈ Icc 0 (lam ^ (2 * α * (m : ℝ)) * T),
      (∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * shift lam α m a j t) ^ 2) *
          √(∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * shift lam α m a j t) ^ 2) ≤
        c ^ 3 * F (m + N) (μ * t) := by
    intro t _
    obtain ⟨X, hX⟩ : ∃ X, X = ∑ j ∈ Finset.range N,
        (lam ^ (σ * ((m + j : ℕ) : ℝ)) * a (m + j) (μ * t)) ^ 2 := ⟨_, rfl⟩
    have hX0 : 0 ≤ X := by
      rw [hX]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSb : ∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * shift lam α m a j t) ^ 2 =
        c ^ 2 * X := by
      rw [hX, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : lam ^ (σ * (j : ℝ)) * lam ^ ((1 - 2 * α) * (m : ℝ)) =
          c * lam ^ (σ * ((m + j : ℕ) : ℝ)) := by
        have he : -(σ * (m : ℝ)) + σ * ((m + j : ℕ) : ℝ) = σ * (j : ℝ) := by
          push_cast
          ring
        rw [hcdef, mul_assoc (lam ^ ((1 - 2 * α) * (m : ℝ))),
          ← Real.rpow_add hlam (-(σ * (m : ℝ))), he, mul_comm]
      rw [shift, ← hμ]
      calc (lam ^ (σ * (j : ℝ)) * (lam ^ ((1 - 2 * α) * (m : ℝ)) * a (m + j) (μ * t))) ^ 2
          = (lam ^ (σ * (j : ℝ)) * lam ^ ((1 - 2 * α) * (m : ℝ)) * a (m + j) (μ * t)) ^ 2 := by
            ring
        _ = c ^ 2 * (lam ^ (σ * ((m + j : ℕ) : ℝ)) * a (m + j) (μ * t)) ^ 2 := by
            rw [h1]
            ring
    have hXY : X ≤ ∑ j ∈ Finset.range (m + N), (lam ^ (σ * (j : ℝ)) * a j (μ * t)) ^ 2 := by
      rw [Finset.sum_range_add, hX]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left (mul_sqrt_le_mul_sqrt (hX0.trans hXY) hXY)
      (pow_nonneg hc0 3)
    rw [hSb, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc0, hF]
    calc c ^ 2 * X * (c * √X) = c ^ 3 * (X * √X) := by ring
      _ ≤ _ := h2
  have hSbc : ContinuousOn
      (fun t ↦ ∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * shift lam α m a j t) ^ 2)
      (Icc 0 (lam ^ (2 * α * (m : ℝ)) * T)) :=
    continuousOn_finsetSum _ fun j _ ↦
      (continuousOn_const.mul (continuousOn_shift hlam hc m j)).pow 2
  have hGc : ContinuousOn (fun t ↦ c ^ 3 * F (m + N) (μ * t))
      (Icc 0 (lam ^ (2 * α * (m : ℝ)) * T)) :=
    continuousOn_const.mul ((hFc (m + N)).comp
      (continuous_const.mul continuous_id').continuousOn fun t ht ↦ by
        rw [hμ]
        exact shift_time_mem_Icc hlam m ht)
  have h1 : ∫ t in (0 : ℝ)..(lam ^ (2 * α * (m : ℝ)) * T),
      (∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * shift lam α m a j t) ^ 2) *
        √(∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * shift lam α m a j t) ^ 2) ≤
      ∫ t in (0 : ℝ)..(lam ^ (2 * α * (m : ℝ)) * T), c ^ 3 * F (m + N) (μ * t) :=
    intervalIntegral.integral_mono_on hT'
      ((hSbc.mul (Real.continuous_sqrt.comp_continuousOn hSbc)).intervalIntegrable_of_Icc hT')
      (hGc.intervalIntegrable_of_Icc hT') hpt
  have h2 : ∫ t in (0 : ℝ)..(lam ^ (2 * α * (m : ℝ)) * T), c ^ 3 * F (m + N) (μ * t) =
      c ^ 3 * (μ⁻¹ * ∫ u in (0 : ℝ)..T, F (m + N) u) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (f := F (m + N)) hμ0.ne', mul_zero, hμT,
      smul_eq_mul]
  have h3 : ∫ u in (0 : ℝ)..T, F (m + N) u ≤ C := by
    rw [funext (hF (m + N))]
    exact hC (m + N)
  calc _ ≤ _ := h1
    _ = c ^ 3 * (μ⁻¹ * ∫ u in (0 : ℝ)..T, F (m + N) u) := h2
    _ ≤ c ^ 3 * (μ⁻¹ * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hμ0.le))
        (pow_nonneg hc0 3)

/-- The time `4 / (k lam ^ m a_m (0))` is positive if shell `m` is above the threshold. -/
private theorem shell_time_pos {lam ν α γ : ℝ} {a : ℕ → ℝ → ℝ} (hlam : 1 < lam) (hν : 0 ≤ ν)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hγα : ν = 0 ∨ γ < 1 - 3 * α) (m : ℕ)
    (hbig : threshold lam ν α γ < lam ^ ((1 - 2 * α) * (m : ℝ)) * a m 0) :
    0 < 4 / (rate lam (lam ^ (2 * γ)) * (lam ^ m * a m 0)) := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  have hX : 0 < lam ^ ((1 - 2 * α) * (m : ℝ)) * a m 0 :=
    (threshold_nonneg hlam hν hγ hγ1 hγα).trans_lt hbig
  have ha0 : 0 < a m 0 := (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hlam0 _)).mp hX
  exact div_pos four_pos (mul_pos
    (rate_pos hlam0 (one_lt_weight hlam hγ) (weight_lt_sq hlam hγ1))
    (mul_pos (pow_pos hlam0 m) ha0))

/-- **Breakdown from the shells above a shell `m`, in the mean in time.** Let `lam > 1`,
`ν ≥ 0`, `0 < γ < 1`, `σ ≥ (1 + 2 γ) / 3`, and let `ν = 0` or `γ < 1 - 3 α` (so `α < 1 / 3` when
`ν > 0`). Let `a` be a solution of the dyadic model on `[0, T]` with a force `g`, such that
`g_j (t) ≥ 0` on `(0, T)` and `a_j (0) ≥ 0` for the shells `j ≥ m`, and such that the time
integrals `∫ t in 0..T, S_N (t) √(S_N (t))`, `S_N (t) = ∑ j < N, (lam ^ (σ j) a_j (t))²`, are
bounded in `N`. If `H = ∑ j < N₀, lam ^ (2 γ j) (lam ^ ((1 - 2 α) m) a_{m+j} (0))²` exceeds
`M²`, `M = threshold lam ν α γ`, for some `N₀`, then
`lam ^ (2 α m) T < lifespanBound lam γ H = 4 / (k √H)`. The data and the force on the shells
below `m` may have any sign: after the shift (`IsSolution.shift`) the shell below `m` enters
through its square. For `m = 0` this is `IsSolution.lt_lifespanBound_of_norm_integral`, to
which the proof reduces by the shift; for `N₀ = 1` it is
`IsSolution.lt_lifespanBound_of_shell_of_norm_integral`. This is a statement about every
solution with these bounds.

Why it matters: the breakdown can be read from the shells above any shell `m`, in the weight
`1 - 2 α` that the scaling of the model leaves invariant.
Proof idea: `IsSolution.lt_lifespanBound_of_norm_integral` for the shifted solution
(`IsSolution.shift`). Its force is nonnegative (`shiftForce_nonneg`) and its norm integrals are
bounded (`norm_integral_shift`). -/
theorem IsSolution.lt_lifespanBound_of_shift_of_norm_integral {lam ν α γ σ T : ℝ}
    {g a : ℕ → ℝ → ℝ} {N₀ : ℕ} (hlam : 1 < lam) (hν : 0 ≤ ν) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hγα : ν = 0 ∨ γ < 1 - 3 * α) (hσ : (1 + 2 * γ) / 3 ≤ σ) (m : ℕ)
    (hg : ∀ j, m ≤ j → ∀ t ∈ Ioo 0 T, 0 ≤ g j t) (ha : IsSolution lam ν α g T a)
    (h0 : ∀ j, m ≤ j → 0 ≤ a j 0)
    (hnorm : ∃ C, ∀ N : ℕ, ∫ t in (0 : ℝ)..T,
      (∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2) *
        √(∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2) ≤ C)
    (hbig : threshold lam ν α γ ^ 2 < ∑ j ∈ Finset.range N₀,
      lam ^ (2 * γ * (j : ℝ)) * (lam ^ ((1 - 2 * α) * (m : ℝ)) * a (m + j) 0) ^ 2) :
    lam ^ (2 * α * (m : ℝ)) * T < lifespanBound lam γ (∑ j ∈ Finset.range N₀,
      lam ^ (2 * γ * (j : ℝ)) * (lam ^ ((1 - 2 * α) * (m : ℝ)) * a (m + j) 0) ^ 2) := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  rcases le_or_gt T 0 with hT | hT
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hlam0.le _) hT).trans_lt
      (lifespanBound_pos hlam hγ hγ1 ((sq_nonneg _).trans_lt hbig))
  have hsum : ∑ j ∈ Finset.range N₀,
      lam ^ (2 * γ * (j : ℝ)) * Dyadic.shift lam α m a j 0 ^ 2 = ∑ j ∈ Finset.range N₀,
      lam ^ (2 * γ * (j : ℝ)) * (lam ^ ((1 - 2 * α) * (m : ℝ)) * a (m + j) 0) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Dyadic.shift, mul_zero]
  rw [← hsum] at hbig ⊢
  exact (ha.shift hlam0 m).lt_lifespanBound_of_norm_integral hlam hν hγ hγ1 hγα hσ
    (fun j t ht ↦ shiftForce_nonneg hlam0
      (fun i ↦ hg (m + i) (Nat.le_add_right m i) _ (shift_time_mem_Ioo hlam0 m ht)) j)
    (fun j ↦ by
      rw [Dyadic.shift, mul_zero]
      exact mul_nonneg (Real.rpow_nonneg hlam0.le _) (h0 (m + j) (Nat.le_add_right m j)))
    (norm_integral_shift hlam0 hT.le (fun j ↦ (ha j).1) m hnorm) hbig

/-- **Breakdown from one large shell, in the mean in time.** The case `N₀ = 1` of
`IsSolution.lt_lifespanBound_of_shift_of_norm_integral`. Let `lam > 1`, `ν ≥ 0`, `0 < γ < 1`,
`σ ≥ (1 + 2 γ) / 3`, and let `ν = 0` or `γ < 1 - 3 α` (so `α < 1 / 3` when `ν > 0`). Let `a` be a
solution of the dyadic model on `[0, T]` with a force `g`, such that `g_j (t) ≥ 0` on `(0, T)`
and `a_j (0) ≥ 0` for the shells `j ≥ m`, and such that the time integrals over `[0, T]` of the
cubes of the norms of index `σ` of the first `N` shells are bounded in `N`. If
`lam ^ ((1 - 2 α) m) a_m (0) > M`, `M = threshold lam ν α γ`, then
`T < 4 / (k lam ^ m a_m (0))`, `k = rate lam (lam ^ (2 γ))`; the right-hand side is
`lifespanBound lam γ ((lam ^ m a_m (0))²)`. The other shells of the datum play no role, and
below shell `m` neither do the signs. This is a statement about every solution with these
bounds.

Why it matters: one large shell is enough for the breakdown, and the time bound is explicit in
that shell.
Proof idea: the case `N₀ = 1` of `IsSolution.lt_lifespanBound_of_shift_of_norm_integral`,
rewritten with `lam ^ m = lam ^ ((1 - 2 α) m) lam ^ (2 α m)`. -/
theorem IsSolution.lt_lifespanBound_of_shell_of_norm_integral {lam ν α γ σ T : ℝ}
    {g a : ℕ → ℝ → ℝ} (hlam : 1 < lam) (hν : 0 ≤ ν) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hγα : ν = 0 ∨ γ < 1 - 3 * α) (hσ : (1 + 2 * γ) / 3 ≤ σ) (m : ℕ)
    (hg : ∀ j, m ≤ j → ∀ t ∈ Ioo 0 T, 0 ≤ g j t) (ha : IsSolution lam ν α g T a)
    (h0 : ∀ j, m ≤ j → 0 ≤ a j 0)
    (hnorm : ∃ C, ∀ N : ℕ, ∫ t in (0 : ℝ)..T,
      (∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2) *
        √(∑ j ∈ Finset.range N, (lam ^ (σ * (j : ℝ)) * a j t) ^ 2) ≤ C)
    (hbig : threshold lam ν α γ < lam ^ ((1 - 2 * α) * (m : ℝ)) * a m 0) :
    T < 4 / (rate lam (lam ^ (2 * γ)) * (lam ^ m * a m 0)) := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  have hM := threshold_nonneg hlam hν hγ hγ1 hγα
  have hk : 0 < rate lam (lam ^ (2 * γ)) :=
    rate_pos hlam0 (one_lt_weight hlam hγ) (weight_lt_sq hlam hγ1)
  have hsum : ∑ j ∈ Finset.range 1,
      lam ^ (2 * γ * (j : ℝ)) * (lam ^ ((1 - 2 * α) * (m : ℝ)) * a (m + j) 0) ^ 2 =
      (lam ^ ((1 - 2 * α) * (m : ℝ)) * a m 0) ^ 2 := by
    rw [Finset.sum_range_one, Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul, Nat.add_zero]
  have h := ha.lt_lifespanBound_of_shift_of_norm_integral (N₀ := 1) hlam hν hγ hγ1 hγα hσ m
    hg h0 hnorm (by
      rw [hsum]
      exact pow_lt_pow_left₀ hbig hM two_ne_zero)
  rw [hsum] at h
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = lam ^ ((1 - 2 * α) * (m : ℝ)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = lam ^ (2 * α * (m : ℝ)) := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    rw [hP]
    exact Real.rpow_pos_of_pos hlam0 _
  have hκP : lam ^ m = κ * P := by
    rw [hκ, hP, ← Real.rpow_add hlam0, ← Real.rpow_natCast]
    congr 1
    ring
  rw [← hκ] at hbig h
  have hX : 0 < κ * a m 0 := hM.trans_lt hbig
  rw [lifespanBound, horizon, Real.sqrt_sq hX.le, ← hP, lt_div_iff₀ (mul_pos hk hX)] at h
  have hden : 0 < rate lam (lam ^ (2 * γ)) * (κ * P * a m 0) := by
    have h1 := mul_pos (mul_pos hk hX) hP0
    linarith
  rw [hκP, lt_div_iff₀ hden]
  linarith

/-- **Breakdown from one large shell.** Let `lam > 1`, `ν ≥ 0`, `0 < γ < 1`,
`s > (1 + 2 γ) / 3`, and let `ν = 0` or `γ < 1 - 3 α` (so `α < 1 / 3` when `ν > 0`). Let `a` be
a solution of the dyadic model on `[0, T]` with a force `g`, such that `g_j (t) ≥ 0` on `(0, T)`
and `a_j (0) ≥ 0` for the shells `j ≥ m`, and with the weighted sup bound
`|a_j (t)| ≤ B lam ^ (-s j)` on `[0, T]`. If `lam ^ ((1 - 2 α) m) a_m (0) > M`,
`M = threshold lam ν α γ`, then `T < 4 / (k lam ^ m a_m (0))`, `k = rate lam (lam ^ (2 γ))`. This
is the uniform form of `IsSolution.lt_lifespanBound_of_shell_of_norm_integral`: the weighted
sup bound gives bounded norms of an index between `(1 + 2 γ) / 3` and `s`. This is a statement
about every solution with this bound.

Why it matters: the statement on data that are large in a norm (`IsSolution.exists_shell_lt`)
and the lower bound for the threshold (`div_le_threshold`) use this form.
Proof idea: `Regular.integral_norm_cube_le` for the index halfway between `(1 + 2 γ) / 3` and
`s`, then `IsSolution.lt_lifespanBound_of_shell_of_norm_integral`. -/
theorem IsSolution.lt_lifespanBound_of_shell {lam ν α γ s B T : ℝ} {g a : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hν : 0 ≤ ν) (hγ : 0 < γ) (hγ1 : γ < 1) (hγα : ν = 0 ∨ γ < 1 - 3 * α)
    (hs : (1 + 2 * γ) / 3 < s) (m : ℕ) (hg : ∀ j, m ≤ j → ∀ t ∈ Ioo 0 T, 0 ≤ g j t)
    (ha : IsSolution lam ν α g T a) (h0 : ∀ j, m ≤ j → 0 ≤ a j 0)
    (hreg : Regular lam s B T a)
    (hbig : threshold lam ν α γ < lam ^ ((1 - 2 * α) * (m : ℝ)) * a m 0) :
    T < 4 / (rate lam (lam ^ (2 * γ)) * (lam ^ m * a m 0)) := by
  rcases le_or_gt T 0 with hT | hT
  · exact hT.trans_lt (shell_time_pos hlam hν hγ hγ1 hγα m hbig)
  · exact ha.lt_lifespanBound_of_shell_of_norm_integral hlam hν hγ hγ1 hγα
      (σ := ((1 + 2 * γ) / 3 + s) / 2) (by linarith) m hg h0
      ⟨_, fun N ↦ hreg.integral_norm_cube_le hlam (by linarith) (fun j ↦ (ha j).1) hT.le N⟩
      hbig

/-- **Breakdown for data that are large in a norm of index below `1 - 2 α`.** Let `lam > 1`,
`ν ≥ 0`, `0 < γ < 1`, `s > (1 + 2 γ) / 3`, and let `ν = 0` or `γ < 1 - 3 α` (so `α < 1 / 3` when
`ν > 0`). Let `γ'` be any real number below `1 - 2 α`. Let `a` be a solution of the dyadic model
on `[0, T]` with a force
`g_j (t) ≥ 0` on `(0, T)`, with nonnegative data and with the weighted sup bound
`|a_j (t)| ≤ B lam ^ (-s j)` on `[0, T]`. If
`∑ j < N₀, lam ^ (2 γ' j) a_j (0)² > M² / (1 - lam ^ (-2 (1 - 2 α - γ')))`,
`M = threshold lam ν α γ`, for some `N₀`, then some shell `m < N₀` has
`lam ^ ((1 - 2 α) m) a_m (0) > M`, and `T < 4 / (k lam ^ m a_m (0))`. So the hypothesis
"the datum is large in the norm of index `γ'`" gives the breakdown for every `γ' < 1 - 2 α`,
with the threshold `M (γ) / (1 - lam ^ (-2 (1 - 2 α - γ')))^(1/2)`.

Why it matters: it gives the range of the index of the norm in which large data give the
breakdown: every real index below `1 - 2 α`. For an index `γ ≥ 1 - 2 α`, with `ν > 0` and
without force, there are large data all of whose solutions keep a weighted sup bound
(`exists_regular_of_index_ge` in `NavierStokes.Relax.Dyadic.SmallData`).
Proof idea: `exists_shell_of_sum_lt` gives a shell above the threshold in the weight
`1 - 2 α`, and `IsSolution.lt_lifespanBound_of_shell` applies to that shell. -/
@[answers unforced : all]
theorem IsSolution.exists_shell_lt {lam ν α γ γ' s B T : ℝ} {g a : ℕ → ℝ → ℝ} {N₀ : ℕ}
    (hlam : 1 < lam) (hν : 0 ≤ ν) (hγ : 0 < γ) (hγ1 : γ < 1) (hγα : ν = 0 ∨ γ < 1 - 3 * α)
    (hs : (1 + 2 * γ) / 3 < s) (hγ' : γ' < 1 - 2 * α) (hg : ∀ j, ∀ t ∈ Ioo 0 T, 0 ≤ g j t)
    (ha : IsSolution lam ν α g T a) (h0 : ∀ j, 0 ≤ a j 0) (hreg : Regular lam s B T a)
    (hbig : threshold lam ν α γ ^ 2 / (1 - lam ^ (-(2 * (1 - 2 * α - γ')))) <
      ∑ j ∈ Finset.range N₀, lam ^ (2 * γ' * (j : ℝ)) * a j 0 ^ 2) :
    ∃ m, m < N₀ ∧ threshold lam ν α γ < lam ^ ((1 - 2 * α) * (m : ℝ)) * a m 0 ∧
      T < 4 / (rate lam (lam ^ (2 * γ)) * (lam ^ m * a m 0)) := by
  obtain ⟨m, hm, hbigm⟩ := exists_shell_of_sum_lt hlam hγ' h0 hbig
  exact ⟨m, hm, hbigm, ha.lt_lifespanBound_of_shell hlam hν hγ hγ1 hγα hs m (fun j _ ↦ hg j)
    (fun j _ ↦ h0 j) hreg hbigm⟩

/-! ### Explicit families with a force -/

/-- **The premises of the main theorem hold together, with a force.** Let `lam > 1`, `ν ≥ 0`,
`0 < γ < 1`, and let `ν = 0` or `γ < 1 - 3 α`. For every weight `s ≥ 1` and every amplitude
`A > M`, `M = threshold lam ν α γ`, there are a time `T > 0`, a constant `B`, a force `g` and a
family `a` such that `a` is a solution of the dyadic model with the force `g` on `[0, T]`,
`g_j (t) ≥ 0` on `(0, T)`, `a_j (0) = A lam ^ (-s j) ≥ 0`, `|a_j (t)| ≤ B lam ^ (-s j)` on
`[0, T]`, and `a_0 (0)² > M²`. Since `s ≥ 1 > (1 + 2 γ) / 3`, these are the premises of
`IsSolution.lt_lifespanBound` with `N₀ = 1`; the `example` after this statement applies it.

Why it matters: for all `lam`, `ν`, `α`, `γ` in its range and every weight `s ≥ 1` the main
theorem is about at least one family on an interval of positive length.
Proof idea: the proof takes the family of `exists_forced_solution`: one family with a force for
each choice of the parameters. No solution of the model without force is constructed. -/
theorem exists_forced_above_threshold {lam ν α γ s A : ℝ} (hlam : 1 < lam) (hν : 0 ≤ ν)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hγα : ν = 0 ∨ γ < 1 - 3 * α) (hs : 1 ≤ s)
    (hA : threshold lam ν α γ < A) :
    ∃ (T B : ℝ) (g a : ℕ → ℝ → ℝ), 0 < T ∧ IsSolution lam ν α g T a ∧
      (∀ j, ∀ t ∈ Ioo 0 T, 0 ≤ g j t) ∧ (∀ j, a j 0 = A * lam ^ (-(s * (j : ℝ)))) ∧
      (∀ j, 0 ≤ a j 0) ∧ Regular lam s B T a ∧
      threshold lam ν α γ ^ 2 <
        ∑ j ∈ Finset.range 1, lam ^ (2 * γ * (j : ℝ)) * a j 0 ^ 2 := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  have hM := threshold_nonneg hlam hν hγ hγ1 hγα
  have hA0 : 0 < A := hM.trans_lt hA
  obtain ⟨g, a, ha, hg, ha0, hreg⟩ := exists_forced_solution (α := α) hlam.le hν hs hA0
  refine ⟨_, _, g, a, by positivity, ha, hg, ha0, fun j ↦ ?_, hreg, ?_⟩
  · rw [ha0]
    exact mul_nonneg hA0.le (Real.rpow_nonneg hlam0.le _)
  · rw [Finset.sum_range_one, Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul, ha0,
      Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one]
    exact pow_lt_pow_left₀ hA hM two_ne_zero

-- `IsSolution.lt_lifespanBound` applies to the families of `exists_forced_above_threshold`.
example {lam ν α γ s A : ℝ} (hlam : 1 < lam) (hν : 0 ≤ ν) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hγα : ν = 0 ∨ γ < 1 - 3 * α) (hs : 1 ≤ s) (hA : threshold lam ν α γ < A) :
    ∃ (T : ℝ) (g a : ℕ → ℝ → ℝ), 0 < T ∧ IsSolution lam ν α g T a ∧
      T < lifespanBound lam γ (∑ j ∈ Finset.range 1, lam ^ (2 * γ * (j : ℝ)) * a j 0 ^ 2) := by
  obtain ⟨T, B, g, a, hT, ha, hg, -, h0, hreg, hbig⟩ :=
    exists_forced_above_threshold hlam hν hγ hγ1 hγα hs hA
  exact ⟨T, g, a, hT, ha,
    ha.lt_lifespanBound hlam hν hγ hγ1 hγα (by linarith) hg h0 hreg hbig⟩

/-- **With a force, the weight condition of the main theorem cannot be weakened to
`s ≥ 1 / 3`.** Let `lam > 1`, `ν ≥ 0`, `0 < γ < 1`, and let `ν = 0` or `γ < 1 - 3 α`. For every
weight `w ≤ 1 / 3` and every `A > M`, `M = threshold lam ν α γ`, there are a force `g` with
`g_j (t) ≥ 0` for all `j` and `t` and a family `a`, with `a_j (t) = A lam ^ (-w j)` for all `t`,
that is a solution of the dyadic model with the force `g` on `[0, T]` for every `T`, with
`a_j (0) ≥ 0`, `|a_j (t)| ≤ A lam ^ (-w j)` on `[0, T]`, and `a_0 (0)² > M²`. This is the
statement.

Why it matters: its consequence is that every premise of `IsSolution.lt_lifespanBound` except
`s > (1 + 2 γ) / 3` holds, with `N₀ = 1`, on every interval; `g` and `a` do not depend on `T`,
so `lifespanBound lam γ H₀` is one number, and the conclusion `T < lifespanBound lam γ H₀`
fails for every `T` that is at least that number. This is about the model with a force and
says nothing about the model without force.
Proof idea: the family is the stationary one of `exists_stationary_solution`. Only the sign of
the force is asked; its size is described there. -/
theorem exists_stationary_above_threshold {lam ν α γ w A : ℝ} (hlam : 1 < lam) (hν : 0 ≤ ν)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hγα : ν = 0 ∨ γ < 1 - 3 * α) (hw : w ≤ 1 / 3)
    (hA : threshold lam ν α γ < A) :
    ∃ g a : ℕ → ℝ → ℝ, (∀ T, IsSolution lam ν α g T a) ∧ (∀ j t, 0 ≤ g j t) ∧
      (∀ j t, a j t = A * lam ^ (-(w * (j : ℝ)))) ∧ (∀ j, 0 ≤ a j 0) ∧
      (∀ T, Regular lam w A T a) ∧
      threshold lam ν α γ ^ 2 <
        ∑ j ∈ Finset.range 1, lam ^ (2 * γ * (j : ℝ)) * a j 0 ^ 2 := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  have hM := threshold_nonneg hlam hν hγ hγ1 hγα
  have hA0 : 0 ≤ A := hM.trans hA.le
  obtain ⟨g, a, hsol, hg, ha, hreg⟩ :=
    exists_stationary_solution (α := α) hlam.le hν hw hA0
  refine ⟨g, a, hsol, hg, ha, fun j ↦ ?_, hreg, ?_⟩
  · rw [ha]
    exact mul_nonneg hA0 (Real.rpow_nonneg hlam0.le _)
  · rw [Finset.sum_range_one, Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul, ha,
      Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one]
    exact pow_lt_pow_left₀ hA hM two_ne_zero

/-- **A lower bound for the threshold, without an existence hypothesis.** For `lam > 1`,
`ν > 0`, `0 < γ < 1` and `γ < 1 - 3 α`:
`ν / (lam ^ (2 - 4 α) - lam ^ (2 α)) ≤ threshold lam ν α γ`.

Why it matters: so the threshold is positive for `ν > 0`, with an explicit lower bound and
without an existence hypothesis.
Proof idea: the family `a_j = A lam ^ (-(1 - 2 α) j)`, constant in time, with `A` the left-hand
side, solves the model for all time with a force on shell `0` only, and it has the weighted sup
bound of weight `1 - 2 α > (1 + 2 γ) / 3`; if `A` were above the threshold,
`IsSolution.lt_lifespanBound_of_shell` would bound its time of existence. -/
theorem div_le_threshold {lam ν α γ : ℝ} (hlam : 1 < lam) (hν : 0 < ν) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hγα : γ < 1 - 3 * α) :
    ν / (lam ^ (2 - 4 * α) - lam ^ (2 * α)) ≤ threshold lam ν α γ := by
  have hlam0 : 0 < lam := one_pos.trans hlam
  have hD : 0 < lam ^ (2 - 4 * α) - lam ^ (2 * α) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt hlam (by linarith))
  obtain ⟨A, hAdef⟩ : ∃ A, A = ν / (lam ^ (2 - 4 * α) - lam ^ (2 * α)) := ⟨_, rfl⟩
  have hA : 0 < A := by
    rw [hAdef]
    exact div_pos hν hD
  have hνA : ν = A * (lam ^ (2 - 4 * α) - lam ^ (2 * α)) := by
    rw [hAdef, div_mul_cancel₀ _ hD.ne']
  rw [← hAdef]
  -- suppose that `A = ν / (lam ^ (2 - 4 α) - lam ^ (2 α))` is above the threshold
  by_contra hlt
  -- the stationary family `a_j = A lam ^ (-(1 - 2 α) j)` and the force that balances it
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ → ℝ, ∀ j t, a j t = A * lam ^ (-((1 - 2 * α) * (j : ℝ))) :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ → ℝ, ∀ j t, g j t =
      -(-(ν * lam ^ (2 * α * (j : ℝ))) * a j t + lam ^ j * below a j t ^ 2 -
        lam ^ (j + 1) * a j t * a (j + 1) t) := ⟨_, fun _ _ ↦ rfl⟩
  have hapos : ∀ j t, 0 < a j t := by
    intro j t
    rw [ha]
    exact mul_pos hA (Real.rpow_pos_of_pos hlam0 _)
  -- the force is nonnegative: with this `A` it vanishes on the shells `j ≥ 1`
  have hgnn : ∀ j t, 0 ≤ g j t := by
    intro j t
    have h2 : 0 ≤ ν * lam ^ (2 * α * (j : ℝ)) * a j t :=
      mul_nonneg (mul_nonneg hν.le (Real.rpow_nonneg hlam0.le _)) (hapos j t).le
    have h3 : 0 ≤ lam ^ (j + 1) * a j t * a (j + 1) t :=
      mul_nonneg (mul_nonneg (pow_nonneg hlam0.le _) (hapos j t).le) (hapos (j + 1) t).le
    rw [hg]
    cases j with
    | zero =>
      rw [below_zero]
      linarith
    | succ i =>
      have hX : lam ^ (2 - 4 * α) * (lam ^ (2 * α * ((i + 1 : ℕ) : ℝ)) *
          lam ^ (-((1 - 2 * α) * ((i + 1 : ℕ) : ℝ)))) =
          lam ^ (i + 1) * (lam ^ (-((1 - 2 * α) * (i : ℝ)))) ^ 2 := by
        rw [← Real.rpow_natCast lam (i + 1),
          ← Real.rpow_mul_natCast hlam0.le (-((1 - 2 * α) * (i : ℝ))) 2, ← Real.rpow_add hlam0,
          ← Real.rpow_add hlam0, ← Real.rpow_add hlam0]
        congr 1
        push_cast
        ring
      have hY : lam ^ (2 * α) * (lam ^ (2 * α * ((i + 1 : ℕ) : ℝ)) *
          lam ^ (-((1 - 2 * α) * ((i + 1 : ℕ) : ℝ)))) =
          lam ^ (i + 1 + 1) * lam ^ (-((1 - 2 * α) * ((i + 1 : ℕ) : ℝ))) *
            lam ^ (-((1 - 2 * α) * ((i + 1 + 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast lam (i + 1 + 1), ← Real.rpow_add hlam0, ← Real.rpow_add hlam0,
          ← Real.rpow_add hlam0, ← Real.rpow_add hlam0]
        congr 1
        push_cast
        ring
      have hzero : -(-(ν * lam ^ (2 * α * ((i + 1 : ℕ) : ℝ))) * a (i + 1) t +
          lam ^ (i + 1) * below a (i + 1) t ^ 2 -
            lam ^ (i + 1 + 1) * a (i + 1) t * a (i + 1 + 1) t) = 0 := by
        rw [below_succ, ha, ha, ha, hνA]
        linear_combination (A ^ 2) * hX - (A ^ 2) * hY
      rw [hzero]
  -- the family solves the model with this force for all time, with the weighted sup bound of
  -- weight `1 - 2 α`
  have hgr : g = fun j t ↦ -rhs lam ν α 0 a j t := by
    funext j t
    rw [hg, rhs, Pi.zero_apply, Pi.zero_apply, add_zero]
  have hsol : ∀ T, IsSolution lam ν α g T a := fun T ↦ by
    rw [hgr]
    exact isSolution_of_const lam ν α T fun j t ↦ by rw [ha, ha]
  have hreg : ∀ T, Regular lam (1 - 2 * α) A T a := by
    intro T t _ j
    rw [abs_of_pos (hapos j t), ha]
  have hbig : threshold lam ν α γ < lam ^ ((1 - 2 * α) * ((0 : ℕ) : ℝ)) * a 0 0 := by
    rw [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul, ha, Nat.cast_zero, mul_zero,
      neg_zero, Real.rpow_zero, mul_one]
    exact not_le.mp hlt
  -- the breakdown from shell `0` bounds the time of existence of this family: a contradiction
  have h := IsSolution.lt_lifespanBound_of_shell hlam hν.le hγ hγ1 (Or.inr hγα)
    (s := 1 - 2 * α) (by linarith) 0 (fun j _ t _ ↦ hgnn j t)
    (hsol (4 / (rate lam (lam ^ (2 * γ)) * (lam ^ 0 * a 0 0)) + 1))
    (fun j _ ↦ (hapos j 0).le) (hreg _) hbig
  linarith

end NavierStokes.Dyadic
