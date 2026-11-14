# The theorems

This text proves, in words, the breakdown theorem for the forced Navier–Stokes equations of
OpenAI, *Finite time blowup for Navier–Stokes* (2026), which we call the Navier–Stokes paper, and
its periodic corollary. It follows the proof that BlowupZoo checks in Lean. Every step names the
Lean declarations that prove it, and a script checks each name against the Lean sources.

## In mathematics

The incompressible Navier–Stokes equations with viscosity $\nu > 0$ and an external force $f$ are

$$
\partial_t u + (u \cdot \nabla) u - \nu \Delta u + \nabla p = f, \qquad \nabla \cdot u = 0, \qquad u(\cdot, 0) = u^\circ .
$$

Here $u(x, t) \in \mathbb{R}^3$ is the velocity and $p(x, t)$ the pressure. The question is whether a
solution with smooth data can become unbounded in finite time while its kinetic energy stays
bounded. The answer of the paper is yes, when the force is part of the data.

**Theorem 1.1** ([Theorem 1.1, p. 1](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=1)).
For every $\nu > 0$ there are a force $f \in C_c^\infty(\mathbb{R}^3 \times (0, \infty); \mathbb{R}^3)$, a
compact set $K \subset \mathbb{R}^3$, and smooth velocity and pressure fields $u, p$ on
$\mathbb{R}^3 \times [0, 1)$ that solve the equations with $u(\cdot, 0) = 0$, such that
$\operatorname{supp} u(\cdot, t) \cup \operatorname{supp} p(\cdot, t) \subset K$ for every $0 \le t < 1$ and

$$
\sup_{0 \le t < 1} \| u(t) \|_{L^2(\mathbb{R}^3)} < \infty, \qquad \limsup_{t \uparrow 1} \| u(t) \|_{L^\infty(\mathbb{R}^3)} = \infty .
$$

Consequently there is no smooth solution on $\mathbb{R}^3 \times [0, \infty)$ with the same force and
initial datum whose kinetic energy is uniformly bounded.

**Corollary 10.6** ([Corollary 10.6, p. 125](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=125)).
For every $\nu > 0$ there is a smooth force on $\mathbb{T}^3 \times [0, \infty)$, compactly supported in
time, for which the solution of the periodic equations with zero initial velocity is smooth on
$[0, 1)$ and has $\limsup_{t \uparrow 1} \| U(t) \|_{L^\infty(\mathbb{T}^3)} = \infty$. Before time one its
velocity and pressure are supported in a fixed compact subset of the open cube
$Q_0 = (-1/2, 1/2)^3$. There is no global smooth periodic solution for the same datum and force.

Three things are worth noticing. The fluid starts at rest: everything is driven by the force. The
force is smooth and compactly supported in space and time, also across the singular time $t = 1$,
so the singularity is not put in by hand at the level of the data. And the theorem is an
existence statement, for every viscosity: it gives one force for each $\nu$, and says nothing
about other forces or about the unforced equations.

The last sentence of the theorem is alternative (C) of the problem statement of the Clay
Mathematics Institute (C. L. Fefferman, *Existence and smoothness of the Navier–Stokes equation*),
and the corollary is alternative (D).

## As Lean states them

The statement file `ComparatorChallenges/NavierStokes.lean` states the two alternatives with
ordinary functions $u^\circ : \mathbb{R}^3 \to \mathbb{R}^3$, $f, v : \mathbb{R}^3 \to \mathbb{R} \to
\mathbb{R}^3$ and $p : \mathbb{R}^3 \to \mathbb{R} \to \mathbb{R}$, position before time, and with
definitions that import only Mathlib; they are taken from the formalization of the Clay problem in
Formal Conjectures. The library proves the same two statements under the same names. They are
the theorems whose dependency closure the rest of this text walks through.

**Lean statement.** [`NavierStokes.Comparator.navier_stokes_breakdown_R3`](../../../NavierStokes/Comparator/Solution.lean#L45)
[`NavierStokes.Comparator.navier_stokes_breakdown_periodic`](../../../NavierStokes/Comparator/Solution.lean#L58)

The clauses read as follows.

- `InitialVelocityConditionDecay u₀`: the datum is smooth and divergence free, and each of its
  derivatives decays faster than every power of $|x|$. In the proof it is zero.
- `ForceConditionDecay f`: the force is smooth on $\mathbb{R}^3 \times [0, \infty)$, and each of its
  derivatives in $(x, t)$ decays faster than every power of $|x| + t$. In the proof it has compact
  support.
- `NavierStokesExistenceAndSmoothnessRn nu u₀ f v p`: the pair $(v, p)$ is smooth on
  $\mathbb{R}^3 \times [0, \infty)$, solves the equations there with the datum $u^\circ$, and
  $v(t)$ is square integrable with one energy bound for all $t \ge 0$. The theorem says that no
  such pair exists.
- In the periodic statement the datum and the force have period one in each coordinate, the decay
  of the force is in time only, and a solution is a smooth pair with periodic velocity and
  periodic pressure. No energy bound is asked.

The statement sheet of level 7 (`literature/sheets/level-7.pdf`) sets these two statements against
the text of the Clay problem, and the two library theorems below against Theorem 1.1 and
Corollary 10.6, clause by clause; we do not repeat it here.

Inside the library the two results of the paper are proved first, in the library's own
definitions, with time as the first coordinate of spacetime:
[`NavierStokesR3.theorem_1_1`](../../../NavierStokes/R3/Theorem.lean#L52) is Theorem 1.1, and
[`NavierStokes.PeriodicPaper.periodic_corollary`](../../../NavierStokes/Periodic/Paper/Theorem.lean#L307)
is Corollary 10.6. Both are derived from one theorem,
[`theorem_1_1_with_initial_rest`](../../../NavierStokes/Outline.lean#L276), which adds that the
constructed flow is at rest for $|t| \le 3/8$. The properties of the constructed flow are the record
[`CandidateProperties`](../../../NavierStokes/R3/ProblemStatement.lean#L115).
[§](12-statement.md) carries the two results to the statements above.

**Scope.** Every viscosity $\nu > 0$, and for each one force. The initial velocity is zero.

**Lean.** [`NavierStokes.Comparator.navier_stokes_breakdown_R3`](../../../NavierStokes/Comparator/Solution.lean#L45 "alone")
and
[`NavierStokes.Comparator.navier_stokes_breakdown_periodic`](../../../NavierStokes/Comparator/Solution.lean#L58 "alone"),
the main theorems;
[`NavierStokesR3.theorem_1_1_with_initial_rest`](../../../NavierStokes/Outline.lean#L276 "alone"),
Theorem 1.1 with the initial rest;
[`NavierStokesR3.theorem_1_1`](../../../NavierStokes/R3/Theorem.lean#L52 "alone"),
Theorem 1.1.

**Paper.** [Theorem 1.1 and the equations (1.1), p. 1](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=1);
[Corollary 10.6, p. 125](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=125).
