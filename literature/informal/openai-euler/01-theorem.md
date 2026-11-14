# The theorem

This text proves, in words, the finite-time blowup theorem for the unforced Euler equations of
OpenAI, *Finite time blowup for the Euler equation* (2026), which we call the Euler paper. It
follows the proof that BlowupZoo checks in Lean. Every step names the Lean declarations that
prove it, and a script checks each name against the Lean sources.

## In mathematics

The unforced incompressible Euler equations on $\mathbb{R}^3$ are

$$
\partial_t u + (u \cdot \nabla) u + \nabla p = 0, \qquad \nabla \cdot u = 0, \qquad u(\cdot, 0) = u_0 .
$$

Here $u(t, x) \in \mathbb{R}^3$ is the velocity of the fluid and $p(t, x) \in \mathbb{R}$ its
pressure. The initial velocity $u_0$ is taken smooth, compactly supported and divergence free; the
paper writes $C^\infty_{c,\sigma}(\mathbb{R}^3)$ for this class. Such a datum has a unique smooth
solution on a maximal time interval $[0, T_*(u_0))$, and local existence gives $T_*(u_0) > 0$. The
question is whether $T_*$ can be finite.

**Theorem 1.1** ([Theorem 1.1, p. 1](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=1)).
There is $u_0 \in C^\infty_{c,\sigma}(\mathbb{R}^3)$ with $0 < T_*(u_0) < \infty$. Its smooth Euler
solution satisfies

$$
\limsup_{t \uparrow T_*} \|\nabla u(t)\|_{L^\infty} = \infty, \qquad
\int_0^{T_*} \|\operatorname{curl} u(t)\|_{L^\infty} \, dt = \infty .
$$

Three things are worth noticing. The theorem is an existence statement: it gives one initial
velocity, and says nothing about other data. The second conclusion is the sharper one. By the
criterion of Beale, Kato and Majda a smooth solution continues past a time $T$ as long as the
vorticity integral up to $T$ is finite, so its divergence is what a singularity at $T_*$ must
look like. Finally, the lifespan is not computed. The proof shows $T_* \le T_\infty$ for the
accumulation time $T_\infty$ of the construction, and the solution may break down earlier. The
Lean proof has no $T_\infty$: it bounds $T_*$ by the horizon of every stage, and by the length
$S_{\mathrm{base}} \le 1$ of the base interval.

## As Lean states it

The statement file `ComparatorChallenges/Euler.lean` states the theorem with ordinary functions
$u_0 : \mathbb{R}^3 \to \mathbb{R}^3$, $v : \mathbb{R}^3 \to \mathbb{R} \to \mathbb{R}^3$ and
$p : \mathbb{R}^3 \to \mathbb{R} \to \mathbb{R}$, position before time, and with its own definitions,
which import only Mathlib. The library proves the same statement under the same name. This is
the theorem whose dependency closure the rest of this text walks through.

**Lean statement.** [`Euler.exists_compact_smooth_euler_singularity`](../../../Euler/Comparator/Solution.lean#L71)

The clauses read as follows, in order.

- `InitialVelocityConditionDecay u₀`: the datum is smooth and divergence free, and each of its
  derivatives decays faster than every power of $|x|$. With `HasCompactSupport u₀` this is the class
  $C^\infty_{c,\sigma}$. The datum is not zero.
- `0 < Tstar ∧ Tstar ≤ 1`: the lifespan is a positive real number, so it is finite, and it is at
  most one.
- `EulerSobolevExistenceAndSmoothnessR3On (Ico 0 Tstar) u₀ v p`: the pair $(v, p)$ solves the
  equations on $[0, T_*)$ in a named class. In it $v(t)$ is smooth in $x$ at each time, every
  spatial derivative of $v(t)$ is square integrable and continuous in time as a map into $L^2$, and
  there is a field $w$ of the same kind that is the derivative of $t \mapsto v(t)$ in $L^2$ and
  satisfies $w + (v \cdot \nabla) v = -\nabla p$ at every point and every interior time.
- The energy $\int |v(t, x)|^2 \, dx$ is bounded on $[0, T_*)$.
- Maximality: for every $T > 0$, a solution in this class exists on the closed interval $[0, T]$
  exactly when $T < T_*$. This is how the statement says that $T_*$ is the maximal lifespan.
- Before $T_*$ nothing blows up: on every $[0, T]$ with $T < T_*$ the $C^1$ norm
  $\sup_x |v| + \sup_x \|\nabla v\|$ is bounded and the vorticity integral is finite.
- At $T_*$ the upper limit of the $C^1$ norm is infinite, and the integral over $[0, T_*)$ of
  $\sup_x |\operatorname{curl} v(t, x)|$ is infinite. Both are stated in $[0, \infty]$, where `⊤` is
  $+\infty$ and `∫⁻` is the lower Lebesgue integral.
- No global solution: no pair $(w, q)$ is a smooth solution on $[0, \infty) \times \mathbb{R}^3$ from
  $u_0$ with square integrable velocity and one energy bound for all times. This is the class
  `EulerExistenceAndSmoothnessR3`, the analogue for the Euler equations of alternative (C) of the
  Clay problem, with zero viscosity and no force.

The statement sheet of level 6 (`literature/sheets/level-6.pdf`) sets Theorem 1.1 against this
statement clause by clause, in fifteen rows, and we do not repeat it here. In short, the Lean
statement has the two conclusions of the theorem, with the gradient clause in the form of the $C^1$
norm, and five conclusions that the paper does not state: $T_* \le 1$, the energy bound, the
bounds before $T_*$, and the absence of a global solution in the wider class. A second theorem
of the library,
[`exists_compact_smooth_euler_gradient_blowup`](../../../Euler/Comparator/Solution.lean#L105 "outside"),
is a separate existence statement, for the upper limit of the gradient alone; its proof uses the
same datum and the same solution.

Inside the library, Theorem 1.1 is first proved for the datum that the construction produces, in
the library's own definitions:
[`initialDatum_blowup`](../../../Euler/Outline.lean#L290). Sections 3 to 12 prove that theorem.
[§](13-statement.md) carries it to the statement above.

**Scope.** One initial velocity. The theorem does not say that other data blow up, and it gives no
rate.

**Lean.** [`Euler.exists_compact_smooth_euler_singularity`](../../../Euler/Comparator/Solution.lean#L71 "alone"),
the main theorem;
[`EulerPacketInduction.initialDatum_blowup`](../../../Euler/Outline.lean#L290 "alone"),
Theorem 1.1 for the constructed datum.

**Paper.** [Theorem 1.1 and the equations (1.1), p. 1](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=1).
