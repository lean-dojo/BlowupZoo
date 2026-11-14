# From Theorem 1.1 to the Lean statement

## What it does and why it is needed

Sections 3 to 12 prove Theorem 1.1 in the library's own language: a datum that is a smooth $L^2$
field, a lifespan that is a record, and a maximal solution given by its evolutions on the intervals
$[0, T]$, $T < T_*$. The statement of Section 1 is written with plain functions and with
definitions that import only Mathlib, so that it can be read without the library. This section
connects the two. Most of it is translation. One clause is not: the statement also says that no
global solution exists in a class much larger than the one in which the lifespan is defined, and
that needs an argument which is not in the paper.

## The translation

The maximal solution is made into total functions $v(x, t)$ and $p(x, t)$, equal to the evolution
for $0 \le t < T_*$ and to zero elsewhere. The clauses of the statement then follow one by one.

- The datum is smooth, divergence free, compactly supported and not zero; compact support gives
  the decay of every derivative.
- $0 < T_* \le 1$, from $T_* \le S_{\mathrm{base}} \le 1$.
- $(v, p)$ is a solution on $[0, T_*)$ in the Sobolev class of the statement, and for every
  $T > 0$ a solution in that class exists on $[0, T]$ exactly when $T < T_*$. Both directions use
  that the class of the statement and the evolutions of Section 12 are the same thing on a closed
  interval $[0, T]$ with $T > 0$: an evolution gives a solution in the class, and a solution in the
  class gives an evolution. The hypothesis $T > 0$ is part of both Lean theorems and of the
  statement of Section 1; an interval of length zero is not considered.
- The energy is constant in time, so it is bounded.
- On $[0, T]$ with $T < T_*$ the solution is an evolution, so its $C^1$ norm is bounded and its
  vorticity integral is finite. At $T_*$ the upper limit of the $C^1$ norm is infinite because the
  gradient alone is unbounded, and the vorticity integral is infinite, both by Section 12.

## No global solution in the wider class

Let $(w, q)$ be a pair in the class `EulerExistenceAndSmoothnessR3`: smooth in $(x, t)$ on
$\mathbb{R}^3 \times [0, \infty)$, a solution of the equations from $u_0$, with $w(t) \in L^2$ and
one energy bound. Nothing is assumed about the derivatives of $w$ at infinity, so $w$ is not known
to be an evolution in the sense of Section 12, and uniqueness cannot be applied directly. The
argument has four steps.

1. *The vorticity of the maximal solution stays in one ball.* Each stage solution has its vorticity
   in a fixed ball, the closed ball of radius $2$ plus a bound on the displacement of particles,
   because vorticity is carried by the flow and the initial vorticity is supported in the ball of
   radius $2$. The ball is the same for all stages, because the displacements that the stages add
   are summable. Every stage solution exists on $[0, S]$ for $S < T_*$, since $T_*$ is at most the
   horizon of every stage ([§](11-limit.md)). The stage solutions converge to the maximal solution
   in $H^3$ on every such $[0, S]$, so their vorticities converge pointwise, and the limit has its
   vorticity in the same ball for all $t < T_*$.
2. *A solution of the wider class with compactly supported initial vorticity is an evolution for a
   short time.* Three things have to be recovered from the class: a compact set that holds the
   vorticity, bounds in $L^2$ for the derivatives of $w$, and the equation in the form of
   Section 12.

   *(a) The vorticity stays in one ball.* Let the initial vorticity vanish outside the ball of
   radius $A$. Let $M$ bound $|w|$ on the compact set $[0, 1] \times \{ |x| \le A + 1 \}$, and put
   $\delta = \min ( 1, 1 / (2M) )$, so that $\delta M < 1$. The claim is that
   $\operatorname{curl} w(t)$ vanishes outside the ball of radius $A + 1$ for $0 \le t \le \delta$. Neither
   $w$ nor $\nabla w$ is known to be bounded on $\mathbb{R}^3$, so the particle paths of $w$ are
   not known to exist on a whole time interval. The proof uses truncations instead. Let $E$ be the energy bound of
   the class, $\int |w(t, x)|^2 \, dx < E$ for all $t \ge 0$. Write $w(t) = \operatorname{curl} \psi$
   with the radial potential $\psi(x) = - x \times \int_0^1 s \, w(t, s x) \, ds$, and for $R > 0$ let
   $w_R(t) = \operatorname{curl} ( \chi_R \psi )$ with a cutoff $\chi_R$ that is one on $|x| \le R$ and
   zero outside $|x| \le 2R$. Then $w_R(t)$ is smooth and divergence free, it equals $w(t)$ on
   $|x| < R$, and

   $$
   \int | w_R(t, x) |^2 \, dx \le C_{\mathrm{tr}} \, E ,
   $$

   with a constant $C_{\mathrm{tr}}$ that depends neither on $R$ nor on $w$. The flow of $w_R$
   exists on all of space and preserves volume. Fix $T \le \delta$ and follow this flow backward
   from the time $T$ to the time $0$; call the maps $X_s$, $0 \le s \le T$. Two facts tie these
   paths to the vorticity. A backward path that stays in $|x| < R$ is a particle path of $w$
   itself, and the vorticity of $w$ does not vanish along it if it does not vanish at its start;
   so such a path ends in the support of the initial vorticity. And for $R \ge A + 2$, when
   $w_R = w$ on the ball of radius $A + 1$, a point of that support moves forward by less than
   $\delta M < 1$, so it stays in that ball. Together: a point $x$ with $|x| > A + 1$ and
   $\operatorname{curl} w(T, x) \ne 0$ has, for every $R \ge A + 2$, a backward path that reaches
   $|X_s x| \ge R$.

   Such points are few. Let $Z$ be a measurable set of them inside the ball of radius $K_0$, and
   let $R > K_0$ be as above, $R \ge A + 2$. The path from a point $x \in Z$ has length at least
   $R - K_0$, so by the
   Cauchy–Schwarz inequality in time

   $$
   (R - K_0)^2 \le \Big( \int_0^T | w_R ( T - s, X_s x ) | \, ds \Big)^2 \le T \int_0^T | w_R ( T - s, X_s x ) |^2 \, ds .
   $$

   Integrate over $x \in Z$. Each $X_s$ preserves volume, so the integral of the right side over
   all of space is $T \int_0^T \! \int | w_R (T - s, y) |^2 \, dy \, ds \le C_{\mathrm{tr}} E \, T^2$.
   Therefore

   $$
   | Z | \le \frac{C_{\mathrm{tr}} \, E \, T^2}{(R - K_0)^2} \qquad \text{for every } R > K_0 \text{ with } R \ge A + 2 ,
   $$

   and $|Z| = 0$. This is a statement about measure, and continuity makes it a statement about
   points. If $\operatorname{curl} w(T, x) \ne 0$ at one point with $|x| > A + 1$, the same holds on a
   small ball of radius $r$ around $x$, which is a set $Z$ of positive measure inside the radius
   $K_0 = |x| + r$. So the vorticity vanishes at every point outside the ball of radius $A + 1$.

   *(b) Bounds for all derivatives.* Since $w$ is divergence free,
   $\Delta w = - \operatorname{curl} \operatorname{curl} w$. This field is supported in the ball of
   (a), and it is smooth on $[0, \delta] \times \mathbb{R}^3$, so each of its spatial derivatives is
   bounded in $L^2$ uniformly on $[0, \delta]$. An equation for $\Delta w$ determines $w$ only up
   to a harmonic field, and no bound on $\Delta w$ controls that part. The class supplies the
   missing control: $w(t)$ is square integrable, with the bound $E$, and a harmonic function that
   is square integrable on $\mathbb{R}^3$ is zero. The proof does not invert the Laplacian. For a
   component $h$ of $w(t)$ and a cutoff $\eta$, two integrations by parts give

   $$
   \int | \nabla ( \eta h ) |^2 = \int h^2 \, | \nabla \eta |^2 - \int \eta^2 \, h \, \Delta h ,
   $$

   and with cutoffs that increase to one and have bounded gradients, Fatou's lemma gives

   $$
   \int | \nabla h |^2 \le C \int h^2 + \int ( \Delta h )^2 .
   $$

   The energy enters through the first term on the right. The same inequality applies to each
   derivative $\partial_i h$, which is now known to be square integrable and whose Laplacian
   $\partial_i \Delta h$ is again compactly supported. By induction every spatial derivative of
   $w$ is bounded in $L^2$, uniformly on $[0, \delta]$.

   *(c) The equation.* The field $w$ satisfies the projected Euler equation against smooth
   compactly supported divergence-free test fields, and these are dense in the divergence-free
   fields of $L^2$. With the bounds of (b) this makes $w$ an evolution on $[0, \delta]$.
3. *Identification.* The set of times $t \in [0, S]$ up to which $w$ agrees with the maximal
   solution is closed and contains $0$. At such a time the vorticity of $w$ is that of the maximal
   solution, hence compactly supported, so by step 2 the restarted $w$ is an evolution on a short
   interval and agrees there with the maximal solution by uniqueness. So the set is open to the
   right, and $w = v$ on $[0, T_*)$.
4. *Contradiction.* The field $w$ is smooth on the compact set $K \times [0, T_*]$, where $K$ is the
   ball of step 1, so its vorticity is bounded there by some $M$. Since the vorticity of $v = w$
   vanishes outside $K$, $\| \operatorname{curl} v(t) \|_\infty \le M$ for all $t < T_*$, and the
   vorticity integral is at most $M T_*$. This contradicts Section 12.

The last step is where a global solution differs from the maximal one: it is smooth at $T_*$ too.
[§](lemmas.json#transfer) has the Lean form of the equivalence of classes and of step 4.

**Lean.** [`Euler.ComparatorBridge.maximalVelocityExtension`](../../../Euler/Comparator/Maximal/Fields.lean#L58),
the solution as a total function;
[`Euler.ComparatorBridge.maximal_sobolevSolution`](../../../Euler/Comparator/Maximal/Solution.lean#L106),
it is a solution in the Sobolev class on $[0, T_*)$;
[`Euler.ComparatorBridge.exists_sobolevSolution_iff`](../../../Euler/Comparator/Bridge/Sobolev.lean#L207)
and
[`Euler.ComparatorBridge.maximal_sobolev_existence_iff`](../../../Euler/Comparator/Maximal/Solution.lean#L133),
existence in the class on $[0, T]$ exactly when $T < T_*$;
[`Euler.ComparatorBridge.maximalVelocityExtension_bounded_energy`](../../../Euler/Comparator/Maximal/Fields.lean#L136),
[`Euler.ComparatorBridge.maximalVelocityExtension_c1_locally_bounded`](../../../Euler/Comparator/Maximal/Fields.lean#L145),
[`Euler.ComparatorBridge.maximalVelocityExtension_vorticity_locally_integrable`](../../../Euler/Comparator/Maximal/Fields.lean#L159),
[`Euler.ComparatorBridge.maximalVelocityExtension_c1_limsup`](../../../Euler/Comparator/Maximal/Fields.lean#L174)
and
[`Euler.ComparatorBridge.maximalVelocityExtension_vorticity_integral`](../../../Euler/Comparator/Maximal/Fields.lean#L206),
the energy and the clauses before and at $T_*$;
[`EulerPacketInduction.initialDatum_compact`](../../../Euler/Breakdown/FiniteLifespan.lean#L41)
and
[`EulerPacketInduction.lifespan_le_one`](../../../Euler/Breakdown/FiniteLifespan.lean#L48),
compact support and $T_* \le 1$;
[`EulerPacketInduction.packets_vorticity_support`](../../../Euler/Vorticity/Confinement/Stages.lean#L130)
and
[`EulerPacketInduction.canonical_vorticity_support`](../../../Euler/Vorticity/Confinement/Canonical.lean#L118),
step 1, with
[`EulerPacketInduction.lifespan_le_packet_horizon`](../../../Euler/Vorticity/Confinement/Horizons.lean#L77),
the lifespan is at most the horizon of every stage;
[`Euler.EulerExistenceAndSmoothnessR3.finiteEnergyTruncationFamily`](../../../Euler/Comparator/Recovery/TruncationFamily.lean#L104)
and
[`Euler.ComparatorBridge.finiteEnergyTruncation_energy_bound`](../../../Euler/Comparator/Truncation/EnergyTruncation.lean#L525),
the truncations $w_R$ of step 2 and their energy;
[`Euler.ComparatorBridge.flow_escape_measure_le`](../../../Euler/Analysis/Transport/Flow/EscapeBound.lean#L193),
the bound on the measure of the escaping points;
[`Euler.ComparatorBridge.BackwardVorticityFlows.support_subset_closedBall`](../../../Euler/Vorticity/Confinement/NoIncoming.lean#L192),
the passage from measure zero to every point;
[`Euler.EulerExistenceAndSmoothnessR3.local_compact_vorticity_of_truncationFamily`](../../../Euler/Comparator/Recovery/CompactVorticity.lean#L205),
step 2 (a);
[`EulerComparatorRecovery.component_iteratedPartialDeriv_energy_uniform`](../../../Euler/Analysis/Curl/Div/CurlRecovery.lean#L328)
and
[`Euler.ComparatorBridge.recoveredVelocity_jetLp_uniform`](../../../Euler/Comparator/Recovery/LocalEvolution.lean#L93),
step 2 (b);
[`Euler.ComparatorBridge.compactCurlLocalUpgrade`](../../../Euler/Comparator/Recovery/LocalEvolution.lean#L135),
step 2;
[`Euler.ComparatorBridge.evolution_field_eq_of_local_evolution`](../../../Euler/Comparator/Maximal/EvolutionIdentification.lean#L86)
and
[`Euler.ComparatorBridge.maximalVelocity_eq_of_compactCurlLocalUpgrade`](../../../Euler/Comparator/Maximal/Identification.lean#L70),
step 3;
[`Euler.ComparatorBridge.finiteLifespan_contradiction_of_compact_vorticity`](../../../Euler/Compactness/Vorticity/Contradiction.lean#L157),
step 4;
[`Euler.initialDatum_no_global_solution`](../../../Euler/Comparator/Solution.lean#L38),
no global solution from $u_0$.

**Code.** [`Euler/Comparator/`](../../../Euler/Comparator),
[`Euler/Compactness/`](../../../Euler/Compactness),
[`Euler/Vorticity/`](../../../Euler/Vorticity),
[`Euler/Scaling/`](../../../Euler/Scaling).

**Paper.** This step has no counterpart in the paper. Its Theorem 1.1 is about the maximal
solution ([Theorem 1.1, p. 1](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=1)).
