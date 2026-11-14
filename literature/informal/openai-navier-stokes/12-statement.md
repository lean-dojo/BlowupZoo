# From the paper's theorems to the Clay statements

## What it does and why it is needed

Sections 3 to 11 prove Theorem 1.1 and Corollary 10.6 in the library's own language: fields are
functions of time and position, in this order, the operators of the equations are coordinate
sums of derivatives, and a flow is described by a record of its properties. The statements of
Section 1 are written in the definitions of the statement file, which follow the text of the Clay
problem: position before time, and the conditions (4) to (11) of that text as named structures.
This section connects the two.

It is all translation. In the Euler proof of this repository the corresponding last step needs
an argument of its own, because there the statement excludes solutions in a wider class than the
one in which the theorem is proved. Here the exclusion is already part of Theorem 1.1 and of
Corollary 10.6, and the class excluded there contains the class of the Clay statement.

## The library's definitions

A velocity field is a function $u : \mathbb{R} \times \mathbb{R}^3 \to \mathbb{R}^3$, a pressure a function
$p : \mathbb{R} \times \mathbb{R}^3 \to \mathbb{R}$; both are defined for all times, and what a statement says
about them is restricted to the times it names. The time derivative, the transport term
$(u \cdot \nabla) u$, the divergence, the gradient and the Laplacian are defined from the derivatives
of the slices $t \mapsto u(t, x)$ and $x \mapsto u(t, x)$, and the residual at viscosity $\nu$ is
$\partial_t u + (u \cdot \nabla) u - \nu \Delta u + \nabla p$.

The record `CandidateProperties` $\nu \, u \, p \, f \, K$ says what Theorem 1.1 says of its flow: $u$ and
$p$ are smooth on $[0, 1) \times \mathbb{R}^3$, one-sidedly at $t = 0$; $K$ is compact and contains the
supports of $u(t)$ and $p(t)$ for $0 \le t < 1$; $f$ is smooth on all of spacetime and its support is
compact and lies in $\{ t > 0 \}$; $u(0) = 0$; $u$ is divergence free on $[0, 1)$; the residual equals
$f$ for $0 < t < 1$; the kinetic energy $\tfrac12 \int |u(t)|^2$ has one bound on $[0, 1)$; and for every
$M$ and every $\delta > 0$ there are a time $t \in (1 - \delta, 1)$ and a point $x$ with $|u(t, x)| > M$. The
last clause is the statement $\limsup_{t \uparrow 1} \| u(t) \|_{L^\infty} = \infty$ for continuous fields.

A competitor is a record `GlobalFiniteEnergySolution` $\nu \, f$: a velocity and a pressure that are
smooth on $[0, \infty) \times \mathbb{R}^3$, with zero initial velocity, divergence free for $t \ge 0$,
with residual $f$ for $t > 0$, and with one bound for the kinetic energy for all $t \ge 0$. Nothing
else is asked: no decay, no bound on derivatives, no condition on the pressure. Theorem 1.1 in Lean
says that for every $\nu > 0$ there are $u, p, f, K$ with `CandidateProperties` and no competitor.
The periodic records ask unit periods of the fields and of the force, place the part of the
supports in the closed cube $[-1/2, 1/2]^3$ inside a compact subset of the open cube, and ask no
energy bound. In place of the compact support of the force they ask that the force vanish for
$t \le 0$ and from some time on.

## Alternative (C)

The witnesses are the zero initial velocity and the force of Theorem 1.1 with its arguments in
the other order. Three things are checked.

1. *The datum.* The zero field is smooth and divergence free, and its derivatives decay.
2. *The force.* Condition (5) asks that each derivative of $f$ in $(x, t)$ of order $m$ be bounded
   by $C_{m, K} \, (1 + |x| + t)^{-K}$ for $t \ge 0$, for every $K$. A smooth function with compact support
   in spacetime satisfies this: each derivative is bounded and vanishes outside a compact set, on
   which $1 + |x| + t$ is bounded.
3. *The solutions.* A pair $(v, p)$ in the class of (C) is a competitor. It is smooth on
   $\mathbb{R}^3 \times [0, \infty)$, and so is the pair with its arguments exchanged. Its initial
   velocity is the zero datum. The equations of the statement file hold for all $t \ge 0$, with a
   one-sided time derivative at $t = 0$; for $t > 0$ the one-sided derivative is the ordinary one,
   the divergence of the statement file, a trace, is the coordinate sum, and the Laplacian of
   Mathlib is the coordinate sum of second derivatives for a twice differentiable slice. The
   bound $\int |v(t)|^2 < E$ gives the bound $E / 2$ for the kinetic energy.

So a solution in the class of (C) for these data would be a competitor, and there is none.

The direction of the third check is the one that matters. The theorem excludes solutions, so the
class that Theorem 1.1 excludes must contain the class of the Clay statement. It does: the
library asks the equation of a competitor only for $t > 0$, and asks nothing that the Clay class
does not ask.

## Alternative (D)

The witnesses are the zero datum and the periodic force of Corollary 10.6. Condition (9) asks for
the decay of each derivative of the force in time, uniformly in $x$. The force is smooth, periodic
and zero after some time $T$, so each derivative is bounded on $[0, T]$ times a period cell, by
compactness, hence everywhere, and it vanishes after $T$. A solution in the class of (D) has a
periodic velocity and, by the erratum to the problem statement, a periodic pressure. After the
exchange of arguments it is a global smooth periodic solution in the sense of Corollary 10.6,
which has none.

## In Lean

The library does not import the statement file. It proves the two theorems over a copy of its
definitions, `NavierStokes/Comparator/Definitions.lean`. That a library module proves exactly the
theorems of a statement file, with the same definitions, is what the tool Comparator checks. The
README of the repository describes it and reports its runs; when this text was written the last
run was older than the present form of the proof, and the copy had been compared with the
statement file as text. The level 7 statement sheet reads the two statements against the text of
the Clay problem, clause by clause.
[§](lemmas.json#transfer) has the two Lean theorems of this section.

**Lean.** [`NavierStokesR3.ProblemStatement.CandidateProperties`](../../../NavierStokes/R3/ProblemStatement.lean#L115)
and
[`NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution`](../../../NavierStokes/R3/ProblemStatement.lean#L140),
the properties of the flow of Theorem 1.1 and of a competitor;
[`NavierStokes.PeriodicPaper.CandidateProperties`](../../../NavierStokes/Periodic/Paper/Theorem.lean#L135)
and
[`NavierStokes.PeriodicPaper.GlobalSmoothSolution`](../../../NavierStokes/Periodic/Paper/Theorem.lean#L175),
the same on the torus;
[`NavierStokes.ComparatorBridge.zero_initial_condition_decay`](../../../NavierStokes/Comparator/Bridge/WholeSpace.lean#L29)
and
[`NavierStokes.ComparatorBridge.zero_initial_condition`](../../../NavierStokes/Comparator/Bridge/Periodic.lean#L137),
the zero datum;
[`NavierStokesR3.forceConditionDecay_of_compact`](../../../NavierStokes/Comparator/Bridge/Paper.lean#L41),
condition (5) for a smooth force of compact support;
[`NavierStokes.ComparatorBridge.divergence_eq`](../../../NavierStokes/Comparator/Bridge/Periodic.lean#L44)
and
[`NavierStokes.ComparatorBridge.comparator_equation`](../../../NavierStokes/Comparator/Bridge/Periodic.lean#L186),
the divergence and the momentum equation of the statement file in the library's operators;
[`NavierStokesR3.comparator_of_breakdown`](../../../NavierStokes/Comparator/Bridge/Paper.lean#L97),
Theorem 1.1 gives alternative (C);
[`NavierStokes.CandidateConsequences.futureJet_decay`](../../../NavierStokes/Iteration/Candidate/Consequences.lean#L117)
and
[`NavierStokes.ComparatorBridge.forceConditionPeriodic_of_decay`](../../../NavierStokes/Comparator/Bridge/Periodic.lean#L117),
condition (9) for a smooth periodic force that vanishes after a finite time;
[`NavierStokes.ComparatorBridge.periodicPaperSolutionOfComparator`](../../../NavierStokes/Periodic/Solution/ComparatorSolution.lean#L26),
a solution in the class of (D) is a global smooth periodic solution;
[`NavierStokes.ComparatorBridge.option_D_of_paper_candidate`](../../../NavierStokes/Periodic/Paper/Comparator.lean#L67),
Corollary 10.6 gives alternative (D).

**Code.** [`NavierStokes/Comparator/`](../../../NavierStokes/Comparator),
[`NavierStokes/ProblemStatement.lean`](../../../NavierStokes/ProblemStatement.lean),
[`NavierStokes/R3/ProblemStatement.lean`](../../../NavierStokes/R3/ProblemStatement.lean),
[`NavierStokes/R3/Candidate/ForceDecay.lean`](../../../NavierStokes/R3/Candidate/ForceDecay.lean).

**Paper.** The paper says after Theorem 1.1 that the theorem establishes alternative (C) and that
the periodic construction establishes alternative (D)
([Theorem 1.1, p. 1](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=1)).
It notes that the force satisfies the required decay bounds
([Lemma 10.3, p. 120](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=120);
[§10.4, p. 124](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=124))
and, on the torus, that the pressure is periodic and that every derivative of the force decays
([§10.5, pp. 125–126](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=125)).
The translation between the definitions is not written out there. The conditions are those of C. L. Fefferman, *Existence and smoothness of the Navier–Stokes
equation*, Clay Mathematics Institute.
