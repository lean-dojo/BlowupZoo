# Finite-time blowup for one datum of the unforced inviscid Boussinesq equations in the upper half-plane

This library contains a Lean 4 proof, without hypotheses, that the inviscid two-dimensional Boussinesq system
without force in the upper half-plane has a classical solution of finite energy which starts from smooth
compactly supported symmetric data and whose vorticity becomes unbounded in finite time. The proposition is
`Boussinesq.BoundaryBlowup.FiniteTimeBlowup`, defined in
[Statements.lean](../BoussinesqBlowup/Boundary/Interfaces/Statements.lean).

**The wall is passive.** The solution constructed here is the restriction to the half-plane of a solution on
the whole plane that is symmetric under reflection in both coordinate axes. Its vorticity and its temperature
are zero on the wall at all times before the blowup ([`omega_odd`](Proof/EulerianLimit.lean),
[`theta_wall`](Proof/EulerianLimit.lean)). These are lemmas about the constructed solution and not part of the
final statement. The wall does not drive the growth. This is *not* the boundary-driven scenario of Luo and Hou
and of Chen and Hou, and it does not discharge any hypothesis of the conditional Chen–Hou theorems in
[BoussinesqBlowup/Boundary](../BoussinesqBlowup/Boundary/README.md).

Entry points:

* the statement written out over Mathlib alone, [`unforced_blowup`](Solution.lean);
* the proposition of the zoo, [`finiteTimeBlowup`](Solution.lean);
* the end of the construction, [`half_plane_blowup`](Proof/HalfPlane.lean), from which both follow.

No human mathematician has reviewed the argument. See [Provenance and
review](#provenance-review-status-and-licence).

## What we prove

### The system and its signs

Write $x=(x_1,x_2)$, with the fluid in $x_2>0$ and the wall at $x_2=0$. The system is

$$
\partial_t\omega+u\cdot\nabla\omega=\partial_1\theta,\qquad
\partial_t\theta+u\cdot\nabla\theta=0,\qquad
u=(-\partial_2\psi,\partial_1\psi),\qquad
-\Delta\psi=\omega,
$$

with $\psi=0$ on the wall. The conventions are those of Chen and Hou:

* the vorticity is **clockwise**, $\omega=\partial_2u_1-\partial_1u_2$, the negative of the usual scalar curl;
* in momentum form the system reads
  $\partial_tu+(u\cdot\nabla)u+\nabla p=-\theta e_2$, so $\theta$ acts like a density. The
  [whole-plane library](../BoussinesqWholePlane/README.md) has $+\theta e_2$. The two systems are exchanged by
  $\theta\mapsto-\theta$, and [`theta`](Proof/EulerianLimit.lean) is defined as minus the temperature of the
  construction for this reason.

### The theorem

There are functions $\omega_0,\theta_0\in C_c^\infty(\mathbb R^2)$ such that, for all $x_1$ and all $x_2\ge0$,

$$
\omega_0(-x_1,x_2)=-\omega_0(x_1,x_2),\qquad
\theta_0(-x_1,x_2)=\theta_0(x_1,x_2),\qquad
\theta_0(0,x_2)=0,
$$

a time $T>0$ and functions $\omega,\theta,\psi$, defined for all $x\in\mathbb R^2$ and all real $t$, with the
following properties.

1. **Data.** $\omega(\cdot,0)=\omega_0$ and $\theta(\cdot,0)=\theta_0$ on $x_2\ge0$.
2. **Regularity.** $\omega$ and $\theta$ are jointly $C^1$ on $\mathbb R^2\times[0,T)$. At each $t\in[0,T)$,
   including $t=0$, they are differentiable in time in the two-sided sense. The values at negative times serve
   only this clause. For each such $t$, $\psi(\cdot,t)$ is $C^2$ on the plane, and $\omega(\cdot,t)$ and
   $\theta(\cdot,t)$ are $C^\infty$ on the closed half-plane $x_2\ge0$.
3. **Equations.** The displayed system holds at every point with $x_2>0$ and every $t\in[0,T)$.
4. **Boundary condition.** $\psi=0$ and $u_2=0$ on $x_2=0$ for every $t\in[0,T)$.
5. **Finite energy and bounded vorticity before $T$.** For each $t\in[0,T)$, $u(\cdot,t)$ is square integrable
   on the half-plane and $\omega(\cdot,t)$ is bounded there.
6. **Blowup.**

$$
\sup_{x_2>0}\lvert\omega(x,t)\rvert\to\infty\qquad\text{as }t\to T,\quad t<T.
$$

The limit in clause 6 is through all times before $T$, not only along a sequence.

| Theorem | Statement | Proof |
| --- | --- | --- |
| `BoussinesqHalfPlane.unforced_blowup` | the clauses above, written with `fderiv`, `deriv` and integrals on `EuclideanSpace ℝ (Fin 2)`; statement file: [BoussinesqHalfPlane.lean](../ComparatorChallenges/BoussinesqHalfPlane.lean) | [Solution.lean](Solution.lean) |
| `BoussinesqHalfPlane.finiteTimeBlowup` | `Boussinesq.BoundaryBlowup.FiniteTimeBlowup` in [Statements.lean](../BoussinesqBlowup/Boundary/Interfaces/Statements.lean) | [Solution.lean](Solution.lean) |

The coordinates $x_1,x_2$ are `x 0` and `x 1` in Lean. The proposition of the zoo uses the solution predicate
of [PDEAtlas](https://github.com/lean-dojo/PDEAtlas). The freestanding statement spells the definitions out
and differs in form as follows.

* It names the velocity $u$, which is determined by $\psi$ for $t\in[0,T)$.
* It lists $u_2=0$ on the wall, which follows from $\psi=0$ there.
* It writes finite energy as integrability of $\lvert u\rvert^2$ on the half-plane, where the zoo has `MemLp`.
* It writes bounded vorticity as the existence of a bound $K$, where the zoo has a finite supremum in the
  extended nonnegative reals.
* It writes clause 6 as follows: for every $K$ and all $t<T$ close enough to $T$, some point with $x_2>0$ has
  $\lvert\omega\rvert>K$. The zoo has a limit in the extended nonnegative reals.

The two propositions are equivalent. This is the theorem [`freestanding_iff`](Proof/Freestanding.lean), and
`unforced_blowup` is deduced from `finiteTimeBlowup` with it.

## What is not claimed

The theorem says that such a solution exists for one datum. It does not say more, and in particular:

* **No statement about the place.** The vorticity of the constructed solution vanishes on the wall for all
  $t<T$. No lemma excludes that points of large vorticity approach the wall as $t\to T$. Nothing is claimed
  about where the vorticity grows, about its profile, or that the growth takes place at one point or along one
  particle.
* **No clause that the datum is nonzero.** The statement does not say it. For the constructed solution
  $\theta_0\neq0$: if $\theta_0$ were zero, the temperature would vanish at all later times before $T$, the
  vorticity would be constant along particles ([`transport`](Proof/Transport.lean)), and its supremum would not
  grow. This remark is not a lemma of the library.
* **No stability.** There is no statement about perturbations of the datum or an open set of data.
* **No uniqueness.** The theorem gives *a* classical solution with these data. It does not say that every
  solution with these data blows up, that $T$ is maximal, or that the solution has no extension in a weaker
  sense. The solution is not shown to belong to the class `HalfPlane.IsSolutionOn` of PDEAtlas, which asks for
  the Green stream function and for supports bounded on compact time intervals, so the uniqueness theorem for
  that class is not applied.
* **No self-similarity and no rate.** There is no approximate profile, no rescaling and no blowup rate.
* **No joint smoothness beyond $C^1$.** Vorticity and temperature are $C^\infty$ in space at each time, but
  are stated to be only jointly $C^1$ in space and time. No regularity in time is stated for $\psi$ or $u$.
* **No pressure and no time integral.** The statement is in vorticity-stream form and gives no pressure. It
  says nothing about the integral in time of the supremum of the vorticity.
* **No uniform bounds.** Clause 5 is about one time at a time. Compact support and symmetry are stated for the
  data only. The proof has both at each time before $T$ ([`compact_fields`](Proof/EulerianLimit.lean),
  [`sym`](Proof/HalfPlane.lean)), but no support bound that is uniform in time.
* **No formula.** The data are a time slice of a limit of infinitely many stages. Neither the data nor $T$ are
  effective.
* **Nothing about 3D Euler**, in a cylinder or elsewhere.
* **Nothing about the Chen–Hou hypotheses.** None of `P.Spec`, `D.Spec`, `VelocityEstimates` and
  `NumericalBounds` is proved or used. The conditional theorems remain conditional.

## Comparison

### With Chen and Hou, Part I

The proposition `FiniteTimeBlowup` was written in the zoo as an existence-only corollary of Theorem 1 of Chen
and Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with smooth data I:
Analysis* ([arXiv:2210.07191v4](https://arxiv.org/abs/2210.07191v4): Theorem 1, p. 2; the system
(2.3a)–(2.3c) with $\psi=0$ on the wall, p. 5; the symmetry (Sym), p. 6). The zoo's statements follow the
authors' version of 9 December 2026, which is not the public one; see the
[Boundary README](../BoussinesqBlowup/Boundary/README.md). The proof here is a different proof of that
corollary, by a different mechanism. It does not reproduce their theorem.

| | Chen–Hou, Part I, Theorem 1 | This library |
| --- | --- | --- |
| Data | a family of smooth symmetric data with finite-energy velocity, and stability for data near an approximate profile; the printed theorem does not ask for compact support, which appears at the end of Theorem 3 (p. 6) and in the zoo's form | one datum, smooth, symmetric and compactly supported |
| Meaning of the blowup | "develops a singularity" in finite time | $\sup_{x_2>0}\lvert\omega\rvert\to\infty$ as $t\to T$ |
| Class of the solution | not specified in the theorem | $\omega,\theta$ jointly $C^1$ in space and time and $C^\infty$ in space on $x_2\ge0$, $\psi$ of class $C^2$ in space, finite energy and bounded vorticity at each $t<T$ |
| Role of the wall | essential: the growth is at the wall | passive: $\omega=\theta=0$ on the wall |
| Mechanism | an approximate self-similar profile and its stability | infinitely many oscillating packets, each amplified by the shear of the one before |
| Location of the growth | the origin, on the wall | not stated; in the proof the growing vorticity is on particles with labels near $(1,1)$, chosen depending on the size wanted |
| Near self-similarity | yes | no statement |
| Stability in the symmetry class | yes | no statement |
| Uniqueness | the paper speaks of "the solution"; the zoo's form states uniqueness in the class `HalfPlane.IsSolutionOn` | no statement |
| Computer-assisted bounds | needed (Part II); hypotheses in the zoo's Lean theorem | none |
| Symmetry | $\omega$ odd, $\theta$ even in $x_1$, $\theta=0$ on $x_1=0$ | the same; the constructed solution is also odd in $x_2$ in both fields |
| 3D axisymmetric Euler with boundary | also treated in the paper | no statement |

### With the whole-plane library

[BoussinesqWholePlane](../BoussinesqWholePlane/README.md) proves blowup on $\mathbb R^2$. Its theorem does not
give the present one by restriction: its solution is odd under $x\mapsto-x$, which does not make $u_2$ vanish
on a line, and it does not provide compactly supported vorticity.

| | Whole plane | Half-plane |
| --- | --- | --- |
| Symmetry of each stage | $x\mapsto-x$ | both reflections $(x_1,-x_2)$ and $(-x_1,x_2)$ |
| Centre of the packets | the origin, a fixed particle | the label $(1,1)$ and its three mirror images, which may move |
| New angles for each stage | one | two |
| End condition in the linear problem | zero displacement at both ends | a mixed condition with a cutoff |
| Far vorticity | no statement | zero outside a fixed square of labels |
| What tends to infinity | temperature and velocity gradients at the origin | the supremum of the vorticity |
| Further conclusions | joint smoothness, uniqueness and maximal time in two classes, a weighted limit, Sobolev norms | none |

The successive-shear mechanism in both libraries is due to Xi Chen, Hedong Hou and Haoling Xiang, *On
finite-time blow-up of the 2D inviscid Boussinesq equations*,
[hexagon:2611.00792v1](https://hexagonmath.org/abs/2611.00792), who use it for the same system, their
equation (B) on p. 1, on the torus $\mathbb T^2$. Their Theorem 1.1 (pp. 1–2) gives odd, mean-zero smooth
periodic data whose unique smooth solution has a finite maximal time, with the temperature gradient at the
origin unbounded in the sense of an upper limit. That theorem is not a hypothesis here and is not formalized
here.

## The idea of the proof

A shear whose strength grows linearly in time tilts a wave of temperature and vorticity carried by it. After a
while the vorticity of the wave returns to zero, and at that moment its temperature gradient is large and
points in a slightly different direction. It then drives a new, much stronger shear, in a shorter time.
Infinitely many such returns fit into a finite time. This is the mechanism of the whole-plane library, where
the waves are compactly supported packets around the origin.

To obtain a flow in the half-plane, we move the centre to $(1,1)$ and insert, with each packet, its mirror
images at $(1,-1)$, $(-1,1)$ and $(-1,-1)$. The resulting flow is invariant under both reflections, so
particles on the wall stay on it, which is the boundary condition. The price is paid in three places.

* **Two angles.** A packet and its image in the wall oscillate in different directions, $n$ and $Rn$. Each
  stage has two rapidly varying phases instead of one, and one must show that near $(1,1)$ the second is
  irrelevant.
* **Compact support.** The proposition asks for compactly supported initial vorticity. In the whole-plane
  scheme the correction that restores the exact equations may change the initial velocity everywhere. A
  different end condition keeps the initial vorticity zero far from the packets.
* **One global response.** The corrections of the packets are local, but the pressure couples them. The linear
  problem behind the correction must be solved once, for both directions together.

## The proof, step by step

Link texts are the short names of the Lean declarations. Unless another folder is named, the files are in
[`Proof/`](Proof/HalfPlane.lean). In this section the temperature is that of the construction, with buoyancy
$+\Theta e_2$, until step 9. Norms on the plane are maximum norms, so balls are squares.

### 1. Material coordinates and one stage

The unknown is the displacement $X(t,y)$ of the particle with label $y$, with $X(0,y)=0$, and a temperature
$\Theta(y)$ which does not depend on time. With $F=I+D_yX$ the equations are

$$
\det F=1,\qquad F^{\mathsf T}\bigl(\partial_t^2X-\Theta e_2\bigr)\in\overline{\lbrace\nabla q\rbrace},
$$

as in the [whole-plane library](../BoussinesqWholePlane/README.md#4-material-coordinates). Fields are
functions on a label space $P=\mathbb R^2\times\mathbb R^d$, periodic in the $d$ added angles, and the
physical field is the restriction to an embedded plane $y\mapsto\iota y$ on which the angles are rapid linear
phases. A linear map $\pi$ from $P$ to $\mathbb R^2$ forgets the angles.

A stage of the construction is a [`State`](Proof/Stages.lean): an exact solution with its label space, its two
reflections, the bounds needed for the next insertion, and a *shear cycle*. A cycle has a starting time
$\tau$, a speed $g$ and an inclination $\delta$. During the cycle the gradients at the label $(1,1)$ are close
to those of the model shear of the whole-plane library, in the sense of
[`Dominant`](../BoussinesqWholePlane/Proof/Transit.lean): with $\nu=(\delta,L)$, $e=(L,-\delta)$,
$L=\sqrt{1-\delta^2}$,

$$
D_xu\approx\delta g^2(t-\tau)\thinspace e\otimes\nu,\qquad \nabla\Theta\approx-g^2\nu .
$$

The analysis of one wave on this shear, its return and its growth are reused without change
([`next`](../BoussinesqWholePlane/Proof/Transit.lean)).

### 2. Four reflected packets near the label (1,1)

Let $R(x_1,x_2)=(x_1,-x_2)$ and $S(x_1,x_2)=(-x_1,x_2)$. A reflection $m$ acts on vector fields by
$U\mapsto mU(m\cdot)$ and on the temperature by composition with $m$ and a sign, $-1$ for $R$ and $+1$ for
$S$, because buoyancy points in the second direction ([`push`](Proof/Reflection.lean),
[`sy`](Proof/Reflection.lean)). The material equations are invariant under this action. A stage carries this
symmetry in the record [`Reflections`](Proof/Quadrants.lean): $X$ is invariant, $\Theta$ is odd under $R$ and
even under $S$, and $\Theta=0$ on the axis $x_1=0$.

One packet with covector $n$ and wavelength $\mu$ is built by the whole-plane construction around the label
$(1,1)$ ([`firstPacket`](Proof/Insertion.lean), [`moved`](Proof/Insertion.lean)). Its reflection in the wall
has covector $Rn=(n_1,-n_2)$. We therefore add two angles and embed the plane by

$$
y\mapsto\Bigl(\iota y,\frac{n\cdot y}{\mu},\frac{(Rn)\cdot y}{\mu}\Bigr)
$$

([`pairDeck`](Proof/Reflection.lean)). The identities $n\cdot Rx=(Rn)\cdot x$ and $n\cdot Sx=-(Rn)\cdot x$
show that the reflections lift to the enlarged label space: $R$ exchanges the two angles, and $S$ exchanges
them and changes both signs ([`swap`](Proof/Reflection.lean), [`swap_phys`](Proof/Reflection.lean)). The
packets at $(1,1)$ and $(-1,-1)$ use the first angle, those at $(1,-1)$ and $(-1,1)$ the second.

The fourfold trial [`four`](Proof/Quadrants.lean) adds the four perturbations to one copy of the old solution.
Why does this not create interaction errors, although the equations are quadratic? Each packet is supported
within distance $1/4$ of its centre. The four supports are disjoint and stay off the vertical axis
([`orbit`](Proof/Quadrants.lean)). As the first one lies over the open first quadrant, they also stay off the
wall. Near every label at most one perturbation is nonzero, so there the trial coincides with a single-packet
trial, and the defects in the equations simply add ([`combine`](Proof/Gluing.lean)). If one packet has
constant $K$ and defect $e$, the four have constant $4K$ and defect $4e$
([`quadruple`](Proof/Quadrants.lean)). Such fixed factors are harmless at the scales chosen
([`fourBudget`](Proof/Insertion.lean)).

The trial is then corrected to an exact solution by one Newton iteration for all four packets together
([`solve`](Proof/Quadrants.lean)). The linear problem of each step has a unique solution, so invariant data
give an invariant solution ([`fixed`](Proof/Reflection.lean)). Hence every round and the limit are invariant
([`rounds_fixed`](Proof/Equivariance.lean), [`output_fixed`](Proof/Equivariance.lean)). The result is
[`fourStep`](Proof/Quadrants.lean).

Over the closed first quadrant the trial agrees with the single packet ([`fourLocal`](Proof/Accuracy.lean)).
The other three packets are felt there only through the Newton correction, which is small
([`quadrantOn`](Proof/Placement.lean)). At $(1,1)$ the gradients thus change as in the whole-plane
construction up to a small error ([`centralOn`](Proof/Placement.lean)), and the returned wave is the next
model shear ([`dominant`](Proof/Returns.lean)). Bounds in the other quadrants follow by reflection
([`uniform`](Proof/Returns.lean)).

### 3. The infinite sequence of returns

The first packets are inserted into the fluid at rest ([`Start.seed`](Proof/Returns.lean)), every stage admits
an insertion ([`State.extend`](Proof/Stages.lean)), and [`Start.run`](Proof/Returns.lean) is the resulting
sequence. The starting times $\tau_j$ of the cycles increase, their end times $s_j$ decrease, and

$$
\tau_j<S_\ast<s_k\quad\text{for all }j,k,\qquad S_\ast=\sup_j\tau_j
$$

([`rising`](Proof/Returns.lean), [`falling`](Proof/Returns.lean), [`interior`](Proof/Returns.lean),
[`after`](Proof/Returns.lean)). The speeds $g_j$ tend to infinity ([`grows`](Proof/Returns.lean)). In Lean
$S_\ast$ is [`expiry`](Proof/Returns.lean). All stages are defined beyond $S_\ast$
([`spare`](Proof/Returns.lean)).

The scales are $H_q(i)=\exp\bigl(((101+q)/100)^i\bigr)$ for the stage of index $i$. For example $g=H_9(i)$,
the wavelength of a later insertion is $H_{19}(i)^{-6/5}$, and the change of the gradients caused by the
Newton correction is at most $H_{19}(i)^{-1/10}$. A power of $H_q$ is negligible against any positive power of
$H_{q+1}$, for large $i$. All numerical conditions hold together beyond a threshold index, which is the
content of [`Start.exists`](Proof/Stages.lean).

### 4. Why inactive angles can be ignored

In this step and in step 8, masks, periods and angles refer to labels measured from the label $(1,1)$.

After $j$ insertions there are $2j$ angles. The cutoff of a new packet must be supported where the older
coefficients are close to their values at the central label, and in the whole-plane construction this means
close to a period in *every* angle. Here half of the angles are irrelevant near $(1,1)$: the packets that
oscillate in the mirror angle $(Rn)\cdot y/\mu$ are supported near $(1,-1)$ and $(-1,1)$. Later estimates need
cutoffs that do not depend on these inactive angles at all.

Let $E_k$ be the projection that sets the mirror angle to zero in the last $k$ insertions and leaves the
physical point unchanged ([`Slots`](Proof/Erasure.lean), [`extend`](Proof/Erasure.lean)). The next mask is
supported in the set of labels $p$ for which $E_kp$ is close to a period, and is invariant under $E_k$
([`disk`](Proof/Erasure.lean), [`mask`](Proof/Erasure.lean)). The number $k$ is taken as large as the
coefficient conditions allow, but at most one more than at the preceding insertion
([`Canvas.select`](Proof/Erasure.lean), [`child`](Proof/Returns.lean)).

How large is that? Let $D_k(i)$ bound the change of the gradients at stage $i$ near $(1,1)$ when the last $k$
mirror angles are erased. The new packet depends on its mirror angle there only through the Newton correction,
and its principal part depends on the older angles through the old gradients and a stable two-point problem
([`starGap`](Proof/LabelComparison.lean)). This gives

$$
D_{k+1}(i+1)\le C_i\thinspace D_k(i)+2\varepsilon_i,\qquad \varepsilon_i=H_{19}(i)^{-1/10}
$$

([`correctedGap`](Proof/LabelComparison.lean)), where $C_i$ is smaller than every positive power of
$H_{16}(i)$ for large $i$. The recurrence is closed by

$$
D_k(i)\le H_{19}(i)^{-\frac1{10}2^{-k}},
$$

because the allowed exponent halves from $k$ to $k+1$ while $\log H_{19}$ grows only by the factor $6/5$ from
$i$ to $i+1$. The remaining gain absorbs $C_i$ ([`driftStep`](Proof/Omission.lean),
[`propagate`](Proof/Omission.lean)). So for each fixed $k$, all sufficiently late masks ignore the mirror
angles of the last $k$ insertions ([`Start.windows`](Proof/Omission.lean)). The stage from which this holds
depends on $k$, and only finitely many angles at a time are needed later.

The same statement is needed for all local fields of the construction, not only for masks.
[`Freeze.Trace`](Proof/Freezing.lean) bounds the difference between a field and its version with inactive
angles erased, near the support of a packet, and [`RapidTrace`](Proof/Branches.lean) asks that this bound be
smaller than every power of the small scale. The property survives sums, products, derivatives and the
solution of the scalar two-point problems ([`resolve`](Proof/Freezing.lean),
[`ShiftSmall.solve`](Proof/Discrepancy.lean)).

### 5. An end condition that keeps the vorticity compactly supported

*The difficulty.* Each Newton step solves a linear equation of Jacobi type for a path $v(t)$ of solenoidal
$L^2$ fields on $[0,T]$,

$$
\Pi\bigl(F^{\mathsf T}\partial_t^2(Fv)-C^{\mathsf T}Fv\bigr)=\text{given},
$$

with $\Pi$ the projection onto solenoidal fields and $C$ the label derivative of $\partial_t^2X-\Theta e_2$.
In the whole-plane library $v(0)=v(T)=0$. The initial velocity $\dot v(0)$ is then whatever the solution
gives. Nothing prevents it from having nonzero curl far away, and that curl is transported by the flow. The
vorticity would be square integrable, but nothing would show that it has compact support.

*The condition.* Let $b$ be a self-adjoint contraction of the solenoidal fields whose values vanish near the
packets and which fixes solenoidal fields supported far away. Impose

$$
v(0)=0,\qquad bb^\ast v(T)-v(T)=T\thinspace bb^\ast\dot v(0)
$$

([`Trace`](Proof/MixedJacobi.lean)). Its two extreme cases explain it. Where $bb^\ast=0$ it is the old
condition $v(T)=0$. If $bb^\ast k=k$, pairing with $k$ cancels the left side and leaves

$$
\langle\dot v(0),k\rangle=0
$$

([`fixed_test`](Proof/ExteriorCurl.lean)). The fields $k=\nabla^\perp\varphi$ with $\varphi$ supported near a
far label are fixed by $bb^\ast$. Testing with all of them shows that the curl of $\dot v(0)$ vanishes there
([`detect_rot`](Proof/ExteriorCurl.lean)).

*The operator $b$.* For each label $p$ the linear problem is solved on the plane through $p$, in coordinates
centred at $p$. A fixed square of physical labels appears there translated by $-\pi p$, and the sharp
projection onto the solenoidal fields that vanish in it would not depend smoothly on $p$. So $b$ is an average
of such projections, for squares of radius $3$, against a smooth density of their centres. In physical labels
the density is supported in the square of radius $1$ around the origin
([`projFar`](Proof/ExteriorCutoff.lean), [`band`](Proof/ExteriorCutoff.lean)). The values of $b$ vanish at
physical labels of norm less than $3-1=2$ ([`Fits.vanish`](Proof/ExteriorCutoff.lean)), and $b$ fixes fields
supported at norm greater than $3+1=4$ ([`Fits.fixes`](Proof/ExteriorCutoff.lean)). It depends smoothly on $p$
with quantitative bounds ([`band_high`](Proof/ExteriorCutoff.lean)) and commutes with the reflections
([`band_move`](Proof/Reflection.lean)).

*Why the problem is solvable.* Write $v$ as a path with zero ends plus a linear path $ta$. The end condition
says $a=-bb^\ast\dot w(0)$, with $w$ the path with zero ends, so $a$ feeds back into the equation for $w$. The
force produced by $ta$ is small, because $a$ lies in the range of $b$, where $F$ is close to the identity and
the other coefficients are small. Green's identity bounds $b^\ast\dot w(0)$ by the force
([`trace_bound`](Proof/MixedJacobi.lean)). Together the feedback has norm at most $1/8$
([`feedback_bound`](Proof/MixedJacobi.lean)), so the operator is invertible
([`invertible`](Proof/MixedJacobi.lean)). Its bounds have the same form as for the old problem
([`Family.regular`](Proof/MixedNewton.lean)), and the Newton iteration runs as before
([`certify`](Proof/MixedNewton.lean), [`Run.endpoint`](Proof/MixedNewton.lean)). The smallness outside the
square of radius $2$ holds because the packets are supported inside it, so only the summable Newton
corrections contribute there. This is part of the record [`History`](Proof/ExteriorHistory.lean).

*The invariant.* The end condition controls the solenoidal part $v$ of a Newton step. The other part, the flux
that repairs the area defect, vanishes at time $0$ together with its first time derivative, so the initial
velocity of the step is $\dot v(0)$ ([`initial_velocity`](Proof/ExteriorCurl.lean)). Hence the correction does
not change the initial curl at labels with $\Vert y\Vert>4$ ([`Output.preserve`](Proof/ExteriorCurl.lean)).
This curl is zero for the fluid at rest and hence for all stages. The temperature vanishes at labels with
$\Vert y\Vert>2$, and where its gradient vanishes the curl of the velocity along a particle is constant in
time ([`conserved`](Proof/ExteriorCurl.lean)). Therefore the vorticity of every stage vanishes at all labels
with $\Vert y\Vert>4$, at all times ([`Controlled.zero`](Proof/ExteriorHistory.lean)).

### 6. The principal repair on two carriers

For the convergence of derivatives in step 7 we need more than bounds: the solution of the linear problem must
inherit the *structure* of the data. The structure is that of a class of fields of the form

$$
\text{(old field)}+\text{(local field in the first new angle)}+\text{(local field in the second new angle)},
$$

up to errors smaller than every power, where the local fields are supported near the packets of their angle
and have a time weight that is negligible at early times ([`paired`](Proof/PairedClass.lean),
[`pairApprox`](Proof/PairedClass.lean)). A term that depends on both new angles is excluded by a further
condition in the definition of the class: near the packets of one angle, a field does not depend on the other
new angle, up to errors smaller than every power (`RapidTrace`, step 4). Together with the disjoint supports
this gives the displayed form.

*One angle.* The packet changes $F$ and $C$ at leading order by rank-one terms
$z(\alpha)\thinspace Y\otimes n$ and $z(\alpha)\thinspace y\otimes n$, with $\alpha$ the angle and $z$ a slope
of mean zero. Take a local load $\xi$ and split it in the angle into its mean and an oscillating part
$\xi^\circ$. A rapidly oscillating displacement proportional to $n^\perp$ is, to leading order, divergence
free, and a rapidly oscillating load proportional to $n$ is, to leading order, a gradient. This separates the
equation:

* the component of $\xi^\circ$ along $n^\perp$ is matched by a scalar second-order equation in time,
  $a_0i+a_1\dot i+a_2\ddot i=n^\perp\cdot\xi^\circ$, solved with zero values at both ends;
* the component along $n$ is a gradient up to a term of relative size $\mu_\ast$, and disappears under the
  projection $\Pi$;
* the mean, together with an averaged product of the oscillating parts, is an additional load in the old
  equation, without the new angle.

Let $V$ be the solution of the old equation with this averaged load, and let $c$ be the localized amplitude of
the packet. The transverse amplitude of the correction is

$$
i-z\thinspace c\thinspace(n\cdot V)
$$

([`shifted`](Proof/Transverse.lean)). The second term cancels the oscillation that the rank-one terms create
when they act on $V$. The full solution is $V$ plus the correction.

These steps are [`RaySide.Valid.solve`](Proof/Transverse.lean),
[`RaySide.Valid.boundary`](Proof/Transverse.lean) and [`branchLoad`](Proof/Transverse.lean). The correction is
exactly divergence free, being a rotated gradient. It vanishes at both ends, because $i$ does, because
$V(0)=0$, and because $V(T)=0$ at labels with $\Vert\pi p\Vert<2$, where $c$ is supported
([`terminal_core`](Proof/ExteriorHistory.lean)). Its initial velocity is supported in the same region, where
$bb^\ast$ does not see it, so it satisfies the mixed end condition of step 5
([`coil`](Proof/AnchoredPath.lean)). Here $\mu_\ast$ is the wavelength times the bound $H_{19}(i)^{101/100}$
for the norm of the old embedding ([`factor`](Proof/PrincipalRepair.lean)). With the wavelength
$H_{19}(i)^{-6/5}$ this is $H_{19}(i)^{-19/100}$, a negative power of the scale
([`ratioBound`](Proof/PrincipalRepair.lean)).

*Two angles.* The four packets sit on two *carriers*, one for each angle, each with two opposite packets
([`bandSignal`](Proof/Patches.lean), [`trial_decomposition`](Proof/Induction.lean)). The solution $V$ of the
old equation is not localized, and each local correction depends on it. Two separate solves would therefore
interact. Instead one solves the old equation **once**, with the averaged loads of both carriers on the right
side, and then both local corrections with that same $V$. The combination is exact. Let $o$ be the old data,
that is, the triple of deformation tensor, stress matrix and displacement $V$, and let $a$ and $b$ be these
data as changed by the first and by the second carrier alone. At each label at most one of $a$ and $b$ differs
from $o$, so for the Jacobi expression $\mathcal J$

$$
\mathcal J(a+b-o)=\mathcal J(a)+\mathcal J(b)-\mathcal J(o),
$$

although $\mathcal J$ is nonlinear in coefficients and displacement together
([`op_union`](Proof/JointBalance.lean), [`pairedPrincipal`](Proof/JointBalance.lean)). This is
[`repairOld`](Proof/JointBalance.lean), and for the carriers [`RaySide.repair`](Proof/Transverse.lean). The
hypotheses on the carriers are verified for the actual packets in
[`RegularOld.bandValid`](Proof/Admission.lean).

*From leading order to the exact inverse.* The repair applies to separated loads, which are exact sums of the
displayed form. A general load of the class is first approximated by separated ones, to any order
([`separated_approx`](Proof/PrincipalRepair.lean)). The repair solves the problem with an error of relative
size $\mu_\ast$ that lies in the same class, also when the coefficients are changed by $\mu_\ast$ times
members of the class ([`jointRepair`](Proof/PrincipalRepair.lean)). After $N$ applications the remaining force
is of order $\mu_\ast^N$. By the a priori bound for the exact inverse on the same time interval
([`MixedInvertible`](Proof/PhaseIteration.lean), supplied for the exact coefficients by
[`stableCuts`](Proof/CutInduction.lean)), so is the remaining part of the solution. Since the class is closed
under approximation to every order, the exact solution belongs to it
([`Repairable.preserves`](Proof/PrincipalRepair.lean)). The same reasoning passes the class through every
Newton round and to the limit ([`Controlled.round`](Proof/PhaseIteration.lean),
[`Controlled.limit`](Proof/PhaseIteration.lean)).

### 7. The induction over depth and over shorter time intervals

*What has to be shown.* For each $U<S_\ast$ and each fixed list of spatial derivatives, the change from stage
$i$ to stage $i+1$ should be at most $2^{-i}$ on $[0,U]$ for large $i$, uniformly and in $L^2$
([`Start.decay`](Proof/Increments.lean)). The difficulty is that each derivative of a late stage may cost the
frequency of its last packets, more than the wavelength of the next one gains.

*Depth.* Fix $k$ and look at stage $i+1+k$, separating its last $k$ pairs of angles from the older ones. The
increment from this stage to the next has one further pair, so its class is built up over $k+1$ pairs
([`stages`](Proof/Increments.lean), [`regularSpace`](Proof/Envelopes.lean)). On $[0,U]$ the packets of all
these pairs are smaller than every power of the scale. Fields of the class are therefore, at these times,
equal to fields of the old label space of stage $i+1$ up to negligible terms. A derivative costs only the
frequency of the *first* label space, however large $k$ is ([`Window`](Proof/Increments.lean),
[`Window.calm`](Proof/Increments.lean)). The increment carries the factor $H_{19}(i+1+k)^{-6/5}$, which is
$H_{19}(i)$ to the power $-(6/5)(6/5)^{k+1}$. For $k$ large this pays for any fixed number of derivatives
([`deep`](Proof/Increments.lean)). So it suffices that at every depth $k$ the increments, divided by the
wavelength, lie in such a class. This is the property [`Start.Windows`](Proof/Increments.lean).

*Why shorter intervals appear.* The stage after an insertion is used on a shorter time interval, ending at
$s_{j+1}<s_j$. The end condition of step 5 is imposed at the end of the interval. The solution on a short
interval is therefore not the restriction of the solution on a longer one, and knowledge of the inverse on
$[0,s_j]$ says nothing directly about $[0,s_{j+1}]$. The induction hypothesis is formulated for all admissible
intervals at once:

> [`RegularOld k`](Proof/CutInduction.lean): for every choice of end times $T_i$ between $\tau_{i+1}$ and the
> end of the cycle of stage $i+1+k$, the exact deformation tensors and stress matrices of stage $i+1+k$,
> restricted to $[0,T_i]$, lie in the class of depth $k$, and the inverse of the mixed problem with these
> coefficients on $[0,T_i]$ preserves this class.

*The induction.* At depth $0$ the class consists of all fields with the basic bounds, and the claim is the
bound for the inverse on each interval ([`baseOld`](Proof/CutInduction.lean),
[`stableCuts`](Proof/CutInduction.lean)). The deformation gradient and the gradient of the net
acceleration of the trial of the next insertion are expanded into their leading part and $\mu_\ast$ times an
explicit remainder ([`trialFlow`](Proof/Induction.lean), [`trialStress`](Proof/Induction.lean)). Given depth
$k$, the remainders belong to the new class ([`RegularOld.near`](Proof/Induction.lean)). Coefficients are
restricted to the shorter interval, but the repair of step 6 is *solved again* there ([`RegularOld.repairShort`](Proof/Admission.lean)), using `RegularOld k` at the
new end time. This gives depth $k+1$ ([`PrincipalData.next`](Proof/CutInduction.lean)). The step holds for
every start and depth ([`Start.singleStep`](Proof/Induction.lean)), and [`propagate`](Proof/CutInduction.lean)
concludes `RegularOld k` for all $k$ and `Windows`.

### 8. Vorticity that no later stage removes

At its label $(1,1)$ stage $j$ has large vorticity from the early time $\tau_j+1/g_j$ on: the counterclockwise
vorticity is at most $-\delta_j^2g_j/2$ up to the end of the cycle ([`central`](Proof/PersistentShear.lean)).
But the next packet is placed exactly there and changes the velocity gradient at leading order, so this bound
is not shown to survive the later insertions.

The remedy is to look beside the packet. Choose $y$ near $0$ such that the *first* new angle of stage $j$ at
$y$ equals twice the width of the next mask ([`escape`](Proof/PersistentShear.lean)), and look at the label
$(1,1)+y$. Two things happen.

* The label is still so close to the centre, in all angles, that it sees the shear of stage $j$, up to an
  error of one ([`shadow`](Proof/PersistentShear.lean)).
* The label misses the next mask, and every later one. All masks require this first angle to be within their
  width of an integer. The projections $E_k$ never erase first angles, only mirror angles, so this is true
  whatever number of angles a mask ignores, and the widths decrease
  ([`off_mask`](Proof/PersistentShear.lean)).

At such a label later insertions act only through their Newton corrections. The changes of the velocity
gradient there are summable, with total at most one ([`off_step`](Proof/PersistentShear.lean),
[`drift`](Proof/PersistentShear.lean)). As $\delta_j^2g_j\to\infty$
([`incline_growth`](Proof/PersistentShear.lean)), we obtain: for every $K$ there are a stage $j$ and a label
such that the vorticity at this label is at least $K$ in absolute value for all times in
$[\tau_j+1/g_j,S_\ast)$ and all stages from $j$ on ([`persistent_spin`](Proof/PersistentShear.lean)). Because
it holds on an interval up to $S_\ast$, the supremum tends to infinity through all times. Because the label
depends on $K$, this is not blowup along one particle.

### 9. The limit, first in material and then in Eulerian coordinates

*First derivatives.* The velocity gradient $M$, the pressure Hessian and the temperature gradient, read at
labels, converge uniformly over all labels on each $[0,L]$ with $L<S_\ast$
([`uniform`](Proof/PersistentShear.lean)). The reason is that up to the early time $\tau_j+1/g_j$ of the cycle
of stage $j$ the next packet is still small, so its insertion changes these quantities by a summable amount at
every label ([`fullCost`](Proof/PersistentShear.lean), [`tailValues`](Proof/PersistentShear.lean)), and all
late cycles start after $L$. This part does not use step 7. From $\dot F=MF$, $F(0)=I$ and Gronwall's
inequality, $F$ converges uniformly ([`deformation_uniform`](Proof/MaterialLimit.lean)). First label
derivatives of displacement, velocity, acceleration and temperature are continuous functions of these
quantities, and the fields themselves vanish at the label $0$ by symmetry. So the fields converge and the
limits are $C^1$ in the label ([`limit_c1`](Proof/MaterialLimit.lean)). The supremum of the limiting vorticity
is finite before $S_\ast$ and tends to infinity there ([`sup_finite`](Proof/PersistentShear.lean),
[`sup_diverges`](Proof/PersistentShear.lean)).

*The particle map.* The limiting map $\Phi_t(y)=y+X(t,y)$ has $\det D\Phi_t=1$
([`unimodular`](Proof/EulerianLimit.lean)) and satisfies $\Vert y\Vert\le C_t\Vert\Phi_t(y)\Vert$
([`chart_lower`](Proof/EulerianLimit.lean)). It is a proper local diffeomorphism of the plane and hence a
bijection ([`chart_bijective`](Proof/EulerianLimit.lean)). Reading the material fields at the label
$\Phi_t^{-1}(x)$ defines the velocity, the clockwise vorticity and the temperature
([`velocity`](Proof/EulerianLimit.lean), [`omega`](Proof/EulerianLimit.lean),
[`theta`](Proof/EulerianLimit.lean)).

*Support and symmetry.* The vorticity vanishes at labels with $\Vert y\Vert>4$ and the temperature at labels
with $\Vert y\Vert>2$ ([`clock_outside`](Proof/EulerianLimit.lean),
[`temp_outside`](Proof/EulerianLimit.lean)). These are pointwise statements about the stages and pass to the
limit. As $\Phi_t$ maps bounded sets to bounded sets, both fields have compact support at each time
([`compact_fields`](Proof/EulerianLimit.lean)). The vorticity is odd under both reflections
([`omega_odd`](Proof/EulerianLimit.lean)). It vanishes on the wall, and its supremum over the half-plane is
its supremum over the plane ([`supUpper_eq`](Proof/EulerianLimit.lean)), which gives the blowup in the
half-plane ([`supUpper_diverges`](Proof/EulerianLimit.lean)). The temperature of every stage is odd under $R$
(the field `tempR` of `Reflections`). Pointwise convergence gives the same for the limit in labels
([`temp_odd`](Proof/EulerianLimit.lean)), and the symmetry of the particle map gives it for $\theta$
([`theta_odd`](Proof/EulerianLimit.lean)). So the temperature also vanishes on the wall
([`theta_wall`](Proof/EulerianLimit.lean)).

*Smoothness.* With `Windows` from step 7 the increments of all spatial derivatives are summable, and the
limits are smooth in the label ([`series_smooth`](Proof/SmoothLimit.lean)). By the inverse function theorem
the three Eulerian fields are $C^\infty$ in space at each time ([`smoothFields`](Proof/SmoothLimit.lean)).

*Equations and energy.* Along particle paths the temperature is constant and the clockwise vorticity has time
derivative $\partial_1\theta$ ([`transport`](Proof/Transport.lean)). The fields are jointly $C^1$ in time and
space ([`theta_joint`](Proof/SpaceTime.lean), [`omega_joint`](Proof/SpaceTime.lean)), so the chain rule gives
the two transport equations at every point of the plane for $0<t<S_\ast$
([`equations`](Proof/SpaceTime.lean)). The $L^2$ norms of the velocity increments are summable and $\Phi_t$
preserves area, so the velocity is square integrable ([`finite_energy`](Proof/Transport.lean)).

### 10. The stream function and the wall

The velocity is smooth and divergence free, so $u_2dx_1-u_1dx_2$ is closed on the plane and has a primitive
$\psi$ with $\psi(0)=0$ ([`exists_potential`](Proof/StreamFunction.lean)). Then
$u=(-\partial_2\psi,\partial_1\psi)$, and $-\Delta\psi=\partial_2u_1-\partial_1u_2=\omega$
([`negative_laplacian`](Proof/StreamFunction.lean)). No Green function is used.

The boundary condition comes from the symmetry. The label of a particle on the wall is fixed by $R$, so the
particle stays on the wall, and its normal velocity is zero ([`no_flux`](Proof/HalfPlane.lean)). Along the
wall $\partial_1\psi=u_2=0$ and $\psi(0)=0$, so $\psi=0$ there ([`wall`](Proof/StreamFunction.lean)).

Finally the clock is restarted at $S_\ast/2$ ([`half`](Proof/HalfPlane.lean), [`sol`](Proof/HalfPlane.lean)).
This makes the initial time an interior time of the construction, where the equations hold and two-sided time
derivatives exist, and gives $T=S_\ast/2$. The data are the fields at that time, already deformed by the flow.
All clauses are collected in [`classical_solution`](Proof/HalfPlane.lean) and
[`of_windows`](Proof/HalfPlane.lean), and [`half_plane_blowup`](Proof/HalfPlane.lean) removes the last
hypothesis with `Start.exists`, `Start.singleStep` and `propagate`.

The equations and the Poisson equation hold on the whole plane in this proof. The half-plane statement is
their restriction, which is the precise sense in which the wall is passive.

## How the library is organized

[Solution.lean](Solution.lean) contains the two final theorems. The folder `Proof/` contains the construction.
Its imports form an almost linear chain, from [MixedJacobi.lean](Proof/MixedJacobi.lean), which imports the
whole-plane library, to [HalfPlane.lean](Proof/HalfPlane.lean). Every module starts with a docstring that
describes its part of the argument.

| Part | Modules | Content |
| --- | --- | --- |
| Mixed end condition (step 5) | [MixedJacobi](Proof/MixedJacobi.lean), [MixedNewton](Proof/MixedNewton.lean) | the linear problem on a Hilbert space, its bounds with parameters, the Newton iteration |
| Exterior vorticity (step 5) | [ExteriorCurl](Proof/ExteriorCurl.lean), [ExteriorCutoff](Proof/ExteriorCutoff.lean), [ExteriorHistory](Proof/ExteriorHistory.lean) | curl at far labels, the operator $b$, the invariant carried by the stages |
| Reflections and four packets (step 2) | [Reflection](Proof/Reflection.lean), [Equivariance](Proof/Equivariance.lean), [Gluing](Proof/Gluing.lean), [Quadrants](Proof/Quadrants.lean), [Insertion](Proof/Insertion.lean), [Accuracy](Proof/Accuracy.lean) | the two lifted reflections, symmetric Newton iteration, disjoint trials, one insertion, the local comparison and the error bounds used for its accuracy |
| Stages (steps 1, 3) | [Erasure](Proof/Erasure.lean), [Placement](Proof/Placement.lean), [Stages](Proof/Stages.lean), [Returns](Proof/Returns.lean) | masks, estimates for an insertion with a chosen mask, one step, the infinite sequence |
| Increments (step 7) | [AnchoredDeck](Proof/AnchoredDeck.lean), [Increments](Proof/Increments.lean) | label spaces with a physical projection, summable increments from `Windows` |
| Inactive angles (step 4) | [LabelComparison](Proof/LabelComparison.lean), [Omission](Proof/Omission.lean), [Freezing](Proof/Freezing.lean), [Branches](Proof/Branches.lean), [Discrepancy](Proof/Discrepancy.lean), [PacketHit](Proof/PacketHit.lean) | comparison of two labels, late masks, erasure errors of local fields |
| Classes of fields (step 6) | [PairedClass](Proof/PairedClass.lean), [Envelopes](Proof/Envelopes.lean), [AnchoredPath](Proof/AnchoredPath.lean), [PhaseIteration](Proof/PhaseIteration.lean) | two new angles, time weights, test fields for the mixed condition, passage through the Newton iteration |
| Principal repair (step 6) | [PrincipalRepair](Proof/PrincipalRepair.lean), [JointBalance](Proof/JointBalance.lean), [Localized](Proof/Localized.lean), [Packets](Proof/Packets.lean), [Transverse](Proof/Transverse.lean), [Carriers](Proof/Carriers.lean), [Admission](Proof/Admission.lean), [Patches](Proof/Patches.lean) | leading balance, one solve for both carriers, verification for the actual packets |
| Induction (step 7) | [CutInduction](Proof/CutInduction.lean), [Induction](Proof/Induction.lean) | all admissible time intervals, the step from depth $k$ to $k+1$ |
| Limit (steps 8, 9) | [PersistentShear](Proof/PersistentShear.lean), [MaterialLimit](Proof/MaterialLimit.lean), [EulerianLimit](Proof/EulerianLimit.lean), [SmoothLimit](Proof/SmoothLimit.lean), [Transport](Proof/Transport.lean), [SpaceTime](Proof/SpaceTime.lean) | persistent vorticity, convergence, the particle map, smoothness, equations, energy |
| Half-plane (step 10) | [StreamFunction](Proof/StreamFunction.lean), [HalfPlane](Proof/HalfPlane.lean) | stream function, wall condition, the proposition |
| Forms of the statement | [Freestanding](Proof/Freestanding.lean) | the statement over Mathlib alone and its equivalence with the proposition of the zoo; outside the chain, imported by `Solution.lean` |

The modules of the chain extend the namespaces of the whole-plane library, for example
`BoussinesqWholePlane.Fiber.CompactRepair.Paired`, because they continue its definitions. The two final
theorems and the declarations of [Freestanding.lean](Proof/Freestanding.lean) are in the namespace
`BoussinesqHalfPlane`.

## What is reused from the whole-plane library

The library imports [BoussinesqWholePlane](../BoussinesqWholePlane/README.md) and does not repeat it. It uses
in particular:

* the local model and the return of a wave, [`Dominant`](../BoussinesqWholePlane/Proof/Transit.lean),
  [`Reentry`](../BoussinesqWholePlane/Proof/Transit.lean) and
  [`next`](../BoussinesqWholePlane/Proof/Transit.lean);
* the material equations, the trial solutions and the algebra of one Newton step,
  [`Trial`](../BoussinesqWholePlane/Proof/Newton.lean),
  [`repair_area`](../BoussinesqWholePlane/Proof/Displacement.lean),
  [`repair_momentum`](../BoussinesqWholePlane/Proof/Displacement.lean);
* the projection that removes the pressure and the sign that makes the linear problem coercive,
  [`free`](../BoussinesqWholePlane/Proof/Leray.lean),
  [`pressure_op`](../BoussinesqWholePlane/Proof/Leray.lean);
* the localized packet around one label, [`Sprout`](../BoussinesqWholePlane/Proof/Zone.lean),
  [`Flight`](../BoussinesqWholePlane/Proof/Insert.lean),
  [`Canvas`](../BoussinesqWholePlane/Proof/Canvas.lean);
* the scales and the simultaneous choice of parameters, [`Slot`](../BoussinesqWholePlane/Proof/Choice.lean);
* the calculus of classes of fields with separated angles,
  [`Space`](../BoussinesqWholePlane/Proof/Extent.lean), [`raised`](../BoussinesqWholePlane/Proof/Extent.lean).

For this reuse two bounds on the number of angles in the whole-plane library were widened, since a stage here
adds two angles. [`Dimension`](../BoussinesqWholePlane/Proof/Scales.lean) now asks for "at most linear in the
index of the stage" instead of "at most the index, plus a constant", and the bound in
[`Slot`](../BoussinesqWholePlane/Proof/Choice.lean) is now twice the index instead of the index. The lemmas
that depend on them were adapted. Four other parts of that library are now stated in a more general or more
explicit form, so that both libraries use one version: a linear correction without a condition at the final time
([`Repair`](../BoussinesqWholePlane/Proof/Newton.lean)), the limit of any sequence of Newton states
([`Dense.Limit`](../BoussinesqWholePlane/Proof/Dense.lean)), the explicit wave profile
([`fixedProfile`](../BoussinesqWholePlane/Proof/Canvas.lean)), and multiplication by a bounded continuous
function on $L^q$ ([`mulLp`](../BoussinesqWholePlane/Proof/Leray.lean)). The statements of the final
whole-plane theorems do not change.

New here are the reflections and the four packets, the mixed end condition and the exterior invariant, the
treatment of inactive angles, the repair on two carriers with its induction over time intervals, the
persistent vorticity away from the centre, and the half-plane formulation. The proof of the limit replaces the
argument at a fixed origin, since the particle with label $(1,1)$ need not stay fixed.

## Building and checking

From the root of the repository, with the committed toolchain and manifest:

```sh
lake exe cache get
lake build BoussinesqHalfPlane
lake build +ComparatorChallenges.BoussinesqHalfPlane
```

The first command downloads the compiled Mathlib, the second checks the proofs in Lean's kernel, and the third
elaborates the [statement file](../ComparatorChallenges/BoussinesqHalfPlane.lean). That file imports Mathlib
only and ends with the placeholder proof that Comparator's format requires. The library does not import it.

Comparator checks that the library proves exactly the theorem of the statement file, with no axioms beyond the
permitted ones. Follow the [instructions](../ComparatorChallenges/README.md), with `bwrap` available, in a
separate fresh checkout in which the proof has not been compiled:

```sh
lake exe cache get
lake comparator --config ComparatorChallenges/BoussinesqHalfPlane.json
```

[NanoDa](https://github.com/ammkrn/nanoda_lib) is an independent implementation of Lean's kernel. The
Comparator configurations of this repository do not enable it, so it is a separate check of the exported
proof.

To see the axioms, put the following in a new file and run `lake env lean` on it. The permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.

```lean
import BoussinesqHalfPlane.Solution

#print axioms BoussinesqHalfPlane.unforced_blowup
#print axioms BoussinesqHalfPlane.finiteTimeBlowup
```

Results:

| Check | Result |
| --- | --- |
| `lake build BoussinesqHalfPlane` | Succeeds, with warnings treated as errors and no `sorry`. |
| `lake build BoussinesqWholePlane` after the changes described [above](#what-is-reused-from-the-whole-plane-library) | Succeeds. The statements of its final theorems are unchanged, and it passed the same kinds of check again: axioms, Comparator for both of its statement files, NanoDa, the kernel replay, and the rejection of two altered statements. |
| Axioms of the two theorems | `propext`, `Classical.choice` and `Quot.sound` only. |
| Comparator | Accepted, on separately generated exports of the statement and of the proof, outside the sandbox. A sandboxed run from a fresh clone has not been made. |
| NanoDa | 72,638 declarations checked with no errors, and the same three axioms. |
| Replay in Lean's kernel | Succeeds from an empty environment for the theorem and everything it uses, including the part of Mathlib, and the kernel accepts the theorem as a proof of a copy of the statement that imports Mathlib only. |
| Altered statements | Three were tried and all were rejected: the sign of $\partial_1\Theta$ reversed, $\Psi = 0$ required where $x_1 = 0$ and not on the wall, and growth of the vorticity required at every point. |

## Provenance, review status and licence

* **Authorship.** The construction and the Lean proof were written by an AI system, OpenAI Codex, under the
  direction of the contributor ([aravindkarthigeyan](https://github.com/aravindkarthigeyan)). Anthropic's
  Claude ported the proof to this repository, removed what the whole-plane library already contains, regrouped
  and cleaned the modules, and wrote the docstrings and this README. See also [AI_USAGE.md](../AI_USAGE.md).
* **Review.** AI models read the statement, the structure of the construction, the docstrings and this README.
  They did not read every proof line by line, and their search for results that the zoo already has was not
  exhaustive. They are not independent of the documentation, which was also written by an AI system, and they
  do not replace a human reader. **No human mathematician has reviewed the proof or the mathematics in this
  README.** The argument has not been peer reviewed.
* **What a check means.** Lean's kernel checks that a proof proves its statement. It does not check that the
  statement says what is intended. Readers should compare the [statement
  file](../ComparatorChallenges/BoussinesqHalfPlane.lean) and
  [Statements.lean](../BoussinesqBlowup/Boundary/Interfaces/Statements.lean) with [What we
  prove](#what-we-prove) and [What is not claimed](#what-is-not-claimed).
* **Credit.** The mechanism of successive accelerating shears is due to Xi Chen, Hedong Hou and Haoling Xiang.
  The proposition and its conventions come from the zoo's formalization of the work of Jiajie Chen and Thomas
  Y. Hou.
* **Licence.** [Apache License 2.0](../LICENSE). See [NOTICE](../NOTICE) for sources and credits.

## References

* X. Chen, H. Hou and H. Xiang, *On finite-time blow-up of the 2D inviscid Boussinesq equations*,
  [hexagon:2611.00792v1](https://hexagonmath.org/abs/2611.00792). The mechanism, on the torus.
* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with
  smooth data I: Analysis*, [arXiv:2210.07191v4](https://arxiv.org/abs/2210.07191v4), and *II: Rigorous numerics*,
  [arXiv:2305.05660v3](https://arxiv.org/abs/2305.05660v3). Boundary blowup, a different and stronger kind of
  result.
* G. Luo and T. Y. Hou, *Potentially singular solutions of the 3D axisymmetric Euler equations*, Proc. Natl.
  Acad. Sci. USA 111 (2014), 12968–12973. The boundary scenario that is not treated here.
* The [whole-plane library](../BoussinesqWholePlane/README.md), for the construction with one packet for each
  stage.
* The [conditional Chen–Hou library](../BoussinesqBlowup/Boundary/README.md), for the theorems with the
  boundary.
