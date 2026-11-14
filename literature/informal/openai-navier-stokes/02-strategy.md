# The strategy

## One sentence

Take any divergence-free velocity $u$ and any pressure $p$, and *define* the force as what is left
over in the momentum equation; then the equations hold by construction, and the whole problem is to
choose $u$ and $p$ so that $u$ becomes unbounded at time one while the leftover force, with all its
derivatives, extends smoothly through time one.

## The residual

At viscosity one the leftover is the *residual*
[(3.1), p. 6](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=6)

$$
\mathcal{R}(u, p) = \partial_t u + (u \cdot \nabla) u - \Delta u + \nabla p .
$$

Here the individual terms of the residual diverge at the singular point. The construction
arranges that their sum does not. A residual is called *flat* at the singular point, the origin at
time one, when each of its derivatives in space and time is smaller than every power of the
distance to that point in the right units. A flat residual extends smoothly by its limits, and the
extension is the force of the theorem. So the proof has two parts of very different size: build a
blowing-up field with a flat residual (Sections 3 to 8), and then cut it off, extend the force, and
compare with other solutions (Sections 9 to 12).

## The vortex

The leading field is an axisymmetric vortex that contracts self-similarly towards the origin. With
$\tau = 1 - t$ the time left, and a fixed small $h \in (0, 1/100)$, its radial width is of order
$\tau^{1/2}$, its axial length of order $\tau^{1/2 - h}$, and its swirl and axial speeds of order
$\tau^{-1/2 - h}$. So it is a slender column that becomes thinner and faster. The kinetic energy of
this concentrating core is of order $\tau^{1/2 - 3h}$, its volume $\tau^{3/2 - h}$ times the squared
speed, and tends to zero: unbounded speed costs no energy in the core, because the fast region is
small. This count is for the core alone. The field also has a swirl outside the core, and the
bound on the energy of the whole flow is a separate argument, given in Section 9. In the core fluid spirals
inwards, which spins it up as angular momentum is carried to smaller radii, and leaves along the
axis.

The two different rates are the source of the small parameter. Radial diffusion acts at the same
rate $\tau^{-1}$ as transport, so viscosity is never negligible; this is a Navier–Stokes
construction and not a perturbation of an Euler one. Axial diffusion is slower by the factor
$\tau^{2h}$. This is the small parameter: the corrections of the background below are an expansion
in its powers, and each later cycle of corrections gains a smaller power of it.

The geometry is written in similarity coordinates $(q, X, \eta)$
[(3.2), p. 7](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=7):

$$
z = q^{D} \eta, \qquad \tau = q (1 - \eta^2), \qquad X = \frac{r^2}{2 q}, \qquad D = \tfrac12 - h, \quad A = \tfrac12 + h .
$$

The scale $q$ is comparable to $\tau + |z|^{1/D}$. For bounded $X$, letting $q \to 0$ approaches the
singular point. The leading field is $u_\theta = q^{-A} E(X, \eta)$, $u_z = q^{-A} U(X, \eta)$, $p = q^{-2A} \Pi(X, \eta)$
with fixed profiles $E, U, \Pi$.

## The annulus and the missing force

Near the axis, $X \le X_a$, the profiles can be chosen to solve the leading momentum equations.
Far from the axis, $X \ge X_b$, the flow is a pure swirl that solves the radial heat equation
exactly, so its residual is zero. These two cannot be joined for free: in the annulus
$X_a < X < X_b$ a residual remains. It can be written as the radial divergence of a stress
$T = (T_{r\theta}, T_{rz})$ supported in the annulus,

$$
\mathcal{R}_\theta = - (\partial_r + 2/r) \, T_{r\theta}, \qquad \mathcal{R}_z = - (\partial_r + 1/r) \, T_{rz} ,
$$

and it is unbounded as $t \uparrow 1$: it is of order $q^{-3/2 - h}$, the size of the leading terms of
the tangential momentum equations. This is the force that the background alone would need, and
it is not smooth.

## The waves

The missing stress is supplied by the fluid itself. Add to the background $u_B$ a divergence-free
velocity $w$ that oscillates rapidly and has zero average around the axis, with a pressure $\pi$.
The residual changes by

$$
\mathcal{R}(u_B + w, p_B + \pi) = \mathcal{R}(u_B, p_B) + \mathcal{L}_{u_B}(w, \pi) + \nabla \cdot (w \otimes w) ,
$$

where $\mathcal{L}_{u_B}$ is the linearized operator. The quadratic term has a nonzero average:
the averages $\langle w_r w_\theta \rangle$ and $\langle w_r w_z \rangle$ are a momentum flux, a
Reynolds stress, and the plan is to make it equal to $T$. The linear term says how $w$ must evolve.
In the shear of the vortex a suitably oriented wave is amplified, while the shear also tilts its
wave vector and shortens its radial wavelength, so that viscous damping grows and finally wins.
Each wave is therefore a *pulse*: it grows from an exponentially small seed, peaks, and decays
again, inside a Gaussian envelope. The pulses are placed on finer and finer scales in space and
time as the singular point is approached.

Two families of pulses carry fluxes in two directions $v_1, v_2 \in \mathbb{R}^2$, and squared
amplitudes are positive. So the stress can be produced only if

$$
T = c_1 v_1 + c_2 v_2 \qquad \text{with } c_1, c_2 > 0 ,
$$

that is, only if $T$ lies in the open cone spanned by the two directions, at every point of the
annulus. This is a condition on the background profile, the *admissible stress cone*, and
designing a profile that satisfies it, together with everything else, is the longest part of the
proof.

## What must be paid for

*Separation.* Many pulses overlap in space and time, and products of different pulses would
spoil the average. The pulses are therefore written as functions of an extra variable $Y$ on a
two-dimensional torus and evaluated along a fixed curve $Y(r, t)$; pulses that overlap in space
and time are given disjoint supports in $Y$, so their products vanish identically.

*All orders.* A flat residual needs infinitely many corrections. The background is corrected to
every order in $q^{2h}$ before any wave is added. After the waves, what is left of the residual
is corrected in cycles, each of which gains the factor $q^{h/10}$. Neither series is known to
converge; both are summed with cutoffs that shrink fast enough, in the manner of Borel's lemma.

*Averages.* The averaged part of the residual is corrected by changing the mean flow, with
compact support. This is possible only if certain radial integrals vanish, and five scalar
moment equations must be solved at each step to arrange it.

## The steps

<!-- figure -->

1. [The leading profile](03-profile.md): profiles $E, U, \Pi$ whose stress vanishes outside the
   annulus and lies in the admissible cone inside it.
2. [The base flow](04-base.md): the profile corrected to every order, with residual equal to the
   stress divergence plus a flat error, and unbounded speed at the origin.
3. [The auxiliary torus](05-torus.md): supports in $Y$ that separate overlapping pulses.
4. [The waves](06-waves.md): the pulses, their averaged products, and the two linear inverses
   used by the corrections.
5. [The mean corrections](07-mean.md): compactly supported changes of the mean flow and the five
   moment equations.
6. [The correction cycle and the local field](08-cycle.md): the induction that raises the order of
   the residual, and the sum.
7. [The force and the energy](09-force.md): the cutoffs, the smooth force with compact support in
   positive time, and the bounded energy.
8. [Uniqueness](10-uniqueness.md): a smooth solution of bounded energy with the same force agrees
   with the constructed flow before time one, so no global one exists.
9. [Every viscosity, and the torus](11-viscosity.md): the rescaling to viscosity $\nu$ and the
   periodic corollary.
10. [The Lean statements](12-statement.md): the passage to alternatives (C) and (D).

[The background](13-background.md) lists the analysis that the steps share,
[the differences](14-differences.md) says where the Lean proof takes another route than the paper,
and [the coverage](15-coverage.md) measures how much of the Lean proof each section accounts for.

**Paper.** [§2, pp. 3–6](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=3)
and [§3, pp. 6–24](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=6),
with [Theorem 3.1, p. 15](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=15).
