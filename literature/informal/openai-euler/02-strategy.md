# The strategy

## One sentence

The proof builds a sequence of exact smooth Euler solutions $U_j$, each made from the one before by
adding a localized wave of very high frequency, in such a way that the gradient of $U_j$ at the origin
becomes arbitrarily large at times $t_j$ that increase to a finite limit, while the initial
velocities $U_j(0)$ converge in every Sobolev norm; the limit of the initial velocities is the datum
of the theorem.

## Why a limit of solutions helps

No single $U_j$ blows up. Each is smooth on its whole interval. What the construction controls is
the pair of facts
[(2.1), p. 3](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=3)

$$
|\nabla U_j(t_j, 0)| \longrightarrow \infty, \qquad
\sum_j \|U_j(0) - U_{j-1}(0)\|_{H^m} < \infty \quad \text{for every fixed } m,
$$

with $t_j \uparrow T_\infty < \infty$. The second fact gives a smooth limit $u_0$ of the initial
velocities. Suppose the lifespan of its solution $u$ were larger than $T_\infty$, so that $u$ is
smooth on the closed interval $[0, T_\infty]$ and bounded there in $H^4$. Smooth Euler solutions
depend continuously on their data in $H^3$ as long as one of them stays bounded in $H^4$, so $U_j$
would stay close to $u$ in $C^1$ up to the time $t_j$, for all large $j$. But $\nabla u$ is bounded
on $[0, T_\infty]$ and $\nabla U_j(t_j, 0)$ is not. So the solution from $u_0$ is not smooth on the
closed interval $[0, T_\infty]$: its lifespan is at most $T_\infty$. Whether it is equal to
$T_\infty$ or smaller is not decided. This is the whole use of the limit, and it is why the
initial increments must be small in every Sobolev norm while the later gradients are large.

## The wave and the mechanism of growth

Fix a stage, and call the solution $u$ already built the *parent* and the next one the *child*.
We add to the parent a *packet*: an oscillation with a fixed phase in the particle coordinates of
the parent, cut off to a ball of small radius $\ell$ around the origin. If $X(t, a)$ is the
position at time $t$ of the particle that starts at $a$, and $a = \ell y$, the phase is
$k \, m_0 \cdot y$ for a unit vector $m_0$ and a large frequency $k$. Its gradient in physical space
points along the transported normal $m = F^{-T} m_0$, where $F = \nabla_a X$ is the deformation.
Along each particle path the normal $m$ and the amplitude $v$ of the wave obey the linear system
[(2.4), p. 3](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=3)

$$
m_t = -M^T m, \qquad v_t = -M v + 2 m \, \frac{m \cdot M v}{|m|^2}, \qquad m \cdot v = 0,
$$

where $M = \nabla u$ is the velocity gradient of the parent along the path. The leading part of
the velocity increment is $(\ell \alpha / k) \, \chi_1(y) \, v \, f_\delta(k m_0 \cdot y)$, with a
cutoff $\chi_1$, an amplitude $\alpha$ and a periodic profile $f_\delta$. Differentiating the phase
gives the leading gradient $\alpha \chi_1 \, v \otimes m \, f_\delta'$. The point of the high
frequency is in these two formulas: raising $k$ makes the velocity small, of order $1/k$, and leaves
the gradient unchanged.

All flows are odd, $u(t, -x) = -u(t, x)$, so the origin is a fixed particle. There the gradient of
the parent contains a rank-one shear $h \, q p^T$, with a large scalar $h$ and orthonormal vectors
$p, q$: it sends $p$ to $h q$ and kills everything perpendicular to $p$. In the system above this
shear, acting together with the older part of the gradient of the parent, rotates the normal $m$
and makes the amplitude $v$ grow exponentially, for a time that is long in the natural units. At a target time the directions $m/|m|$ and $v/|v|$ are a new orthonormal
pair, and the leading gradient of the packet at the origin is a new shear in that pair. We choose
$\alpha$ so that this new shear has a prescribed, much larger size. The child then carries a shear
of the same form as the parent's, and the step can be repeated.

Growth also explains why the initial data converge. The packet is exponentially smaller at its
start than at its target, by a factor $e^{-b x}$ in a scale parameter $x$ of the stage
[(4.12), p. 36](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=36).
The scales are chosen so that this factor beats every power of the frequency that differentiating
the initial increment costs.

## Two things that must be paid for

*Exactness.* A wave on a moving background is only an approximate solution. The proof corrects it
to an exact one in three moves. First it treats the phase as an independent angle $\theta$ and
expands the increment in powers of $1/k$; at each order two linear problems are solved, one for the
part that does not depend on $\theta$ (the *mean* part) and one for the oscillating part. Then it
stops after $N_k = \lfloor k^{\vartheta} \rfloor$ orders, with $\vartheta = 10^{-6}$, which leaves a
residual smaller than every power of $1/k$. Finally it solves a nonlinear equation for a last
correction that starts from zero, so that the initial velocity is exactly the one the expansion
prescribes. This needs bounds on all derivatives at once with one growth constant, which is why the
norms are factorial (Gevrey) norms.

*The pressure.* The two linear problems are boundary value problems in time for a displacement,
and the proof that they are uniquely solvable uses that the pressure Hessian of the parent is
bounded above, $\nabla^2 p \le K_+ I$, on a short enough time interval. So the construction must keep this one-sided
bound for all stages, with the same $K_+$. The packet changes the pressure Hessian, to leading order,
by a multiple of $-(m \cdot M v) \, m \otimes m \, f_\delta'$. The geometry gives $m \cdot M v > 0$ once
the wave has started to grow, and the profile is chosen with $f_\delta'$ large and positive near the
phase zero and bounded below elsewhere. So the large part of the change is negative semidefinite
and only a small part can raise the upper bound; these small parts are summable over the stages.

## The steps

<!-- figure -->

The sections follow the default route of the Lean proof, which is the order of the paper
([§2.3, pp. 5–6](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=5)).

1. [The setting](03-setting.md): particle coordinates, the packet in lifted variables, the
   factorial norms, and the hypotheses on a parent.
2. [The mean inverse](04-mean.md) and [the transverse inverse](05-transverse.md): the two linear
   problems, with bounds that lose a fixed number of derivatives.
3. [The expansion](06-expansion.md): the coefficients order by order, and the size of the residual.
4. [The correction](07-correction.md): the exact solution.
5. [One packet](08-packet.md): what the iteration uses from the exact solution, namely the new
   gradient and pressure Hessian, the new particle map, and the initial increment.
6. [Amplification](09-amplification.md): the growth of the wave in the shear of the parent, the sign
   of the pressure change, and the frame for the next stage.
7. [The iteration](10-iteration.md): the choice of all scales and the induction over the stages.
8. [The limit](11-limit.md): the limiting datum and the proof that its solution does not live on
   the whole base interval.
9. [Continuation](12-continuation.md): local existence, uniqueness and stability, and the two
   statements at the blowup time.
10. [The Lean statement](13-statement.md): the passage from the library's own definitions to the
    statement of Section 1, and the exclusion of a global solution.

[The background](14-background.md) lists the analysis that the steps share.
[The differences](15-differences.md) says where the Lean proof takes another route than the paper,
and [the coverage](16-coverage.md) measures how much of the Lean proof each section accounts for.

**Paper.** [§2, pp. 3–6](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=3), with [Figure 1, p. 6](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf#page=6).
