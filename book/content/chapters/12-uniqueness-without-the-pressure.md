---
number: 12
slug: uniqueness-without-the-pressure
title: Uniqueness without the pressure
summary: The Lipschitz class of the blowup theorem, whose momentum equation is tested only against divergence-free fields, and the energy proof that two solutions in it with the same data and forces agree. The steps are rotated gradients, the Leray splitting, an energy identity built from increments, and Grönwall from zero.
phases: [uniqueness]
---

::: plain
The blowup theorem builds one solution that blows up. It also says that no other solution with the same start and the same force exists, even among solutions much rougher than the one it builds. The rival solutions only have to be Lipschitz, have finite energy and satisfy the equations after integration against smooth test fields, and in that form the pressure does not appear at all. The proof follows the energy of the difference of two solutions. It starts at zero and can grow at most exponentially, so it stays zero.
:::

The blowup theorem [[BoussinesqBlowup.GradientBlowup]] [@fluid_lean] produces a classical solution $(\theta,u,p)$ of the forced Boussinesq equations that blows up at a time $T$, and [What is proved](#/chapter/what-is-proved) states it in full. The last clause of the statement is easy to overlook. For every $T'<T$, any pair $(\theta',u')$ in a {{c12.lipclass}} on $[0,T']$, driven by the same forces and starting from the same data, equals $(\theta,u)$ on $[0,T']$. Without such a clause a reader could suspect that the blowup belongs to one particular solution, and that a tamer solution with the same data lives next to it. The clause rules this out. It does so among solutions that need not be smooth, need not have a pressure and need not be differentiable in time at any given moment.

The clause is proved by [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz]]. The method is the textbook energy method. Subtract the two solutions, show that the energy $y$ of the difference satisfies $y(s)\le K\int_0^s y$, and conclude from $y(0)=0$ that $y$ stays zero. The class, though, contains no pressure and no time derivative of the velocity, and the momentum equation is only known after integration against test fields. Every step that a textbook does pointwise is redone with integrals, in four moves:

1. Testing the weak equation with rotated gradients turns it into an identity for changes over time intervals.
2. The splitting of square integrable fields into a divergence-free part and a gradient part lets that identity be paired with the difference itself, and the pressure's role is taken by a gradient part that is never computed.
3. An energy identity follows from bounds on short time steps, without differentiating in time.
4. An energy inequality, in which transport terms vanish, and Grönwall's inequality finish.

## The uniqueness class

::: plain
The class asks for a temperature and a velocity that are Lipschitz in space and time, have bounded energy and bounded gradients, and whose velocity is divergence-free. The temperature equation must hold at almost every point. The momentum equation only has to hold after it is multiplied by a smooth divergence-free field and integrated, and in that form the pressure term is zero.
:::

The coordinates are numbered $x=(x_0,x_1)$ as in the Lean source, with $x_1$ vertical and $e_1$ the upward unit vector. The forced Boussinesq system with buoyancy constant $\kappa$ is

$$
\partial_t\theta+u\cdot\nabla\theta=f_\theta,\qquad
\partial_tu+(u\cdot\nabla)u+\nabla p=\kappa\theta e_1+f_u,\qquad
\nabla\cdot u=0. \tag{12.1}
$$

[[BoussinesqBlowup.ClassicalBoussinesq]] asks for (12.1) at every point of $[0,T)\times\mathbb R^2$ with a smooth pressure. [[BoussinesqBlowup.InLipschitzClass]] asks for much less on a closed slab $[0,T']\times\mathbb R^2$. Its six fields are:

- `lip`: the pair $(\theta,u)$ is locally Lipschitz on the slab, jointly in time and space.
- `energy`: $\|u(t)\|_{L^2}$ and $\|\theta(t)\|_{L^2}$ are finite and bounded by one constant $M$ for all $t\in[0,T']$.
- `gradBounded`: the spatial derivatives of $\theta(t)$ and $u(t)$ are bounded by one constant $M$.
- `divFree`: $\nabla\cdot u(t)=0$ at almost every point.
- `solvesθAE`: the temperature equation holds at almost every point of the slab.
- `solvesuWeak`: the momentum equation holds in the {{c12.weakform}} below.

A Lipschitz function is differentiable almost everywhere, so the temperature equation makes sense at almost every point. The momentum equation cannot be asked in the same way, because the class has no pressure to put in it. To see what replaces it, take a smooth field $\varphi(t,x)$ with compact support in $(0,T')\times\mathbb R^2$ and $\nabla\cdot\varphi(t,\cdot)=0$ at every time. Multiply the $i$-th momentum equation by $\varphi_i$, sum over $i$ and integrate over space and time. Integration by parts moves every derivative onto $\varphi$:

$$
\int\partial_tu_i\,\varphi_i=-\int u_i\,\partial_t\varphi_i,\qquad
\int(u\cdot\nabla)u_i\,\varphi_i=-\int u_iu_j\,\partial_j\varphi_i,\qquad
\int\partial_ip\,\varphi_i=-\int p\,\nabla\cdot\varphi=0 .
$$

The middle identity uses $\nabla\cdot u=0$ and the last one uses $\nabla\cdot\varphi=0$. The pressure is gone, and what remains is

$$
\int_0^{T'}\!\!\int_{\mathbb R^2}\sum_i\Big(u_i\,\partial_t\varphi_i+\sum_ju_iu_j\,\partial_j\varphi_i+(\kappa\theta\,\delta_{i1}+f_{u,i})\,\varphi_i\Big)\,dx\,dt=0. \tag{12.2}
$$

In Lean the field reads as follows, with `pd j` the partial derivative in $x_j$ and the integral taken over $\mathbb R\times\mathbb R^2$. It asserts (12.2) for every smooth, compactly supported $\varphi$ supported in the open slab and divergence-free in space at every time.

```lean
-- from BoussinesqBlowup.Main
  solvesuWeak : ∀ φ : ℝ × R2 → R2, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo 0 T' ×ˢ univ → (∀ z : ℝ × R2, div2 (fun y ↦ φ (z.1, y)) z.2 = 0) →
    ∫ z : ℝ × R2, ∑ i : Fin 2,
      ( (u z.1 z.2) i * deriv (fun τ ↦ (φ (τ, z.2)) i) z.1
        + ∑ j : Fin 2, (u z.1 z.2) i * (u z.1 z.2) j * pd j (fun y ↦ (φ (z.1, y)) i) z.2
        + (κ * θ z.1 z.2 * (if i = 1 then 1 else 0) + (fu z.1 z.2) i) * (φ z) i ) = 0
```

The test fields never touch $t=0$, because their support lies in the open interval $(0,T')$. The weak form alone therefore knows nothing about the initial data. The data enter through `lip`, which holds on the closed slab and makes every quantity below continuous up to $t=0$.

The constructed solution does have a pressure, and the original planar construction recovers it from the other fields. The field $g=\kappa\theta e_1+f_u-\partial_tu-(u\cdot\nabla)u$ is smooth and curl-free at every time, and `BoussinesqBlowup.Kit.gradient_of_curl_free_param` (`BoussinesqBlowup/Original/Kit/Bootstrap.lean`) integrates it along rays,

$$
p(t,x)=\int_0^1\langle x,\,g(t,sx)\rangle\,ds,
$$

which is smooth in $(t,x)$ with $\nabla p=g$. The uniqueness class never asks a rival to have one.

## Testing against rotated gradients

::: plain
In the plane a rotated gradient of any smooth scalar is automatically divergence-free. Testing the weak equation with such a field, switched on and off smoothly in time, gives a function of time whose weak derivative is known. A Lipschitz function with a known weak derivative is the integral of that derivative, so the equation becomes an exact statement about changes over time intervals.
:::

For a smooth compactly supported scalar $\psi$ the rotated gradient [[BoussinesqBlowup.perpGrad]] is

$$
\nabla^\perp\psi=(-\partial_1\psi,\ \partial_0\psi),\qquad
\nabla\cdot\nabla^\perp\psi=-\partial_0\partial_1\psi+\partial_1\partial_0\psi=0 .
$$

Multiplied by a smooth $\eta(t)$ supported in $(0,T')$, the field $\varphi(t,x)=\eta(t)\nabla^\perp\psi(x)$ is a {{c12.divfreetest}} for (12.2). With it, [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz_auxSliceWeak]] rewrites the weak form as $\int\eta'(t)\,a(t)\,dt=\int\eta(t)\,b(t)\,dt$, where

$$
a(t)=\int u(t)\cdot\nabla^\perp\psi\,dx,\qquad
b(t)=-\int\sum_i\Big(\sum_ju_iu_j\,\partial_j(\nabla^\perp\psi)_i+(\kappa\theta\,\delta_{i1}+f_{u,i})(\nabla^\perp\psi)_i\Big)dx .
$$

This says that $-b$ is the weak derivative of $a$. [[BoussinesqBlowup.SolutionConstruction.uniq_weak_deriv_1d]] turns that into a formula. If $a$ is Lipschitz on $[0,T]$, $b$ is integrable and $\int\eta'a=\int\eta b$ for every smooth $\eta$ supported in $(0,T)$, then

$$
a(s_2)-a(s_1)=-\int_{s_1}^{s_2}b(t)\,dt\qquad\text{for all }s_1,s_2\in[0,T].
$$

The identity holds up to the closed endpoints because $a$ is continuous there. This is the step where the Lipschitz hypothesis on the closed slab brings in the time $t=0$.

One more integration by parts, now in space and using $\nabla\cdot u=0$, puts the nonlinear term back in its transport form, $\int u_iu_j\,\partial_jw_i=-\int((u\cdot\nabla)u)\cdot w$ for $w=\nabla^\perp\psi$. The result, [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz_auxOneSol]], is an equation for one solution tested against one rotated gradient:

$$
\int\big(u(s_2)-u(s_1)\big)\cdot\nabla^\perp\psi\,dx
=\int_{s_1}^{s_2}\!\!\int\big(-(u\cdot\nabla)u+\kappa\theta e_1+f_u\big)\cdot\nabla^\perp\psi\,dx\,dt. \tag{12.3}
$$

Now write (12.3) for both solutions and subtract. Let $w=u'-u$ and $\vartheta=\theta'-\theta$. Both solutions feel the same force $f_u$, so it cancels, and [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz_auxUorth]] states

$$
\int\Big(w(s_2)-w(s_1)-\int_{s_1}^{s_2}F_u\,dt\Big)\cdot\nabla^\perp\psi\,dx=0,\qquad
F_u=-\big[(u'\cdot\nabla)u'-(u\cdot\nabla)u\big]+\kappa\vartheta e_1 . \tag{12.4}
$$

This is where the hypothesis "the same forces" is used for the velocity. The temperature forces cancel the same way in (12.6) below, and after that the forces are gone.

::: details The hypotheses on the forces
The theorem asks only that $f_u$ be continuous on the closed slab. The continuity makes $b$ integrable in time for each solution separately, which [[BoussinesqBlowup.SolutionConstruction.uniq_weak_deriv_1d]] needs before any subtraction happens. Nothing is asked of $f_\theta$, because the temperature is Lipschitz in time, so at almost every point its time derivative, $f_\theta$ included, is integrable without a hypothesis. After (12.4) and (12.6) the forces play no role. In the proof $F_u$ and the other time dependent fields are evaluated at the time $\max(0,\min(\tau,T'))$, so that they are defined for every real $\tau$ and agree with the true fields on $[0,T']$.
:::

In words, (12.4) says that the field $w(s_2)-w(s_1)-\int_{s_1}^{s_2}F_u$ is orthogonal in $L^2$ to every rotated gradient. A textbook would now say that it is therefore a gradient, the time integral of the difference of the two pressure gradients, and pair it with $w$ to make it vanish. The next section does exactly that without ever producing the gradient.

## The gradient part of a field

::: plain
Every square integrable vector field in the plane splits into a divergence-free part and a gradient part, and the two parts are orthogonal. A field orthogonal to all rotated gradients has no divergence-free part. Pairing it with a divergence-free field therefore gives zero, just as pairing a pressure gradient with a divergence-free velocity would.
:::

Write $L^2$ for the square integrable vector fields on $\mathbb R^2$, the type `L2Vec`. Two closed subspaces of it are defined by orthogonality to test fields:

$$
\texttt{divFreeL2}=\{\nabla\chi\}^\perp,\qquad \texttt{curlFreeL2}=\{\nabla^\perp\psi\}^\perp,
$$

with $\chi$ and $\psi$ ranging over smooth compactly supported scalars. A field in [[BoussinesqBlowup.divFreeL2]] is divergence-free in the weak sense and a field in [[BoussinesqBlowup.curlFreeL2]] is curl-free in the weak sense. [[BoussinesqBlowup.lerayQ]] is the orthogonal projection onto the curl-free fields, which in the plane are the gradient part of a field:

```lean
-- from BoussinesqBlowup.Hypotheses.BiotSavart
def lerayQ : L2Vec →L[ℝ] L2Vec := curlFreeL2.subtypeL ∘L curlFreeL2.orthogonalProjectionOnto
```

The classical {{c12.leray}} is $I-\texttt{lerayQ}$. The Lean source works with the complementary projection because it is the one whose kernel carries the information. [[BoussinesqBlowup.lerayQ_ker]] says that the kernel of `lerayQ` is exactly the divergence-free fields, and that the gradient part of any field is orthogonal to every divergence-free field:

```lean
-- from BoussinesqBlowup.Hypotheses
theorem lerayQ_ker (hP : PotentialTheoryR2) :
    LinearMap.ker (lerayQ : L2Vec →L[ℝ] L2Vec).toLinearMap = divFreeL2 ∧
    ∀ v w : L2Vec, w ∈ divFreeL2 → inner ℝ (lerayQ v) w = 0
```

The kernel of an orthogonal projection is the orthogonal complement of its range, here the closure of the span of the rotated gradients. That closure lies inside the divergence-free fields, since $\int\nabla^\perp\psi\cdot\nabla\chi=0$ by one integration by parts. The reverse inclusion is the one that needs analysis. It comes down to a field $v$ that is both weakly divergence-free and weakly curl-free, which must be shown to vanish. For a smooth compactly supported vector field $\phi$ the Laplacian splits as

$$
\Delta\phi=\nabla(\nabla\cdot\phi)+\nabla^\perp(\partial_0\phi_1-\partial_1\phi_0),
$$

a gradient plus a rotated gradient, and $v$ is orthogonal to both. Taking $\phi=\chi e_0$ and $\phi=\chi e_1$ gives $\int v_k\,\Delta\chi=0$ for each component and every test function $\chi$, so each component is weakly harmonic. Weyl's lemma, the field `weyl` of [[BoussinesqBlowup.PotentialTheoryR2]], makes each component equal almost everywhere to a smooth harmonic function $h$ that is still square integrable. [[BoussinesqBlowup.liouville_L2]] shows that such an $h$ is zero. The mean value property on the circle of radius $r$ around a point $c$ gives $2\pi|h(c)|\le\int_{-\pi}^{\pi}|h(c+re^{i\phi})|\,d\phi$. Integrating this in polar coordinates over the radii between $R/2$ and $R$, where the area element $r\,dr\,d\phi$ has $r\ge R/2$, and applying the Cauchy-Schwarz inequality on the disc of radius $R$ gives

$$
\frac{\pi R^2}{2}\,|h(c)|\le\int_{|x-c|<R}|h|\,dx\le\sqrt{\pi}\,R\,\|h\|_{L^2},
\qquad\text{so}\qquad |h(c)|\le\frac{2\|h\|_{L^2}}{\sqrt\pi\,R}\to0 .
$$

Of the five facts collected in `PotentialTheoryR2`, the uniqueness proof reads only Weyl's lemma. [The analysis underneath](#/chapter/the-analysis-underneath) proves it.

Two consequences carry the argument. [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz_auxKerQ]] says that a Lipschitz, square integrable field that is divergence-free almost everywhere lies in the kernel: one integration by parts puts it in `divFreeL2`. [[BoussinesqBlowup.SolutionConstruction.uniq_lerayQ_eq_self]] says that a square integrable field orthogonal to every rotated gradient is fixed by `lerayQ`, which is the definition of `curlFreeL2`.

[[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz_auxHodge]] puts them together. Take $A=w(s_1)$, $B=w(s_2)$, $\Phi=\int_{s_1}^{s_2}F_u\,dt$ and any divergence-free Lipschitz field $W$ of finite energy. By (12.4) the field $B-A-\Phi$ is orthogonal to every rotated gradient, so `lerayQ` fixes it. The velocities are divergence-free, so `lerayQ` kills $A$ and $B$, and linearity gives

$$
B-A=\Phi-\texttt{lerayQ}\,\Phi .
$$

The last term is the gradient part of the integrated nonlinearity. It plays the part of the integrated pressure difference, and the proof never computes it. Paired with $W$ it vanishes by the second half of `lerayQ_ker`. With $W=w(s_3)$, [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz_auxUIncr]] records the result, an identity for each {{c12.increment}} of the difference:

$$
\int\big(w(s_2)-w(s_1)\big)\cdot w(s_3)\,dx=\int\Big(\int_{s_1}^{s_2}F_u\,dt\Big)\cdot w(s_3)\,dx
\qquad(0\le s_1\le s_2\le T',\ s_3\in[0,T']). \tag{12.5}
$$

## The temperature

::: plain
The temperature equation holds at almost every point, so it has no pressure to remove. At almost every fixed position the temperature is a Lipschitz function of time with a known derivative, and the fundamental theorem of calculus gives its change over any interval. The same identity as for the velocity follows at once.
:::

The temperature needs no splitting. By Fubini's theorem, for almost every $x$ the equation `solvesθAE` holds at almost every $t$. At such an $x$ the function $t\mapsto\vartheta(t,x)$ is Lipschitz, and its derivative is almost everywhere

$$
F_\theta=u\cdot\nabla\theta-u'\cdot\nabla\theta' ,
$$

since the forces $f_\theta$ cancel again. The fundamental theorem of calculus for Lipschitz functions gives $\vartheta(s_2,x)-\vartheta(s_1,x)=\int_{s_1}^{s_2}F_\theta(t,x)\,dt$. Multiplying by $\vartheta(s_3,x)$ and integrating over $x$ gives [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz_auxΘIncr]], which has the same shape as (12.5):

$$
\int\big(\vartheta(s_2)-\vartheta(s_1)\big)\,\vartheta(s_3)\,dx=\int\Big(\int_{s_1}^{s_2}F_\theta\,dt\Big)\,\vartheta(s_3)\,dx . \tag{12.6}
$$

## An energy identity from increments

::: plain
A textbook proof differentiates the energy in time. Here only the identities for changes over intervals are known, and the fields need not be differentiable in time at a given moment. The proof chops a time interval into many short steps, shows that on each step the energy changes by the expected amount up to an error of the size of the step squared, and lets the number of steps grow.
:::

Both (12.5) and (12.6) are instances of one pattern. Let $V$ and $F$ be square integrable fields depending on time, with $\|V(\tau)\|_{L^2}\le B$ and $\|F(\tau)\|_{L^2}\le G$ on $[0,T]$, and suppose that for $\Phi=\int_{s_1}^{s_2}F$,

$$
\langle V(s_2)-V(s_1),\,V(s_3)\rangle=\langle\Phi,\,V(s_3)\rangle\qquad(s_1\le s_2) . \tag{12.7}
$$

[[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz_auxIncr]] concludes the energy identity

$$
\|V(s)\|^2-\|V(0)\|^2=2\int_0^s\langle F(\tau),V(\tau)\rangle\,d\tau\qquad(s\in[0,T]).
$$

The proof has three moves. Write $V_1=V(s_1)$, $V_2=V(s_2)$ and $h=s_2-s_1$.

**Continuity from the equation.** Apply (12.7) with $s_3=s_2$ and with $s_3=s_1$ and subtract. This gives $\|V_2-V_1\|^2=\langle\Phi,V_2-V_1\rangle\le\|\Phi\|\,\|V_2-V_1\|$, and $\|\Phi\|\le Gh$. So $\|V_2-V_1\|\le Gh$, which is [[BoussinesqBlowup.SolutionConstruction.eLpNorm_sub_le_of_inner_increment]]. The difference is Lipschitz in time as an $L^2$ valued map, and the constant comes from the equation, not from the hypotheses.

**One short step.** Apply (12.7) with $s_3=s_1$ and with $s_3=s_2$ and add:

$$
\|V_2\|^2-\|V_1\|^2=\langle V_2-V_1,V_2+V_1\rangle=2\langle\Phi,V_1\rangle+\langle\Phi,V_2-V_1\rangle .
$$

The expected change is $2\int_{s_1}^{s_2}\langle F(\tau),V(\tau)\rangle d\tau=2\langle\Phi,V_1\rangle+2\int_{s_1}^{s_2}\langle F(\tau),V(\tau)-V_1\rangle d\tau$. The two differ by $\langle\Phi,V_2-V_1\rangle-2\int\langle F(\tau),V(\tau)-V_1\rangle d\tau$. By the first move the first term is at most $Gh\cdot Gh$ and the second at most $2h\cdot G\cdot Gh$, so the error of one step is at most $3G^2h^2$.

**Many short steps.** [[BoussinesqBlowup.SolutionConstruction.uniq_eq_integral_of_sq_increments]] is a lemma about real functions. If $|y(s_2)-y(s_1)-\int_{s_1}^{s_2}\varphi|\le C(s_2-s_1)^2$ for all $0\le s_1\le s_2\le T$, then $y(s)-y(0)=\int_0^s\varphi$. Split $[0,s]$ into $N$ equal steps and add the errors. The defect $D=y(s)-y(0)-\int_0^s\varphi$ satisfies

$$
|D|\le N\cdot C\Big(\frac sN\Big)^2=\frac{Cs^2}{N}.
$$

If $D$ were not zero, any $N>Cs^2/|D|$ would contradict this. [Figure 12.1](#/chapter/uniqueness-without-the-pressure/figure-ch12-short-steps) runs the argument for $C=s=1$: the steps close in on the diagonal, where the allowed error vanishes, and their total allowance falls below a fixed defect of $0.02$ once $N>50$. In the uniqueness proof $y=\|V\|^2$, $\varphi=2\langle F,V\rangle$ and $C=3G^2$.

![Left: a staircase of shaded squares along the diagonal of a unit square, with a dot at the upper left corner of each, refining until it hugs the diagonal. Right: on log-log axes a falling line drawn up to the current number of steps, crossing a horizontal dashed level at N equal to fifty.](assets/ch12-short-steps.gif "The proof of uniq_eq_integral_of_sq_increments for C = s = 1, as the number N of equal steps grows from 1 to 200. Left: the step from $a_k$ to $a_{k+1}$ is the dot $(a_k,a_{k+1})$ in the plane of pairs $(s_1,s_2)$, the corner of a square of side $h=s/N$ on the diagonal, whose area $h^2$ is the error the hypothesis allows that step, and the N squares together have area $Cs^2/N$. Right: this total bounds the defect D and falls below a fixed defect of 0.02 once N > 50, so no positive defect survives. The defect level is illustrative, since the lemma proves D = 0.")

The main proof applies this twice. For the velocity $V=w$, $F=F_u$ and $G=(8M+4|\kappa|)E$. For the temperature $V=\vartheta$, $F=F_\theta$ and $G=4ME$. Here $M$ is the larger of the two gradient bounds and $E$ the larger of the two energy bounds, and $B=2E$ bounds the differences. Only the finiteness of these numbers matters.

## The energy inequality

::: plain
The change of the energy of the difference is an integral of the difference against the nonlinear terms. Transport by a divergence-free velocity moves energy around without creating any, so the worst terms vanish. What is left is bounded by the gradients of one solution times the energy of the difference.
:::

With the two energy identities in hand, the remaining work is to bound the integrand $2\langle F_u,w\rangle+2\langle F_\theta,\vartheta\rangle$ at a fixed time. [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz_auxEnergy]] does this for two pairs $(u_1,\theta_1)$ and $(u_2,\theta_2)$ of $M$-Lipschitz, square integrable fields with divergence-free velocities, where $w=u_2-u_1$ and $\vartheta=\theta_2-\theta_1$. The differences of the nonlinear terms split as

$$
(u_2\cdot\nabla)u_2-(u_1\cdot\nabla)u_1=(u_2\cdot\nabla)w+(w\cdot\nabla)u_1,\qquad
u_2\cdot\nabla\theta_2-u_1\cdot\nabla\theta_1=u_2\cdot\nabla\vartheta+w\cdot\nabla\theta_1 .
$$

The first term of each split is a {{c12.transport}} term, and it contributes nothing. [[BoussinesqBlowup.SolutionConstruction.uniq_transport_zero]] states $\int(b\cdot\nabla v)\,v\,dx=0$ for a Lipschitz, square integrable, divergence-free $b$ and a Lipschitz, square integrable scalar $v$. Formally $(b\cdot\nabla v)v=\tfrac12\nabla\cdot(bv^2)$ when $\nabla\cdot b=0$, and a divergence integrates to zero. The lemma proves it at the regularity of the class, with $b=u_2$ and $v$ each component of $w$, and then $v=\vartheta$. What remains is

$$
-2\int((w\cdot\nabla)u_1)\cdot w\,dx+2\kappa\int\vartheta\,w_1\,dx-2\int(w\cdot\nabla\theta_1)\,\vartheta\,dx .
$$

Every partial derivative of $u_1$ and $\theta_1$ is bounded by $M$, and $2|ab|\le a^2+b^2$ handles each product:

- The velocity term is a sum of four products $w_j\,\partial_ju_{1,i}\,w_i$, each at most $M(w_i^2+w_j^2)$, in total $4M|w|^2$.
- The buoyancy term is at most $|\kappa|(\vartheta^2+w_1^2)\le|\kappa|(\vartheta^2+|w|^2)$.
- The temperature term is a sum of two products $w_j\,\partial_j\theta_1\,\vartheta$, in total at most $M(|w|^2+2\vartheta^2)$.

The sum is $(5M+|\kappa|)|w|^2+(2M+|\kappa|)\vartheta^2$. The lemma states the rounder constant

$$
2\int F_u\cdot w+2\int F_\theta\,\vartheta\le(8M+|\kappa|)\Big(\int|w|^2+\int\vartheta^2\Big). \tag{12.8}
$$

Only the gradients of one of the two solutions enter the bound. The class asks both to have bounded gradients because the roles of the two are symmetric in the statement, and the main proof takes $M$ as the larger of the two bounds.

## Grönwall from zero

::: plain
The identity and the inequality together say that the energy of the difference is at most a constant times its own integral. Grönwall's inequality then bounds it by its starting value times an exponential. The starting value is zero, so the bound is zero however large the constant is.
:::

Let $y(s)=\int|w(s)|^2+\int\vartheta(s)^2$. The equal initial data make $y(0)=0$. The two energy identities give $y(s)=2\int_0^s(\langle F_u,w\rangle+\langle F_\theta,\vartheta\rangle)\,d\tau$, and (12.8) bounds the integrand by $Ky$ with $K=8M+|\kappa|$. So

$$
y(s)\le K\int_0^sy(\tau)\,d\tau\qquad(s\in[0,T']).
$$

[[BoussinesqBlowup.SolutionConstruction.uniq_gronwall]] is {{c12.gronwall}} in the form needed here, with the zero start built in:

```lean
-- from BoussinesqBlowup.Uniqueness.LipschitzSolutions.LipschitzFields
theorem uniq_gronwall (y : ℝ → ℝ) (K T : ℝ) (hK : 0 ≤ K) (hy : ContinuousOn y (Icc 0 T))
    (h : ∀ s ∈ Icc 0 T, y s ≤ K * ∫ τ in (0 : ℝ)..s, y τ) : ∀ s ∈ Icc 0 T, y s ≤ 0 := by
```

In Lean this is one line: LeanPDE's integral Grönwall inequality turns $y\le\delta+K\int_0^ty$ into $y(t)\le\delta e^{Kt}$, and the proof takes $\delta=0$. By hand, look at $z(r)=e^{-Kr}\int_0^ry$. Its derivative $e^{-Kr}\big(y(r)-K\int_0^ry\big)$ is at most zero and $z(0)=0$, so $z\le0$. Hence $\int_0^ry\le0$, and then $y(s)\le K\int_0^sy\le0$. [[BoussinesqBlowup.SolutionConstruction.eq_zero_of_energy_increment]] applies this to a nonnegative energy that starts at zero and whose increments are twice the integrals of a rate bounded by $K$ times the energy: the energy vanishes. [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz_auxConclude]] applies that to the sum of the two energies, which are nonnegative, and concludes that both vanish on $[0,T']$.

![Exponential curves rising from three positive starting values and a flat line at zero for the zero start.](assets/ch12-energy.png "The Grönwall bound $y(0)e^{Kt}$ for the energy of the difference of two solutions, against $Kt$ with $K=8M+|\kappa|$, for three positive starts, and the zero start of the uniqueness proof, for which the bound is zero at all times. The starting values are illustrative, the curves are exact.")

The size of $K$ does not matter. In the construction the buoyancy constant is $\kappa=10^5$, so $K\ge10^5$ and $e^{KT'}$ is astronomically large. It multiplies $y(0)=0$. A uniqueness proof by energy is insensitive to every constant in it, which is why the crude $8M+|\kappa|$ and $3G^2$ are good enough.

The last step turns zero energy into equality. For each $t$ the difference $w(t)$ has zero $L^2$ norm, so it vanishes almost everywhere. It is continuous, so it vanishes everywhere, and the same holds for $\vartheta(t)$. The conclusion of [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz]] is equality of functions, $\theta'(t)=\theta(t)$ and $u'(t)=u(t)$ for every $t\in[0,T']$.

::: details Small facts that keep the integrals finite
The fields of the class are not compactly supported, so every integral above has to be shown to exist. The workhorse is [[BoussinesqBlowup.SolutionConstruction.uniq_lip_L2_bounded]]: a Lipschitz, square integrable function on the plane is bounded. Around a point where $|v|$ is large, the Lipschitz bound keeps $|v|$ large on a disc of fixed size, and that disc would carry more $L^2$ norm than $v$ has. Bounded and square integrable fields multiply into integrable ones, and bounded gradients make the nonlinear terms $(u\cdot\nabla)u$ square integrable with the bounds $G$ quoted above.
:::

## Where the theorem is used

::: plain
The uniqueness clause is part of the statement of the blowup theorem, so the final proof has to call the uniqueness theorem. It is called for the constructed solution at the buoyancy constant of the construction, and a scaling of the temperature carries the clause to every positive constant. The affine core theorem calls the same theorem.
:::

[[BoussinesqBlowup.GradientBlowup]] is equivalent to $\forall\kappa>0$, [[BoussinesqBlowup.GradientBlowupAt]] $\kappa$. The body asks for the classical solution and its blowup properties, and among them for two statements about the Lipschitz class. The solution itself lies in the class on each $[0,T']$ with $T'<T$, and every rival in the class with the same data and forces equals it there:

```lean
-- from BoussinesqBlowup.Rescaling
def GradientBlowupAt (κ : ℝ) : Prop :=
  ∃ (T : ℝ) (_ : 0 < T) (S : Staircase T)
    (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2),
    ClassicalBoussinesq κ T θ p u fu fθ ∧ (∀ t ∈ Ico 0 T, InClassP (θ t) (u t)) ∧
...
    (∀ T' < T, 0 < T' → InLipschitzClass κ T' θ u fθ fu) ∧
...
    (∀ T' < T, 0 < T' → ∀ θ' u', InLipschitzClass κ T' θ' u' fθ fu →
        θ' 0 = θ 0 → u' 0 = u 0 → ∀ t ∈ Icc 0 T', θ' t = θ t ∧ u' t = u t)
```

The restriction to $T'<T$ is forced. The solution blows up at $T$, so its gradient bound fails on $[0,T]$, and the class on $[0,T']$ asks for a bound only up to $T'$.

A construction runs at one buoyancy constant $\kappa'$. In the default library it is the affine-core construction, at $\kappa'=1$: the uniqueness clause of the affine-core theorem is proved with [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz]] at the constant 1, as the last paragraph of this section says, [[BoussinesqBlowup.gradientBlowupAt_one_of_affineCore]] keeps the clause, and [[BoussinesqBlowup.gradientBlowup_of_affineCore]] applies [[BoussinesqBlowup.boussinesq_rescale]]. In the original planar proof, kept as the library `BoussinesqBlowupOriginal` ([The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass)), the constant is $\kappa'=10^5$. `BoussinesqBlowup.gradientBlowupAt_of_windows` (`BoussinesqBlowup/Original/Outline.lean`) proves `GradientBlowupAt 1e5`, and its last line calls the uniqueness theorem with that constant. `BoussinesqBlowup.gradientBlowup_of_windows` (`BoussinesqBlowup/Original/Outline.lean`) then applies the same rescaling lemma. The lemma turns a solution at $\kappa'$ into one at any $\kappa>0$ by scaling the temperature. With $c=\kappa'/\kappa$, the solution $(\theta',p,u,f_\theta',f_u)$ at $\kappa'$ becomes $(c\theta',p,u,cf_\theta',f_u)$ at $\kappa$, because $\kappa\,c\theta'=\kappa'\theta'$ leaves the momentum equation unchanged and the temperature equation is linear in $\theta$ and $f_\theta$. The uniqueness clause travels backwards along the same map. A rival $(\theta'',u'')$ at $\kappa$ with forces $(cf_\theta',f_u)$ becomes $(c^{-1}\theta'',u'')$ at $\kappa'$ with forces $(f_\theta',f_u)$. Scaling a temperature by a constant keeps it Lipschitz, square integrable and with bounded gradient, so the rival stays in the class, and uniqueness at $\kappa'$ applies to it.

In the original proof the theorem's other hypotheses are met by the planar construction. The velocity force is smooth on every closed slab below the blowup time, which gives its continuity. `BoussinesqBlowup.designed_pair_solves` (`BoussinesqBlowup/Original/SolutionConstruction/DesignedSolution.lean`) shows that the constructed temperature and velocity are in the class on each such slab. The hypothesis `PotentialTheoryR2` stays a hypothesis of `gradientBlowup_of_windows` and is discharged one level up, in `BoussinesqBlowup.theorem01'` (`BoussinesqBlowup/Original/Outline.lean`), by [[BoussinesqBlowup.Lit.potential_theory_R2]].

The affine core theorem of [An exactly affine core](#/chapter/an-exactly-affine-core) has a uniqueness clause with $\kappa=1$ for rivals in a class of its own, the X class. Its proof, [[AffineCore.Assembly.XClassUniquenessStatement.proof]], moves the rival into the Lipschitz class by its hypothesis `XClassSubLipschitzClass` and calls [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz]] with the constant 1. The same theorem serves both, with the buoyancy constant as a parameter.

## The same argument in three dimensions

::: plain
The Euler theorem through a ring has a uniqueness clause too, for three-dimensional velocities with no temperature. The proof is the same, with curls of vector fields in place of rotated gradients. The analytic input is again a Weyl and Liouville statement, now in space.
:::

The Euler theorem of [Into three dimensions](#/chapter/into-three-dimensions) states uniqueness in [[EulerBlowup.InLipschitzClass3]]. It has four fields: `lip`, `energyGrad` (energy and gradient bounds in one field), `divFree` and `solvesWeak`. The last is (12.2) in three dimensions without the buoyancy term, tested against smooth compactly supported fields that are divergence-free in space. [[EulerBlowup.Ring3D.uniqueness_lipschitz3]] has the same hypotheses as the planar theorem, with one force $f$, and concludes $u'(t)=u(t)$ on $[0,T']$.

In three dimensions a rotated gradient is replaced by a curl. The test space [[EulerBlowup.Ring3D.curlTests3]] is spanned by the fields $\nabla\times\phi$ for smooth compactly supported vector fields $\phi$, and [[EulerBlowup.Ring3D.lerayQ3]] projects onto its orthogonal complement, the weakly curl-free fields. The planar identity for the Laplacian has its spatial form $\Delta\phi=\nabla(\nabla\cdot\phi)-\nabla\times(\nabla\times\phi)$, so a field that is weakly divergence-free and weakly curl-free is again weakly harmonic in each component. [[EulerBlowup.Ring3D.PotentialTheoryR3]] packages Weyl's lemma and the $L^2$ Liouville theorem into one field, `weylLiouville_L2`:

$$
v\in L^2(\mathbb R^3),\qquad\int v\,\Delta\varphi=0\ \text{ for all test functions }\varphi\qquad\Longrightarrow\qquad v=0\ \text{almost everywhere},
$$

and that field is the only one the three-dimensional uniqueness proof reads. [[EulerBlowup.Ring3D.Lit3.potential_theory_R3]] proves the proposition. The energy inequality, [[EulerBlowup.Ring3D.s_unq_4_auxEnergy]], loses its buoyancy and temperature terms. The transport term still vanishes, and the stretching term $(w\cdot\nabla)u$ is now a sum of nine products $w_j\,\partial_ju_i\,w_i$, which gives $K=6M$ in place of $8M+|\kappa|$. The increments and the energy identity follow the planar pattern step by step, and the final step calls the planar Grönwall step [[BoussinesqBlowup.SolutionConstruction.eq_zero_of_energy_increment]] itself, for the one energy of the velocity difference.
