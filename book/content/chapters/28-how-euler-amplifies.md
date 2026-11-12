---
number: 28
slug: how-euler-amplifies
title: How Euler amplifies
summary: The Euler theorem, its proof in five steps with the chapter and Lean declaration of each, and the mechanism behind it. A localized oscillation rides a smooth odd parent flow, its phase normal turns and its velocity gradient grows along the central trajectory, and its size at time zero stays summable in every Sobolev norm while its gradient at the target time becomes the shear of the next stage. I follow the paper's Sections 1 and 2 and point to the Lean stage invariant that carries the whole iteration.
phases: [euler-amplification]
---

::: plain

The Euler equations describe an ideal fluid, with no viscosity and no outside force. The theorem says that a smooth starting velocity, zero outside a bounded region, can develop an infinite velocity gradient after a finite time. The proof builds a sequence of exact smooth solutions, each one the previous flow plus one small, fast-oscillating {{c28.packet}}. Each packet is stretched by the flow it rides on until its own gradient is large, and that gradient then stretches the next packet. It is a relay: every runner starts tiny, is carried to full speed by the one before, and then hands the baton on.

:::

The Euler paper [@openai_euler] proves that the unforced incompressible Euler equations

$$
\partial_tu+(u\cdot\nabla)u+\nabla p=0,\qquad \nabla\cdot u=0,\qquad u(\cdot,0)=u_0 \tag{1.1}
$$

on $\mathbb R^3$ can lose smoothness in finite time from a smooth, compactly supported, divergence-free initial velocity. The initial data live in $C^\infty_{c,\sigma}(\mathbb R^3)=\{u_0\in C_c^\infty(\mathbb R^3;\mathbb R^3):\nabla\cdot u_0=0\}$, and $T^*(u_0)$ denotes the maximal lifespan of the smooth solution. Local existence [@kato1972] gives $T^*(u_0)>0$, so the content of the theorem is that the lifespan can also be finite.

**Theorem 1.1.** There is $u_0\in C^\infty_{c,\sigma}(\mathbb R^3)$ with $0<T^*(u_0)<\infty$. Its smooth solution satisfies

$$
\limsup_{t\uparrow T^*}\|\nabla u(t)\|_{L^\infty}=\infty,\qquad \int_0^{T^*}\|\operatorname{curl}u(t)\|_{L^\infty}\,dt=\infty.
$$

The first statement says the largest velocity gradient is unbounded as $t\uparrow T^*$, possibly only along a sequence of times (hence the limsup). The second says the vorticity, the antisymmetric part of $\nabla u$, is so large near $T^*$ that its supremum is not even integrable in time, which says more than unboundedness of the curl. In Lean the theorem is [[Euler.exists_compact_smooth_euler_singularity]], whose statement I quote and read line by line in [The limiting datum](#/chapter/the-limiting-datum). The two divergence statements come from separate arguments, both in [Section 6.3](#/chapter/the-limiting-datum/continuation-criteria). The gradient statement follows from the $H^3$ energy estimate and a restart by local existence, and in Lean it is [[EulerOrdinarySobolev.FiniteLifespan.maximalGradientNorm_limsup]]. The integral is forced by the Beale, Kato and Majda criterion, whose engine is a logarithmic inequality for the velocity gradient.

The proof builds exact smooth odd Euler solutions $U_j$, one per stage, and runs in five steps, drawn in the paper's Figure 1 as a loop.

1. *Construct the mean and oscillatory corrections* (Section 3, [A wave packet on a smooth flow](#/chapter/a-wave-packet-on-a-smooth-flow)). A smooth parent supplies the coefficients of two linear inverses. Lemma 3.2 controls their derivatives, hence the expansion in $k^{-1}$, whose coefficients in Lean are [[Euler.PacketProfileRecursion.profiles]].
2. *Obtain an exact Euler solution* (Section 3.6, same chapter). A final correction removes the remaining error and the fields are restricted to the phase graph. Proposition 3.1 collects the gradient, pressure, initial-data and particle-map estimates. In Lean a full packet choice at every admissible frequency is [[Euler.ParentPacketFrames.exists_geometryJoinedChoice]].
3. *Prove amplification and transfer of the frame* (Section 4, [Amplification and transfer](#/chapter/amplification-and-transfer)). Proposition 4.1 supplies the growing transverse solution and the propagator bound that Proposition 3.1 needs, and shows that the target frame satisfies the hypotheses for another application. In Lean this is [[Euler.PacketMovingFrame.PhysicalGeometryData.exists_geometry]].
4. *Choose the scales and iterate* (Section 5, [Scales and iteration](#/chapter/scales-and-iteration)). The amplitudes, frequencies, localization lengths and time intervals are fixed in one order. The seed and the inductive step produce $U_j$ with (2.1). In Lean the iteration is [[EulerPacketInduction.stages]], which starts from [[Euler.PacketInductionScales.Scales.firstStage]] and repeats [[EulerPacketInduction.Stage.successor]].
5. *Pass to the limiting initial datum* (Section 6, [The limiting datum](#/chapter/the-limiting-datum)). Smooth convergence of the initial data, stability under the assumption of continuation, and the two divergence statements. In Lean the limit is [[EulerPacketInduction.initialDatum]] and its finite lifespan is [[EulerPacketInduction.initialDatum_finite_lifespan]].

![A loop of four boxes: the corrections of a packet, an exact Euler solution with the packet added, amplification by the parent shear, and the choice of scales in which the child becomes the parent, each with its chapter, paper section and declaration. An arrow leaves the loop after infinitely many stages for a fifth box, the limiting datum with a finite lifespan.](assets/ch28-proof-loop.png "The five steps of the Euler proof. Steps 1 to 4 run once per stage, and step 5 takes the limit of the stages.")

[Figure 28.1](#/chapter/how-euler-amplifies/figure-ch28-proof-loop) draws the loop with the chapter and the declaration of each step.

The paper proves the packet estimate of Proposition 3.1 first, under growth assumptions on the transverse solution, and only then proves in Proposition 4.1 that the parent shear provides those assumptions. Separating them keeps the correction machinery independent of the geometry of any particular frame.

## Historical context

::: plain

Earlier blowup results for Euler all give up something: the data are only finitely differentiable, or smooth except at a point or a circle, or the fluid is pushed by a force, or it sits in a container with a wall. Theorem 1.1 gives up none of these. The older work on waves riding on flows supplies the linear equations that steer each packet.

:::

The criterion of {{c28.bkm}} [@beale1984] says that a smooth three-dimensional Euler solution continues past $T$ whenever $\int_0^T\|\operatorname{curl}u(t)\|_{L^\infty}\,dt<\infty$. So any finite-time breakdown must make this integral diverge. The Lean form of the contrapositive, for the maximal solution of a finite lifespan, is [[EulerOrdinarySobolev.FiniteLifespan.vorticity_lintegral_eq_top]]. Its proof goes through the logarithmic gradient bound [[EulerOrdinarySobolev.logarithmic_gradient_bound]], which is the same inequality the paper uses at the end of Section 6.

::: details Related work, as the paper lists it

*Blowup at low regularity.* Elgindi proved finite-time blowup on $\mathbb R^3$ for axisymmetric velocities without swirl in $C^{1,\alpha}$ for small $\alpha>0$ [@elgindi2021], and Elgindi, Ghoul and Masmoudi proved stability of that blowup and gave finite-energy examples [@elgindi2021b]. Córdoba, Martínez-Zoroa and Zheng obtained blowup from finite-energy $C^{1,\alpha}$ data smooth away from the origin, with vorticity placed in infinitely many regions accumulating at the origin [@cordoba2025]. Elgindi and Pasqualotto did the same with data smooth away from a circle [@elgindi2023], and recent preprints of Chen [@chen2026] and Shkoller [@shkoller2026] reach every $0<\alpha<1/3$ in the axisymmetric no-swirl class. None of these data is smooth.

*Forcing and other models.* For each $0<\varepsilon<1/2$, Córdoba and Martínez-Zoroa built finite-energy solutions of the forced Euler equations with velocity in $C^{3,1/2}$ before blowup and force bounded in $C^{1,1/2-\varepsilon}\cap L^2$, along which $\int_0^t\|\nabla u\|_{L^\infty}$ diverges at a finite time [@cordoba2023]. For the incompressible porous media equation, the same authors produced singularities from smooth data by successive amplification of oscillatory layers, using approximations of increasing order to keep every derivative of the source bounded [@cordoba2024]. The present construction has the same two ingredients (successive amplification and approximations of every order), now for unforced Euler. The paper also points out that Córdoba and Martínez-Zoroa use a vorticity layer to amplify a more localized layer in their forced construction, which is the relay idea in a forced setting.

*Smooth data in a bounded domain.* Chen and Hou proved blowup from smooth data in an axially periodic cylinder with an impermeable wall, combining analysis with rigorous numerics [@chen2022] [@chen2025]. Theorem 1.1 has no boundary.

*Norm inflation and ill-posedness.* Bourgain and Li used large deformation of the particle flow to prove norm inflation for two-dimensional Euler in $H^2$ [@bourgain2015]. Elgindi and Jeong let localized vorticity generate a hyperbolic flow that stretches the vorticity gradient [@elgindi2017]. Elgindi and Masmoudi proved strong ill-posedness in $C^k\cap L^2$ for integers $k\ge1$ [@elgindi2020]. Córdoba and Martínez-Zoroa combined oscillatory approximate solutions with spatially separated examples to prove ill-posedness and loss of regularity for the inviscid surface quasi-geostrophic equation [@cordoba2022]. With Ożański they built two-dimensional Euler solutions in $H^r$, $1<r<2$, that lose regularity at every positive time, using a radial flow to shear an angular oscillation [@cordoba2024b]. Jeong, Martínez-Zoroa and Ożański found three-dimensional solutions with continuously decreasing Sobolev threshold, combining hyperbolic deformation with vortex stretching [@jeong2025].

*Weak solutions.* De Lellis and Székelyhidi constructed nonunique bounded weak solutions and continuous solutions with decreasing energy on the torus [@delellis2009] [@delellis2013]. Isett proved that for every $0<\beta<1/3$ there are $C^\beta$ solutions whose energy is not constant [@isett2018], and Buckmaster, De Lellis, Székelyhidi and Vicol prescribed the energy profile in that range [@buckmaster2019b].

:::

*Waves on flows.* Craik and Criminale found exact finite-amplitude waves on affine background flows, using the cancellation of the wave's quadratic self-interaction [@craik1986]. Fabijonas and Holm proposed iterating such superpositions [@fabijonas2004], and Le Dizès and Leblanc showed that the construction generally satisfies the equations only along one trajectory, so it cannot serve as the background of the next iteration [@ledizes2006]. The leading equations for a rapidly varying phase and the amplitude transverse to it go back to Lifschitz and Hameiri [@lifschitz1991] and to Friedlander and Vishik [@friedlander1991], and Cheverry constructed nonlinear oscillatory approximate solutions and analyzed their phase corrections [@cheverry2006].

The Euler proof uses this linear system, in the form (2.4) below, to choose oscillations whose gradients grow along particle trajectories. Proposition 3.1 corrects each oscillation to an exact smooth Euler solution, which is what the Craik and Criminale waves could not provide. That closes the gap left by Le Dizès and Leblanc: an exact child flow, valid everywhere and not only on one trajectory, is what allows the next stage to use it as a background.

## The amplification mechanism and proof order

::: plain

At each stage I take the current flow, the {{c28.parent}}, add a new packet with all its corrections, and get a new exact solution, the child, which is the parent for the next stage. The gradient at the origin must grow without bound from stage to stage, while the changes to the starting velocity must add up to a finite, smooth limit. The two demands pull against each other, and the resolution is that each packet is tiny at time zero and huge only later.

:::

The construction produces exact smooth odd Euler solutions $U_j$ with pressures $p_j$ on nested time intervals. At stage $j$ I add a localized oscillation and its corrections to the parent $U_{j-1}$ and obtain the child $U_j$, which becomes the parent at stage $j+1$. The initial data are supported in a fixed ball, and times $t_j\uparrow T_\infty<\infty$ are chosen, with $U_j$ defined through $t_j$, so that

$$
|\nabla U_j(t_j,0)|\longrightarrow\infty,\qquad \sum_j\|U_j(0)-U_{j-1}(0)\|_{H^m}<\infty\quad\text{for every fixed }m. \tag{2.1}
$$

By the second half the initial velocities $U_j(0)$ form a Cauchy sequence in every $H^m$, so they converge to a limit that is $C^\infty$ by Sobolev embedding. The summability is required for each $m$ separately, which is weaker than a single bound for all $m$ at once and is all that smoothness needs.

Throughout I also keep a one-sided pressure bound $\nabla^2p_j(t,x)\le K_+I$ with $K_+$ independent of the stage. It is needed to solve the displacement boundary value problems that choose each new oscillation (Section 2.2 below). If $K_+$ were allowed to grow with $j$, the time intervals on which those problems are solvable would shrink, so a stage-independent constant is what keeps the construction going for infinitely many stages.

::: details The Lean stage invariant

Everything Lean knows about stage $n$ is packaged in the structure [[EulerPacketInduction.Stage]]. Its fields are an exact Euler state on $[0,T]$, an activation time, the horizon $T=t+2W$, the support scale, the gradient bound $\|\nabla u\|\le C_Mh$, the Hessian bound $\|\nabla^2p\|\le C_Hh\,h_{\rm old}$, the one-sided pressure constant, and the parent frame. I use it again in [Scales and iteration](#/chapter/scales-and-iteration). The first half of (2.1) is [[EulerPacketInduction.Stage.gradient_lower]], which gives $|\nabla U(t,0)|\ge h/2$ at the activation time of every stage after the first, together with [[Euler.PacketInductionScales.Scales.previousShear_ge_index]] ($h\ge n+1$ at stage $n$) and their consequence [[EulerPacketInduction.Stage.gradient_atTop]]. The second half is [[Euler.PacketInitial.highIncrement_summable]] and [[Euler.PacketInitial.meanIncrement_summable]].

Together the first two facts put the gradient at the origin at stage $n$ at least $h/2\ge(n+1)/2$, which tends to infinity. The summability is split into two statements because the increment has a high-frequency oscillatory part and a slowly varying mean part, bounded by different arguments.

:::

## Flow deformation and wave amplification

::: plain

The {{c28.deformation}} records how the parent flow stretches and rotates a tiny neighbourhood of a fluid particle. A {{c28.packet}} is a set of closely spaced stripes whose orientation is given by the {{c28.normal}}, while the fluid inside it moves along the {{c28.transverse}}, which stays perpendicular to the normal. As the parent flow deforms the stripes, the normal turns and the transverse velocity is stretched. Because the packet's velocity carries a factor of one over the {{c28.frequency}} while differentiation multiplies by the frequency, a fast packet can be tiny in size and still have a gradient of order one.

:::

Fix a stage and write $u=U_{j-1}$, $p=p_{j-1}$. I follow the oscillation in particle coordinates, where its phase stays fixed. The particle starting at $a$ moves by $\partial_tX(t,a)=u(t,X(t,a))$, $X(0,a)=a$, and along it I set

$$
F=\nabla_aX,\qquad M(t,a)=\nabla u(t,X(t,a)),\qquad H(t,a)=\nabla^2p(t,X(t,a)). \tag{2.2}
$$

Everything the packet feels from the parent at leading order is contained in $M$ and $H$ along the trajectory.

Incompressibility gives $\det F=1$. In Lean this is the Liouville computation [[Euler.DeformationVolume.determinant_hasDerivAt]], whose derivative is the trace of $M$ times the determinant. Differentiating the trajectory equation and using $\partial_{tt}X=-\nabla p(t,X)$ gives

$$
F_t=MF,\qquad F_{tt}=-HF. \tag{2.3}
$$

So the pressure Hessian is the acceleration of the deformation.

::: details The two derivatives in (2.3), step by step

For the first, I differentiate $\partial_tX(t,a)=u(t,X(t,a))$ in the label $a$. The chain rule gives $\partial_t\nabla_aX=\nabla u(t,X)\,\nabla_aX$, which is $F_t=MF$. For the second, the Euler equation along a trajectory reads $\partial_{tt}X=(\partial_tu+(u\cdot\nabla)u)(t,X)=-\nabla p(t,X)$, since the particle acceleration is the material derivative of $u$. Differentiating this in $a$ gives $\partial_t^2F=-\nabla^2p(t,X)\,F=-HF$. For the determinant, Jacobi's formula gives $\partial_t\det F=\det F\,\operatorname{tr}(F^{-1}F_t)=\det F\,\operatorname{tr}M$, and $\operatorname{tr}M=\nabla\cdot u=0$, so $\det F$ stays equal to its initial value $1$. The vorticity equation $(\partial_t+u\cdot\nabla)\omega=(\omega\cdot\nabla)u$ is the same stretching seen from the vorticity side.

:::

A packet is a localized oscillation described by a phase and a velocity amplitude. Write $a=\ell y$ with a localization length $\ell>0$, fix a unit vector $m_0$ and a large frequency $k$, and take the phase $km_0\cdot y$. Its physical gradient is $(k/\ell)m$ with $m(t,y)=F(t,\ell y)^{-T}m_0$. The principal velocity coefficient $v(t,y)$ then satisfies

$$
m_t=-M^Tm,\qquad v_t=-Mv+2m\,\frac{m\cdot Mv}{|m|^2},\qquad m\cdot v=0. \tag{2.4}
$$

The first equation is how the stripes turn and crowd: the phase is constant along particles, so its gradient is transported by the inverse transpose of $F$, and when the flow squeezes the stripes together $|m|$ grows. The second equation has two parts. The term $-Mv$ is what a velocity perturbation gets from the parent gradient. The term along $m$ is the leading pressure of the packet: a pressure that oscillates with the phase has its gradient along $m$, and its size is fixed by the requirement that the packet stay divergence-free, which at leading order is $m\cdot v=0$.

::: details Why the transverse condition is preserved

The first equation is the transport of a covector: differentiating $F^TF^{-T}=I$ with (2.3) gives $(F^{-T})_t=-M^TF^{-T}$, and Lean proves the untransposed form $(F^{-1})_t=-F^{-1}M$ in [[Euler.DeformationTime.inverse_strain_hasDerivWithinAt]], and [[Euler.TransversePacketProvider.Data.normal_hasDerivWithinAt]] applies it to the transported normal. The last term of the $v$ equation is there to keep $v$ orthogonal to $m$:

$$
\frac{d}{dt}(m\cdot v)=-M^Tm\cdot v+m\cdot\Bigl(-Mv+2m\frac{m\cdot Mv}{|m|^2}\Bigr)=-2\,m\cdot Mv+2\,m\cdot Mv=0.
$$

Here $-M^Tm\cdot v=-m\cdot Mv$ is the change of $m\cdot v$ caused by the turning of $m$, and $m\cdot(-Mv)=-m\cdot Mv$ is the change caused by the stretching of $v$. The two are equal, which is why the correcting term carries a factor $2$ and not $1$. If I replace the last term by $\lambda m$ with an unknown scalar $\lambda$, the same computation gives $\frac d{dt}(m\cdot v)=-2\,m\cdot Mv+\lambda|m|^2$, and the only choice that keeps $m\cdot v=0$ is $\lambda=2\,m\cdot Mv/|m|^2$, the coefficient in (2.4). The untransposed form comes from differentiating $F^{-1}F=I$: $(F^{-1})_tF+F^{-1}F_t=0$ gives $(F^{-1})_t=-F^{-1}MFF^{-1}=-F^{-1}M$, and transposing gives the covector law.

:::

For an amplitude $\alpha>0$, a compactly supported cutoff $\chi_1(y)\ge0$ and a smooth zero-mean periodic profile $f_\delta$, the leading velocity increment is

$$
w_{\rm lead}(t,X(t,\ell y))=\frac{\ell\alpha}{k}\,\chi_1(y)\,v(t,y)\,f_\delta(km_0\cdot y). \tag{2.5}
$$

Differentiating the phase produces the leading gradient $\alpha\chi_1\,v\otimes m\,f_\delta'$: the factor $\ell/k$ in front cancels the $k/\ell$ from the chain rule. Raising $k$ therefore shrinks the velocity by $k^{-1}$ and leaves this gradient unchanged. [Figure 28.4](#/chapter/how-euler-amplifies/figure-ch28-profile-scaling) shows both effects along one line of labels.

::: details Where the other terms of the gradient go

The physical gradient of (2.5) has three kinds of term. Differentiating $f_\delta(km_0\cdot y)$ in physical space brings down the physical phase gradient $(k/\ell)m$, which multiplied by $\ell\alpha/k$ gives the leading term $\alpha\chi_1\,v\otimes m\,f_\delta'$ of order $\alpha$. Differentiating $\chi_1(y)$ or $v(t,y)$ instead costs a factor $1/\ell$ (from $y=a/\ell$) times a bounded factor from $F^{-1}$, so these terms are of size $\ell\alpha/k\cdot1/\ell=\alpha/k$. They are smaller than the leading term by a factor $1/k$, and they are among the errors that the corrections of the next chapter remove order by order.

:::

All parent flows are odd, $u(t,-x)=-u(t,x)$, so $X(t,0)=0$ and the origin is a fixed central trajectory, on which every stage puts its packet. Along it the parent gradient contains a rank-one shear $hqp^T$ with scalar amplitude $h$ and orthonormal $p,q$. This matrix sends $p$ to $hq$ and kills $p^\perp$. The shear, together with the rest of the parent gradient, turns $m$ and amplifies $v$. At the target time $t_j$ the directions $m/|m|$ and $v/|v|$ become the normal $p$ and transverse direction $q$ of the next frame, and the choice of $\alpha$ makes the new leading rank-one gradient the next parent shear. Proposition 4.1 quantifies both the growth and this transfer ([Amplification and transfer](#/chapter/amplification-and-transfer)).

### A packet in a pure shear

::: plain

The simplest parent is a steady {{c28.shear}}, like layers of fluid sliding past each other. There the equations can be solved almost by hand, and I use the example as a check on every formula of the section.

:::

The simplest parent has $M=hqp^T$ constant. Take $(p,q,n)=(e_1,e_2,e_3)$ and $h=1$. Then $M^Tm=h(q\cdot m)p$, so the $q$ and $n$ components of $m$ are constant and $m_p$ decreases at the rate $h\,m_q$: the phase normal tilts toward $\pm p$ and grows linearly. With $m_0=(0.3,-1,1)/|\cdot|=(0.2075,-0.6917,0.6917)$ and $v_0=m_0\times e_3/|\cdot|=(-0.9578,-0.2873,0)$, integrating (2.4) gives

| $t$ | $\lvert m\rvert$ | $\lvert v\rvert$ | $\lvert m\rvert\lvert v\rvert$ | $m\cdot Mv$ |
|---|---|---|---|---|
| 0 | 1.000 | 1.000 | 1.000 | 0.663 |
| 1 | 1.329 | 0.808 | 1.074 | 0.375 |
| 2 | 1.868 | 0.803 | 1.499 | 0.190 |
| 3 | 2.483 | 0.851 | 2.114 | 0.107 |
| 4 | 3.131 | 0.898 | 2.812 | 0.068 |

and $m\cdot v$ stays below $2\times10^{-11}$ in absolute value, which is the conservation law above. The gradient amplitude $|m||v|$ grows linearly, so a pure shear only gives algebraic growth. The exponential growth used in the proof comes from the older gradient $B$ that the shear sits on, through the coupling $B_{pq}$ and the tilt $B_{nq}$ of Section 4.3. The column $m\cdot Mv$ stays positive, which is the sign that controls the pressure in the next section. [Figure 28.2](#/chapter/how-euler-amplifies/figure-ch28-packet-shear) animates this example.

::: details Checking the table by hand

The normal equation can be solved in closed form here. Since only $m_p$ moves, with $\dot m_p=-h\,m_q$ and $m_q=-0.6917$ constant, I get $m(t)=(0.2075+0.6917\,t,\,-0.6917,\,0.6917)$. At $t=1$ this gives $|m|^2=0.8992^2+2\cdot0.6917^2=1.7655$, so $|m|=1.329$, the table entry, and for large $t$ the length grows with slope $0.6917$. The angle between $m$ and $p$ shrinks from $78.0^\circ$ at $t=0$ to $18.2^\circ$ at $t=4$, which is the tilting of the stripes toward the shear direction. For the last column, $Mv=h\,v_p\,q$, so $m\cdot Mv=h\,m_q v_p$. At $t=0$ this is $(-0.6917)(-0.9578)=0.663$. The velocity leaves the $p,q$ plane: at $t=4$ it is $v=(-0.098,0.385,0.805)$, so $v_p$ is still negative and $m\cdot Mv$ still positive, but both shrink toward zero.

:::

![Left: striped fringes of a wave packet in the p, q plane, sheared and tilting as time runs, inside an elliptic envelope. Right: curves of the lengths of m and v and of their product against time.](assets/ch28-packet-shear.png "A packet carried by the shear M = hqpᵀ with h = 1, from the leading system (2.4) with the initial data of the table. Left: the p, q block of the leading gradient |v||m| cos(k m·x) times the transported envelope, k = 16, at the key frame. Right: |m|, |v| and |m||v| on 0 ≤ t ≤ 5.")

![Animation of the packet in a pure shear.](assets/ch28-packet-shear.gif "Animation of Figure 28.2. The fringes are level sets of the phase. They tilt toward the shear direction while the envelope is dragged along with the flow and the gradient amplitude |m||v| grows.")

### The angle average and the two kinds of correction

::: plain

When the packet's velocity is fed back into the nonlinear term of Euler's equation, products of oscillating functions appear, and such products can have a nonzero average, the way the square of a sine wave averages to one half. The {{c28.angleavg}} splits each correction into a part that oscillates with the phase and a slowly varying mean part, a slow flow the packet creates by interacting with itself.

:::

Products of zero-mean periodic functions need not have zero mean. The quadratic term of Euler's equation applied to (2.5) produces $f_\delta(\theta)f_\delta'(\theta)$ and similar products, and some of them have a nonzero average. So the corrections have an angle-independent part and an oscillatory part. To build both I regard the phase as an independent variable $\theta\in\mathbb T=\mathbb R/2\pi\mathbb Z$ and set

$$
\langle A\rangle_\theta=\frac1{2\pi}\int_0^{2\pi}A(t,y,\theta)\,d\theta. \tag{2.6}
$$

The mean of a lifted coefficient is this average, and its oscillatory part is what has zero average. In Lean the average of a lifted field is [[Euler.CylinderAngleAverage.average]]. The linear mean problem (3.19) and the transverse problem (3.29) determine successive coefficients, including the nonlocal mean pressure. After enough coefficients Lemma 3.3 removes the remaining error, and I evaluate everything at $\theta=km_0\cdot y$, the restriction to the physical phase graph ([A wave packet on a smooth flow](#/chapter/a-wave-packet-on-a-smooth-flow)).

For the Lean profile of the next section with $\delta=1/4$, the product $f_\delta f_\delta'$ is the derivative of $f_\delta^2/2$, a periodic function, so its average is zero. The square $(f_\delta')^2$ is positive, and its average is $8/9$ (computed in the profile fold below). So a term like $v\otimes v\,(f_\delta')^2$ leaves a mean of size comparable to the packet's own gradient squared, and that is the mean correction the next chapter has to solve for.

## Initial smallness and control of pressure

::: plain

Each packet is switched on at an {{c28.activation}} and then grows by an enormous factor before the next target time. I fix its size at the target, where it has to produce the next shear, so its size at time zero, which is what enters the starting velocity, is smaller by roughly that factor. This is why the changes to the initial data can be summable while the gradients blow up. The quiet period before activation, the {{c28.history}}, is handled by a boundary value problem whose displacement starts from zero.

:::

At stage $j$ the activation time is $t_0=t_{j-1}$. It separates the boundary value problem that chooses the wave from the forward evolution toward $t_j$. An auxiliary displacement coefficient $\eta$ produces the velocity coefficient through

$$
v=\eta_t-M\eta
$$

along a parent trajectory. If $t_0>0$ I solve a boundary value problem on $[0,t_0]$, the packet's history, with $\eta(0)=0$ and a prescribed endpoint at $t_0$. The endpoint selects the growing transverse solution after activation, and the zero start controls the initial increment. At $t_0=0$ I prescribe $v$ directly. In Lean the history problem and the selection of its endpoint are [[Euler.PacketActivationHistory.exists_activated_primary]].

I work with $\eta$ rather than $v$ on the history interval because a displacement can be prescribed at both ends of the interval, and a second-order problem in $\eta$ with two boundary conditions is exactly what a variational principle solves.

::: details The history displacement in the paper's form

The paper writes the history displacement as $\eta=FR_\perp\xi$ with a fixed $3\times2$ matrix $R_\perp$ whose columns span $m_0^\perp$. Then $\eta_t=M\eta+FR_\perp\xi_t$ by (2.3), so $v=FR_\perp\xi_t$, and $\xi(0)=0$ is the zero start.

:::

Over the forward interval the transverse solution grows by a large factor, roughly $e^{bx_{\rm prev}}$ for an absolute $b>0$ and a scale $x_{\rm prev}\gg1$ (Section 4.4). Estimate (4.12) bounds $|m||v|$ on the history interval, relative to its value at the target, by a polynomial factor times $e^{-bx_{\rm prev}}$, and the normalization (4.13) gives $\alpha\le P^ce^{-bx_{\rm prev}}$. The polynomial factors come from derivatives and frequencies. The scale choices of Section 5 make the exponential beat every polynomial loss, because $x_{\rm prev}$ is chosen large after those polynomial costs are known.

### The pressure form and why its sign matters

::: plain

The history problem is solved by minimizing an energy of the packet's displacement, and that minimization works only if the pressure Hessian is not too large and positive. Negative values are harmless. The packet's own leading contribution is never positive where its gradient is large, thanks to a sign fixed by the geometry, and the leftover positive part is small enough to sum over all stages into one fixed constant.

:::

The history problem is solved by minimizing, or at least making stationary, the displacement form

$$
\int_0^{t_0}\bigl(|\eta_t|^2-\eta^TH\eta\bigr)\,dt
$$

over displacements with fixed endpoints. Coercivity needs $H$ bounded above: in particle coordinates

$$
H\le K_+I,\qquad\text{that is,}\qquad \eta^TH\eta\le K_+|\eta|^2 .
$$

The form is a kinetic energy minus a potential energy. Ignoring the constraint that keeps $\eta$ transverse, its stationarity equation is $\eta_{tt}=-H\eta$, the same law as $F_{tt}=-HF$ in (2.3). So stationary displacements move like the deformation itself, which is why this form is the natural one for choosing the packet.

With $\eta(0)=0$ the Poincaré inequality $\int_0^{t_0}|\eta|^2\le\frac{t_0^2}2\int_0^{t_0}|\eta_t|^2$ turns this into coercivity as soon as $K_+t_0^2/2<1$, and condition (3.11) is the quantitative version, with the initial gradient bounds added. Large negative eigenvalues of $H$ only help. So each new packet must not add much to the positive part of the pressure Hessian, while it may add anything negative. The leading increment is

$$
\Delta H_{\rm lead}=-2\alpha\chi_1\,(m\cdot Mv)\,\frac{m\otimes m}{|m|^2}\,f_\delta'(\theta). \tag{2.7}
$$

::: details The Poincaré step and the coercivity bound

Since $\eta(0)=0$, I write $\eta(t)=\int_0^t\eta_s\,ds$, and the Cauchy-Schwarz inequality gives $|\eta(t)|^2\le t\int_0^{t}|\eta_s|^2\,ds\le t\int_0^{t_0}|\eta_s|^2\,ds$. Integrating in $t$ over $[0,t_0]$ gives the factor $\int_0^{t_0}t\,dt=t_0^2/2$, which is the constant in the inequality. Then, using $\eta^TH\eta\le K_+|\eta|^2$,

$$
\int_0^{t_0}\bigl(|\eta_t|^2-\eta^TH\eta\bigr)\,dt\ \ge\ \Bigl(1-\frac{K_+t_0^2}{2}\Bigr)\int_0^{t_0}|\eta_t|^2\,dt,
$$

so the form controls the kinetic term with a positive constant whenever $K_+t_0^2/2<1$. The paper's condition (3.11) asks for $\frac{K_+S^2}{2}+B_eS+C_2B_cr^3S\le\frac12$ on the whole interval of length $S$, which adds the lower bounds on the initial parent gradient and leaves a margin of one half. Every history interval lies inside the fixed interval $[0,T_\infty]$, so a bound on $K_+$ that does not depend on the stage is what allows one condition of this form to be met at all stages.

:::

After a short initial part of the amplification interval the geometry gives $m\cdot Mv>0$ (claim (4.9) of Proposition 4.1). The profile is chosen with

$$
f_\delta'(0)=\delta^{-1},\qquad f_\delta'\ge-C .
$$

Where $f_\delta'$ is large and positive, which is where the packet produces its large gradient, (2.7) is negative semidefinite. Where $f_\delta'<0$ it is positive but bounded by $2C\alpha|m\cdot Mv|$, a quantity the scale choices make summable over stages. On the history interval and the short initial part of amplification the full pressure increments satisfy summable bounds as well. The common constant $K_+$ is the sum of all these contributions, and in Lean it is the field `pressure_bound` of [[EulerPacketInduction.Stage]], bounded by a base cost plus the partial sums of [[Euler.PacketInductionScales.pressureIncrement]].

::: details The sign of (2.7)

The matrix $m\otimes m/|m|^2$ is the orthogonal projection onto the direction of $m$, so it is positive semidefinite with norm one. The factors $\alpha$ and $\chi_1$ are nonnegative, and $m\cdot Mv$ is positive by (4.9). So the sign of $\Delta H_{\rm lead}$ is the opposite of the sign of $f_\delta'(\theta)$, and its size is at most $2\alpha\chi_1|m\cdot Mv|\,|f_\delta'|$. In the pure shear example the sign is visible in the last column of the table.

:::

### A profile with a tall spike and a shallow floor

::: plain

The packet's oscillation follows a periodic {{c28.profile}}. Its slope has a tall narrow spike at the centre, which makes the packet's gradient large there, and a shallow floor that is never very negative, which keeps the bad sign of the pressure increment small. The spike height $1/\delta$ grows as $\delta$ shrinks, while the floor stays above a fixed level.

:::

::: details The Lean profile and its checked properties

Lean fixes the profile explicitly:

$$
f_\delta(\theta)=\arctan\frac{\sin\theta}{1+\delta-\cos\theta},\qquad f_\delta'(\theta)=\frac{(1+\delta)\cos\theta-1}{(1+\delta)^2-2(1+\delta)\cos\theta+1},
$$

which is [[Euler.PeriodicProfile.profile]]. It is odd and $2\pi$-periodic with mean zero ([[Euler.PeriodicProfile.profile_odd]], [[Euler.PeriodicProfile.profile_periodic]], [[Euler.PeriodicProfile.profile_mean_zero]]). For $\delta=1/4$ the derivative at zero is $0.25/(1.5625-2.5+1)=0.25/0.0625=4=\delta^{-1}$, which is [[Euler.PeriodicProfile.profile_deriv_zero]], and at $\theta=\pi$ it is $-2.25/5.0625=-0.444$. The lower bound $f_\delta'\ge-1$ for every $\delta>0$ is [[Euler.PeriodicProfile.profile_deriv_lower]]. The formula above is a closed form with these properties and with, for $0<\delta\le1$, the Gevrey bound $|f_\delta^{(n)}|\le100\delta^{-2}(40\delta^{-2})^n(n!)^2$ of [[Euler.PeriodicProfile.profile_gevrey]], which is the estimate (3.4) with explicit constants.

The derivative formula is [[Euler.PeriodicProfile.profile_hasDerivAt]]. Its first step proves $1+\delta-\cos t\ge\delta>0$, using $\cos t\le1$. This fact, named `hd` in the proof, is passed to LeanPDE's checked differentiation tactic:

```lean
-- from Euler.Analysis.Gevrey.PeriodicProfile
have hg : HasDerivAt (fun x ↦ sin x / (1 + δ - cos x))
    ((cos t * (1 + δ - cos t) - sin t * sin t) / (1 + δ - cos t) ^ 2) t := by
  cas using hd
```

The file imports `CAS.ExactTactic`. CAS proves the quotient derivative with its denominator condition. The proof then applies the arctangent chain rule and uses $\sin^2t+\cos^2t=1$ to obtain the displayed formula for $f_\delta'$. The same tactic simplifies that formula at zero in [[Euler.PeriodicProfile.profile_deriv_zero]], using $\delta>0$.

With $r=1/(1+\delta)<1$, the profile is the argument of $1/(1-re^{i\theta})$, so it has the Fourier series $f_\delta(\theta)=\sum_{n\ge1}r^n\sin(n\theta)/n$, and its derivative is $f_\delta'(\theta)=\sum_{n\ge1}r^n\cos(n\theta)$. Only sines appear, so the profile is odd, $2\pi$-periodic and of mean zero. The series also gives the two special values in general, $f_\delta'(0)=r/(1-r)=1/\delta$ and $f_\delta'(\pi)=-r/(1+r)=-1/(2+\delta)$. The minimum is at $\theta=\pi$, so the true floor is $-1/(2+\delta)$, which lies between $-1/2$ and $-1/3$ for $0<\delta\le1$. The Lean lower bound $-1$ is a convenient rounding of it. Parseval gives $\langle(f_\delta')^2\rangle_\theta=\frac12\sum_n r^{2n}=r^2/(2(1-r^2))$, which is $8/9$ for $\delta=1/4$.

:::

![Left: the derivative of the profile on one period for three widths, each a narrow spike of height one over the width at zero over a shallow negative floor. Right: velocity and gradient along a line for three frequencies. The velocity shrinks as the frequency doubles while the gradient keeps its height.](assets/ch28-profile-scaling.png "Left: the derivative f_δ′ of a profile built as in the proof of (3.4), for δ = 1/2, 1/4, 1/8: the spike reaches 1/δ at θ = 0 and the floor stays near −0.2 for every δ. Middle and right, with δ = 1/4: along y = (s, 0, 0), the leading velocity (1/k)χ₁ f_δ(ks) and gradient χ₁ f_δ′(ks) of (2.5) for k = 20, 40, 80.")

The spike height, $4$ at $\delta=1/4$, and a floor bounded below independently of $\delta$ are the two properties the pressure argument uses. The Lean arctangent has both, with its floor at $-0.444$ at $\theta=\pi$.

### Compact support of the initial data

The mean displacement boundary condition forces the initial mean correction to have compact support, and the cutoff localizes the initial oscillatory correction. The mean part solves a nonlocal problem and could in principle spread everywhere, so this boundary condition is what keeps its initial value compactly supported. So all initial data share a compact support, and with (2.1) they converge to some $u_0\in C^\infty_{c,\sigma}(\mathbb R^3)$. If the Euler solution from $u_0$ were smooth past $T_\infty$, stability would compare it with every $U_j$ up to $t_j$ and contradict the growing gradients. This gives $T^*(u_0)\le T_\infty$. In Lean all increments are supported in the closed ball of radius $2$, and the limit is too ([[Euler.PacketInitial.initialLimit_support]]).

## The stages of the proof

::: plain

The {{c28.amplitude}} of each packet is fixed at the target so that its gradient there equals the next shear. The loop only works because the hypotheses checked at the end of each round are the same ones assumed at its start, so the same proposition applies again with new numbers.

:::

Amplification separates the packet's initial size from the shear it later produces. At the central target point the leading gradient is $\alpha\delta^{-1}v\otimes m$, because $\chi_1(0)=1$, the phase vanishes at $y=0$ and $f_\delta'(0)=\delta^{-1}$. I choose $\alpha$ so that

$$
\alpha\delta^{-1}|v||m|=h_{\rm child}
$$

at the target, the size of the next shear (4.13).

Solving the normalization for the amplitude gives $\alpha=\delta h_{\rm child}/(|m||v|)$ at the target. Then the leading gradient at the centre is $h_{\rm child}\,(v/|v|)\otimes(m/|m|)$, a rank-one shear of strength $h_{\rm child}$ with new directions $q_2=v/|v|$ and $p_2=m/|m|$. This is the paper's (4.14). To attach a number, in the pure shear example with $\delta=1/4$ and a target at $t=4$, where $|m||v|=2.812$, the amplitude would be $\alpha=0.0889\,h_{\rm child}$. In the real construction $|m||v|$ at the target is exponentially large, which is how $\alpha$ becomes exponentially small.

## Notation and conventions

::: plain

The next chapters rescale particle labels, measure derivatives in fixed Sobolev norms, and use order-two {{c28.gevrey}} bounds. They also collect every polynomial cost of a packet into powers of a single number.

:::

*Labels and components.* I write $a$ for a physical particle label and $y=a/\ell$ for its normalization, $0<\ell\le1$. For $b_\ell(t,y)=b(t,\ell y)$ I have $\partial_y^Ib_\ell=\ell^{|I|}(\partial_a^Ib)(t,\ell y)$, so normalization never increases supremum derivative bounds. A dot is a time derivative at a fixed label. For an orthonormal frame $(p,q,n)$ I write $B_{ij}=i\cdot Bj$ and $v_i=i\cdot v$ for $i,j\in\{p,q,n\}$. In Section 4 the letter $a$ is reused for the scalar $B_{pq}(t_0)$.

In the frame notation, $B_{pq}=p\cdot Bq$ is the rate at which $B$ turns a vector along $q$ into one along $p$. For the pure shear $M=hqp^T$ the only nonzero entry is $M_{qp}=h$.

::: details Derivative norms, Gevrey bounds and polynomial costs

*Derivative norms.* I use $s=6$, normalized measure on $\mathbb T$, and ordered words $I$ of $n$ coordinate derivatives with $\partial^I$ their composition:

$$
|f|_n=\sum_{|I|=n}\|\partial^If\|_{H^s},\qquad |a|_{n,\infty}=\sum_{|I|=n}\|\partial^Ia\|_{W^{s,\infty}}. \tag{2.8}
$$

Coefficients $a$ need not decay at infinity, hence the second norm. In time, a supremum norm means the sum over words of the suprema. This differs from the supremum of the word sum by at most $d^n$ in dimension $d$, which only enlarges a growth constant: there are $d^n$ ordered words of length $n$, and the sum of their separate suprema is at most $d^n$ times the largest one, which is at most $d^n$ times the supremum of the sum. A factor $d^n$ is absorbed by replacing $R$ with $dR$ in the Gevrey bounds below.

*Gevrey bounds.* An order-two Gevrey bound means $|f|_n\le CR^n(n!)^2$ for all $n$, with $C$, $R$ independent of $n$. The exponent $2$ matters: order one would be real analyticity, which no nonzero compactly supported cutoff has, while order two allows them ([Figure 29.1](#/chapter/a-wave-packet-on-a-smooth-flow/figure-ch29-factorial-bounds) shows the derivatives of $e^{-1/z}$ against both scales). For $\rho R<1$ the weighted norm $\|f\|_\rho=\sum_n\rho^n|f|_n/(n!)^2$ is then at most $C/(1-\rho R)$, a geometric series since each term is at most $\rho^nCR^n=C(\rho R)^n$. Dividing by $(n!)^2$ rather than $n!$ is what matches the order-two growth, so a single number $\|f\|_\rho$ records all derivative bounds at once. In Lean the majorant sequences behind all these bounds are [[Euler.Gevrey.majorant]], with the product rule and the triangular inverse of Section 3.1 proved about them.

*Polynomial costs.* $P\ge2$ is the data bound of a packet, a single number that dominates the coefficient bounds, the inverses of the time lengths, $\ell^{-1}$, $\delta^{-1}$ and so on. $P^c$ denotes a fixed power whose exponent may change from line to line, and $P^c$ in hypotheses carries the fixed exponent $c_0$. $K_h$ is the growth constant of the parent particle map (3.15). Collecting all costs into powers of one number $P$ is what makes the final comparison clean: every loss is some $P^c$, and the exponential gain $e^{-bx_{\rm prev}}$ from the history beats any fixed power once $x_{\rm prev}$ is chosen large in terms of $P$.

:::
