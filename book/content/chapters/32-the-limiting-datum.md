---
number: 32
slug: the-limiting-datum
title: The limiting datum
summary: Section 6 of the Euler paper. The packet data U_j(0) converge in every Sobolev norm to a smooth, compactly supported, odd, divergence-free field u₀. Stability of the H³ energy shows that the solution from u₀ cannot outlive the stage windows, because it would inherit their exploding central gradients. The logarithmic estimate of Beale, Kato and Majda then shows that at the maximal time both the velocity gradient and the time integral of the vorticity diverge. I close with the three exported Lean theorems, read hypothesis by hypothesis.
phases: [euler-limit]
---

::: plain
The stages give infinitely many exact Euler flows, each with a larger gradient at the origin at its own target time, and none of them blows up. Their initial data converge to one smooth, compactly supported field. The flow from that field cannot survive past the limit of the target times, because it would have to stay close to every stage flow and so inherit gradients that grow without bound. Two classical continuation criteria then say how it breaks.
:::

[Scales and iteration](#/chapter/scales-and-iteration) produced a sequence of exact Euler solutions $U_j$, one per stage, whose central gradients $|\nabla U_j(t_j,0)|$ grow without bound. Theorem 1.1 asks for one datum whose solution breaks down, so a sequence of data is not yet the result. Section 6 of [@openai_euler] takes the limit in three steps. First, the data $U_j(0)$ converge in every {{c32.hm}}, so the limit {{c32.uzero}} is smooth. Second, the solution $u$ from $u_0$ cannot persist past the times $t_j$, because by stability it would stay close to $U_j$ and inherit its growing gradient. Third, the classical continuation criteria turn a finite lifespan into a statement about how the solution breaks: $\|\nabla u(t)\|_\infty$ is unbounded as $t\uparrow T^*$, and so is $\int_0^{T^*}\|\operatorname{curl}u\|_\infty\,dt$. The third step uses nothing from the construction. The three exported Lean theorems at the end state the result.

::: details The Lean names

In Lean the limit is [[EulerPacketInduction.initialDatum]], defined as [[EulerPacketInduction.Stage.initialDataLimit]] applied to [[EulerPacketInduction.packets]]. The maximal lifespan is the structure [[EulerPacketInduction.lifespan]].

:::

## Smooth convergence at the initial time

::: plain
Each stage changes the initial datum by a fast oscillation and its slowly varying mean. Derivatives of the oscillation cost powers of its huge frequency, but at time zero the packet is smaller than its target size by a factor exponentially small in the previous target $x$, and for any fixed number of derivatives that factor wins once the stage is late enough. The mean pays no frequency cost and is quadratic in the oscillation. The number of derivatives is fixed first and only then is the stage taken large, so no single stage is small in every norm, but every norm is eventually small.
:::

::: details The increment bounds (6.1) and (6.2)

The first packet changes the base flow by a fixed smooth increment, so only the normal stages $j\ge J$ need estimating. By construction (3.60), the difference $U_j(0)-U_{j-1}(0)$ splits into an oscillatory increment, which carries the phase $k_j\theta$ of the angular profile, and a mean increment, which is its $\theta$-average. The initial increment estimate (3.17) bounds each in $H^m$ by a polynomial in the stage parameters $P_j$, times the amplitude $\alpha_j\le P_j^ce^{-bx_{j-1}}$ for the oscillatory part, times the derivative losses. Substituting the scales (5.3) gives, for the logarithms of the two $H^m$ norms,
$$
-bx_{j-1}+\frac{mx_{j-1}}{j^2}+\frac{mx_{j-1}}{j^{7/2}}+C_m\log P_j, \tag{6.1}
$$
$$
-\frac{2x_{j-1}}{j^2}+\frac{mx_{j-1}}{j^{7/2}}+C_m\log P_j. \tag{6.2}
$$
In (6.1), $-bx_{j-1}$ is the amplitude, $mx_{j-1}/j^2=m\log k_j$ is the price of $m$ derivatives falling on the phase $e^{ik_j\theta}$, and $mx_{j-1}/j^{7/2}=m\log\ell_j^{-1}$ is the price of $m$ derivatives falling on the cutoff at scale $\ell_j$. The mean increment is independent of $\theta$, so it never pays the factor $k_j^m$. What it pays instead is its size: it is quadratic in the oscillation, which gives the $-2x_{j-1}/j^2=\log k_j^{-2}$ in (6.2).

Both bounds are a race between a gain proportional to $x_{j-1}$ and losses proportional to $m\,x_{j-1}$ divided by a power of $j$. Dividing (6.1) by $x_{j-1}$ leaves the coefficient $-b+m/j^2+m/j^{7/2}$, plus $C_m\log P_j/x_{j-1}$, which tends to zero. For fixed $m$ the two loss terms tend to zero as $j$ grows, so the coefficient tends to $-b<0$. In (6.2) the gain coefficient is only $-2/j^2$, which itself tends to zero, so I multiply the whole coefficient by $j^2$ to compare like with like, and get $-2+m/j^{3/2}$, which tends to $-2$.

Since $\log P_j=o(\log k_j)=o(x_{j-1}/j^2)$, both bounds have a clear sign once $j$ is large enough for the given $m$. For $j\ge j_m$, (6.1) is at most $-bx_{j-1}/2$ and (6.2) is at most $-x_{j-1}/j^2$. Because $x_j=j^2x_{j-1}$ grows faster than geometrically, both exponentials are summable in $j$.

:::

![Left: exponent coefficient of x_(j-1) against the stage j from 1 to 10 to the 4, log scale. Three solid curves for the oscillatory bound with m = 3, 10 and 100 fall from large positive values and cross zero near j = 3.7, 6.5 and 20, flattening at minus one quarter. Three dashed curves in the same colours for the mean bound times j squared cross zero near j = 1.3, 2.9 and 13.6 and flatten at minus 2. A legend in the upper right names the colours by m. Right: log-log plot of the first decaying stage j_m against the Sobolev order m from 3 to 10 to the 8. The oscillatory line grows like 2 square root of m and the mean line like (m/2) to the 2/3, crossing near m = 1000.](assets/ch32-increments.png "Left: the coefficient of x_{j−1} in (6.1), −1/4 + m/j² + m/j^{7/2} with b = 1/4 (solid), and j² times the coefficient in (6.2), −2 + m/j^{3/2} (dashed), for m = 3, 10 and 100, with the lower-order term C_m log P_j dropped. Every curve crosses zero at a finite stage and settles at its limit. Right: the first stage j_m where each coefficient is negative. For J = 10⁹ the oscillatory coefficient is negative at the first normal stage for every m below J²/4 = 2.5·10¹⁷, and the mean coefficient for every m below 2J^{3/2} ≈ 6.3·10¹³.")

Past its zero crossing in Figure 32.1, each increment is exponentially small in $x_{j-1}$.

**Example.** Drop the $C_m\log P_j$ term and take $b=1/4$. Keeping only the dominant loss, $-\tfrac14+m/j^2=0$ gives $j=2\sqrt m$, and $-2+m/j^{3/2}=0$ gives $j=(m/2)^{2/3}$ exactly. The oscillatory threshold grows like $2\sqrt m$ and the mean one like $(m/2)^{2/3}$, which is why the two lines of Figure 32.1 cross. With the sample constants of the previous chapter, $J=10^9$ and $x_{J-1}=x_0=10^{52}$, the thresholds are far below $J$. At the first normal stage the $H^3$ norm of the oscillatory increment is at most about $\exp(-2.5\cdot10^{51})$, and that of the mean increment is at most about $\exp(-2\cdot10^{34})$, since $2x_{J-1}/J^2=2\cdot10^{34}$ and the correction $3x_{J-1}/J^{7/2}=3\cdot10^{20.5}$ is invisible beside it.

Summability in every $H^m$ makes $U_j(0)$ Cauchy in every $H^m$. The supports stay in a fixed ball: the oscillatory increments live in the ball of radius $\ell_j/2$ around the packet center, and the mean increments in $|a|\le2$ by Claim 3 of Proposition 3.1. So the limit
$$
u_0=\lim_{j\to\infty}U_j(0) \tag{6.3}
$$
exists in every $H^m$, hence in $C^\infty$ by Sobolev embedding. It is compactly supported, odd because every $U_j(0)$ is odd, and divergence free because each increment is a curl.

::: details The Lean declarations

In Lean the two summability statements are [[Euler.PacketInitial.highIncrement_summable]] and [[Euler.PacketInitial.meanIncrement_summable]]. Each is stated for the quantity `derivativeSum s`, the sum over orders up to $s$ of the $L^2$ norms of the derivatives, and each is proved by comparison with an explicit majorant in the scales of (5.3). The limit of the increments is [[Euler.PacketInitial.initialLimit]], a smooth $L^2$ field built by summing them. [[Euler.PacketInitial.initialLimit_Hm]] says the partial sums converge to it for every $s$, and [[Euler.PacketInitial.initialLimit_support]] puts its support in the closed ball of radius $2$. Adding the base velocity gives [[Euler.PacketInitial.fullInitialLimit]], and the packet-level restatement is [[EulerPacketInduction.tendsto_derivativeSum_sub_initialDatum]]:

$$
\Big\|\,U_n(0)-u_0\,\Big\|_{H^s}\longrightarrow0\qquad\text{for every }s,
$$
where $U_n(0)$ is `(packets n).state.evolution.velocity (0,·)`. The structural properties follow: [[EulerPacketInduction.initialDatum_divergence]] and [[EulerPacketInduction.initialDatum_solenoidal]] (divergence free pointwise and as an $L^2$ field), [[EulerPacketInduction.initialDatum_support]] and [[EulerPacketInduction.initialDatum_compact]] (compact support), and [[EulerPacketInduction.initialDatum_nonzero]]. The comparator statement asks for the last one; a zero datum has the zero solution, which exists forever.

Whenever I write $H^s$ in this chapter I mean `derivativeSum s`. It is equivalent to the Fourier definition of the Sobolev norm up to constants depending on $s$, and the Lean proofs never pass through the Fourier side.

:::

## Non-persistence past the accumulation time

::: plain
Suppose the flow from the limit datum lived past the limit time. An energy estimate for its difference with a stage flow keeps the difference small if it starts small, and late stages start arbitrarily close, so they stay close in a norm that controls the gradient. But the stage gradients at the origin grow without bound while the limit flow's gradient stays bounded, and this contradiction caps the lifespan.
:::

The stage times increase and stay below the base horizon, so they have a limit
$$
T_\infty=\lim_{j\to\infty}t_j,\qquad 0<t_J\le T_\infty\le S_{\rm base}. \tag{6.4}
$$
With the sample constants, $S_{\rm base}\approx10^{-25877.2}$ and $t_J=S_{\rm base}/6$, and each later $t_j$ moves by less than $10^{-2\cdot10^6}$ of the current window, so {{c32.tinf}} agrees with $t_J\approx10^{-25878}$ to millions of digits.

::: details The stability estimate

By the local theory of [@kato1972], $u_0$ has a unique smooth solution $u$ on a maximal interval $[0,T^*(u_0))$. Suppose $T^*(u_0)>T_\infty$. Then $u$ is smooth on $[0,T_\infty]$, and $B_u=\sup_{[0,T_\infty]}\|u\|_{H^4}$ is finite. Put $w=U_j-u$. Subtracting the two equations,
$$
\partial_tw+(U_j\cdot\nabla)w+(w\cdot\nabla)u+\nabla(p_j-p)=0,\qquad\operatorname{div}w=0 .
$$
Take $y(t)=\|w(t)\|_{H^3}$, following the paper. Apply $\partial^\alpha$ for $|\alpha|\le3$ and pair with $\partial^\alpha w$. The pressure drops out because $w$ is divergence free. The top-order transport term $(U_j\cdot\nabla)\partial^\alpha w$ also integrates to zero, since $U_j$ is divergence free. What remains are commutators, which the {{c32.kp}} and Sobolev product estimates bound in two groups: the terms that contain $u$ by $C\|u\|_{H^4}\|w\|_{H^3}^2$, and the terms built from $w$ alone by $C\|w\|_{H^3}^3$. Dividing $\frac{d}{dt}\tfrac12y^2$ by $y$ gives the Riccati-type inequality
$$
y'\le C_uy+Cy^2,\qquad C_u\text{ depending on }B_u . \tag{6.5}
$$
The quadratic term could blow up in finite time if $y$ were large, so the argument only uses (6.5) while $y\le1$, where $y^2\le y$. While $y\le1$, (6.5) gives $y'\le(C_u+C)y$, so $y(t)\le y(0)e^{(C_u+C)T_\infty}$. Since $y(0)=\|U_j(0)-u_0\|_{H^3}\to0$ by (6.3), for large $j$ the right side stays below $1/2$ on the whole interval. So $y$ never reaches $1$, there is no first time at which the assumption $y\le1$ fails, and the bootstrap closes:
$$
\sup_{0\le t\le t_j}\|U_j(t)-u(t)\|_{H^3}\longrightarrow0\qquad(j\to\infty).
$$
The constant $C_u$ depends on $u$ but not on $j$. That independence is what lets one estimate serve all the stages at once.

:::

The contradiction comes from the center of the packet. Proposition 4.1 and the invariant of §5.4 give
$$
\|\nabla U_j(t_j,0)\|\ \ge\ h_j-C_Mh_{j-1}-k_j^{-1/4}\ \longrightarrow\ \infty .
$$
At time $t_j$ the leading increment of stage $j$ contributes a gradient of operator norm $h_j$, the earlier stages contribute at most a constant times $h_{j-1}$, and the error of the packet approximation is at most $k_j^{-1/4}$.

But $H^3\hookrightarrow C^1$ in three dimensions, so $\nabla U_j(t_j,0)-\nabla u(t_j,0)\to0$, while $|\nabla u(t_j,0)|\le\sup_{[0,T_\infty]}\|\nabla u\|_\infty<\infty$. The two cannot both hold. Hence $T^*(u_0)\le T_\infty$. Local existence gives positivity, and together
$$
0<T^*(u_0)\le T_\infty\le S_{\rm base}. \tag{6.6}
$$
The embedding needs $3>1+3/2$, which is why the stability estimate is run in $H^3$ and not in $H^2$. The paper also points out that (6.6) is only an upper bound. The maximal lifespan may end strictly before $T_\infty$, and the argument does not locate the singularity. It only shows there must be one by time $T_\infty$.

**Example.** At stage $J$ the lower bound is about $h_J=e^{10^7}\approx10^{4.34\cdot10^6}$. For $u$ to stay close in $C^1$, it would need $\|\nabla u\|_\infty$ of that size somewhere in $[0,T_\infty]$, and the next stage asks for $h_{J+1}=\exp(10^{7}\cdot J^2/(1+1/J)^5)\approx\exp(10^{25})$. No fixed $B_u$ survives more than finitely many stages. Both values come from $\log h_j=x_{j-1}/j^5$: at $j=J$ it is $10^{52}/10^{45}=10^7$, and at $j=J+1$ it is $x_J/(J+1)^5=10^{70}/(10^9+1)^5\approx10^{25}$.

### The Lean version

::: plain
Lean never forms the limit time. It shows that the limit datum has no smooth evolution on any of the nested stage windows, proves local existence separately, and builds the maximal lifespan as the supremum of the existence times.
:::

Lean uses the parent horizons $T_n$ of the packets, which are nested by [[EulerPacketInduction.packets_horizon_antitone]], with the stage time of packet $n$ inside $[0,T_n]$. The solution concept is [[EulerOrdinarySobolev.HasEulerEvolution]]: `HasEulerEvolution A T` says that $T>0$ and some smooth $H^\infty$ evolution on $[0,T]$ starts from the datum $A$. The conclusion "no evolution on $[0,T_n]$" is already a statement about a single real number, and since the $T_n$ decrease, it is enough to know it for one $n$ to get a finite lifespan.

::: details The stability step in Lean

The stability step is [[EulerOrdinarySobolev.Evolution.no_gradient_escape_of_initial_tendsto_varying]]. Given an evolution $U$ on $[0,T]$ and evolutions $V_n$ on shorter intervals $[0,T_n]\subseteq[0,T]$ whose initial $H^3$ distances to $U$ tend to zero, it says that the central gradients $\|\nabla V_n(\tau_n,0)\|$ cannot tend to infinity, for any choice of times $\tau_n\in[0,T_n]$. This is (6.5) with the bootstrap, stated so that the horizons may vary with $n$. [[EulerPacketInduction.initialDatum_no_packet_horizon]] applies it with $V_n$ the packet evolutions from stage $N$ on, $\tau_n$ the stage times, and the initial distances from [[EulerPacketInduction.tendsto_derivativeSum_sub_initialDatum]] at $s=3$. The central gradients at the stage times are the activation gradients, which tend to infinity by [[EulerPacketInduction.packets_gradient_atTop]]. So for every $N$,
$$
\neg\ \texttt{HasEulerEvolution initialDatum}\ T_N .
$$
The base horizon version is [[EulerPacketInduction.initialDatum_no_base]], proved the same way through [[EulerPacketInduction.Stage.initialDataLimit_no_euler]], with $S_{\rm base}$ = [[Euler.PacketBaseGuardScales.baseHorizon]]. Local existence is [[EulerPacketInduction.initialDatum_local]], through [[EulerPacketInduction.Stage.exists_local_evolution]].

:::

::: details The lifespan structure

These two facts produce the lifespan. [[EulerOrdinarySobolev.FiniteLifespan]] is a structure with four fields: a real `duration`, its positivity `duration_pos`, `shorter` (an evolution exists on $[0,S]$ for every $0<S<$ `duration`), and `maximal` (none exists on $[0,S]$ for $S>$ `duration`). [[EulerOrdinarySobolev.exists_finite_lifespan]] builds one as the supremum of the existence times, whenever there is local existence and failure at some horizon $B$, and bounds the duration by $B$. Applied with $B=S_{\rm base}$ it gives [[EulerPacketInduction.initialDatum_finite_lifespan]], and [[EulerPacketInduction.lifespan]] is the chosen witness. Then [[EulerPacketInduction.lifespan_le_base]] is the right half of (6.6), [[EulerPacketInduction.lifespan_le_packet_horizon]] bounds the lifespan by every $T_n$, and [[EulerPacketInduction.lifespan_le_one]] records the crude bound $T^*\le1$ that the public statement quotes.

Whether an evolution exists on the closed interval $[0,T^*]$ is left open by `FiniteLifespan`, and it is the continuation criteria below that rule it out.

:::

## Continuation criteria

Now let $T=T^*(u_0)$ be finite. Two classical facts describe how $u$ fails at $T$.

### The gradient is unbounded

::: plain
If the velocity gradient stayed bounded up to the end time, the energy estimate would keep the Sobolev norm bounded, and local existence could restart the solution from a time just before the end and carry it past. The restart works because the local existence time depends only on the size of the data, so a uniform bound on the data gives a uniform step forward.
:::

::: details Proof of the gradient criterion

Suppose $B=\sup_{[0,T)}\|\nabla u(t)\|_\infty<\infty$. The $H^3$ energy estimate for a single solution reads $\frac{d}{dt}\|u\|_{H^3}\le C_3\|\nabla u\|_\infty\|u\|_{H^3}$, so
$$
\|u(t)\|_{H^3}\le\|u_0\|_{H^3}e^{C_3BT}=:M_3\qquad(0\le t<T).
$$

Local existence gives a time $\delta_0(M_3)>0$ on which every datum of $H^3$ norm at most $M_3$ has a solution. Take $\delta=\min\{\delta_0/2,\,1/(2C_3C_{\rm emb}M_3)\}$, where $C_{\rm emb}$ is the embedding constant of $H^3\hookrightarrow C^1$. Restart from $u(s)$ with $s>T-\delta/2$. The new solution lives past $T+\delta/2$ and agrees with $u$ on the overlap by uniqueness, so $u$ extends beyond $T$. That contradicts maximality.

The second term in the minimum is there to keep the restarted solution $v_s$ smooth, not only in $H^3$, on the whole step. On $[s,s+\delta]$ the same energy estimate with $\|\nabla v_s\|_\infty\le C_{\rm emb}\|v_s\|_{H^3}$ gives $\|v_s(t)\|_{H^3}\le M_3/(1-C_3C_{\rm emb}M_3(t-s))$, and the choice of $\delta$ makes the denominator at least $1/2$, so $\|v_s\|_{H^3}\le2M_3$. Then the energy estimate at every order $m\ge3$ bounds $\|v_s(t)\|_{H^m}$ by $\|u_0\|_{H^m}e^{C_mBT+2C_mC_{\rm emb}M_3\delta}$, which is finite for each $m$ on a step length $\delta$ that depends neither on $m$ nor on $s$. Finally, $u$ is smooth on every compact subinterval of $[0,T)$, so a finite $\limsup$ of $\|\nabla u(t)\|_\infty$ at $T$ would already make $B$ finite. That is why the conclusion can be stated with $\limsup$ and not only with $\sup$. Hence

:::

$$
\limsup_{t\uparrow T}\|\nabla u(t)\|_\infty=\infty .
$$
Only the {{c32.limsup}} is claimed. The gradient could, in principle, dip back down along a sequence of times before the endpoint, and the proof says nothing about how fast $\|\nabla u(t)\|_\infty$ grows as $t\uparrow T$.

::: details The Lean declarations

In Lean the three forms of this statement are [[EulerOrdinarySobolev.FiniteLifespan.gradient_unbounded]], [[EulerOrdinarySobolev.FiniteLifespan.gradient_unbounded_near_endpoint]] and [[EulerOrdinarySobolev.FiniteLifespan.maximalGradientNorm_limsup]]. The last is the $\limsup$ in $\mathbb R_{\ge0}^\infty$ along $t\uparrow T^*$.

:::

### The vorticity integral diverges

::: plain
The criterion of Beale, Kato and Majda sharpens this. The velocity gradient is controlled by the maximum of the vorticity times only a logarithm of a higher norm, so a finite time integral of the vorticity maximum would keep everything bounded. A vorticity that blows up slowly enough to be integrable in time therefore cannot end a smooth solution.
:::

The {{c32.bkm}} [@beale1984] strengthens this to a statement about the vorticity $\omega=\operatorname{curl}u$. Its engine is a logarithmic estimate for the velocity gradient of a divergence-free field:
$$
\|\nabla u\|_\infty\le C\Big[1+\|u\|_{L^2}+\|\omega\|_\infty\log\big(e+\|u\|_{H^3}\big)\Big]. \tag{6.7}
$$
The full gradient $\nabla u$ contains the strain as well as the rotation, and the strain is a singular integral of the vorticity, which is not bounded on $L^\infty$. The failure is only logarithmic, and the higher norm inside the logarithm pays for it. The constant $e$ inside the logarithm keeps the logarithm at least $1$, so the right side never degenerates when $\|u\|_{H^3}$ is small.

::: details Proof of the logarithmic estimate (6.7)

The proof goes through the Biot-Savart law $\nabla u=\nabla K*\omega$, whose kernel is homogeneous of degree $-3$ with mean zero on spheres. Split it into three regions. On $|z|<d$, write the integral against $\omega(x-z)-\omega(x)$ using the mean-zero property, and bound it by $d^\lambda\|\omega\|_{C^\lambda}\lesssim d^\lambda\|u\|_{H^3}$ for some Hölder exponent $\lambda\in(0,1/2)$. On $d<|z|<2$, the kernel has size $|z|^{-3}$, and its integral against $\|\omega\|_\infty$ is at most $C\|\omega\|_\infty\log(2/d)$. On $|z|>2$, integrate by parts once more and use $\|u\|_{L^2}$. Choosing $d=c\,(e+\|u\|_{H^3})^{-1/\lambda}$ makes the first term bounded and turns $\log(2/d)$ into a constant times $\log(e+\|u\|_{H^3})$.

On the far region the paper writes $\omega=\operatorname{curl}u$ and moves the derivative onto the cut-off kernel, which is then in $L^2$, so Cauchy-Schwarz gives the $\|u\|_{L^2}$ term.

:::

::: details From (6.7) to the divergence of the integral

Put $Z(t)=\log(e+\|u(t)\|_{H^3})$. The energy estimate $\frac{d}{dt}\|u\|_{H^3}\le C_3\|\nabla u\|_\infty\|u\|_{H^3}$ and (6.7), with $\|u(t)\|_{L^2}=\|u_0\|_{L^2}$ by energy conservation, give
$$
Z'\le C\big(1+\|u_0\|_{L^2}\big)+C\|\omega\|_\infty Z .
$$
The intermediate step is the chain rule: $Z'=\frac{d}{dt}\|u\|_{H^3}/(e+\|u\|_{H^3})\le C_3\|\nabla u\|_\infty$, since $\|u\|_{H^3}/(e+\|u\|_{H^3})\le1$. Taking the logarithm is what makes the estimate close. In terms of $\|u\|_{H^3}$ itself, (6.7) would give a growth rate of $\|\omega\|_\infty\log\|u\|_{H^3}$ times $\|u\|_{H^3}$, which is superlinear. In terms of $Z$ it is linear, and a linear inequality can be integrated by {{c32.gronwall}}.

Gronwall's inequality bounds $Z$ on $[0,T)$ by $\big(Z(0)+C(1+\|u_0\|_{L^2})T\big)\exp\big(C\int_0^T\|\omega\|_\infty\big)$. If the vorticity integral were finite, $Z$ would be bounded, then $\|u\|_{H^3}$ would be bounded, then $\|\nabla u\|_\infty$ would be bounded by (6.7), and the previous subsection would extend the solution. Therefore

:::

$$
\int_0^{T^*(u_0)}\|\omega(t)\|_\infty\,dt=\infty .
$$
This implies the gradient criterion, since $\|\omega\|_\infty\le C\|\nabla u\|_\infty$ and a bounded gradient would make the integral finite. It says more, though: $\|\omega(t)\|_\infty$ cannot stay below $C(T-t)^{-\gamma}$ with $\gamma<1$, because that bound is integrable. If the vorticity grows like a power of $T-t$, the power is at least $1$.

![Left: the vorticity integral Omega(t) against s = minus log10 of 1 minus t, from 0 to 12. The solid vermilion line for the profile (1 - t) to the minus 1 rises linearly to about 27.6. The dashed blue line for (1 - t) to the minus 4/5 flattens below a dotted line labelled limit 5. Right: the Gronwall bound for Z on a log axis from 1 to 10 to the 13, with the same two line styles and a legend. The vermilion line rises linearly to about 10 to the 12 at s = 12. The blue curve levels off near 222 at s = 12, below its limit of about 226.5 at t = 1.](assets/ch32-bkm.png "Two model vorticity profiles on [0,1), plotted against s = −log₁₀(1−t). Left: ∫₀ᵗ‖ω‖∞ diverges like s·ln 10 for ‖ω‖∞ = (1−t)⁻¹ and stays below 5 for (1−t)^(−4/5). Right: the solution of Z′ = 1 + ‖ω‖∞Z with Z(0) = 1, the equality case of the Gronwall bound. With the divergent profile Z reaches 1.5·10¹² at t = 1 − 10⁻¹². With the integrable one Z stays below 227, so ‖u‖_{H³} stays below e²²⁷ and the solution would continue.")

![Animation of the two Gronwall curves being traced as t approaches 1.](assets/ch32-bkm.gif "Animation of Figure 32.2. Sixty frames sweep s = −log₁₀(1−t) from 0 to 12. The integrable profile levels off early, while the divergent one keeps climbing one decade of Z per decade of s.")

The horizontal axis of Figure 32.2 counts decades to the endpoint: $s=6$ means $t=1-10^{-6}$. A straight rising line in the left panel is a divergent integral, since $\int_0^t(1-\tau)^{-1}d\tau=s\ln10$, and the right panel shows that the bound on $Z$ then grows without limit.

**Example.** Figure 32.2 solves the equality case $Z'=1+\|\omega\|_\infty Z$, $Z(0)=1$, with the constant $C=1$ and $T=1$. For $\|\omega\|_\infty=(1-t)^{-1}$ the solution is $Z=(1+t-t^2/2)/(1-t)$, which is $1.5\cdot10^{12}$ at $t=1-10^{-12}$ and has no limit. For $\|\omega\|_\infty=(1-t)^{-4/5}$ I have $\Omega(t)=\int_0^t\|\omega\|_\infty=5\big(1-(1-t)^{1/5}\big)\le5$, and $Z(1)=e^{5}\big(1+\int_0^1e^{-\Omega}\big)\approx148.4\times1.526\approx226.5$.

::: details The Lean declarations

In Lean the estimate (6.7) is [[EulerOrdinarySobolev.logarithmic_gradient_bound]], for a divergence-free smooth $L^2$ field $A$ whose curl is bounded by $W$:
$$
\|\nabla A(x)\|\le K\big(1+\|A\|_{L^2}+W\log(e+\|A\|_{H^3})\big),
$$
with the explicit constant $K$ = [[EulerOrdinarySobolev.logarithmicGradientConstant]]. [[EulerOrdinarySobolev.logarithmic_gradient_bound_solenoidal]] is the same bound for solenoidal $L^2$ fields, and [[EulerOrdinarySobolev.FiniteLifespan.vorticity_lintegral_eq_top]] is the divergence of the vorticity integral, as a lower Lebesgue integral in $\mathbb R_{\ge0}^\infty$ over $[0,T^*)$.

The lower Lebesgue integral is defined for every nonnegative measurable function without an integrability hypothesis, and its value can be $\infty$, so "the integral diverges" becomes the equation "the integral equals `⊤`" instead of a statement that some Bochner integral fails to exist.

:::

## The exported statements

::: plain
The final theorems are stated with definitions from a separate comparator file, adapted from the formal-conjectures statement of the Navier–Stokes problem with viscosity and force set to zero, so a reader can check what is claimed without reading the construction. Everything else in the project is the proof.
:::

::: details What the wrappers fill in

The statements are phrased in the comparator definitions of `Euler.Comparator.Definitions`. Their proofs are thin wrappers. They fill in [[EulerPacketInduction.initialDatum]] for $u_0$, the duration of [[EulerPacketInduction.lifespan]] for $T^*$, and [[Euler.ComparatorBridge.maximalVelocityExtension]] and [[Euler.ComparatorBridge.maximalPressureExtension]] for $v$ and $p$. These are the maximal velocity and pressure on $[0,T^*)$, extended by zero to all of $\mathbb R$.

The comparator statements take $v:\mathbb R^3\to\mathbb R\to\mathbb R^3$, a function defined at every real time, while the maximal solution only exists on $[0,T^*)$. Every conjunct that mentions $v$ restricts to times in $[0,T^*)$ or its subintervals, so the values outside play no role in the equation.

:::

### Breakdown

::: plain
This is the Euler analogue of the negative half of the Clay problem: a smooth, divergence-free, rapidly decaying initial velocity for which no global smooth solution with bounded energy exists. It rules out every candidate solution, not only the one the construction produces, so the proof has to show that any such global solution would agree with the maximal one, whose vorticity integral diverges.
:::

```lean
-- from Euler.Comparator.Solution
/-- Smooth, divergence-free initial data with rapidly decaying derivatives for
which unforced Euler has no global smooth solution with finite, uniformly bounded
energy. The stronger result `exists_compact_smooth_euler_singularity` also gives
a positive maximal lifespan and describes the blowup. -/
theorem euler_breakdown_R3 :
    ∃ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ ∧
      ¬ (∃ v p, EulerExistenceAndSmoothnessR3 u₀ v p) := by
...
```

::: details The hypothesis on the datum

The hypothesis of [[Euler.euler_breakdown_R3]] on the datum is [[Euler.InitialVelocityConditionDecay]]. This extends [[Euler.InitialVelocityCondition]] (divergence free and `ContDiff ℝ ∞`) by Schwartz-type decay: for every order $m$ and power $K$ there is $C$ with $\|D^mu_0(x)\|\le C/(1+\|x\|)^K$. For this datum decay is free, because it has compact support. That conversion is [[Euler.initialVelocityConditionDecay_of_compact]], fed with smoothness, [[EulerPacketInduction.initialDatum_compact]] and [[EulerPacketInduction.initialDatum_divergence]].

The decay condition is the one in the Clay problem statement. It guards against a cheap counterexample: a datum that grows at infinity can fail to have a finite-energy solution for reasons unrelated to any singularity.

:::

The conclusion rules out every pair $(v,p)$ satisfying [[Euler.EulerExistenceAndSmoothnessR3]]. Such a pair would have to satisfy the four clauses of [[Euler.EulerExistenceAndSmoothness]]: the Euler equation for all $t\ge0$ with one-sided time derivatives on $[0,\infty)$, zero divergence, $v(\cdot,0)=u_0$, and joint smoothness of $v$ and $p$ on $\mathbb R^3\times[0,\infty)$. It would also need $v(\cdot,t)\in L^2$ for every $t\ge0$ and a uniform bound on the energy $\int|v(x,t)|^2dx$. The theorem does not assume uniqueness, and it does not assume that the global solution is related to the construction. The proof has to identify any candidate with the maximal solution.

::: details How any candidate is matched with the maximal solution

The comparator class and the class of `HasEulerEvolution` are linked by the private lemma behind this theorem, in two moves. First, [[Euler.ComparatorBridge.compactCurlLocalUpgrade]] shows that a comparator solution with compactly supported vorticity at some time $a\ge0$ is, near $a$, an ordinary evolution, and [[Euler.ComparatorBridge.maximalVelocity_eq_of_compactCurlLocalUpgrade]] uses this to match the candidate with the maximal velocity on $[0,T^*)$. The vorticity of the maximal solution stays compactly supported because it is transported. [[EulerPacketInduction.packets_vorticity_support]] puts the vorticity of every packet solution in the closed ball of radius $2$ plus a particle displacement cap, and [[EulerPacketInduction.canonicalVorticityBall]] names the resulting ball. Second, [[Euler.ComparatorBridge.finiteLifespan_contradiction_of_compact_vorticity]] takes the global candidate, which is smooth on the compact set $K\times[0,T^*]$ and therefore has bounded vorticity there. Bounded vorticity over a finite interval has a finite integral, and that contradicts [[EulerOrdinarySobolev.FiniteLifespan.vorticity_lintegral_eq_top]].

The argument goes through compact vorticity because the two solution classes measure different things. A comparator solution is jointly smooth in space and time with bounded energy, but nothing in its definition says its spatial derivatives are square integrable, which the ordinary evolutions require. Compact support of the vorticity is what recovers that. The module `Euler.Comparator.Recovery.LocalEvolution` keeps the vorticity in one compact set for a positive time, recovers every spatial $L^2$ derivative of the velocity from its divergence and its compactly supported curl, and gets the time regularity of an ordinary evolution from the Euler equation tested against compactly supported solenoidal fields.

:::

### The singularity

::: plain
This is the full Theorem 1.1, with no hypotheses. It produces the datum, the lifespan and the solution, and states twelve facts about them in three groups: facts about the datum, facts that pin the lifespan down as the maximal time, and facts that describe the behavior before and at that time.
:::

```lean
-- from Euler.Comparator.Solution
/-- Nonzero, compactly supported smooth initial data with a maximal Sobolev
lifespan `0 < Tstar ≤ 1` and uniformly bounded energy before `Tstar`.

For every positive `T`, a solution in the stated Sobolev class exists on `[0,T]`
exactly when `T < Tstar`. The displayed solution's C¹ norm is uniformly bounded
on shorter intervals, and its vorticity time integral is finite there. At `Tstar`,
the C¹ norm has infinite limsup from below, and the vorticity integral over
`[0,Tstar)` diverges.
The conclusion also excludes every global solution in
`EulerExistenceAndSmoothnessR3`. -/
theorem exists_compact_smooth_euler_singularity :
    ∃ (u₀ : ℝ³ → ℝ³) (Tstar : ℝ) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      InitialVelocityConditionDecay u₀ ∧ HasCompactSupport u₀ ∧ u₀ ≠ 0 ∧
      0 < Tstar ∧ Tstar ≤ 1 ∧
      EulerSobolevExistenceAndSmoothnessR3On (Ico 0 Tstar) u₀ v p ∧
      (∃ E : ℝ, ∀ t ∈ Ico (0 : ℝ) Tstar, (∫ x : ℝ³, ‖v x t‖ ^ 2) < E) ∧
      (∀ T : ℝ, 0 < T →
        ((∃ w q, EulerSobolevExistenceAndSmoothnessR3On (Icc 0 T) u₀ w q) ↔ T < Tstar)) ∧
      (∀ T ∈ Ioo 0 Tstar,
        (⨆ t ∈ Icc (0 : ℝ) T, velocityC1Norm (v · t)) < ⊤ ∧
        (∫⁻ t in Ico (0 : ℝ) T, vorticityNorm (v · t)) < ⊤) ∧
      Filter.limsup (fun t : ℝ ↦ velocityC1Norm (v · t)) (𝓝[<] Tstar) = ⊤ ∧
      (∫⁻ t in Ico (0 : ℝ) Tstar, vorticityNorm (v · t)) = ⊤ ∧
      ¬ (∃ w q, EulerExistenceAndSmoothnessR3 u₀ w q) := by
...
```

Everything in [[Euler.exists_compact_smooth_euler_singularity]] is in the conclusion, and I read its twelve conjuncts in order.

::: details The twelve conjuncts, one by one

1. `InitialVelocityConditionDecay u₀`: as above, through [[Euler.initialVelocityConditionDecay_of_compact]].
2. `HasCompactSupport u₀`: [[EulerPacketInduction.initialDatum_compact]]. This is (6.3).
3. `u₀ ≠ 0`: [[EulerPacketInduction.initialDatum_nonzero]].
4. `0 < Tstar`: the field `duration_pos` of the lifespan, which is local existence.
5. `Tstar ≤ 1`: [[EulerPacketInduction.lifespan_le_one]]. The true bound from (6.6) is $S_{\rm base}$, which is astronomically smaller. The statement keeps $1$ so that it does not expose the construction's constants.
6. `EulerSobolevExistenceAndSmoothnessR3On (Ico 0 Tstar) u₀ v p`: [[Euler.ComparatorBridge.maximal_sobolevSolution]]. The class [[Euler.EulerSobolevExistenceAndSmoothnessR3On]] on a time set $I$ asks for zero divergence on $I$, the initial condition at $0$, and velocity in [[Euler.SobolevSmoothOn]] $I$. That means smooth in space, with the field and every spatial derivative in $L^2$, continuous in $L^2$ along $I$. It also asks for a pressure differentiable in space at interior times, and a witness $w$, also in `SobolevSmoothOn`, that is the strong $L^2$ time derivative of $v$ and satisfies $w+(\nabla v)v=-\nabla p$ at interior times. This is the Kato class of the local theory. It is weaker than joint smoothness in $(x,t)$ only in how the time derivative is taken.
7. The energy bound $\exists E$: [[Euler.ComparatorBridge.maximalVelocityExtension_bounded_energy]]. The energy is conserved, so any $E$ above $\|u_0\|_{L^2}^2$ works.
8. The existence equivalence: [[Euler.ComparatorBridge.maximal_sobolev_existence_iff]]. For every $T>0$, some pair solves the problem in this class on the closed interval $[0,T]$ exactly when $T<T^*$. The forward direction is the substance. A class solution on $[0,T]$ with $T>T^*$ would be an evolution past the lifespan, which the field `maximal` forbids, and one on $[0,T^*]$ would have bounded gradient on a closed interval, which the continuation criterion forbids. This conjunct is what makes `Tstar` the maximal time, rather than just some time.
9. Local bounds before $T^*$: [[Euler.ComparatorBridge.maximalVelocityExtension_c1_locally_bounded]] and [[Euler.ComparatorBridge.maximalVelocityExtension_vorticity_locally_integrable]]. Here [[Euler.velocityC1Norm]] is $\sup_x|v|+\sup_x\|\nabla v\|$ and [[Euler.vorticityNorm]] is $\sup_x|\omega|$, both valued in $\mathbb R_{\ge0}^\infty$, with $\omega$ the [[Euler.vorticity]] of the comparator file. On every $[0,T]$ with $T<T^*$ both are finite.
10. $\limsup_{t\uparrow T^*}\|v(t)\|_{C^1}=\infty$: [[Euler.ComparatorBridge.maximalVelocityExtension_c1_limsup]], from the gradient criterion.
11. $\int_0^{T^*}\|\omega(t)\|_\infty\,dt=\infty$: [[Euler.ComparatorBridge.maximalVelocityExtension_vorticity_integral]], from BKM.
12. No global solution in the classical class, from the same private lemma as [[Euler.euler_breakdown_R3]].

:::

Conjuncts 9 to 11 together say that the singularity sits at {{c32.tstar}} and nowhere earlier, and that it is the singularity BKM predicts. The $\limsup$ is taken along the filter `𝓝[<] Tstar` of left neighborhoods, and the suprema live in `ℝ≥0∞`, so "equals `⊤`" is the formal "is infinite".

### Gradient blowup

::: plain
The same datum and solution, with the C¹ norm replaced by the velocity gradient alone. It says that the gradient itself blows up, not just the sum of the velocity and its gradient.
:::

```lean
-- from Euler.Comparator.Solution
/-- Gradient-only form of the singularity. The same compactly supported datum has a
maximal Sobolev lifespan `0 < Tstar ≤ 1`, the spatial supremum of `‖∇v(·,t)‖` is bounded
on every `[0,T]` with `T < Tstar`, and
`limsup_{t → Tstar⁻} sup_x ‖∇v(x,t)‖ = ∞`.
So the velocity gradient by itself blows up, not only the sum `sup |v| + sup |∇v|`
recorded in `exists_compact_smooth_euler_singularity`. -/
theorem exists_compact_smooth_euler_gradient_blowup :
    ∃ (u₀ : ℝ³ → ℝ³) (Tstar : ℝ) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      InitialVelocityConditionDecay u₀ ∧ HasCompactSupport u₀ ∧ u₀ ≠ 0 ∧
      0 < Tstar ∧ Tstar ≤ 1 ∧
      EulerSobolevExistenceAndSmoothnessR3On (Ico 0 Tstar) u₀ v p ∧
      (∀ T : ℝ, 0 < T →
        ((∃ w q, EulerSobolevExistenceAndSmoothnessR3On (Icc 0 T) u₀ w q) ↔ T < Tstar)) ∧
      (∀ T ∈ Ioo 0 Tstar,
        (⨆ t ∈ Icc (0 : ℝ) T, ⨆ x, ENNReal.ofReal ‖fderiv ℝ (v · t) x‖) < ⊤) ∧
      Filter.limsup (fun t : ℝ ↦ ⨆ x, ENNReal.ofReal ‖fderiv ℝ (v · t) x‖)
        (𝓝[<] Tstar) = ⊤ := by
...
```

[[Euler.exists_compact_smooth_euler_gradient_blowup]] uses the same witnesses and keeps the first six conjuncts and the existence equivalence. On every $[0,T]$ with $T<T^*$ the supremum of $\|\nabla v(x,t)\|$ over $x$ and $t$ is finite, by [[Euler.ComparatorBridge.maximalVelocityExtension_gradient_locally_bounded]]. As $t\uparrow T^*$ its $\limsup$ is infinite, by [[Euler.ComparatorBridge.maximalVelocityExtension_gradient_limsup]]. Energy conservation and compact vorticity keep $\sup|v|$ under control, but a statement about $\sup|v|+\sup|\nabla v|$ would still leave a reader asking which term blows up. This one answers: the velocity gradient, which is where §§3 to 5 put all the growth, since what each stage amplifies is the shear $h_j$, a component of $\nabla u$ at the origin.
