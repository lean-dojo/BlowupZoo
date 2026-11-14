---
number: 31
slug: scales-and-iteration
title: Scales and iteration
summary: Section 5 of the Euler paper. A compactly supported base flow with gradient p ⊗ q + x₀⁻² n ⊗ q near the origin starts the iteration. Four constants D₀ = 1000, D_k, J and x₀, chosen in that order, fix the target shears, frequencies, spikes and support scales of every stage through x_j = j²x_{j−1}. I check that nested time windows, summable pressure and initial-data costs, and the packet smallness condition all follow from this one recursion, build the seed packet, and state the invariant that the inductive step passes from stage j to stage j + 1.
phases: [euler-scales]
---

::: plain
The two propositions of the previous chapters build one stage: from a parent flow carrying a shear they produce an exact child flow carrying a much larger shear. To repeat the stages forever, every size at stage $j$ is the exponential of a number $x$ divided by a power of $j$, and $x$ grows by a factor $j^2$ from one stage to the next. Each check is then a race between two exponents, won by the one with fewer powers of $j$ underneath, by a margin that improves as the stages go on.
:::

Proposition 3.1 turns a driving velocity into an exact Euler solution, and Proposition 4.1 of [Amplification and transfer](#/chapter/amplification-and-transfer) supplies one with the right growth, sign and next frame, provided the parent satisfies the hypotheses of §4.1. Repeating them at infinitely many stages makes three demands. Each new shear must dominate the previous one before the parent's time window closes, or the gradient at the origin stays bounded. Each packet must change the initial datum by an amount summable in every Sobolev norm, or the data $U^j(0)$ do not converge. And the upper bound on the pressure Hessian must not drift, or the coercivity condition (3.11) eventually fails. Section 5 of the paper [@openai_euler] meets all three with the recursion $x_j=j^2x_{j-1}$. In Lean one stage passes to the next by [[EulerPacketInduction.Stage.successor]], and [The limiting datum](#/chapter/the-limiting-datum) takes the limit of the initial data.

::: details The three Lean layers

`Euler.PacketInductionScales.Scales` records the constants and every numerical guard the stages consume. `EulerPacketInduction.Stage` records the invariant of §5.4 at one stage. [[EulerPacketInduction.stages]] builds the whole sequence by recursion from [[Euler.PacketInductionScales.Scales.firstStage]].

:::

## A smooth starting flow and local existence

::: plain
The first parent is the linear shear flow of Figure 28.2 with a weak tilt, cut off through its vector potential so that it is compactly supported, divergence free and odd while agreeing with the linear shear near the origin. It is the zeroth stage, a shear of size one under every later stage.
:::

Fix an oriented orthonormal basis $(p,q,n)$ with $n=p\times q$ and a large number {{c31.xzero}}, to be chosen last. The trace-free linear map
$$
L_Bq=p+x_0^{-2}n,\qquad L_Bp=L_Bn=0,
$$
has matrix $p\,q^T+x_0^{-2}\,n\,q^T$. It is the shear of Figure 28.2 with strength one plus a weak tilt of $q$ toward $n$, and it is trace free because $q^Tp=q^Tn=0$. In the notation (4.4), its gradient at the origin gives $a=1$ and $\beta=x_0^{-2}$.

A linear field is not in $L^2$, so I localize its vector potential instead. Since $\operatorname{curl}(a\times L_Ba)=-3L_Ba$ for trace-free $L_B$, the field
$$
u_{B,0}(a)=\operatorname{curl}\Big(-\tfrac13\chi_B(a)\,a\times L_Ba\Big) \tag{5.1}
$$
is divergence free, compactly supported, and equal to $L_Ba$ where $\chi_B=1$. With $\chi_B$ even, $u_{B,0}$ is odd. Its factorial Sobolev bounds are uniform in $x_0\ge1$, because $x_0$ enters only through the coefficient $x_0^{-2}\le1$.

A curl is automatically divergence free, while multiplying $L_Ba$ by a cutoff would break $\operatorname{div}u=0$ in the transition region. An odd velocity vanishes at $0$, so the origin is a fixed point of every flow in the iteration, and the gradient there can be followed along a single particle.

::: details The Lean declarations

The Lean datum is [[Euler.BaseDatum.velocity]], the curl of [[Euler.BaseDatum.potential]]. It is built for every tilt $\beta$ with $|\beta|\le1$ from [[Euler.BaseDatum.linear]], $x\mapsto x_1(e_0+\beta e_2)$, so $e_0,e_1,e_2$ play the roles of $p,q,n$ and [[Euler.BaseDatum.linear_q]] computes $L_Bq$. The four properties above are [[Euler.BaseDatum.velocity_support]] (support in the closed ball of radius $2$), [[Euler.BaseDatum.velocity_divergence]], [[Euler.BaseDatum.velocity_odd]], and [[Euler.BaseDatum.velocity_plateau]] with [[Euler.BaseDatum.velocity_fderiv_plateau]] (the field and its gradient agree with the linear map on the unit ball). Trace-freeness is [[Euler.BaseDatum.linear_trace]].

Keeping $\beta$ free defines the base flow once, before $x_0$ is chosen, and the paper's choice is $\beta=x_0^{-2}$.

:::

The local theory used here is the one of [How Euler amplifies](#/chapter/how-euler-amplifies). For smooth divergence-free data the Euler equation has a unique smooth solution on an interval whose length depends only on the $H^3$ norm, with
$$
\frac{d}{dt}\|u(t)\|_{H^m}\le C_m\|\nabla u(t)\|_{L^\infty}\|u(t)\|_{H^m},\qquad m\ge3. \tag{5.2}
$$
As long as $\|\nabla u\|_{L^\infty}$ stays bounded, every $H^m$ norm stays bounded too, so the base flow, whose gradient is of size one, has uniform bounds on a short interval. The same inequality gives the blowup criterion: a solution can only stop being smooth if its gradient becomes unbounded.

::: details Factorial bounds for the base flow

Let $U_B$ be the solution with datum (5.1) and $X_B$ its particle map. A Gevrey radius $\rho(t)$ that decreases fast enough keeps the weighted sums $\sum_r\rho^r(r!)^{-2}\sum_{|I|=r}\|\partial^IU_B\|_{H^6}$ bounded on a short uniform interval, and the flow composition argument of §3 transfers the same factorial bounds to $X_B-\mathrm{id}$, $\partial_tX_B$ and $\partial_t^2X_B$. So the base gradient $M_B$ and pressure Hessian $H_B$ are bounded on this interval, uniformly in $x_0$, and I fix {{c31.kb}} with $\lambda_{\max}(H_B)\le K_B$. In Lean the interval is [[Euler.BaseDatum.initialTime]], and the uniform bound on strain and curvature of the base parents is [[Euler.BaseDatum.initialCoefficientCost]]. Every later construction lives on an interval shorter than $S_{\rm base}$, which I will make smaller than `initialTime` by taking $x_0$ large.

:::

## The scales and their order of choice

::: plain
Four constants fix every size in the construction. The normal stages, which amplify the previous shear into a new one, are numbered from a huge index $J$, so that every inequality of the form "some power of $j$ is large" holds from the first stage on.
:::

I index the base flow as $U^{J-2}=U_B$. The first packet produces $U^{J-1}$, whose shear is already present at time zero. For $j\ge J$ an amplification stage produces $U^j$ from $U^{j-1}$. These are the {{c31.normal}}.

### The scale formulas

At a normal stage, {{c31.hj}} is the central shear at the target time, {{c31.kj}} the frequency in the scaled label, {{c31.ellj}} the physical support scale of the packet, and {{c31.deltaj}} sets the peak slope $f_{\delta_j}'(0)=\delta_j^{-1}$ of the angular profile. The dimensionless target {{c31.xj}} of Proposition 4.1 is the next stage's $x_{\rm prev}$. All of them come from four constants $J,D_0,D_k,x_0$:
$$
\begin{gathered}
x_{J-1}=x_0,\qquad x_j=j^2x_{j-1}\quad(j\ge J),\\
h_{J-1}=x_0^{D_0},\qquad k_{J-1}=x_0^{D_k},\qquad r=\ell_{J-1}=x_0^{-D_0},\qquad \delta_{J-1}=x_0^{-(D_0+10)},\\
\log h_j=\frac{x_{j-1}}{j^5},\qquad \log k_j=\frac{x_{j-1}}{j^2},\qquad \log\delta_j^{-1}=\frac{x_{j-1}}{j^3},\qquad \log\ell_j^{-1}=\frac{x_{j-1}}{j^{7/2}}\quad(j\ge J).
\end{gathered} \tag{5.3}
$$
Unrolled, the first line says $x_j=x_0\prod_{i=J}^{j}i^2$, so $x_j$ grows faster than any exponential in the number of stages. The second line prescribes the first packet with plain powers of $x_0$. Every size at stage $j$ is built from the previous target $x_{j-1}$, so it is known as soon as stage $j-1$ is.

The radius $r$ is the ball in which I allow the initial symmetric gradient to have large negative eigenvalues, and every later packet sits inside it. Real, non-integer frequencies are harmless because the periodic angle profile lives on a graph over $\mathbb R^3$, not on a torus.

The exponents $2<3<7/2<5$ order the four normal-stage sizes: $k_j\gg\delta_j^{-1}\gg\ell_j^{-1}\gg h_j$. The frequency is the largest because it has to beat every coefficient bound of the packet. The shear is the smallest, but it is still enormous compared with its predecessor, since $\log h_{j-1}=x_{j-2}/(j-1)^5=x_{j-1}/(j-1)^7$ carries two more powers of $j$ in the denominator. This rewriting by one step of the recursion, used constantly below, turns every comparison between two stages into a comparison of powers of $j$. For instance $\log h_j/\log h_{j-1}=(j-1)^7/j^5\approx j^2$, so each shear is roughly the previous one raised to the power $j^2$.

::: details The Lean declarations

In Lean the recursion is [[Euler.PacketSourceScaleChoice.scaleSequence]], indexed from $0$: `scaleSequence J X 0 = X` and `scaleSequence J X (n+1) = (J+n)^2 * scaleSequence J X n`, so Lean's $x_n$ is the paper's $x_{J+n-1}$. The four normal sizes are [[Euler.PacketSourceScaleSequence.shear]], [[Euler.PacketSourceScaleSequence.frequency]], [[Euler.PacketSourceScaleSequence.spike]] and [[Euler.PacketSourceScaleSequence.supportScale]], and with $j=J+n$, `shear J X n = exp (x_n/(J+n)^5)` is exactly $\log h_j=x_{j-1}/j^5$. The parent's shear [[Euler.PacketSourceScaleSequence.previousShear]] is $X^{1000}$ at $n=0$ and `shear J X n` at $n+1$, the parent frequency [[Euler.PacketSourceScaleSequence.previousFrequency]] is $X^D$ at $n=0$, and [[Euler.PacketSourceScaleSequence.olderShear]] is $1$ at $n=0$, matching $h_{J-2}=1$. Lean fixes $D_0=1000$ from the start and writes $D$ for $D_k$.

:::

::: details The running example

Take the sample constants $J=10^9$, $x_0=10^{52}$ used in the figures, and $D_k=1334$. The seed has $h_{J-1}=10^{52000}$, $r=10^{-52000}$ and $k_{J-1}\ge10^{69368}$. At the first normal stage $x_J=10^{70}$ and
$$
\log h_J=\frac{10^{52}}{10^{45}}=10^7,\qquad \log\delta_J^{-1}=10^{25},\qquad \log\ell_J^{-1}=10^{20.5},\qquad \log k_J=10^{34}.
$$
So $h_J=10^{4.34\cdot10^6}$, far above $h_{J-1}^2=10^{104000}$, and $\ell_J=10^{-1.37\cdot10^{20}}$ is far inside the ball of radius $r$. One stage later every exponent has grown by $J^2=10^{18}$: $\log_{10}h_{J+1}\approx4.3\cdot10^{24}$.

The natural logarithms are $x_{J-1}=10^{52}$ divided by $J^2$, $J^3$, $J^{7/2}$ and $J^5$, and dividing by $\ln10\approx2.303$ converts them to base ten. The seed exponents are $52\cdot1000=52000$ and $52\cdot1334=69368$, and $\delta_{J-1}=10^{-52\cdot1010}=10^{-52520}$.

:::

![Left: log10 of the natural logarithm of four scales against the stage from J minus 1 to J plus 6. The frequency, inverse support, inverse spike and shear lines rise in parallel straight lines of slope 18, starting near 34, 20, 25 and 7 at stage J, with the four seed values, all near 5, drawn side by side at J minus 1. Right: log-log plot of 1/j + 80/j² for j from 3 to 10 to the 12, crossing the dashed line theta/100 = 10 to the minus 8 near j = 10 to the 8.](assets/ch31-scales.png "Left: the scales (5.3) for J = 10⁹ and x₀ = 10⁵², plotted as log₁₀ log of each size. The normal stages rise in parallel lines of slope log₁₀ J² = 18, ordered by the exponents 2, 3, 7/2, 5 of j in (5.3). The open markers are the seed values h_{J−1} = x₀¹⁰⁰⁰, k_{J−1} = x₀¹³³⁴, δ_{J−1}⁻¹ = x₀¹⁰¹⁰, ℓ_{J−1}⁻¹ = x₀¹⁰⁰⁰, which differ by less than 0.13 on this axis and are spread sideways to stay visible. Right: the two leading terms 1/j + C*/j² of the packet bound (5.12), with C* = 80, against θ/100 for θ = 10⁻⁶ and Q = 1.")

In the left panel of Figure 31.1 the lines are parallel because every exponent is $x_{j-1}$ divided by a fixed power of $j$. The seed values at $J-1$ are powers of $x_0$, so their logarithms are only about $10^5$.

### The bounds carried along

::: plain
Each stage inherits four bounds from its parent: on the velocity gradient, on the pressure Hessian, on the largest eigenvalue of the pressure Hessian, and a lower bound on the initial symmetric gradient. The first two grow with the stage and the last two stay fixed.
:::

For each constructed solution $U^i$ with pressure $p^i$ write $M_i=\nabla U^i$ and $H_i=\nabla^2p^i$. The next amplification stage needs, as hypothesis (4.6),
$$
\|M_i\|_{L^\infty}\le C_Mh_i,\qquad \|H_i\|_{L^\infty}\le C_Hh_ih_{i-1}\qquad(i\ge J-1),\qquad h_{J-2}=1. \tag{5.4}
$$
The Hessian bound is $h_ih_{i-1}$ and not $h_i^2$ because the leading part of a new packet's pressure pairs the new gradient $h_i$ with the parent's gradient $h_{i-1}$. The convention $h_{J-2}=1$ records that the base flow has a gradient of size one.

::: details How the constants C_M and C_H are chosen

I choose {{c31.cm}} larger than the base bounds and the absolute constant in $|m||v|/A_{\rm tar}\le C$ of Claim 3 of Proposition 4.1, since after the normalization (4.13) that ratio bounds the new leading gradient by a constant times $h_i$. I then choose $C_H$ larger than $C_M$ times that constant, for the extra parent-gradient factor $C_Mh_{i-1}$ in the pressure increment (3.14). With $C_M,C_H$ fixed, the activation constants $C_0$ and $\zeta$ of §4.2 are fixed too. In Lean the constants are [[Euler.PacketLowConstants.gradientConstant]] and [[Euler.PacketLowConstants.hessianConstant]].

The geometric thresholds of Proposition 4.1 may depend on $C_M$ and $C_H$, but the constant in $|m||v|/A_{\rm tar}$ is absolute, so choosing $C_M$ first is not circular. The separation $h_j\gg h_{j-1}^2$ of (5.14) lets the same constants serve at every stage, so they are never enlarged.

:::

The packet inverses need two more bounds. The coercivity condition (3.11) uses an upper bound for the pressure Hessian and a lower bound for the initial symmetric gradient, with different constants inside and outside $|x|<r$:
$$
\lambda_{\max}(H_i(t,x))\le K_B+1,\qquad \frac{M_i(0,x)+M_i(0,x)^T}{2}\ge\begin{cases}-B_cI,&|x|<r,\\-B_eI,&|x|\ge r.\end{cases} \tag{5.5}
$$
These bounds are one-sided. The full size of $H_i$ grows like $h_ih_{i-1}$, but its largest eigenvalue stays below $K_B+1$ at every stage, because the large part of each new pressure Hessian is negative semidefinite. The split at $|x|=r$ allows strong compression in the initial datum only in the small ball where the packets live.

::: details The core constants and the fixed exponents

The added $1$ is the total room for positive pressure-Hessian changes from all packets. I take $B_e$ one larger than a uniform bound for $\|\nabla u_{B,0}\|_{L^\infty}$, and inside the ball, where the first packet has shear $h_{J-1}$,
$$
B_c=C_Mh_{J-1}+2,\qquad L=C_1B_c+1. \tag{5.6}
$$
Here $C_1$ is the constant of (3.11) and $L$ the coefficient of the boundary term in the mean inverse, so $L>C_1B_c$. Since $h_{J-1}=x_0^{D_0}$, both grow polynomially in $x_0$, and that growth is already counted in the packet size bounds below. The "$+2$" in $B_c$ and the "$+1$" in $B_e$ absorb the summable changes of the initial data.

The input exponent $c_0$ of §3.2 is chosen larger than all the fixed powers of the size parameter $P$ that occur when the coefficient bounds are computed from the parent particle map. The packet proposition then gives a fixed $Q=Q(c_0)$ for (3.12), and I fix $\vartheta=10^{-6}$ and $C_*=10(s+2)=80$ with $s=6$. The last choice means that a packet built at frequency $k_{j-1}$ gives the particle-map bound $K_h=k_{j-1}^{C_*}$ at the next stage. In Lean $\vartheta$ is [[Euler.PacketSourceFrequency.theta]], $k^{\vartheta/100}$ is [[Euler.PacketSourceFrequency.smallPower]], and $C_*=80$ appears as the label constant `state.labels.K = (previousFrequency n)^80` of every stage.

None of $c_0$, $Q$, $\vartheta$ or $C_*$ changes when $J$ or $x_0$ is chosen later, which makes the order of choices below consistent.

:::

### The order of the constants

::: plain
Each constant may depend only on the ones chosen before it. The starting value $x_0$ comes last, so a requirement of the form "$x_0$ large depending on $J$" is allowed, while $J$ may never depend on $x_0$.
:::

The four constants of (5.3) are chosen in this order.

1. $D_0=1000$. The first shear is $x_0^{1000}$ and $r=x_0^{-1000}$. The base window (5.7) below has length $6J^2x_0^{2-D_0/2}=6J^2x_0^{-498}$, which tends to zero as $x_0\to\infty$.
2. $D_k$, large compared with $(D_0+20)Q/\vartheta$ and $1000$. The first packet's size parameter satisfies $P_{J-1}\le C(J)x_0^{D_0+20}$, so this choice gives $P_{J-1}^Q\le k_{J-1}^{\vartheta/100}$ once $x_0$ is large.
3. $J$, large enough for three requirements at every normal stage: the frequency must dominate the packet bounds, the parent coefficients must vary little across the new support, and the exponential reduction before amplification must beat every polynomial loss in (4.12). All three are verified in §5.5.
4. $x_0$, last and large depending on everything else.

::: details Why 1000, and the arithmetic of D_k

The base window needs $2-D_0/2<0$, so that it shrinks as $x_0$ grows, and the first-stage error estimate below needs $\varepsilon\Theta^{61}\le C(J)x_0^{122-D_0/2}$ to be far below $x_0^{-10}$, which asks for $D_0>264$. With $1000$ the exponent is $122-500=-378$.

For $D_k$, since $k_{J-1}^{\vartheta/100}=x_0^{D_k\vartheta/100}$, it suffices that $D_k\vartheta/100>(D_0+20)Q$, with $x_0$ large enough to swallow the constant. With $\vartheta=10^{-6}$ this forces $D_k>1.02\cdot10^{11}\,Q$.

:::

::: details The Lean version of the order

Lean follows this order in [[Euler.PacketInductionScales.exists_scales]], which proves `Scales c B` nonempty for every exponent $c\ge0$ and frequency floor $B$. It first takes $D$ from [[Euler.PacketInductionScales.exists_base_power]], which asks for $1334\le D$ and $1010\cdot$`frequencyPower` $<D\vartheta/100$. Here [[Euler.BaseDatum.firstFrequencyPower]] $=1010\cdot$[[Euler.PacketUniformSource.frequencyPower]] is the degree of a polynomial envelope for the first packet's output cost in $X$, with $1010$ the exponent of $\delta_{J-1}^{-1}=X^{1010}$. The floor $1334$ comes from [[Euler.BaseDatum.baseRadius_inv_le_frequency]]: $r^{-1}=X^{1000}\le k_{J-1}^{3/4}=X^{3D/4}$ exactly when $D\ge4000/3$, and $1334$ is the smallest integer above $4000/3\approx1333.3$. The second condition makes $D$ large, $D>1.01\cdot10^{11}\cdot$`frequencyPower`, so with $D=1334$ the seed smallness would fail, since $k_{J-1}^{\vartheta/100}=x_0^{1334\cdot10^{-8}}$ is about $10^{0.0007}$ in the example, barely above one. Then $J$ comes from a common guard theorem for all normal-stage series, and finally $X$ from an `atTop` filter, through [[Euler.BaseDatum.eventually_firstScaleGuards]] for the first packet and [[Euler.PacketBaseGuardScales.eventually_base_guards]] for the window.

The fields of `Scales` record the outcome: $3\le J$, $1334\le D$, $8\le X$, a budget $0<\delta\le1/16$ with $\delta\le$ [[Euler.PacketInductionScales.activationMargin]] and $10^6\,$[[Euler.PacketInductionScales.geometryConstant]]$\,\delta\le1$, the first-packet guards [[Euler.BaseDatum.FirstScaleGuards]], the frequency floor, and six [[Euler.PacketSourceScaleChoice.SmallSeries]] fields. A `SmallSeries f δ` is a nonnegative summable series with $\sum_nf(n)\le\delta$. The series are the frequency costs, the activation costs, the remainders $k_j^{-1/4}$, the bad-interval costs, the good-interval costs, and the frame renewal costs, the last with total $1/4$. The two remaining fields are `time_small`, $S_{\rm base}\le1$, and `localized`, the coercivity inequality (5.17).

:::

## The time intervals

::: plain
Each stage lives on its own time window, and its target time, when its shear reaches full size, falls within the first third of the parent's window. The windows nest and shrink so fast that the target times increase to a small positive limit, the blowup time, before which every stage finishes.
:::

The target times depend on the constructed parents, through $a$ and $\beta$, so they are defined along with the solutions. For $j\ge J$, $t_{j-1}$ is the activation time of stage $j$, {{c31.tj}} its target time, and $S_j$ the horizon kept for stage $j+1$. The available widths are
$$
W_j=\frac{3x_jx_{j-1}}{\sqrt{h_{j-1}}},\qquad S_{\rm base}=2W_J=6J^2x_0^{2-D_0/2}. \tag{5.7}
$$
The amplification of Proposition 4.1 runs on the time scale $1/\sqrt{\beta h_{j-1}}$, and the factor $x_jx_{j-1}$ is the scaled target $x_j$ times $1/\sqrt\beta\approx x_{j-1}$. The factor $3$ leaves room for the constants in (5.9).

I set $t_{J-1}=0$ and $S_{J-1}=S_{\rm base}$, construct $U^{J-1}$ on $[0,S_{\rm base}]$, and then $U^j$ on $[0,S_j]$, where the predecessor exists at least until $S_{j-1}=t_{j-1}+2W_j$. At stage $j$ I read off $a,\beta$ from $U^{j-1}$ and its frame at $t_0=t_{j-1}$, with $h_*=h_{j-1}$, $x_{\rm prev}=x_{j-1}$, $x_{\rm tar}=x_j$, and put
$$
t_j=t_{j-1}+\frac{x_j}{\sqrt{\beta ah_{j-1}}},\qquad S_j=t_j+2W_{j+1}. \tag{5.8}
$$
The step is the physical time the scaled variable $x=\sqrt{\beta ah_*}\,(t-t_0)$ of (4.4) needs to reach $x_j$. If $a$ and $\beta x_{j-1}^2$ lie in $[1/2,2]$, then $\sqrt{\beta a}\,x_{j-1}\in[1/2,2]$ and
$$
\frac{W_j}{6}\le t_j-t_{j-1}\le\frac{2W_j}{3}. \tag{5.9}
$$
Indeed, writing $s=\sqrt{\beta a}\,x_{j-1}$, the step is $x_j/\sqrt{\beta ah_{j-1}}=x_jx_{j-1}/(s\sqrt{h_{j-1}})=W_j/(3s)$, and $s\in[1/2,2]$. So each target lands in the first third of its parent window $[t_{j-1},t_{j-1}+2W_j]$. The child window $[t_j,S_j]$ has length $2W_{j+1}$, which §5.5 shows is tiny compared with the $4W_j/3$ left in the parent's window, so the parent is still defined when the child needs it.

::: details The Lean declarations

The Lean definitions are [[Euler.PacketNestedHorizons.stepLength]], the next target time [[EulerPacketInduction.Stage.nextTime]] (the current time plus [[EulerPacketInduction.Stage.step]]) and the next horizon [[EulerPacketInduction.Stage.nextHorizon]], with the width [[Euler.PacketSourceScaleSequence.timeWidth]] `= 3 x_{n+1} x_n / sqrt (previousShear n)` and the base window [[Euler.PacketBaseGuardScales.baseHorizon]] `= 6 J^2 X^(-498)`. The identity $S_{\rm base}=2W_J$ is [[Euler.PacketBaseGuardScales.baseHorizon_eq_timeWidth]]. The two-sided bound (5.9) is [[Euler.PacketScaleGeometry.activation_time_bounds]], under the same hypotheses. [[EulerPacketInduction.Stage.step_bounds]] applies it at each stage, and [[EulerPacketInduction.Stage.step_pos]] makes the target times increase strictly.

:::

::: details The running example

With $J=10^9$, $x_0=10^{52}$ and the seed values $a=1$, $\beta=x_0^{-2}$, the first step is exactly $x_J/\sqrt{x_0^{-2}h_{J-1}}=x_Jx_0/x_0^{500}=W_J/3$, and
$$
S_{\rm base}=6\cdot10^{18}\cdot10^{-25896}\approx10^{-25877.2},\qquad t_J=\tfrac16S_{\rm base}\approx10^{-25878}.
$$
The next window has width $2W_{J+1}$ with
$$
\frac{W_{J+1}}{W_J}=J^2(J+1)^2\sqrt{\frac{h_{J-1}}{h_J}}=10^{36}\exp\Big(-\tfrac12\cdot10^7+500\ln10^{52}\Big)\approx10^{-2.145\cdot10^6}.
$$
Each window is a vanishing fraction of its parent, and $t_j$ converges almost immediately.

The exponent $-25896$ is $52\cdot(-498)$, and $\log_{10}(6\cdot10^{18})\approx18.78$ gives $-25877.2$. Dividing by $6$ subtracts another $0.78$, which gives $t_J=x_Jx_0/x_0^{500}=10^{70+52-26000}=10^{-25878}$ exactly. For the ratio, $\ln(h_{J-1}/h_J)/2=(1000\ln x_0-10^7)/2$, which is $-5\cdot10^6+500\cdot119.7\approx-4.94\cdot10^6$, or $-2.145\cdot10^6$ in base ten, and the $36$ from $J^2(J+1)^2$ does not show.

:::

![Left: a thick black bar for the parent window with a vermilion tick marking t_j about a sixth of the way along, a light blue box around the tick labelled as the range allowed by (5.9), and a blue bar below, invisible at this zoom, for the next window of relative width 10 to the minus 2.145 million. Right: minus log10 of W_j and log10 of h_j for the stages J to J plus 3 on a log axis from 10 to the 3 to 10 to the 70. Both rise steeply, the width line starting near 10 to the 4.4 and the shear line near 10 to the 6.6.](assets/ch31-nested-horizons.png "The nested windows of (5.7) and (5.8) at stage J, for J = 10⁹ and x₀ = 10⁵² with a = 1 and βx²_{j−1} = 1. The black bar is the parent window [t_{j−1}, S_{j−1}] of width 2W_j, the vermilion tick is t_j = t_{j−1} + W_j/3, and the shaded box is the range [W_j/6, 2W_j/3] of Euler.PacketScaleGeometry.activation_time_bounds. The child window [t_j, S_j] has relative width 2W_{j+1}/W_j = 10^(−2.145·10⁶). Right: −log₁₀ W_j and log₁₀ h_j for stages J to J+3.")

In the right panel of Figure 31.2 both curves use a logarithmic axis for a quantity that is already a logarithm, so a straight line there means doubly exponential growth.

![Animation of the nested stage windows, zooming into each target time by the ratio of successive widths.](assets/ch31-nested-horizons.gif "Animation of Figure 31.2. Each stage zooms by 10^(N_j) around t_j until the child window fills the view, for four stages starting at j = J. The zoom exponents N_j are about 2.1·10⁶, 2.2·10²⁴, 2.2·10⁴² and 2.2·10⁶⁰. The panel on the right adds −log₁₀ W_j and log₁₀ h_j one stage at a time.")

## The estimates maintained at each stage

::: plain
The induction hypothesis lists what Propositions 4.1 and 3.1 need from the parent when its packet is switched on. The child must satisfy the same list with every index raised by one.
:::

At stage $j\ge J$ the packet is built over $U^{j-1}$, and the induction hypothesis involves $U^{j-2}$ as well.

1. **Parent shear and frame.** $U^{j-1}$ and $U^{j-2}$ are smooth, odd, exact Euler solutions on $[0,S_{j-1}]$. On $[t_{j-1},S_{j-1}]$ the parent gradient at the origin has the form (4.3) with $B=M_{j-2}$, error $|E|\le k_{j-1}^{-1/4}$ and $h(t_{j-1})=h_{j-1}$, and the frame evolves by (4.2).
2. **Activation conditions.** At $t_{j-1}$, $a$ and $\beta x_{j-1}^2$ lie in $[1/2,2]$. For $j>J$ the activation inequalities (4.7) hold as well. The first normal stage uses the zero-time prescription of Proposition 4.1 instead.
3. **Gradient and pressure bounds.** The constructed solutions satisfy (5.4) and (5.5) on their intervals. For $j>J$ the parent's bounds on $[0,t_{j-1}]$ and $t_{j-1}^{-1}\le h_{j-1}$ give (4.6).
4. **Particle-map bounds.** The particle maps of $U^{j-2}$ and $U^{j-1}$ satisfy (3.16) with $k=k_i$ on $[0,S_{j-1}]$, so $K_h=k_{j-1}^{C_*}$, and $t_{j-1}^{-1}\le K_h^c$ at positive-history stages.

Two solutions appear because the parent's shear is the part of its gradient that the previous packet added, measured against the gradient $M_{j-2}$ from before that packet. Item 1 is the input of Proposition 4.1, item 2 fixes the regime in which its time scale is $W_j$, and items 3 and 4 are the inputs of Proposition 3.1.

::: details The Lean structure Stage

The Lean structure `EulerPacketInduction.Stage S n` is this list at $j=J+n$, for a parent with a smooth state and low bounds.

- `time` is $t_{j-1}$, zero for $n=0$ (`time_zero`) and at least $S_{\rm base}/12$ otherwise (`time_lower`).
- The horizon is `time + 2 * timeWidth n` (`horizon_eq`) and at most $S_{\rm base}$ (`horizon_le`), the support scale is $\ell_j$ (`scale_eq`), and the label constant is $k_{j-1}^{80}$ (`label_eq`).
- `gradient_bound` and `hessian_bound` are (5.4) for $i=j-1$: $\|\nabla u\|\le C_Mh_{j-1}$ and $\|\nabla F\|\le C_Hh_{j-1}h_{j-2}$ on the whole interval, where $F$ is the force field $-\nabla p$.
- `exterior_bound`, `core_bound` and `pressure_bound` are (5.5), with $B_e$, $B_c$ and the upper Hessian constant $K$ at most their base values plus the partial sums of `initialIncrement` and [[Euler.PacketInductionScales.pressureIncrement]] over earlier stages.
- `boundary_eq` is $L=C_1B_c+1$ from (5.6), and `radius_eq` is $r=X^{-1000}$.
- `frame` is a parent frame at `time` with shear $h_{j-1}$ (`frame_shear`), older field bounded by $G_*=C(1+h_{j-2})$ (`frame_bound`), error at most $k_{j-1}^{-1/4}$ (`frame_error`), and coupling $|a-1|$ at most twice the partial sum of renewal costs (`coupling_error`).
- `tilt_lower` and `tilt_upper` say $\sigma^2x_{j-1}^2\in[1/2,2]$, where Lean's $\sigma=\sqrt\beta$.
- `compression`, for $n\ne0$, is the sign condition $B_{pp}+k_{j-1}^{-1/4}<0$ of (4.7) at activation.

[[EulerPacketInduction.Stage.coupling_bounds]] derives $a\in[1/2,2]$ from `coupling_error` and the renewal series bound $1/4$. [[EulerPacketInduction.Stage.time_reciprocal]] gives $t_{j-1}^{-1}\le12/S_{\rm base}$ for $n\neq0$, and [[EulerPacketInduction.Stage.core_cap]] gives $B_c\le C_MX^{1000}+2$, which is (5.6).

:::

## Verifying the scale requirements

Every requirement below is an inequality between exponentials of $x_{j-1}/j^A$: the packet's frequency against its data, the child window against the parent window, the geometric errors against the time horizon, the costs against a fixed budget, and the short time against the large core constant. I check the first normal stage separately when its seed values differ from the general formulas.

### Packet smallness

::: plain
Proposition 3.1 needs a small power of the frequency to beat a fixed power of every other number the packet depends on. Each of those numbers has an exponent at most about $1/j$ times the frequency's, the spike being the strongest competitor, so the frequency wins once $J$ is large.
:::

At a normal stage let {{c31.pj}} be a large constant plus fixed multiples of
$$
k_{j-1}^{C_*},\ \ \ell_j^{-1},\ \ \delta_j^{-1},\ \ h_j,\ \ h_{j-1},\ \ h_{J-1},\ \ r^{-1},\ \ S_{\rm base}^{-1},\ \ x_j,\ \ x_{j-1}. \tag{5.10}
$$
The packet condition (3.12) asks that $P_j^Q\le k_j^{\vartheta/100}$, that is $\log P_j\le\frac{\vartheta}{100Q}\log k_j$. Since $\log P_j$ is at most a constant plus the logarithm of the largest entry, it suffices to compare the logarithm of each entry with $\log k_j=x_{j-1}/j^2$. This gives, for a fixed $C'$ that also covers $D_k$,
$$
\frac{\log P_j}{\log k_j}\le C\Big\{\frac1j+\frac{C_*}{j^2}+\frac{j^2\big(\log x_{j-1}+C'\log x_0+C'\log J\big)}{x_{j-1}}\Big\}. \tag{5.12}
$$
Choosing $J$ and then $x_0$ so that the right side is below $\vartheta/(100Q)$ gives $P_j^Q\le k_j^{\vartheta/100}$ at every stage, since the last term decreases at least geometrically in $j$. At the seed the choice of $D_k$ gives the smallness.

::: details Comparing the logarithms

The first entry of (5.10) is the parent bound $K_h$, and I may take $\Theta=C(1+x_jx_{j-1})$ and $\varepsilon^{-1}\le C\sqrt{h_{j-1}}\le Ch_{j-1}$. For $j>J$ the recursion gives
$$
\log k_{j-1}=\frac{x_{j-2}}{(j-1)^2}=\frac{x_{j-1}}{(j-1)^4},\qquad \log h_{j-1}=\frac{x_{j-1}}{(j-1)^7}. \tag{5.11}
$$
Dividing each logarithm by $\log k_j$: the spike gives $j^2/j^3=1/j$, the parent frequency gives $C_*j^2/(j-1)^4\approx C_*/j^2$, the support scale gives $j^{-3/2}$, the shears give at most $j^{-3}$, and the polynomial entries give $j^2\log x_{j-1}/x_{j-1}$ up to constants. The terms $j^{-3/2}$ and $j^{-3}$ are smaller than $1/j$ and go into the constant $C$ of (5.12). The entries $h_{J-1}$, $r^{-1}$ and $S_{\rm base}^{-1}$ are powers of $x_0$ times powers of $J$, so their logarithms are multiples of $\log x_0$ and $\log J$, which is where the terms $C'\log x_0$ and $C'\log J$ come from.

:::

::: details The running example

With $\vartheta=10^{-6}$, $C=Q=1$ and $C_*=80$, the first two terms are $1/J+80/J^2$, which falls below $\vartheta/100=10^{-8}$ at $J\approx10^8$ (Figure 31.1, right). Solving $1/j+80/j^2=10^{-8}$ gives $j\approx10^8+80$. At $J=10^9$ the first two terms are $10^{-9}+8\cdot10^{-17}$, a factor of ten below the threshold. The third term is about $10^{18}\cdot120\cdot10^{-52}$, where $\log x_0=52\ln10\approx119.7$, and it evaluates to about $1.2\cdot10^{-32}$. With realistic constants $C$ and $Q$ larger than one, the crossing moves further right, which is why the proof only says "$J$ large".

:::

### Compatible time intervals

Proposition 4.1 asks that the stage's interval end very soon after the target in scaled time. The widths satisfy
$$
\frac{W_{j+1}}{W_j}=j^2(j+1)^2\sqrt{\frac{h_{j-1}}{h_j}},\qquad \log\sqrt{\frac{h_{j-1}}{h_j}}=-\frac{x_{j-1}}{2j^5}+\frac{x_{j-1}}{2(j-1)^7}\quad(j>J),
$$
with the second term replaced by $(D_0/2)\log x_0$ at $j=J$. The negative term dominates all the logarithmic factors, so the horizons nest, $S_j\le S_{j-1}$, and the scaled time left after the target is tiny:
$$
2\sqrt{ah_{j-1}}\,W_{j+1}\le\Theta^{-60}. \tag{5.13}
$$
Also $t_J\ge S_{\rm base}/12$ by (5.9), so at positive-history stages $t_0^{-1}\le12S_{\rm base}^{-1}\le h_{j-1}\le K_h^c$, and every horizon satisfies $S^{-1}\le12S_{\rm base}^{-1}$, which is the $S_{\rm base}$ entry of (5.10). In Lean the nesting is [[EulerPacketInduction.packets_horizon_antitone]], and the time bounds are `time_lower`, `horizon_le` and [[EulerPacketInduction.Stage.horizon_lower]], which gives $S_{\rm base}/12<S$ for the horizon of every stage.

::: details The width ratio and the running example

The ratio formula comes from dividing the two widths of (5.7): $x_{j+1}x_j/(x_jx_{j-1})=x_{j+1}/x_{j-1}=(j+1)^2j^2$, and the square roots of the shears are left over. The polynomial factor adds only about $4\log j$ to the logarithm. In (5.13) the left side is the scaled length of the child window: $2W_{j+1}$ multiplied by the rate $\sqrt{ah_{j-1}}$ (with $\beta$ dropped, which only makes the left side larger). The bound $t_J\ge S_{\rm base}/12$ is the lower half of (5.9), $t_J\ge W_J/6$, with $W_J=S_{\rm base}/2$.

At $j=J$ in the example, $\sqrt{h_{J-1}}=10^{26000}$ and $W_{J+1}\approx10^{-2171314}$, so the left side is about $10^{-2145314}$, against $\Theta^{-60}\approx10^{-7320}$.

:::

### Geometric stability and shear separation

::: plain
Proposition 4.1 tolerates an error made of three pieces: the drift of the older gradient during the stage, the leftover error of the previous packet, and the difference between the packet's center and its edges. Each piece is an exponential with a negative exponent that beats every power of the scales.
:::

::: details Checking the error bound (4.5)

For the three parts of the error (4.5) I take
$$
E_*=k_{j-1}^{-1/4},\qquad G_*=1+h_{j-2}.
$$
The older field $B=M_{j-2}(t,0)$ satisfies $\dot B=-B^2-H_{j-2}(t,0)$, so (5.4) gives $\|B\|\le CG_*$ and $\|\dot B\|\le CG_*^2$. At $j=J$, $G_*=2$, $\varepsilon\le Cx_0^{-500}$ and $\Theta\le CJ^2x_0^2$, so
$$
\varepsilon\Theta^{61}G_*^2\ll x_0^{-10}.
$$
In the example $\varepsilon\Theta^{61}\approx10^{-26000}\cdot10^{61\cdot122}=10^{-18558}$, against $x_0^{-10}=10^{-520}$. At later stages
$$
\log(\varepsilon G_*^2)\le-\frac{x_{j-1}}{2(j-1)^7}+\frac{2x_{j-1}}{(j-1)^2(j-2)^7}+C\le-\frac{2x_{j-1}}{5(j-1)^7}+C,
$$
so $\varepsilon G_*^2$ decays faster than every power of $\Theta$ and $x_{j-1}$. The support variation $\ell_jK_h^c/\varepsilon$ has logarithm at most $-x_{j-1}/j^{7/2}+cC_*x_{j-1}/(j-1)^4+Cx_{j-1}/(j-1)^7+C$. Requirement 2 on $J$, large compared with $(cC_*)^2$, makes this at most $-x_{j-1}/(2j^{7/2})$. The inherited error has logarithm $-x_{j-1}/(4(j-1)^4)$. This proves (4.5), and $\beta\le2x_{j-1}^{-2}$, $x_j\ge J^2x_0$ give the side conditions $\beta\le\beta_0$ and $x_{\rm tar}\ge2$.

In the bound on $\log(\varepsilon G_*^2)$ the first term is $\log\varepsilon$ with $\varepsilon\approx h_{j-1}^{-1/2}$ and (5.11). The second is $2\log G_*\approx2\log h_{j-2}$, with $\log h_{j-2}=x_{j-1}/((j-1)^2(j-2)^7)$ smaller than the first by a factor of about $4/j^2$, and $\tfrac12-\tfrac{2}{5}=\tfrac1{10}$ leaves room for it once $J$ is large.

For the support variation, $K_h^c=k_{j-1}^{cC_*}$ has logarithm $cC_*x_{j-1}/(j-1)^4$, and $\ell_j$ contributes $-x_{j-1}/j^{7/2}$. Their ratio is $cC_*j^{7/2}/(j-1)^4\approx cC_*/\sqrt j$, below $\tfrac12$ by requirement 2. An exponent at or above $4$ would lose this race, and an exponent at or below $2$ would make $\ell_j^{-1}$ comparable with the frequency and spoil the packet smallness of (5.12). The value $7/2$ is between $3$, the spike, and $4$, and keeps both comparisons strict.

:::

The same comparisons give three more facts:
$$
h_j\gg h_{j-1}^2,\qquad \frac{\sqrt{h_{j-1}}}{x_{j-1}x_j}\gg G_*+1,\qquad \ell_j<r. \tag{5.14}
$$
The first lets the new bounds (5.4) absorb the old ones. The second keeps the compression (4.11) strictly negative at the next activation. The third keeps each new support inside the core ball. In Lean the first is [[Euler.PacketInductionScales.Scales.shear_separation]], in the explicit form $h_{j-1}^2\le h_j/4$.

::: details The three comparisons

For $j>J$, $\log h_j=x_{j-1}/j^5$ against $2\log h_{j-1}=2x_{j-1}/(j-1)^7$, and $j^5$ is much smaller than $(j-1)^7$. For the second, the left side has logarithm about $x_{j-1}/(2(j-1)^7)$ minus the logarithms of $x_{j-1}x_j$, while $G_*\approx h_{j-2}$ has logarithm $x_{j-1}/((j-1)^2(j-2)^7)$, which is smaller by a factor of order $j^2$. For the third, $\ell_j$ is an exponential of $-x_{j-1}/j^{7/2}$, while $r=x_0^{-1000}$ is a fixed power.

:::

### Summable pressure and history costs

::: plain
The upper bound on the pressure Hessian has a total budget of one above the base value, and the initial gradient may only drift by a summable amount. Before amplification a packet is exponentially smaller than its target, and after amplification the large part of the pressure increment has the favorable sign.
:::

To keep (5.5) I sum the increments of Claim 1 of Proposition 3.1 over all stages. On the history interval, and after activation while $\tau<1$, the size ratio (4.12), the normalization (4.13) and (5.4) bound both leading increments by
$$
b_j=Ch_jh_{j-1}K_h^c\Theta^c\varepsilon^{-c}e^{-bx_{j-1}}. \tag{5.15}
$$
Here $h_jh_{j-1}$ is the size of a full-strength pressure increment by (5.4), the factors $K_h^c\Theta^c\varepsilon^{-c}$ are polynomial losses, and $e^{-bx_{j-1}}$ is the suppression from the growth law of Proposition 4.1. Every prefactor is an exponential of $x_{j-1}$ divided by at least $(j-1)^4$, while the suppression has no power of $j$ at all, so the suppression wins by a factor of order $j^4$ in the exponent.

For $\tau\ge1$ the pressure sign (4.9) and $f_\delta'\ge-C$ control the positive part of the increment (3.14), and Claim 3 bounds it by $C\delta_jh_jh_{j-1}$. The scales give
$$
\delta_jh_jh_{j-1}\le\exp\Big(-\frac{x_{j-1}}{2j^3}\Big), \tag{5.16}
$$
since the logarithm is $-x_{j-1}/j^3+x_{j-1}/j^5+x_{j-1}/(j-1)^7$. The remaining errors are the $k_j^{-1/4}$ remainders of (3.13) and (3.14). All of these sums, and $\sum_jx_{j-1}^{-c}$ for fixed $c>0$, can be made as small as I like by choosing $x_0$ last, because each exponent $x_{j-1}/j^A$ grows geometrically after $J$. The seed cost is $\delta_{J-1}h_{J-1}=x_0^{-10}$.

::: details Why each cost is summable

For $j>J$ the logarithm of the prefactor in (5.15) is at most $C(c,C_*)x_{j-1}/(j-1)^4+C\log(x_jh_{J-1})$, which requirement 3 on $J$ makes smaller than $bx_{j-1}/2$. So $b_j\le e^{-bx_{j-1}/2}$, and the first normal stage obeys the same bound with a smaller fixed exponent.

In (5.16) the last two exponents are smaller than the first by factors $j^{-2}$ and about $j^{-4}$, so together they eat far less than half of it, and $-x_{j-1}/(2j^3)$ is a safe bound. This is why the spike exponent $3$ must be smaller than the shear exponent $5$: the spike parameter $\delta_j$ has to be small enough to beat the product of the two shears. The seed cost is $x_0^{-1010}\cdot x_0^{1000}=x_0^{-10}$, which is where the "$+10$" in $\delta_{J-1}=x_0^{-(D_0+10)}$ comes from.

In the example the three costs at $j=J$ are about $10^{-5.4\cdot10^{50}}$ for $b_J\le e^{-x_{J-1}/8}$, $10^{-1.09\cdot10^{33}}$ for $k_J^{-1/4}=e^{-10^{34}/4}$, and $10^{-2.17\cdot10^{24}}$ for $e^{-x_{J-1}/(2J^3)}$. The next term of each series is smaller by a factor whose exponent is again multiplied by $J^2$, so the sums agree with their first terms to more than $10^{24}$ digits.

:::

::: details The Lean costs

[[Euler.PacketSourceScaleChoice.goodCost]] is exactly the product $\exp(-x/j^3)\exp(x/j^5)\exp(x/(j-1)^7)$, that is $\delta_jh_jh_{j-1}$. [[Euler.PacketPressureScale.badCost]] is a monomial cost with rate $b=1/8$, the Lean form of (5.15). The initial increment at stage $n$ is the bad cost plus $k_j^{-1/4}$, and `pressureIncrement` adds $2C_M$ times a fixed ratio times the good cost. Because each is a `SmallSeries` with total $\delta$, [[Euler.PacketInductionScales.Scales.initial_series]] bounds the initial increments by $2\delta$ and [[Euler.PacketInductionScales.Scales.pressure_series]] bounds the pressure increments by $3\delta$. With $\delta\le1/16$ this is $3/16<1$, the room left by the $+1$ in (5.5).

:::

![Semilog plot of minus log10 of three costs against the stage from J to J plus 6: the history and pressure cost starts near 10 to the 50 and rises to about 10 to the 158, the frequency remainder starts near 10 to the 33, and the one-sided Hessian cost near 10 to the 24, and all three rise in parallel straight lines. An open diamond at J minus 1, labelled with its value, marks the seed cost at 520.](assets/ch31-costs.png "The costs of §5.5 for J = 10⁹ and x₀ = 10⁵², plotted as −log₁₀ of each cost: the bad-interval cost b_j ≤ exp(−x_{j−1}/8) of (5.15) with the Lean rate of Euler.PacketPressureScale.badCost, the remainder k_j^(−1/4) = exp(−x_{j−1}/(4j²)), and the one-sided Hessian cost δ_jh_jh_{j−1} ≤ exp(−x_{j−1}/(2j³)) of (5.16). The open diamond is the seed cost x₀⁻¹⁰.")

In Figure 31.4 the height of a point is the number of decimal digits in the exponent of a cost. The seed diamond at $520$ is the one cost that is not astronomically small, and it is the largest single term in the sums.

### Coercivity

::: plain
The history problems that choose each packet need a coercivity inequality: over the time window, the pressure Hessian and the initial gradient must not overwhelm the kinetic term. The base window is so short, and the core ball so small, that this holds with room.
:::

Finally $S_{\rm base}\to0$ and $h_{J-1}r^3S_{\rm base}\to0$, so with a strict margin
$$
\frac{(K_B+1)S^2}{2}+B_eS+C_2B_cr^3S\le\frac12\qquad(0<S\le S_{\rm base}). \tag{5.17}
$$
This is the time and initial-data part of (3.11). The large core constant $B_c\approx C_Mx_0^{1000}$ is harmless because the core has volume of order $r^3=x_0^{-3000}$. None of these comparisons needs anything like $e^{P_j^c}\ll k_j$: the frequencies are exponential in $x_{j-1}/j^2$, but every coefficient bound is only polynomial in the scales.

::: details The terms of (5.17) and the Lean declaration

The three terms are the pressure Hessian, quadratic in $S$ like the displacement caused by a force, the initial gradient outside the core, and the initial gradient inside the core weighted by its volume $r^3$. With $x_0=10^{52}$, the first two terms are of size $10^{-51754}$ and $10^{-25877}$ times constants, and the third is $C_MC_2\cdot10^{52000}\cdot10^{-156000}\cdot10^{-25877}$, so in the example $B_cr^3S_{\rm base}\approx10^{-104000-25877}$.

The Lean left side is [[Euler.PacketBaseGuardScales.baseGuardCost]], evaluated at $S=S_{\rm base}$ with $B_c$ replaced by its cap $C_MX^{1000}+2$, and the `localized` field of `Scales` says it is at most $1/2$. Checking only at $S=S_{\rm base}$ is enough because every term of the left side increases with $S$.

:::

## The first packet

::: plain
The first packet sits on the base flow, starts at time zero, has no history interval, and is not amplified: its shear is present at full size from time zero. Its costs are therefore only polynomially small, which is why the seed cost $x_0^{-10}$ is so much larger than the others.
:::

I construct $U^{J-1}$ over $U^{J-2}=U_B$ on $[0,S_{\rm base}]$ by Proposition 3.1 with
$$
\ell=\ell_{J-1},\quad k=k_{J-1},\quad \delta=\delta_{J-1},\quad m_0=p,\quad v(0)=q,\quad \alpha=\delta_{J-1}h_{J-1}=x_0^{-10},\quad L=0.
$$
The amplitude makes the leading gradient increment $\alpha|m||v|/\delta$ equal $h_{J-1}$ at time zero, where $|m|=|v|=1$. Setting $L=0$ is possible because there is no history interval, so there is no boundary term in the mean inverse to control.

::: details Checking the packet hypotheses

The base initial bound holds everywhere, so the coercivity condition is used with $B_c=0$. The homogeneous propagator is bounded on this short interval and I take $g=1$. For large $x_0$ the support $|a|\le\ell_{J-1}/2$ lies where $\chi_B=1$, so $M_B(0,a)=L_B$ there and $m\cdot M_Bv=p\cdot L_Bq=1$ at time zero, since $L_Bq=p+x_0^{-2}n$ and $p\cdot n=0$. Along base particles $\dot M_B=-M_B^2-H_B$, and the base bounds keep $m\cdot M_Bv\ge1/2$ on $[0,S_{\rm base}]$, because $S_{\rm base}$ is far shorter than the time scale $1/K_B$ of the base flow.

Proposition 3.1 then gives a smooth odd solution $U^{J-1}$ with $\|M_{J-1}\|_\infty\le C_Mh_{J-1}$ and $\|H_{J-1}\|_\infty\le C_Hh_{J-1}$, which is the form $C_Hh_{J-1}h_{J-2}$ of (5.4) with $h_{J-2}=1$. The leading Hessian increment is a negative multiple of $m\otimes m$ where $f_\delta'\ge0$, and $f_\delta'\ge-C$ everywhere, so its upper-eigenvalue cost is at most $C\delta_{J-1}h_{J-1}+k_{J-1}^{-1/4}$. At time zero the mean coefficients and the forced coefficients vanish, and the primary oscillation sits in $|x|\le r/2$. So the exterior bound in (5.5) is unchanged, and inside the ball $B_c=C_Mh_{J-1}+2$ leaves a margin.

:::

At the origin the packet expansion gives
$$
M_{J-1}=M_B+h(t)\,q(t)p(t)^T+E(t),\qquad |E|\le k_{J-1}^{-1/4},\qquad h(t)=\frac{\alpha|m(t)||v(t)|}{\delta_{J-1}},
$$
with $h(0)=h_{J-1}$ and $h'/h=-(M_B)_{pp}-(M_B)_{qq}$. This is item 1 of the invariant at $j=J$, with parent $U^{J-1}$ and older solution $U^{J-2}=U_B$. At the activation time $t_{J-1}=0$ the base matrix gives exactly $a=1$ and $\beta x_{J-1}^2=1$, in the middle of the range $[1/2,2]$ of item 2. There is no history endpoint condition at stage $J$, and (3.16) supplies $K_h=k_{J-1}^{C_*}$. The shear $h(t)$ changes only at the rate of the base gradient, of size one, so over $[0,S_{\rm base}]$ it stays within a factor $1+O(S_{\rm base})$ of $h_{J-1}$.

::: details The Lean seed

The Lean seed uses the same values: spike $X^{-1010}$, shear $X^{1000}$, frequency $X^D$ and label constant $(X^D)^{80}$. The construction is [[Euler.BaseDatum.exists_firstPacketChoice]], and [[Euler.PacketInductionScales.Scales.firstStage]] packages it as `Stage S 0`, with time $0$, horizon $S_{\rm base}$ and tilt $\sigma^2X^2=1$. The first-packet guards `FirstScaleGuards J D X` collect the conditions on $X$ it needs: $r\le1/4$, $S_{\rm base}\le$ `initialTime`, the frequency conditions on $X^D$, the error [[Euler.BaseDatum.initialError]] $=(X^D)^{-1/4}\le1$, the pressure cost [[Euler.BaseDatum.initialPressureCost]] at most $1/4$, and the localized coercivity inequality.

:::

## The inductive step

Assume the invariant of §5.4 at stage $j\ge J$. I construct $U^j$ on $[0,S_j]$ with target gradient
$$
M_j(t_j,0)=M_{j-1}(t_j,0)+h_j\,q_2p_2^T+O(k_j^{-1/4}),
$$
where $p_2,q_2$ are the new frame of Claim 2 of Proposition 4.1, and then check the invariant at $j+1$. This formula has the shape of (4.3) with every index raised by one: the older gradient is now $M_{j-1}$, the shear is $h_j$, and the frame is $(p_2,q_2)$.

### Constructing U_j from U_{j-1}

Write $B(t)=M_{j-2}(t,0)$ for the older field at the origin, which oddness fixes. Set $t_0=t_{j-1}$, define $t_j,S_j$ by (5.8), and restrict $U^{j-1}$ to $[0,S_j]$. Proposition 4.1, with the parameters set before (5.8), supplies the ray $m$ and transverse velocity $v$. Its hypotheses are the invariant and §5.5. I choose the amplitude so that the leading gradient increment $\alpha|m||v|f_\delta'(0)=\alpha|m||v|/\delta$ at the origin equals $h_j$ at $t=t_j$:
$$
\alpha_j=\frac{\delta_jh_j}{|m(t_j,0)||v(t_j,0)|}. \tag{5.18}
$$
Because $|m||v|$ grows by the factor Proposition 4.1 provides between $t_{j-1}$ and $t_j$, the same $\alpha_j$ gives an increment smaller by about $e^{-bx_{j-1}}$ at activation, which is the suppression used in (5.15).

::: details Checking the hypotheses at stage j

The packet uses $\ell_j,k_j,\delta_j$ and $L=C_1B_c+1$. With $X$ the particle map of $U^{j-1}$ and $F(t,y)=D_aX(t,\ell_jy)$, the bound (3.16) with $K_h=k_{j-1}^{C_*}$ controls the coefficients, $F^{-1}=\operatorname{cof}(F)^T$ gives the inverse bounds, and (5.17) with the choice of $L$ gives coercivity. Claim 4 of Proposition 4.1 gives the propagator bound $P_j^cg(t)/g(s)$, $\sup\alpha_jg\le P_j^c$ and $\alpha_j\le P_j^ce^{-bx_{j-1}}$. Proposition 3.1 then gives an exact smooth odd solution $U^j$ on $[0,S_j]$ with particle-map bound (3.16) at frequency $k_j$.

:::

### Preserving the global and initial bounds

The new packet changes the gradient by about $h_j$ and the pressure Hessian by about $h_jh_{j-1}$, so (5.4) holds again with the new shear in place of the old. The upper bound on the pressure Hessian survives because the positive parts of the increments add up to less than the budget. At time zero the packet is still exponentially small, so the initial bounds barely move.

::: details Proof of the new bounds

For $\tau\ge1$ on the packet support, Claim 3 and (5.18) give $\alpha_j|m||v|\le C\delta_jh_j$. With $|f_{\delta_j}'|\le C\delta_j^{-1}$ and $\|M_{j-1}\|_\infty\le C_Mh_{j-1}$, (3.13) and (3.14) give
$$
\|M_j-M_{j-1}\|_\infty\le Ch_j+k_j^{-1/4},\qquad \|H_j-H_{j-1}\|_\infty\le CC_Mh_jh_{j-1}+k_j^{-1/4}.
$$
In (3.14) the matrix $m\otimes m/|m|^2$ is positive semidefinite, $\chi_1\ge0$ and $m\cdot M_{j-1}v>0$, so the leading Hessian increment is negative semidefinite where $f_{\delta_j}'\ge0$. Where $f'_{\delta_j}<0$, the bound $f'_{\delta_j}\ge-C$ gives
$$
\lambda_{\max}(H_j)\le\lambda_{\max}(H_{j-1})+CC_M\delta_jh_jh_{j-1}+k_j^{-1/4}.
$$
Before $\tau=1$ both increments are at most $C(1+C_M)b_j+k_j^{-1/4}$. Summing over $i\ge J$ and adding the seed increment stays below $1$, so $\lambda_{\max}(H_j)\le K_B+1$. At time zero, $\|M_j(0)-M_{j-1}(0)\|_\infty\le C(1+C_M)b_j+k_j^{-1/4}$, including $j=J$ where $t_0=\tau=0$, and the sum stays inside the margins of (5.5). These arguments use the exact pressure expansion (3.14), and the pressure is never assumed local.

The bounds (5.4) follow from the triangle inequality and the choice of $C_M,C_H$. For the gradient, $\|M_j\|\le\|M_{j-1}\|+Ch_j+k_j^{-1/4}\le C_Mh_{j-1}+Ch_j+1$, and $h_{j-1}\le\sqrt{h_j}/2$ by the shear separation, so the total is at most $C_Mh_j$ for the $C_M$ chosen earlier.

:::

### Transferring the frame and the activation conditions

The coupling is carried along and multiplied by a factor at every stage, so its relative changes must be summable, while the tilt is measured fresh from the new frame each time and needs no series. The compression estimate of Proposition 4.1 gives the sign condition for the next activation, and this closes the induction.

::: details Proof of the transfer

For $t\in[t_j,S_j]$ put $p_2=m/|m|$ and $q_2=v/|v|$ at the origin. Oddness of $U^{j-1}$ gives $X(t,0)=0$, so the origin has label $y=0$ and phase $0$, and $\chi_1(0)=1$, $f'_{\delta_j}(0)=\delta_j^{-1}$ turn (3.13) into
$$
M_j=M_{j-1}+h(t)\,q_2p_2^T+E_j,\qquad |E_j|\le k_j^{-1/4},\qquad h(t)=\frac{\alpha_j|m||v|}{\delta_j},\qquad h(t_j)=h_j.
$$
At stage $j+1$, $U^j$ is the parent and $U^{j-1}$ gives the older field, and $p_2,q_2$ satisfy (4.2) with $B=M_{j-1}$. The transfer formula (4.10) makes the relative changes in $a$ summable: they are at most a fixed multiple of $x_j^{-4}+\beta/x_j^2+\sqrt\beta/x_j^3+e_*\Theta^{40}$, which is at most $Cx_{j-1}^{-4}$ because $\beta\le2x_{j-1}^{-2}$ and $e_*\Theta^{60}\le x_{j-1}^{-10}$. Starting from $a=1$, the product of the ratios stays in $[1/2,2]$. The tilt is renewed directly, $\beta_{\rm new}x_j^2\in[1/2,2]$. For (4.7) at stage $j+1$, the compression estimate (4.11) and (5.14) give
$$
p_2\cdot M_{j-1}p_2\le-\frac{c\sqrt{h_{j-1}}}{x_{j-1}x_j}+C(G_*+E_*)<-1,
$$
and since $|E_j|<1$, the matrix $B=M_{j-1}(t_j,0)+E_j(t_j)$ has $B_{p_2p_2}<0$ and $\|B\|\le C_Mh_{j-1}+1$, which is at most $\zeta h_j$ by (5.14). This is the invariant at stage $j+1$.

The logarithm of the product of coupling ratios is at most the sum of the relative changes, $\sum_jCx_{j-1}^{-4}$. In the example the first term is $C\cdot10^{-208}$ and each later term is smaller by a factor of about $J^{-8}=10^{-72}$.

:::

::: details The Lean declarations

The Lean step [[EulerPacketInduction.Stage.successor]] uses [[EulerPacketInduction.Stage.forwardNext]] at $n=0$, where the activation time is zero, and [[EulerPacketInduction.Stage.joinedNext]] for $n\ge1$, where the packet has a positive history interval $[0,t_{j-1}]$ before activation. The theorem `stages_time` says that the activation time of stage $n+1$ is [[EulerPacketInduction.Stage.nextTime]] of stage $n$. For the chosen constants [[EulerPacketInduction.constructionScales]], a `Classical.choice` of `exists_scales`, the sequence is [[EulerPacketInduction.packets]]. The gradient at activation, [[EulerPacketInduction.Stage.activationGradient]], is bounded below by the shear through [[EulerPacketInduction.Stage.gradient_lower]], and [[EulerPacketInduction.packets_gradient_atTop]] says it tends to infinity. The sample values $J=10^9$ and $x_0=10^{52}$ are illustrations only, since the proof never evaluates the constants.

:::

Each $U^j$ is defined only on $[0,S_j]$, and these windows shrink to the limit of the $t_j$. The initial data of the $U^j$ differ by summable increments, so they converge. [The limiting datum](#/chapter/the-limiting-datum) shows that the solution from the limit datum must follow every $U^j$ long enough to inherit its growing gradient, and so cannot exist past the limit time.
