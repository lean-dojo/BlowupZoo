---
number: 30
slug: amplification-and-transfer
title: Amplification and transfer
summary: Proposition 4.1 of the Euler paper. A parent shear of strength h rotates the phase normal of a new packet from n toward p, and during that rotation the transverse velocity grows like cosh(τ/√2) for a scaled time of order β^(−1/2). I follow the paper as it chooses the activation velocity through a stationary history displacement, reduces the ray and velocity equations in a moving frame to a scalar equation (DV′)′ = 2(1 − βP₀)V, proves growth and direction bounds for it, transfers them to the exact system with a Θ²⁹ relative error, and reads off the pressure sign, the next frame, the compression and the size comparisons.
phases: [euler-transfer]
---

::: plain

The previous chapter turned any reasonable transverse velocity into an exact packet, and now I choose the velocity. The parent's {{c30.shear}} turns the packet's phase normal and stretches its velocity, and while the normal turns the velocity grows exponentially, by a factor like $e^{c x_{\rm prev}}$. At the target time the packet's gradient is again a shear, in a new frame that satisfies the same hypotheses as the old one, so the construction can repeat. Along the way the pressure increment gets the harmless sign. Everything reduces to one scalar second-order equation, and most of the work is showing that the true equations stay close to it in a relative sense.

:::

Proposition 3.1 turned a prescribed transverse velocity $v$ into an exact Euler solution with leading gradient $\alpha\delta^{-1}v\otimes m$, asking only for a propagator bound and a normalization $\alpha$ with $\sup\alpha g\le P^c$. The iteration needs three more things: a pressure increment of the right sign for §5, a new gradient that is a shear in a known frame so that the next stage can repeat the argument, and exponential smallness before activation so that the early contributions sum over all stages. Proposition 4.1 of the paper [@openai_euler] gives all three for a parent that is itself a shear, by the mechanism of [How Euler amplifies](#/chapter/how-euler-amplifies). In Lean, `Euler.PacketMovingFrame.PhysicalGeometryData` holds the hypotheses, `Euler.PacketMovingFrame.PhysicalGeometryConclusion` holds the claims, and [[Euler.PacketMovingFrame.PhysicalGeometryData.exists_geometry]] says that every data record admits growth profiles $F,Z$ for which all the conclusions hold. [Scales and iteration](#/chapter/scales-and-iteration) chains the stages.

## The parent field and the statement to be proved

::: plain

Two linear ordinary differential equations along a particle path, both driven by the parent's velocity gradient, carry the whole argument. One is for the {{c30.ray}}, which points across the wave crests of the packet, and one for the transverse velocity, which lies along them.

:::

I keep the particle map $X$ and the matrices $F=\nabla X$, $M$, $H$ from (3.5). A *ray* is a nonzero solution of $\dot m=-M^Tm$, the normal to a transported phase surface. A *transverse velocity* is a vector with $m\cdot v=0$ solving
$$
\dot v=-Mv+2m\,\frac{m\cdot Mv}{|m|^2}. \tag{4.1}
$$
The first term stretches and turns $v$ with the flow. The second points along $m$, and its coefficient is exactly what keeps $v$ transverse:
$$
\frac{d}{dt}(m\cdot v)=-M^Tm\cdot v+m\cdot\Big(-Mv+2m\frac{m\cdot Mv}{|m|^2}\Big)=-m\cdot Mv-m\cdot Mv+2\,m\cdot Mv=0 .
$$
The same number $m\cdot Mv$ is the pressure-Hessian coefficient of Proposition 3.1, which is why the sign condition (4.9) below is a statement about $m\cdot Mv$.

### The four hypotheses

::: plain

The parent's gradient at the origin is a large shear on top of an older, moderate gradient. The older gradient couples the frame directions with strength {{c30.coupling}} and tilts one of them with the small parameter {{c30.beta}}, and the tilt sets how long the growth lasts. All errors, collected in {{c30.estar}}, must be tiny compared with negative powers of the time horizon.

:::

The parent is a smooth odd Euler flow on $[0,S]$ with $0<S\le1$, a localization length $0<\ell\le1$, and an activation time $t_0\in[0,S)$.

**(i) Parent shear and frame.** Let $B(t)$ be the gradient at the origin of an older Euler solution. At stage $j$ it is the gradient of $U^{j-2}$ while $U^{j-1}$ is the parent. Normalizing a ray and a transverse velocity for $B$ gives orthonormal $p,q$, and I put $n=p\times q$. The normalization equations are
$$
\dot p=-B^Tp+B_{pp}\,p,\qquad \dot q=-Bq+2B_{pq}\,p+B_{qq}\,q. \tag{4.2}
$$
Each is the unnormalized equation plus the term that keeps the length equal to one, so $p$ and $q$ are the directions of the older packet with its growth divided out. On $[t_0,S]$ the parent gradient at the origin is
$$
M(t,0)=B(t)+h(t)\,q(t)p(t)^T+E(t),\qquad \|E\|\le E_*,\qquad h(t_0)=h_*,\qquad \frac{\dot h}{h}=-B_{pp}-B_{qq}. \tag{4.3}
$$
The rank-one term $hqp^T$ is the shear produced by the previous packet, and $h$ is its strength. I assume $\|B\|\le CG_*$ and $\|\dot B\|\le CG_*^2$ with $G_*\ge1$. Throughout, $h_*$ is enormous compared with $G_*$, so the shear dominates every other entry of $M$, but only in one slot.

::: details The normalization terms in (4.2) and the law for h in (4.3)

For $p$, the ray equation $\dot m=-B^Tm$ at $m=p$ has $p$-component $-p\cdot B^Tp=-B_{pp}$, and adding $B_{pp}\,p$ removes it. For $q$, (4.1) with $m=p$ reads $\dot v=-Bv+2p\,(p\cdot Bv)$, which at $v=q$ gives $-Bq+2B_{pq}\,p$, and the extra $B_{qq}\,q$ removes the stretching of the length.

The law for $h$ is not an extra assumption. If $h=c|m||v|$ for a ray and a transverse velocity of $B$, then $\frac{d}{dt}\log|m|=-p\cdot Bp=-B_{pp}$ and, because $m\cdot v=0$ kills the correction term, $\frac{d}{dt}\log|v|=-q\cdot Bq=-B_{qq}$. The form $h=c|m||v|$ is what (4.14) below hands to the next stage. The Lean statement is [[Euler.PacketMovingFrame.primaryShear_hasDerivWithinAt]] for [[Euler.PacketMovingFrame.primaryShear]] $c\|m\|\|v\|$. The frame itself is [[Euler.PacketMovingFrame.frame]], the triple $(p,q,p\times q)$, and [[Euler.PacketMovingFrame.frame_orthonormal]] checks that it is orthonormal when $p,q$ are.

:::

**(ii) Particle-map bounds.** A number $K_h\ge2$ bounds $X-{\rm id}$, $X_t$ and $X_{tt}$ as in (3.15). Sobolev embedding and $F^{-1}={\rm cof}(F)^T$ then give bounds $K_h^c$ for $F^{\pm1}$, $F_t$, $F_{tt}$, $M$, $H$ and their first label derivatives, with Gevrey multipliers $K_h^c(K_h^c)^j(j!)^2$.

**(iii) Scales.** Freeze the frame coefficients at activation and set
$$
a=B_{pq}(t_0)\in[\tfrac12,2],\quad \beta=\frac{B_{nq}(t_0)}{a},\quad \tfrac12\le\beta x_{\rm prev}^2\le2,\quad \varepsilon=\sqrt{a/h_*},\quad \tau=\frac{a(t-t_0)}{\varepsilon},\quad x=\sqrt\beta\,\tau. \tag{4.4}
$$
The tilt $\beta$ is small, of size $x_{\rm prev}^{-2}$, and it is the only thing that feeds the $n$ direction into the others. The hypothesis $\frac12\le\beta x_{\rm prev}^2\le2$ puts $\beta^{-1/2}$ between $x_{\rm prev}/\sqrt2$ and $\sqrt2\,x_{\rm prev}$, so an exponent $c\beta^{-1/2}$ is the same thing as an exponent $c'x_{\rm prev}$ with a slightly different constant. The parameter {{c30.eps}} is small because $h_*$ is huge. The time unit $\varepsilon/a=1/\sqrt{ah_*}$ is the inverse of the geometric mean of the shear rate $h_*$ and the coupling rate $a$, because the velocity grows by a relay: the shear moves its $p$-component into $q$ at rate $h$, and the coupling moves it back at rate about $2a$. The slower variable $x=\sqrt\beta\,\tau$ is time measured in units of how long the tilt takes to act.

The target is $x=x_{\rm tar}\ge2$, at physical time $t_{\rm tar}=t_0+\varepsilon x_{\rm tar}/(a\sqrt\beta)$. I work on $0\le\tau\le\Theta$ with $\Theta\ge2+\beta^{-1/2}+x_{\rm tar}/\sqrt\beta$, and require $t_{\rm tar}\le S\le t_{\rm tar}+(\varepsilon/a)\Theta^{-60}$. The accumulated error is
$$
e_*=C\Big(\varepsilon\Theta G_*^2+E_*+\frac{\ell K_h^c}{\varepsilon}\Big),\qquad e_*\Theta^{60}\le x_{\rm prev}^{-10}. \tag{4.5}
$$
The three terms are the drift of the older gradient and frame, the central error $E$, and the difference between the central label and a neighbor at distance $\ell$ after rescaling by $\varepsilon$. The power $60$ is a budget: the largest loss below is the $\Theta^{40}$ of (4.10), and (4.5) still leaves $e_*\Theta^{40}\le x_{\rm prev}^{-10}\Theta^{-20}$ there. In Lean, $\tau$ is [[Euler.PacketMovingFrame.scaledTime]], the map $t\mapsto(a/\varepsilon)(t-t_0)$, and the variable $\sigma$ with $\sigma^2=\beta$ replaces $\sqrt\beta$ throughout.

::: details The running example

Take $\beta=1/100$. Then $x_{\rm prev}$ lies between $\sqrt{50}\approx7.1$ and $\sqrt{200}\approx14.1$, the target $x_{\rm tar}=2$ sits at $\tau_{\rm tar}=20$, and $\Theta\ge2+10+20=32$. With $\Theta=32$ and $x_{\rm prev}=10$ the smallness condition asks $e_*\le 32^{-60}\cdot 10^{-10}\approx 10^{-100}$. Such a margin is available only because every term of $e_*$ is a negative power of the enormous scales chosen in [Scales and iteration](#/chapter/scales-and-iteration).

:::

**(iv) History and activation (when $t_0>0$).** On $[0,t_0]$ I assume $H\le K_+I$, the packet coercivity (3.11), and
$$
\|M\|_\infty\le C_Mh_*,\qquad \|H\|_\infty\le C_Hh_*h_{\rm old},\qquad 1\le h_{\rm old}\le h_*,\qquad t_0^{-1}\le h_*. \tag{4.6}
$$
At activation write $\mathcal B=B(t_0)+E(t_0)$ and require
$$
\mathcal B_{pp}<0,\qquad \|\mathcal B\|\le\zeta h_*, \tag{4.7}
$$
with $\zeta$ small in terms of $C_M,C_H$. The first condition is compression of the old normal, and (4.11) of the previous stage supplies it. Put $m_0=F(t_0,0)^Tn(t_0)/|F(t_0,0)^Tn(t_0)|$ and $m=F^{-T}m_0$. Then $m(t_0,0)$ is a positive multiple of $n(t_0)$, so the central transverse velocity at activation lies in ${\rm span}\{p(t_0),q(t_0)\}$. The Lean choice of initial ray is [[Euler.PacketMovingFrame.activationDirection]]. The ray starts along $n$, which neither the shear nor the coupling $a$ touches, and the tilt $\beta$ gets it moving.

### Proposition 4.1

**Proposition 4.1.** *For every parent satisfying (i) to (iv) there is a primary transverse velocity $v$ with the following properties. When $t_0>0$ it is the velocity $FR_\perp\xi_t$ of a stationary history displacement with $\xi(0)=0$ and a constant endpoint $\xi(t_0)=\xi_T$.*

1. *Activation data and pressure sign.*
$$
v_q(t_0,0)=1,\qquad -C\le v_p(t_0,0)\le0, \tag{4.8}
$$
*and on every label $|y|\le1/2$,*
$$
m\cdot Mv>0\qquad(\tau\ge1). \tag{4.9}
$$
2. *Frame transfer and compression. At $(t_{\rm tar},0)$ set $p_2=m/|m|$, $q_2=v/|v|$, $n_2=p_2\times q_2$, $a_2=p_2\cdot Mq_2$ and $\beta_2=(n_2\cdot Mq_2)/a_2$. Then*
$$
\frac{a_2}{a}=1+O\Big(x_{\rm tar}^{-4}+\frac{\beta}{x_{\rm tar}^2}+\frac{\sqrt\beta}{x_{\rm tar}^3}+e_*\Theta^{40}\Big),\qquad \beta_2x_{\rm tar}^2=1+O\big(\sqrt\beta+x_{\rm tar}^{-4}+e_*\Theta^{40}\big), \tag{4.10}
$$
$$
p_2\cdot Mp_2\le-\frac{c\sqrt{h_*}}{x_{\rm prev}x_{\rm tar}}+C(G_*+E_*). \tag{4.11}
$$
3. *Relative sizes. With $A_{\rm tar}=|m(t_{\rm tar},0)||v(t_{\rm tar},0)|$, the ratio satisfies $|m||v|/A_{\rm tar}\le C$ for $\tau\ge1$ on the packet support, while on the history interval and for $0\le\tau<1$*
$$
\frac{|m||v|}{A_{\rm tar}}\le K_h^c\Theta^c\varepsilon^{-c}\exp(-bx_{\rm prev}). \tag{4.12}
$$
4. *Propagator and normalization. There is a positive $g$ with $g(t_0)=1$ such that the transverse solution map $a_\perp(s)\mapsto a_\perp(t)$ has norm at most $P^cg(t)/g(s)$ for $t_0\le s\le t\le S$. For any child shear $h_{\rm child}$, the amplitude*
$$
\alpha=\frac{\delta h_{\rm child}}{A_{\rm tar}} \tag{4.13}
$$
*satisfies $\alpha\le P^ce^{-bx_{\rm prev}}$ and $\sup\alpha g\le P^c$.*

Claim 2 closes the loop. (4.10) says the new frame satisfies (iii) with $x_{\rm tar}$ in place of $x_{\rm prev}$, since $\beta_2x_{\rm tar}^2\approx1$ lies in $[\frac12,2]$, and (4.11) gives the compression condition (4.7), because the negative term grows like $\sqrt{h_*}$ and beats the moderate $G_*+E_*$. Claims 3 and 4 are the quantitative input of Proposition 3.1 and of the summation in the next chapter.

At the central label the phase vanishes, $\chi_1(0)=1$ and $f_\delta'(0)=\delta^{-1}$. So at $t_{\rm tar}$ the leading gradient increment of (3.13) is
$$
\alpha\delta^{-1}v\otimes m=\frac{h_{\rm child}}{|m||v|}\,v\otimes m=h_{\rm child}\,q_2p_2^T. \tag{4.14}
$$
The middle step is (4.13) with $A_{\rm tar}=|m||v|$ at the target. This is (4.3) for the next stage, with $(p_2,q_2)$ in place of $(p,q)$, so $\alpha$ is there to give the new shear the strength $h_{\rm child}$, and it is exponentially small because $A_{\rm tar}$ is exponentially large. On the interval of (4.9), the matrix $-2\alpha\chi_1(m\cdot Mv)(m\otimes m)/|m|^2$ multiplying $f_\delta'$ in (3.14) is negative semidefinite.

::: details The Lean conclusion record

The Lean conclusion record lists these claims with numbers in place of $C$ and $c$. Its `state_error` field carries the constant $4\cdot10^8e\Theta^{29}$, `target_growth` reads $s_0e^{1/(4\sigma)}\le4\Theta A_{\rm tar}$, `horizon_size` bounds $|m||v|$ by $64e^6A_{\rm tar}$ for $\tau\ge1$, and `tangent_propagator` takes $P=560\Theta^{10}/\varepsilon$. The frame transfer (4.10) is [[Euler.PacketMovingFrame.PhysicalGeometryConclusion.next_frame]]:
$$
\Big|\frac{a_2}{a}-1\Big|\le y^4+\sigma^2y^2+8\sigma y^3+3\cdot10^7Ke\Theta^{40},\qquad |x_{\rm tar}^2\beta_2-1|\le1500\sigma+3\cdot10^7Ke\Theta^{40},
$$
with $y=1/x_{\rm tar}$ and $K$ equal to [[Euler.PacketMovingFrame.neighborStabilityConstant]], which is $4\cdot10^8/0.625739\approx6.4\cdot10^8$.

:::

## Choosing the velocity at the activation time

The first task is (4.8). Before $t_0$ the velocity must be a stationary history displacement in the sense of §3.2 with only its endpoint free. I want a terminal velocity with $q$-component strictly positive and $p$-component at most zero, which makes the initial slope $\lambda$ in (4.16) nonnegative, as every growth lemma below assumes.

Define $s_0>0$ by $m(t_0,0)=s_0n$. The bounds for $F^{\pm1}$ give $s_0+s_0^{-1}\le K_h^c$. For an endpoint $Y\in n(t_0)^\perp$ consider paths with $m\cdot\eta=0$, $\eta(0)=0$, $\eta(t_0)=Y$, and the action
$$
\mathcal E(\eta)=\int_0^{t_0}\big(|\eta_t|^2-H\eta\cdot\eta\big)\,dt .
$$
The constrained variational equation (3.27) produces the stationary path $\eta^Y$. The difference $\zeta$ of two such paths has $\zeta(0)=\zeta(t_0)=0$, so $\int|\zeta|^2\le(t_0/2)^2\int|\zeta_t|^2$, and with the coercivity (3.11) this gives $\mathcal E(\zeta)\ge\frac12\int|\zeta_t|^2$. Since $\mathcal E$ is quadratic and $\eta^Y$ is stationary, $\mathcal E(\eta^Y+\zeta)=\mathcal E(\eta^Y)+\mathcal E(\zeta)$, so $\eta^Y$ is the minimizer.

### The endpoint map

Let $\Lambda Y={\rm proj}_{n^\perp}\eta^Y_t(t_0)$ be the terminal velocity of the stationary path. It is symmetric and satisfies $0\le\Lambda\le C_0h_*I$, by comparison with a trial path that stays at zero and rises linearly at the end.

::: details Proof that the endpoint map is bounded

Integration by parts against the stationary equation gives
$$
Y\cdot\Lambda Z=\int_0^{t_0}\big(\eta^Y_t\cdot\eta^Z_t-H\eta^Y\cdot\eta^Z\big)\,dt=Z\cdot\Lambda Y,
$$
so $\Lambda$ is symmetric and $\mathcal E(\eta^Y)=Y\cdot\Lambda Y\ge0$. For an upper bound, set $L_0=t_0^{-1}+\|M\|_\infty+\|H\|_\infty^{1/2}+1$ and compare with the path that vanishes until $t_0-L_0^{-1}$ and then rises linearly, $L_0(t-t_0+L_0^{-1})\,{\rm proj}_{m(t)^\perp}Y$. It stays transverse and has the right endpoints. Its action is at most $C(L_0+\|M\|^2_\infty/L_0+\|H\|_\infty/L_0)|Y|^2$, and (4.6) makes this $\le C_0h_*|Y|^2$. Minimality then gives
$$
0\le\Lambda\le C_0h_*I .
$$
In Lean the resulting endpoint-energy bound carries the explicit constant [[Euler.TransverseActivationSelection.activationConstant]], $4+64C_M^2+2C_H$.

:::

### Two cases

Write the trial displacement as $\eta=FR_\perp\xi$. Its primary velocity is $w=\eta_t-M\eta=FR_\perp\xi_t$, and [[Euler.TransverseActivationSelection.corrected_velocity_tangent]] checks that $w$ stays perpendicular to $m$. At $t_0$, $\eta=Y$ and $\eta_t=\Lambda Y$ on $n^\perp$, while $M(t_0)=\mathcal B+h_*qp^T$. Put $b=\Lambda_{pq}$, $d=\Lambda_{qq}$ and $u=\Lambda_{pp}-\mathcal B_{pp}$, which is positive because $\Lambda_{pp}\ge0>\mathcal B_{pp}$. In the $(p,q)$ basis,
$$
\begin{pmatrix}w_p\\ w_q\end{pmatrix}=\begin{pmatrix}u&b-\mathcal B_{pq}\\ b-h_*-\mathcal B_{qp}&d-\mathcal B_{qq}\end{pmatrix}\begin{pmatrix}Y_p\\ Y_q\end{pmatrix}.
$$
The large entry $-h_*$ in the lower left is the shear: a displacement along $p$ produces velocity along $q$. The compression hypothesis $\mathcal B_{pp}<0$ of (4.7) makes the upper-left entry $u$ strictly positive even if $\Lambda_{pp}=0$. According to whether $b\le h_*/2$ or not, one of two explicit endpoints gives a velocity with nonpositive $p$-component and $w_q$ comparable to $h_*$. Dividing by $w_q(t_0)$ gives (4.8) with $|Y|\le C/h_*$.

::: details The two cases in detail

*If $b\le h_*/2$,* take $Y=-p$. Then $w_p=-u\le0$ and $w_q=h_*+\mathcal B_{qp}-b\ge h_*-\zeta h_*-h_*/2\ge h_*/3$. The last inequality needs $\zeta\le1/6$.

*If $b>h_*/2$,* positive semidefiniteness of $\Lambda$ gives $\Lambda_{pp}\ge b^2/\Lambda_{qq}\ge h_*/(4C_0)$, so $u$ is comparable to $h_*$. Take $Y=q-(b-\mathcal B_{pq})p/u$, which makes $w_p=0$ by construction. The $q$-component is
$$
w_q=\Big(d-\frac{b^2}{u}\Big)-\mathcal B_{qq}+\frac{b^2-(b-h_*-\mathcal B_{qp})(b-\mathcal B_{pq})}{u}.
$$
The first bracket is nonnegative since $u\ge\Lambda_{pp}$ and $\Lambda_{pp}\Lambda_{qq}\ge b^2$. The numerator of the last term expands to $bh_*+b(\mathcal B_{pq}+\mathcal B_{qp})-h_*\mathcal B_{pq}-\mathcal B_{qp}\mathcal B_{pq}\ge h_*^2/2-C(C_0+1)\zeta h_*^2$. Dividing by $u\le(C_0+\zeta)h_*$ gives $w_q\ge ch_*$ once $\zeta$ is fixed small.

In both cases I divide $\eta$, $Y$ and $w$ by $w_q(t_0)$. At the central label the paper chooses $\xi_T=R_\perp^TF(t_0,0)^{-1}Y$, which returns $\eta(t_0,0)=Y$ because $m_0\cdot F^{-1}Y=m\cdot Y=0$.

:::

::: details The Lean constants

The Lean version, [[Euler.TransverseActivationSelection.exists_activation_endpoint]], ends with the numbers
$$
\langle w(T),q\rangle=1,\qquad -8(A+1)\le\langle w(T),p\rangle\le0,\qquad \|Y\|\le\frac{8(A+1)}{h},\qquad A=4+64C_M^2+2C_H,
$$
under $16(A+1)\zeta\le1$. [[Euler.PacketActivationHistory.exists_activated_primary]] repackages this in scaled variables: the ray at the center is $(0,0,1)$ and the velocity is $(-\lambda,1)$ with $0\le\lambda\le8(K+1)/\varepsilon$. [[Euler.PacketActivationHistory.history_eq_stationary_of_terminal]] identifies the packet label velocity with the stationary corrected velocity on the whole history interval, once the endpoint matches.

:::

### Neighboring labels

At labels near the centre I use the same endpoint coordinates, and coercivity makes the history velocity bounded and Lipschitz in the label.

::: details Estimates at neighbouring labels

At a neighboring label $a$ I prescribe the same coordinate endpoint $\xi_T$. Subtracting the linear interpolation, $\tilde\xi=\xi-t\xi_T/t_0$ has zero endpoints, and coercivity gives $\|\xi_t\|_{L^2}\le K_h^c$. Subtracting the equations at two labels, and using the time Sobolev inequality with (3.28) for $\xi_{tt}$, gives
$$
\sup_{[0,t_0]}|v|\le K_h^c,\qquad \sup_{[0,t_0]}|v(t,a_1)-v(t,a_2)|\le K_h^c|a_1-a_2| .
$$
The localized coefficient of the packet is $A_1=\alpha\chi_1vf_\delta$. Multiplying the history displacement by the time-independent factor $\alpha\chi_1f_\delta$ preserves (3.27), which contains no spatial or angular derivatives.

:::

## The rotating frame and the leading equations

::: plain

The frame of the old gradient rotates in time, so writing the ray and the velocity in it adds the rotation rate to the equations. After an uneven scaling that removes the huge shear rate, the equations have an exactly solvable ideal part, in which the ray turns from $n$ toward $p$.

:::

Let $R_f$ have columns $(p,q,n)$ and $S_f=R_f^T\dot R_f$. Differentiating (4.2) gives the antisymmetric matrix with
$$
(S_f)_{12}=B_{pq},\qquad (S_f)_{13}=B_{pn},\qquad (S_f)_{32}=-B_{nq}.
$$
I use this central frame at every packet label $|y|\le1/2$. At physical label $\ell y$ the parent gradient differs from $B+hqp^T$ by at most $E_*+\ell K_h^c$. The frame components $\hat m=R_f^Tm$, $\hat v=R_f^Tv$ and $\hat M=R_f^TMR_f$ satisfy
$$
\dot{\hat m}=-(\hat M-S_f)^T\hat m,\qquad \dot{\hat v}=-(\hat M+S_f)\hat v+2\hat m\frac{\hat m\cdot\hat M\hat v}{|\hat m|^2}. \tag{4.15}
$$
In Lean the frame matrix is [[Euler.PacketMovingFrame.frameMatrix]], $B_{ij}=\langle f_i,Bf_j\rangle$, and its time derivative along (4.2) is [[Euler.PacketMovingFrame.frameRate]].

### Scaled components

The shear is large, of size $h_*=a/\varepsilon^2$, and the other entries are $O(G_*)$. To see all of them at unit size I scale the components unevenly:
$$
m/s_0=(P,\ \varepsilon Q,\ N),\qquad v=(\varepsilon U,\ V,\ \varepsilon W). \tag{4.16}
$$
Transversality reads $PU+QV+NW=0$. At $\tau=0$ and the central label, $(P,Q,N)=(0,0,1)$ and $(U,V)=(-\lambda,1)$ with $0\le\lambda\le C/\varepsilon$. At neighbors the five components differ from these by at most $\ell K_h^c/\varepsilon$. The Lean scaled components are [[Euler.PacketMovingFrame.scaledRay]] and [[Euler.PacketMovingFrame.scaledVelocity]], and [[Euler.PacketMovingFrame.scaledRay_hasDerivWithinAt]] is the scaled ray equation.

The factor $\varepsilon$ goes on the components the shear would otherwise amplify: a ray $q$-component of size $\varepsilon$ feeds the $p$-component at rate $h\varepsilon$, which in the time unit $\varepsilon/a$ is $h\varepsilon^2/a=1$.

### The ideal ray

With $'=d/d\tau$, the leading ray system and its solution are
$$
P'=-Q,\quad Q'=-2\beta N,\quad N'=0;\qquad P_0=\beta\tau^2=x^2,\quad Q_0=-2\beta\tau,\quad N_0=1. \tag{4.17}
$$
The system is triangular: $N$ stays at $1$, the tilt makes $Q$ decrease linearly at rate $2\beta$, and the shear makes $P=-\int Q$ grow quadratically. The time $x=\sqrt\beta\,\tau$ appears because $P_0$ reaches $1$, the size of $N_0$, exactly when $x=1$.

::: details Why the exact ray stays close to the ideal ray

The coefficient $-1$ in $P'$ is the shear: $\varepsilon^2h/a=1+O(\varepsilon\Theta G_*)$. The coefficient $-2\beta$ in $Q'$ is $(M-S_f)_{32}=2B_{nq}+O(E_*+\ell K_h^c)$ divided by $a$. Every other scaled coefficient carries an error or a factor $\varepsilon G_*$. So the exact ray system differs entrywise from (4.17) by at most $Ce_*$. The ideal propagator is triangular with norm $C\Theta^2$, and $|Z_0|\le C\Theta^2$ for $Z_0=(P_0,Q_0,1)$. Duhamel's formula bounds $\sup|Z-Z_0|$ by $Ce_*\Theta^5+Ce_*\Theta^3\sup|Z-Z_0|$, and $e_*\Theta^3\ll1$ absorbs the last term:
$$
|P-P_0|+|Q-Q_0|+|N-1|\le Ce_*\Theta^5,\qquad N\ge\tfrac12. \tag{4.18}
$$
In Lean this is the `ray_control` field of the conclusion, with $C=800$.

:::

The unit ray projected to the $(p,n)$ plane is $(x^2p+n)/\sqrt{1+x^4}$, and its $q$-component carries the factor $\varepsilon$. At the target $x=2$ it has turned to within $\arctan(1/4)\approx14^\circ$ of $p$, which makes $p_2=m/|m|$ nearly the old $p$ and gives $a_2\approx a$ in (4.10).

![Left: a quarter circle in the p, n plane with the unit ray moving from n toward p, marked at x equal to 0, 1 and 2, with an arrow at x equal to 1.5. Right: semilog plot of the transverse amplitude V against x from 0 to 2.4 for lambda 0 and 2, both rising from 1 to about 10 to the 8, with the dotted curve cosh of tau over root 2 below them up to x equal to 1.](assets/ch30-ideal-ray.png "Left: the ideal ray (4.17) projected onto the moving (p, n) plane and normalized, (x²p + n)/√(1 + x⁴), shown at x = 1.5, with the activation x = 0, the end of the growth interval x = 1, and the target x = 2 marked. Right: the ideal amplitude V_λ solving (4.21) for β = 1/100 (so x_prev ≈ 10) and λ = 0, 2, against the lower bound cosh(τ/√2) of the argument for (4.22) below, valid for x ≤ 1.")

In Figure 30.1 the amplitude grows at a steady exponential rate before $x=1$ and bends over afterwards, and the two solid curves stay parallel, so the initial slope only changes the amplitude by a fixed factor.

![Animation of the ideal ray turning from n toward p while the transverse amplitude grows.](assets/ch30-ideal-ray.gif "Animation of Figure 30.1. The scaled time x runs from 0 to 2.4. The ray on the left turns from n toward p, and the marker on the right follows V_λ. Almost all of the growth happens before x = 1, while the ray is still far from p.")

### The velocity system

::: plain

With the ray known, the velocity equations reduce to one second-order scalar equation for the transverse amplitude. Its growth is exponential while the scaled time {{c30.x}} is at most one, and after that the growing coefficient $D$ slows it down.

:::

::: details Estimates (4.19) and the reduction to the ideal system (4.20)

Transversality gives the third component, $W=-(PU+QV)/N$. Put $D_a=|m|^2/s_0^2=P^2+\varepsilon^2Q^2+N^2$ and $J=m\cdot Mv/(s_0a)$, whose sign is the pressure sign. For any $(U,V)$,
$$
|W|\le C\Theta^2(|U|+|V|),\qquad |D_a-(1+P_0^2)|\le Ce_*\Theta^7,\qquad |J-[(P_0+\beta)V+Q_0U]|\le Ce_*\Theta^5(|U|+|V|). \tag{4.19}
$$
The three leading contributions to $J$ are $PB_{pq}V/a$, $(h\varepsilon^2/a)QU$ and $NB_{nq}V/a$, which give $P_0V$, $Q_0U$ and $\beta V$. In (4.15), $-(M+S_f)v$ contributes $-2V$ to $U'$ (one $B_{pq}=a$ from $M$ and one from the frame rotation $S_f$), and the term parallel to $m$ contributes $2PJ/D_a$. The main term in $V'$ is $-U$, and it is the shear: $(Mv)_q=h\varepsilon U$, and $h\varepsilon^2/a\approx1$. Using $D_a\ge1/4$, which follows from $N\ge\frac12$ in (4.18), the exact coefficient matrix for $(U,V)$ differs by at most $Ce_*\Theta^{12}$ from that of the ideal system (4.20).

:::

Up to these errors the velocity equations are the ideal system
$$
U'=-2V+\frac{2P_0[(P_0+\beta)V+Q_0U]}{1+P_0^2},\qquad V'=-U. \tag{4.20}
$$
Here $V'=-U$ is the shear, $-2V$ is the coupling feeding $q$ back into $p$, and the last term keeps the velocity transverse. Set $D=1+P_0^2$, so $D'=2P_0P_0'=-2P_0Q_0$. From $V'=-U$,
$$
(DV')'=-D'U-DU'=2P_0Q_0U+2DV-2P_0(P_0+\beta)V-2P_0Q_0U=2\big(1+P_0^2-P_0^2-\beta P_0\big)V,
$$
that is,
$$
(DV')'=2(1-\beta P_0)V,\qquad D=1+\beta^2\tau^4. \tag{4.21}
$$
The $U$ terms cancel exactly. This is a particle with a time-dependent mass $D$ and a repulsive spring constant $2(1-\beta P_0)$. While $D\approx1$ the solution grows like $e^{\sqrt2\,\tau}$ or at least like $\cosh(\tau/\sqrt2)$, and once $D$ is large the effective rate $\sqrt{2(1-\beta P_0)/D}$ is small.

::: details Where the growth happens

With $D=1+x^4$ this local rate is about $\sqrt2/x^2$ for large $x$. Since $d\tau=dx/\sqrt\beta$ by (4.4), the exponent collected after $x=1$ is about $\beta^{-1/2}\int_1^\infty\sqrt2\,x^{-2}\,dx=\sqrt{2/\beta}$. It is finite, and of the same order $\beta^{-1/2}$ as the exponent collected before $x=1$. For $\beta=1/100$, $\log V_0$ is $12.25$ at $\tau=10$ and $17.80$ at $\tau=20$, so roughly two thirds of the exponent at the target $x=2$ is collected before $x=1$.

:::

Every Lean lemma about (4.21) has a name beginning with scalarODE and takes as hypotheses $V$ with derivative $V_1$ and the flux identity for $(1+(\beta s^2)^2)V_1$. [[Euler.PacketExistence.scalarODE_exists_global]] shows that global solutions exist for all real initial data when $0\le\beta\le1$.

## Growth of the ideal velocity

Let $V_\lambda$ solve (4.21) with $V_\lambda(0)=1$ and $V_\lambda'(0)=\lambda\ge0$, so that $U_\lambda=-V_\lambda'$. The scaled slope $\lambda$ can be as large as order $1/\varepsilon$, because $v_p=\varepsilon U$ in (4.16) and $v_p$ is only known to be bounded, so every growth statement below has to be uniform in $\lambda\ge0$.

### Amplification up to x = 1

::: plain

Up to $x=1$ the amplitude grows at least like a hyperbolic cosine for a scaled time of length one over the square root of the tilt. That is the exponential factor of the construction.

:::

For $0\le x\le1$, $\beta P_0=\beta x^2\le\beta$, so the right side of (4.21) is positive while $V_\lambda>0$. Integrating preserves positivity and monotonicity. The region lasts for scaled time $\beta^{-1/2}$, and on it $D\le2$ and $2(1-\beta P_0)\ge1$. So $(DV')'\ge V$, and integrating once gives $DV'\ge\lambda+\int_0^\tau V$, hence $V'\ge\frac12(\lambda+\int_0^\tau V)$. Integrating again,
$$
V_\lambda(\tau)\ge1+\frac\lambda2\tau+\frac12\int_0^\tau(\tau-s)V_\lambda(s)\,ds\ge\cosh(\tau/\sqrt2),
$$
where the second inequality follows by iterating the positive kernel: $Y=\cosh(\tau/\sqrt2)$ satisfies $Y=1+\frac12\int_0^\tau(\tau-s)Y\,ds$ exactly, because $Y''=Y/2$. Hence
$$
V_\lambda(x=1)\ge\exp(b_0/\sqrt\beta). \tag{4.22}
$$
At $x=1$ the cosh bound is $\cosh(1/\sqrt{2\beta})$, so any constant $b_0$ below $1/\sqrt2$ works once $\beta$ is small enough to absorb the factor $\frac12$ in $\cosh y\ge e^y/2$.

::: details The Lean growth bounds

Lean proves the scalar estimates of this section and the next two from one change of variables, without the comparison on $x\le1$ above, the reciprocal variable of the next section or the integral of the reduction of order. Write $\varepsilon^2=\beta$ and $D=1+\varepsilon^4\tau^4$, and put

$$
m=D^{1/4},\qquad w=mV,\qquad p=\frac{DV'+\varepsilon^4\tau^3V}{m}.
$$

Then (4.21) is the planar system

$$
w'=\rho\,p,\qquad p'=\rho\,\kappa\,w,\qquad \rho=D^{-1/2},\qquad \kappa=2+\frac{\varepsilon^4\tau^2}{1+\varepsilon^4\tau^4},
$$

which is [[Euler.PacketGrowth.solves_normalForm]]. In the clock $\theta(\tau)=\int_0^\tau D^{-1/2}$ it reads $w_{\theta\theta}=\kappa w$, with $2\le\kappa\le2+\varepsilon^2/2$ on the whole half line $\tau\ge0$ ([[Euler.PacketGrowth.two_le_stiffness]], [[Euler.PacketGrowth.stiffness_le]]) and $\theta\le3/\varepsilon$ ([[Euler.PacketGrowth.clock_le_three_div]]). So $w$ is compared with the solutions $\cosh$ and $\sinh$ of the two equations with the constant coefficients $2$ and $2+\varepsilon^2/2$. The comparison theorems are those of LeanPDE for such systems, in the namespace `PDE.Analysis.ODE.Sturm`. They cover every planar system of this form with $\rho\ge0$, and rest on one fact: the Wronskian of two solutions with nonnegative amplitudes and ordered coefficients is nondecreasing.

For every initial slope $V_1(0)\ge0$ this gives the growth in three statements. [[Euler.PacketGrowth.scalarODE_global_positive]] says that $V>0$ for all $\tau\ge0$ and every real $\varepsilon$, with no restriction to $x\le1$. [[Euler.PacketGrowth.scalarODE_size_monotoneOn]] says that $\sqrt D\,V$ is nondecreasing on $\tau\ge0$. [[Euler.PacketGrowth.scalarODE_exp_le]] is the amplification (4.22) with $b_0=1/4$, in the form $\exp(1/(4\varepsilon))\le\varepsilon T\,V(T)$ for every $T\ge1/\varepsilon$ and $0<\varepsilon\le1/4$. Its proof uses that $w$ dominates $\cosh(\sqrt2\,\theta)$ and that $\theta(T)\ge7/(10\varepsilon)$.

The original Lean proof followed the paper, with the pointwise bound $\cosh(t/\sqrt2)\le V(t)$ for $x\le1$ as `Euler.PacketGrowth.scalarODE_cosh_lower`. It is kept in the library `EulerOriginal`, in `Euler/Original/Amplification/Growth/Ideal.lean`.

For $\beta=1/100$ the three numbers at $x=1$ ($\tau=10$) are
$$
e^{1/(4\sqrt\beta)}=e^{2.5}\approx12.2,\qquad \cosh(10/\sqrt2)\approx589,\qquad V_0(10)\approx2.09\cdot10^5 .
$$
The Lean constant is wasteful by four orders of magnitude, which does not matter because the iteration only uses that the exponent is a fixed multiple of $x_{\rm prev}$.

:::

The logarithmic derivative $l=V_\lambda'/V_\lambda$ satisfies $l(\tau)\le\sqrt2\coth(\sqrt2\tau)$ for every $\lambda$, so the initial slope, however large, has been forgotten by $\tau=1$.

::: details Why the initial slope is forgotten

On this interval $l\ge0$ and $l'\le2-l^2$, because $l'=V''/V-l^2$ and $V''\le2V$ when $D\ge1$, $D'\ge0$ and $2(1-\beta P_0)\le2$. The function $L(\tau)=\sqrt2\coth(\sqrt2\tau)$ solves $L'=2-L^2$ and is $+\infty$ at $\tau=0$, so it lies above $l$ for any finite initial slope $\lambda$. At $\tau=1$ this reads $l\le1.59$. For $\beta=1/100$, at $\tau=10$ ($x=1$) the slopes $0$, $2$ and $100$ all give $l=0.9512$ to ten digits.

:::

### Direction up to the target

::: plain

After the scaled time passes one the amplitude stops growing exponentially but does not collapse, and the ratio of the two velocity components settles to a value that does not depend on the initial slope. This fixed ratio is what makes the next frame predictable.

:::

::: details The reciprocal variable and the Riccati equation

In the variable $x$, $\mathcal V(x)=V_\lambda(x/\sqrt\beta)$ satisfies $((1+x^4)\mathcal V_x)_x=(2/\beta-2x^2)\mathcal V$, whose coefficient changes sign at $x=\beta^{-1/2}$. The reciprocal variable $\rho=1/x$ and $f(\rho)=\mathcal V(1/\rho)/\rho$ turn it into
$$
\big((1+\rho^4)f_\rho\big)_\rho=(2/\beta-2\rho^2)f,
$$
whose coefficient is positive on $\rho\le1$. Since $f(1)>0$ and $f_\rho(1)=-\mathcal V(1)-\mathcal V_x(1)<0$, integrating backward from $\rho=1$ keeps $f_\rho<0$ and $f>0$. So $x\mathcal V(x)=f(1/x)$ is increasing.

The direction ratio is $U_\lambda/V_\lambda=-\sqrt\beta\,\mathcal V_x/\mathcal V$. With
$$
z=-\sqrt\beta f_\rho/f,\qquad \mu(\rho)=\sqrt{\frac{2-2\beta\rho^2}{1+\rho^4}},
$$
logarithmic differentiation gives the Riccati equation, integrated backward from $\rho=1$,
$$
-\sqrt\beta\,z_\rho=\mu^2-z^2+\sqrt\beta\frac{4\rho^3}{1+\rho^4}z. \tag{4.23}
$$
Differentiating $\log\mathcal V(x)=\log f(1/x)-\log x$ gives the formula $\sqrt\beta/x-z/x^2$ for $r_\lambda$ when $x\ge1$ in (4.24).

Lean proves the direction estimate in the normal form of the previous section, where $z=R/\sqrt{1+\rho^4}+\sqrt\beta\,\rho^3/(1+\rho^4)$ with $R=p/w$. The two sided direction bound of the comparison pins $R$ between $\sqrt2\,(1-\sqrt\beta)/(1+\sqrt\beta)$ and $\sqrt{2+\beta/2}\,(1+\sqrt\beta)/(1-\sqrt\beta)$ for $x\ge1$, which is [[Euler.PacketGrowth.normalForm_direction]]. [[Euler.PacketGrowth.scalarODE_direction]] states the result for $z$: $0\le z\le4$ and $|z^2-2/(1+\rho^4)|\le360\sqrt\beta$ for all $0<\rho\le1$, uniformly in $\lambda\ge0$, under $0<\sqrt\beta\le1/4$. The original Lean proof, with the reciprocal variable and a comparison for (4.23), is kept in the library `EulerOriginal`, in `Euler/Original/Amplification/Growth/Inversion.lean`.

:::

At $\rho=1$, $z=\sqrt\beta+l(x=1)$ is bounded, and (4.23) keeps $z\ge0$ and bounded above. The small factor $\sqrt\beta$ in front of $z_\rho$ makes $z$ relax quickly to the positive root $\mu$ of $\mu^2-z^2$. For $w=z-\mu$, $-\sqrt\beta w_\rho=-(z+\mu)w+\sqrt\beta(\cdots)$ with a bounded bracket and $z+\mu\ge c$, so $|w|\le Ce^{-c(1-\rho)/\sqrt\beta}+C\sqrt\beta$. Uniformly in $\lambda\ge0$,
$$
z=\sqrt{\frac2{1+\rho^4}}+O(\sqrt\beta)\quad(0\le\rho\le\tfrac12),\qquad r_\lambda:=\frac{U_\lambda}{V_\lambda}=\begin{cases}-l,&x\le1,\\ \sqrt\beta/x-z/x^2,&x\ge1.\end{cases} \tag{4.24}
$$
At $x=2$, $\rho=1/2$, the formula predicts $z\approx\sqrt{32/17}\approx1.372$. The numerical solution for $\beta=1/100$ gives $z=1.385$ and $r_\lambda=-0.296$, the same for $\lambda=0$ and $\lambda=2$ to four digits.

## Stability relative to the growing solution

The exact system differs from (4.20) by $Ce_*\Theta^{12}$ in its coefficients, while the ideal solution grows by $e^{c/\sqrt\beta}$. A Gronwall bound multiplies the error by $e^{L\Theta}$ with $L$ of order one, exponential in $\Theta\gtrsim x_{\rm prev}$, while (4.5) makes $e_*$ only polynomially small, so for large $x_{\rm prev}$ the product would not be small. Measuring everything in units of the zero-slope solution $V_0$ keeps the error relative, and this is where the constants $\Theta^{29}$ and $0.6257391613$ are born.

### Reduction of order

For any solution $Y$ of (4.21), the Wronskian with $V_0$ gives
$$
\big(DV_0^2(Y/V_0)'\big)'=0. \tag{4.25}
$$
At $\tau=0$ the weighted Wronskian $DV_0^2(Y/V_0)'$ of $V_\lambda$ and $V_0$ is $\lambda$. Dividing by $DV_0^2$ and integrating gives
$$
V_\lambda=V_0(1+\lambda I),\qquad I(\tau)=\int_0^\tau\frac{du}{D(u)V_0(u)^2},\qquad I(1)\ge c>0. \tag{4.26}
$$
So a positive initial slope can only help: after $\tau=1$ it multiplies the amplitude by a factor comparable to $1+\lambda$. The integrand $1/(DV_0^2)$ decays like $V_0^{-2}$, so almost all of $I$ is collected early. For $\beta=1/100$, $I(1)=0.6282$ and $I(20)=0.7071$.

::: details The certified constant 0.6257391613

On $[0,1]$ the comparison $V_0(s)\le\cosh(\sqrt2s)$ and $D\le1+\varepsilon^4\le257/256$ for $\varepsilon\le1/4$ bound the integrand below by $(256/257)\,{\rm sech}^2(\sqrt2s)$. The upper comparison holds because the spring constant $2(1-\beta P_0)$ is at most $2$ and $D\ge1$. The antiderivative of ${\rm sech}^2(\sqrt2s)$ is $\tanh(\sqrt2s)/\sqrt2$, so
$$
I(1)\ge\frac{256}{257}\cdot\frac{\tanh\sqrt2}{\sqrt2}>0.6257391613 .
$$
The numerical inequality is [[Core.CertifiedBounds.euler_reduction_integral_lower]]: FloatLib's `interval` tactic encloses $\sqrt2$, its hyperbolic tangent and the quotient by certified interval operations, and Lean's kernel checks the final endpoint comparison. The numerical values are $I(1)\approx0.6281$ for $\varepsilon=1/4$ and $0.6282$ for $\varepsilon=1/20$, so the certified bound gives up less than half a percent. Since $I$ is increasing, $V_\lambda/V_0=1+\lambda I\ge0.6257391613(1+\lambda)$ for $\tau\ge1$, which is [[Euler.PacketGrowth.scalarODE_slope_uniform_lower_rational]].

Lean reaches this bound with the same constant and without the integral $I$. In the normal form the quotient $V_\lambda/V_0$ of two solutions of one system is nondecreasing ([[Euler.PacketGrowth.scalarODE_div_monotoneOn]]). On $[0,1]$ the separation theorem `Sturm.Solves.div_add_tanh_le` of LeanPDE gives $V_\lambda/V_0\ge1+\lambda\tanh(h\theta)/h$ with $h=\sqrt2\,m(1)^2$. Since $h\,\theta(1)\ge\sqrt2$ and $m(1)^2\le257/256$ for $\varepsilon\le1/4$, the gain at $\tau=1$ is at least $\lambda\,\tfrac{256}{257}\tanh(\sqrt2)/\sqrt2$, the expression of the certificate. [Chapter 33](#/chapter/reading-the-lean-proof) follows this proof and the certificate. The original Lean proof bounded the integral $I(1)$ as above, in `Euler.PacketGrowth.scalarODE_reduction_integral_one_lower_rational`. It is kept in the library `EulerOriginal`, in `Euler/Original/Amplification/Stability/Relative.lean`.

In these Lean lemmas the parameter called $\varepsilon$ enters the equation as $\varepsilon^2=\beta$, so it plays the role of $\sqrt\beta$ (the $\sigma$ of the moving-frame files), not the shear scale $\varepsilon$ of (4.4). The figure below uses the lemma's convention.

:::

![Left: the integrand one over D V0 squared on the interval from 0 to 1 for epsilon one quarter and one twentieth, both falling from 1 to about 0.21, lying on top of the dotted sech squared comparison. Right: the ratio V lambda over one plus lambda times V0 against tau from 0 to 6 for lambda 0.5, 2, 10 and 100, all crossing above the horizontal line 0.625739 by tau equal to 1 and levelling off between 0.7 and 0.9.](assets/ch30-reduction-integral.png "Left: the reduction integrand 1/(D V₀²) of (4.26) for ε = 1/4 and ε = 1/20, against the pointwise lower bound (256/257) sech²(√2 s) of the comparison above. Right: (1 + λI(τ))/(1 + λ) = V_λ/((1 + λ)V₀) for four slopes at ε = 1/4. The horizontal reference line is the rounded lower bound 0.625739. The current certificate proves 0.6257391613.")

In Figure 30.3 the integrand and its lower bound nearly coincide, and every ratio curve lies above the uniform bound once $\tau\ge1$.

### The propagator in units of V_0

The paper's ideal two-component propagator estimate is $\|\Phi_0(t,s)\|\le C\Theta^8V_0(t)/V_0(s)$, by the formula (4.27) below. The current Lean proof has the stronger positive-reference estimate described after this calculation; the old bounds remain compatibility statements for the geometric consumers. In the paper's calculation, rescaling by $V_0$ makes the exact system a perturbation of relative size $Ce_*\Theta^{21}\ll1$, so a Neumann series bounds its propagator by twice the ideal one. For the primary data this gives
$$
|U-U_\lambda|+|V-V_\lambda|\le Ce_*\Theta^{29}(1+\lambda)V_0(t). \tag{4.28}
$$
The exponent is $12+8+8+1=29$: $12$ is the coefficient error $\Delta A$, the two $8$s are the propagator bound and the size bound $|(U_\lambda,V_\lambda)|\le C\Theta^8(1+\lambda)V_0$, and the $1$ is the length $\Theta$ of the interval.

::: details Proof of the relative error bound (4.28)

Before $x=1$, $V_0$ is increasing, and afterwards $xV_0$ is. So $V_0(s)/V_0(u)\le C\Theta$ for $s\le u$, and the logarithmic derivative $l_0$ is bounded on the whole interval. For arbitrary data at time $s$, integrating (4.25) from $s$ to $t$ gives
$$
Y(t)=\frac{V_0(t)}{V_0(s)}\Big[Y(s)+D(s)\big(Y'(s)-l_0(s)Y(s)\big)\int_s^t\frac{(V_0(s)/V_0(u))^2}{D(u)}\,du\Big]. \tag{4.27}
$$
The integral is at most $C\Theta^3$ and $D(s)\le C\Theta^4$. Differentiating adds at most $C\Theta^6(|Y(s)|+|Y'(s)|)$, and $(U,V)=(-Y',Y)$ gives the bound on $\Phi_0$. The identity behind (4.27), with forcing in both components, remains available as [[Euler.PacketPerturbation.forced_variation_of_constants]] through the compatibility module `Euler.Amplification.Stability.Perturbation`. The active stability modules use `ReferencePerturbation` directly. The statements [[Euler.PacketGrowth.scalarODE_propagator_le]] and [[Euler.PacketGrowth.scalarODE_relative_propagator]] retain their factors $12\sqrt{D(a)}$ and $20\Theta^8$, but now follow from the stronger positive-reference theorem.

Rescale, $\tilde\Phi(t,s)=V_0(s)\Phi(t,s)/V_0(t)$. Duhamel's formula
$$
\tilde\Phi(t,s)=\tilde\Phi_0(t,s)+\int_s^t\tilde\Phi_0(t,u)\,\Delta A(u)\,\tilde\Phi(u,s)\,du
$$
has an integral operator of norm $Ce_*\Theta^{8+12+1}=Ce_*\Theta^{21}\ll1$ in the supremum over $s\le t$. The Neumann series gives $\|\Phi(t,s)\|\le2C\Theta^8V_0(t)/V_0(s)$. For the primary data, $(U-U_\lambda,V-V_\lambda)$ solves the exact system with forcing $\Delta A(U_\lambda,V_\lambda)$ and initial error $Ce_*$.

The scalar form is [[Euler.PacketPerturbation.scalarODE_perturbed_difference_bound]]: for a forcing of size $\delta(|Y|+|Y'|)$ with $20\Theta^8\delta(b-a)\le1/2$, the distance to the ideal solution is at most $20\Theta^8$ times the initial distance plus $800\delta\Theta^{17}$ times the initial size, both multiplied by the growth $U(t)/U(a)$. For a neighbouring label, [[Euler.PacketMovingFrame.controlled_neighbor_relative_error_within]] inserts the forcing $200000e\Theta^{12}(|U|+|V|)$ from the ray estimate and obtains the state error $4\cdot10^8e\Theta^{29}(1+\lambda)V_0$. This consumer retains the coarser reduction-integral bound $0.625739$, and dividing by it gives [[Euler.PacketMovingFrame.neighborStabilityConstant]], $4\cdot10^8\cdot10^6/625739\approx6.4\cdot10^8$.

:::

### The positive-reference proof in the current implementation

The normal form already has nonnegative off-diagonal coefficients:
$$
w'=\rho p,\qquad p'=\rho\kappa w,\qquad \rho\ge0,\quad 2\le\kappa\le9/4.
$$
Construct its solution $(W,P)$ with initial data $(1,1)$ from the existing zero-slope solution. Reduction of order supplies the unit-slope companion, so the theorem needs no extra existence hypothesis. The reference satisfies $1\le P/W\le3/2$, and its scalar amplitude $V_+$ obeys $V_0\le V_+\le2V_0$. The companion comparison still uses a Wronskian identity; it does not require an upper bound on the total elapsed clock.

For any homogeneous solution put $r=w/W$ and $s=p/P$. Their equations become
$$
r'=\rho\frac PW(s-r),\qquad s'=\rho\kappa\frac WP(r-s).
$$
Thus $\max(|r|,|s|)$ cannot increase: at any extremal signed component, the coupling points inward. In Lean this follows from the existing positivity theorem by comparing both signs of the solution with a slightly larger multiple of the reference. Converting back to the physical scalar state gives
$$
|Y(b)|+|Y_1(b)|\le\frac{11}{2}\sqrt{D(a)}\,
\frac{V_0(b)}{V_0(a)}\bigl(|Y(a)|+|Y_1(a)|\bigr).
$$
This is [[Euler.PacketGrowth.scalarODE_propagator_le_positive]]. Since $\sqrt{D(a)}\le(17/16)\Theta^2$, [[Euler.PacketGrowth.scalarODE_relative_propagator_quadratic]] gives the factor $6\Theta^2$.

For the forced equations $Y'=Y_1+f$ and $(DY_1)'=2(1-\beta^2t^2)Y+Dg$, assume $|f|+|g|\le\delta(|Y|+|Y_1|)$. The normalized forcing is at most $(11/4)\delta\sqrt D$ times the normalized state. The one-sided maximum-norm comparison in `Euler.Amplification.Stability.Cooperative` handles ties without assuming that a maximum is differentiable. Gronwall then gives growth and difference estimates while preserving the original smallness condition $20\Theta^8\delta(b-a)\le1/2$.

Writing $S_Y=|Y|+|Y_1|$, the strengthened difference estimate is
$$
S_{Y-Z}(t)\le\frac{V_0(t)}{V_0(a)}
\left(6\Theta^2S_{Y-Z}(a)+36\delta\Theta^5S_Y(a)\right).
$$
At $a=0$ it improves to
$$
S_{Y-Z}(t)\le V_0(t)\left(6S_{Y-Z}(0)+33\delta\Theta^3S_Y(0)\right).
$$
These are [[Euler.PacketPerturbation.scalarODE_perturbed_difference_bound_quadratic]] and [[Euler.PacketPerturbation.scalarODE_perturbed_difference_bound_zero]]. With the neighbor forcing $\delta=O(e\Theta^{12})$, the latter makes an $O(e\Theta^{15})$ scalar error available. The existing geometry records continue to expose their coarser $\Theta^{29}$ estimate through compatibility theorems; the full frame, pressure and stage budgets have not been changed.

### The pressure sign

::: plain

Because the error is relative, the sign of the pressure coefficient can be read off from the ideal solution, where it is positive once $\tau\ge1$. Before $\tau=1$ the packet is still exponentially small, and its pressure is handled by the size bound (4.12) instead of a sign.

:::

For $\tau\ge1$, (4.26) gives $V_\lambda\ge c(1+\lambda)V_0$, so (4.28) becomes a relative error:
$$
V>0,\qquad V/V_\lambda=1+O(e_*\Theta^{29}),\qquad r:=U/V=r_\lambda+O(e_*\Theta^{29}).
$$
With $w_3=W/V=-(Pr+Q)/N=-P_0r_\lambda-Q_0+O(e_*\Theta^{31})$ and (4.19),
$$
J/V=P_0+\beta+Q_0r_\lambda+O(e_*\Theta^{33}). \tag{4.29}
$$
For $x\le1$ the leading term is at least $\beta$, because $Q_0\le0$ and $r_\lambda=-l\le0$. For $x\ge1$, inserting $P_0=x^2$, $Q_0=-2\sqrt\beta\,x$ and $r_\lambda=\sqrt\beta/x-z/x^2$ shows that it equals $x^2-\beta+2\sqrt\beta z/x>0$. The margin needed is only $\beta/2\asymp x_{\rm prev}^{-2}$, and by (4.5) the error $e_*\Theta^{33}$ is at most $x_{\rm prev}^{-10}\Theta^{-27}$. Since $m\cdot Mv=s_0aJ$, this is (4.9).

::: details The Lean declarations

In Lean the division step is [[Euler.PacketFrameStability.pressure_ratio_error]]: if $U/V$ is within $10\eta$ of $r_0$ and $J$ is within $j(|U|+|V|)$ of its ideal expression, then $J/V$ is within $10j+20\Theta^2\eta$ of $P_0+\beta+Q_0r_0$. [[Euler.PacketMovingFrame.controlled_pressure_ratio_lower]] combines it with the ray estimate and the ideal sign [[Euler.PacketFrameStability.scalarODE_ideal_numerator_positive]] to get $J/V\ge\sigma^2/2$ under $10^6Ke\Theta^{40}\le1$, and [[Euler.PacketMovingFrame.physical_pressure_positive]] states the sign (4.9) for the physical ray and velocity. This completes Claim 1.

:::

## The next frame and the size comparisons

Claims 2, 3 and 4 are read off at the target: the new frame, its compression by the parent, and the packet's size at different times.

### Frame transfer

At the target the normal points almost along the old $p$, so the new coupling is nearly the old one, and the new tilt is about one over the square of the target scaled time. In the running example the ideal values are $a_2/a=4.1285/\sqrt{17}\approx1.001$ and $\beta_2x_{\rm tar}^2\approx0.974$. So the next stage starts with coupling $a_2\approx a$ and tilt $\beta_2\approx x_{\rm tar}^{-2}$, which is hypothesis (iii) again with $x_{\rm tar}$ as the new $x_{\rm prev}$.

::: details Derivation of the next frame (4.10)

At the target, normalizing removes the amplitudes. With $E_v=1+\varepsilon^2(r^2+w_3^2)$ and $T=M(v/V)/a$,
$$
\frac{a_2}{a}=\frac{J/V}{\sqrt{D_a}\sqrt{E_v}},\qquad \beta_2=\frac{[(P,\varepsilon Q,N)\times(\varepsilon r,1,\varepsilon w_3)]\cdot T}{(J/V)\sqrt{E_v}}. \tag{4.30}
$$
Here $\sqrt{D_a}$ and $\sqrt{E_v}$ are the lengths of the scaled ray and of $v/V$, so these are the definitions $a_2=p_2\cdot Mq_2$ and $\beta_2=(n_2\cdot Mq_2)/a_2$ written in scaled components. The previous estimates give $T_p=1+O(e_*\Theta^2)$, $T_n=\beta+O(e_*\Theta^2)$ and $\varepsilon T_q=r_\lambda+O(e_*\Theta^{31})$. The cross product is $(-N+\varepsilon^2Qw_3,\ \varepsilon(Nr-Pw_3),\ P-\varepsilon^2Qr)$, and its leading dot product with $T$ is
$$
-1+\beta P_0+(1+P_0^2)r_\lambda^2+P_0Q_0r_\lambda=-1+(1+\rho^4)z^2+\beta\rho^2-2\sqrt\beta z\rho^3=1+O(\sqrt\beta),
$$
after inserting $P_0=x^2$, $Q_0=-2\sqrt\beta x$, $r_\lambda=\sqrt\beta/x-z/x^2$ and using $(1+\rho^4)z^2=2+O(\sqrt\beta)$. The $\beta x^2$ and $\sqrt\beta xz$ terms cancel. Together with
$$
J/V=x^2-\beta+2\sqrt\beta z/x+O(e_*\Theta^{33}),\qquad D_a=1+x^4+O(e_*\Theta^7),\qquad E_v=1+O(\varepsilon^2\Theta^4),
$$
this proves (4.10). So $a_2/a$ is close to $1$ because $J/V$ and $\sqrt{D_a}$ both behave like $x^2$ for large $x$, and $\beta_2\approx x_{\rm tar}^{-2}$ because the dot product tends to $1$ while $J/V\approx x^2$. In the running example the leading dot product equals $1.005$, so $\beta_2x_{\rm tar}^2=1.005\cdot4/4.1285=0.974$.

The Lean assembly passes through [[Euler.PacketFrameRenewal.scalarODE_target_frame_renewal]], which derives all ideal quantities from the scalar equation and displays every perturbation loss.

:::

### Compression

The new normal must be compressed by the parent, $p_2\cdot Mp_2<0$, for (4.7) to hold at the next activation. Directly from the shear,
$$
p_2\cdot Mp_2=\frac{h\varepsilon QP}{D_a}+O(G_*+E_*).
$$
At the target (4.18) gives $QP\le-c\sqrt\beta x_{\rm tar}^3$, while $D_a\le Cx_{\rm tar}^4$ and $h\varepsilon\asymp\sqrt{ah_*}$. With $\sqrt\beta\asymp x_{\rm prev}^{-1}$ this is (4.11). The squeeze comes from the ray not being exactly along $p$ yet: its small $q$-component, times the huge shear, gives a negative diagonal entry.

::: details The shear entry and the Lean chain

The shear entry is $p_2\cdot(hqp^T)p_2=h(p_2\cdot q)(p_2\cdot p)$, and with $p_2=(P,\varepsilon Q,N)/\sqrt{D_a}$ this is $h\varepsilon QP/D_a$. The ideal values give $Q_0P_0=-2\sqrt\beta\,x^3$, so $c=2$ in the ideal problem, and $h\varepsilon=a/\varepsilon=\sqrt{ah_*}$ at activation. In the running example the compression is about $-0.094\sqrt{ah_*}$ at $x=2$.

In Lean, [[Euler.PacketFrameRenewal.parent_ray_compression]] splits the normalized compression into the shear term plus $3G$, [[Euler.PacketTargetCompression.target_compression_bound]] checks the sign and denominator conditions, and [[Euler.PacketMovingFrame.physical_target_compression]] concludes strict negativity once $30G\tau<h\varepsilon$ with $G=\|B\|+\|E\|$.

:::

### Relative sizes

::: plain

After $\tau=1$ the packet's size stays within a fixed factor of its target value, and before that it is smaller by the exponential growth factor. This {{c30.suppression}} makes the initial increments summable, and the initial slope does not spoil it because it enlarges early and late sizes alike.

:::

::: details Proof of (4.12)

For $\tau\ge1$, uniformly on neighboring labels, $|m||v|\asymp s_0\sqrt{1+x^4}\,V_\lambda$. This is bounded by a fixed multiple of its target value: $V_\lambda$ increases up to $x=1$, then $x^2V_\lambda=xf(1/x)$ increases with bounded logarithmic derivative $\sqrt\beta/x+z/x^2$, and the extra interval after the target is only $\Theta^{-60}$ long. On the history interval $|m||v|\le K_h^c$, and for $\tau<1$ it is at most $K_h^c\Theta^c\varepsilon^{-c}$. By contrast, the monotonicity of $x\mathcal V(x)$ gives
$$
V_\lambda(x_{\rm tar})\ge V_\lambda(1)/x_{\rm tar}\ge x_{\rm tar}^{-1}e^{b_0/\sqrt\beta}.
$$
Dividing proves (4.12).

:::

::: details The Lean suppression lemma

[[Euler.PacketStage.early_forward_exponential_suppression]] isolates the scalar core. It takes two solutions of the scalar equation with parameter $\sigma\le1/4$, a reference $F$ with zero slope and a comparison $Z$ with slope $\lambda$, and a state $(U,V)$ within $\delta(1+\lambda)F$ of $(-Z',Z)$. If $T\ge1/\sigma$ and $2\delta/0.625739\le1$, then $V(T)>0$ and
$$
\frac{|U(s)|+|V(s)|}{V(T)}\le84e^9\,\Theta\,e^{-1/(4\sigma)}\qquad(0\le s\le1).
$$
The bound drops below $1$ once $1/\sigma$ is about 70. At $1/\sigma=100$ it is $9.5\cdot10^{-4}$, while the true ratio is $1.3\cdot10^{-56}$.

:::

![Semilog plot against one over sigma from 4 to 200: the ideal early-to-target ratio falls in a straight line from about 0.06 to about 10 to the minus 113, and the Lean bound falls more slowly from about 10 to the 6 to about 10 to the minus 14, crossing the line at 1 near one over sigma equal to 70.](assets/ch30-suppression.png "The early-to-target ratio max over s in [0, 1] of (|Z′(s)| + |Z(s)|)/Z(T) for the zero-slope ideal solution at T = 1/σ, against the bound 84e⁹Θe^(−1/(4σ)) of Euler.PacketStage.early_forward_exponential_suppression with Θ = T. This is the factor exp(−bx_prev) of (4.12), with 1/σ comparable to x_prev.")

In Figure 30.4 the ideal ratio falls by a factor $e^{1.31}$ per unit of $1/\sigma$ and the Lean bound by about $e^{1/4}$. Both rates are positive constants, and a positive constant is all the summation over stages uses.

### Propagator and normalization

The growth weight of Proposition 3.1 is the ideal amplitude in physical time. The amplitude $\alpha$ makes the packet's gradient at the target equal the next shear, so it is exponentially small, while $\alpha$ times the weight stays bounded.

::: details Proof of the propagator and amplitude bounds

Back in physical time, set
$$
g(t)=V_\lambda\big(a(t-t_0)/\varepsilon\big),
$$
the physical profile of the Lean conclusion. Since $I$ is increasing, (4.26) gives $V_0(\tau_t)/V_0(\tau_s)\le V_\lambda(\tau_t)/V_\lambda(\tau_s)=g(t)/g(s)$, so the scaled propagator bound becomes a bound in units of $g$. The packet coefficient vector corresponding to $(U,V)$ is
$$
a_\perp=R_\perp^TF^{-1}\Big(\varepsilon Up+Vq-\varepsilon\frac{PU+QV}{N}n\Big),
$$
and the inverse map takes $(U,V)=(\varepsilon^{-1}p\cdot A,\,q\cdot A)$ for $A=FR_\perp a_\perp$. The bounds on $P,Q,N$ and $F^{\pm1}$ make each endpoint conversion cost at most $K_h^c\varepsilon^{-1}\Theta^c$, so the propagator has the form $P^cg(t)/g(s)$ required by §3.2 (iii), including before $\tau=1$.

The target lower bound and (4.13) give $\alpha\le P^ce^{-bx_{\rm prev}}$. For the second bound, $\sup_{[t_0,S]}g\le Cx_{\rm tar}V_\lambda(\tau_{\rm tar})$ and $A_{\rm tar}\ge cs_0\sqrt{1+x_{\rm tar}^4}\,V_\lambda(\tau_{\rm tar})$. In $\alpha g$ the common factor $V_\lambda(\tau_{\rm tar})$ cancels, and $s_0^{-1}\le K_h^c$ gives $\sup\alpha g\le P^c$. The Lean field `amplitude_profile` states $\alpha Z(\tau)\le8e^6\delta h_{\rm child}/s_0$ on the whole horizon. The multiplication by $g$ in the continuous-time function spaces of §3 is [[Euler.ContinuousTimeWeight.weight]].

:::

This completes Proposition 4.1. The packet of Proposition 3.1 now has a driving velocity that grows by $e^{c x_{\rm prev}}$, leaves a pressure increment of the right sign, and hands the next stage a shear $h_{\rm child}q_2p_2^T$ in a frame with $a_2\approx a$ and $\beta_2\approx x_{\rm tar}^{-2}$. The choice of $x_{\rm tar}$, $h_{\rm child}$ and all other scales is the subject of [Scales and iteration](#/chapter/scales-and-iteration).
