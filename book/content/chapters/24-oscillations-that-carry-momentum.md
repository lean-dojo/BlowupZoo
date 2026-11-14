---
number: 24
slug: oscillations-that-carry-momentum
title: Oscillations that carry momentum
summary: A phase that follows the background shear, a pulse that grows and then decays inside one auxiliary rectangle, two such pulses whose averaged momentum flux equals the leading stress, the linear map that adjusts that flux by any small signed amount, and the curl correction that makes every wave exactly divergence-free.
phases: [ns-oscillations]
---

::: plain
The background built so far still leaves an error: the radial derivative of a stress on a thin annulus. It is cancelled by fast waves, because the averaged product of a wave's radial and tangential velocities acts on the mean flow like a stress. Each wave is a short pulse, a sheet of ripples on the swirling, sheared flow, which the flow first amplifies and then tilts until viscosity smooths it out. Two pulses per box give the two stress directions needed to hit the target exactly.
:::

After [Correcting to every order](#/chapter/correcting-to-every-order) the background leaves a residual $\partial_r$ of an annular stress $T_0$, with an azimuthal and an axial component. For a fast wave $w$ the angular and auxiliary average of $w_r w_{\rm tan}$ is a slowly varying two-vector, the covariance, and its radial divergence enters the momentum equations like a stress. OpenAI's paper needs three things: the waves solve the linearized equation around the background up to small errors, their products with each other vanish, which the rectangles of [The auxiliary torus](#/chapter/the-auxiliary-torus) arrange, and their covariance equals $\varepsilon T_{0,*}$. Proposition 7.5 gives the last one exactly, $C(W_0)=\varepsilon T_{0,*}$ in (7.26), through [[NavierStokes.SmoothCovariance.reconstruct_amplitudes]]. Proposition 7.6 (7.31) adjusts the covariance by any small signed stress, and Corollary 7.8 (7.41) bounds what is left. [Closing the iteration](#/chapter/closing-the-iteration) builds its stage-zero state from these waves and feeds the remainders of (7.41) back as the next stress.

## Phase construction and a frame orthogonal to its gradient

### The tangential frame and the growth rate

::: plain
Each wave is locally a plane wave whose fronts the background shear turns. The shear {{c24.g}} points in a direction $N$ in the plane of the azimuthal and axial directions, and $K$ is perpendicular to it. The growth rate {{c24.lambda0}} of a wave with untilted fronts is real and positive for the leading profiles, and the construction uses that instability to pump momentum.
:::

I write the chart base velocity as $be_r+Ve_\theta+Ge_z$, set $F=V/R$ and $g=(RF_R,G_R)$, the radial shear in the tangential order $(\theta,z)$. A subscript $0$ means the order-zero value at the representative point of the label. Define

$$
N=\frac{g_0}{|g_0|},\quad K=(-N_z,N_\theta),\quad \lambda_0^2=-2F_0N_\theta\big(2F_0N_\theta+|g_0|\big)>0,\quad c_0=\frac{\lambda_0}{2F_0N_\theta}<0.
$$

The product defining $\lambda_0^2$ is the product of the two off-diagonal entries of the undamped pulse equation in its natural coordinates (the fold under (7.10) shows the matrix), so its sign decides whether that equation has a real growing mode. For it to be positive, $2F_0N_\theta$ must be negative and $|g_0|$ larger than $|2F_0N_\theta|$: the shear has to beat the rotation term.

The profile bounds of [The leading order flow](#/chapter/the-leading-order-flow) make $\lambda_0^2$ positive: $\lambda_0^2=2aF_0^2(1-2/v_s)$ and $c_0^2=(v_s-2)/2$. Both formulas come from $g_0=F_0(-a,b_s)$ in the notation of (4.11) and (4.20), and both need $v_s>2$, which the leading profile supplies. Later $\lambda_0$ is the growth rate of the pulse at zero tilt, and $c_0$ the ratio of its two frame coordinates.

### The cone condition

::: plain
Waves can only produce stresses that are positive combinations of their two covariance directions, because each contributes the square of its amplitude. The {{c24.cone}} asks the leading stress of the background to sit strictly inside the cone of such combinations, with a margin, and the profiles were designed so that it does.
:::

The stress directions allowed by Lemma 4.5 are, equivalently,

$$
T_{0,*}\cdot N<0,\qquad\Big|\frac{T_{0,*}\cdot K}{c_0\,T_{0,*}\cdot N}\Big|<1,\qquad T_{0,*}=(Q/q)^{A+1/2}T_0. \tag{7.1}
$$

The first inequality says the target has a component against the shear direction $N$. That sign is forced: for a flux vector $T=T_NN+T_KK$, the energy the waves draw from the background is $-g_0\cdot T=-|g_0|T_N$, which is positive exactly when $T_N<0$. The second inequality bounds the sideways component $T_K$ by a multiple of $|T_N|$, so the target lies in a wedge around $-N$ whose half-opening is set by $c_0$. The rescaling to $T_{0,*}$ changes only the length of the target, never its direction.

With a uniform margin on the closed annulus I fix one {{c24.ustar}} with $u_*/\sqrt{1+u_*^2}$ above $\sup|c_0(T_{0,*}\cdot K)/(T_{0,*}\cdot N)|$. Such a $u_*$ exists because $u_*/\sqrt{1+u_*^2}$ increases from $0$ to $1$ as $u_*$ runs over $(0,\infty)$ and the supremum is strictly below $1$. I freeze $N$, $K$, $c_0$ at each representative. The slow boxes have mesh $S_*^{-3}$, so every point is within $CS_*^{-3}$ of its representative and the margin survives.

### The phase

::: plain
Two phases per box, one per sign, give two independent stress directions. As the {{c24.pulse}} runs, the shear rotates its wave vector toward the radial direction, and the {{c24.tilt}} measures this rotation, reaching $u_*$ at the middle of the pulse, where growth and damping balance.
:::

With $k=\lceil\varepsilon^{-1/2}\rceil$, the tangential part of the phase normal is

$$
\Big(\frac{p}{R_0},p_z\Big)=B_s\Big(K-\frac{\sigma u_*}{L_s}\frac{g_0}{|g_0|^2}\Big),\qquad B_s^2=\frac{\lambda_0}{\varepsilon k^2(1+u_*^2)^{3/2}},\qquad s(v)=\sigma\Big(\frac{u_*}2+\frac{u_*v}{L_s}\Big). \tag{7.2}
$$

The choice of $k$ makes $\varepsilon k^2$ lie between $1$ and $4$, so viscosity, which costs $\varepsilon k^2|n_\Phi|^2$, stays in the leading amplitude equation instead of dropping out. The small correction $-\sigma u_*g_0/(L_s|g_0|^2)$ makes the tilt grow at the right speed. The exponent $3/2$ in $B_s$ is the one that makes the damping of (7.11) equal the growth at $s=u_*$.

Lemma 7.1 says $|n_\Phi-B_s(s,K)|\le C/S_*$: to leading order the phase normal $n_\Phi=\nabla_*\Phi$ is $B_s(s,1)$ in the frame $(e_r,K)$. Its radial component grows linearly along the pulse, as a wave sheared by $g_0$ does, so the tilt $s$ runs over $[u_*/2,3u_*/2]$.

::: details The tilt schedule and the error in Lemma 7.1

$K$ is orthogonal to $g_0$, so the tangential normal dotted with $g_0$ is exactly $-\sigma B_su_*/L_s$. The phase is transported by the background, so its radial derivative changes at the rate $-(pF_R+p_zG_R)$, which is this dot product, and it grows by $\sigma B_su_*/L_s$ per unit of $v$. Starting from $\sigma B_su_*/2$ at $v=0$, it equals $B_s\,s(v)$.

The error $C/S_*$ collects the size of the slow box, the $O(\varepsilon^2)$ difference between the base and its order-zero value, and the rounding of $kp$ to an integer (needed for $2\pi$-periodicity in $\theta$). The box size is $O(S_*^{-3})$ and the other two errors are $O(\varepsilon^2+k^{-1})$, each multiplied by at most $v=O(S_*)$ along the pulse. The paper asks $S_*^2(\varepsilon+\varepsilon^2+k^{-1})\le1$, which holds for all large bands because $\varepsilon=2^{-h\ell}$ and $k^{-1}\le\varepsilon^{1/2}$ decay exponentially in $\ell$ while $S_*=\ell^2$ grows only like a square.

:::

### The pulse equation

::: plain
The amplitude of a wave obeys a linear ordinary differential equation in fast time. The shear matrix feeds it, viscosity damps it at a rate proportional to the squared length of the wave vector, and the pressure keeps the amplitude perpendicular to the wave vector.
:::

For a harmonic $e^{ikm\Phi}$ the leading incompressibility condition is $n_\Phi\cdot t_m=0$. The amplitude satisfies

$$
t'+\mathcal Kt+m^2d\,t+ikm\,n_\Phi\,\pi=-f,\qquad d=\varepsilon k^2|n_\Phi|^2, \tag{7.5}
$$

with the shear matrix

$$
\mathcal K=\begin{pmatrix}0&-2F&0\\2F+RF_R&0&0\\G_R&0&0\end{pmatrix}. \tag{7.6}
$$

The terms of (7.5) are transport along the pulse, the linearization of the momentum equation around the base flow, viscosity with both derivatives falling on the exponential (hence the $m^2$ and the $\varepsilon k^2$), and the pressure gradient, which for a plane wave points along $n_\Phi$. The first column of $\mathcal K$ multiplies $t_r$, since radial motion carries fluid across the shear into layers with different azimuthal and axial velocity.

The pressure $\pi$ is fixed by keeping $t$ orthogonal to $n_\Phi$. Projecting gives $t'=A_\Phi t-dt-f_{\rm tan}$ with $A_\Phi=-\mathcal K+n(n^{\mathsf T}\mathcal K-n'^{\mathsf T})/|n|^2$. Its $-n'^{\mathsf T}$ part appears because the plane orthogonal to $n_\Phi$ turns along the pulse: differentiating $n_\Phi\cdot t=0$ gives $n_\Phi\cdot t'=-n_\Phi'\cdot t$. In Lean the projected balance and the recovery of $-f$ after the pressure term is subtracted is [[NavierStokes.TangentProjection.pressure_cancellation]], and the equation for the labelled unit pulses is [[NavierStokes.SelectedSignedDynamics.unitPulse_ode]].

### A frame in which the growth is diagonal

::: plain
In a suitable frame the undamped equation is diagonal up to a small error, with one coordinate growing at rate $\lambda$ and the other decaying at the same rate. As the wave tilts the growth rate falls and the viscous damping rises, so the pulse grows in its first half and decays in its second.
:::

Lemma 7.1 gives a frame $B$ of the plane orthogonal to $n_\Phi$ in which the undamped operator is diagonal up to a small error,

$$
B^{-1}(A_\Phi B-B')=\operatorname{diag}(\lambda,-\lambda)+E,\qquad\lambda=\frac{\lambda_0}{\sqrt{1+s^2}},\qquad|E|\le C/S_*, \tag{7.10}
$$

and the reference damping is

$$
d_{\rm ref}=\varepsilon k^2B_s^2(1+s^2)=\frac{\lambda_0(1+s^2)}{(1+u_*^2)^{3/2}}. \tag{7.11}
$$

They cross at $s=u_*$, the midpoint $v=L_s/2$: there the damping (7.11) is $\lambda_0(1+u_*^2)/(1+u_*^2)^{3/2}=\lambda_0/\sqrt{1+u_*^2}$, which is $\lambda$ at the same tilt. The damping grows like $1+s^2$ because $|n_\Phi|^2=B_s^2(1+s^2)$ to leading order, so tilting the fronts shortens the wavelength. The growth falls like $(1+s^2)^{-1/2}$ because one off-diagonal entry of the reference system in the fold below carries the factor $1/(1+s^2)$.

::: details Where the diagonal form comes from

The paper's Step 3 of Lemma 7.1 computes the reference system. At the reference normal $B_s(s,K)$ I write $t=x(e_r-sK)+yN$, the general vector orthogonal to that normal. Using $g_0=|g_0|N$ and $K\cdot g_0=0$, the undamped operator in the coordinates $(x,y)$ is

$$
\begin{pmatrix}0&2F_0N_\theta/(1+s^2)\\-(2F_0N_\theta+|g_0|)&0\end{pmatrix}.
$$

The product of the two off-diagonal entries is $\lambda_0^2/(1+s^2)$, so the eigenvalues are $\pm\lambda$ with $\lambda=\lambda_0/\sqrt{1+s^2}$. The eigenvector for $+\lambda$ is $(1,\,c_0\sqrt{1+s^2})$: from the first row, $\lambda\cdot 1=\big(2F_0N_\theta/(1+s^2)\big)y$ gives $y=\lambda_0\sqrt{1+s^2}/(2F_0N_\theta)=c_0\sqrt{1+s^2}$. This is where the ratio of (7.21) comes from. The frame $B$ in (7.8) has these eigenvectors as its columns, built from the true normal $n_\Phi$ instead of the reference one. The error $E$ collects the difference between the two normals, the frozen coefficients, and the derivative $B'$ of the moving frame, each $O(S_*^{-1})$.

:::

::: details The Lean definition

In Lean the net rate is a definition:

```lean
-- from NavierStokes.Profiles.Pulse.Growth
/-- Scalar growth of the positive reference mode after the chosen viscous damping. -/
noncomputable def netGrowth (lam u s : ℝ) : ℝ :=
  lam / Real.sqrt (1 + s ^ 2) -
    lam * (1 + s ^ 2) / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))
```

and [[NavierStokes.PulseGrowth.netGrowth_slot_midpoint]] proves it vanishes at $v=L_s/2$. The algebraic core is [[NavierStokes.PulseGrowth.netGrowth_at_threshold]], the identity at $s=u$, and the midpoint lemma only adds that the schedule $u/2+uv/L_s$ equals $u$ at $v=L_s/2$. The factor $(1+u^2)^{3/2}$ is written as $(1+u^2)\sqrt{1+u^2}$ so that no real power is needed.

:::

## Solving the pulse equation and controlling derivatives

::: plain
Integrating growth minus damping gives the {{c24.envelope}} of a pulse, a Gaussian bump peaked at the middle of its rectangle. Driven by sources and started from zero, the amplitude of every harmonic stays within a constant times this envelope, times one pulse length. So every wave is exponentially small at both ends of its rectangle.
:::

### The envelope

Integrating the net rate from the midpoint gives the envelope

$$
P(v)=\exp\int_{L_s/2}^v(\lambda-d_{\rm ref}), \tag{7.12}
$$

which is one at the midpoint. Since $\lambda-d_{\rm ref}$ is decreasing in $v$ with slope of order $1/L_s$, it is Gaussian from both sides:

$$
e^{-C(v-L_s/2)^2/L_s}\le P(v)\le e^{-c(v-L_s/2)^2/L_s}\le1. \tag{7.16}
$$

The width of the Gaussian is of order $\sqrt{L_s}$. At the ends, $|v-L_s/2|=L_s/2$, it is $e^{-cL_s}=e^{-cS_*}$ up to constants, smaller than any power of $q$. The Lean envelope is [[NavierStokes.GaussianEnvelope.envelope]], and [[NavierStokes.GaussianEnvelope.reference_gaussian_bounds]] proves the two-sided bound with constants depending on $\lambda_0$ and $u_*$ but not on $L_s$.

::: details Why the envelope is Gaussian

Both $\log P$ and its derivative $\lambda-d_{\rm ref}$ vanish at $v=L_s/2$, and the second derivative of $\log P$ lies between $-C/L_s$ and $-c/L_s$, because the tilt moves at speed $u_*/L_s$ and stays in $[u_*/2,3u_*/2]$. Integrating twice from the midpoint gives (7.16).

:::

### Duhamel with zero initial data

Proposition 7.2 solves (7.5) with zero data at $v=0$, pressure given by the projection (7.13). The propagator of the $m$-th harmonic is

$$
V_m(v,w)=\exp\Big(-(m^2-1)\int_w^vd\Big)V_1(v,w),\qquad\|V_m(v,w)\|\le C\frac{P(v)}{P(w)}. \tag{7.18}
$$

The identity holds because the $m$-th harmonic has the equation of the first plus the extra scalar damping $(m^2-1)d$. Since $d\ge0$ and $m^2\ge1$, the exponential is at most one. The bound on $V_1$ comes from the norm inequality $\partial_v|z|\le(\lambda-d_{\rm ref}+C/S_*)|z|$ in the diagonal frame. Integrated from $w$ to $v$ it gives $P(v)/P(w)$ times $e^{C(v-w)/S_*}$, and that last factor is bounded because $L_s/S_*$ is bounded.

So one bound serves all $m$ (Corollary 7.3), and a source bounded by $P$ gives a solution bounded by $L_sP=O(S_*)P$: in the Duhamel integral $\int_0^vV_m(v,w)g_m(w)\,dw$ the factor $P(w)$ in the source cancels the $1/P(w)$ of the propagator. In Lean this is LeanPDE's `PDE.Analysis.Evolution.norm_le_envelope_mul_integral` with zero initial value. Its hypothesis is the energy inequality $\langle x,A x\rangle\le(\text{rate}+\mu)|x|^2$, which for the diagonalized system is [[NavierStokes.MovingFrameODE.modal_energy_le]]: it bounds the quadratic form by $(\lambda-d+4\epsilon)|z|^2$ when all four entries of $E$ are at most $\epsilon$.

### The homogeneous pulse

::: plain
One solution without source, the unit pulse, grows and decays like the envelope, with a fixed ratio between its two frame coordinates. Its squared amplitude is what will carry the stress.
:::

Lemma 7.4 describes the solution $t^h$ that grows through the rectangle. It starts in the growing coordinate of the frame $B$, with value $P(0)$, and nothing in the decaying one. In the frame $B$ its coordinates $(x,y)$ satisfy

$$
cP\le x\le CP,\qquad\frac yx=c_0\sqrt{1+s^2}+O(1/S_*). \tag{7.21}
$$

So the radial coordinate follows the envelope up to fixed constants, and the direction of the pulse is locked to the growing eigenvector. The paper's proof tracks the ratio $r$ of the decaying to the growing coordinate: it obeys a Riccati equation whose linear part $-2\lambda r$ pulls it back to zero, so $|r|$ stays below $K_b/S_*$ for a fixed $K_b$. In the running example $x=0.69$ at the midpoint, where $|t|=\sqrt{1+s^2+y^2/x^2}\,x=1.83x=1.26$, which is why the solved $|t|$ in Figure 24.2 rises above $P$.

The energy identity behind it is

$$
\tfrac12\tfrac{d}{dv}|t|^2=-g\cdot\operatorname{tr}(t_\theta,t_z)-\varepsilon k^2|n|^2|t|^2, \tag{7.22}
$$

the shear term feeding energy and viscosity removing it. Here $\operatorname{tr}(t_\theta,t_z)$ is $t_r(t_\theta,t_z)$, the product whose average becomes the covariance, so the same quantity measures the energy the pulse takes from the shear and the momentum it carries across cylinders. The pressure term drops out of (7.22) because it is normal to $t$, and so do the rotation terms, which cancel in $t\cdot\mathcal Kt$. I found only the inequalities in Lean, not (7.22) as an identity.

![Three panels. Left: growth rate falling and damping rate rising, crossing at the midpoint. Middle: the envelope and the numerical pulse on a log scale, both peaking at the midpoint. Right: the ratio of the two frame coordinates against its predicted value.](assets/ch24-envelope.png "One pulse for the illustrative background $F_0=1$, $g_0=(-3,1)$, $u_*=1$, $\varepsilon k^2=1$, $L_s=60$. (a) $\lambda$, $d_{\rm ref}$ and the net rate $a_{\rm net}=\lambda-d_{\rm ref}$, which vanishes at $v=30$. (b) $P$ from (7.12) and the solution $x$, $|t|$ of the projected pulse equation, started at $B(0)(P(0),0)$, on a log scale. (c) $y/x$ against $c_0\sqrt{1+s^2}$ from (7.21). The two curves lie on top of each other.")

In [Figure 24.1](#/chapter/oscillations-that-carry-momentum/figure-ch24-envelope) the net rate crosses zero exactly at the midpoint $v=30$, and the solved ratio $y/x$ lies on its prediction $c_0\sqrt{1+s^2}$ from (7.21).

![Left: a striped wave pattern in a plane with arrows for the amplitude and the phase normal. Right: the envelope and amplitude along the pulse and the tilt angle rising from 27 to 56 degrees.](assets/ch24-pulse-shear.png "The wave $t\cos(k\Phi)$ in the $(e_r,K)$ plane at the pulse midpoint $v=30$, with the amplitude arrows orthogonal to the phase normal $n_\Phi$ (yellow). Right: $P$ and $|t|$ along the pulse, and the tilt $\arctan s(v)$ from $26.6^\circ$ to $56.3^\circ$.")

![Animation of one pulse growing and decaying as the wave fronts tilt.](assets/ch24-pulse-shear.gif "Animation of Figure 24.2. The fronts turn toward $e_r$ as the shear tilts the phase. The amplitude grows while the tilt is small and decays once viscosity wins. The colour scale is fixed, so the pattern is invisible near both ends of the pulse, where the envelope is about $10^{-5}$.")

In [Figure 24.2](#/chapter/oscillations-that-carry-momentum/figure-ch24-pulse-shear) the amplitude stays orthogonal to the fronts. The shear feeds the mode while the fronts are close to $K$, and as they turn toward $e_r$, $|n_\Phi|$ grows and with it the viscous damping.

## Covariance of the leading oscillations and its linearization

::: plain
Averaged over angle and over the torus, the product of a wave's radial and tangential velocities transports momentum in radius like a stress. This {{c24.covariance}} is quadratic in the amplitude, and waves on disjoint rectangles do not interact, so matching the target on each box is a two by two linear system for two squared amplitudes.
:::

### The covariance map

For a wave $w$ the covariance and its polarization are

$$
C(w)=\big\langle\langle w_rw_{\rm tan}\rangle_\theta\big\rangle_Y,\qquad B(w,\tilde w)=C(w+\tilde w)-C(w)-C(\tilde w). \tag{7.23}
$$

The covariance is quadratic, so $B$ is its symmetric bilinear part and also its derivative. The averages are taken at fixed slow variables, before the auxiliary variable is replaced by the physical phase map, which is what makes them computable one rectangle at a time.

For each box put $b_\sigma=\chi_g\,\psi\,t^h_\sigma\cos(k\Phi_\sigma)$ on its rectangle. Different labels, and the two phases of one box, have disjoint rectangles, so $C(\sum a_\sigma b_\sigma)=\sum a_\sigma^2C(b_\sigma)$ with no cross terms. The columns are

$$
H_\sigma=C(b_\sigma)=\frac{|\det(v_r,v_t)|}{2}\int\chi_g^2\cdot c_i\int_0^{L_s}\psi^2\,x\,t_{\rm tan}\,dv, \tag{7.27}
$$

and Lemma 7.4 evaluates them to leading order:

$$
H_\sigma=h_\sigma\big(-A_cN-\sigma u_*K+e_\sigma\big),\qquad A_c=-c_0\sqrt{1+u_*^2},\qquad|e_\sigma|\le CS_*^{-1/2}. \tag{7.28}
$$

Here $h_\sigma>0$ is the same expression with $x^2$ in place of $x\,t_{\rm tan}$. The two leading columns $-A_cN\mp u_*K$ are the two edges of the cone: they have the same component against $N$ and opposite components along $K$. In Lean, [[NavierStokes.PartitionedCovariance.Pulse.wave_covariance]] evaluates the double average of a periodized pulse as $a^2$ times a prefactor times a one-dimensional column, the form of (7.27).

::: details The factors of (7.27) and the size of the error

The $1/2$ is the angular average of $\cos^2(k\Phi_\sigma)$, exact because $kp$ is a nonzero integer. The factor $|\det(v_r,v_t)|\,c_i$ is the area element of the rectangle in the coordinates $(\xi_g,v)$ on the band torus. The transverse integral of $\chi_g^2$ is an effective width of the rectangle, and the pulse integral of $\psi^2x\,t_{\rm tan}$ is the radial velocity $x$ times the tangential velocity, weighted by the time cutoff.

The column direction comes from the tangential part of the pulse, $t_{\rm tan}=x(-sK+c_0\sqrt{1+s^2}\,N)$ to leading order, evaluated at the midpoint where the weight $\psi^2x^2$ concentrates and $s=\sigma u_*$. The error is $CS_*^{-1/2}$ and not $C/S_*$: the weight $x^2$ is a Gaussian of width $\sqrt{L_s}$, so replacing $s(v)$ by its midpoint value costs the weighted average of $|v-L_s/2|/L_s$, which is of order $L_s^{-1/2}$. The same Gaussian gives $h_\sigma\asymp c_iL_s^{1/2}\asymp S_*^{-1/2}$.

:::

### Proposition 7.5: positive amplitudes

::: plain
When the {{c24.cone}} holds, the two by two system has a positive solution, and the amplitudes are its square roots. The leading waves then reproduce $\varepsilon$ times the target stress exactly, with no error left at this step.
:::

Let $H=[H_+|H_-]$. Then $|\det H|\ge c/S_*$ (7.29), and $y=H^{-1}T_{0,*}$ has

$$
h_\pm y_\pm=\frac12\Big(-\frac{T_N}{A_c}\mp\frac{T_K}{u_*}\Big)
$$

to leading order, where $T_N=T_{0,*}\cdot N$ and $T_K=T_{0,*}\cdot K$. Both are positive exactly when $|T_K|<(u_*/A_c)(-T_N)$, which is (7.1) with the choice of $u_*$. Setting $a_\sigma=\sqrt{y_\sigma}$ and $W_0=\sqrt\varepsilon\sum_\sigma a_\sigma b_\sigma$ gives

$$
C(W_0)=\varepsilon T_{0,*}. \tag{7.26}
$$

The squared partitions and the factor $Q^{-2A}$ of (7.30) turn these local identities into the physical stress. The amplitudes are large on the scale of the stress, $y_\sigma\asymp\sqrt{S_*}\,|T|$ by (7.29), because each column carries the small factor $h_\sigma\asymp S_*^{-1/2}$.

In Lean, [[NavierStokes.SmoothCovariance.reconstruct_amplitudes]] proves $H(a^2)=T$ for the square-root amplitudes under the positivity condition [[NavierStokes.SmoothCovariance.StrictCone]] on a $2\times2$ matrix and target. That predicate is stated through Cramer's rule, as positivity of the two signed areas between the target and each column relative to $\det H$, which uses only polynomial inequalities and avoids a division.

::: details Solving the two by two system

Reading the system $y_+H_++y_-H_-=T$ in the frame $(N,K)$, the $N$ components give $-A_c(h_+y_++h_-y_-)=T_N$ and the $K$ components give $-u_*(h_+y_+-h_-y_-)=T_K$, and I solve for the sum and the difference. The determinant bound is the same computation: $\det H$ is $h_+h_-$ times the determinant $-2A_cu_*$ of the leading columns, and $h_+h_-\asymp S_*^{-1}$. Substituting $A_c=|c_0|\sqrt{1+u_*^2}$ turns the positivity condition into $|c_0T_K/T_N|<u_*/\sqrt{1+u_*^2}$, which is how $u_*$ was chosen.

The exponents of the physical stress fit because $A=1/2+h$ and $\varepsilon=Q^h$: $Q^{-2A}\varepsilon T_{0,*}=Q^{-2A+h}(Q/q)^{A+1/2}T_0=Q^{-A+h+1/2}q^{-A-1/2}T_0=q^{-A-1/2}T_0$, and the squared slow cutoffs sum to one.

:::

### Proposition 7.6: signed increments

::: plain
Later cycles must change the stress by small amounts of either sign. Changing the amplitudes linearly around the fixed ones gives exactly the wanted change plus a quadratic rest, which passes to the next cycle, so the cone condition is paid once, for the leading stress.
:::

Linearize at the fixed amplitudes:

$$
d_\Sigma=H^{-1}(\Sigma/\varepsilon),\qquad\delta a_\sigma=\frac{(d_\Sigma)_\sigma}{2a_\sigma},\qquad L\Sigma=\sqrt\varepsilon\sum_\sigma\delta a_\sigma b_\sigma. \tag{7.31}
$$

To change $y_\sigma=a_\sigma^2$ by $(d_\Sigma)_\sigma$ to first order I change $a_\sigma$ by $(d_\Sigma)_\sigma/(2a_\sigma)$. The denominator is always the fixed positive $a_\sigma$ of Proposition 7.5, never an updated one, and it is bounded below by (7.25). Since $\Sigma$ does not depend on the angle or the auxiliary variable, the scalar $\delta a_\sigma$ comes out of the average, so $B(W_0,L\Sigma)=\varepsilon H(2a\odot\delta a)=\Sigma$ exactly and

$$
C(W_0+L\Sigma)=\varepsilon T_{0,*}+\Sigma+C(L\Sigma).
$$

So $L$ is a right inverse of the derivative of $C$ at $W_0$, with no sign condition on $\Sigma$. For $\Sigma\in\mathcal M_\alpha$ it gives $\eta_\beta L\Sigma\in\mathcal W_{\alpha-1/2}$ and a quadratic remainder $C(\eta_\beta L\Sigma)\in\mathcal M_{2\alpha-1}$ (7.32), which the next cycle treats as stress. Here $d_\Sigma$ is of order $\varepsilon^{\alpha-1}$ because of the division by $\varepsilon$, and the prefactor $\sqrt\varepsilon$ brings $L\Sigma$ to $\varepsilon^{\alpha-1/2}$. The square of that is $\varepsilon^{2\alpha-1}$, smaller than $\Sigma$ by the factor $\varepsilon^{\alpha-1}$, a gain whenever $\alpha>1$.

## Worked example: two pulses on one box

I take the illustrative background $F_0=1$, $g_0=(-3,1)$, chosen round rather than taken from the paper's profiles. So $|g_0|=\sqrt{10}$, $N_\theta=-0.9487$, $2F_0N_\theta=-1.897$ and

$$
\lambda_0^2=1.897\times(3.162-1.897)=2.400,\qquad\lambda_0=1.549,\qquad c_0=\frac{1.549}{-1.897}=-0.8165,
$$

which corresponds to $v_s=2+2c_0^2=10/3$. With $u_*=1$ and $\varepsilon k^2=1$, $B_s=\sqrt{1.549/2^{3/2}}=0.740$ and $A_c=0.8165\sqrt2=1.155$. The cone reachable with positive amplitudes is $|T_K|<0.866\,(-T_N)$. At the midpoint $v=30$ the two rates both equal $1.095$.

I solved the projected pulse equation numerically with $L_s=60$. The slope of the net rate at the midpoint is $-(\lambda_0/L_s)(2^{-3/2}+2\cdot2^{-3/2})=-0.0274$, so $\log P\approx-0.0137\,(v-30)^2$ predicts $e^{-12.3}\approx4.4\times10^{-6}$ at both ends, and the computed $P(0)=1.40\times10^{-5}$ and $P(L_s)=1.64\times10^{-6}$ bracket it. At the midpoint $y/x=-1.1565$ against the prediction $c_0\sqrt2=-1.1547$, a miss of $0.0018$ that is the $O(1/S_*)$ term of (7.21).

For the covariance I placed the two pulses on rectangles of half side $r_0=0.1$ at $(0.27,0.30)$ and $(0.73,0.68)$ of a band torus, with $c_i=2r_0/L_s$. Formula (7.27) gives

$$
H=\begin{pmatrix}0.002152&0.001266\\0.000894&-0.002134\end{pmatrix}
$$

in the $(\theta,z)$ components. For the target $T=10^{-2}(-N+0.45K)$, inside the cone,

$$
y=H^{-1}T=(1.3627,\ 4.0541),\qquad a=(1.1673,\ 2.0135),
$$

and brute quadrature of the covariance of $a_+b_++a_-b_-$ on a $1200^2$ torus grid with $16$ angles reproduces $T$ to $9.1\times10^{-7}$. The leading-order formula predicts $h_+y_+=\tfrac12(0.00866-0.0045)=0.00208$ and $h_-y_-=\tfrac12(0.00866+0.0045)=0.00658$, and the solved values are $0.00209$ and $0.00660$. The $-$ phase carries the larger amplitude because the target leans toward $+K$, the side of $H_-$.

![Left: the column integrands along the pulse for both phases, split into the N and K components. Right: the two columns as arrows in the stress plane, with the cone shaded and the target inside it.](assets/ch24-covariance.png "The covariance solve of Proposition 7.5 for the example. (a) The integrand $\psi^2x\,t_{\rm tan}/h_\sigma$ of (7.27) along the pulse, in the $(N,K)$ frame, shown on $10\le v\le50$. Outside that range it is below $10^{-5}$. It is concentrated near the midpoint. (b) The columns $H_\pm$ span the cone $|T_K|<0.866(-T_N)$. The target and the brute-quadrature covariance of the solved amplitudes coincide.")

In [Figure 24.4](#/chapter/oscillations-that-carry-momentum/figure-ch24-covariance) the $N$ parts of the two column integrands nearly coincide while the $K$ parts are mirror images, which is (7.28) seen along the pulse.

## Exact curls, retained tails, and the covariance remainder

::: plain
Three repairs turn the leading waves into exact fields: a curl potential makes each wave exactly divergence-free, a time cutoff adds only exponentially small terms, and the expanded covariance leaves only terms smaller than the stress being corrected.
:::

### Lemma 7.7: exact incompressibility

A velocity $t_me^{ikm\Phi}$ with $n_\Phi\cdot t_m=0$ is divergence-free only to leading order, since derivatives of $t_m$ remain. I take instead the curl of a potential,

$$
C_m=\frac{i\,n_\Phi\times t_m}{km|n_\Phi|^2},\qquad A_m=C_me^{ikm\Phi},\qquad\operatorname{curl}_*A_m=(t_m+r_m)e^{ikm\Phi}. \tag{7.38}
$$

Differentiating $e^{ikm\Phi}$ turns $\operatorname{curl}_*$ into the cross product with $ikm\,n_\Phi$, and $C_m$ is chosen so that this cross product returns $t_m$. The division by $|n_\Phi|^2$ is safe because Lemma 7.1 keeps $|n_\Phi|$ bounded below. The remainder has $r_m\in\mathcal W_{\alpha+1/2-\kappa_s}$ when $t_m\in\mathcal W_\alpha$: the factor $(km)^{-1}$ gains $\varepsilon^{1/2}$ because $k\ge\varepsilon^{-1/2}$, and one $D_r$ loses at most $\varepsilon^{-\kappa_s}$ by (6.32). In Lean the divergence of a spatial curl is [[NavierStokes.SpatialCurl.spatialDivergence_spatialCurl]].

::: details Why the curl reproduces the wave

In detail, $ikm\,n_\Phi\times C_m=-n_\Phi\times(n_\Phi\times t_m)/|n_\Phi|^2=t_m-n_\Phi(n_\Phi\cdot t_m)/|n_\Phi|^2$, and the last term is zero because $t_m\perp n_\Phi$. The remainder $r_m$ collects the derivatives of $C_m$ and of the cylindrical frame, and $D_z=\varepsilon\partial_Z$ costs nothing. The divergence of $\operatorname{curl}_*$ vanishes because the normalized derivatives commute, and the chain rule preserves this after evaluation at the phase map.

:::

### The time cutoff

::: plain
The cutoff {{c24.psi}} changes the wave only where its envelope is already exponentially small in $S_*$. Because $S_*=\ell^2$, such terms beat every power of {{c24.q}}, which is about $2^{-\ell}$, and so they count as flat errors.
:::

The Duhamel solution may reach both ends of the rectangle, so I multiply by $\psi$ from (6.16). On $0\le v\le L_s$,

$$
\hat t_m'+\mathcal K\hat t_m+m^2d\,\hat t_m+ikm\,n_\Phi\hat\pi_m+f_m=(1-\psi)f_m+\psi't_m. \tag{7.40}
$$

This is the product rule for $\hat t_m=\psi t_m$ and $\hat\pi_m=\psi\pi_m$. The right side is what the cutoff breaks: the part of the source outside the plateau of $\psi$, and the derivative of $\psi$ times the solution. In Lean, [[NavierStokes.SelectedPrimaryDynamics.harmonicResidual_re_eq_good_add_excluded]] shows that where the amplitude solves the principal equation, the harmonic residual of the cut field is the good coefficient plus the excluded slot error [[NavierStokes.LinearWaveBounds.excludedSlotError]] of (7.40).

::: details Why the tails are flat

Both terms on the right vanish on $|v-L_s/2|\le L_s/5$, and where they do not, (7.16) supplies a factor $S_*^Ce^{-cS_*}$. Converting to physical variables costs $Q^{-M}$ and $q^{-N}$, and

$$
q^{-N}Q^{-M}S_*^Ce^{-cS_*}\le C_N\exp\big(-c\ell^2+(M+N)\ell\log2+2C\log\ell\big)\to0,
$$

so these tails are flat in $q$. In the exponent the quadratic term $-c\ell^2$ wins over the linear term once $\ell$ exceeds a multiple of $(M+N)/c$, whatever $M$ and $N$ are. With $S_*=\ell$ the exponent would be $\ell\,(-c+(M+N)\log 2)$ plus a logarithm, which is negative only for $M+N$ below $c/\log2$, a fixed order of flatness instead of every order. This is why $S_*=\ell^2$ and not $\ell$.

:::

### Corollary 7.8: the covariance of the corrected velocities

::: plain
During the iteration the waves carry earlier errors, and each new increment has its own curl remainder. The covariance expansion leaves three terms beyond the wanted change, each smaller by a positive power of $\varepsilon$ and none needing a sign condition, so the cycle can repeat.
:::

During the iteration the wave field is $U=W_0^{\rm as}+E$ with $E\in\mathcal W_\rho$, and the new increment is $V=L^{\rm as}\Sigma+R$ with curl remainder $R\in\mathcal W_{\alpha-\kappa_s}$. The exponent of $R$ is that of $L^{\rm as}\Sigma$, namely $\alpha-1/2$, plus the gain $1/2-\kappa_s$ of Lemma 7.7. Expanding the quadratic map,

$$
C(U+V)-C(U)=\Sigma+B(E,L^{\rm as}\Sigma)+B(U,R)+C(V), \tag{7.41}
$$

with $B(E,L^{\rm as}\Sigma)\in\mathcal M_{\rho+\alpha-1/2}$, $B(U,R)\in\mathcal M_{\alpha+1/2-\kappa_s}$ and $C(V)\in\mathcal M_{2\alpha-1}$ (7.42). The expansion is two lines: $C(U+V)-C(U)=B(U,V)+C(V)$, then $B(U,V)$ splits as $B(W_0^{\rm as},L^{\rm as}\Sigma)+B(E,L^{\rm as}\Sigma)+B(U,R)$, and the first of these is $\Sigma$ by Proposition 7.6. Each class exponent is the sum of the exponents of the two factors, with $U\in\mathcal W_{1/2}$.

Relative to $\Sigma\in\mathcal M_\alpha$ the three remainders gain $\varepsilon^{\rho-1/2}$, $\varepsilon^{1/2-\kappa_s}$ and $\varepsilon^{\alpha-1}$, and none requires a sign condition on the accumulated stress. They are gains when $\rho>1/2$ and $\alpha>1$, and the middle one holds always, since $\kappa_s<1/2$. [Closing the iteration](#/chapter/closing-the-iteration) feeds these remainders back as the next stress.
