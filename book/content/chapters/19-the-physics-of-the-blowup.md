---
number: 19
slug: the-physics-of-the-blowup
title: The physics of the blowup
summary: A slender vortex column collapses onto the origin, spinning up as it shrinks. The imbalance it leaves in the surrounding annulus is paid for by growing and decaying waves, and a heat-equation swirl outside lets the whole flow be cut off smoothly.
phases: [ns-physics]
---

::: plain
Any velocity field defines a force, so choosing the force is free. The theorem asks for a velocity field that blows up while the force it defines stays smooth. Each term of that force grows like a negative power of the time left, and the construction has to make these powers cancel to every order.
:::

Any velocity field defines a force. Given a smooth divergence-free $u$ and a pressure $p$ on $\mathbb R^3\times[0,1)$, set

$$
f := \partial_t u + (u\cdot\nabla)u - \nu\Delta u + \nabla p .
$$

Then $(u,p,f)$ solves the forced Navier–Stokes equations by definition. The content of Theorem 1.1 of the paper is that one can choose $u$ so that $\|u(t)\|_{L^\infty}\to\infty$ as $t\uparrow 1$, while $f$ and every one of its derivatives extend smoothly through $t=1$, the energy $\sup_t\|u(t)\|_{L^2}$ stays finite, and everything lives in a fixed compact set. The individual terms of the residual may blow up, but their sum may not. In Lean the theorem is [[NavierStokesR3.theorem_1_1]], a proof of `ProblemStatement.breakdownStatement`, and [Whole space and torus breakdown](#/chapter/whole-space-and-torus-breakdown) assembles its proof. The proofs are OpenAI's. I explain them as I understand them from formalizing the Lean.

::: details The Lean statements

The fields of [[NavierStokesR3.theorem_1_1]] also satisfy [[NavierStokesR3.theorem_1_1_with_initial_rest]], which adds that the velocity and pressure vanish near $t=0$, and [[NavierStokesR3.theorem_1_1_with_dissipation]], which adds the energy identities of Lemma 10.4.

:::

Viscosity plays no role in the choice of flow. If $(u,p,f)$ works at viscosity one, then

$$
u_\nu(x,t)=\sqrt\nu\,u(x/\sqrt\nu,t),\qquad p_\nu(x,t)=\nu\,p(x/\sqrt\nu,t),\qquad f_\nu(x,t)=\sqrt\nu\,f(x/\sqrt\nu,t)
$$

works at viscosity $\nu$ with the same singular time. This is [[NavierStokesR3.ViscosityScaling.candidate_at_viscosity]]. From here on $\nu=1$.

::: details Checking the scaling

Each $x$-derivative brings a factor $1/\sqrt\nu$, and time is not rescaled. So $\partial_tu_\nu$ carries $\sqrt\nu$, the transport term carries $\sqrt\nu\cdot\sqrt\nu/\sqrt\nu=\sqrt\nu$, the viscous term $\nu\Delta u_\nu$ carries $\nu\cdot\sqrt\nu/\nu=\sqrt\nu$, and $\nabla p_\nu$ carries $\nu/\sqrt\nu=\sqrt\nu$. Every term picks up the same factor, so the equation at viscosity $\nu$ is the equation at viscosity one multiplied by $\sqrt\nu$. The exponents of the rescaling are forced by asking for this, with time left alone so that the singular time stays at one.

:::

The flow has three parts, from the inside out. An inner core is a {{c19.selfsimilar}} vortex that collapses onto the origin. An annulus around it is where the core is joined to the outside, and where oscillatory pulses supply the momentum flux the join is missing. An exterior is an exact swirling solution of the heat equation, which has smooth limits at $t=1$ and can be cut off.

## Inner core

::: plain
The heart of the flow is a column of fluid spinning about the vertical axis, the same at every angle around it. It shrinks onto the origin as $t$ approaches one, and this is where the speed becomes infinite. Everything else in the construction exists to make this core compatible with a smooth force.
:::

I use cylindrical coordinates $x=(r\cos\theta,r\sin\theta,z)$ about the vertical axis, with velocity components $u_r$ (toward or away from the axis), $u_\theta$ (around it) and $u_z$ (along it). The leading flow $u^{(0)}$ is axisymmetric. Its components depend on $(r,z,t)$ and not on $\theta$.

Axisymmetry turns a problem in three space variables into one in two, $(r,z)$, which is what makes explicit profiles possible.

### What the fluid does

In the middle of the core, fluid spirals inward toward the axis. Near the plane $z=0$ there is a dividing layer, with fluid leaving upward above it and downward below it. Farther from the middle plane the profile also contains radial outflow. Pressure decreases toward the axis and supplies the centripetal force $u_\theta^2/r$.

Two mechanisms drive the spin-up. The first is angular momentum transport: a particle feeling no torque conserves $ru_\theta$, so moving inward raises $u_\theta$. Viscosity carries angular momentum back outward, and the growing swirl reflects the balance between inward transport and viscous loss. The second is incompressibility. Fluid arriving at the axis cannot pile up, so the axial outflow removes it, and the inflow can continue. The streamlines in [Figure 19.1](#/chapter/the-physics-of-the-blowup/figure-ch19-collapsing-core) show both: inflow near $z=0$, turning into axial outflow near the axis.

For a sense of size: a parcel that keeps $ru_\theta$ and moves from radius $1$ to radius $1/2$ doubles its swirl speed. The collapse keeps doing this at every scale, and the time available at each halving of the radius shrinks by a factor four, because the radius goes like $\tau^{1/2}$.

![A collapsing vortex core in the r z plane, with swirl speed as colour, meridional streamlines, and the core boundary shrinking toward the origin, and beside it the three scale laws on log axes with a moving marker.](assets/ch19-collapsing-core.png "The collapsing core. Left: the swirl $u_\theta$ (colour, $\log_{10}$) and streamlines of $(u_r,u_z)$ in the $(r,z)$ plane, with the core $X\le 2$, $|\eta|\le 1/2$ outlined. The similarity coordinates are exact. The profiles $E$, $U$ are illustrative stand-ins with the right axis and tail behaviour, $u_r$ comes from exact incompressibility, and $h=0.15$ is exaggerated so the anisotropy is visible. Right: the radial length $\tau^{1/2}$, axial length $\tau^{1/2-h}$ and swirl speed $\tau^{-1/2-h}$.")

The animation below runs the same field from $\tau=0.6$ down to $\tau=0.02$.

![Animation of the collapsing core from tau 0.6 to tau 0.02.](assets/ch19-collapsing-core.gif "Animation of Figure 19.1. The core outline shrinks radially faster than axially, while the peak swirl rises.")

### Similarity scales

::: plain
The core is self-similar: at each time it is the same shape after rescaling. Its width shrinks like the square root of the time left and its height shrinks slightly more slowly, by a small extra power $h$, so the core becomes an ever thinner column. Its swirl and axial speeds grow slightly faster than one over the square root of the time left.
:::

Write $\tau=1-t$ for the time left, fix $0<h<1/100$, and put

$$
A=\tfrac12+h,\qquad D=\tfrac12-h .
$$

$A$ is the exponent of the speed and $D$ the exponent of the axial length, as the next two displays show. They are tied to $h$ in opposite directions: making the core longer relative to its width goes with making it faster.

The core is self-similar with different radial and axial scales:

$$
\ell_r\asymp\tau^{1/2},\qquad \ell_z\asymp\tau^{1/2-h},\qquad \frac{\ell_z}{\ell_r}\asymp\tau^{-h}\to\infty .
$$

Both lengths go to zero, but the radius goes faster, so the core becomes an ever more slender column. Its volume is of order $\ell_r^2\ell_z=\tau^{3/2-h}$. The velocity scales are

$$
|u^{(0)}_\theta|,\ |u^{(0)}_z|\asymp\tau^{-1/2-h},\qquad |u^{(0)}_r|=O(\tau^{-1/2}).
$$

These are typical sizes across the core. On the axis itself $u_\theta=0$, as regularity requires. The axial velocity is not zero on the axis: [[NavierStokes.AnnularSlowBase.origin]] proves that the background velocity at the origin is exactly $(1-t)^{-A}j\,e_z$ for a fixed axis constant $j$, and [[NavierStokes.AnnularSlowBase.axis_tendsto]] proves that its norm tends to infinity as $t\uparrow1$.

The radial speed is smaller than the other two by the factor $\tau^{h}$, and incompressibility explains this. The axial outflow $u_z$ changes over the length $\ell_z$ and the radial inflow $u_r$ over the length $\ell_r$, and the divergence condition balances $u_r/\ell_r$ against $u_z/\ell_z$. So $u_r\asymp u_z\,\ell_r/\ell_z\asymp\tau^{-1/2-h}\tau^{h}=\tau^{-1/2}$.

The exponent $\tfrac12$ in $\ell_r$ is the parabolic one: radial diffusion $\partial_r^2+\frac1r\partial_r$ acting on a length $\tau^{1/2}$ gives a rate $\tau^{-1}$, which matches $\partial_t$. The swirl exponent $-\tfrac12-h$ is slightly stronger than the parabolic $-\tfrac12$. That extra $h$ is what makes the swirl Reynolds number grow.

The reason $h$ must be small is that the whole background is an expansion in powers of $\tau^{2h}$, the parameter of the next subsection. A small $h$ keeps the anisotropy slow, and the paper needs $h<1/100$ for its estimates.

### Reynolds numbers and the leading balance

::: plain
A {{c19.reynolds}} compares how fast fluid crosses a length with how fast viscosity smooths over it. For the swirl it grows without bound, while for the radial inflow it stays of order one.
:::

For a speed $U$ and length $\ell$, the Reynolds number $U\ell/\nu$ compares the diffusion time $\ell^2/\nu$ to the transit time $\ell/U$. Using the core radius,

$$
Re_\theta=\frac{|u_\theta|\ell_r}{\nu}\asymp\tau^{-h}\to\infty,\qquad Re_r=\frac{|u_r|\ell_r}{\nu}=O(1).
$$

The fluid makes more and more turns per radial diffusion time, while radial inflow and viscosity stay in balance. The rates in the tangential equations are

$$
\frac{|u_r|}{\ell_r}=O(\tau^{-1}),\qquad \frac{|u_z|}{\ell_z}\asymp\tau^{-1},\qquad \frac{\nu}{\ell_r^2}\asymp\tau^{-1},
$$

so radial diffusion, radial transport and axial transport all enter the leading balance with $\partial_t$. Axial diffusion is weaker by

$$
\frac{\nu/\ell_z^2}{\nu/\ell_r^2}=\frac{\ell_r^2}{\ell_z^2}\asymp\tau^{2h}\to0 .
$$

This small ratio is the expansion parameter of the whole background construction. The leading profiles solve the equations with axial viscosity dropped, and the corrections come in powers $q^{2nh}$, one power of $\tau^{2h}$ per order ([Correcting to every order](#/chapter/correcting-to-every-order)).

This parameter goes to zero slowly. With $h=1/200$ it is still $0.871$ at $\tau=10^{-6}$, so the expansion is not small in any numerical sense at reachable times. It works because it is carried to every order and each order is proved exactly, not because its first terms are accurate.

### A worked example: the scales at $\tau=0.1$, $0.01$, $0.001$

Take $h=1/200$ as an illustration. The Lean proof does not fix a number. It picks $h$ inside $(0,1/100)$ by an existence argument, and [[NavierStokes.LocalAngularGrowth.selected_exponent_small]] records $0<h<1/100$ for the chosen value. With $A=0.505$ and $D=0.495$:

| $\tau$ | $\ell_r=\tau^{1/2}$ | $\ell_z=\tau^{0.495}$ | $\ell_z/\ell_r=Re_\theta=\tau^{-h}$ | swirl $\tau^{-0.505}$ | volume $\tau^{1.495}$ | energy $\tau^{0.485}$ |
|---|---|---|---|---|---|---|
| $0.1$ | $0.3162$ | $0.3199$ | $1.0116$ | $3.199$ | $3.20\times10^{-2}$ | $0.3273$ |
| $0.01$ | $0.1000$ | $0.1023$ | $1.0233$ | $10.233$ | $1.02\times10^{-3}$ | $0.1072$ |
| $0.001$ | $0.0316$ | $0.0327$ | $1.0351$ | $32.734$ | $3.27\times10^{-5}$ | $0.0351$ |

The anisotropy is real but slow: after three decades of $\tau$ the column is only $3.5\%$ taller than it is wide, in units where both started equal. That is why [Figure 19.1](#/chapter/the-physics-of-the-blowup/figure-ch19-collapsing-core) exaggerates $h$ to $0.15$. Each decade of $\tau$ multiplies the swirl by $10^{0.505}=3.199$, just above the parabolic factor $\sqrt{10}=3.162$. The core energy $E_{\rm core}\asymp\tau^{3/2-h}\cdot\tau^{-1-2h}=\tau^{1/2-3h}$ goes to zero even though the speed diverges.

The dissipation scale is $D_{\rm core}\asymp\tau^{3/2-h}\cdot\tau^{-2-2h}=\tau^{-1/2-3h}$, the volume times $|\nabla u|^2$, which is the speed squared divided by the width squared, $\tau^{-1-2h}\cdot\tau^{-1}$. This diverges, $3.27$, $10.7$, $35.1$ at the three times, but it is integrable because $1/2+3h<1$. With $\tau_0=0.1$,

$$
\int_0^{0.1}\tau^{-0.515}\,d\tau=\frac{0.1^{0.485}}{0.485}=\frac{0.3273}{0.485}=0.675 .
$$

The integral is the total energy the core can lose to viscosity over the last tenth of the time, and it is finite.

The requirement is $h<1/6$, which $h<1/100$ satisfies with room to spare. The Lean energy bound for the localized fields is [[NavierStokesR3.CompactEnergy.uniform_finite_energy]], with the balance law [[NavierStokesR3.CompactEnergy.energy_balance]].

### Why the core is slightly asymmetric

The core must provide enough shear at its outer edge to amplify the pulses of the next section. Away from the middle plane, axial flow brings angular momentum from faster-rotating layers, and this supports a steep radial decrease of angular velocity, which is the rotational amplification mechanism. With exact reflection symmetry $z\mapsto-z$, this transport would vanish at $z=0$. Symmetry would also force $u_z(r,0,t)=0$, because under $z\mapsto-z$ a symmetric flow has $u_z(r,-z,t)=-u_z(r,z,t)$, and at $z=0$ this says $u_z=-u_z$. So there would be no radial shear of $u_z$ there to take over.

The paper therefore gives the axial profile a small upward bias, with $u_z(r,0,t)\ne0$. The layer where rotational amplification is weak and the layer where axial shear vanishes are then at different heights, so at every height at least one of the two mechanisms is available. In Figure 19.1 the bias shows as the dividing streamline sitting slightly below $z=0$.

## Annulus and pulses

::: plain
The spinning core has to be joined to a slower outer flow, and in the ring-shaped band where they meet the equations do not balance. A force that made up the difference would blow up. The central idea of the Navier–Stokes paper is to let the fluid itself, through oscillating pulses added in the band, supply the missing push.
:::

At the edge of the core, the inner vortex must be joined to an exterior flow whose speed decreases with radius. The profiles solve their leading equations inside the core and outside, but the join leaves an imbalance in between. For the background alone, the force needed to sustain this imbalance blows up as $t\uparrow1$. That force cannot be the smooth $f$ of the theorem.

The size of that force follows from the scales above. The imbalance lives at the core scale, where the momentum equation's terms are of size speed over time, $\tau^{-1/2-h}\cdot\tau^{-1}=\tau^{-3/2-h}$. A force of that size at $\tau=0.001$ is already about $3.3\times10^4$ in these units, and it grows without bound.

### The imbalance as a stress

::: plain
The missing push in the band has a special form: it is the radial divergence of a {{c19.stress}}, a flux of angular and axial momentum. The profiles are built so that this stress vanishes outside a fixed band, which says the band exerts no net torque and no net axial force.
:::

The residual in the annulus has a special form. Let $R_\theta$, $R_z$ be the tangential momentum residuals of the leading field, keeping radial viscosity and dropping axial viscosity. I write them as cylindrical divergences of a stress $T=(T_{r\theta},T_{rz})$,

$$
R_\theta=-\Big(\partial_r+\frac2r\Big)T_{r\theta},\qquad R_z=-\Big(\partial_r+\frac1r\Big)T_{rz},
$$

which, with regularity at the axis, determines

$$
T_{r\theta}(r)=-\frac1{r^2}\int_0^r s^2R_\theta(s)\,ds,\qquad T_{rz}(r)=-\frac1r\int_0^r sR_z(s)\,ds .
$$

The different weights $2/r$ and $1/r$ come from what is being transported. $T_{r\theta}$ is a flux of angular momentum, and angular momentum carries an extra factor $r$, so its divergence has the extra $1/r$. $T_{rz}$ is a flux of axial momentum, which is an ordinary vector component.

::: details From the divergence to the formula for the stress

The two operators are exact derivatives after a weight: $(\partial_r+2/r)T=r^{-2}\partial_r(r^2T)$ and $(\partial_r+1/r)T=r^{-1}\partial_r(rT)$. So $R_\theta=-r^{-2}\partial_r(r^2T_{r\theta})$, and integrating $r^2R_\theta$ from the axis gives $r^2T_{r\theta}(r)=-\int_0^rs^2R_\theta\,ds$, where regularity at the axis makes $r^2T_{r\theta}$ vanish at $r=0$. The formula for $T_{rz}$ is the same computation with weight $r$. For $r$ beyond the band, $T_{r\theta}$ is the whole integral $-\int_0^\infty s^2R_\theta\,ds$ divided by $r^2$, which is why vanishing outside is exactly the zero-moment condition below.

:::

The profiles are built so that $T$ is nonzero only for $X_a<X<X_b$, a band of fixed similarity radii. Vanishing inside is the statement that the inner profile solves its equations. Vanishing outside needs more: $\int_0^\infty r^2R_\theta\,dr=0$ and $\int_0^\infty rR_z\,dr=0$, which say the annulus exerts no net torque and no net axial force. They follow from the exterior moment identities of Lemma A.8, and matching five cumulative radial integrals at the joining radius (Lemma 4.4) keeps them in force. Both are in [The leading order flow](#/chapter/the-leading-order-flow).

::: details The stress identity in Lean

After all the background corrections, the Lean statement of this structure is [[NavierStokes.AnnularSlowBase.residual_identity]]:

```lean
-- from NavierStokes.Base
theorem residual_identity (upper : ℝ) (B : ℕ) (z : ProblemStatement.SpaceTime) :
    ProblemStatement.navierStokesResidual (velocity H v upper B) (pressure H v upper B) z.1 z.2 =
      stressForce H v upper B z + error H v upper B z :=
  BaseResidual.navierStokesResidual_eq_baseStressForce_add_baseResidual _ _ _ _ z
```

The `stressForce` term is the negative divergence of the annular stress. The `error` term is flat: every derivative is $O(q^n)$ for every $n$, which is [[NavierStokes.AnnularSlowBase.error_jetRate]]. So the entire difficulty sits in one explicit, compactly supported stress.

The identity itself is an equality of functions with a one-line proof. The analysis is all in the two properties of its right side.

:::

### Letting the fluid carry the stress

::: plain
A perturbation added to the flow brings its own momentum flux, the averages of products of its velocity components. Each component of a ring of oscillating pulses averages to zero, but a product such as outward speed times azimuthal speed does not, and that product can be made to match the stress.
:::

Instead of applying $-\nabla\cdot T$ as a force, the construction lets the fluid supply it. For a divergence-free increment $w$ with pressure $\pi$,

$$
R(u_B+w,p_B+\pi)=R(u_B,p_B)+L_{u_B}(w,\pi)+\nabla\cdot(w\otimes w).
$$

This is the residual expanded in powers of $w$. The zeroth order term is the background residual, the first order term is the linearized operator applied to $w$, and the quadratic term is exact because the equation is quadratic. There are no higher terms. For divergence-free $w$ the transport term $(w\cdot\nabla)w$ equals $\nabla\cdot(w\otimes w)$, which is how the quadratic term becomes a divergence.

The quadratic term $\nabla\cdot(w\otimes w)$ is an internal momentum flux. If the averaged products $\langle w_rw_\theta\rangle$ and $\langle w_rw_z\rangle$ equal $T$ to leading order, their divergence cancels the stress divergence of the background.

The perturbation is a sequence of spatially oscillatory pulses. Each is localized in radius, height and time, and wraps around a complete ring. Their cylindrical velocity components have zero angular average, but their products need not. Outward motion with an azimuthal surplus and inward motion with a deficit both increase the outward flux of angular momentum. Reversing both signs leaves the product unchanged. The same holds for axial momentum.

Two waves $w_r=a\cos\phi$ and $w_\theta=b\cos\phi$ in the same phase $\phi$ each average to zero over a period, while their product averages to $ab/2$. The amplitudes set the size of the flux and the relative phase sets its sign, and the linear terms in $w$ oscillate and average away.

### Where the energy comes from

The pulses are seeded by an exponentially small force and grow by extracting energy from the background shear. For the homogeneous linear problem $L_{u_B}(w,\pi)=0$,

$$
\frac{d}{dt}\frac12\int|w|^2=-\sum_{i,j}\int w_iw_j\,\partial_j(u_B)_i-\int|\nabla w|^2 .
$$

The first term exchanges energy with the background and the second dissipates it. The same products $w_iw_j$ that carry the stress also set the energy exchange, so the pulses are chosen so that their correlations extract energy from the shear.

::: details Where the energy identity comes from

The linear equation is $\partial_tw+(u_B\cdot\nabla)w+(w\cdot\nabla)u_B-\Delta w+\nabla\pi=0$. I take the dot product with $w$ and integrate. The transport term $\int w\cdot(u_B\cdot\nabla)w=\frac12\int u_B\cdot\nabla|w|^2$ vanishes after integration by parts because $u_B$ is divergence-free, and the pressure term vanishes because $w$ is. The viscous term gives $-\int|\nabla w|^2$. The term $(w\cdot\nabla)u_B$ is the only one left, and it gives $-\sum\int w_iw_j\partial_j(u_B)_i$. So the background advects the pulse without changing its energy, and only its gradient can feed or drain it.

:::

In a rotating flow, an azimuthal surplus is flung outward. If angular velocity decreases fast enough with radius, the parcel arrives among slower fluid and its surplus grows. Surplus and outward motion reinforce each other, which gives exponential growth whenever this beats viscous damping. Axial shear contributes in the same way.

### A pulse grows, then dies

The shear also tilts the wave. Fluid at different radii advects the pattern at different speeds, so the radial component of the wavevector keeps growing. The pulses are oriented so that this shortens the radial wavelength. Two things follow. Tilting weakens the amplification, and a shorter wavelength raises $|\xi|^2$ and hence the viscous damping. The initial wavelength is chosen so that growth wins at first and damping wins later.

::: details The envelope formula

Chapter 24 makes this exact. In the pulse coordinate $v\in[0,L_s]$ of one slot, let $s(v)$ be the ratio of the radial wavenumber to the tangential one. By (7.2), $s(v)=\pm(u_*/2+u_*v/L_s)$, which runs linearly through $u_*$ at the midpoint. The reference growth rate and damping are

$$
\lambda(v)=\frac{\lambda_0}{\sqrt{1+s^2}},\qquad d_{\rm ref}(v)=\frac{\lambda_0(1+s^2)}{(1+u_*^2)^{3/2}},
$$

by (7.10) and (7.11), with the constant $B_s$ of (7.2) chosen to make the two cross exactly at $s=u_*$. The envelope

$$
P(v)=\exp\int_{L_s/2}^{v}\big(\lambda(w)-d_{\rm ref}(w)\big)\,dw
$$

of (7.12) is therefore $1$ at the midpoint, at most $1$ everywhere, and Gaussian-like on either side (7.16).

The shapes of the two rates have a direct reading. The factor $1/\sqrt{1+s^2}$ in $\lambda$ is the cosine of the tilt angle of the crests, and a more tilted wave draws less from the shear. The factor $1+s^2$ in $d_{\rm ref}$ is $|\xi|^2$ in units of the tangential wavenumber, and viscous damping is proportional to $|\xi|^2$. The net rate $\lambda-d_{\rm ref}$ is decreasing in $v$ and zero at the midpoint, so $\log P$ has its maximum there. With the constants of Figure 19.3 its slope at the midpoint is $-(3/40)/2^{3/2}=-0.0265$, so near the peak $\log P\approx-0.0133\,(v-L_s/2)^2$. At $v=L_s/4$ this predicts $e^{-1.33}=0.266$, between the computed values $0.281$ at $v=L_s/4$ and $0.252$ at $v=3L_s/4$.

With the constants of [Figure 19.3](#/chapter/the-physics-of-the-blowup/figure-ch19-pulse-envelope), the rates at the start are $\lambda(0)=1/\sqrt{1.25}=0.894$ and $d_{\rm ref}(0)=1.25/2^{3/2}=0.442$, so the net growth rate is $0.452$. At the end, $\lambda(L_s)=1/\sqrt{3.25}=0.555$ and $d_{\rm ref}(L_s)=3.25/2^{3/2}=1.149$, so the net rate is $-0.594$. At the midpoint both equal $1/\sqrt2=0.707$. The endpoint values come from $s(0)=1/2$ and $s(L_s)=3/2$, which give $1+s^2=1.25$ and $3.25$. Integrating the net rate gives $P(0)=0.0081$ and $P(L_s)=0.0032$. Between the ends the envelope passes through $0.043$ at $v=0.1L_s$, $0.44$ at $0.3L_s$, $0.42$ at $0.7L_s$ and $0.027$ at $0.9L_s$.

:::

![Top: five wave patterns of increasing tilt and amplitude rising then falling. Bottom left: growth and damping rates crossing at the midpoint. Bottom right: a bell shaped envelope with peak one.](assets/ch19-pulse-envelope.png "One pulse, computed from (7.2), (7.10) to (7.12) with $\lambda_0=1$, $u_*=1$, $L_s=40$ (illustrative, the proof fixes these per label). Top: the pattern $P(v)\cos 2\pi(s(v)R+Y)$ in a local radial and tangential window. The fronts turn as $s$ grows. Bottom: growth $\lambda$ falls and damping $d_{\rm ref}$ rises, crossing at $v=L_s/2$, and the envelope $P$ peaks there.")

The envelope is not symmetric: its right side falls faster, because the net rate at the end is larger in size than at the start. In the proof $L_s\asymp S_*=\ell^2$ grows with the {{c19.dyadic}}, so the endpoint values are exponentially small in $\ell^2$. The reason is that $\log P$ is an integral of a rate of fixed size over a length $L_s$, and $s$ depends only on $v/L_s$, so doubling $L_s$ doubles $\log P$ at the endpoints and squares the endpoint values. This is why the time cutoff that starts and stops each pulse costs only flat errors. The Lean form of the pulse equation for the unit pulse is [[NavierStokes.SelectedSignedDynamics.unitPulse_ode]].

### Two families and many scales

::: plain
The stress has two components, so two families of pulses are needed, and because their coefficients are squared amplitudes the stress must be a positive combination of the two. Pulses are laid on finer scales as the core shrinks, and they are weaker than the swirl only by a factor that goes to zero slowly.
:::

The stress has two components, so one family of pulses is not enough. The paper uses two families with different ratios of radial angular-momentum flux to radial axial-momentum flux, with covariance vectors $v_1,v_2$, and writes

$$
T=c_1v_1+c_2v_2,\qquad c_1,c_2>0 .
$$

The coefficients become squared amplitudes, so they must be positive: $T$ must lie inside the cone spanned by $v_1,v_2$. This {{c19.cone}} condition is a constraint on the profiles, enforced in [The leading order flow](#/chapter/the-leading-order-flow) and used in [Oscillations that carry momentum](#/chapter/oscillations-that-carry-momentum). In Lean, the identity that the averaged covariance of the summed pulses equals a partition factor times the leading stress is proved inside [[NavierStokes.SelectedPrimaryCovariance.averagedDefect_meanClass]], which uses it to place the remaining defect in every mean class.

Pulses are arranged on successively finer spatial and temporal scales as the singularity approaches. The amplitude and wavelength scale as

$$
A_{\rm wave}\asymp q^{-1/2-h/2},\qquad \ell_{\rm wave}\asymp q^{1/2+h/2},
$$

so $A_{\rm wave}^2\asymp q^{-1-h}$ and $A_{\rm wave}^2/q^{1/2}\asymp q^{-3/2-h}$, the size of the stress divergence $\partial_rT$. Compared with the background, $A_{\rm wave}/|u_\theta|\asymp q^{h/2}$: the pulses are weaker than the swirl, but only by a slowly vanishing factor.

::: details Why the amplitude has this exponent

The amplitude exponent is forced by the stress. The stress divergence has the size of the background residual, $q^{-3/2-h}$, and dividing by the radial derivative $q^{-1/2}$ gives $T\asymp q^{-1-h}$. The pulses carry $T$ through their squared amplitude, so $A_{\rm wave}^2\asymp q^{-1-h}$ and $A_{\rm wave}\asymp q^{-1/2-h/2}$. With $h=1/200$ the ratio $q^{h/2}$ is $0.983$ at $q=10^{-3}$ and $0.966$ at $q=10^{-6}$, so the waves are almost as strong as the swirl at any reachable scale.

:::

## Exterior flow and localization

Beyond the annulus, the flow is purely azimuthal and independent of height. Fluid circles the axis with speed decreasing in $r$, pressure supplies the centripetal acceleration, and the swirl evolves by viscous diffusion alone. For $u=K(r,\tau)e_\theta$ and $p=-\int_r^\infty K^2/\rho\,d\rho$, the Navier–Stokes residual vanishes exactly when

$$
-\partial_\tau K=\partial_r^2K+\frac1r\partial_rK-\frac1{r^2}K .
$$

I call this solution the heat exterior, as the paper does. It needs no force.

::: details Why a pure swirl reduces to one heat equation

For $u=Ke_\theta$ with $K$ independent of $\theta$ and $z$, the velocity is divergence-free and the transport term is $(u\cdot\nabla)u=-(K^2/r)e_r$, the centripetal acceleration. The pressure above has $\partial_rp=K^2/r$, so the radial equation balances exactly. The azimuthal component of $\Delta(Ke_\theta)$ is $\partial_r^2K+\frac1r\partial_rK-\frac1{r^2}K$, where the last term comes from the turning of the unit vector $e_\theta$. So the azimuthal equation is $\partial_tK$ equal to that operator, and $\partial_t=-\partial_\tau$ gives the display. The axial equation is $0=0$.

:::

### The exterior formula

The paper's (4.29) writes the exterior profile as $E=c_\infty X^{-A}H(2(1-\eta^2)/X)$ with

$$
H(Z)=\frac1{\Gamma(1+h)}\int_0^\infty e^{-v}v^h(1+Zv)^{-h}\,dv .
$$

The normalizing constant is chosen so that $H(0)=1$, since $\int_0^\infty e^{-v}v^h\,dv=\Gamma(1+h)$. For $Z>0$ the factor $(1+Zv)^{-h}$ is below one, so $H$ decreases from one, and because $h$ is small it decreases very slowly.

At $z=0$ I have $q=\tau$, $\eta=0$ and $2/X=4\tau/r^2$, so in physical variables

$$
K(r,\tau)=c_\infty\Big(\frac{r^2}{2}\Big)^{-A}H\Big(\frac{4\tau}{r^2}\Big).
$$

Since $H(0)=1$, the terminal profile at $\tau=0$ is the power law $c_\infty(r^2/2)^{-1/2-h}$, which is smooth at every $r>0$. For fixed $r$, $K$ is a smooth function of $\tau$ up to $\tau=0$. The only place where the exterior formula would blow up is $r\to0$, and there the core has replaced it. In Lean, the exterior clause of the local theorem is [[NavierStokes.LocalPaper.Properties.exterior]]: there the potential vanishes, the velocity and pressure are the heat swirl [[NavierStokes.BaseExterior.heatVelocity]] and its pressure, and the residual is zero. The smoothness of the heat coefficient up to $t=1$ at every positive radius is [[NavierStokes.BaseExterior.heatCoefficient_contDiffOn_closed]]. For the background, [[NavierStokes.AnnularSlowBase.exterior_fields_eq_heat]] identifies its exterior fields with the heat swirl, and [[NavierStokes.AnnularSlowBase.exterior_residual_zero]] records that the residual vanishes there.

Written out, the terminal profile is $c_\infty2^Ar^{-1-2h}$: the swirl at time one falls off a little faster than $1/r$, the profile of a line vortex. The variable $Z=4\tau/r^2$ explains where the exterior still moves: $Z$ is small, and $H$ close to one, wherever $r$ is large compared with $\sqrt\tau$. The time dependence is confined to a neighbourhood of the axis that shrinks like the core.

![Left: the ratio of the exterior swirl to its terminal profile against radius for four times, each dropping below one near r equal to the square root of tau. Right: swirl at three fixed radii levelling off as tau goes to zero, against the diverging core scale.](assets/ch19-heat-exterior.png "The heat exterior $K=c_\infty(r^2/2)^{-A}H(4\tau/r^2)$ of (4.29), with $c_\infty=1$ and $h=1/200$. Left: $K(r,\tau)/K(r,0)=H(4\tau/r^2)$ for $\tau=10^{-1}$ to $10^{-4}$. The departure from the terminal profile is confined to $r\lesssim\sqrt\tau$ (dotted lines). Right: $K$ at $r=0.5$, $1$, $2$ settles as $\tau\to0$, while the core scale $\tau^{-A}$ diverges.")

The vertical range of the left panel is narrow, because $H$ stays within two percent of one even at $Z=40$: $H(0.4)=0.9985$, $H(4)=0.9933$, $H(40)=0.9840$.

### A worked example: the exterior at fixed radius

With $h=1/200$ and $c_\infty=1$, the script behind [Figure 19.4](#/chapter/the-physics-of-the-blowup/figure-ch19-heat-exterior) evaluates $H$ by quadrature. At $r=1$ and $\tau=0.01$, $Z=4\tau/r^2=0.04$ and

$$
H(0.04)=0.999807,\qquad K(1,0.01)=1.418849,\qquad K(1,0)=2^{0.505}=1.419123 .
$$

At $r=0.5$ and the same $\tau$, $Z=0.16$ and $K=2.855978$ against $K(0.5,0)=2.857988$. So at fixed radius the swirl has essentially reached its terminal value.

At $r=1$ the approach to the terminal value is monotone and fast. The gap to the terminal value is $2.2\times10^{-3}$, $2.7\times10^{-4}$, $2.8\times10^{-5}$ and $2.9\times10^{-6}$ at $\tau=10^{-1}$, $10^{-2}$, $10^{-3}$, $10^{-4}$. From $\tau=10^{-2}$ on, each tenfold decrease of $\tau$ shrinks it by a factor close to ten, as the linear term in $Z$ predicts. At $\tau=0.1$, where $Z=0.4$, the quadratic term still matters. Farther out it is closer still: $K(2,0.01)=0.704625$ against $K(2,0)=0.704660$. The core swirl scale $\tau^{-A}$, the swirl column of the table above, does not settle.

::: details The small-$Z$ expansion

The small-$Z$ expansion $H(Z)=1-h(1+h)Z+O(Z^2)$ predicts $1-0.005\cdot1.005\cdot0.04=0.999799$, agreeing to $10^{-5}$. A finite-difference check of the heat equation in the script gives relative residual about $10^{-6}$, the discretization error.

For small $Z$, $(1+Zv)^{-h}\approx1-hZv$. Integrating against $e^{-v}v^h$ gives $\Gamma(1+h)-hZ\,\Gamma(2+h)$, and dividing by $\Gamma(1+h)$ uses $\Gamma(2+h)=(1+h)\Gamma(1+h)$. That is where the factor $h(1+h)$ comes from. The expansion is not uniform in $v$, since $Zv$ is large for large $v$, but the weight $e^{-v}$ makes the tail contribute only at order $Z^2$.

:::

### Cutting off

Because the exterior fields have smooth limits at every fixed $r>0$ as $t\uparrow1$, and the inner construction is regular up to $t=1$ wherever $q>0$, the construction can multiply by smooth cutoffs in space and time without disturbing the core. The paper cuts off the {{c19.potential}} rather than the velocity: with $u_{\rm loc}=\mathrm{curl}\,A+Be_\theta$ and $c=\chi_x\chi_t$,

$$
u=\mathrm{curl}(cA)+cB\,e_\theta,\qquad p=c\,p_{\rm loc},
$$

so $u$ stays exactly divergence-free. The force produced by the cutoff lives in the transition regions, away from the origin at time one, where every field has smooth limits. The growth path of the core eventually lies where $c=1$, so the localized velocity still blows up. The full localization is the subject of [Whole space and torus breakdown](#/chapter/whole-space-and-torus-breakdown). In Lean the compactly supported candidate is [[NavierStokes.R3CompactCandidate.selected_compact_candidate]], which localizes the sums of Proposition 9.9.

::: details Why cutting the potential keeps the divergence zero

Two facts make this work. A curl is always divergence-free, and so is an axisymmetric swirl $cB\,e_\theta$, because it has no radial or axial component and does not depend on $\theta$. Multiplying the velocity itself by $c$ would instead add $\nabla c\cdot u$ to the divergence. The price of cutting the potential is the extra term $\nabla c\times A$ in $\mathrm{curl}(cA)=c\,\mathrm{curl}A+\nabla c\times A$, and that term lives where $\nabla c\ne0$, which is again the transition region.

:::
