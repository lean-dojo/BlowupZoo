---
number: 14
slug: swirl-plays-temperature
title: Swirl plays temperature
summary: The forced Euler theorem clause by clause, the axisymmetric equations with swirl, the ring coordinates, the effective buoyancy 2Γ̄/r³, the stretching, trace, pumping and shear terms the ring adds, and the change of variables that turns every ring stage into a dressed run of the planar reduced equation.
phases: [ring-equations]
---

::: plain
The second theorem is about ideal fluid in three dimensions, pushed by a smooth force. Its proof builds no new machine. It takes a ring of fluid spinning around a vertical axis, looks at one cross-section of the ring, and finds there the two-dimensional buoyancy problem of the earlier chapters, with the spin of the fluid in the part the temperature played. The ring adds a handful of small terms that the flat problem does not have, and each of them is swallowed by the allowance for errors that the flat certificates already grant.
:::

The Boussinesq theorem of the first twelve chapters lives in a plane, where a temperature gradient at a stagnation point acts as a torque on the fluid. Three-dimensional Euler has no temperature. It has something that behaves the same way. In a flow that is symmetric about an axis, the angular momentum per unit mass about that axis, the {{c14.swirl}}, is carried along by the motion in each cross-section, and its gradient along the axis produces a torque there through the centrifugal force. This is the classical analogy between axisymmetric flow with swirl and planar convection [@majda_bertozzi]. The proof of Alpöge and Buckmaster [@fluid_lean] makes it exact enough to reuse every piece of the planar argument.

In a cross-section of the ring, each stage is still governed by the planar reduced ODE of [One stage as an ordinary differential equation](#/chapter/one-stage-as-an-ordinary-differential-equation). [The ring tower](#/chapter/the-ring-tower) rebuilds the tower on the ring, and [Into three dimensions](#/chapter/into-three-dimensions) turns the cross-sectional fields into a velocity on ℝ³ and reads off the blowup.

## The Euler theorem

::: plain
The theorem produces a smooth force, confined to a bounded region, and a smooth starting velocity that vanishes outside a bounded region. The resulting flow stays smooth up to a finite time and then loses all control of its rotation. The statement also pins down that this flow is the only reasonable one with that start and that force, so the blowup cannot be blamed on picking a bad solution.
:::

The Lean statement is `euler_smooth_force_blowup` in the Comparator challenge file, quoted in full in [What is proved](#/chapter/what-is-proved). Here it is clause by clause, as a mathematician would write it. There exist a time $T>0$, a velocity $u(t,x)\in\mathbb R^3$, a force $f(t,x)\in\mathbb R^3$ and a pressure $p(t,x)$ such that the following hold.

1. **Classical Euler on $[0,T)$.** The fields $u$ and $p$ are $C^\infty$ on $[0,T)\times\mathbb R^3$, and for every $t\in[0,T)$ the velocity $u(t)$ is divergence-free, lies in $L^2(\mathbb R^3)$, and satisfies, for every component $i$ and every $x$,
$$
\partial_t u_i+(u\cdot\nabla)u_i+\partial_i p=f_i .
$$
2. **Compact initial velocity.** $u(0)$ has compact support.
3. **Smooth force.** Each component $f_i$ is $C^\infty$ on $[0,T)\times\mathbb R^3$, vanishes for $|x|>R$ with one $R$ for all $t$, and every derivative of every order is bounded on $[0,T)\times\mathbb R^3$. This is [[EulerBlowup.SmoothForce]].
4. **Vorticity blowup.** There is a function $g$ with $g(\tau)\to\infty$ as $\tau\to T^-$ such that for each $\tau\in[0,T)$ some point $x$ has $|\operatorname{curl}u(\tau,x)|\ge g(\tau)$.
5. **The Beale, Kato and Majda integral diverges.** For every $M$ there are $T'\in[0,T)$ and an integrable $g$ on $[0,T']$ such that for each $\tau\in[0,T']$ we have $g(\tau)\ge0$ and $|\operatorname{curl}u(\tau,x)|\ge g(\tau)$ at some point $x$, and $\int_0^{T'}g\ge M$. So $\int_0^T\|\operatorname{curl}u(\tau)\|_\infty\,d\tau=\infty$. By the criterion of Beale, Kato and Majda [@beale1984], a smooth solution for which this integral stays finite continues past $T$, so the blowup here is of the kind that criterion detects.
6. **A Lipschitz class solution.** For each $0<T'<T$ the pair $(u,f)$ lies in [[EulerBlowup.InLipschitzClass3]] on $[0,T']$. That is, $u$ is locally Lipschitz on $[0,T']\times\mathbb R^3$. One constant bounds the $L^2$ norm of $u(t)$ and the norm of its derivative at every point, for all $t\in[0,T']$. Each $u(t)$ is divergence-free almost everywhere. And $u$ solves the weak form $\iint\sum_i\bigl(u_i\,\partial_t\varphi_i+\sum_j u_iu_j\,\partial_j\varphi_i+f_i\varphi_i\bigr)=0$ against every smooth, compactly supported test field $\varphi(t,x)$ that is divergence-free in $x$ and supported in $(0,T')\times\mathbb R^3$.
7. **Uniqueness in that class.** For each $0<T'<T$, any $u'$ in the Lipschitz class on $[0,T']$ with the same force and $u'(0)=u(0)$ equals $u$ at every $t\in[0,T']$.

The weak form has no pressure, because the test fields are divergence-free. [Uniqueness without the pressure](#/chapter/uniqueness-without-the-pressure) explains why that matters for clause 7.

Inside the proof the theorem is reached through a stronger statement, [[EulerBlowup.Ring.Theorem01primeStatement']], which holds for every ring radius $r_0>0$. Its flow is axisymmetric at every time. Its initial velocity vanishes wherever the distance to the axis is below $r_0/2$ and outside the solid torus of tube radius $r_0/4+r_0/10^7$ around the circle of radius $r_0$, and the angular momentum $x_1u_2-x_2u_1$ of the initial velocity is somewhere nonzero. Its force vanishes near the axis. At every time the gradient of the angular momentum reaches $A/2$ somewhere in the torus and the vorticity reaches $A/(2r_0)$ somewhere in the torus, where $A$ is the height of the current stage of a staircase whose heights tend to infinity. The Euler theorem is this statement at $r_0=1$, with the extra clauses dropped.

## Axisymmetric flow with swirl

::: plain
A flow is axisymmetric when turning it about the vertical axis gives the same flow. At each point its velocity then has three parts: toward or away from the axis, along the axis, and around it. The part around the axis times the distance to the axis is the swirl. Ideal fluid carries the swirl along with each parcel, exactly as the Boussinesq flow carries temperature.
:::

Write points of ℝ³ in cylindrical coordinates $(r,\varphi,z)$ and the velocity as $u=u_re_r+u_\varphi e_\varphi+u_ze_z$. The flow is axisymmetric when $u(R_\varphi x)=R_\varphi u(x)$ for every rotation $R_\varphi$ about the $z$ axis ([[EulerBlowup.Axisymmetric]]). Then $u_r,u_\varphi,u_z$ are functions of $(r,z)$ alone, the meridional half-plane. The swirl is

$$
\Gamma=r\,u_\varphi ,
$$

which in Cartesian coordinates is the angular momentum $x_1u_2-x_2u_1$ of [[EulerBlowup.angMom]]. Let $v=(u_z,u_r)$ be the meridional velocity and $D_t=\partial_t+u_z\partial_z+u_r\partial_r$ the derivative along it. Euler's equations with a force split into two scalar laws in the half-plane:

$$
D_t\Gamma=r f_\varphi ,\qquad
D_t\omega=\frac{u_r}{r}\,\omega+\frac{1}{r^{3}}\,\partial_z(\Gamma^2)+(\text{curl of the meridional force}),
$$

where $\omega=\partial_zu_r-\partial_ru_z$ is the azimuthal component of $\operatorname{curl}u$. The meridional velocity comes from a stream function $\Psi$ through

$$
u_z=\frac1r\partial_r\Psi,\qquad u_r=-\frac1r\partial_z\Psi,\qquad -L\Psi=r\,\omega,\qquad L=\partial_{rr}-\frac1r\partial_r+\partial_{zz}.
$$

Compare this with planar Boussinesq, where $D_t\theta=0$ and $D_t\omega=\kappa\,\partial_{x}\theta$ with $x$ the horizontal direction. The swirl is transported like $\theta$. The term $r^{-3}\partial_z(\Gamma^2)$ is the curl of the centrifugal acceleration $u_\varphi^2/r=\Gamma^2/r^3$, which points away from the axis. So the radial direction plays "up", the axial direction plays "horizontal", and the centrifugal push plays buoyancy. Two new terms have no planar counterpart. The {{c14.stretching}} term $(u_r/r)\omega$ records that a vortex ring moving outward gets longer and spins faster. The operator $L$ differs from the Laplacian by $-r^{-1}\partial_r$, so the meridional velocity is not divergence-free in the plane: $\partial_zu_z+\partial_ru_r=-u_r/r$.

In Lean the coordinates are $x=(x_0,x_1)=(z,r-r_0)$, so slot 0 is the axis direction and slot 1 is the radial offset. [[EulerBlowup.Ring3D.halfPlane]] is the set $x_1>-r_0$, [[EulerBlowup.Ring3D.streamVel]] is the velocity of a stream function, and [[EulerBlowup.Ring3D.Lop]] is $L$. The force of the final theorem is defined as whatever the designed fields leave over, and these are the two leftovers, one per scalar law:

```lean
-- from EulerBlowup.Geometry.Merid
@[expose]
def resGam (K : (R2 → ℝ) → (R2 → R2)) (Γ Om : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  pdt Γ t x + advect (K (Om t)) (Γ t) x

@[expose]
def resOm (r₀ : ℝ) (K : (R2 → ℝ) → (R2 → R2)) (Γ Om : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  pdt Om t x + advect (K (Om t)) (Om t) x - (K (Om t) x 1 / rr r₀ x) * Om t x
    - (rr r₀ x)⁻¹ ^ 3 * pd 0 (fun y ↦ (Γ t y) ^ 2) x
```

Here `K` is the velocity law that turns a meridional vorticity into a meridional velocity, and `rr r₀ x` is $r=r_0+x_1$. [[EulerBlowup.Ring3D.resGam]] is $D_t\Gamma$ and [[EulerBlowup.Ring3D.resOm]] is $D_t\omega-(u_r/r)\omega-r^{-3}\partial_z(\Gamma^2)$. Any designed pair $(\Gamma,\omega)$ solves the equations with the force whose azimuthal part is $\text{resGam}/r$ and whose meridional curl is resOm. The whole difficulty is that a meridional curl alone does not define a force. [Into three dimensions](#/chapter/into-three-dimensions) shows why this one does.

## The ring and its coordinates

::: plain
The construction happens inside a doughnut of fluid around the axis. Every field is the same on each slice through the axis, so it is enough to work on one slice, a half-plane. On that half-plane the doughnut is a disc, and the planar construction runs in coordinates centred at the middle of the disc.
:::

A ring is a circle of radius $r_0$ around the axis at height $z_0$, with a solid torus of tube radius $R_0$ around it. The geometry is a structure with two positivity conditions and two inequalities:

```lean
-- from EulerBlowup.Geometry.Objects
structure RingGeom where
  r₀ : ℝ
  z₀ : ℝ
  R₀ : ℝ
  r₀_pos : 0 < r₀
  R₀_pos : 0 < R₀
  R₀_le : R₀ ≤ r₀ / 4
  one_le_R₀ : 1 ≤ R₀
```

The first inequality keeps the torus away from the axis: every point of the core has $r\ge 3r_0/4$. The second fixes the scale of the core at least 1, so together they force $r_0\ge 4$ ([[EulerBlowup.Ring.RingGeom.four_le_r₀]]). A point $y\in\mathbb R^3$ goes to the {{c14.meridional}} coordinates $x=(y_3-z_0,\ \sqrt{y_1^2+y_2^2}-r_0)$ by [[EulerBlowup.Ring.merid]], and the core of the ring is the closed disc $|x|\le R_0$. The design used by the proof takes $z_0=0$ and $R_0=1$ for every $r_0\ge4$. Radii below 4 are reached at the very end by rescaling, in [Into three dimensions](#/chapter/into-three-dimensions).

![A torus around a vertical axis with its meridional half-plane, and the half-plane with the core disc of radius 1 centred at radius 4](assets/ch14-meridional.png "Left: the ring as a torus around the symmetry axis, cut by the meridional half-plane. Right: the half-plane with z across and r up. The core is the disc |x| ≤ R₀ = 1 around (z, r) = (0, r₀) with r₀ = 4. The planar coordinates are x₀ = z and x₁ = r − r₀, and the centrifugal push Γ²/r³ points toward larger r, the direction that plays up.")

## Effective buoyancy

::: plain
Split the swirl into a large steady background and a small wave riding on it. The square of the swirl then contains twice the background times the wave, and the axial derivative of that cross term is the same torque that a temperature wave produces in the plane. Its strength, the effective buoyancy, is twice the background swirl divided by the cube of the radius. Picking the background well makes it equal to the planar constant.
:::

Write $\Gamma=\bar\Gamma+\Gamma'$ with a steady background $\bar\Gamma$. Expanding the square,

$$
\frac{1}{r^3}\partial_z(\Gamma^2)
=\underbrace{\frac{2\bar\Gamma}{r^3}}_{\kappa_{\rm eff}}\partial_z\Gamma'
+\frac{2\,\partial_z\bar\Gamma}{r^3}\,\Gamma'
+\frac1{r^3}\partial_z(\Gamma'^2)
+\frac1{r^3}\partial_z(\bar\Gamma^2).
$$

The first term is the planar torque $\kappa\,\partial_x\theta$ with $\theta=\Gamma'$ and a buoyancy constant that depends on position. In Lean the torque and its coefficient are two definitions, in the (z, r − r₀) coordinates where the axial derivative is `pd 0`:

```lean
-- from EulerBlowup.Geometry.Objects
def torque (g : RingGeom) (Γ : R2 → ℝ) (x : R2) : ℝ := (g.rad x)⁻¹ ^ 3 * pd 0 (fun y ↦ Γ y ^ 2) x
...
def kappaEff (g : RingGeom) (Γb : R2 → ℝ) (x : R2) : ℝ := 2 * Γb x / g.rad x ^ 3
```

[[EulerBlowup.Ring.torque]] is $r^{-3}\partial_z(\Gamma^2)$ and [[EulerBlowup.Ring.kappaEff]] is $2\bar\Gamma/r^3$. The proof uses the expansion one layer at a time. The swirl is a background plus layers $\Gamma_0,\Gamma_1,\dots$, and layer $m$ is charged with the part $r^{-3}\partial_z(2\Gamma_{<m}\Gamma_m+\Gamma_m^2)$ of the torque, where $\Gamma_{<m}$ is the background plus the layers below it ([[EulerBlowup.Ring.Tower.gammaLt]]). That is the last term of the vorticity leftover [[EulerBlowup.Ring.Tower.fOmega]] of layer $m$. The cross term $2\Gamma_{<m}\Gamma_m$ is where the layer meets the effective buoyancy of everything under it. [[EulerBlowup.Ring.Tower.sum_fOmega_eq]] adds these leftovers up, together with the steering leftover that carries the torque of the background alone, and gets the vorticity leftover of the whole flow with the torque of the whole swirl.

The ring design chooses a background that is constant near the centre. It is $\bar\Gamma(x)=\bar\Gamma_0\,\eta(|x|)$ with a smooth cutoff $\eta$ equal to 1 for $|x|\le R_0/2$ and to 0 for $|x|\ge R_0$. On the inner disc $\partial_z\bar\Gamma=0$, so the second and fourth terms vanish there, and the torque is the planar one plus the quadratic term $r^{-3}\partial_z(\Gamma'^2)$ of the wave with itself. The constant is

$$
\bar\Gamma_0=\frac{10^5\,r_0^3}{2},\qquad\text{so}\qquad \kappa_c=\frac{2\bar\Gamma_0}{r_0^3}=10^5 ,
$$

the buoyancy constant at which the planar theorem is built. At $r_0=4$ this is $\bar\Gamma_0=3.2\times10^6$.

The {{c14.effbuoy}} is then $\kappa_{\rm eff}=\kappa_c\,(r_0/r)^3$ on the inner disc. It is not flat across the core. At $r_0=4$ it runs from $1.49\,\kappa_c$ at $r=3.5$ to $0.70\,\kappa_c$ at $r=4.5$. What matters is its value where the layers live. The layer equations read the buoyancy at the moving node $x_c(t)$ around which the layers are centred. That value is [[EulerBlowup.Ring.Layer.NodeBackground.kappaC]], $\kappa_C=2\Gamma_C/r_c^3$ with $\Gamma_C$ the background swirl at the node and $r_c=r_0+x_{c,1}$ its distance to the axis, and the design keeps $|x_c|\le10^{-7}r_0$ for all time ([[EulerBlowup.Ring.SolutionConstruction.node_near_ring]]). At that distance $(r_0/r_c)^3$ differs from 1 by at most $(1-10^{-7})^{-3}-1\approx3.0\times10^{-7}$.

![Left: the ratio of effective to planar buoyancy across the inner core for three ring radii. Right: its relative deviation against the relative radial offset on log axes](assets/ch14-kappa-eff.png "Left: κ_eff/κ_c = (r₀/r)³ on the inner disc |x| ≤ R₀/2, where the background swirl is constant, for r₀ = 4, 8 and 16 with R₀ = 1. The shaded bands are where the cutoff η acts, which the source leaves free. Right: |κ_eff/κ_c − 1| against |r − r₀|/r₀. At the node bound 10⁻⁷ r₀ the deviation is 3.0 × 10⁻⁷.")

## A wave on the ring

::: plain
In the plane a single layer is a tilted wave of temperature and a matching wave of rotation, and two amplitudes describe it. On the ring the same wave feels three new influences: the ring stretching as the node moves outward, a pumping from any axial slope of the background swirl, and a shear from the background rotation. Only the stretching changes the rule the two amplitudes obey. The pumping and the shear are paid for by the small corrections that every layer carries anyway.
:::

A layer on the ring is a swirl wave and a vorticity wave with wave vector $\xi$, a quarter period apart, as in the plane:

$$
\Gamma'=\Theta\sin(\xi\cdot x),\qquad
\omega'=\Omega\cos(\xi\cdot x).
$$

In [A layer on a background](#/chapter/a-layer-on-a-background) the temperature amplitude $\Theta$ and the scaled vorticity amplitude $\hat w$ obey $\Theta'=\sigma a\,\hat w$ and $\hat w'=\sigma b\,\Theta$, with the coefficients (7.6) built by [[BoussinesqBlowup.Layer.aCoef]] and [[BoussinesqBlowup.Layer.bCoef]] and the generator [[BoussinesqBlowup.Layer.ampGen]]. The ring generator adds one entry, and the propagator of a ring layer is required to solve the ring law:

```lean
-- from EulerBlowup.Layer.Phase.NodeKinematics
def ampGenRing (σa σb μ : ℝ) : R2 →L[ℝ] R2 :=
  Layer.ampGen σa σb + (EuclideanSpace.proj (1 : Fin 2)).smulRight (μ • e 1)
...
  prop : Layer.IsLinPropagator (fun t ↦ ampGenRing (B.sigma κ * ad t) (B.sigma κ * bd t) (B.mu t))
    (Icc B.tIn B.τ) Rhat
```

[[EulerBlowup.Ring.Layer.ampGenRing_apply]] reads the generator off entry by entry, so the field `prop` of a [[EulerBlowup.Ring.Layer.NodeRecipeKin]] says

$$
\Theta'=\sigma a\,\hat w,\qquad \hat w'=\sigma b\,\Theta+\mu\,\hat w .
$$

In the tower the two coefficients come from the planar recipe. The first is the planar $a$ ([[EulerBlowup.Ring.Evolution.Raw.adOf]]). The second is the planar $b$ times the relative buoyancy $\kappa_C/\kappa_c$ at the node ([[EulerBlowup.Ring.Evolution.Raw.bdOf]]), because the swirl wave pushes on the vorticity with $\kappa_C$ where the planar temperature pushes with $\kappa_c$. Three influences are new, and only the first reaches the amplitudes.

- **Stretching.** The rate is $\mu=\dot r_c/r_c$, the radial speed of the node over its radius ([[EulerBlowup.Ring.RingGeom.mu]]). It is the $\mu\hat w$ term, the stretching term $(u_r/r)\omega$ of the vorticity law read at the node. It also enters the geometry. The meridional velocity of a stream function has divergence $-v_r/r$ ([[EulerBlowup.Ring.div_vOfPsi]]), so the velocity gradient at the node has trace $-\mu$ where in the plane it has trace zero. The wave vector moves by minus the transpose of that gradient, and the trace part stretches it at rate $\mu/2$. Over a stage that is a factor $\exp\bigl(\tfrac12\int\mu\bigr)$, the square root of the growth of the ring radius.
- **Pumping.** The coefficient $g_z=2G_0/r_c^3$ ([[EulerBlowup.Ring.Layer.NodeBackground.gz]]) is the torque the wave's own swirl feels through an axial slope $G_0=\partial_z\Gamma_{<m}$ at the node of the swirl under the layer. It is the second term of the torque expansion with $\Gamma_{<m}$ in place of $\bar\Gamma$, evaluated at the node. It drives vorticity in step with the swirl wave, a quarter period away from the layer's own vorticity wave.
- **Shear.** The layer's velocity carries the background vorticity across its gradient $H$ at the node ([[EulerBlowup.Ring.Layer.NodeBackground.H]]), and the stretching term adds the layer's radial velocity times $\omega_c/r_c$, with $\omega_c$ the background vorticity at the node.

Neither the pumping nor the shear enters the amplitude law. As in the plane, a layer is a main piece plus Duhamel pieces, and [[EulerBlowup.Ring.Layer.Def46r.nextPiece]] builds each new piece by Duhamel's formula from minus the error the pieces so far pass on. On the ring that passed on error, [[EulerBlowup.Ring.Layer.Def46r.Ft]], has more lines. Two of them are the pumping and the shear at the node, [[EulerBlowup.Ring.Layer.Def46r.FtO_gzNodal]] and [[EulerBlowup.Ring.Layer.Def46r.FtO_Hline]]:

```lean
-- from EulerBlowup.Layer.Recipe.Definitions.Recipe
def FtO_gzNodal (_R : NodeRecipeKin κ M B) (_N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Analysis.Pres :=
  Analysis.Pres.smulFun (fun t _ ↦ -B.gz t) (Z j).th
...
def nextPiece (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j : ℕ) : Layer.Pres2 :=
  Layer.duhamel R N (Layer.Pres2.neg (Ft B R N Z j))
```

Other lines carry the gap between the stretching rate $u_r/r$ across the layer and its node value $\mu$ ([[EulerBlowup.Ring.Layer.Def46r.FtO_stretchV]]) and the gap between the effective buoyancy across the layer and its node value $\kappa_C$ ([[EulerBlowup.Ring.Layer.Def46r.FtO_torqueJet]]). These lines use polynomial models of $\kappa_{\rm eff}$ and $g_z$ around the node. What the models miss, measured against the exact fields [[EulerBlowup.Ring.Layer.NodeBackground.kappaEffN]] and [[EulerBlowup.Ring.Layer.NodeBackground.gzField]], goes straight into the force of the layer through [[EulerBlowup.Ring.Layer.Def46r.FgO_torqueRem]]. So the ring's cross-couplings are sources for the corrections, and the amplitude law keeps the planar shape up to the one stretching term.

## The reduced ring field

::: plain
One planar stage boils down to four numbers moving under a fixed rule, steered by one control. On the ring the stretching term stands in the way, and measuring the vorticity in a unit that grows with the ring radius removes it. After that a ring layer obeys the planar amplitude rule with both coefficients slightly off, and the four numbers of a ring stage move under the planar rule with two rows multiplied by factors close to 1.
:::

The planar reduction of [One stage as an ordinary differential equation](#/chapter/one-stage-as-an-ordinary-differential-equation) follows the state $(C,\Phi,\Theta,V)$: the tilt of the wave vector, its rate, the temperature amplitude and the vorticity amplitude, with steering angle $\psi$. Before the scaling by the small tilt $\psi_0$ that produces the reduced field of the original planar proof, `BoussinesqBlowup.rsField` (`BoussinesqBlowup/Original/Reduced.lean`), its field is

$$
c'=\Phi,\qquad \Phi'=\sin\psi,\qquad \Theta'=\frac{W}{1+c^2},\qquad W'=(\cos\psi-c\sin\psi)\,\Theta .
$$

The last two rows are the amplitude law of the child layer in the units of the stage, with $\sigma a$ read as $1/(1+c^2)$ and $\sigma b$ as the torque $\cos\psi-c\sin\psi$.

The ring's $\mu\hat w$ term has no place in this field, and a change of unit removes it. Let $I(t)=\int_{t_{\rm in}}^t\mu$ be the stretching accumulated since the start of the stage ([[EulerBlowup.Ring.Layer.NodeBackground.imu]]), and measure the vorticity amplitude by $\tilde w=e^{-I}\hat w$. Then $\tilde w'=e^{-I}(\hat w'-\mu\hat w)=\sigma b\,e^{-I}\,\Theta$ and $\Theta'=\sigma a\,e^{I}\,\tilde w$. The new pair obeys the planar law with the coefficients

$$
a_c=a\,e^{I},\qquad b_c=b\,e^{-I}.
$$

The source makes this change on the propagator. [[EulerBlowup.Ring.Layer.NodeRecipeKin.Rtil]] multiplies the second entry by $e^{I(s)}$ on the way in and by $e^{-I(t)}$ on the way out:

```lean
-- from EulerBlowup.Layer.Phase.NodeKinematics
@[expose]
def ac (t : ℝ) : ℝ := R.ad t * Real.exp (B.imu t)
@[expose]
def bc (t : ℝ) : ℝ := R.bd t * Real.exp (-B.imu t)
@[expose]
def whatDc (t : ℝ) : ℝ := Real.exp (-B.imu t) * R.whatD t
@[expose]
def Rtil (t s : ℝ) : R2 →L[ℝ] R2 :=
  ((EuclideanSpace.proj (0 : Fin 2)).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (Real.exp (-B.imu t) • e 1)).comp
    ((R.Rhat t s).comp
      ((EuclideanSpace.proj (0 : Fin 2)).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2)).smulRight (Real.exp (B.imu s) • e 1)))
```

[[EulerBlowup.Ring.Layer.Rtil_prop]] proves that this is the propagator of the planar generator `ampGen` with the coefficients `ac` and `bc`, for any continuous $\mu$. [[EulerBlowup.Ring.Layer.Rtil_design]] checks that the growth of the layer is unchanged, since the first entry is never rescaled, and that the second entry is `whatDc`, the scaled vorticity times $e^{-I}$. [[EulerBlowup.Ring.Layer.Rhat_le_Rtil]] bounds what the change costs in norm, $\|\hat R(t,s)\|\le e^{2\int|\mu|}\,\|\tilde R(t,s)\|$.

Reading the planar reduction along a ring stage with these coefficients gives the planar field with the $\Theta$ row multiplied by $e^{I}$ and the $V$ row by $(\kappa_C/\kappa_c)\,e^{-I}$. Two more factors join them, one for how far the swirl gradient at the node is from its planar value and one for how far the child's normalised wave vector, turned by a right angle, is from the parent's. With no stretching, the planar buoyancy at the node, and both of those at their planar values, every factor is 1 and the planar field comes back row by row.

Each correction has a bound in the source, and Figure 14.3 lines them up.

- The ring stage hypotheses [[EulerBlowup.Ring.Layer.DressHyp]] ask that the coefficients $a$ and $b$ stay within a relative $\varepsilon$ of the planar `aCoef` and `bCoef`, with $\varepsilon\le10^{-5}$ at every stage of the tower, and that the stretching integrate to $\int|\mu|\le10^{-7}$ over the stage.
- So the conjugation factors $e^{\pm I}$ stay within $e^{10^{-7}}-1\approx1.0\times10^{-7}$ of 1. The tower records the same pinning at every node, $e^{-10^{-7}}\le\text{conjFactor}\le e^{10^{-7}}$ in [[EulerBlowup.Ring.Tower.SiteJetBoundsRing]].
- The node stays within $10^{-7}r_0$ of the centre of the core ([[EulerBlowup.Ring.SolutionConstruction.node_near_ring]]), so $r_c/r_0$ is within $10^{-7}$ of 1. The relative buoyancy $\kappa_C/\kappa_c$ is $(r_0/r_c)^3$ times the ratio of the node's background swirl to $\bar\Gamma_0$. The tower keeps it within a relative $10^{-6}$ of the conjugation factor, as [The ring tower](#/chapter/the-ring-tower) shows, and it is this ratio divided by the conjugation factor that multiplies the $V$ row.
- The pumping and the shear never reach the reduced equation. They feed the Duhamel pieces of the layer and are paid for there, not in the dressing.

The dressing of the planar reduced ODE allows relative errors $\varepsilon_i$ up to $0.0015$ in the realized big box and $0.0008$ in the realized small box. The ring's corrections to the rows are three to four orders of magnitude inside those budgets.

![Horizontal bars on a log scale: four ring corrections between 1e-7 and 1e-6, and five dressing budgets from 0.0015 down to 4e-12](assets/ch14-extra-terms.png "Sizes of the ring corrections (blue, bounds stated in the source) against the dressing budgets of the planar boxes (orange). The conjugation bar is e^(10⁻⁷) − 1, and the buoyancy bar is the relative error of κ_C/κ_c once the conjugation factor is divided out.")

## Dressing absorbs the ring

::: plain
The planar certificates do not prove facts about one exact equation. They prove facts about every equation obtained from it by multiplying each row by a factor close to 1 and adding a tiny extra term. The change of unit of the last section turns a ring stage into exactly such a perturbed planar equation, with factors made from the stretching and the relative buoyancy. So nothing about the ring has to be certified again.
:::

A dressing is five functions of slow time, $(\varepsilon_1,\varepsilon_2,\varepsilon_3,\Lambda,\eta_{\rm add})$ ([[BoussinesqBlowup.ReducedSystem.Dressing]]), and the dressed field [[BoussinesqBlowup.ReducedSystem.dressedRsField]] is

$$
C'=\Phi+\Lambda C+\eta_{\rm add},\quad
\Phi'=(1+\varepsilon_1)\frac{\sin(\psi_0p)}{\psi_0},\quad
\Theta'=(1+\varepsilon_2)\frac{V}{\psi_0^2+C^2},\quad
V'=(1+\varepsilon_3)\,\tau\,\Theta ,
$$

with torque $\tau=\cos(\psi_0p)-C\sin(\psi_0p)/\psi_0$. The windows are certified for every dressing in a box: [[BoussinesqBlowup.ReducedSystem.Dressing.InRealizedBigBox]] has $|\varepsilon_i|\le0.0015$, $|\Lambda|\le0.00032$, $|\eta_{\rm add}|\le10^{-10}$, and [[BoussinesqBlowup.ReducedSystem.Dressing.InRealizedSmallBox]] has $|\varepsilon_i|\le0.0008$, $|\Lambda|\le4\times10^{-12}$, $|\eta_{\rm add}|\le10^{-10}$.

A ring stage lands in this form with the factors of the last section and nothing more. The steering row is exact, so $\varepsilon_1=0$, and there is no linear term, so $\Lambda=0$. The two amplitude rows carry

$$
\varepsilon_2=\frac{c_G}{L}\,e^{I}-1,\qquad \varepsilon_3=L\,\frac{\kappa_C}{\kappa_c}\,e^{-I}-1,
$$

where $c_G$ is the swirl gradient at the node in units of its planar value $\Theta_0N_0$ along the base direction, and $L$ pairs the child's normalised wave vector, turned by a right angle, with the parent's. The additive slot $\eta_{\rm add}$ collects the error of the velocity gradient at the node against the steering rotation plus the base shear, together with a share of the stretching. For the base stage this is [[EulerBlowup.Ring.Tower.base_reduced_ring]], and inside its proof the two multiplicative slots are written exactly as above:

```lean
-- from EulerBlowup.Tower.BaseRun.Reduced.DressedEquation
  set e2f : ℝ → ℝ := fun t ↦ cGf t / Lf t * Real.exp ((T'.nbg 1 t₁).imu t) - 1 with he2f
  set e3f : ℝ → ℝ := fun t ↦ Lf t * ((T'.nbg 1 t₁).kappaC t / b.kapC) * Real.exp (-(T'.nbg 1 t₁).imu t) - 1 with he3f
```

The dressing it produces lies in [[BoussinesqBlowup.ReducedSystem.Dressing.InAdditiveBox]], the box with $\Lambda=0$ that [The ring tower](#/chapter/the-ring-tower) describes. With $|I|\le\int|\mu|\le10^{-7}$ the factors $e^{\pm I}$ move each slot by about $10^{-7}$, far inside $0.0008$.

This is the precise sense in which the ring changes nothing. The {{c14.ringdressing}} of a stage is an ordinary planar dressing, and the certificates it needs are the planar ones. Every stage on the ring, even an ideal one with no PDE errors, runs the planar reduced ODE with a nonzero dressing, because the stretching and the relative buoyancy are never exactly their planar values. So the undressed planar windows are never used on the ring, and only the dressed certificates are. [The ring tower](#/chapter/the-ring-tower) shows this at the level of the tower, where the base stage lands in the additive box, the later stages land in the realized boxes of the plane, and the tower asks only for the dressed windows.

## Steering on the ring

::: plain
The planar proof steers each layer with a small rotating stir around the node. On the ring the stir is the same rotation, written through a stream function that respects the ring geometry, so that it is incompressible in three dimensions and lifts to an axisymmetric flow in space. It is switched off outside the core, and it barely disturbs the background swirl.
:::

The planar steering flow is the perpendicular gradient of $\psi'(t)\,h(y)$ with the profile $h=$ [[BoussinesqBlowup.ReducedSystem.steerH]] $=\eta(|y|/R_0)\,|y|^2/2$. Near the stagnation point, where $\eta=1$, it is the rotation $\psi'(t)\,Jy$ with $J(a,b)=(-b,a)$. The ring version builds it from a stream function, so that the lifted flow is divergence-free in ℝ³:

```lean
-- from EulerBlowup.Steering.Flow
def PsiSt (g : RingGeom) (η : ℝ → ℝ) (xc : ℝ → R2) (ψ : ℝ → ℝ) (t : ℝ) (y : R2) : ℝ :=
  -(deriv ψ t) * g.rc xc t * ReducedSystem.steerH η g.R₀ (y - xc t)
```

Near the node, where $\eta=1$, this gives $\Psi=-\psi'r_c|y-x_c|^2/2$ and velocity $v=\psi'\,(r_c/r)\,J(y-x_c)$. It is the planar rotation, weighted by $r_c/r$, which is within $10^{-7}$ of 1 at the node. [[EulerBlowup.Ring.ReducedSystem.vSt_localized_divFree]] records the facts the proof needs: the steering velocity [[EulerBlowup.Ring.ReducedSystem.vSt]] is smooth, vanishes outside the disc of radius $R_0$ about the node, satisfies $\partial_z(rv_z)+\partial_r(rv_r)=0$, and its lift is axisymmetric, smooth, divergence-free and compactly supported in ℝ³. The cutoff is a [[EulerBlowup.Ring.ReducedSystem.SteerCutoff]]: smooth, 1 on $|s|\le1/2$ and 0 for $|s|\ge1$.

The steering flow does move the background swirl, and the force pays for it: [[EulerBlowup.Ring.ReducedSystem.fPhiSt]] is $v_{\rm St}\cdot\nabla\bar\Gamma/r$, the azimuthal force that keeps the background steady under the stir. The stream function is radial about the node and the background is radial about the centre of the core, so the stir runs along the level sets of the background when the two points coincide, and this force vanishes then. The node stays within $10^{-7}r_0$ of the centre.

The stir leans a parked layer, and on the ring that layer is a swirl wave that varies only with $r$, like the base layer of the ring tower. Its centrifugal push varies only with $r$ too and makes no torque. Figure 14.4 turns such a wave with the ring stir. As soon as the wave has an axial slope, the torque $\kappa_{\rm eff}\,\partial_z\Gamma'$ appears, and at the node it is the planar torque.

![Three panels. A disc of red and blue stripes, level at first, turns a quarter turn counterclockwise inside circular streamlines, and the stripes bend slightly as they turn. A second disc shows the torque the stripes make: blank at first, then stripes of growing strength, stronger toward the bottom. A plot beside them shows the torque along the vertical diameter rising from zero, steeper than the flat planar line and crossing it at the centre.](assets/ch14-swirl-torque.gif "The inner disc |x| ≤ R₀/2 of the ring r₀ = 4, R₀ = 1, where the background swirl is Γ̄₀ = 3.2 × 10⁶ and κ_eff = κ_c(r₀/r)³ with κ_c = 10⁵. A level swirl wave sin(kx₁) with k = 6π is carried by the ring stir through a quarter turn, far more than the lean of a stage, which is of the order of ψ₀ ≤ 0.01. Its torque, κ_eff times the axial derivative of the wave, starts at zero and grows as the wave turns. On the line z = 0 it equals the planar torque at the node, and at the quarter turn it is 1.28 at r = 3.5 and 0.77 at r = 4.5 against (r₀/r)³ = 1.49 and 0.70, because the stir also turns the fluid faster nearer the axis and bends the stripes.")

## The velocity law as an interface

::: plain
In three dimensions the velocity is recovered from the rotation by an integral over all of space. The ring chapters do not need that integral. They need a short list of its properties in the half-plane: it is linear, it comes from a stream function, it is smooth, and it obeys bounds of every order. That list is written as an interface, and the three-dimensional chapter supplies an operator that satisfies it.
:::

The meridional velocity is determined by the meridional vorticity through the three-dimensional {{c14.axibs}}. The ring tower is written against an abstract operator $K$ with the properties it uses, bundled as [[EulerBlowup.Ring3D.KaxiFacts]]:

```lean
-- from EulerBlowup.Geometry.Merid
structure KaxiFacts (r₀ : ℝ) (K : (R2 → ℝ) → (R2 → R2)) : Prop where
  linear : ∀ f g : R2 → ℝ, ∀ a b : ℝ, AdmSrc r₀ f → AdmSrc r₀ g →
    K (a • f + b • g) = a • K f + b • K g
  smooth : ∀ f : R2 → ℝ, AdmSrc r₀ f → ContDiffOn ℝ ∞ (K f) (halfPlane r₀)
  stream : ∀ f : R2 → ℝ, AdmSrc r₀ f → ∃ Ψ : R2 → ℝ, ContDiffOn ℝ ∞ Ψ (halfPlane r₀) ∧
    (∀ x ∈ halfPlane r₀, K f x = streamVel r₀ Ψ x) ∧ (∀ x ∈ halfPlane r₀, -Lop r₀ Ψ x = rr r₀ x * f x)
...
  rep : ∀ Ψ : R2 → ℝ, AdmSrc r₀ Ψ →
    ∀ x ∈ halfPlane r₀, K (fun y ↦ -((rr r₀ y)⁻¹ * Lop r₀ Ψ y)) x = streamVel r₀ Ψ x
```

An admissible source is smooth, compactly supported and supported in the open half-plane. For such $f$, $Kf$ is the velocity of a stream function $\Psi$ with $-L\Psi=rf$, which is the Stokes relation of the axisymmetric equations above. The field `rep` says that $K$ recovers the velocity of any compactly supported stream function from its vorticity $-r^{-1}L\Psi$. The omitted fields are $C^j$ bounds of $Kf$ and of $K(h/r)$ in terms of $C^j$ norms of the source, a sup bound, and smooth dependence on time with $\partial_tK(\omega)=K(\partial_t\omega)$. From the stream field alone Lean derives the two identities every later step uses: $\operatorname{curl}Kf=f$ ([[EulerBlowup.Ring3D.KaxiFacts.curl_eq]]) and $\operatorname{div}Kf=-(Kf)_r/r$ ([[EulerBlowup.Ring3D.KaxiFacts.div_eq]]).

The second identity is the trace term of the previous sections, now as a property of the velocity law. The first is what makes the vorticity equation a closed equation for $\omega$. [Into three dimensions](#/chapter/into-three-dimensions) builds $K$ by taking the three-dimensional Biot-Savart law of an azimuthal vorticity ring and reading off its meridional components, and proves these facts for it. Until then the whole ring argument holds for any $K$ with these properties, which is why it can be stated and checked in the half-plane alone.

The picture at the end of this chapter is simple to state. On one cross-section of a ring, the swirl is a temperature, $2\bar\Gamma_0/r_0^3=10^5$ is the buoyancy, and a layer is the planar layer with a slow stretching and a slightly moving buoyancy, plus two weak cross-couplings that its corrections absorb. After one change of unit the stretching and the buoyancy are a dressing of the planar reduced ODE, a millionth or less in size, inside boxes whose windows are already certified.
