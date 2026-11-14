---
number: 16
slug: into-three-dimensions
title: Into three dimensions
summary: The half-plane fields of the ring rotated into a flow on ℝ³, the Biot-Savart law of space that closes the ring equations, a force that exists because one integral vanishes, a pressure from a curl-free leftover, the readouts in space, and a scaling that moves the ring to any radius.
phases: [ring3d]
---

::: plain
The ring tower produces a swirl and a vorticity on a half-plane. Rotating them around the axis gives a flow in space, a ring of spinning fluid. What remains is to show that this flow solves the Euler equations with a smooth force, that the readouts of the tower become a growing vorticity in space, and that the ring can sit at any radius.
:::

[The ring tower](#/chapter/the-ring-tower) ends with a design output: a staircase of heights $A_k$ over stage times $t_k$ increasing to $T$, a swirl $\Gamma(t)$ and a vorticity $\omega(t)$ on the half-plane supported in the core disc of radius $R_0$, the two residuals of the ring equations as smooth forces, two readouts and a divergent integral. The design is built for any velocity law $K$ with the properties listed in [Swirl plays temperature](#/chapter/swirl-plays-temperature). Each remaining step is an exact identity between a field on the half-plane and its rotation, or a classical fact about the Laplacian in ℝ³, and none of them looks inside the tower again.

## Lifting by rotation

::: plain
A function on the half-plane becomes a function in space by rotating it around the axis. The swirl becomes a velocity that circles the axis, and a meridional velocity becomes a velocity that stays inside every plane through the axis. The curl of such a rotated field is again a rotated field, computed exactly from the half-plane.
:::

Write a point of space in cylindrical coordinates $(r,\varphi,z)$, with $r$ the distance to the axis. The half-plane of the ring equations has coordinates $(z,\ r-r_0)$ centred on the core. Lean counts coordinates from 0, so the axis of ℝ³ is the coordinate `x 2`. The map [[EulerBlowup.Ring3D.merid]] sends a point of space to its meridional point $(x_2-z_0,\ r-r_0)$, with the height in slot 0 and the radial offset in slot 1. So the derivative `pd 0` on the half-plane is $\partial_z$ and `pd 1` is $\partial_r$. The map [[EulerBlowup.Ring3D.embed0]] goes back, placing a meridional point in the plane $\varphi=0$. Off the axis, on the set [[EulerBlowup.Ring3D.offAxis]] where $r>0$, the orthonormal frame is [[EulerBlowup.Ring3D.eR]], [[EulerBlowup.Ring3D.ePhi]] and [[EulerBlowup.Ring3D.eZ]].

A {{c16.lift}} composes a field with `merid` and places it in this frame. There are four of them.

- [[EulerBlowup.Ring3D.liftFun]] $G$ is the scalar $G\circ\mathrm{merid}$.
- [[EulerBlowup.Ring3D.liftSwirl]] $\Gamma$ is $(\Gamma/r)\,e_\varphi$, the velocity with swirl $\Gamma$ and azimuthal speed $u_\varphi=\Gamma/r$.
- [[EulerBlowup.Ring3D.liftPol]] $v$ is $v_1\,e_r+v_0\,e_z$. It turns a meridional velocity into a velocity with no azimuthal part.
- [[EulerBlowup.Ring3D.liftAzim]] $f$ is $f\,e_\varphi$, the lift used for the vorticity.

The angular momentum of a velocity in space is [[EulerBlowup.angMom]], $x_0u_1-x_1u_0$, which is $r\,u_\varphi$. [[EulerBlowup.Ring3D.angMom_lift]] says the angular momentum of $\mathrm{liftPol}\,v+\mathrm{liftSwirl}\,\Gamma$ is $\Gamma\circ\mathrm{merid}$, so the swirl of the half-plane is the angular momentum of the flow. [[EulerBlowup.Ring3D.gradNorm_lift]] says a lifted scalar has a gradient of the same length as on the half-plane, because `merid` preserves lengths in the $r$ and $z$ directions and ignores $\varphi$. [[EulerBlowup.Ring3D.div3_lift]] computes the divergence. The divergence of $\mathrm{liftPol}\,v$ is $\operatorname{div}v+v_r/r$, and the swirl lift is divergence-free. So the lifted flow is incompressible exactly when $\operatorname{div}v=-v_r/r$ on the half-plane, which is one of the properties of the velocity law in [Swirl plays temperature](#/chapter/swirl-plays-temperature).

The curl is the computation the rest of the chapter leans on. For a lifted pair that is differentiable at the meridional point, the curl in space has an explicit component along each vector of the frame.

```lean
-- from EulerBlowup.Ring3D.Cyl.Identities
theorem curl3_lift (r₀ z₀ : ℝ) (v : R2 → R2) (Γ : R2 → ℝ) (x : R3) (hx : x ∈ offAxis)
    (hv : DifferentiableAt ℝ v (merid r₀ z₀ x)) (hΓ : DifferentiableAt ℝ Γ (merid r₀ z₀ x)) :
    curl3 (fun y ↦ liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y) x
      = (-(pd 0 Γ (merid r₀ z₀ x) / cylR x)) • eR x + (curl2 v (merid r₀ z₀ x)) • ePhi x
        + (pd 1 Γ (merid r₀ z₀ x) / cylR x) • eZ := by
```

In cylindrical notation, with the meridional vorticity $\omega=\operatorname{curl}_2v=\partial_zv_r-\partial_rv_z$,

$$
\operatorname{curl}u=-\frac{\partial_z\Gamma}{r}\,e_r+\omega\,e_\varphi+\frac{\partial_r\Gamma}{r}\,e_z .
$$

The meridional vorticity of the half-plane is the azimuthal vorticity in space, and the swirl contributes a vorticity lying in the meridional planes. The three components are orthogonal, so

$$
|\operatorname{curl}u|^2=\frac{|\nabla\Gamma|^2}{r^2}+\omega^2\ \ge\ \frac{|\nabla\Gamma|^2}{r^2}. \tag{16.1}
$$

This inequality is how a large swirl gradient on the half-plane becomes a large vorticity in space.

Two familiar flows check the formula. Rigid rotation about the axis with angular velocity $\Omega$ has $u_\varphi=\Omega r$, so $\Gamma=\Omega r^2$ and $\partial_r\Gamma/r=2\Omega$. Its curl is $2\Omega\,e_z$, twice the angular velocity. A line vortex on the axis has $u_\varphi=c/r$, so $\Gamma=c$ is constant and the curl vanishes off the axis. For a pure swirl, with $v=0$, the vorticity has components $(-\partial_z\Gamma,\ \partial_r\Gamma)/r$ in the $(r,z)$ directions, perpendicular to $\nabla\Gamma=(\partial_r\Gamma,\ \partial_z\Gamma)$. So the vorticity lines are the level curves of $\Gamma$. For a bump they are closed loops around the centre of the core, one family in each plane through the axis.

![Left, a swirl bump on the half-plane with its vorticity lines drawn as closed curves around the centre of the core. Right, the same bump rotated into a torus, with arrows along the core and red loops in several planes through the axis.](assets/ch16-lift.png "Left: a synthetic swirl bump Γ on the meridional half-plane, with r across and z up (blue), and the vorticity lines of its lift (red), which are the level curves of Γ. The grey strip r < r₀/2 is where the theorem asks the initial velocity to vanish. Right: the lift, with the swirl velocity (Γ/r)e_φ circling the core (blue) and the loop Γ = 1/2 drawn in eight planes through the axis.")

## The velocity law from space

::: plain
The ring equations need a law that turns the meridional vorticity into the meridional velocity. The law comes from space. Rotate the vorticity into an azimuthal vorticity ring, apply the Biot-Savart law of ℝ³, and read the result in one plane through the axis. Its properties follow from three classical facts about the Newtonian potential.
:::

The Newtonian kernel of ℝ³ is [[EulerBlowup.Ring3D.G3]], $G(x)=-1/(4\pi|x|)$, and [[EulerBlowup.Ring3D.newton3]] is convolution with it, so that $\Delta(G*F)=F$. The vector potential [[EulerBlowup.Ring3D.vecPot]] of a vorticity $\xi$ is $-G*\xi$, taken componentwise, and the Biot-Savart velocity [[EulerBlowup.Ring3D.biotSavart3]] is its curl. For a smooth, compactly supported, divergence-free $\xi$, [[EulerBlowup.Ring3D.biotSavart3_div_curl]] says this velocity is divergence-free with curl $\xi$. The computation is the identity $\operatorname{curl}\operatorname{curl}A=\nabla(\operatorname{div}A)-\Delta A$ with $\Delta A=-\xi$ and $\operatorname{div}A=-G*\operatorname{div}\xi=0$.

The meridional law [[EulerBlowup.Ring3D.Kaxi]] applies this to the lift of a vorticity $f$ on the half-plane. It takes the Biot-Savart velocity of $\mathrm{liftAzim}\,f$ at the point `embed0 x` of the plane $\varphi=0$, and keeps its $z$ component in slot 0 and its radial component in slot 1. A source is admissible ([[EulerBlowup.Ring3D.AdmSrc]]) if it is smooth, compactly supported, and supported in the half-plane $r>0$ ([[EulerBlowup.Ring3D.halfPlane]]). For such a source, four facts connect the law to the half-plane.

```lean
-- from EulerBlowup.Ring3D.Potential
theorem kaxi_trace (hP : PotentialTheoryR3) (r₀ z₀ : ℝ) (hr₀ : 0 < r₀) (f : R2 → ℝ) (hf : AdmSrc r₀ f) :
    (∀ x ∈ offAxis, biotSavart3 (liftAzim r₀ z₀ f) x = liftPol r₀ z₀ (Kaxi r₀ z₀ f) x) ∧
    (∀ x ∈ halfPlane r₀, Kaxi r₀ z₀ f x = streamVel r₀ (stokesStream r₀ z₀ f) x) ∧
    ContDiffOn ℝ ∞ (stokesStream r₀ z₀ f) (halfPlane r₀) ∧
    (∀ x ∈ halfPlane r₀, -Lop r₀ (stokesStream r₀ z₀ f) x = rr r₀ x * f x) := by
```

The first says that the Biot-Savart velocity of the vorticity ring is, everywhere off the axis, the poloidal lift of `Kaxi`. Reading the field in one plane loses nothing, and a ring of azimuthal vorticity produces no swirl. The other three describe `Kaxi` through a {{c16.poloidal}}. [[EulerBlowup.Ring3D.stokesStream]] is $\Psi=r\,A_\varphi$, the distance to the axis times the azimuthal component of the vector potential. It is smooth on the half-plane, and [[EulerBlowup.Ring3D.streamVel]] turns it into the velocity

$$
v_z=\frac1r\,\partial_r\Psi,\qquad v_r=-\frac1r\,\partial_z\Psi .
$$

The vorticity of this velocity is $\partial_zv_r-\partial_rv_z=-\frac1r\bigl(\partial_r^2\Psi-\frac1r\partial_r\Psi+\partial_z^2\Psi\bigr)$, and the operator in brackets is [[EulerBlowup.Ring3D.Lop]]. So the fourth fact, $-L\Psi=r\,f$, says that $v$ has vorticity $f$. The divergence of the same $v$ is $\frac1{r^2}\partial_z\Psi-\frac1r\partial_r\partial_z\Psi+\frac1r\partial_z\partial_r\Psi=\frac1{r^2}\partial_z\Psi$, which is $-v_r/r$, the divergence the lift needs.

With these facts [[EulerBlowup.Ring3D.kaxiFacts]] proves that `Kaxi r₀ z₀` satisfies the interface [[EulerBlowup.Ring3D.KaxiFacts]] of [Swirl plays temperature](#/chapter/swirl-plays-temperature), which the whole ring tower was written against. Its derived facts [[EulerBlowup.Ring3D.KaxiFacts.curl_eq]] and [[EulerBlowup.Ring3D.KaxiFacts.div_eq]] are the vorticity and divergence computations above. The representation field is [[EulerBlowup.Ring3D.kaxi_rep]]: if $\Psi$ is admissible, `Kaxi` applied to $-L\Psi/r$ is the velocity of $\Psi$. Its proof lifts the velocity of $\Psi$ to space and applies [[EulerBlowup.Ring3D.bs_of_curl]], which says that a smooth, square integrable, divergence-free field whose curl has compact support is the Biot-Savart velocity of its curl. The difference of the two fields has no divergence and no curl, so its components are harmonic, and a square integrable harmonic function on ℝ³ is zero.

All of this rests on one hypothesis, [[EulerBlowup.Ring3D.PotentialTheoryR3]], with three fields.

1. The Newtonian potential of a smooth compactly supported $F$ is smooth, satisfies $\Delta(G*F)=F$, commutes with derivatives, and has gradient $\nabla G*F$.
2. It decays. For $F$ supported in a ball and bounded by $M$, $|G*F(x)|\le CM/(1+|x|)$ and its first derivatives are at most $CM/(1+|x|)^2$. If the first derivatives of $F$ are also bounded by $M$, the second derivatives of $G*F$ are at most $CM/(1+|x|)^3$.
3. Weyl's lemma with Liouville's theorem. A square integrable $v$ with $\int v\,\Delta\varphi=0$ for every test function $\varphi$ is zero almost everywhere.

[[EulerBlowup.Ring3D.Lit3.potential_theory_R3]] proves all three. For the Poisson equation, [[EulerBlowup.Ring3D.Lit3.newton3_poisson]] first moves the Laplacian inside, $\Delta(G*F)=G*\Delta F$, and then shows $\int G(x-y)\,\Delta\varphi(y)\,dy=\varphi(x)$. For that it replaces the singular kernel by the smooth kernel [[EulerBlowup.Ring3D.Lit3.Gdelta]], $G_\delta(y)=-(4\pi)^{-1}(|y|^2+\delta^2)^{-1/2}$. Its Laplacian is the explicit bump $3\delta^2(4\pi)^{-1}(|y|^2+\delta^2)^{-5/2}$, of total mass 1, since $3\int_0^\infty s^2(1+s^2)^{-5/2}\,ds=1$. Green's identity moves the Laplacian from $\varphi$ onto $G_\delta$, and as $\delta\to0$ the bump concentrates at $x$. [[EulerBlowup.Ring3D.Lit3.weylLiouville3]] mollifies $v$. Each mollification is smooth, harmonic and square integrable, hence zero, and a locally integrable function whose mollifications all vanish is zero almost everywhere. The planar counterparts are in [The analysis underneath](#/chapter/the-analysis-underneath).

## The designed flow

::: plain
The flow in space is the Biot-Savart velocity of the lifted vorticity plus the lifted swirl. It is smooth, divergence-free, square integrable and symmetric about the axis. The design starts with zero vorticity, so at time zero the flow is a pure ring of rotation.
:::

Given a design output $D$ for the law `Kaxi r₀ 0`, the velocity [[EulerBlowup.Ring3D.uR3]] is [[EulerBlowup.Ring3D.uDes]] applied to the design's swirl and vorticity,

$$
u(t)=\mathrm{BS}\bigl(\omega(t)\,e_\varphi\bigr)+\frac{\Gamma(t)}{r}\,e_\varphi .
$$

Off the axis `kaxi_trace` rewrites the first term as the poloidal lift of $K\omega$, so $u$ is the lift of the pair $(K\omega,\Gamma)$ for which the ring equations were written. [[EulerBlowup.Ring3D.uR3_facts]] proves that $u$ is smooth jointly in time and space on $[0,T)\times\mathbb R^3$, and that at each time it is divergence-free, square integrable and [[EulerBlowup.Axisymmetric]]: rotating a point about the axis rotates the vector.

Square integrability is where the two terms differ. The swirl term vanishes outside the solid torus [[EulerBlowup.Ring3D.solidTorus]], the points whose meridional point lies in the core disc ([[EulerBlowup.Ring3D.lift_support]]). The Biot-Savart term in general has no compact support, because a vortex ring moves fluid everywhere. It is built from first derivatives of Newtonian potentials of a compactly supported source, so the decay field bounds it by $C/(1+|x|)^2$ at each time, and

$$
\int_{\mathbb R^3}\frac{dx}{(1+|x|)^4}=4\pi\int_0^\infty\frac{s^2\,ds}{(1+s)^4}=\frac{4\pi}{3}
$$

is finite. So the vorticity and the swirl stay in the torus while the velocity has a tail. That is why the ring statement, for times after zero, confines the angular momentum and the curl to the torus and says nothing about the support of the velocity.

The initial datum is [[EulerBlowup.Ring3D.uR3_data]]. The design output has $\omega(0)=0$, so the Biot-Savart term vanishes at time zero and $u(0)=\mathrm{liftSwirl}\,\Gamma(0)$. The fluid spins about the axis inside the torus and is at rest elsewhere. The datum is smooth and compactly supported, and it vanishes where $r<r_0/2$ because the core radius is below $r_0/2$. Its angular momentum is nonzero somewhere, because $\Gamma(0)\ne0$ at some point of the half-plane and the angular momentum is $\Gamma\circ\mathrm{merid}$. The design's support radius is $R_0=1+r_0/10^7$, the core radius 1 of the ring geometry plus $10^{-7}r_0$ ([[EulerBlowup.Ring.SolutionConstruction.ringDesignOutput_of_tower]]). The statement's torus has radius $r_0/4+r_0/10^7$. The first is at most the second exactly when $r_0\ge4$, and at $r_0=4$ both are $1+4\cdot10^{-7}$.

At time zero the swirl is the background $\bar\Gamma(y)=\bar\Gamma_0\,\eta(|y|)$ of the ring tower plus its layers, with $\eta$ a smooth cutoff, so that $\bar\Gamma=\bar\Gamma_0$ for $|y|\le1/2$ and $\bar\Gamma=0$ for $|y|\ge1$. Figure 16.2 turns $\bar\Gamma$ about the axis.

![Left: the meridional half-plane, with the axis at the left edge, a grey strip next to it and a disc made of a dark blue plateau inside a light blue shell, with a red circle in the shell. Right: the same half-plane as a card that turns once around a vertical axis and leaves behind a ring-shaped torus, with red circles in planes through the axis and blue arrows going around the axis. At the end the view turns.](assets/ch16-initial-ring.gif "The background swirl of the design at r₀ = 4, without its wave layers, turned once about the axis. On the half-plane (left) Γ̄ equals Γ̄₀ = 3.2·10⁶ for |y| ≤ 1/2 and falls to 0 across the shell 1/2 < |y| < 1. The turning half-plane leaves behind the solid torus of radius 1, the swirl velocity (Γ̄/r)e_φ, between 7.1·10⁵ and 9.1·10⁵ on the plateau, and the vorticity line |y| = 3/4 in 12 planes. The vorticity of this ring lies in the shell, while the readouts of the tower are taken near the centre of the core, where Γ̄ is flat.")

## A force from a vanishing moment

::: plain
The force has an azimuthal part and a meridional part. The azimuthal part is the swirl residual divided by r. The meridional part must be a smooth, compactly supported field whose curl is the vorticity residual, and such a field exists only if the residual has integral zero. The ring equations make that integral vanish, and the stretching term is what does it.
:::

The force [[EulerBlowup.Ring3D.fR3]] is the poloidal lift of a pair $(F_1,F_2)$ on the half-plane plus the swirl lift of the swirl residual.

```lean
-- from EulerBlowup.Ring3D.Assembly
def fR3 {r₀ : ℝ} (D : RingDesignOutput r₀ (Kaxi r₀ 0)) (F₁ F₂ : ℝ × R2 → ℝ) (t : ℝ) (x : R3) : R3 :=
  liftPol r₀ 0 (fun y ↦ (F₁ (t, y)) • e 0 + (F₂ (t, y)) • e 1) x
    + liftSwirl r₀ 0 (fun y ↦ resGam (Kaxi r₀ 0) D.Gam D.om t y) x
```

So $f=F_2\,e_r+F_1\,e_z+(\mathrm{resGam}/r)\,e_\varphi$. For an axisymmetric flow the azimuthal component of the Euler equations is the swirl equation $D_t\Gamma=r f_\varphi$ of [Swirl plays temperature](#/chapter/swirl-plays-temperature), and resGam is $D_t\Gamma$. In space this is a computation in cylindrical components. For a lifted flow $u$ with meridional part $v$ and swirl $\Gamma$, [[EulerBlowup.Ring3D.pdt3_lift]] and [[EulerBlowup.Ring3D.advect3_lift]] give the time derivative and the advection term off the axis, and their $e_\varphi$ components are $(\partial_t\Gamma)/r$ and $(v\cdot\nabla\Gamma)/r$. So off the axis the $e_\varphi$ component of $f$ equals the $e_\varphi$ component of $\partial_tu+(u\cdot\nabla)u$.

The pair is described by [[EulerBlowup.Ring3D.PolPair]] with a radius $R$. It asks that $R_0<R$ and $2R<r_0$, that both components are smooth forces in the sense of the theorem ([[EulerBlowup.SmoothForce]]), that both vanish outside the disc of radius $2R$ at every time, and that

$$
\partial_zF_2-\partial_rF_1=\mathrm{resOm}.
$$

The curl of a smooth compactly supported planar field has integral zero, since $\partial_zF_2$ integrates to zero along every line of constant $r$ and $\partial_rF_1$ along every line of constant $z$. So a pair can exist only if the {{c16.moment}} holds, $\int\mathrm{resOm}(t)=0$ at every time. For an arbitrary vorticity equation there is no reason for it. For the designs of the ring tower it is a theorem, valid for every velocity law with the properties of the interface.

```lean
-- from EulerBlowup.Ring3D.Force
theorem resOm_moment {r₀ : ℝ} {K : (R2 → ℝ) → (R2 → R2)} (hK : KaxiFacts r₀ K)
    (D : RingDesignOutput r₀ K) : ∀ t ∈ Ico 0 D.T, ∫ x, resOm r₀ K D.Gam D.om t x = 0 := by
```

The proof splits the residual into three pieces,

$$
\mathrm{resOm}=\partial_t\omega+\Bigl(v\cdot\nabla\omega-\frac{v_r}{r}\,\omega\Bigr)-r^{-3}\partial_z(\Gamma^2),\qquad v=K\omega .
$$

- The middle piece is a divergence. The velocity law has $\operatorname{div}v=-v_r/r$, so $v\cdot\nabla\omega-(v_r/r)\,\omega=v\cdot\nabla\omega+(\operatorname{div}v)\,\omega=\operatorname{div}(v\,\omega)$. The velocity is only defined on the half-plane, so the proof multiplies it by a cutoff $\chi$ of the radial slot, equal to 1 above $-r_0/2$ and to 0 below $-3r_0/4$. The vorticity lives in the core, where $\chi=1$, so the product is unchanged, and it is a smooth compactly supported field on the whole plane.
- The torque piece is a derivative in $z$. The factor $r^{-3}$ depends only on the radial slot, so $r^{-3}\partial_z(\Gamma^2)=\partial_z(\chi\,r^{-3}\Gamma^2)$.
- The time piece integrates to $\frac{d}{dt}\int\omega$. The design output's `moment` field says $\int\omega(t)=0$ at every time. It comes from [[EulerBlowup.Ring.SolutionConstruction.om_moment_zero]] of [The ring tower](#/chapter/the-ring-tower), which shows that the steering vorticity and the vorticity of every layer have integral zero.

In the Boussinesq plane the velocity is divergence-free, and the transport term $u\cdot\nabla\omega$ is a divergence by itself. On the ring $\operatorname{div}v=-v_r/r$ is not zero, and $v\cdot\nabla\omega$ alone is not a divergence. The stretching term $-(v_r/r)\,\omega$, which [Swirl plays temperature](#/chapter/swirl-plays-temperature) treats as a small correction for the dressing to absorb, is exactly the term that makes it one. In space this is incompressibility again, since $\operatorname{div}v=-v_r/r$ is the half-plane form of $\operatorname{div}u=0$.

With the moment in hand, [[EulerBlowup.Ring3D.force_recovery_param]] builds the pair. Its input is a smooth force $G$ supported in the disc of radius $R_0$ with integral zero at each time, and its output is two smooth forces supported in the disc of radius $2R$ whose curl is $G$. At each time it applies one fixed linear operator, from [[EulerBlowup.Ring3D.force_recovery]], whose $C^k$ norms are bounded by those of its input, so smoothness in time and the bounds on every derivative pass from $G$ to $(F_1,F_2)$. The operator is [[EulerBlowup.Ring3D.polRec]], the rotation [[BoussinesqBlowup.Jrot]] applied to the planar operator [[BoussinesqBlowup.CurlInversion.recOp]] of [A force that stays smooth](#/chapter/a-force-that-stays-smooth), with its Bogovskii correction on the annulus from $5R/4$ to $15R/8$. The planar version of the original Boussinesq proof, `BoussinesqBlowup.CurlInversion.forceRec` (`BoussinesqBlowup/Original/CurlInversion/Basic/Construction.lean`), also symmetrises its output, which needs even data. The ring construction skips that step, and its data record [[EulerBlowup.Ring3D.RecData]] asks only for smoothness, support in the disc of radius $R$ and mean zero.

[[EulerBlowup.Ring3D.polPair_exists]] takes $R=(R_0+r_0/2)/2$, halfway between the core radius and half the ring radius, so that $R_0<R$ and $2R=R_0+r_0/2<r_0$. At $r_0=4$ the numbers are $R_0=1+4\cdot10^{-7}$, $R=1.5+2\cdot10^{-7}$ and $2R=3+4\cdot10^{-7}$, which is the statement's force radius $3r_0/4+r_0/10^7$ exactly. For larger $r_0$ the force radius $1+r_0/10^7+r_0/2$ is inside it. [[EulerBlowup.Ring3D.designed_force3]] proves that the three components of $f$ are smooth forces, that $f$ is axisymmetric, and that it vanishes where $r<r_0-2R$, which at $r_0=4$ is $r<1-4\cdot10^{-7}$.

## The pressure

::: plain
With the velocity and the force fixed, the Euler equations ask for a pressure whose gradient is the force minus the acceleration. In space a smooth field is a gradient exactly when its curl vanishes. The curl of this leftover vanishes because the azimuthal part of the force matches the swirl equation and the meridional part matches the vorticity equation.
:::

Let $E=f-\bigl(\partial_tu+(u\cdot\nabla)u\bigr)$. [[EulerBlowup.Ring3D.euler_residual_curl_free]] proves that $E$ is smooth on $[0,T)\times\mathbb R^3$ and that its curl vanishes everywhere. Off the axis the proof writes $E$ as a poloidal lift, since by the cylindrical formulas above its azimuthal part is zero. The meridional part $W$ collects the force, the acceleration of $v$ and the centrifugal term,

$$
W_z=F_1-\partial_tv_z-v\cdot\nabla v_z,\qquad W_r=F_2-\partial_tv_r-v\cdot\nabla v_r+\frac{\Gamma^2}{r^3}.
$$

Then `curl3_lift` with zero swirl gives $\operatorname{curl}E=(\operatorname{curl}_2W)\,e_\varphi$. The planar curl of $\partial_tv+v\cdot\nabla v-(\Gamma^2/r^3)\,e_r$ is $\partial_t\omega+v\cdot\nabla\omega+(\operatorname{div}v)\,\omega-\partial_z(\Gamma^2/r^3)$, which is resOm once $\operatorname{div}v=-v_r/r$ is used. The planar curl of $(F_1,F_2)$ is resOm by `PolPair`. So $\operatorname{curl}_2W=0$ and $\operatorname{curl}E=0$ off the axis. The points off the axis are dense and $\operatorname{curl}E$ is continuous, so it vanishes on the axis as well.

[[EulerBlowup.Ring3D.gradient_of_curl_free3_param]] then gives the pressure by the formula of the Poincaré lemma,

$$
p(t,x)=\int_0^1\langle x,E(t,sx)\rangle\,ds ,
$$

and proves that $p$ is smooth in $(t,x)$ with $\nabla p=E$. When $E=\nabla q$ with $q(0)=0$, the integrand is $\frac{d}{ds}q(sx)$ and the formula returns $q(x)$. [[EulerBlowup.Ring3D.designed_classical3]] puts the pieces together: $(u,f,p)$ is a solution in the sense of [[EulerBlowup.ClassicalEuler]] on $[0,T)$, smooth, divergence-free, of finite energy, with $\partial_tu+(u\cdot\nabla)u+\nabla p=f$.

## Readouts and the Beale, Kato and Majda integral

::: plain
The ring tower reads its growth in the half-plane, as a large swirl gradient near the core. In space the swirl is the angular momentum, and the swirl gradient divided by r is part of the vorticity. So each readout moves to space with no loss beyond the factor r, and the stage-by-stage bound on the vorticity has a time integral that passes every level.
:::

[[EulerBlowup.Ring3D.readout_grad3]] gives, at every time $\tau<T$, a point in the torus of radius $R_0$ where $|\nabla\,\mathrm{angMom}(u(\tau))|\ge A(\tau)/2$, with $A(\tau)$ the height of the staircase at the stage containing $\tau$. It is the design's swirl readout carried to space by `angMom_lift` and `gradNorm_lift`. [[EulerBlowup.Ring3D.readout_vort3]] gives the vorticity. The bound $A(\tau)/(2r_0)$ is at most the larger of $|\operatorname{curl}u(\tau)|$ at the lifts of two points of the core, the node $x_c(\tau)$ of the layer being built and the point $x_c(\tau)+x_t(\tau)$ half a wavelength away, as in [The ring tower](#/chapter/the-ring-tower). In particular $|\operatorname{curl}u(\tau)|\ge A(\tau)/(2r_0)$ somewhere in the torus. The design reads $|\nabla\Gamma|/r\ge A/(2r_0)$ at one of the two points, and (16.1) does the rest. Since $A(\tau)$ tends to infinity as $\tau\to T$, so does this lower bound on the vorticity.

The {{c16.bkm}} of Beale, Kato and Majda says that a smooth solution of the Euler equations can lose its smoothness at time $T$ only if the time integral of the maximum vorticity is infinite there [@beale1984]. The ring statement asks for the matching lower bound in a form that needs no supremum. For every $M$ there are a time $T'<T$ and a nonnegative integrable $g$ on $[0,T']$ with $|\operatorname{curl}u(\tau)|\ge g(\tau)$ at some point at each time, and $\int_0^{T'}g\ge M$. [[EulerBlowup.Ring3D.readout_bkm3]] proves it from the design's `bkm` field, which comes from [[EulerBlowup.Ring.SolutionConstruction.bkm_ring]] and gives a $g$ below $A(\tau)/(2r_0)$, and from `readout_vort3`.

The size of the integral can be read off the gap law of [Climbing the staircase](#/chapter/climbing-the-staircase), which holds for the planar record of the ring tower ([[BoussinesqBlowup.SolutionConstruction.Tstar_le_gap_aux]]). Stage $k$ lasts at least $0.7/\sigma_{k-1}$ with $\sigma_{k-1}=\sqrt{\mathfrak A_{k-1}}$, and on it the vorticity bound is $A_k/(2r_0)$ with $A_k=\mathfrak A_k/\kappa$ and $\kappa=10^5$ for the ring design. The gap law gives $\mathfrak A_0\ge10^5$, $\rho_1\ge2.8\times10^{23}$ and $\rho_{n+1}\ge e^{67}\mathfrak A_n^{2.5+3.17(n-1)}$ with $\mathfrak A_n=\mathfrak A_{n-1}\rho_n$. Take each inequality at equality and $r_0=4$. The first stage then has height $A_1/8=3.5\times10^{22}$ and length bound $0.7/\sqrt{10^5}\approx2.2\times10^{-3}$, so its rectangle has area $7.7\times10^{19}$. The area of stage $k$ is $0.7\sqrt{\mathfrak A_{k-1}}\,\rho_k/(2r_0\kappa)$, increasing in both factors, so the equality values bound the areas of the ring tower from below, although the length bound alone can be smaller. The next four stages contribute at least $2.4\times10^{108}$, $7.7\times10^{816}$, $1.7\times10^{8310}$ and $4.1\times10^{109609}$. Each stage dwarfs everything before it, so the integral up to stage $k$ is the area of stage $k$ to every printed digit.

![Left, a schematic step function of time with widening rectangles under each step. Right, three rising curves on a logarithmic axis of decimal digits against the stage number, with a box listing the stage areas.](assets/ch16-bkm.png "Left, a schematic: the vorticity bound A/(2r₀) is a step function of time, one rectangle per stage, and stage k lasts at least 0.7/σ at the previous stage. Right: the number of decimal digits of the height, of the length bound and of the area of each stage, with the gap law taken at equality and r₀ = 4. The areas in the box are lower bounds for the ring tower.")

## Uniqueness in space

::: plain
The theorem also says that no other flow in a Lipschitz class has the same initial data and force. The proof is the three-dimensional energy argument of the uniqueness chapter, which never meets the pressure.
:::

[Uniqueness without the pressure](#/chapter/uniqueness-without-the-pressure) gives the argument, with the class [[EulerBlowup.InLipschitzClass3]], the projection [[EulerBlowup.Ring3D.lerayQ3]] onto the weakly curl-free fields and the constant $K=6M$. Two facts connect it to the designed flow. [[EulerBlowup.Ring3D.designed_lipschitz3]] puts $u$ in the class on $[0,T']$ for every $T'<T$. Then [[EulerBlowup.Ring3D.uniqueness_lipschitz3]] proves that any $u'$ in the class with the same force and $u'(0)=u(0)$ equals $u$ on $[0,T']$. Its extra hypothesis, that $f$ is continuous on $[0,T']\times\mathbb R^3$, holds because $f$ is smooth. The only field of `PotentialTheoryR3` this proof reads is the Weyl-Liouville field.

## Rescaling the ring radius

::: plain
The ring tower needs a core of radius at least 1 inside a ring at least four times as large, so it builds the flow only for r₀ ≥ 4. The Euler equations have a scaling that shrinks a solution in space and speeds it up in time by the same factor. That scaling carries the flow at r₀ = 4 to every smaller radius, with the same heights and the same Beale, Kato and Majda integral.
:::

The {{c16.ringradius}} $r_0$ is the distance from the axis to the centre of the core. The ring geometry of [Swirl plays temperature](#/chapter/swirl-plays-temperature) asks for a core radius at least 1 and at most $r_0/4$, which forces $r_0\ge4$ ([[EulerBlowup.Ring.RingGeom.four_le_r₀]]). The proposition [[EulerBlowup.Ring3D.StatementAt]] $r_0$ is the ring theorem at one radius, and every radius in it is proportional to $r_0$: the initial velocity vanishes where $r<r_0/2$, the torus has radius $r_0/4+r_0/10^7$, the force vanishes outside radius $3r_0/4+r_0/10^7$, and the vorticity readout is $A/(2r_0)$. [[EulerBlowup.Ring3D.statementAt_iff]] says the ring theorem [[EulerBlowup.Ring.Theorem01primeStatement']] is StatementAt $r_0$ for every $r_0>0$.

For $c>0$ the scaled fields [[EulerBlowup.Ring3D.scaleU]], [[EulerBlowup.Ring3D.scaleP]] and [[EulerBlowup.Ring3D.scaleF]] are

$$
u_c(t,x)=u(ct,cx),\qquad p_c(t,x)=p(ct,cx),\qquad f_c(t,x)=c\,f(ct,cx).
$$

Each term of the Euler equations picks up one factor $c$. The chain rule gives $\partial_tu_c=c\,(\partial_tu)(ct,cx)$, $(u_c\cdot\nabla)u_c=c\,\bigl((u\cdot\nabla)u\bigr)(ct,cx)$ and $\nabla p_c=c\,(\nabla p)(ct,cx)$, so the scaled triple solves the equations with the scaled force ([[EulerBlowup.Ring3D.classicalEuler_rescale]]), and $\operatorname{div}u_c=c\,(\operatorname{div}u)(ct,cx)=0$. The velocity keeps its size and the force grows by $c$. Distances to the axis scale as $r(cx)=c\,r(x)$ ([[EulerBlowup.Ring3D.cylR_smul]]), so a ring at radius $R$ becomes a ring at radius $R/c$ and every support radius is divided by $c$.

The readouts behave as the statement needs. [[EulerBlowup.Ring3D.staircaseRescale]] keeps the heights $A_k$ and divides the stage times and $T$ by $c$, and the stage at time $\tau$ is the old stage at time $c\tau$ ([[EulerBlowup.Ring3D.stage_rescale]]). The angular momentum scales as $\mathrm{angMom}(u_c)(x)=c^{-1}\mathrm{angMom}(u)(cx)$, so its gradient at $x$ is the old gradient at $cx$, and the swirl readout $A/2$ is unchanged. The curl gains a factor $c$, so the vorticity readout $A/(2R)$ becomes $cA/(2R)=A/(2R/c)$, the readout for the new radius $R/c$. A nonnegative $g$ below the vorticity becomes $c\,g(c\tau)$, and

$$
\int_0^{T'/c}c\,g(c\tau)\,d\tau=\int_0^{T'}g(\tau)\,d\tau ,
$$

so the Beale, Kato and Majda integral does not change. The bound on the angular momentum and the velocity holds with the constant $\max(M,M/c)$, and [[EulerBlowup.Ring3D.smoothForce_rescale]] and [[EulerBlowup.Ring3D.inLipschitzClass3_rescale]] carry the force bounds and the Lipschitz class. Uniqueness transfers because the scaling is invertible.

[[EulerBlowup.Ring3D.statementAt_rescale]] packages all of this: StatementAt $R$ implies StatementAt $r$ for any positive $R$ and $r$, with $c=R/r$. The top of the proof splits on the radius. It builds the flow directly when $r_0\ge4$ and rescales the flow at $r_0=4$ otherwise, with $c=4/r_0$.

```lean
-- from EulerBlowup.Outline
  rw [statementAt_iff]
  intro r₀ hr₀
  by_cases h4 : 4 ≤ r₀
  · exact hAt r₀ h4
  · exact statementAt_rescale (by norm_num : (0 : ℝ) < 4) hr₀ (hAt 4 le_rfl)
```

The Comparator statement uses $r_0=1$, so $c=4$. The ring of radius 4 with core radius about 1 becomes a ring of radius 1 with core radius about $1/4$, the stage times and the blowup time are divided by 4, and the vorticity readout $A/8$ becomes $A/2$.

![Two half-planes side by side. Left, a ring at radius 4 with its core, a solid circle and a larger dashed circle, and shaded strips near the axis. Right, the same picture at radius 1. An arrow between them is labelled c = 4.](assets/ch16-rescale.png "Schematic. Left: the half-plane of the ring at r₀ = 4, with the core (blue), the statement's torus of radius r₀/4 + r₀/10⁷ (solid circle), the force radius 3r₀/4 + r₀/10⁷ (dashed circle), the strip r < r₀/2 where u(0) vanishes (grey) and the strip where the force vanishes (orange). At r₀ = 4 the design's radii equal the statement's. Right: the same picture shrunk by c = 4, the ring at r₀ = 1.")

## The final theorem

::: plain
The Comparator statement asks for one flow, with the ring at radius 1. A short chain of theorems connects it to the certificates, each supplying one ingredient, and the Comparator proof reads the flow off the ring theorem.
:::

[[EulerBlowup.Num.Cert.theorem01prime]] is the ring theorem, proved by [[EulerBlowup.Ring3D.theorem01prime]] applied to [[EulerBlowup.Num.Cert.landingWindowsW_cert]], the dressed landing windows assembled from the certificates of [Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel). [[EulerBlowup.Ring3D.theorem01prime]] turns the windows into [[EulerBlowup.Ring3D.RingDesignExists]], a design output for every radius $r_0\ge4$ and every velocity law with the interface, by [[EulerBlowup.Ring.SolutionConstruction.ringDesignExists]] of [The ring tower](#/chapter/the-ring-tower). [[EulerBlowup.Ring3D.theorem01prime_of_design']] in `EulerBlowup/Outline.lean` runs the steps of this chapter at each radius $r_0\ge4$. The ring design is its only hypothesis: the three analytic facts [[EulerBlowup.Ring3D.Lit3.potential_theory_R3]], [[BoussinesqBlowup.Lit.bogovskii_annulus_R2]] and [[BoussinesqBlowup.Lit.potential_theory_R2]] are theorems, and the steps use them directly.

1. [[EulerBlowup.Ring3D.kaxiFacts]] makes `Kaxi r₀ 0` a velocity law with the interface, and the design hypothesis gives a design output $D$ for it.
2. [[EulerBlowup.Ring3D.polPair_exists]] gives the meridional force with $R=(R_0+r_0/2)/2$.
3. [[EulerBlowup.Ring3D.designed_classical3]] gives the pressure and the classical solution.
4. `uR3_facts` and `uR3_data` give smoothness, incompressibility, finite energy, symmetry and the initial ring of rotation. `lift_support` and the bound $R_0\le r_0/4+r_0/10^7$ put the initial velocity in the torus, and [[EulerBlowup.Ring3D.designed_support3]] does the same for the angular momentum and the curl at all times.
5. `designed_force3` and [[EulerBlowup.Ring3D.designed_force_support3]] give the force clauses.
6. `readout_grad3`, `readout_vort3` and `readout_bkm3` give the readouts, and [[BoussinesqBlowup.Staircase.tendsto_A_stage]] gives $A(\tau)\to\infty$ as $\tau\to T$.
7. [[EulerBlowup.Ring3D.designed_bounded3]] bounds the change of angular momentum, the axial velocity and the radial velocity, and `designed_lipschitz3` gives the Lipschitz class.
8. `uniqueness_lipschitz3` gives uniqueness.

The Comparator theorem `euler_smooth_force_blowup` takes $r_0=1$ and keeps the clauses it needs. Its vorticity clause asks for a $g$ tending to infinity with $|\operatorname{curl}u(\tau)|\ge g(\tau)$ at some point at each time, and the proof takes $g(\tau)=A(\tau)/(2\cdot1)$ from the vorticity readout.

```lean
-- from EulerBlowup.Solution
  obtain ⟨T, hT, S, u, f, p, h1, _h2, h3, _h4, _h5, _h6, _h7, h8,
      _h9, _h10, _h11, _h12, h13, h14, h15, _h16, h17, h18⟩ :=
    EulerBlowup.Num.Cert.theorem01prime 1 one_pos
  refine ⟨T, hT, u, f, p, h1, h3, h8, ?_, h15, h17, h18⟩
  refine ⟨fun τ ↦ S.A (S.stage τ) / (2 * 1), h14.atTop_div_const (by norm_num), ?_⟩
  intro τ hτ
  obtain ⟨x, _, hx⟩ := h13 τ hτ
  exact ⟨x, hx⟩
```

The discarded clauses are the symmetry, the supports, the nonzero swirl, the swirl readout and the bounds. The rest are the classical solution, the compactly supported datum, the smooth force, the vorticity readout with its limit, the integral, the Lipschitz class and uniqueness, which is the list of [What is proved](#/chapter/what-is-proved).

## What the ring adds

::: plain
Every feature of the Euler proof that the plane does not have is either absorbed into the dressing of the planar reduced equation or handled by an exact identity. The only numerical input is a family of dressed windows for that planar equation.
:::

- The swirl plays temperature, with effective buoyancy $\kappa_{\rm eff}=2\bar\Gamma/r^3$, and one change of variables turns a ring stage into a planar stage ([Swirl plays temperature](#/chapter/swirl-plays-temperature)).
- Stretching, trace and pumping enter the reduced equation of each stage as dressing slots. At the base stage they fill $\varepsilon_1$, $\varepsilon_2$, $\varepsilon_3$ and $\eta_{\rm add}$ with $\Lambda=0$, inside the box $\varepsilon\le0.0008$, $\eta\le0.0002$ of the planar dressed small family, and the later stages use the same boxes as the plane.
- The nodes drift with the layer velocities, and the centre weight switches each new layer's pull on the centre on smoothly. Explicit bounds keep the moving centre within $10^{-7}r_0$ of the centre of the core, each node close to it on the scale of its own layer, and the conjugation factor between $e^{-10^{-7}}$ and $e^{10^{-7}}$, so their effect lands in the same boxes ([The ring tower](#/chapter/the-ring-tower)).
- The lift to space is a set of exact identities, `curl3_lift`, `div3_lift` and `angMom_lift`, with no estimate.
- The force exists because $\int\mathrm{resOm}=0$, which follows from the stretching term and the zero mean of every vorticity layer.
- The pressure is the Poincaré integral of a curl-free leftover.
- The ring radius is moved by the scaling symmetry of the equations.

So the ring theorem asks the certified numerics for one thing, [[BoussinesqBlowup.LandingWindowsW]], the dressed windows of the planar reduced ODE, and no ring stage ever runs undressed. The ring needs only the dressed part of the planar certificates, and everything the ring adds lies between those certificates and the flow in space, either inside a dressing box or in an exact identity.
