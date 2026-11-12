---
number: 15
slug: the-ring-tower
title: The ring tower
summary: The planar tower rebuilt on the ring, with a node background for every layer, a velocity recipe with a curvature term, a centre that moves with weighted layer velocities, a separation lemma for drifting nodes, a first stage that is already dressed, and the design output handed to three dimensions.
phases: [ring-tower]
---

::: plain
The planar tower stacks waves at one stagnation point, each steered by a slow rotation and read against the waves beneath it. The ring tower is the same stack inside one cross-section of a spinning ring. The stagnation point now drifts a little, each wave is read against its own slightly displaced point, and the velocity law carries a correction for the curvature of the ring. Every extra motion has an explicit bound, and at the end every stage is still a dressed run of the planar reduced equation.
:::

[Swirl plays temperature](#/chapter/swirl-plays-temperature) showed that one ring layer is a planar layer with a few small corrections, and that one change of variables turns a ring stage into a planar stage whose reduced equation is dressed. The proof needs infinitely many stages stacked on top of one another, each one built on the flow the earlier ones left behind, as in [The tower as one system](#/chapter/the-tower-as-one-system) and [Climbing the staircase](#/chapter/climbing-the-staircase). The ring tower does that stacking, and most of its size goes into one new difficulty. In the plane all layers share one fixed point. On the ring they do not.

## A planar tower inside

::: plain
The data of a ring tower is the data of a planar tower plus five more pieces: the background swirl, the steering flow and its vorticity, a moving centre, and one moving node per layer. Every planar schedule, frequency and amplitude is kept. The designed fields on the ring are the planar layers placed around the moving centre and added to the background.
:::

The ring tower record wraps a planar one and adds the ring pieces.

```lean
-- from EulerBlowup.TowerData.State
structure TowerData (g : RingGeom) (κc : ℝ) (Pr : Profiles) where
  pl : BoussinesqBlowup.Tower.TowerData κc Pr
  GamBar : R2 → ℝ
  vSt : ℝ → R2 → R2
  omSt : ℝ → R2 → ℝ
  xc : ℝ → R2
  node : ℕ → ℝ → R2
...
def nodeRel (m : ℕ) (t' : ℝ) : R2 := T.node m t' - T.xc t'
```

The field `pl` is a complete planar [[BoussinesqBlowup.Tower.TowerData]]: the stage times $t_k$, the frequencies $N_m$, the wave vectors $\xi_m$, the amplitudes, the slow clocks and the layer fields themselves. The planar layer fields $\theta_{L,m}$, $u_{L,m}$ and $\omega_{L,m}$ are functions of an offset $x$ from a reference point, exactly as in the plane. `GamBar` is the background swirl $\bar\Gamma$, `vSt` and `omSt` are the steering velocity and vorticity of [Swirl plays temperature](#/chapter/swirl-plays-temperature), `xc` is the point $x_c(t)$ the layers are centred on, and `node m` is the node of layer $m$. The previous chapter called $x_c$ the moving node. Here every layer has a node of its own, so $x_c$ is called the centre, and the point $0$ is the fixed middle of the core. The derived field [[EulerBlowup.Ring.Tower.TowerData.nodeRel]] is the offset of node $m$ from the centre.

The fields on the ring come straight out of this record. Each planar layer is switched on at its insertion time $t_{\rm in}(m)$, evaluated at the offset $y-x_c(t)$ from the moving centre, and added to the background.

```lean
-- from EulerBlowup.SolutionConstruction.ForceSum.DesignedFields
@[expose]
def GamL (m : ℕ) (t : ℝ) (y : R2) : ℝ := if T.pl.tIn m ≤ t then T.pl.θL m t (y - T.xc t) else 0
@[expose]
def omL (m : ℕ) (t : ℝ) (y : R2) : ℝ := if T.pl.tIn m ≤ t then T.pl.omL m t (y - T.xc t) else 0
@[expose]
def vL (m : ℕ) (t : ℝ) (y : R2) : R2 := if T.pl.tIn m ≤ t then T.pl.uL m t (y - T.xc t) else 0

@[expose]
def Gam (t : ℝ) (y : R2) : ℝ := T.GamBar y + ∑' m, GamL T m t y
@[expose]
def om (t : ℝ) (y : R2) : ℝ := T.omSt t y + ∑' m, omL T m t y
@[expose]
def vel (t : ℝ) (y : R2) : R2 := T.vSt t y + ∑' m, vL T m t y
```

So the designed swirl [[EulerBlowup.Ring.SolutionConstruction.Designed.Gam]] is $\bar\Gamma+\sum_m\theta_{L,m}(t,y-x_c(t))$, with the planar temperature layers playing swirl, and the designed vorticity [[EulerBlowup.Ring.SolutionConstruction.Designed.om]] is the steering vorticity plus the planar vorticity layers. Whatever these fields fail to satisfy in the ring equations is the force. [[EulerBlowup.Ring.SolutionConstruction.Designed.FGam]] is the transport residual $\partial_t\Gamma+v\cdot\nabla\Gamma$ of the swirl, and [[EulerBlowup.Ring.SolutionConstruction.Designed.Fom]] is the vorticity residual $\partial_t\omega+v\cdot\nabla\omega-(v_r/r)\omega-r^{-3}\partial_z(\Gamma^2)$, the two leftovers of the previous chapter.

## Layers around a moving node

::: plain
In the plane each layer is built on the flow beneath it, frozen near one point. On the ring that point is the layer's own node, and the flow beneath it is the background swirl, the steering and all older layers, seen from the node. The recipe that turns a background into a layer is the planar recipe with one extra term for the curvature of the ring.
:::

A planar layer is built from a [[BoussinesqBlowup.Layer.Background]], which records the start and end of a time window, the steering angle $\psi$, the velocity $U$, temperature and vorticity of the flow beneath the layer as functions of the offset from the stagnation point, and a frame angle with an entry flag that fix the direction of the seed. The ring version adds one field, the path of the point the background is seen from.

```lean
-- from EulerBlowup.Layer.Phase.NodeKinematics
structure NodeBackground (g : RingGeom) extends Layer.Background where
  xc : ℝ → R2

namespace NodeBackground

variable {g : RingGeom} (B : NodeBackground g)

@[expose]
def rc (t : ℝ) : ℝ := g.rc B.xc t
@[expose]
def mu (t : ℝ) : ℝ := g.mu B.xc t
@[expose]
def GamC (t : ℝ) : ℝ := B.Th t 0
@[expose]
def OmC (t : ℝ) : ℝ := B.Om t 0
@[expose]
def kappaC (t : ℝ) : ℝ := 2 * B.GamC t / B.rc t ^ 3
@[expose]
def H (t : ℝ) : R2 := (pd 0 (B.Om t) 0) • e 0 + (pd 1 (B.Om t) 0) • e 1
@[expose]
def gz (t : ℝ) : ℝ := 2 * (B.G t 0) / B.rc t ^ 3
@[expose]
def imu (t : ℝ) : ℝ := ∫ s in B.tIn..t, B.mu s
```

A {{c15.nodebg}} knows the distance $r_c(t)$ of its point to the axis and the rate $\mu=\dot r_c/r_c$ at which that distance changes ([[EulerBlowup.Ring.RingGeom.mu]]). It knows the swirl $\Gamma_c$ at the point, and from it the effective buoyancy $\kappa_C=2\Gamma_c/r_c^3$ of [Swirl plays temperature](#/chapter/swirl-plays-temperature), read at the node. The pumping coefficient $g_z=2\,\partial_z\Gamma/r_c^3$ uses the axial slope of the swirl there. The integral $\int\mu$ from the start of the stage, [[EulerBlowup.Ring.Layer.NodeBackground.imu]], is $\log\bigl(r_c(t)/r_c(t_{\rm in})\bigr)$, the accumulated stretching.

The tower assigns such a background to every layer. [[EulerBlowup.Ring.Tower.TowerData.nbg]] builds the background of layer $m$ from the tower: its point is node $m$, its temperature is $\bar\Gamma+\sum_{i<m}\theta_{L,i}$ ([[EulerBlowup.Ring.Tower.TowerData.GamFlat]]), its vorticity is the steering vorticity plus the older vorticity layers, and its velocity is the steering velocity plus the older velocity layers ([[EulerBlowup.Ring.Tower.TowerData.Vlt]]) minus the velocity of the node. All of it is read at offsets from node $m$. This is the planar picture of [A layer on a background](#/chapter/a-layer-on-a-background), with the stagnation point replaced by a node that moves.

The velocity of a layer is where the curvature enters. In the plane a layer's vorticity is a packet $g\cos(N\varphi+\vartheta)$, and its stream function solves $\Delta\psi=\omega$. The planar recipe [[BoussinesqBlowup.Layer.parA]] writes $\psi=\operatorname{Re}\bigl(A\,e^{i(N\varphi+\vartheta)}\bigr)$ and expands the complex amplitude as $A=a_0+a_1+\dots$, with

$$
a_0=-\frac{g}{N^2|\nabla\varphi|^2},\qquad a_{k+1}=\frac{T a_k}{N^2|\nabla\varphi|^2},\qquad
Ta=\Delta a+2iN\,\nabla\varphi\cdot\nabla a+iN a\,\Delta\varphi .
$$

On the ring the stream function solves $-L\Psi=r\omega$ with $L=\Delta-r^{-1}\partial_r$, and slot 1 of the Lean coordinates is the radial direction. The ring recipe is the same expansion for the new operator.

```lean
-- from EulerBlowup.Layer.Velocity.Packet.StreamFunction
@[expose]
def TLop (rg : RingGeom) (xc : R2) (N : ℝ) (φl : R2 → ℝ) (a : R2 → ℂ) (x : R2) : ℂ :=
  Layer.parT N φl a x -
    (((rg.radN xc x)⁻¹ : ℝ) : ℂ) * (Layer.pdC 1 a x + Complex.I * N * (pd 1 φl x : ℂ) * a x)

@[expose]
def aRing (rg : RingGeom) (xc : R2) (N : ℝ) (φl : R2 → ℝ) (g : R2 → ℝ) : ℕ → R2 → ℂ
  | 0 => fun x ↦ ((rg.radN xc x * g x : ℝ) : ℂ) / ((N ^ 2 * Layer.gradSq φl x : ℝ) : ℂ)
  | k + 1 => fun x ↦ TLop rg xc N φl (aRing rg xc N φl g k) x / ((N ^ 2 * Layer.gradSq φl x : ℝ) : ℂ)
```

[[EulerBlowup.Ring.Layer.TLop]] is the planar $T$ ([[BoussinesqBlowup.Layer.parT]]) minus $r^{-1}(\partial_ra+iN\,\partial_r\varphi\,a)$, which is what $-r^{-1}\partial_r$ does to $a\,e^{iN\varphi}$. [[EulerBlowup.Ring.Layer.opLNC_mul_exp_phase_ring]] proves $L(a\,e^{iN\varphi})=e^{iN\varphi}\bigl(Ta-N^2|\nabla\varphi|^2a\bigr)$ with this $T$. The first term [[EulerBlowup.Ring.Layer.aRing]] carries the factor $r$ from the source $r\omega$, and the opposite sign because the ring writes $-L\Psi=r\omega$ where the plane writes $\Delta\psi=\omega$. Each step divides by $N^2|\nabla\varphi|^2$ while $T$ multiplies by at most a constant times $N$, so each term is smaller than the last by a factor of order $1/N$. The distance to the axis is measured at $x_c+x$ ([[EulerBlowup.Ring.RingGeom.radN]]), so the recipe is centred at whatever point the layer is read from.

The truncated ring stream function solves the ring equation up to an explicit remainder.

```lean
-- from EulerBlowup.Layer.Velocity.Packet.StreamFunction
theorem neg_opLN_PsiK_ring_eq (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc)
    (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseRegimeRing rg X M γ CX ℓ') (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l)
    (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (ϑ : ℝ) :
    ∀ x, -opLN rg xc (PsiK_ring rg xc N (Layer.phiL l X) ϑ g K) x =
      rg.radN xc x * Layer.packet N l X ϑ g x - rKRing rg xc N (Layer.phiL l X) ϑ g K x := by
```

In words, $-L\Psi_K=r\cdot(\text{packet})-r_K$, where $r_K$ is the real part of $e^{i(N\varphi+\vartheta)}N^2|\nabla\varphi|^2a_{K+1}$. The planar [[BoussinesqBlowup.Layer.lap_psiK_eq_packet_add_rK]] says $\Delta\psi_K=\text{packet}+r_K$ with a remainder of the same shape. The companion [[EulerBlowup.Ring.Layer.KN_packet_sub_vK_ring]] turns this into a statement about velocities: the velocity law, recentred at the node by [[EulerBlowup.Ring.KN]] and applied to the packet, differs from the explicit velocity $v_K=-r^{-1}\nabla^\perp\Psi_K$ ([[EulerBlowup.Ring.Layer.vKRing]]) by the velocity of the remainder divided by $r$.

What the tower asks of a layer at its reference point also changes. The planar [[BoussinesqBlowup.Tower.SiteJetBounds]] asks that at the stagnation point the temperature gradient of layer $i$ be $\Theta_i\xi_i$ up to a small multiple of its size, that its velocity gradient be the shear $\Omega_i\,\hat\xi_i^\perp\langle\hat\xi_i,\cdot\rangle$ along its crests up to a small multiple of $\sigma$, and that the layer, its velocity and the gradient of its vorticity all vanish there. The ring version reads the layer at the offset 0 from the centre and changes two things.

```lean
-- from EulerBlowup.TowerData.RunClass.Basic
def TowerData.conjFactor {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr) (i : ℕ) (u : ℝ) : ℝ :=
  g.rad (T.node i u) / g.rad (T.node i (T.pl.tIn i))

structure SiteJetBoundsRing {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T : TowerData g κc Pr) (eps : ℕ → ℝ) (i' : ℕ)
    (t' : ℝ) : Prop where
  diffθ : DifferentiableAt ℝ (T.pl.θL i' t') 0
  diffu : DifferentiableAt ℝ (T.pl.uL i' t') 0
  theta : ‖((pd 0 (T.pl.θL i' t') 0) • e 0 + (pd 1 (T.pl.θL i' t') 0) • e 1) - T.pl.Theta i' t' • T.pl.xi i' t'‖ ≤
    eps i' * T.pl.Agrad i' t'
  conj : Real.exp (-1e-7) ≤ T.conjFactor i' t' ∧ T.conjFactor i' t' ≤ Real.exp 1e-7
  vel : ‖fderiv ℝ (T.pl.uL i' t') 0 -
      (T.conjFactor i' t' * T.pl.Omega i' t') •
        ContinuousLinearMap.smulRight (innerSL ℝ (‖T.pl.xi i' t'‖⁻¹ • T.pl.xi i' t'))
          (perp (‖T.pl.xi i' t'‖⁻¹ • T.pl.xi i' t'))‖ ≤ eps i' * T.pl.sigmaFlat i'
```

First, the vanishing conditions are gone. Nothing in [[EulerBlowup.Ring.Tower.SiteJetBoundsRing]] forces a ring layer or its velocity to vanish at the centre. Second, the shear amplitude is multiplied by the {{c15.conjfactor}}, the ratio of the node's present distance to the axis to its distance at birth, pinned between $e^{-10^{-7}}$ and $e^{10^{-7}}$. The factor has a simple origin. In axisymmetric flow the vorticity equation $D_t\omega=(u_r/r)\,\omega+r^{-3}\partial_z(\Gamma^2)$ says that $\omega/r$ is carried along with the fluid apart from the torque, so the vorticity of a layer grows in proportion to the radius of the point it sits on. [[EulerBlowup.Ring.SolutionConstruction.conjFactor_eq_exp_imu_fan]] proves that the factor is $e^{\int\mu}$, the exponential of the accumulated stretching of the node background.

The relative buoyancy is controlled with the same factor. [[EulerBlowup.Ring.Tower.kappaC_close_at]] proves that throughout stage $k$ the effective buoyancy at node $k$ and at node $k+1$ satisfies

$$
\left|\frac{\kappa_C(t)}{\kappa_c\cdot\text{conjFactor}(t)}-1\right|\le10^{-6},
$$

where $\kappa_c$ is the planar constant, $10^5$ in the design. Its budget asks that twelve times the distances of the nodes from the centre, measured in units of $r_0$, plus the swirl carried by the layers, measured in units of the background swirl $\bar\Gamma_0$ at the centre, stay below $5\times10^{-7}$. So once the slow change of radius is divided out, the buoyancy at the nodes that matter stays within a relative $10^{-6}$ of the planar constant.

## The moving centre

::: plain
In the plane every layer vanishes at the stagnation point, so that point never moves. A ring layer need not vanish there. Instead of asking for it, the ring tower moves its centre with the layers' velocities at the centre, and each new layer's velocity is added to that motion gradually, by a smooth switch.
:::

The motion of the centre and the nodes is one hypothesis on the tower, stated up to a time $\tau$ in stage $k$.

```lean
-- from EulerBlowup.TowerData.RunClass.Basic
structure NodeKinematics (k : ℕ) (τ : ℝ) : Prop where
  centre : ∀ t' ∈ Icc 0 τ,
    HasDerivWithinAt T.xc (∑ m ∈ Finset.range (k + 2), if T.pl.tIn m ≤ t' then T.cwt m t' • T.pl.uL m t' 0 else 0) (Icc 0 τ) t'
  nodes : ∀ j, j ≤ k + 1 → ∀ t' ∈ Icc (T.pl.tIn j) τ, 0 ≤ t' →
    HasDerivWithinAt (T.node j) (T.Vlt j t' (T.nodeRel j t')) (Icc (T.pl.tIn j) τ) t'
  insert : ∀ j, 1 ≤ j → j ≤ k + 1 → T.pl.tIn j ≤ τ → T.node j (T.pl.tIn j) = T.xc (T.pl.tIn j)
  centre_cont : ContinuousOn T.xcDot (Icc 0 τ)
...
```

[[EulerBlowup.Ring.Tower.TowerData.NodeKinematics]] has three parts. The centre moves with $\sum_m w_m(t)\,u_{L,m}(t,0)$, the velocities of the layers already inserted, each read at the centre and multiplied by a centre weight. The steering flow is a rotation about the centre, so it vanishes there and does not appear. Node $j$ moves with the steering and the layers older than $j$, read at the node itself. And node $j$ is born at the centre at the insertion time of layer $j$.

The weights are two lines of the tower record.

```lean
-- from EulerBlowup.TowerData.State
@[expose]
def chiK (k : ℕ) (t : ℝ) : ℝ := flatStep ((T.pl.slow k t - 8 / 5) / (1 / 4))
@[expose]
def cwt (m : ℕ) (t : ℝ) : ℝ := if m = 0 then 1 else T.chiK (m - 1) t
```

The base layer always has weight 1. Layer $m\ge1$ is born during stage $m-1$, and its {{c15.centreweight}} is [[BoussinesqBlowup.flatStep]] applied to $(s-8/5)/(1/4)$, where $s$ is the slow clock of stage $m-1$. The step is the planar smooth step: $\text{flatStep}(x)$ is $\int_0^x e^{-1/(y(1-y))}\,dy$ divided by the total $Z=\int_0^1e^{-1/(y(1-y))}\,dy$ for $x\in[0,1]$, 0 before and 1 after. The constant [[BoussinesqBlowup.flatZ]] is pinned in $[0.0070298584058,\,0.0070298584238]$ by the theorem [[BoussinesqBlowup.Lit.flatZ_mem]]. So the weight is 0 until $s=8/5$, reaches $1/2$ at $s=1.725$, and is 1 from $s=37/20=1.85$ on. Its steepest rate is $4e^{-4}/Z\approx10.42$ per unit of slow time, at the midpoint.

The slow clock of a stage reaches the landing crossing only after 1.85. On the ring the crossing time $s_v$ of the base stage lies in $[1.8994,1.9084]$, and for the later stages the realized big box puts it in $[1.8990,1.9087]$. So by the time a stage lands, the layer born in it counts fully in the motion of the centre.

![Left: the weight of a new layer rising smoothly from 0 at slow time 8/5 to 1 at 37/20, with the base layer at 1 and three crossing windows near 1.9 drawn as bars. Right: the rate of change of the weight, a bump peaking at about 10.42 at 1.725.](assets/ch15-centre-weight.png "The centre weight of a new layer against the slow clock of the stage it is born in, with the base layer for comparison. The bars are the certified windows for the slow crossing time: the dressed small box and the realized big box that the ring uses, and the planar undressed window that it never uses. All three begin after 37/20, where the weight is already 1.")

The centre moves slowly. The tower specification bounds its speed by $\|\dot x_c\|\le16\,N_1^{-2+2\beta_1}P^2$ ([[EulerBlowup.Ring.Tower.TowerSpecRing.siteSpeed]]), where $P=(\ln N_1)^C$ is the logarithmic gauge of the first layer, and bounds the total distance travelled, $\int_0^t\|\dot x_c\|$ ([[EulerBlowup.Ring.Tower.TowerData.dTot]]), by $N_1^{-2+2\beta_1}P$ ([[EulerBlowup.Ring.Tower.TowerSpecRing.dtot]]). Since the centre starts at 0, [[EulerBlowup.Ring.SolutionConstruction.node_near_ring]] concludes that for every time before blowup $\|x_c\|\le10^{-7}r_0$ and $r_c\le r_0(1+10^{-7})$.

Each node stays close to the centre on the scale of its own layer. The bounds [[EulerBlowup.Ring.Tower.TowerData.LnodeGrow]] hold from the insertion of layer $m$ to the end of the stage that builds it:

$$
\|x_m-x_c\|\le N_m^{-2+2\beta}P_m,\qquad |\langle\xi_m,\,x_m-x_c\rangle|\le N_m^{-1+\beta}P_m ,
$$

where $x_m$ is the node and $P_m$ the gauge of layer $m$. The layer's crests are $2\pi/N_m$ apart, so the second bound says the node sits at a phase offset of order $N_m^{-1+\beta}$ radians from the centre, a vanishing fraction of one crest. Once the layer has landed, the same record bounds the velocity of layer $m$ at its own node, $\|u_{L,m}(x_m)\|\le\sigma N_m^{-2+3\beta/2}P_m$, with the sharper $\sigma N_m^{-2+\beta}P_m$ for the component across the crests.

One more planar number is read at slow time $8/5$. The planar tower sets the seed of each new layer from a growth exponent $\Lambda$, as $\theta_{\rm seed}=\theta_{\rm park}e^{-\Lambda}$, and in the plane $\Lambda$ is the logarithm of the growth at parking. The ring reads it earlier: [[EulerBlowup.Ring.Tower.base_exists_ring]] sets $\Lambda_1=\log\text{growth}$ at slow time $8/5$ of stage 0. [[EulerBlowup.Ring.Tower.growth_tail_ring]] proves that from $8/5$ until parking the logarithm of the growth rises by at most $9/20$. The growth does not decrease on the way, so $e^\Lambda\le\text{growth}(t_{k+1})$, and [[EulerBlowup.Ring.Tower.hfam_of_Lr_aux_birth31_upper]] turns the tail bound into $\text{growth}(t_{k+1})\cdot\theta_{\rm seed}\le31\,\theta_{\rm park}$, using $e^{9/20}\approx1.568\le31$. The second inequality says that the seed, grown until parking, is at most 31 times the parking size. Both are part of what [[EulerBlowup.Ring.Tower.TowerData.LandedR]] records for a landed layer. Slow time $8/5$ is reached before the stage ends: [[EulerBlowup.Ring.Tower.lemmaH0R_of_Lr_aux_land85]] proves that the time at slow clock $8/5$ is at most $t_{k+1}$.

## Nodes that drift apart

::: plain
Each node rides on the flow of the layers older than itself, so two consecutive nodes feel slightly different velocities and slowly separate. What matters is the separation measured across the crests of the older layer, because that shifts the phase of its wave. A cancellation keeps that phase shift tiny, and a bootstrap turns the cancellation into bounds.
:::

Take consecutive nodes $x_m$ and $x_{m+1}$ and their separation $\delta=x_{m+1}-x_m$. Split it along the unit normal $\hat\xi_m$ to the crests of layer $m$ and along the crests:

$$
\delta_\perp=\langle\hat\xi_m,\delta\rangle,\qquad \delta_\parallel=\langle\hat\xi_m^\perp,\delta\rangle,\qquad \Phi=\langle\xi_m,\delta\rangle=|\xi_m|\,\delta_\perp .
$$

These are [[EulerBlowup.Ring.Tower.TowerData.sepPerp]], [[EulerBlowup.Ring.Tower.TowerData.sepPar]] and [[EulerBlowup.Ring.Tower.TowerData.phaseOff]]. The phase offset $\Phi$ is the one to watch. It is the difference between the phase of wave $m$ at the two nodes, and a phase error of order 1 would ruin the jets that layer $m+1$ reads from its background.

The {{c15.drift}} has a cancellation built into it. Node $m$ moves with the velocity $U$ of the steering and the layers older than $m$, and node $m+1$ moves with $U+u$, where $u$ is the velocity of layer $m$. The wave vector of layer $m$ is transported by the background, $\xi'=-(DU)^{\mathsf T}\xi$. Write the gradient of $u$ at node $m$ as the shear $\Omega\,\hat\xi^\perp\langle\hat\xi,\cdot\rangle$ plus an error $e$. Then a short computation gives

$$
\frac{d}{dt}\langle\xi,\delta\rangle=\langle\xi,u(x_m)\rangle+\langle\xi,e\,\delta\rangle+\langle\xi,\;R_U+R_u\rangle ,
$$

where $R_U$ and $R_u$ are the second-order Taylor remainders of $U$ and $u$ between the two nodes. Two large terms have vanished. The background gradient $DU\,\delta$ cancels exactly against the transport of $\xi$, and the shear of layer $m$ points along the crests, so its pairing with $\xi$ is zero. What remains is the velocity of layer $m$ across its crests at its own node, which LnodeGrow bounds by $\sigma N^{-2+\beta}P$, the small error $e$, and remainders quadratic in $\delta$. The separation lemma below takes the resulting bound on $\Phi'$ as the hypothesis `normal_eq`, and [[EulerBlowup.Ring.Tower.pairing_integrated]] integrates a bound of this kind over the stage, $|\Phi(t)|\le|\Phi(a)|+\int_a^b g$ whenever $|\Phi'|\le g$.

Figure 15.2 runs the two nodes in a linear background, where every leftover term pairs to zero with $\xi$. The separation stretches along the crests, and $\Phi$ does not move.

![An animation in the frame of one node. Pale stripes of an older wave turn and crowd together. A blue node sits at the centre on a blue line along the stripes, and a green node slides away from it along the stripes, always on a green line parallel to the blue one. Right: two curves growing in opposite directions with a flat line between them, and below, the separation along the stripes growing while the separation across them shrinks in step with the stripe spacing.](assets/ch15-phase-offset.gif "A model run of the node equations in the frame of node m, in a linear background made of a shear of rate 0.5 and a rotation of rate −0.1, with layer m moving node m + 1 along its crests at shear strength 0.6. The background turns the crests by 61.5° and crowds them from spacing 1.571 to 0.291. The two large terms of the phase equation grow to ±5.464 and cancel (top right), so Φ stays at 2π/10 = 0.628 and δ⊥ stays a tenth of the crest spacing, while δ∥ grows by a factor of 8.74. In the tower the leftover terms are small rather than zero, and the separation lemma bounds what they add.")

The separation lemma turns this into bounds on a whole stage. Its hypotheses [[EulerBlowup.Ring.Tower.DriftHyps]] package the facts above as bounds on scalar functions of time: the stage lasts at most 2, the stretched frequency satisfies $2^{-1/2}N\le N'\le6.5N/\psi_0$, the node velocities obey the LnodeGrow bounds, the errors are integrable with small integrals, and the separation starts with $|\delta_\perp|+|\delta_\parallel|\le N^{-2+2\beta}P$ and $|\Phi|\le N^{-1+\beta}P$. Under a largeness condition on $N$ it bounds the separation for the whole stage.

```lean
-- from EulerBlowup.TowerData.Drift
theorem node_separation_le : ∃ c k : ℝ, 0 < c ∧ 0 < k ∧
    ∀ (N β P σ ψ0 ψ1 C a b : ℝ) (δperp δpar Φ Np vn vt erow erowfine eold Λ αp spar Epar : ℝ → ℝ),
      DriftHyps N β P σ ψ0 ψ1 C a b δperp δpar Φ Np vn vt erow erowfine eold Λ αp spar Epar →
      c * P ^ k ≤ N ^ (β / 4) →
      (∀ t ∈ Icc a b, Np t * |δperp t| ≤ c * P ^ k * N ^ (-1 + 3 / 2 * β)) ∧
        (∀ t ∈ Icc a b, |δpar t| ≤ c * P ^ k * N ^ (-2 + 2 * β)) ∧
        (∀ t ∈ Icc a b, |δperp t| + |δpar t| ≤ c * P ^ k * N ^ (-2 + 2 * β)) := by
```

The proof of [[EulerBlowup.Ring.Tower.node_separation_le]] names the constants $c=230000$ and $k=5$. The first conclusion is the phase bound: $|\Phi|=N'|\delta_\perp|\le cP^5N^{-1+3\beta/2}$. The phase offset grows from $N^{-1+\beta}$ at the start to at most a constant times $N^{-1+3\beta/2}$, still a vanishing fraction of a radian. The along-crest separation has no such cancellation. Its equation carries a source whose integral is of size $\sigma N^{-2+3\beta/2}P$ and a term that feeds on $\delta_\perp$, and it stays below $cP^5N^{-2+2\beta}$.

The bootstrap behind it is short enough to follow with numbers. Suppose that up to some time $t$ the separation stays below the bar $|\delta_\perp|+|\delta_\parallel|\le N^{-2+9\beta/4}$. With that bar in hand the remainders are small, and the phase equation gives $N'|\delta_\perp|\le281P^4N^{-1+3\beta/2}$, hence $|\delta_\perp|\le562P^4N^{-2+3\beta/2}$. Feeding this into the along-crest equation gives $|\delta_\parallel|\le112990P^5N^{-2+2\beta}$. The sum is at most $113552P^5N^{-2+2\beta}$, and the largeness condition $230000P^5\le N^{\beta/4}$ makes $230000P^5N^{-2+2\beta}$ at most the bar, so the sum stays below half the bar. The separation starts inside the bar and can never reach it, so the bounds hold on the whole stage.

Where the tower applies the lemma, in the node rows of the ring stage, it asks for twice the constant, $2cP^k\le N^{\beta/4}$, and it starts the separation at half the bar. At $P=1$ and $\beta=1/80$ the lemma's condition reads $\log_{10}N\ge320\log_{10}230000\approx1715.75$, and the tower's reads $\log_{10}N\ge1812.08$. For comparison, the base conditions of the tower force $\log_{10}N_1\ge1.39\times10^6$ at $r_0=4$.

![Left: schematic of two nodes with the wave crests of the older layer, the separation split into a short part across the crests and a longer part along them. Right: exponents of the separation bounds against log10 N, with the bar of the bootstrap above them and the thresholds 1715.75 and 1812.08 marked.](assets/ch15-node-drift.png "Left: consecutive nodes and the split of their separation across and along the crests of the older layer, drawn with the crests hugely enlarged. Right: the bounds of the separation lemma with c = 230000 at P = 1 and β = 1/80, each plotted as its exponent of N, against the bootstrap bar and the starting bound. The shaded region is where the lemma's largeness condition fails.")

## Theorem H on the ring

::: plain
The planar tower is built one stage at a time by a single step theorem. Given a tower up to stage k with its bounds, it produces stage k + 1 with the same bounds. The ring has the same step, with the node bounds added to what it assumes and to what it returns. A few constants move slightly, and every moved constant still fits inside a planar schedule.
:::

The planar step is `BoussinesqBlowup.Tower.theoremH` (`BoussinesqBlowup/Original/StageStep/TheoremH/Statement.lean`), described in [Climbing the staircase](#/chapter/climbing-the-staircase). It belongs to the original planar proof of the Boussinesq theorem, which is kept as the library `BoussinesqBlowupOriginal` ([The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass)). The ring step is the proposition [[EulerBlowup.Ring.Tower.HStepRing]], and [[EulerBlowup.Ring.Tower.hStep_of_theoremH_ring]] proves it. Its hypotheses are those of the planar step with the ring pieces added: a tower state through stage $k$, the base conditions, the rule for the next exponent $\beta_{k+1}$ (either $\beta_k$ or $\beta_k/2$, never below $2^{-(k-1)}/80$), the frequency thresholds, the ring jet bounds, and the node bounds at parking,

$$
\|x_m-x_c\|\le N_m^{-2+2\beta}P,\qquad|\langle\xi_m,x_m-x_c\rangle|\le N_m^{-1+\beta}P ,
$$

together with the speed bound on the centre and the bound on the distance it has travelled. It concludes with a tower that agrees with the old one through stage $k$, has the next exponent, and satisfies the stage facts [[EulerBlowup.Ring.Tower.StageFactsRing]] for stage $k+1$, node bounds included.

Inside, a stage is advanced by a continuity argument with the planar steering scheme [[BoussinesqBlowup.Tower.flatScheme]] unchanged. [[EulerBlowup.Ring.Tower.stageSystemR_window]] extends a partial run in small steps up to the start of the manoeuvre, which comes no later than $t_k+1.09/\sigma_{k-1}$, provided a closing step supplies the stage records at every time inside the horizon

$$
t\le t_k+\frac{1.09}{\sigma_{k-1}}+\frac{3.75}{\psi_{k+1}\,(\kappa_ce^{-10^{-6}}A_k)^{1/6}} .
$$

The planar stage proves the same bound with 3.7 in place of 3.75. The planar length schedule [[BoussinesqBlowup.Tower.TowerData.varsigma]] allows 3.8, so the ring's slightly longer horizon fits inside it. The closing step [[EulerBlowup.Ring.Tower.hCH_of_chain_at]] is where the ring content sits. Its records include the LnodeGrow bounds for the new layer, the buoyancy bound of [[EulerBlowup.Ring.Tower.kappaC_close_at]], and the slot bounds of the dressing that the tower specification keeps as [[EulerBlowup.Ring.Tower.TowerSpecRing.slotbox]]: the three multiplicative slots are at most $0.0015$, the linear slot is at most $3.2\times10^{-4}$ ([[BoussinesqBlowup.Tower.TowerData.realLam]]), and the additive slot is at most $10^{-10}$.

## Only dressed certificates

::: plain
The planar proof certifies two kinds of windows for its reduced equation: windows for the exact equation, used by its first stage, and windows for every dressed equation in a box, used by its later stages. On the ring even the first stage is dressed, because the ring corrections never vanish. So the ring tower asks only for the dressed windows, and its final theorem is checked against the dressed certificates alone.
:::

The difference is visible in one field of the two tower specifications. The planar [[BoussinesqBlowup.Tower.TowerSpec]] asks each stage for a dressing and a dressed solution, and asks the base stage for the trivial dressing, the exact reduced equation.

```lean
-- from BoussinesqBlowup.Tower.TheoremK.Prefixes
  dress : ∀ k, ∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 0 → d = ReducedSystem.Dressing.trivial) ∧ (k = 1 → d.InRealizedBigBox) ∧
    (2 ≤ k → d.InRealizedSmallBox) ∧
    ReducedSystem.SolvesDressedRs (T.psi0 (k + 1)) d (fun s ↦ T.tauTilt k (T.ofSlow k s) / T.psi0 (k + 1)) (T.zOf k) 0
      (T.slow k (T.t (k + 1)))
```

The ring specification [[EulerBlowup.Ring.Tower.TowerSpecRing]] has the same field, except at $k=0$.

```lean
-- from EulerBlowup.TowerData.Specification
  dress : ∀ k, ∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 0 → ∃ εR ηR : ℝ, 0 ≤ εR ∧ εR ≤ 0.0008 ∧ 0 ≤ ηR ∧ ηR ≤ 0.0002 ∧ d.InAdditiveBox εR ηR) ∧
    (k = 1 → d.InRealizedBigBox) ∧ (2 ≤ k → d.InRealizedSmallBox) ∧
    ReducedSystem.SolvesDressedRs (T.pl.psi0 (k + 1)) d (fun s ↦ T.pl.tauTilt k (T.pl.ofSlow k s) / T.pl.psi0 (k + 1)) (T.pl.zOf k) 0
      (T.pl.slow k (T.pl.t (k + 1)))
```

Stages 1 and up use the same boxes as the plane. The base stage uses an additive box instead of the trivial dressing:

```lean
-- from BoussinesqBlowup.ReducedSystem.Dressed.Manoeuvre.Basic
structure InAdditiveBox (εbar ηbar : ℝ) (d : Dressing) : Prop where
  eps1 : ∀ s, |d.ε₁ s| ≤ εbar
  eps2 : ∀ s, |d.ε₂ s| ≤ εbar
  eps3 : ∀ s, |d.ε₃ s| ≤ εbar
  lam : ∀ s, d.Λ s = 0
  eta : ∀ s, |d.ηadd s| ≤ ηbar
```

[[BoussinesqBlowup.ReducedSystem.Dressing.InAdditiveBox]] bounds the three multiplicative slots and the additive slot and sets the linear slot to zero, which is the shape the conjugation of [Swirl plays temperature](#/chapter/swirl-plays-temperature) produces. The ring base box, $\varepsilon\le0.0008$ and $\eta\le0.0002$, is exactly the box of the planar dressed small family [[BoussinesqBlowup.FlatWindowsDressedSmall]], whose windows are certified for every $C^1$ dressing in it.

The base stage is shown to land in that box by [[EulerBlowup.Ring.Tower.base_reduced_ring]]. It produces a dressing in `InAdditiveBox εR ηR` and a dressed solution with the planar starting point, as soon as the budgets

$$
4(\bar\mu\,t_1+\bar\kappa)+4\varepsilon_L+4\kappa_\delta\le\varepsilon_R\le1,\qquad
24\,\bar\mu\,t_1+\frac{8B_\xi(1+2B_\xi)\,\varepsilon_D}{\sqrt{\kappa A_0}}\le\eta_R
$$

hold. Each symbol is one ring effect. $\bar\mu$ bounds the stretching rate and $t_1$ is the length of the base stage. $\bar\kappa$ bounds the relative error $|\kappa_C/\kappa-1|$ of the buoyancy at the node. $\varepsilon_L$ measures how far the first layer's normalised wave vector, turned by a right angle, is from the base's, and $\kappa_\delta$ how far the swirl gradient at the node is from its planar value $\Theta_0N_0$ along the base direction. $\varepsilon_D$ bounds the error of the velocity gradient at the node against the steering rotation plus the base shear, and $B_\xi$ bounds the first normalised wave vector. Then [[EulerBlowup.Ring.Tower.base_sv_window_ring]] reads the crossing off the certified windows: $s_v\in[1.8994,1.9084]$ and the dressed coast rate [[BoussinesqBlowup.ReducedSystem.dressedCoastSigma]] lies in $[1.3965,1.4112]$. The planar base stage of the original Boussinesq proof, with no dressing, uses the undressed window $s_v\in[1.90026,1.90748]$ of `BoussinesqBlowup.FlatWindowsUndressed` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`). The dressed window contains the undressed one, since it covers every dressing in the box.

The landing windows the ring tower needs are bundled as one proposition.

```lean
-- from BoussinesqBlowup.ReducedSystem.LandingWindows.Basic
structure FlatWindowsUndressedZ : Prop where
  Z_mem : flatZ ∈ Icc (0.0070298584058 : ℝ) 0.0070298584238

structure LandingWindowsW : Prop where
  undressed : FlatWindowsUndressedZ
  dressedBig : FlatWindowsDressedBig
  realizedBig : FlatCrossingRealizedBig
  dressedSmall : FlatWindowsDressedSmall
```

The only undressed ingredient of [[BoussinesqBlowup.LandingWindowsW]] is the value of the constant $Z$ in the smooth step, which [[BoussinesqBlowup.landingWindowsW_of_dressed]] fills with the theorem [[BoussinesqBlowup.Lit.flatZ_mem]]. The other three are the dressed families of [Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel), in the form that the default library keeps: over the first cell $\psi_0c_0\le\tfrac1{800}$ of the box, with the crossing clause alone for the realized Big box. One theorem assembles them from the certificates.

```lean
-- from BoussinesqBlowup.Num.Final
theorem landingWindowsW_of_dcerts (tab : List HCell) (hs : TableSound tab)
    (lD : List DSubBoxCert) (hlD : ∀ S ∈ lD, S.Valid tab) (hcovD : dCellsCover lD = true) :
    LandingWindowsW := by
  obtain ⟨hB, hSm, hR⟩ := dressedGroups_of_certs tab hs lD hlD hcovD
  exact landingWindowsW_of_dressed hB hR hSm
```

The original planar proof assembles more. Its `BoussinesqBlowup.Num.landingWindowsODE_of_certs` (`BoussinesqBlowup/Original/Num/Final.lean`) needs the undressed sub-box certificates `lU` as well as the dressed ones `lD`, and its dressed cells cover all eight cells of the axis. The ring's [[BoussinesqBlowup.Num.landingWindowsW_of_dcerts]] needs only `lD`, and [[BoussinesqBlowup.Num.Cert.dSubBoxes]] holds the dressed cell of SB0 alone. That is enough because every ring stage starts in the first cell: a base stage has $c_0=0$, and every later stage has $\psi_0\le\tfrac1{800}$.

```lean
-- from EulerBlowup.Num.Cert.FinalPrime
theorem landingWindowsW_cert : LandingWindowsW :=
  landingWindowsW_of_dcerts hTab hTab_sound dSubBoxes dSubBoxes_ok dSubBoxes_cover

theorem theorem01prime : EulerBlowup.Ring.Theorem01primeStatement' :=
  EulerBlowup.Ring3D.theorem01prime landingWindowsW_cert
```

The undressed list `BoussinesqBlowup.Num.Cert.subBoxes` (`BoussinesqBlowup/Original/Num/Cert/All.lean`) never enters [[EulerBlowup.Num.Cert.landingWindowsW_cert]] or [[EulerBlowup.Num.Cert.theorem01prime]]. By contrast the planar `BoussinesqBlowup.theorem01'` (`BoussinesqBlowup/Original/Outline.lean`) takes the undressed windows as a separate hypothesis. The Euler files do not even import the undressed certificates. The exact-equation windows, a whole family of the planar certificates, are not needed for Euler, and the default library does not contain them.

## Building the tower

::: plain
The tower is built in two moves. A base theorem produces the first stage with explicit numbers, and the step theorem is iterated to produce the rest. The pieces are glued into one tower that meets the full ring specification.
:::

[[EulerBlowup.Ring.Tower.base_exists_ring]] takes the ring geometry, the planar profiles, a velocity law $K$ with the facts of the previous chapter, the corrector bump, the steering cutoff, base parameters with buoyancy $\kappa\le10^5$, the landing windows and two-dimensional potential theory. For any target $L$ it produces a first stage whose record satisfies [[EulerBlowup.Ring.Tower.BaseFactsRing]], with

- exponent $\beta_1=1/80$, and $\Lambda_1$ the logarithm of the growth at slow time $8/5$, with the factor 31 of the previous sections
- frequency $N_1$ with $\ln N_1\ge L$ and $139\sqrt{\kappa A_0}\le N_1$, where $1\le A_0$
- parameter $\rho_1\ge2.8\times10^{23}$ with $\kappa A_0\le1.04\,\rho_1^{0.55}$, and $N_0\le(\ln N_1)^5$.

At the design buoyancy $\kappa=10^5$ the frequency bound gives $N_1\ge139\sqrt{10^5}\approx43{,}956$. The freedom in $L$ is used by the specification's base conditions, which ask that $N_0$, $A_0$, $\sqrt{\kappa A_0}$, $r_0$, $1/r_0$ and the background swirl $\bar\Gamma_0$ at the centre all be at most $\ln N_1$. The design takes $\bar\Gamma_0=10^5r_0^3/2$, which is $3.2\times10^6$ at $r_0=4$, so the first frequency satisfies $\ln N_1\ge3.2\times10^6$.

[[EulerBlowup.Ring.Tower.towerExists_ring]] takes the step and such a first stage and returns a tower satisfying [[EulerBlowup.Ring.Tower.TowerSpecRing]] with the same base. The specification collects everything later chapters read. Among its fields:

- each stage parks with the planar selection $D_{\rm sel}\in[1.47,1.60]$
- the growth exponent of each new stage is at least $0.634\,\rho_k^{1/2}$
- each stage length is within the planar schedule
- the ring jet bounds hold for every layer from its landing until the blowup time
- every layer satisfies LnodeGrow from its insertion to its landing
- the centre's speed and distance travelled are bounded
- the dressings lie in their boxes, and the base conditions hold.

## The design output

::: plain
The tower is turned into fields on the half-plane with the properties the three-dimensional lift needs: swirl and vorticity that are smooth and supported in the core, a vorticity whose total integral is zero, a smooth force, and readouts of the swirl gradient that climb the staircase. That list is the design output, and it is proved for every ring radius from 4 upward.
:::

The {{c15.designoutput}} is the structure [[EulerBlowup.Ring3D.RingDesignOutput]]. For a ring radius $r_0$ and a velocity law $K$ it holds a blowup time $T$, a support radius $R_0\le r_0/4+r_0/10^7$, a [[BoussinesqBlowup.Staircase]] of stage times and heights $A$, and fields $\Gamma$ and $\omega$ on the half-plane with these properties:

- smooth on $[0,T)$ and supported in the disc of radius $R_0$
- total vorticity zero at every time, $\int\omega(t,x)\,dx=0$
- no vorticity at the start and some nonzero swirl, so the initial flow is pure swirl
- smooth force residuals for both scalar laws, in the sense of [[EulerBlowup.SmoothForce]]
- bounded swirl changes and bounded velocity
- swirl gradient at least $A/2$ somewhere in the core at every time
- vorticity readout $A/(2r_0)$, taken as the larger of $|\nabla\Gamma|/r$ at two moving points
- the BKM integral: for every $M$, a time $T'<T$ and a function between 0 and $A/(2r_0)$ whose integral up to $T'$ is at least $M$.

[[EulerBlowup.Ring.SolutionConstruction.ringDesignOutput_of_tower]] fills this record from a ring tower. The fields are the designed fields of the first section. The moment condition is [[EulerBlowup.Ring.SolutionConstruction.om_moment_zero]], which proves that the steering vorticity and every layer vorticity integrate to zero, so their sum does too, and [[EulerBlowup.Ring.SolutionConstruction.Fom_moment_zero]] draws the same conclusion for the vorticity residual. [Into three dimensions](#/chapter/into-three-dimensions) shows why this single integral is what makes a force exist.

The readouts come from [[EulerBlowup.Ring.SolutionConstruction.readout_merid_final]]. At a time $\tau$ in stage $k$, the height $A_k$ of the staircase satisfies

$$
\frac{A_k}{2r_0}\le\max\left(\frac{|\nabla\Gamma(x_{k+1})|}{r(x_{k+1})},\ \frac{|\nabla\Gamma(x_{k+1}+x_{1/2})|}{r(x_{k+1}+x_{1/2})}\right),
\qquad x_{1/2}=\frac{\pi}{|\xi_{k+1}|^2}\,\xi_{k+1} ,
$$

where $x_{k+1}$ is the node of the layer being built. The shift [[EulerBlowup.Ring.SolutionConstruction.xHalf]] is half a wavelength of that layer, across its crests: $\langle\xi_{k+1},x_{1/2}\rangle=\pi$, so the wave of layer $k+1$ has the opposite sign at the shifted point. Two points are needed because at a single point the gradient of the new layer could cancel the gradient of the flow beneath it. At the other point that gradient flips, and of $a+b$ and $a-b$ one is at least as long as both $a$ and $b$ ([[EulerBlowup.Ring.SolutionConstruction.readout_two_points_ring_par_aux]]). So [[EulerBlowup.Ring.SolutionConstruction.readout_two_points_ring]] finds, at one of the two points, a swirl gradient of at least $0.98$ times the gradient the stage delivers, and that delivered gradient is at least $e^{-10^{-6}}A_k$. At the node the distance to the axis is at most $3r_0/2$, and $0.98\,e^{-10^{-6}}\ge3/4$ closes the bound. At the shifted point the source bounds $0.98$ times the delivered gradient by $r_c/r$ times the gradient there, where $r_c\le r_0(1+10^{-7})$ is the distance of the centre to the axis, and $1/2\le0.98\,(1-10^{-6})/(1+10^{-7})$ closes it.

[[EulerBlowup.Ring.SolutionConstruction.bkm_ring]] gives the divergent integral. Each stage lasts at least $0.7/\sigma_{k-1}$, and the ratio of the next height to the current rate, $A_{n+1}/\sigma_n$, tends to infinity. So the integral of $A/(2r_0)$ over the stages grows without bound, as in [Reading off the blowup](#/chapter/reading-off-the-blowup).

Finally [[EulerBlowup.Ring.SolutionConstruction.ringDesignExists]] proves [[EulerBlowup.Ring3D.RingDesignExists]]: for every $r_0\ge4$ and every $K$ with the velocity law facts, a design output exists. It fixes the geometry with ring radius $r_0$, axial position 0 and core radius $R_0=1$, takes the planar profiles, a corrector bump and a steering cutoff, fills two-dimensional potential theory with [[BoussinesqBlowup.Lit.potential_theory_R2]], and chooses $\bar\Gamma_0=10^5r_0^3/2$, so that the buoyancy $2\bar\Gamma_0/r_0^3$ is $10^5$ for every radius. Its one hypothesis is `LandingWindowsW`, the dressed windows.

## What the ring reuses

::: plain
Almost every ring file has a planar twin, and the ring files import the planar ones heavily. The new mathematics sits in a few places: the velocity recipe with its curvature term, the moving centre and its drifting nodes, the base stage in an additive box, and the lift to three dimensions.
:::

![Left: bar chart of Lean files per step, planar and ring side by side, with the ring steps that have no planar twin alone. Right: a heat map of how many imports each ring step takes from each planar module group, with the heaviest entries planar Analysis and planar Layer into ring Layer.](assets/ch15-reuse.png "Left: Lean files that the default library keeps in each planar step, and Lean files in its ring twin and in the ring steps Geometry, Steering and Ring3D, which have no planar twin. Right: imports of planar modules by the files of each ring step, grouped by planar module.")

The ring steps of `EulerBlowup` mirror the planar steps and carry their names, `Layer`, `TowerData`, `TowerEstimates`, `Evolution`, `StageStep`, `Tower` and `SolutionConstruction`, and Figure 15.4 shows how much they lean on their twins. The ring steps `Geometry` and `Steering` and the lift `Ring3D` have no planar twin, and the planar steps `ReducedSystem` and `Uniqueness` have no ring step. The ring `Layer` takes most of its planar imports from the planar `Layer` and from the planar analysis in `Analysis`.

Follow one stage of the ring tower. Layer $k+1$ is read against its node background. Its velocity comes from the planar recipe with the curvature term, and its jets are the planar jets with the shear scaled by $r/r_{\rm birth}=e^{\int\mu}$. Its two amplitudes obey the planar rule plus the stretching $\mu$, with the buoyancy coefficient scaled by $\kappa_C/\kappa_c$, while the pumping and the shear feed its Duhamel pieces. The conjugation by $e^{-\int\mu}$ turns that rule into the planar one with both coefficients slightly off, and the reduced equation into the planar dressed field, with the conjugation factors and the relative buoyancy in the multiplicative slots. The drift of one node from the next shifts the phase the next layer reads by at most a constant times $P^5N^{-1+3\beta/2}$ radians. The PDE errors add their share to the same slots, and the total lands in the planar boxes. From there the stage is a planar stage: the same certified window gives its crossing, the same flat control parks it, and the same step builds the next one. Every ring effect is one more contribution to the dressing of the one planar ODE, and the only certificates the Euler theorem uses are the ones for dressed runs.
