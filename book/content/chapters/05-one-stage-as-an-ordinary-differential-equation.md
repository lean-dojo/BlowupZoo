---
number: 5
slug: one-stage-as-an-ordinary-differential-equation
title: One stage as an ordinary differential equation
summary: The four numbers C, Φ, Θ and V that describe the new layer during one stage, the equations they satisfy and the control that steers them through a ramp, a coast, an over-tilt hump and a hold. The landing root, the Riccati variable and the Prüfer angle, the windows W1 to W11 that record what the next stage needs, and the dressing through which the errors of the partial differential equation enter.
phases: [reduced-ode]
---

::: plain
During one stage the new layer of temperature stripes is described by four numbers: how far its stripes have been turned, how much the old layer's swirl has grown, how strong the new temperature wave is and how strong its own swirl is. They obey four ordinary differential equations steered by one control, the lean of the old layer. The control runs through four phases, and the stage ends when the new swirl is exactly zero and the new layer can be parked. Nobody can solve these equations by hand, so what the next stage needs from them is written down as a list of numerical windows.
:::

[How buoyancy grows a gradient](#/chapter/how-buoyancy-grows-a-gradient) showed the mechanism on one plane wave. A temperature gradient that is not vertical makes a torque, the torque makes vorticity, and the vorticity turns and stretches the wave. In the construction of Alpöge and Buckmaster [@fluid_lean] each stage plays this out once. A new and much finer layer is born on the parked layer of the previous stage, the old layer is leaned a little by the stirrer, and the new layer grows until it can be parked in turn. The fields of the new layer are explicit oscillatory functions. Their amplitudes and their phase obey, up to errors that vanish as the layers get finer, an ordinary differential equation in four unknowns. [The tower as one system](#/chapter/the-tower-as-one-system) derives that reduction from the tower. Here the equation is taken as given and followed through one stage, from the moment the new layer starts to feel the lean to the moment it is parked.

The equation has no closed-form solution. What the rest of the proof needs from it is a short list of facts: when the stage crosses a threshold, when it lands, where the state is when it lands and how large a few derivatives are along the way. These facts are the windows. They are stated for every starting point in a box of parameters and every small perturbation in a box of perturbations, and [Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel) proves them by interval arithmetic.

The stage equation and its windows belong to the original planar proof of the Boussinesq theorem, kept as the library `BoussinesqBlowupOriginal` in `BoussinesqBlowup/Original/`. The default proof of that theorem, from the affine core, does not use them ([The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass)). The default library keeps what the forced Euler proof reads for its ring stages: the reduced objects, the dressed runs and the dressed windows, stated over the first cell of the box and without five clauses that this proof does not read. The undressed windows and several lemmas about the planar stage, the reduced field `rsField` among them, are in the original library only. A declaration of the original library is named below with its file, and a linked declaration is in the default library.

## The reduced state

::: plain
The four numbers are C, Φ, Θ and V. C measures how far the new layer's stripes have been turned relative to the old layer. Φ measures how much the old layer's swirl has grown since the stage began, and that growth is what turns the stripes. Θ is the size of the new temperature wave and V the size of its swirl, and each one feeds the other.
:::

Stage $k+1$ builds layer $k+1$ on top of layer $k$. Write $\xi_k$ for the wave vector of layer $k$, $\hat\xi_k$ for its direction, $\Theta_k$ and $\Omega_k$ for its temperature and vorticity amplitudes, and $A_k=|\Theta_k|\,\|\xi_k\|$ for the size of its temperature gradient. The stage starts at a time $t_{\rm ms}$, the start of the manoeuvre, and carries a small parameter $\psi_0\in(0,\tfrac1{100}]$. Slow time $s$ is defined by

$$
t=t_{\rm ms}+\frac{s}{\varpi},\qquad \varpi=\psi_0\sqrt{\kappa A_k(t_{\rm ms})},
$$

where $\kappa$ is the buoyancy constant. The {{c05.reduced-state}} at slow time $s$ is the vector [[BoussinesqBlowup.Tower.TowerData.zOf]] of four numbers read off the tower:

- $C=\psi_0\,\langle\xi_{k+1},\hat\xi_k\rangle/\langle\xi_{k+1}^\perp,\hat\xi_k\rangle$, the ratio of the components of the new wave vector along and across the old one, times $\psi_0$ ([[BoussinesqBlowup.Tower.TowerData.childC]]).
- $\Phi=(\Omega_k(t)-\Omega_k(t_{\rm ms}))/\sqrt{\kappa A_k(t_{\rm ms})}$, the growth of the old layer's vorticity since the manoeuvre began, in its natural unit.
- $\Theta$, the growth factor of the new layer's temperature amplitude.
- $V$, the new layer's vorticity amplitude in a matching scale, multiplied by $\psi_0$.

With a control $p(s)$ they satisfy

$$
C'=\Phi,\qquad
\Phi'=\frac{\sin(\psi_0p)}{\psi_0},\qquad
\Theta'=\frac{V}{\psi_0^2+C^2},\qquad
V'=\tau\,\Theta,\qquad
\tau=\cos(\psi_0p)-\frac{C\sin(\psi_0p)}{\psi_0}. \tag{5.1}
$$

Each equation is one physical fact. The old layer's vorticity shears the new wave vector. A shear leaves the component across the old wave vector alone and grows the component along it, so the ratio $C$ grows at the rate $\Phi$. The old layer's vorticity is itself fed by buoyancy at the rate $\kappa A_k\sin(\text{tilt})$, where $\psi_0p$ is the old layer's tilt from the vertical, and in slow time this is the second equation. The {{c05.control}} $p$ runs from $0$ to about $1$, so $\psi_0$ is the size of the lean. The third equation is the Biot-Savart law of a plane wave. A vorticity wave with wave vector $\xi$ has a stream function of amplitude $\Omega/|\xi|^2$, and since the across component is fixed, $|\xi_{k+1}|^2$ is proportional to $\psi_0^2+C^2$. The last equation is the {{c05.torque}}: temperature makes vorticity in proportion to the horizontal part of its gradient.

In Lean the state is a vector of four reals with accessors `C`, `Φ`, `Θ` and `V`, and the field is `BoussinesqBlowup.rsField` (`BoussinesqBlowup/Original/Reduced.lean`). The block below is (5.1) as the source writes it, with the Biot-Savart factor called `feedDen`, together with the starting state.

```lean
-- from BoussinesqBlowup.Original.Reduced
@[expose]
def torque (ψ₀ p C : ℝ) : ℝ := cos (ψ₀ * p) - C * sin (ψ₀ * p) / ψ₀

@[expose]
def overTilt (ψ₀ p C : ℝ) : ℝ := C * tan (ψ₀ * p) / ψ₀

@[expose]
def feedDen (ψ₀ C : ℝ) : ℝ := ψ₀ ^ 2 + C ^ 2

@[expose]
def rsField (ψ₀ p : ℝ) (x : St) : St :=
  ![x.Φ, sin (ψ₀ * p) / ψ₀, x.V / feedDen ψ₀ x.C, torque ψ₀ p x.C * x.Θ]

@[expose]
def rsInit (ψ₀ c₀ Θ₀ W₀ : ℝ) : St := ![ψ₀ * c₀, 0, Θ₀, ψ₀ * W₀]
```

A run of the stage starts from `rsInit ψ₀ c₀ Θ₀ (w * Θ₀)`, that is

$$
(C,\Phi,\Theta,V)(0)=(\psi_0c_0,\;0,\;\Theta_0,\;\psi_0w\,\Theta_0). \tag{5.2}
$$

The numbers $\psi_0$, $c_0$ and $w$ come from the previous stage. The box `BoussinesqBlowup.InBox` of the original proof (`BoussinesqBlowup/Original/Reduced.lean`) asks for $0<\psi_0\le\tfrac1{100}$, $c_0\in[0,1]$ and $w\in[0,\tfrac32]$, and [[BoussinesqBlowup.IsBoxPoint]] adds $\Theta_0>0$. Every window below holds at every such {{c05.box-point}}.

```lean
-- from BoussinesqBlowup.Original.Reduced
structure InBox (ψ₀ c₀ w : ℝ) : Prop where
  ψ₀_pos : 0 < ψ₀
  ψ₀_le : ψ₀ ≤ 1 / 100
  c₀_mem : c₀ ∈ Icc (0 : ℝ) 1
  w_mem : w ∈ Icc (0 : ℝ) (3 / 2)
```

The box [[BoussinesqBlowup.InBox]] of the default library has a fifth clause, $\psi_0c_0\le\tfrac1{800}$. It is the first of the eight cells into which the certificates cut the axis of $C_0=\psi_0c_0$, and the only one that the stages of the forced Euler proof visit: a base stage has $c_0=0$, and every later stage has $\psi_0\le\tfrac1{800}$, which gives the clause by [[BoussinesqBlowup.InBox.cell_of_le]].

The torque has a cleaner form. Factor out $\cos(\psi_0p)$ and name the rest:

$$
\tau=\cos(\psi_0p)\,\bigl(1-\beta\bigr),\qquad \beta=\frac{C\tan(\psi_0p)}{\psi_0}. \tag{5.3}
$$

The number $\beta$ is the {{c05.over-tilt}}, [[BoussinesqBlowup.overTilt]]. For $C>0$ the torque is also $(\sqrt{C^2+\psi_0^2}/\psi_0)\,\sin\bigl(\arctan(\psi_0/C)-\psi_0p\bigr)$. Read geometrically, $\arctan(\psi_0/C)$ is the angle between the two wave vectors and $\psi_0p$ is the tilt of the old one, so their difference is the angle of the new wave vector from the vertical. At $c_0=0$ and $p=0$ the new wave vector is horizontal and the torque is $1$. As $C$ grows the wave vector turns towards the vertical and the torque falls. It is zero exactly when $\beta=1$, where the new wave vector is vertical, and negative beyond.

The whole stage is visible in this picture. While $\beta<1$ the torque is positive, so $V$ and $\Theta$ feed each other and grow. The stage then pushes $\beta$ past $1$, the torque turns negative and drains $V$. When $V$ reaches zero the control holds $\beta$ at exactly $1$, and with no torque and no swirl nothing moves any more. The growth is large. An integration of (5.1) in double precision at $\psi_0=\tfrac1{100}$, $c_0=w=0$ gives $\log\Theta=48.9$ at $s=\tfrac12$, $65.93$ at the crossing and $66.02$ at landing, so the new temperature amplitude grows by a factor near $e^{66}\approx4.6\times10^{28}$. Most of it comes early, while $C$ is still comparable to $\psi_0$ and the Biot-Savart factor $\psi_0^2+C^2$ is tiny. At $\psi_0=0.002$ the same run reaches $\log\Theta=250.0$ at the crossing.

## The control and its phases

::: plain
The control is the lean of the old layer, and one stage uses it in four phases. It ramps up smoothly, holds still while the new stripes turn towards horizontal, then pushes them past horizontal with a smooth hump, and finally holds the stripes exactly horizontal. The hump's length is the one free number, and it is chosen so that the new swirl is exactly zero when the hump ends.
:::

The control of a whole stage is [[BoussinesqBlowup.ReducedSystem.flatRealizedControl]]. It depends on the crossing time $s_v$, the {{c05.hump}} length $D$ and the current value of $C$:

```lean
-- from BoussinesqBlowup.ReducedSystem.Dressed.Manoeuvre.Basic
def flatRealizedControl (ψ₀ σv D sv : ℝ) (Cfun : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ sv then flatControl s
  else if s ≤ sv + D then flatOverTiltControl ψ₀ σv D (s - sv) (Cfun s)
  else holdControl ψ₀ (Cfun s)
```

Before the crossing the control is the smooth step. On $[0,1]$ it ramps from $0$ to $1$, and after that it is $1$, the {{c05.coast}}. At the crossing $s_v$ the over-tilt reaches $1$. During the window $[s_v,s_v+D]$ the control is chosen so that $\beta$ follows a prescribed hump, and after it the control holds $\beta=1$. [Figure 5.1](#/chapter/one-stage-as-an-ordinary-differential-equation/figure-ch05-trajectory) shows the path of $(C,\Phi,r)$, with $r=V/\Theta$, through the four phases.

![A three dimensional plot with axes C, Phi and r. A bundle of curves rises from near the origin: a blue ramp segment low in C, a light blue coast segment where r climbs to about 0.29, an orange over-tilt segment where r turns and falls back to zero, and a green hold segment along the floor r = 0 while C keeps growing. One run is drawn thick and the others faint.](assets/ch05-trajectory.png "The path of (C, Φ, r) through one stage at 27 box points, coloured by phase: ramp, coast, over-tilt window and hold. The thick run starts at ψ₀ = 0.006, c₀ = 0.5, w = 0.75. The marks are the crossing, where the over-tilt reaches 1, and the landing, where r reaches 0. Integrated from the Lean definitions.")

![Animation of the path of (C, Phi, r) through one stage, rotating the view.](assets/ch05-trajectory.gif "Animation of Figure 5.1. The same runs, seen from a turning viewpoint.")

The runs start at different points of the box but hardly differ. $C$ starts at $\psi_0c_0\le\tfrac1{100}$ and $r$ at $\psi_0w\le0.015$, both small, and the bundle is pulled together long before the crossing. The ramp and coast push $C$ to about $1$ and $r$ to about $0.29$. The over-tilt segment bends $r$ back to zero while $C$ grows to about $4$, and the hold keeps $r$ at zero while $C$ keeps growing.

### The ramp and the coast

The smooth step is built from the bump $e^{-1/(y(1-y))}$ on $[0,1]$, the standard example of a smooth function all of whose derivatives vanish at both ends:

```lean
-- from BoussinesqBlowup.Reduced
@[expose]
def flatZ : ℝ := ∫ y in (0 : ℝ)..1, Real.exp (-1 / (y * (1 - y)))

@[expose]
def flatStep (x : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..(min (max x 0) 1), Real.exp (-1 / (y * (1 - y)))) / flatZ

@[expose]
def flatControl (s : ℝ) : ℝ := flatStep s
```

[[BoussinesqBlowup.flatStep]] is $0$ for $x\le0$, $1$ for $x\ge1$ and smooth everywhere, so the lean switches on without a kink in any derivative. The normalising integral is pinned down as $Z\in[0.0070298584058,\,0.0070298584238]$ by [[BoussinesqBlowup.Lit.flatZ_mem]], and [[BoussinesqBlowup.Lit.flatStep_rampCost]] bounds the second derivative by $11.7$. The largest value of $|{\rm flatStep}''|$ is about $11.04$.

For small $\psi_0$ the second equation of (5.1) is nearly $\Phi'=p$. So during the ramp $\Phi$ is the integral of the smooth step, and at $s=1$ it is $\int_0^1{\rm flatStep}=\tfrac12$ by symmetry. The integration gives $\Phi(1)=0.49999$ and $C(1)=0.1346$. During the coast $\Phi'\approx1$, so $\Phi\approx\tfrac12+(s-1)$ and $C$ grows quadratically. At $p=1$ the over-tilt is $C\tan\psi_0/\psi_0$, and it reaches $1$ where $C=\psi_0/\tan\psi_0\approx1-\psi_0^2/3$. Solving $0.1346+\tfrac12(s-1)+\tfrac12(s-1)^2=1$ gives $s\approx1.907$, and the integration puts the crossing at $s_v=1.90742$ for the base point $\psi_0=\tfrac1{100}$, $c_0=w=0$. A pre-crossing run in Lean, [[BoussinesqBlowup.ReducedSystem.DressedPreCrossingRun]], records exactly this: $\beta<1$ on $[0,s_v)$ and $\beta=1$ at $s_v$.

At the crossing one more number is fixed, the coast rate

$$
\sigma=\frac{\Phi(s_v)\tan\psi_0}{\psi_0}, \tag{5.4}
$$

`BoussinesqBlowup.coastSigma` (`BoussinesqBlowup/Original/Reduced.lean`). It is the rate at which the over-tilt would keep growing if the control stayed at $1$, and $\sigma=1.40745$ at the base point.

### The over-tilt window

Inside the window the control is not given as a function of time. It is chosen at each instant so that the over-tilt equals a prescribed $\beta(u)$, with $u=s-s_v$:

```lean
-- from BoussinesqBlowup.ReducedSystem.Dressed.Manoeuvre.Basic
@[expose]
def u0 : ℝ := 1 / 5

@[expose]
def flatHump (σv D u : ℝ) : ℝ := bProfile σv D u * (1 - flatStep ((u - D + u0) / u0))

@[expose]
def flatBeta (ψ₀ σv D u C : ℝ) : ℝ :=
  (C * tan ψ₀ / ψ₀) * (1 - flatStep (u / u0)) + (1 + flatHump σv D u) * flatStep (u / u0)

@[expose]
def flatOverTiltControl (ψ₀ σv D u C : ℝ) : ℝ := arctan (ψ₀ * flatBeta ψ₀ σv D u C / C) / ψ₀
```

Taking the tangent of $\psi_0p$ shows that this control makes $C\tan(\psi_0p)/\psi_0=\beta$ exactly. The target [[BoussinesqBlowup.ReducedSystem.flatBeta]] has two parts, blended by the smooth step over the first fifth of a unit of slow time. The first part, $C\tan\psi_0/\psi_0$, is the over-tilt the coast would produce if it went on. The second is $1$ plus a hump built on [[BoussinesqBlowup.bProfile]], $\sigma u(1-u/D)^2$. That profile starts with slope $\sigma$, the same slope as the coast's over-tilt, and returns to zero at $u=D$. It peaks at $u=D/3$ with height $4\sigma D/27$. The factor $1-{\rm flatStep}((u-D+u_0)/u_0)$ cuts the hump off smoothly over the last fifth, so that $\beta$ and its derivatives join the hold without a kink.

With $\cos(\psi_0p)=C/\sqrt{C^2+\psi_0^2\beta^2}$ and $\sin(\psi_0p)=\psi_0\beta/\sqrt{C^2+\psi_0^2\beta^2}$, equation (5.1) becomes, inside the window,

$$
C'=\Phi,\qquad
\Phi'=\frac{\beta}{\rho},\qquad
\Theta'=\frac{V}{\psi_0^2+C^2},\qquad
V'=\frac{C(1-\beta)}{\rho}\,\Theta,\qquad
\rho=\sqrt{C^2+\psi_0^2\beta^2}. \tag{5.5}
$$

This is [[BoussinesqBlowup.ReducedSystem.flatOverTiltField]], and [[BoussinesqBlowup.ReducedSystem.flat_bridge]] proves that for $C>0$ it is exactly the stage field under the over-tilt control. The arctangent disappears, which is what makes the window field easy to bound with interval arithmetic. While $\beta>1$ the torque $C(1-\beta)/\rho$ is negative and $V$ falls. At the base point the hump reaches $\beta-1=0.31862$, which equals $4\sigma D/27$ at the landing length.

### The hold

After the window the control is the {{c05.hold-control}} [[BoussinesqBlowup.holdControl]], $p=\arctan(\psi_0/C)/\psi_0$. It makes $\tan(\psi_0p)=\psi_0/C$, hence $\beta=1$ and $\tau=0$ exactly, whatever $C$ does. A parked state is one with $\beta=1$ and $V=0$. The block below gives the hold control, followed by the hump profile:

```lean
-- from BoussinesqBlowup.Reduced
@[expose]
def holdControl (ψ₀ C : ℝ) : ℝ := arctan (ψ₀ / C) / ψ₀

@[expose]
def bProfile (σv D u : ℝ) : ℝ := σv * u * (1 - u / D) ^ 2
```

The zero torque is [[BoussinesqBlowup.ReducedSystem.holdTrajectory_exists_torque_aux]], and a hold trajectory, [[BoussinesqBlowup.ReducedSystem.IsHoldTrajectory]], is a solution under this control of the dressed field (5.8) of the last section of this chapter, started at the landing state:

```lean
-- from BoussinesqBlowup.ReducedSystem.Dressed.Manoeuvre.Basic
def IsHoldTrajectory (ψ₀ : ℝ) (d : Dressing) (S : ℝ) (xS : St) (h : ℝ → St) : Prop :=
  h S = xS ∧ ContinuousOn h (Ici S) ∧
    ∀ s ∈ Ioi S, HasDerivAt h (dressedRsField ψ₀ d s (holdControl ψ₀ (h s).C) (h s)) s
```

```lean
-- from BoussinesqBlowup.ReducedSystem.Dressed.Manoeuvre
theorem holdTrajectory_exists_torque_aux {ψ₀ C : ℝ} (hψ : ψ₀ ≠ 0) (hC : C ≠ 0) :
    torque ψ₀ (holdControl ψ₀ C) C = 0 := by
```

[[BoussinesqBlowup.ReducedSystem.holdTrajectory_exists]] shows that such a trajectory exists for all later times, for every dressing within the Big sizes, once $C>0$ and $\Phi\ge1$ at landing.

In the hold $V'=0$. If $V$ is zero when the hold begins it stays zero, and then $\Theta'=0$ too, so the temperature amplitude is frozen. $C$ and $\Phi$ keep moving, with $\Phi'=1/\sqrt{C^2+\psi_0^2}$, and the control drifts slowly down as $C$ grows. At the base point $C$ goes from $4.00$ to $6.40$ in one unit of slow time after landing and the control from $0.250$ to $0.156$, while $V$ stays at zero. The new layer now has a vertical temperature gradient and no vorticity of its own, which is what a flat background is. The next stage builds on it.

[Figure 5.3](#/chapter/one-stage-as-an-ordinary-differential-equation/figure-ch05-controls) draws the control of the base stage, the over-tilt it produces and the torque under it.

![Three stacked panels against slow time with shaded bands for ramp, coast, over-tilt and hold. Top: the control rising smoothly from 0 to 1, flat until 1.907, falling through the window to about 0.25 and drifting lower in the hold. Middle: the over-tilt rising to 1 at the crossing, a hump to 1.319 and back to 1, with the target flatBeta dashed on top of it. Bottom: the torque falling from 1 to 0 at the crossing, negative during the hump and zero afterwards.](assets/ch05-controls.png "The control p, the over-tilt and the torque of the base stage ψ₀ = 1/100, c₀ = w = 0. The crossing is at s = 1.9074, the hump peaks at over-tilt 1 + 0.319 and the landing is at s = 3.4355. From the Lean definitions along the integrated run.")

The top panel shows the control falling through the window. Left at $p=1$, the over-tilt $C\tan\psi_0/\psi_0$ would keep growing with $C$, to about $4$ by the end of the window. The window lowers the lean so that the over-tilt follows a hump of height $0.32$ instead. The middle panel shows the over-tilt following its target exactly, and the bottom panel shows the torque that results: positive and falling before the crossing, negative under the hump, and zero from the landing on.

## The Riccati variable and the Prüfer angle

::: plain
The ratio of swirl to temperature, called r, obeys a single equation that no longer involves the size of the wave. Everything that matters about a stage can be read from C, Φ and r. Inside the window the same information is carried by an angle that can only decrease, and landing is the moment that angle reaches zero.
:::

The pair $(\Theta,V)$ enters (5.1) linearly, so its overall size drops out. The {{c05.riccati}} $r=V/\Theta$ satisfies

$$
r'=\tau-\frac{r^2}{\psi_0^2+C^2},\qquad (\log\Theta)'=\frac{r}{\psi_0^2+C^2}. \tag{5.6}
$$

The first equation is closed in $(C,\Phi,r)$, because $C'$ and $\Phi'$ do not involve $\Theta$ or $V$ and $\tau$ depends only on $C$ and the control. The second recovers $\Theta$ by one integral. This is why the windows do not depend on $\Theta_0$, and why the certificates of the next chapter follow only $C$, $\Phi$ and $r$. At the start $r=\psi_0w$. With the torque near $1$ and the denominator tiny, (5.6) pulls $r$ up quickly: at the base point $r=0.011$ at $s=\tfrac12$, $0.101$ at $s=1$, $0.254$ at $s=1.5$ and $0.29397$ at the crossing.

Before the crossing the equations have a simple order. `BoussinesqBlowup.ReducedSystem.clock_nonneg_monotoneOn` (`BoussinesqBlowup/Original/ReducedSystem/Prufer.lean`) says that $C$ and $\Phi$ are nonnegative and nondecreasing up to the crossing, so either one can serve as a clock. It holds under hypotheses on the control ($0\le\psi_0p<\pi/2$) and on the start ($c_0\ge0$ and $0\le W_0\le\tfrac32\Theta_0$), collected in `BoussinesqBlowup.ReducedSystem.IsRunToCrossing` (`BoussinesqBlowup/Original/ReducedSystem/Prufer.lean`):

```lean
-- from BoussinesqBlowup.Original.ReducedSystem.Prufer
theorem clock_nonneg_monotoneOn {ψ₀ c₀ Θ₀ W₀ sv : ℝ} {p : ℝ → ℝ} {x : ℝ → St}
    (h : IsRunToCrossing ψ₀ c₀ Θ₀ W₀ sv p x) :
    (∀ s ∈ Icc 0 sv, 0 ≤ (x s).Φ) ∧ MonotoneOn (fun s ↦ (x s).Φ) (Icc 0 sv) ∧
      MonotoneOn (fun s ↦ (x s).C) (Icc 0 sv) ∧ ∀ s ∈ Icc 0 sv, 0 ≤ (x s).C := by
```

Inside the window the pair $(x,y)=(\Theta,V)$ solves a linear system $x'=\alpha y$, $y'=-\gamma x$ with $\alpha=1/(\psi_0^2+C^2)$ and $\gamma=C(\beta-1)/\rho$. This is a [[BoussinesqBlowup.ReducedSystem.PruferSystem]], and its {{c05.prufer-angle}} $\vartheta=\arctan(V/\Theta)$ solves

$$
\vartheta'=-\bigl(\gamma\cos^2\vartheta+\alpha\sin^2\vartheta\bigr). \tag{5.7}
$$

[[BoussinesqBlowup.ReducedSystem.prufer_exists]] and `BoussinesqBlowup.ReducedSystem.prufer_unique` (`BoussinesqBlowup/Original/ReducedSystem/Prufer.lean`) give the angle, [[BoussinesqBlowup.ReducedSystem.prufer_polar]] writes $\Theta$ and $V$ as a positive radius times $\cos\vartheta$ and $\sin\vartheta$, and [[BoussinesqBlowup.ReducedSystem.prufer_antitone]] says that $\vartheta$ never increases when $\alpha\ge0$ and $\gamma\ge0$. Under the hump both hold, so the angle falls monotonically from $\arctan r(s_v)\approx0.286$. While $|\vartheta|<\pi/2$ the temperature stays positive, and the sign of $\vartheta$ is the sign of $V$.

The window has one free number, the hump length $D$. Every $D$ gives a different manoeuvre, since $\beta$ itself depends on $D$. Write $g(D)$ for the angle at the end of the window of length $D$, `BoussinesqBlowup.ReducedSystem.FlatShootingValue` (`BoussinesqBlowup/Original/ReducedSystem/Dressed/Manoeuvre/Basic.lean`), and $r(s_v+D)$ for the matching slope, [[BoussinesqBlowup.ReducedSystem.FlatLandingSlope]]. The {{c05.landing-root}} $D_{\rm land}$ is the first positive zero of $g$:

```lean
-- from BoussinesqBlowup.Original.ReducedSystem.Dressed.Manoeuvre.Basic
def IsFlatFirstRoot (ψ₀ σv sv : ℝ) (d : Dressing) (xv : St) (Dstar : ℝ) : Prop :=
  0 < Dstar ∧ FlatShootingValue ψ₀ σv sv d xv Dstar 0 ∧
    ∀ D, 0 < D → D < Dstar → ∀ g, FlatShootingValue ψ₀ σv sv d xv D g → 0 < g
```

A short hump leaves $V>0$ and the temperature still growing when the hump ends. A long one drives $V$ below zero. Between them lies one length at which $V$ is exactly zero at the end of the hump, and the hold then freezes the state. [Figure 5.4](#/chapter/one-stage-as-an-ordinary-differential-equation/figure-ch05-landing-slope) shows both views.

![Left: several curves of r against u = s minus sv, starting at about 0.29 and falling, each levelling off at its own end, one ending exactly at zero for D = 1.5281. Right: the landing slope against the hump length D for 27 box points, positive up to about 1.52 and negative after 1.535, with shaded certified bands and an inset that separates the curves near their roots.](assets/ch05-landing-slope.png "Left: r = V/Θ along the over-tilt window at the base point, for hump lengths D = 1.2, 1.4, 1.5281, 1.65 and 1.75. Right: the landing slope r(sv + D) against D at 27 box points, with the certified bands r > 0 on [0.0005, 1.48] and r < 0 on [1.59, 1.75] of the dressed windows, which include the trivial dressing, and the window W7 = [1.47, 1.60]. The inset spans D from 1.524 to 1.538.")

On the left every curve levels off near its own end, because the hump is cut off there and the torque returns to zero. The one that levels off at zero is the landing. On the right the landing slope falls through zero between $D=1.527$ and $D=1.535$ at every box point, and the inset shows how little the box moves the root. At the base point $D_{\rm land}=1.52808$, and the slope of $r(s_v+D)$ in $D$ there is $-0.356$.

## Landing and the hold

::: plain
After landing the new layer is parked: its stripes are held exactly horizontal and it has no swirl of its own. In the full tower the same thing is achieved by turning the stirrer at exactly the rate that cancels the shear of all the older layers. Between stages the growing layer sits near a steady ratio of swirl to temperature, and a trap keeps it there.
:::

In the tower the new wave vector is turned not only by the layer just below it but by every older layer. The angle $\varphi_j$ of layer $j$ moves at the rate $\dot\psi+\sum_{i<j}\Omega_i\sin^2(\varphi_i-\varphi_j)$, the stirrer's rotation plus the shear of the older layers. Read at $j=N$, it says that the angle of layer $N$ stands still exactly when the stirrer turns at the rate $-\sum_{j<N}\Omega_j\sin^2(\varphi_j-\varphi_N)$.

The tower's steering is built on this cancellation. Its basic law, `BoussinesqBlowup.Evolution.Tower.lawW` (`BoussinesqBlowup/Original/Evolution/StageLaws/Laws/Regularity.lean`), turns the stirrer at exactly the rate that cancels the shear of the older layers on the wave vector of the parent, the layer that landed last. In the hold, `BoussinesqBlowup.Evolution.Tower.lawH` (`BoussinesqBlowup/Original/Evolution/StageLaws/Laws/Regularity.lean`) adds to it the rate at which the hold control changes as $C$ moves:

```lean
-- from BoussinesqBlowup.Original.Evolution.StageLaws.Laws.Regularity
@[expose]
def lawWdir (nOf : E F → R2) : SteeringLaw F := fun _ z J ↦ inner ℝ (nOf z) (sumOlder F J (perp (nOf z)))

@[expose]
def lawW : SteeringLaw F := fun t z J ↦ lawWdir F (parentXi F) t z J / ‖parentXi F z‖ ^ 2
...
@[expose]
def lawH (pd : PhaseData) : SteeringLaw F := fun t z J ↦
  lawW F t z J + pd.psi0 * dHold pd (clampC F pd z) * Cdot F pd.psi0 pd.levFloor z J
```

The first law is the reason a parked layer can stay parked while the stirrer keeps working on the next one. The second is the hold control of the reduced equation carried to the tower, with `Cdot` the rate of $C$ along the tower. It keeps $\beta=1$ and the torque at zero. [The tower as one system](#/chapter/the-tower-as-one-system) derives both.

::: details The growing mode between stages

Equation (5.6) with torque $1$ has a stable equilibrium. If $z'=\Omega_r$, $\Theta'=W/(1+z^2)$ and $W'=\Theta$, which is [[BoussinesqBlowup.Fan.SolvesGapPert]] with $p=1/(1+z^2)$ and $q=1$, then $r=W/\Theta$ satisfies $r'=1-r^2/(1+z^2)$, and $r=\sqrt{1+z^2}$, [[BoussinesqBlowup.Fan.eigenSlope]], is the attracting fixed point when $z$ stands still.

Lean keeps the ratio near this slope by a trap, stated in a perturbed form since in the tower the two feeding factors are only close to $1/(1+z^2)$ and $1$. A [[BoussinesqBlowup.Fan.SolvesGapPert]] has $z'=\omega$, $\Theta'=pW$ and $W'=q\Theta$, and a [[BoussinesqBlowup.Fan.GapWindowPert]] asks that $\omega$ stay in a band $[\Omega_m,\Omega_p]$, that $p(1+z^2)$ stay in $[1-\mu_m,1+\mu_p]$ and $q$ in $[1-\nu_m,1+\nu_p]$, and that $z$ run from $-X$ to $X$. The trap is `BoussinesqBlowup.Fan.pert_trap` (`BoussinesqBlowup/Original/Fan/GapPerturbed.lean`). If the push $\Omega_p+\max(\nu_p+\mu_m,\nu_m+\mu_p)$, which is [[BoussinesqBlowup.Fan.pertPush]], is smaller than $(1-\mu_m)\,\eta(2-\eta)/\sqrt{1+X^2}$, then a ratio that is once within η of $\sqrt{1+z^2}$ stays within η for the rest of the window:

```lean
-- from BoussinesqBlowup.Original.Fan.GapPerturbed
theorem pert_trap (ω p q z Θ W : ℝ → ℝ) (X Ωm Ωp μm μp νm νp T : ℝ)
    (h : GapWindowPert ω p q z Θ W X Ωm Ωp μm μp νm νp T) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1)
    (htrap : pertPush Ωp μm μp νm νp < (1 - μm) * gapRate X * η * (2 - η))
    (hpos : ∀ t ∈ Icc 0 T, 0 < Θ t) (t₀ : ℝ) (ht₀ : t₀ ∈ Ico 0 T)
    (hin : |W t₀ / Θ t₀ - eigenSlope (z t₀)| ≤ η) :
    ∀ t ∈ Icc t₀ T, |W t / Θ t - eigenSlope (z t)| ≤ η :=
```

The tower uses the full form, [[BoussinesqBlowup.Fan.gapWindowPert_capture_growth]], to keep each new layer on its growing mode between stages. It adds that a ratio starting at most η above the mode is captured after a fixed time, which is [[BoussinesqBlowup.Fan.pert_capture]], that Θ stays positive, and a lower bound on the growth of $\log\Theta$ across the window. [Climbing the staircase](#/chapter/climbing-the-staircase) explains where it enters.

:::

A full stage in Lean is a [[BoussinesqBlowup.ReducedSystem.FlatManoeuvre]]. It bundles a pre-crossing run, a hump length $D>0$, a trajectory of the window field (5.5) that starts where the run crosses, and a hold trajectory that starts where the window ends. Its control is the three-part control above, and it is a landing, `BoussinesqBlowup.ReducedSystem.FlatManoeuvre.IsLanding` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`), when $D$ is the first root of the shooting angle.

## The windows

::: plain
A window is a guaranteed range for one quantity of the stage: when it crosses, when it lands, where the state is at landing and how large a few rates are. The ranges hold at every starting point in the box and, in slightly different forms, under every small perturbation. They are the only numerical facts about the stage that the rest of the proof uses.
:::

The next stage and the tower do not need the solution of (5.1). They need a few numbers about it, each with a range that holds uniformly over the box. Each such range is a {{c05.window}}. For the unperturbed equation they are the clauses of `BoussinesqBlowup.FlatWindowsUndressedODE` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`), stated at $c_0=0$, the starting point of the base stage. The table lists them, with the value at the base point $\psi_0=\tfrac1{100}$, $c_0=w=0$ from the integration.

| Clause | Quantity | Certified range | Base point |
|---|---|---|---|
| crossing | $s_v$, $\sigma$ and $r(s_v)$ | $[1.90026,1.90748]$, $[1.40024,1.40752]$, $[0.29240,0.29652]$ | $1.90742$, $1.40745$, $0.29397$ |
| W6 | $r$ on $[0,s_v]$ | $\le0.32$ | $0.29745$ |
| W7 | landing root $D_{\rm land}$ | $[1.47,1.60]$ | $1.52808$ |
| W4 | stage length $s_v+D_{\rm land}$ | $\le3.8$ | $3.43550$ |
| W1 | $\Phi$ at landing | $[2.12,2.42]$ | $2.29912$ |
| W3_hull | $C$ at landing | $[3.94,4.06]$ | $3.99760$ |
| W2 | hold control $\arctan(\psi_0/C)/\psi_0$ at landing | $[0.175,0.311]$ | $0.25015$ |

The names W1 to W7 follow the older form `BoussinesqBlowup.WindowsW` (`BoussinesqBlowup/Original/Reduced.lean`) of the windows. The dressed forms below add the sign clauses, W5 and W9.

Each clause quantifies over every box point with $c_0=0$ and every run. The crossing clause shows the pattern:

```lean
-- from BoussinesqBlowup.Original.ReducedSystem.LandingWindows.Basic
structure FlatWindowsUndressedODE : Prop where
  crossing : ∀ ψ₀ Θ₀ w, IsBoxPoint ψ₀ 0 Θ₀ w →
    ∀ R : DressedPreCrossingRun ψ₀ 0 Θ₀ w flatControl Dressing.trivial,
      R.sv ∈ Icc (1.90026 : ℝ) 1.90748 ∧ coastSigma ψ₀ (R.x R.sv) ∈ Icc (1.40024 : ℝ) 1.40752 ∧
      (R.x R.sv).V / (R.x R.sv).Θ ∈ Icc (0.29240 : ℝ) 0.29652
...
  W7 : ∀ ψ₀ Θ₀ w, IsBoxPoint ψ₀ 0 Θ₀ w →
    ∀ M : FlatManoeuvre ψ₀ 0 Θ₀ w Dressing.trivial, M.IsLanding → M.D ∈ Icc (1.47 : ℝ) 1.60
```

Read it as a promise about every solution, not about one computed curve. Whatever run starts at a box point, its crossing time lies in a band of width $0.0072$ and its landing root in a band of width $0.13$. [Figure 5.5](#/chapter/one-stage-as-an-ordinary-differential-equation/figure-ch05-windows) puts the certified ranges next to the values at 27 box points.

![A column of horizontal bars, one per clause, from the crossing time down to W5. Each bar is the certified range, and coloured dots inside it mark the computed values for psi0 = 0.002, 0.006 and 0.01. In the two top rows the dots spread across the whole bar, in the others they cluster. Markers on the right flag the clauses the base stage reads.](assets/ch05-windows.png "The certified windows of the undressed stage (bars) and the values computed at 27 box points, coloured by ψ₀ (dots). A marker on the right flags a clause that the base stage of the staircase reads.")

For most windows the dots cluster far inside the bar. The ranges are wide by comparison, because they must also hold after the equations are perturbed and because interval arithmetic loses a little at every step. The crossing time and $\sigma$ are different. They move with $C_0=\psi_0c_0$, the starting value of $C$: a run that starts with a larger $C$ reaches $C\approx1$ sooner, and the crossing moves from $1.90744$ at $C_0=0$ to $1.90030$ at $C_0=\tfrac1{100}$. The band $[1.90026,1.90748]$ holds this whole spread with about $4\times10^{-5}$ to spare at each end, and the band for $\sigma$ is just as tight. The undressed clauses are certified at $C_0=0$, where the base stage starts. The dressed clauses below hold over the whole box, and their certificates cut the $C_0$ axis into eight cells. The default library states them over the first cell, $C_0\le\tfrac1{800}$, and keeps the certificates of that cell.

The windows also come in dressed forms, stated for every perturbation in a box, which the next section describes. `BoussinesqBlowup.LandingWindowsODE` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`) collects the four families: the undressed windows, [[BoussinesqBlowup.FlatWindowsDressedBig]], `BoussinesqBlowup.FlatCostRealizedBig` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`) and [[BoussinesqBlowup.FlatWindowsDressedSmall]]. The dressed forms have their own crossing bands (for the Small box $s_v\in[1.8994,1.9084]$, $\sigma\in[1.3965,1.4112]$ and $r\in[0.2912,0.2977]$), narrower hulls such as $C\in[3.90,4.10]$ and $\Phi\in[2.13,2.41]$ at landing, the bound $4\sigma D/27\in[0.305,0.3275]$ on the hump height and sign clauses that bracket the root between two branch constants. `BoussinesqBlowup.landingWindowsW_of_ODE` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`) turns the collection into the form the rest of the proof reads.

The two linked families are those of the default library, which the forced Euler proof reads. They differ from the original ones in the box, which is the first cell, and in five clauses that the forced Euler proof does not read and that the default library leaves out: W6 of the Big box, W5 of the realized Big box, and W5, W6 and the wider of the two sign clauses of the Small box. The realized Big box keeps its crossing clause, as [[BoussinesqBlowup.FlatCrossingRealizedBig]], and [[BoussinesqBlowup.landingWindowsW_of_dressed]] turns the three families into [[BoussinesqBlowup.LandingWindowsW]], the form that the ring stages read.

The base stage of the staircase reads the undressed crossing clause and W1, W2, W3 in its narrow form, W4, W6 and W7. The later stages read the dressed crossing clauses, the narrow hulls of $\Phi$, $C$ and $s_v+D$ at landing, and the value of the normalising integral $Z$. The existence of the landing root under a perturbation comes from the dressed sign clauses together with W2, W3, W9, the positivity of $\Theta$ and the bound on the hump height. In the realized Big box this is `BoussinesqBlowup.realized_firstRoot_exists` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows.lean`). `BoussinesqBlowup.additive_firstRoot_exists_generic_aux` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows.lean`) runs the same intermediate value argument for any dressing whose sign clauses are known, and in the realized Small box [[BoussinesqBlowup.realized_firstRoot_exists_small_transfer_aux]] carries the dressed sign clauses and the landing hulls over to every realized dressing.

## The dressing

::: plain
The real flow never follows the four equations exactly. Its errors are small, and they are written as five small functions that nudge the right-hand sides. The windows are proved for every nudge inside a box of sizes, so that whatever the real errors are, as long as they fit in the box, the windows still hold.
:::

The tower produces the reduced state only up to errors. The old layer's gradient amplitude drifts during the manoeuvre, the Biot-Savart factor is only approximately $\psi_0^2+C^2$, and the torque picks up corrections from the other layers. A {{c05.dressing}}, [[BoussinesqBlowup.ReducedSystem.Dressing]], is five functions of slow time $\varepsilon_1,\varepsilon_2,\varepsilon_3,\Lambda,\eta_{\rm add}$, with $\eta=\Lambda C+\eta_{\rm add}$. The dressed field multiplies the three nonlinear right sides by $1+\varepsilon_i$ and adds $\eta$ to the first:

```lean
-- from BoussinesqBlowup.ReducedSystem.Dressed.Manoeuvre.Basic
def dressedRsField (ψ₀ : ℝ) (d : Dressing) (s p : ℝ) (x : St) : St :=
  ![x.Φ + d.η s x.C, (1 + d.ε₁ s) * (sin (ψ₀ * p) / ψ₀), (1 + d.ε₂ s) * (x.V / feedDen ψ₀ x.C),
    (1 + d.ε₃ s) * (torque ψ₀ p x.C * x.Θ)]
```

In formulas,

$$
C'=\Phi+\eta,\qquad
\Phi'=(1+\varepsilon_1)\frac{\sin(\psi_0p)}{\psi_0},\qquad
\Theta'=(1+\varepsilon_2)\frac{V}{\psi_0^2+C^2},\qquad
V'=(1+\varepsilon_3)\,\tau\,\Theta. \tag{5.8}
$$

The trivial dressing [[BoussinesqBlowup.ReducedSystem.Dressing.trivial]], all five functions zero, gives back (5.1). The hold survives any dressing, because $(1+\varepsilon_3)\cdot0=0$, so a landed run stays parked under the perturbed equations too. The meaning of $\varepsilon_1$ is the simplest: the second equation of (5.1) used the gradient amplitude $A_k$ at the start of the manoeuvre, and $1+\varepsilon_1=A_k(t)/A_k(t_{\rm ms})$ corrects it to the current value. The dressed window field has the same factors, and the dressed Prüfer equation multiplies $\gamma$ by $1+\varepsilon_3$ and $\alpha$ by $1+\varepsilon_2$.

The boxes of sizes come in two kinds. An additive box, [[BoussinesqBlowup.ReducedSystem.Dressing.InAdditiveBox]] with sizes $\bar\varepsilon$ and $\bar\eta$, asks for $|\varepsilon_i|\le\bar\varepsilon$, $\Lambda=0$ and $|\eta_{\rm add}|\le\bar\eta$. The certificates work in two such boxes, Dressed Big with $(\bar\varepsilon,\bar\eta)=(0.0015,0.002)$ and Dressed Small with $(0.0008,0.0002)$. The tower delivers dressings of a different shape, with a part proportional to $C$. The realized boxes record them:

| Box | $\lvert\varepsilon_i\rvert$ | $\lvert\Lambda\rvert$ | $\lvert\eta_{\rm add}\rvert$ | Used at |
|---|---|---|---|---|
| [[BoussinesqBlowup.ReducedSystem.Dressing.InRealizedBigBox]] | $\le0.0015$ | $\le0.00032$ | $\le10^{-10}$ | stage $k=1$ |
| [[BoussinesqBlowup.ReducedSystem.Dressing.InRealizedSmallBox]] | $\le0.0008$ | $\le4\times10^{-12}$ | $\le10^{-10}$ | stages $k\ge2$ |

[[BoussinesqBlowup.ReducedSystem.Dressing.fold]] moves the proportional part into the additive one, replacing $\Lambda$ by $0$ and $\eta_{\rm add}$ by $\Lambda C+\eta_{\rm add}$ along the run. Both dressings give the same field. [[BoussinesqBlowup.fold_mem_box]] shows that the folded dressing lies in the additive box $(\bar\varepsilon,\bar\eta)$ when $|C|\le c_b$ and $\bar\Lambda c_b+\bar\eta_{\rm add}\le\bar\eta$. With $c_b=6$ the realized Big box folds to $|\eta|\le6\times0.00032+10^{-10}<0.002$, inside Dressed Big, and the realized Small box folds to $|\eta|\le1.3\times10^{-10}$, far inside Dressed Small. The crossing clause and W5 of the first stage are the exceptions: `BoussinesqBlowup.FlatCostRealizedBig` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`) certifies them directly in the realized Big box.

![Two panels in the plane of epsilon and eta. Left, linear axes: a large blue box for Dressed Big, a dashed blue box for the folded realized Big box just inside it, a smaller orange box for Dressed Small and a flat dashed box for the folded realized Small box, with two diamonds for the tower's estimates. Right: the same boxes on a logarithmic eta axis, where the Small boxes and the second diamond become visible.](assets/ch05-dressing-boxes.png "The dressing boxes in the (ε, η) plane, one quadrant. Solid: the additive boxes Dressed Big (0.0015, 0.002) and Dressed Small (0.0008, 0.0002) in which the windows are certified. Dashed: the realized boxes after folding Λ·C into η with |C| ≤ 6. Diamonds: the estimates the tower proves at stage k = 1 and at stages k ≥ 2, after the same fold.")

The estimates the tower proves sit inside the boxes with room to spare. At stage $k=1$ they are $|\varepsilon_i|\le0.0014$, $|\Lambda|\le3.0\times10^{-4}$ and $|\eta_{\rm add}|\le5\times10^{-11}$. At later stages they are $7.36\times10^{-4}$, $3.5\times10^{-12}$ and $6\times10^{-12}$. The gap between $0.0014$ and $0.0015$ is not waste. It pays for extending the dressing from the manoeuvre interval to the whole line as a $C^1$ function, which the windows require through [[BoussinesqBlowup.ReducedSystem.Dressing.IsC1]]. The later stages have errors smaller by orders of magnitude, and, like stage $k=1$, they have $\psi_0\le\tfrac1{800}$.

How one of these errors travels from the partial differential equation into a certificate, and from there to the landing root, is the last section of [Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel).

::: details The Lean declarations

- The state and field: [[BoussinesqBlowup.St]], `BoussinesqBlowup.rsField` (`BoussinesqBlowup/Original/Reduced.lean`), [[BoussinesqBlowup.torque]], [[BoussinesqBlowup.overTilt]], [[BoussinesqBlowup.feedDen]], [[BoussinesqBlowup.rsInit]], and the reading off the tower [[BoussinesqBlowup.Tower.TowerData.zOf]].
- The control: [[BoussinesqBlowup.flatStep]], [[BoussinesqBlowup.flatControl]], `BoussinesqBlowup.coastSigma` (`BoussinesqBlowup/Original/Reduced.lean`), [[BoussinesqBlowup.bProfile]], [[BoussinesqBlowup.ReducedSystem.flatHump]], [[BoussinesqBlowup.ReducedSystem.flatBeta]], [[BoussinesqBlowup.ReducedSystem.flatOverTiltControl]], [[BoussinesqBlowup.holdControl]], [[BoussinesqBlowup.ReducedSystem.flatRealizedControl]].
- The box: [[BoussinesqBlowup.InBox]] and [[BoussinesqBlowup.IsBoxPoint]].
- Runs: [[BoussinesqBlowup.ReducedSystem.DressedPreCrossingRun]], [[BoussinesqBlowup.ReducedSystem.IsFlatOverTiltTrajectory]], [[BoussinesqBlowup.ReducedSystem.IsHoldTrajectory]], [[BoussinesqBlowup.ReducedSystem.FlatManoeuvre]], [[BoussinesqBlowup.ReducedSystem.flat_bridge]].
- Clock and angle: `BoussinesqBlowup.ReducedSystem.clock_nonneg_monotoneOn` (`BoussinesqBlowup/Original/ReducedSystem/Prufer.lean`), [[BoussinesqBlowup.ReducedSystem.PruferSystem]], [[BoussinesqBlowup.ReducedSystem.IsFlatPruferAngle]], `BoussinesqBlowup.ReducedSystem.FlatShootingValue` (`BoussinesqBlowup/Original/ReducedSystem/Dressed/Manoeuvre/Basic.lean`), [[BoussinesqBlowup.ReducedSystem.FlatLandingSlope]], `BoussinesqBlowup.ReducedSystem.IsFlatFirstRoot` (`BoussinesqBlowup/Original/ReducedSystem/Dressed/Manoeuvre/Basic.lean`).
- Hold and trap: [[BoussinesqBlowup.ReducedSystem.holdTrajectory_exists_torque_aux]], [[BoussinesqBlowup.ReducedSystem.holdTrajectory_exists]], `BoussinesqBlowup.Evolution.Tower.lawW`, `BoussinesqBlowup.Evolution.Tower.lawH` (both in `BoussinesqBlowup/Original/Evolution/StageLaws/Laws/Regularity.lean`), `BoussinesqBlowup.Fan.pert_trap` (`BoussinesqBlowup/Original/Fan/GapPerturbed.lean`), [[BoussinesqBlowup.Fan.gapWindowPert_capture_growth]].
- Windows: `BoussinesqBlowup.FlatWindowsUndressedODE`, `BoussinesqBlowup.FlatWindowsUndressed`, `BoussinesqBlowup.flatWindowsUndressed_of_ODE`, `BoussinesqBlowup.LandingWindowsODE` (all in `BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`), [[BoussinesqBlowup.LandingWindowsW]], `BoussinesqBlowup.landingWindowsW_of_ODE` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`).
- Dressing: [[BoussinesqBlowup.ReducedSystem.Dressing]], [[BoussinesqBlowup.ReducedSystem.dressedRsField]], [[BoussinesqBlowup.ReducedSystem.Dressing.InAdditiveBox]], [[BoussinesqBlowup.ReducedSystem.Dressing.InRealizedBigBox]], [[BoussinesqBlowup.ReducedSystem.Dressing.InRealizedSmallBox]], [[BoussinesqBlowup.ReducedSystem.Dressing.fold]], [[BoussinesqBlowup.fold_mem_box]].

The original library also keeps an older form of the windows, `BoussinesqBlowup.WindowsW` (`BoussinesqBlowup/Original/Reduced.lean`), whose fields come in the order W7, W1, W2, W3, W4, W6, W8, W9, W11.

:::
