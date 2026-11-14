---
number: 7
slug: a-layer-on-a-background
title: A layer on a background
summary: One oscillatory layer built on a given smooth background, with every order and scale fixed by one small number β. A polynomial phase that solves the transport equation to high order at the origin, a two by two propagator for the amplitudes, a seed that is ramped in, and a chain of Duhamel corrections make the background plus the layer an exact solution of the forced equations, with a force of size (M + 2) N^(−1/2). The stage output packages the result for the tower.
phases: [layer]
---

::: plain
The four numbers of the reduced equation describe a layer only at the origin. Around the origin a layer is a function on the plane, a fast wave inside a small smooth envelope, riding on whatever flow the earlier layers made. The `Layer` part of the proof builds that function [@fluid_lean]. The result is a statement that the background plus the layer solves the forced Boussinesq equations exactly, with a force that is tiny in many derivatives, and that the layer's gradient, shear and support are what the reduced equation said they would be.
:::

[How buoyancy grows a gradient](#/chapter/how-buoyancy-grows-a-gradient) laid a plane wave of temperature over a linear flow and found a two by two system for its amplitudes. [One stage as an ordinary differential equation](#/chapter/one-stage-as-an-ordinary-differential-equation) turned one stage of that system into four numbers $(C,\Phi,\Theta,V)$ and certified what they do. Neither is a solution of a partial differential equation. A true plane wave fills the whole plane, the background flow is not linear away from the origin, and the wave feeds back on the flow that carries it. The layer of this chapter, built in the `Layer` part of the proof, handles all three at once.

The `Layer` part is in the default library `BoussinesqBlowup`: the forced Euler proof builds its ring layers with it, and the affine-core proof imports a few of its modules. Four declarations of this chapter are named with a file under `BoussinesqBlowup/Original/`. They serve only the original planar proof of the Boussinesq theorem, which is kept as the library `BoussinesqBlowupOriginal` ([The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass)).

The idea is simple. Write the temperature of the layer as an amplitude times $\sin(NX)$, where $N$ is a huge frequency and $X$ is a phase, and put the amplitude inside an envelope of small radius $\ell$ around the origin. If $X$ is transported by the background flow, then at leading order in $1/N$ the layer behaves exactly like the plane wave of chapter 03. Everything else is error. The work is in making the error small in enough derivatives that it can be called a force and forgotten, and in doing this with explicit orders, so that the tower of [The tower as one system](#/chapter/the-tower-as-one-system) can stack the layers.

## One small number

::: plain
A layer is set up by four real numbers. The important one is β, at most 1/80, and every order and scale of the layer is a power of $N$ with an exponent built from β. The growth Λ fixes the frequency, and the other two numbers fix the angle of the stirrer.
:::

The parameters of a layer are a structure with four numbers and three facts about them.

```lean
-- from BoussinesqBlowup.Layer.Objects
structure LayerParams where
  β : ℝ
  Λ : ℝ
  steer : ℝ
  aPrev : ℝ
  β_pos : 0 < β
  β_le : β ≤ 1 / 80
  aPrev_pos : 0 < aPrev
```

In [[BoussinesqBlowup.Layer.LayerParams]] the number $\Lambda$ is the logarithm of the growth factor that the layer's amplitude will undergo during its stage. The numbers `steer` and `aPrev` enter only through $\psi_0=\mathrm{steer}\cdot a_{\rm prev}^{-1/3}$, the small angle scale of the stirrer, and $\gamma_*=10/\psi_0$, a bound on how much the background flow can deform a region. Everything else is derived:

$$
m_0=\Big\lfloor\frac1{8\beta}\Big\rfloor-10,\qquad
M=\Big\lceil\frac1{\beta^2}\Big\rceil,\qquad
N=\exp\Big(\frac{\Lambda}{m_0+\beta}\Big),\qquad
\ell=N^{-2\beta}. \tag{7.1}
$$

$$
\theta_{\rm seed}=N^{-1-m_0},\qquad \theta_{\rm park}=N^{-1+\beta},\qquad
\varepsilon=N^{-3\beta/2}(\log N)^C. \tag{7.2}
$$

Here $m_0$ is the number of derivatives in which the force of the layer will be small, $M$ is both the degree of the phase polynomial and the number of pieces, $N$ is the frequency, $\ell$ the radius of the envelope, $\theta_{\rm seed}$ the amplitude at which the layer is planted and $\theta_{\rm park}$ the amplitude at which it stops. The subtraction in $m_0$ is in the natural numbers, so it stops at zero.

At the largest allowed value $\beta=1/80$ the numbers are $m_0=\lfloor 10\rfloor-10=0$ and $M=6400$. The frequency is $N=e^{80\Lambda}$, the envelope radius is $\ell=e^{-2\Lambda}$, the seed amplitude is $e^{-80\Lambda}$ and the parked amplitude is $e^{-79\Lambda}$. The ratio $\theta_{\rm park}/\theta_{\rm seed}=N^{m_0+\beta}$ is $e^{\Lambda}$ for every β, because the exponent of $N$ was chosen that way. A layer planted at $\theta_{\rm seed}$ that grows by $e^\Lambda$ ends at exactly $\theta_{\rm park}$. At $\beta=1/160$ the Taylor order becomes $m_0=10$, the count becomes $M=25{,}600$, and $\log N=\Lambda/(10+1/160)\approx0.09994\,\Lambda$, so the frequency per unit of growth drops by a factor of about 800. Figure 7.1 draws these as functions of β.

![Two log log panels. Left: m0 as a staircase that is zero down to 1/88 and then rises, and M as a smooth line from 6400 at 1/80 to about 6.5 million at 1/2560. Right: log N over Lambda, 80 at 1/80 and then about 0.1, 0.033, 0.014 at the next dyadic values.](assets/ch07-parameters.png "The orders of one layer as functions of β, from the definitions in LayerParams. The dots mark the dyadic values 2^(−j)/80 that the tower uses.")

In the tower the sizes are extreme. There the growth of layer $k+1$ satisfies $\Lambda\ge0.634\,\rho_k^{1/2}$, where $\rho_k\ge10^{10}$ is a ratio of flat values from [Climbing the staircase](#/chapter/climbing-the-staircase). So $\Lambda\ge63{,}400$, and at $\beta=1/80$ the frequency has $\log N=80\Lambda\ge5{,}072{,}000$. No picture can show such a layer. Figure 7.2 below uses $N=50$.

One more derived quantity, the gauge $(\log N)^C$, appears in almost every statement. The hypotheses of the layer ask that every constant describing the background, from its Taylor bounds to $\kappa$ and its inverse, is at most $(\log N)^C$ for one fixed $C$. A power of $N$, however small, beats any power of $\log N$ once $N$ is large, and this is how the proof uses that $N$ is large.

## The background

::: plain
The layer is built on a background: a smooth, odd, divergence-free flow with its temperature and vorticity, on a time interval. Only a few numbers of the background at the origin matter to leading order. They are the temperature gradient $G$, the velocity gradient $D$, and the size of $G$ at the start.
:::

A [[BoussinesqBlowup.Layer.Background]] has a start time $t_{\rm in}$, an end time τ, a velocity $U$, a temperature $\mathrm{Th}$ and a vorticity $\mathrm{Om}$, a frame angle, and a flag $X_{\rm in}\in\{0,1\}$ that picks the initial direction of the wave vector. It also carries a stirrer angle field ψ, which the construction of the layer does not read. The well-formedness condition `WF` asks for smoothness on $[t_{\rm in},\tau]\times\mathbb R^2$, $U$ and $\mathrm{Th}$ odd in $x$, $\mathrm{Om}$ equal to the curl of $U$, and $\nabla\cdot U=0$. Oddness makes $U(t,0)=0$, so the origin never moves.

At the origin the background reduces to three objects. [[BoussinesqBlowup.Layer.Background.G]] is the temperature gradient $G(t)=\nabla\mathrm{Th}(t,0)$, the matrix $D(t)=DU(t,0)$ is the velocity gradient, and the flat value $A_{\rm flat}=|G(t_{\rm in})|$ is the size of the gradient when the layer starts. Two scales come from them:

$$
\sigma=\sqrt{\kappa A_{\rm flat}},\qquad \nu=N\sqrt{\kappa/A_{\rm flat}}. \tag{7.3}
$$

The first, [[BoussinesqBlowup.Layer.Background.sigma]], is the natural growth rate of chapter 03, the square root of buoyancy times gradient. The second is the ratio between a vorticity amplitude and a temperature amplitude, and it is large, because a temperature wave of frequency $N$ drives vorticity at rate $\kappa N$.

The initial direction of the wave vector is [[BoussinesqBlowup.Layer.Background.seedDir]]. For the frame angle α it is the first frame vector $e_1'=(\cos\alpha,\sin\alpha)$ minus $X_{\rm in}$ times the second, $e_2'=(-\sin\alpha,\cos\alpha)$. So the wave starts along $e_1'$ or along $e_1'-e_2'$, a choice that the tower makes stage by stage.

The layer also needs the background to be smooth in a quantitative way. [[BoussinesqBlowup.Layer.S4Hyp]] asks for Taylor bounds on $U$ and $\mathrm{Th}$ on the ball of radius 2 up to order $m_0+2+(M+1)(2M+2)$, with the $k$-th derivatives at most $P^{k+1}$ for a constant $P$ below the gauge. At $\beta=1/80$ that order is $2+6401\cdot12802=81{,}945{,}604$. It is a hypothesis about the background, and the tower supplies it for every layer from the smoothness of the layers below. The same structure asks that the flow map $\Phi$ of the linear flow $x'=D(t)x$ has norm at most $\gamma_*$ (the field `deform`), and that the wave vector stays between $2^{-1/2}$ and $6.5/\psi_0$ in length (the field `stretch`).

## A polynomial phase

::: plain
The phase of the layer should be carried by the background flow, but the exactly carried phase is a complicated function. The layer uses a polynomial of degree $M$ instead, one that solves the transport equation up to degree $M$ at the origin. Its linear part, the wave vector, then follows the linear law $\xi'=-D^{\mathsf T}\xi$ with no error at all.
:::

An exactly transported phase solves $\partial_tX+U\cdot\nabla X=0$ with $X(t_{\rm in},x)=\langle\mathrm{seedDir},x\rangle$. Its level lines are the wave fronts, and they are the initial lines carried by the flow. The layer never uses this function. It uses a {{c07.polyphase}} $X(t)$ of degree $M$ in $x$, an element of [[BoussinesqBlowup.Analysis.Poly]] $M$, which is the type of families of coefficients indexed by pairs $(i,j)$ with $i+j\le M$. That is $(M+1)(M+2)/2$ numbers, or $20{,}489{,}601$ at $M=6400$.

The polynomial satisfies a {{c07.trunctransport}} equation. [[BoussinesqBlowup.Analysis.SolvesTrunc]] with orders $(k,l)$ asks that

$$
\frac{d}{dt}X(t)=\mathrm{jet}_l\big(-\,\mathrm{jet}_k U(t)\cdot\nabla X(t)\big), \tag{7.4}
$$

the degree $l$ Taylor polynomial at the origin of minus the transport term, with the velocity itself first truncated at degree $k$. [[BoussinesqBlowup.Layer.IsTransportedPhase]] takes $k=l=M$ and the initial polynomial $\langle\mathrm{seedDir},x\rangle$. Equation (7.4) is a finite system of ordinary differential equations for the coefficients, and its solution agrees with the exactly transported phase in its Taylor coefficients up to degree $M$ at the origin.

The linear coefficients form the wave vector $\xi(t)=\nabla X(t)(0)$. Since $U(t,0)=0$, the degree one part of $U\cdot\nabla X$ is $\langle D(t)x,\xi\rangle=\langle x,D(t)^{\mathsf T}\xi\rangle$, so the wave vector obeys $\xi'=-D^{\mathsf T}\xi$, the law of a plane wave in a linear flow. `BoussinesqBlowup.Layer.xiN_eq_adjoint_propagator` (`BoussinesqBlowup/Original/Layer/Phase/Coefficients.lean`) states this in closed form. For every $t$ in the stage,

$$
\xi(t)=\Phi(t_{\rm in},t)^{\mathsf T}\,\mathrm{seedDir}, \tag{7.5}
$$

where $\Phi(s,t)$ is the propagator of $x'=D(t)x$ from time $t$ to time $s$. The phase is odd, since the transport of an odd function by an odd flow stays odd, so it has no constant term and no quadratic term.

The truncation is not free. The part of $U\cdot\nabla X$ above degree $M$ is dropped from (7.4), and it reappears as one of the error terms of the layer. It vanishes to order $M+1$ at the origin. On the envelope, whose radius is about $\ell$, a function of that kind carries roughly a factor $\ell^{M+1}\le N^{-2\beta(M+1)}\le N^{-2/\beta}$, which is $N^{-160}$ at $\beta=1/80$. This is why the degree of the phase and the number of pieces are both tied to $1/\beta^2$.

Figure 7.2 shows one layer at modest parameters. The background is an odd hyperbolic strain with a cubic correction, squeezing the horizontal direction $x_0$ and stretching the vertical $x_1$. The wave starts with fronts perpendicular to $x_0$, and the strain packs them together. The local frequency at the origin grows from $50$ to $50e\approx135.9$ between $t=0$ and $t=1$, which is $\xi'=-D^{\mathsf T}\xi$ with $D=\mathrm{diag}(-1,1)$.

![Three panels of a red and blue striped disc around the origin. At t = 0.12 the stripes are vertical, inside a dashed circle. At t = 0.5 and t = 1 the stripes are denser, and the envelope has become an ellipse stretched vertically, still inside a dotted circle of radius e times ell.](assets/ch07-layer-snapshot.png "The temperature of one layer near the origin at three times, with N = 50, ℓ = 0.3 and an odd strain background. The dashed circle has radius ℓ. The dotted circle has radius γ*ℓ, and the support stays inside it, as the field supp_th of the stage output says.")

In the picture the phase was transported exactly, by integrating characteristics backwards. The envelope, though, is carried by the linear flow $\Phi$ alone. This is the choice the layer makes: the phase gets the full truncated transport, because a small error in the phase is multiplied by $N$, while the envelope is smooth on scale $\ell$ and the linear flow moves it well enough. The largest amplitude grows from $0.71$ to $1.94$ times $\theta_{\rm seed}$ over the three frames, first because the ramp switches the layer on and then because the propagator (7.7) grows.

## Amplitudes

::: plain
Inside the envelope the layer is a plane wave, and its temperature and vorticity amplitudes obey the two by two system of chapter 03. The coefficients are read from the transported wave vector and the background gradient. The solution of that system is a propagator, and one number from it, the growth, is the factor the layer gains.
:::

Two coefficients drive the amplitudes. With ξ the wave vector of (7.5) and $\xi^\perp$ its rotation by a right angle,

$$
a(t)=-\frac{\langle\xi(t)^\perp,G(t)\rangle}{|\xi(t)|^2A_{\rm flat}},\qquad b(t)=\xi_0(t). \tag{7.6}
$$

These are [[BoussinesqBlowup.Layer.aCoef]] and [[BoussinesqBlowup.Layer.bCoef]]. The generator [[BoussinesqBlowup.Layer.ampGen]] is the matrix with $a$ in the upper right and $b$ in the lower left, and the propagator $\hat R(t,s)$ solves

$$
\partial_t\hat R(t,s)=\sigma\begin{pmatrix}0&a(t)\\ b(t)&0\end{pmatrix}\hat R(t,s),\qquad \hat R(s,s)=I. \tag{7.7}
$$

A [[BoussinesqBlowup.Layer.RecipeKin]] bundles the three kinematic objects of a layer: the phase polynomials $X(t)$ with the proof that they solve (7.4), the flow propagator Φ of $D$, and the {{c07.amplitudepropagator}} $\hat R$ of (7.7). The growth of the layer is the first entry of $\hat R(t,t_{\rm in})e_0$, and the second entry, called `whatD`, is the scaled vorticity. The layer's temperature amplitude is $\Theta(t)=w(t)\,\theta_{\rm seed}\,\mathrm{growth}(t)$ and its vorticity amplitude is $\Omega(t)=\nu\,w(t)\,\theta_{\rm seed}\,\mathrm{whatD}(t)$, where $w$ is the ramp of the next section.

::: details Where the two by two system comes from
Take $\theta=\Theta\sin(NX)$ and $\omega=\Omega\cos(NX)$ with $\nabla X=\xi$ constant, on a background whose temperature gradient at the origin is $G$. The velocity of the wave is $u=\nabla^\perp\psi$ with $\Delta\psi=\omega$, so $\psi=-\Omega\cos(NX)/(N^2|\xi|^2)$ and $u=\xi^\perp\,\Omega\sin(NX)/(N|\xi|^2)$. The linearized temperature equation is $\partial_t\theta+U\cdot\nabla\theta+u\cdot G=0$. The transport term is absorbed by the transported phase, and matching the coefficients of $\sin(NX)$ gives

$$
\Theta'=-\frac{\langle\xi^\perp,G\rangle}{N|\xi|^2}\,\Omega .
$$

The vorticity equation with buoyancy along $e_1$ is $\partial_t\omega+U\cdot\nabla\omega=\kappa\,\partial_0\theta$, and $\partial_0\theta=\Theta N\xi_0\cos(NX)$, so $\Omega'=\kappa N\xi_0\Theta$. With $\hat w=\Omega/\nu$ and the scales (7.3) these become $\Theta'=\sigma a\hat w$ and $\hat w'=\sigma b\Theta$, which is (7.7). I did this computation by hand from the definitions. In the source (7.7) is the definition of the propagator, and the layer estimates are proved from it.
:::

The sign pattern of (7.6) is the mechanism of chapter 03. When $a$ and $b$ are both positive the matrix has a positive eigenvalue $\sigma\sqrt{ab}$, and both amplitudes grow. The coefficient $b=\xi_0$ is the horizontal part of the wave vector. It vanishes when the wave vector is vertical, and then the vorticity stops being fed. The stage hypothesis `BoussinesqBlowup.Layer.Hab` of the original proof (`BoussinesqBlowup/Original/Layer/Objects.lean`) records the phases of a stage in these terms, and the default library keeps the same list of conditions for the kinematic data of a layer as [[BoussinesqBlowup.Layer.HabK]]:

- Before the time $t_v$, $a>0$ and $b>0$, so both amplitudes grow, and $b(t_v)=0$.
- Between $t_v$ and the landing time $T$, $b\le0$ with $|b|\le0.36$ and $a\le1.3\psi_0^2$, and the slow duration $\sigma\psi_0(T-t_v)$ is at most $1.60$.
- Between $T$ and a later time $t_h$, $b=0$, so the vorticity amplitude is held. After $t_h$ only integrals of $a$ and $|b|$ are bounded.

The bound $1.60$ is the upper end of the landing window $[1.47,1.60]$ of chapter 05. The selection [[BoussinesqBlowup.Layer.HabSel]], a hypothesis of [[BoussinesqBlowup.Layer.exists_stageOutput]], asks that the growth is monotone on $[t_v,T]$, that `whatD` is positive on $[t_v,T)$, and that `whatD` vanishes at $T$. That last condition is the landing, and [[BoussinesqBlowup.Layer.ReadsOffLambda]] then defines Λ by $e^\Lambda=\mathrm{growth}(T)$.

The propagator does not blow up relative to the growth. `BoussinesqBlowup.Layer.propagator_growth_le` (`BoussinesqBlowup/Original/Layer/Propagator.lean`) proves under `Hab` and `HabSel` that for $t_{\rm in}+2/\sigma\le s\le t$ the bounds (7.8) hold. It is the case $\delta=0$ of [[BoussinesqBlowup.Layer.AmpKin.propagator_growth_le]] in the default library, which lets the growth dip by a factor $1-\delta$ between the crossing and the landing. The bounds are

$$
\|\hat R(t,s)\|\,\mathrm{growth}(s)\le\frac{30}{\psi_0^2}\,\mathrm{growth}(t),\qquad
\mathrm{growth}(s)\le2\,\mathrm{growth}(t). \tag{7.8}
$$

A disturbance of relative size δ injected at time $s$ has relative size at most $30\delta/\psi_0^2$ at every later time. With $\psi_0=0.01$ the factor is $300{,}000$. Since $\gamma_*=10/\psi_0$ is below the gauge, the factor is at most a constant times the square of the gauge, which a power of $N$ absorbs. [[BoussinesqBlowup.Layer.exists_stageOutput]] takes a bound of this form as the field `propagator` of `S4Hyp`, with a constant below the gauge, and `propagator_growth_le` is how such a bound follows from the shape of a stage. It is what lets the corrections of the next sections stay small relative to the layer.

## Seed and main piece

::: plain
The layer starts as a seed: one harmonic of the phase inside the envelope, at amplitude $\theta_{\rm seed}$. A ramp switches it on over a short time, and the linear evolution carries it. The result is the main piece, which already has the right gradient and shear at the origin.
:::

Every piece of a layer is stored in one format, a pair of families of coefficient functions $g_{l,q}(t,x)$ indexed by a harmonic $l\ge0$ and a slot $q\in\{0,1\}$. [[BoussinesqBlowup.Layer.Pres2.realTh]] realizes the temperature part as the sum of $g_{l,q}\sin(NlX+\text{slot phase})$, and the vorticity part uses cosines. The coefficients vary on scale $\ell$ and the phase oscillates on scale $1/N$, so each derivative of a realized piece costs a factor $N$, while a derivative of a coefficient costs $1/\ell=N^{2\beta}$.

The {{c07.seedmode}} [[BoussinesqBlowup.Layer.seedMode]] has one harmonic, $l=1$ and $q=0$, with coefficient $-\theta_{\rm seed}f(x/\ell)$. The profile $f$ of [[BoussinesqBlowup.Analysis.IsSeedProfile]] takes values in $[0,1]$, equals 1 on the ball of radius $1/2$ and vanishes outside the unit ball. So at the start the seed is $-\theta_{\rm seed}f(x/\ell)\sin(N\langle\mathrm{seedDir},x\rangle)$. Its gradient at the origin is $-\theta_{\rm seed}N\,\mathrm{seedDir}$.

The choice $\theta_{\rm seed}=N^{-1-m_0}$ is fitted to the norm in which forces are measured. The $C^{m_0}$ norm of the seed is about $N^{m_0}\theta_{\rm seed}=N^{-1}$. The seed is planted near noise level in exactly the derivatives that matter, so the force spent planting it is small.

The evolution of a piece is [[BoussinesqBlowup.Layer.solOp]]. Given coefficients at time $s$, it produces coefficients at time $t$ by moving the envelope with the linear flow, $x\mapsto\Phi(s,t)x$, and mixing the temperature and vorticity coefficients with $\hat R(t,s)$, with the vorticity scaled by $\nu l$ for harmonic $l$. The phase is not in the coefficients. The realized piece reads it from $X(t)$.

The {{c07.mainpiece}} [[BoussinesqBlowup.Layer.mainPiece]] is the seed evolved from $t_{\rm in}$, multiplied by the ramp $w(t)=w_b(N_{\rm prev}(t-t_{\rm in}))$. The profile $w_b$ is smooth, zero below 0, one above 1, with slope in $[0,2]$, so the ramp switches the layer on over the time $1/N_{\rm prev}$, where $N_{\rm prev}$ is the frequency of the previous layer. The layer is therefore exactly zero at $t_{\rm in}$ and enters smoothly. The price is the ramp's derivative. The insertion force $w'\cdot(\text{evolved seed})$ is not cancelled by anything and is the first force of the layer. It is small because $w'\le2N_{\rm prev}$, which is below the gauge, while the evolved seed is about $N^{-1}$ in $C^{m_0}$ during the ramp. The stage hypothesis $\|\hat R(t,t_{\rm in})\|\le e^3$ for $t\le t_{\rm in}+1/N_{\rm prev}$ keeps the seed from growing during the ramp, and the hypothesis $1/N_{\rm prev}\le2/\sigma$ keeps the ramp short compared with the growth time.

Figure 7.3 runs this recipe on the background of Figure 7.2, now with a phase polynomial of degree 7 that solves (7.4) in place of the exactly transported phase. The ramp fades the seed in, the linear flow squeezes the envelope sideways, and the polynomial phase goes wrong only far outside the envelope.

![An animation of red and blue vertical stripes in a small patch at the origin that fades in, narrows sideways and stretches vertically inside a dotted circle, while two blue vertical lines move in from the sides. On the right, curves of growth and whatD rise with time, and below them four error curves of the polynomial phase climb, the degree 7 curve reaching 0.1 radian far outside the grey band of the envelope.](assets/ch07-main-piece.gif "The main piece for t from 0 to 1 on the background of Figure 7.2, with N = 50, ℓ = 0.3, N_prev = 5, σ = 2 and a background temperature that starts as −A x₁ and is carried by the flow, so that a = e^(−2t) and b = e^t. The ramp has the seed fully on from t = 0.2, and at t = 1 the first column of R̂ is growth 1.96 and whatD 5.02. Lower right: N times the error of the degree M phase along the x₀ axis. At the edge of the envelope at t = 1 it is 0.07 for M = 1 and 3 × 10^(−8) for M = 7, and the degree 7 phase used for the stripes is off by 0.1 radian only beyond the blue lines at x₀ = ±0.57.")

## Duhamel pieces

::: plain
The main piece solves the linear equation only at leading order. What it leaves over is fed back as a source, and a correction piece solves for it, leaving a smaller error. Each round gains a factor $N^{-2\beta}$, and after $M$ rounds the leftover is below $N^{-1}$. What cannot be passed on is kept as force.
:::

Plug the main piece into the equations for a perturbation of the background. The result is not zero. The error splits into terms of a prescribed form that the next piece will cancel, and good terms that are kept as force. For the temperature, the terms passed on are:

- The quadratic interaction of the layer with itself, in its oscillating harmonics.
- The part of the background temperature gradient beyond its linear part, times the layer's velocity.
- The difference between the layer's velocity and the velocity of a plane wave frozen at the wave vector ξ.
- The transport of the envelope by the background velocity beyond its linear part.

The vorticity equation adds two torque terms, from the curvature of the phase and from the derivative of the envelope. Each term is small for one of two reasons. Either it contains the layer twice, or it contains a quantity that is small on a ball of radius about $\ell$, such as a Taylor remainder of the background or a derivative of the envelope divided by $N$.

The next piece is defined by Duhamel's formula. [[BoussinesqBlowup.Layer.duhamel]] takes a source $H$ and returns

$$
\int_{t_{\rm in}}^t\mathrm{solOp}(s)\big(H(s)\big)(t)\,ds, \tag{7.9}
$$

the superposition of the source's values evolved from every earlier time. A {{c07.duhamelpiece}} is the output of [[BoussinesqBlowup.Layer.Def46.nextPiece]], which applies it to minus the passed on error of the pieces so far, and [[BoussinesqBlowup.Layer.pieceFam]] builds the family. Piece 0 is zero, piece 1 is the main piece, and pieces 2 to $M$ come from `nextPiece`. So there are $M-1$ Duhamel pieces. The temperature of the layer, [[BoussinesqBlowup.Layer.thetaLayer]], is the sum of the realized pieces 0 to $M$.

The sizes are governed by one scale. For piece $j$ at time $t$,

$$
\mathrm{envScale}_j(t)=\mathrm{growth}(t)\,\theta_{\rm seed}\,N^{-2\beta(j-1)}, \tag{7.10}
$$

so piece $j+1$ is $N^{-2\beta}=\ell$ times smaller than piece $j$. At $\beta=1/80$ with $\Lambda\ge63{,}400$ that is a factor $e^{-2\Lambda}\le e^{-126{,}800}$ per piece. The envelope lemma [[BoussinesqBlowup.Layer.exists_envBoundAt]] proves that the $C^m$ norms of the coefficients of piece $j$ are at most a constant times $(\log N)^C\,\mathrm{envScale}_j\,N^{2\beta m}$. The companion bound on sources adds a factor $N^{-3\beta}$ to the error that piece $j$ passes on. The Duhamel integral (7.9) runs over a time of order the gauge and multiplies by at most $30/\psi_0^2$ from (7.8). The extra $N^{-\beta}$ between $N^{-3\beta}$ and the gain $N^{-2\beta}$ absorbs those losses.

Then the construction closes. [[BoussinesqBlowup.Layer.thetaUpTo_solves]] proves that for every $j_0\ge1$, the partial sum $\theta^{(j_0)}$ of the first $j_0$ pieces, with its vorticity $\omega^{(j_0)}$ and velocity $u^{(j_0)}$, satisfies at every point and time

$$
\partial_t\theta^{(j_0)}=F^{(j_0)}_\theta-(U+u^{(j_0)})\cdot\nabla\theta^{(j_0)}-u^{(j_0)}\cdot\nabla\mathrm{Th}, \tag{7.11}
$$

with the analogous vorticity equation that adds the torque $\kappa\,\partial_0\theta^{(j_0)}$. This is the exact nonlinear equation for a perturbation of the background, with the force $F^{(j_0)}$ defined as whatever is left. The work is all in the size of $F^{(j_0)}$.

[[BoussinesqBlowup.Layer.cnorm_good_forces_le]] bounds it. The insertion force and the good part of each piece's error, for $j\le M$, are each at most $N^{-1/2}$ in $C^{m_0}$, with the velocity norm of the vorticity force added. The error passed on by the last piece, which no further piece cancels, is at most $N^{-1}$ in the same norm. The correction term of the velocity section adds at most another $N^{-1}$. So the whole force of the layer is at most

$$
(M+1)N^{-1/2}+2N^{-1}\le(M+2)N^{-1/2}. \tag{7.12}
$$

At $\beta=1/80$ this is $6402\,e^{-40\Lambda}$.

Figure 7.4 shows the arithmetic. Realizing a coefficient costs $N^m$ in $C^m$, so a reading of the bounds puts the $C^{m_0}$ size of the leftover after $j$ pieces at the exponent $m_0-1-2\beta j$ of $N$, up to constants and logarithms. This reading uses (7.10) and the source bound. At $\beta=1/80$ the exponent starts below $-1/2$. At $\beta=1/160$ it starts at $9$, since $m_0=10$, and needs 760 pieces to reach $-1/2$. With $M=25{,}600$ pieces available it ends at $-311$. The count $M=\lceil1/\beta^2\rceil$ is far more than the $(m_0-1/2)/(2\beta)$ pieces after which the reading drops below $-1/2$.

![Left: curves on a log axis of pieces j, flat at first and then falling steeply from about 69, 29, 9 and minus 1 at j = 1 for four values of beta, crossing a horizontal line at minus one half and leaving the bottom of the panel long before the triangles that mark j = M. Right: the logarithm of (M + 2) N^(-1/2) against log base 10 of N, four parallel falling lines crossing zero between log base 10 of N of about 7.6 and 11.2.](assets/ch07-duhamel.png "Left: the exponent of N in the leftover after j Duhamel pieces, read from the envelope and source bounds with constants dropped, for four values of β. Right: the force bound (M + 2) N^(−1/2) of the stage output.")

## Velocity

::: plain
The layer's velocity comes from its vorticity by the Biot-Savart law. A plane wave in a bounded envelope has a velocity that is almost local, and a local expansion makes that precise. The vorticity is corrected to have zero mean, so the velocity decays at infinity.
:::

The velocity used in the error terms is not the true Biot-Savart velocity. It is a local expansion, built from the envelope and the phase at the origin. [[BoussinesqBlowup.Layer.exists_cnormV_biotSavart_packet_sub_uK_le]] says how far it is from the truth. For a packet $g\sin(NlX+\vartheta)$ whose coefficient has derivatives controlled on scale $1/\lambda$, the Biot-Savart velocity minus the expansion $u_K$ with $K+1$ terms satisfies

$$
\big\|\mathrm{BS}(\text{packet})-u_K\big\|_{C^j}\le C(\gamma+C_X)^e\,G_0\,(2Nl)^j\Big(\frac{\lambda}{Nl}\Big)^{K+1}. \tag{7.13}
$$

With $\lambda\approx1/\ell=N^{2\beta}$ the ratio $\lambda/(Nl)$ is about $N^{-1+2\beta}$, so each extra term of the expansion gains almost a full power of $N$. The proof needs the potential theory package [[BoussinesqBlowup.PotentialTheoryR2]], one of the classical facts of [The analysis underneath](#/chapter/the-analysis-underneath).

The layer's vorticity [[BoussinesqBlowup.Layer.omegaLayer]] is the sum of the realized pieces plus a correction $c(t)\chi_c$, where $\chi_c$ is a fixed smooth even bump of integral one and $c(t)$ is minus the integral of the pieces. The vorticity has mean zero, and then [[BoussinesqBlowup.Layer.uLayer]], its Biot-Savart velocity, decays like $1/|x|^2$ and has finite energy. The correction lives on the support of $\chi_c$, and it enters the force as one more small term.

## The stage output

::: plain
The stage output collects everything the tower needs from one layer in a single statement. The background plus the layer solves the forced equations exactly, the force is small, and the layer's gradient, vorticity gradient and shear at the origin are the ones the reduced equation predicted. The threshold on $N$ above which all this holds is an existence statement, never a number.
:::

The {{c07.stageoutput}} [[BoussinesqBlowup.Layer.StageOutput]] has thirteen fields.

- `solves`: if the background solves the forced Boussinesq equations with some forces, then background plus layer solves them with those forces plus the layer's force. This is exact and nonlinear, the layer's own advection included.
- `force`: the layer's force is at most $(M+2)N^{-1/2}$ in $C^{m_0}$, the bound (7.12).
- `size_th` and `size_om`: the $C^k$ norm of the layer's temperature is at most $C_k(\log N)^{C_k}\theta_{\rm park}N^k$ for every $k$, and the vorticity carries an extra factor ν.
- `site_grad`: the temperature gradient at the origin is $-\Theta\xi$ up to a relative error $N^{-\beta}$.
- `site_vort`: the vorticity gradient at the origin is zero.
- `site_shear`: the velocity gradient at the origin is $-\Omega$ times the shear matrix of ξ, up to a gauge factor times $|\Omega|(N^{-1+2\beta}+N^{-4\beta})$ plus $\sigma N^{-\beta/2}$.
- `parks` and `parked_amp`: at the landing time $T$ the vorticity amplitude is $\Omega(T)=0$, and the temperature amplitude is $\Theta(T)=\theta_{\rm park}$ exactly.
- `supp_th` and `supp_om`: the temperature lives in the ball of radius $\gamma_*\ell$, and the vorticity in that ball together with the support of $\chi_c$.
- `meanZero` and `decay`: the vorticity has integral zero, and the velocity decays like $1/(1+|x|^2)$ and is square integrable.

The fields `site_grad`, `site_shear` and `parks` are the bridge to the rest of the proof. The next layer only sees this layer through its gradient and shear at the origin, to leading order, and these fields say those are $-\Theta\xi$ and $-\Omega\,\mathrm{shear}(\xi)$. Those are the plane wave values of chapter 03, now with the amplitudes and the wave vector of the layer itself. The equality $\Theta(T)=\theta_{\rm park}$ comes from $e^\Lambda=\mathrm{growth}(T)$ and $\theta_{\rm seed}e^\Lambda=\theta_{\rm park}$.

The theorem asserts that a threshold exists, and that above it every layer with the given β and gauge constant produces a stage output.

```lean
-- from BoussinesqBlowup.Layer.Stage.StageProposition
theorem exists_stageOutput (Pr : Profiles) (β Cg : ℝ) :
    ∃ (Nthr : ℝ) (Csz : ℕ → ℝ) (Csh : ℝ), ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev tv T : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R → PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) → HabSel R tv T →
      ReadsOffLambda p R T →
      Nprev⁻¹ ≤ 2 / B.sigma κ → B.tIn + Nprev⁻¹ ≤ T →
      StageOutput Pr p B R Nprev tv T Csz Csh
```

The order of the quantifiers is the point of [[BoussinesqBlowup.Layer.exists_stageOutput]]. The {{c07.threshold}} $N_{\rm thr}$ and the constants $C_k$ and $C_{\rm sh}$ depend only on the profiles, on β and on the gauge exponent $C_g$. They come before the layer, before the background and before κ. [[BoussinesqBlowup.Layer.GaugeHyp]] asks that every constant of the background is below $(\log N)^{C_g}$, together with $N\ge e$, $0<\psi_0\le0.01$, and $A_{\rm flat}$ and $N_{\rm prev}$ between 1 and the gauge. [[BoussinesqBlowup.Layer.AmpBound]] asks $\mathrm{growth}\cdot\theta_{\rm seed}\le2\theta_{\rm park}$ throughout.

The thresholds themselves are never computed. [[BoussinesqBlowup.Layer.NthrUniform]] and `BoussinesqBlowup.Layer.NthrForce` (`BoussinesqBlowup/Original/Layer/TimeRates/Force/Total.lean`) are defined with `Classical.choose` from the existence statements they belong to, and the constants [[BoussinesqBlowup.Tower.CszOf]] and [[BoussinesqBlowup.Tower.CshOf]] that the tower uses are chosen from [[BoussinesqBlowup.Layer.exists_stageOutput]] the same way. A threshold that is only known to exist is all the tower needs. [Climbing the staircase](#/chapter/climbing-the-staircase) makes the frequencies grow superexponentially. The escalation rule there halves β only when the next frequency is sure to pass the threshold of the halved value, so every layer meets the threshold of its own β.

In the tower each layer's background is the sum of all the layers before it plus the stirrer, and the stage outputs of the layers below supply the hypotheses of the next. That circularity is resolved by writing the whole tower as one system in [The tower as one system](#/chapter/the-tower-as-one-system).
