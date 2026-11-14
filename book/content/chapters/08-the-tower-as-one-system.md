---
number: 8
slug: the-tower-as-one-system
title: The tower as one system
summary: Every layer at once, written as one ordinary differential equation for a finite list of numbers whose right side remembers the past. The state holds the stirrer angle, the base vorticity, and for each layer a phase polynomial and two 2 by 2 matrices. A small kit for equations with memory solves it, and two structural facts, invisible steering and parity, keep it honest.
phases: [tower-ode]
---

::: plain
A layer is built on a background, but the background is made of the layers below it and of the stirrer, and the stirrer is steered by looking at the layers. Nothing can be built first. The way out is to find a finite list of numbers from which every layer can be recomputed, and to write one equation for that list. The equation has memory, because a layer at time $t$ depends on its whole past, and a short kit proves that such equations have unique solutions.
:::

[A layer on a background](#/chapter/a-layer-on-a-background) took the background as given. It asked for a velocity $U$, a temperature $\mathrm{Th}$ and a vorticity $\mathrm{Om}$ with the right symmetries and bounds, and produced a layer on top. In the construction of Alpöge and Buckmaster [@fluid_lean] the background of layer $n$ is the sum of layers $0$ to $n-1$ together with the stirrer, a rotation of the fluid near the origin at a rate chosen by a steering law. The rate depends on the velocity gradients of the layers at the origin. Those gradients depend on the layers, and the layers depend on the rate, since the rate enters their backgrounds. Every piece of the construction waits on another.

The recipe of chapter 07 breaks the circle. A layer is determined by three kinematic objects, its phase polynomial, its linear flow and its amplitude propagator, together with its background. If the kinematic objects of every layer, the stirrer angle and one vorticity amplitude are kept as unknowns, then every layer and every background can be computed from them, and the kinematic objects follow ordinary differential equations whose coefficients are read off those computed layers. The whole tower becomes one system. Its unknown is a vector of a few billion real numbers at the fourth layer, which is large but finite, and its right side is a functional of the path the vector has taken.

The tower equation of this chapter is the planar one. It belongs to the original proof of the Boussinesq theorem, which is kept as the library `BoussinesqBlowupOriginal` in `BoussinesqBlowup/Original/` ([The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass)), and its declarations are named below with their files. The linked declarations are in the default library: the kit for equations with memory, and the pieces of the planar tower that the ring tower of the forced Euler proof uses. That proof has its own tower equation under `EulerBlowup/Evolution/`, in a step named after the planar one ([The ring tower](#/chapter/the-ring-tower)).

## The state

::: plain
The state of the tower is a vector with two real entries and one block per layer. Each block holds a truncated Taylor polynomial, the layer's phase, and two linear maps of the plane. Everything else about the tower, including every layer as a function on the plane, is computed from this vector and its past.
:::

A `BoussinesqBlowup.Evolution.Tower.Frame` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`) fixes what does not move during a stage: an index $k$, the parameters $P(m)$ of each layer, the parameters of the base, the entry times $t_{\rm in}(m)$, the frame angles and a time horizon. The frame with index $k$ carries layers $1$ to $k+1$. Layer $k$ is the parent, the most recent layer that has landed, and layer $k+1$ is the child that the current stage is building.

The {{c08.towerstate}} is an element of the type `BoussinesqBlowup.Evolution.Tower.E` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`), which is two real numbers followed by one triple for each of the $k+1$ layers.

```lean
-- from BoussinesqBlowup.Original.Evolution.Tower.Layers
abbrev E (F : Frame) : Type :=
  ℝ × ℝ × ((i : Fin (F.k + 1)) → Analysis.Poly (F.P (i.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2))
```

The first number is the stirrer angle ψ, the total angle through which the stirring has turned the fluid near the origin. The second is $\Omega_0$, the vorticity amplitude of the base layer. The triple for layer $i+1$ holds its phase $X$, a polynomial of degree $M=\lceil1/\beta^2\rceil$ in [[BoussinesqBlowup.Analysis.Poly]] $M$, then the transport Jacobian $Y(t)=\Phi(t,t_{\rm in})$, and then the amplitude propagator $\hat Y(t)=\hat R(t,t_{\rm in})$.

The state stores one-time propagators, but the layer recipe needs two-time ones, $\Phi(s,t)$ from time $t$ to time $s$ and $\hat R(t,s)$. `BoussinesqBlowup.Evolution.Tower.kinOf` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`) rebuilds them as

$$
\Phi(s,t)=Y(s)\,Y(t)^{-1},\qquad \hat R(t,s)=\hat Y(t)\,\hat Y(s)^{-1}, \tag{8.1}
$$

and [[BoussinesqBlowup.Evolution.Tower.oneTime_propagator]] proves that this is the two-time propagator of a matrix field $A$ whenever $Y'=AY$ and every $Y(t)$ is invertible, together with the cocycle law $\Phi(s,t)\Phi(t,u)=\Phi(s,u)$. That law is what makes four numbers per matrix enough.

The base layer, layer 0, has no block. `BoussinesqBlowup.Evolution.Tower.baseLF` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`) defines it outright from ψ and $\Omega_0$. On the disc of radius 2, where the cutoff $\chi_0$ of [[BoussinesqBlowup.Layer.IsCoreCutoff]] equals one, it is the plane wave

$$
\theta_0=-\frac{A_0}{N_0}\sin\big(N_0\langle e_2'(\psi),x\rangle\big),\qquad
\omega_0=\Omega_0\cos\big(N_0\langle e_2'(\psi),x\rangle\big), \tag{8.2}
$$

with $e_2'(\psi)=(-\sin\psi,\cos\psi)$, the vector [[BoussinesqBlowup.Layer.frameE2]]. At $\psi=0$ the wave vector points straight up, so the base temperature varies only with height and its gradient at the origin has length $A_0$. The stirrer turns the base wave rigidly by the angle ψ, and $\Omega_0$ is the base layer's vorticity at the origin. In the tower the proof builds, `BoussinesqBlowup.Tower.baseParamsOf` (`BoussinesqBlowup/Original/TowerData/Base.lean`) sets $N_0=\sqrt{10^5}\approx316.2$ and $A_0=10^5/\kappa$, so that $\kappa A_0=10^5$, the normalisation that [[BoussinesqBlowup.Tower.TowerData.BaseOK]] asks for.

The sizes are worth seeing. With $\beta=1/80$ the degree is $M=6400$, and a polynomial of degree 6400 in two variables has $(M+1)(M+2)/2=20{,}489{,}601$ coefficients. Figure 8.1 draws the frame $k=3$ with β halved as early as the escalation rule of [Climbing the staircase](#/chapter/climbing-the-staircase) allows, so that β is $1/80$, $1/80$, $1/160$ and $1/320$ for layers 1 to 4. The child alone has $5{,}243{,}033{,}601$ phase coefficients, and the whole state has real dimension $5{,}611{,}731{,}238$.

![A column of blocks. At the top two small squares for the stirrer angle psi and the base vorticity Omega zero, each with its equation. Below, four rows for layers 1 to 4, each with two 2 by 2 grids labelled Y and Y hat and a long bar for the phase polynomial, the bars growing from about twenty million to about five billion coefficients. At the bottom the three equations each layer follows and the total real dimension 5,611,731,238.](assets/ch08-state.png "The tower state for the frame k = 3, with β = 1/80, 1/80, 1/160 and 1/320 for layers 1 to 4. Bar lengths are proportional to the logarithm of the number of phase coefficients. The two grids of each layer are its transport Jacobian Y and its amplitude propagator Ŷ.")

The child is special in one more way. Its frequency $N=\exp(\Lambda/(m_0+\beta))$ depends on its growth Λ, which is read off only when the stage lands, so while the stage runs $N$ is unknown. The state never needs it. The child's phase, Jacobian and propagator follow equations in which $N$ does not appear, as the next section shows, and the child's own field is read by no layer in the frame. `BoussinesqBlowup.Evolution.Tower.frameOf` (`BoussinesqBlowup/Original/Evolution/StageLaws/Laws/Regularity.lean`) therefore gives the frame the true parameters of layers 1 to $k$, and for the child only its β, through the placeholder [[BoussinesqBlowup.Evolution.Tower.pNorm]], whose degree $M$ depends on β alone.

## The field

::: plain
From a path of states the tower computes every layer by the recipe of chapter 07, sums them into backgrounds, and adds the stirrer. The equation for the state then reads, block by block, the laws of chapter 07: truncated transport for the phase, the linear flow at the origin for the Jacobian, and the two by two amplitude system for the propagator.
:::

Given a path $Z$ of states, `BoussinesqBlowup.Evolution.Tower.fieldOf` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`) computes layer $n$ as a temperature, a vorticity and a velocity on the plane. Layer $n+1$ is the layer of the recipe, built from the kinematic data of its block and from the background `BoussinesqBlowup.Evolution.Tower.bg0` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`) $(n+1)$. The lemma `BoussinesqBlowup.Evolution.Tower.fieldOf_succ` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`) records that this background is the sum of layers $0$ to $n$, in temperature, velocity and vorticity. The velocity that transports layer $n$ is `BoussinesqBlowup.Evolution.Tower.Ufull` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`), that sum plus the stirrer,

$$
U_{\rm full}(n)(s,x)=\psi'(s)\,\nabla^\perp H(x)+\sum_{i<n}u_i(s,x). \tag{8.3}
$$

The steering profile $H$ of [[BoussinesqBlowup.Layer.IsSteeringProfile]] is radial, compactly supported and equal to $|x|^2/2$ on the disc of radius 2. So [[BoussinesqBlowup.Evolution.Tower.steeringProfile_core_jets]] gives $\nabla^\perp H(x)=x^\perp=(-x_1,x_0)$ and $\Delta H=2$ there. Near the origin the stirrer is a rigid rotation at angular rate $\psi'$, with vorticity $2\psi'$. It turns every wave vector at the same rate, since a velocity gradient $D=\psi' Q$, with $Q$ the rotation by a right angle, makes the plane wave law $\xi'=-D^{\mathsf T}\xi$ read $\xi'=\psi'\xi^\perp$.

The field `BoussinesqBlowup.Evolution.Tower.G` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`) assembles the right side. Its first entry is the steering rate, its second is the torque on the base, and for each layer it gives the three laws of the block.

```lean
-- from BoussinesqBlowup.Original.Evolution.Tower.Layers
def G (φ : SteeringLaw F) (t : ℝ) (Z : ℝ → E F) : E F :=
  (Fψ F κ Pr φ Z t, κ * F.base.A0 * Real.sin (ψOf F Z t),
    fun i ↦ (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M (Ufull F κ Pr φ Z (i.val + 1)) t (XtOf F Z i t),
      (fderiv ℝ (Ufull F κ Pr φ Z (i.val + 1) t) 0).comp (YOf F Z i t),
      ((bg0 F κ Pr Z (i.val + 1)).sigma κ •
          ampGen (aCoef (bg0 F κ Pr Z (i.val + 1)) (XtOf F Z i) t) (bCoef (XtOf F Z i) t)).comp (YROf F Z i t)))
```

Read in order, the tower equation $Z'(t)=G(t,Z)$ says

$$
\psi'=\varphi\big(t,Z(t),J(t)\big),\qquad \Omega_0'=\kappa A_0\sin\psi, \tag{8.4}
$$

$$
X_n'=\mathrm{jet}_M\big(-\,\mathrm{jet}_M U_{\rm full}(n)\cdot\nabla X_n\big),\qquad
Y_n'=\nabla U_{\rm full}(n)(t,0)\,Y_n,\qquad
\hat Y_n'=\sigma_n\begin{pmatrix}0&a_n\\ b_n&0\end{pmatrix}\hat Y_n. \tag{8.5}
$$

The first law of (8.4) is the steering, with $J(t)$ the list of velocity gradients at the origin of layers $0$ to $k$, which `BoussinesqBlowup.Evolution.Tower.siteGrads` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`) computes and `BoussinesqBlowup.Evolution.Tower.Fψ` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`) feeds to the law φ. The second is the torque the base temperature exerts on the base vorticity once the stirrer has tilted it. The three laws of (8.5) are (7.4), the linear flow at the origin, and (7.7). Truncated transport is [[BoussinesqBlowup.Analysis.truncField]], and $a_n$, $b_n$ and $\sigma_n$ are the coefficients (7.6) and the rate $\sqrt{\kappa A_{\rm flat}}$ of (7.3), all taken from the background of layer $n$ and the linear part of $X_n$.

None of these laws contains the frequency $N$ of the layer it moves. The frequency enters only when the layer is realized as a function, in $\sin(NX)$, and in the scale ν of its vorticity. That is why the child can be evolved before its frequency is known.

## Memory

::: plain
The right side at time $t$ reads the layers, and each layer at time $t$ is an integral over its own past. So the equation does not only see the present state. It sees the whole path from the start of the tower up to the present, and never the future.
:::

The dependence on the past has two sources. The Duhamel pieces of a layer integrate the evolved source over $[t_{\rm in},t]$, so the layer at time $t$ involves its kinematic data at every earlier time of its life. The velocity of a layer is the Biot-Savart velocity of its whole vorticity, and the vorticity carries those integrals. When $G(t,Z)$ reads the Taylor coefficients of $U_{\rm full}$ at the origin, it reads a functional of $Z$ on $[0,t]$.

Figure 8.2 draws this for the frame $k=3$ at a time inside stage 3. Each layer enters at the start of the stage that builds it and parks at the end of that stage, when its vorticity amplitude at the origin reaches zero. From then on it stays in the background of every later layer. The child's field reads the stirrer and layers 0 to 3, and each of those reads its own history back to its entry.

![A time axis split into stages 0 to 3. Five horizontal rows for layer 0 and layers 1 to 4. Layer 0 is a thin line from the start. Layers 1 to 4 start with a tick at their entry times t0 to t3, drawn as thick lines up to a dashed vertical line marked now, with an open circle where each of layers 1 to 3 parks and a black triangle where its manoeuvre starts. Before entry each row is dotted. Arrows from every row at the present time converge on the child.](assets/ch08-history.png "Which layers the child's field reads, drawn for the frame k = 3 at a time inside stage 3. Layer m enters at t_(m−1) and parks at t_m. The thick part of each row is the history its Duhamel pieces integrate over, and the dotted part is where the state holds the layer at its entry value. The times are schematic.")

Before a layer enters, its block still has to hold something. `BoussinesqBlowup.Evolution.Tower.historyOf` (`BoussinesqBlowup/Original/Evolution/StageLaws/Laws/Regularity.lean`) turns the stored record of a tower into a path of states, and for times before $t_{\rm in}$ it holds each block at its entry value, by evaluating the phase jet and the propagators at $\max(s,t_{\rm in})$. The blocks are then constant before entry and continuous at it.

Figure 8.3 runs the clock of Figure 8.2 from the start of the tower to the end of stage 3. At each stage boundary the child parks and becomes the parent, the frame gains a block for a new child, and the new row is held at its entry value back to time 0.

![An animation of a time axis split into stages 0 to 3, with a vertical line marked now moving to the right and fading out everything after it. Rows for the base and layers 1 to 4 appear one per stage, each thick from its entry to now and dotted before it, with open circles where layers park and arrows from every row to the newest one. On the right a column of blocks for the state gains one block per stage, with phase bars from 20,489,601 to 5,243,033,601 coefficients and a real dimension that ends at 5,611,731,238.](assets/ch08-stage-by-stage.gif "The tower state through stages 0 to 3, on the schematic times of Figure 8.2, with β = 1/80, 1/80, 1/160 and 1/320 for layers 1 to 4. At each stage boundary the frame index k goes up by one and the state gains the block of the new child, so its real dimension grows from 20,489,611 to 40,979,220, 368,697,629 and 5,611,731,238. Everything after the present is faded, because the right side of the tower equation reads only the path up to now.")

The tower equation is built to reproduce the tower exactly, not to approximate it. `BoussinesqBlowup.Evolution.Tower.history_fields` (`BoussinesqBlowup/Original/Evolution/HistoryDict.lean`) states this. Suppose a path of states agrees on $[0,t_0]$ with the record of a tower, in its stirrer angle, its base vorticity, its phase jets and its propagators, and suppose each recorded layer is the layer of the recipe. Then for every layer below the child, and every time from its entry to $t_0$, the layer that `fieldOf` computes from the path is the recorded layer. The background computed from the path, with the stirrer added at rate $\psi'$, is the recorded background.

## Equations with memory

::: plain
An ordinary differential equation whose right side depends on the past is called a Volterra equation. Picard's method still works for it, provided the right side is Lipschitz in the past path and bounded. Two theorems give local existence and uniqueness, and the tower field is shown to satisfy their hypotheses on a region where every matrix is invertible and every wave vector is nonzero.
:::

The kit works in any normed space, with a field $G(t,f)$ that takes a time and a whole path. A path $f$ is admissible, [[BoussinesqBlowup.Kit.VolterraAdm]], when it equals a given history $h$ on $[a,t_0]$, is continuous on $[a,T]$ and stays in a set $S$ on $[t_0,T]$. The field is a {{c08.volterrafield}}, [[BoussinesqBlowup.Kit.IsVolterraField]] with constants $L$ and $M$, when for admissible paths

$$
\sup_{s\in[t_0,t]}\|f(s)-g(s)\|\le C\ \Longrightarrow\ \|G(t,f)-G(t,g)\|\le LC,\qquad \|G(t,f)\|\le M, \tag{8.6}
$$

and $t\mapsto G(t,f)$ is continuous. The Lipschitz condition compares paths only on $[t_0,t]$. Two paths that agree up to time $t$ get the same value at $t$, whatever they do later. This is how the definition says that the field sees the past and not the future.

Local existence, [[BoussinesqBlowup.Kit.volterra_exists_local]], asks for a field of this kind on the closed ball of radius $r$ around $h(t_0)$, with $M(T-t_0)\le r$ and $L(T-t_0)<1$. It returns an admissible path with $f'(t)=G(t,f)$ on $[t_0,T]$. The first condition keeps a path that moves at speed at most $M$ inside the ball, and the second makes the Picard map a contraction in the supremum norm. With illustrative constants $L=50$, $M=200$ and $r=1$ the conditions allow an interval of length $0.005$.

Uniqueness, [[BoussinesqBlowup.Evolution.Tower.volterra_unique_of_Ioo]], needs only the Lipschitz half of (8.6). Two admissible solutions with the same history, each solving the equation on the open interval $(t_0,T)$, agree on all of $[a,T]$.

The tower field meets these hypotheses on a region of states, `BoussinesqBlowup.Evolution.Tower.Region` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`). For constants $R$, γ and $c$ and radii $r_0$ it asks:

- The stirrer angle, the base vorticity and every phase polynomial have size at most $R$.
- Every Jacobian $Y$ is invertible with $\|Y\|$ and $\|Y^{-1}\|$ at most γ, and also at most $\gamma_L=\sqrt{r_0/(2\ell)}$, with ℓ the envelope radius of the layer.
- Every amplitude propagator $\hat Y$ is invertible with $\|\hat Y\|$ and $\|\hat Y^{-1}\|$ at most $R$.
- Every wave vector, the linear part of a phase, has length at least $c$, and for every layer below the child the phase gradient has squared length at least $c$ on the disc of radius $r_0$.

Each condition answers a division or a support question somewhere in the field. The propagators (8.1) invert $Y$ and $\hat Y$. The bound $\gamma_L$ makes every two-time flow (8.1) have norm at most $\gamma_L^2=r_0/(2\ell)$, so it carries the envelope disc of radius ℓ into the disc of radius $r_0/2$. The coefficient $a$ of (7.6) divides by $|\xi|^2$. The realized layer needs a phase whose gradient does not vanish on its envelope, or the plane wave picture breaks down.

`BoussinesqBlowup.Evolution.Tower.tower_field` (`BoussinesqBlowup/Original/Evolution/Tower.lean`) is the statement that the tower field is a Volterra field on this region. It uses one outside input, the potential theory of the plane that turns vorticity into velocity, bundled as [[BoussinesqBlowup.PotentialTheoryR2]]: the Newtonian potential, Schauder and interior estimates, Weyl's lemma and a Sobolev embedding. The proof takes this input from [[BoussinesqBlowup.Lit.potential_theory_R2]], so it is not a hypothesis of the theorem. For a frame whose constants pass the checks of `BoussinesqBlowup.Evolution.Tower.FrameOK` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`), and a history that stays in the region, has every layer entered by $t_0$ and has every flat value between 1 and $R$, the last two being `BoussinesqBlowup.Evolution.Tower.HistOK` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`), the theorem proves two things. There is a radius $R_J$ such that along every admissible path the site gradients $J(t)$ stay in the ball of radius $R_J$. And for every pair of constants $L_\varphi$, $M_\varphi$ there are $L$ and $M$ such that for every steering law continuous, bounded by $M_\varphi$ and $L_\varphi$-Lipschitz on the region times that ball, which is `BoussinesqBlowup.Evolution.Tower.LawReg` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`), the field $G$ is a Volterra field with constants $L$ and $M$.

The order of the quantifiers matters. The radius $R_J$ is fixed by the frame before any law is chosen, so a law only has to behave well on a ball of gradients known in advance, and the constants of the field depend on the law only through $L_\varphi$ and $M_\varphi$. The estimates behind it are `BoussinesqBlowup.Evolution.Tower.tower_layers_reg` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`) and `BoussinesqBlowup.Evolution.Tower.tower_layers_lip` (`BoussinesqBlowup/Original/Evolution/Tower.lean`). Along admissible paths they bound every background, its Taylor coefficients at the origin up to the degree of the layer it carries, and the site gradients. When two paths differ by at most $C$, they bound by $\Lambda C$ how far all of these move. One clause of the first is worth singling out. A background's flat value is read at its entry time, which lies in the history, so every admissible path gives the same flat values. That is why the region needs no condition on them.

With these constants the stage itself is continued step by step by `BoussinesqBlowup.Evolution.Tower.local_step` (`BoussinesqBlowup/Original/Evolution/LocalStep.lean`). It fixes one step length for the frame, $\delta=\min\big(r/(M+1),\,1/(2(L+1)),\,r/2\big)$, and extends a partial run of the stage by any requested amount up to δ. It falls short of the request only at the three times where the stage law changes phase, `BoussinesqBlowup.Evolution.Tower.SwitchAt` (`BoussinesqBlowup/Original/Evolution/StageLaws/StageLaw/Regularity.lean`): the start of the manoeuvre, the crossing and the end of the hump. The step needs facts about the run so far, above all that it stays well inside the region, and those facts are where the analysis of the stage goes. Theorem H in [Climbing the staircase](#/chapter/climbing-the-staircase) repeats the step and keeps the facts true with the bootstrap of Theorem R.

## Invisible steering

::: plain
The stirrer is part of every background, so it could enter the layer recipe in two ways, through the kinematics and through the background velocity used in the error terms. The second way turns out to be empty. With the kinematic data fixed, adding the stirrer to the background changes no piece of any layer.
:::

The recipe of chapter 07 takes a `RecipeKin`, which bundles the kinematic objects with the proofs that they solve their equations. The tower cannot supply those proofs in advance, since the kinematic objects are the unknowns. So it uses a copy of the recipe that takes bare data. A [[BoussinesqBlowup.Evolution.KinData]] is just a phase path and two propagator families, and a {{c08.rawpiece}}, `BoussinesqBlowup.Evolution.Raw.piece` (`BoussinesqBlowup/Original/Layer/Regularity/RawRecipe.lean`), is a piece of the recipe computed from such data. The lemma `BoussinesqBlowup.Evolution.pieceFam_kd` (`BoussinesqBlowup/Original/Layer/Regularity/RawRecipe.lean`) shows that when the data do come from a `RecipeKin`, the raw pieces are the pieces of chapter 07, so nothing proved there is lost.

Now take two backgrounds $B$ and $B'$ with the same entry time and temperature, and suppose $B'$ is $B$ with a stirrer added, velocity $a(s)\nabla^\perp H$ and vorticity $a(s)\Delta H$ for some rate $a$. `BoussinesqBlowup.Evolution.steering_invisible` (`BoussinesqBlowup/Original/Layer/Regularity/RawCongr.lean`) proves that for the same kinematic data every raw piece is the same, and so are the layer's temperature, vorticity and velocity.

```lean
-- from BoussinesqBlowup.Original.Layer.Regularity.RawCongr
theorem steering_invisible (Pr : Profiles) (p : LayerParams) (κ Nprev : ℝ) (B B' : Background) (D : KinData p.M)
    (a : ℝ → ℝ) (htIn : B.tIn = B'.tIn)
    (hTh : ∀ s, B.Th s = B'.Th s) (hU : ∀ s x, B'.U s x = B.U s x + a s • perpGrad Pr.H x)
    (hOm : ∀ s x, B'.Om s x = B.Om s x + a s * lap Pr.H x)
    (hsm : ∀ s, ContDiff ℝ ∞ (B.U s) ∧ ContDiff ℝ ∞ (B.Om s)) :
    (∀ j, Raw.piece Pr p B κ D Nprev j = Raw.piece Pr p B' κ D Nprev j) ∧
...
```

The reason is visible in what the recipe reads from the background. It reads the temperature, which is unchanged, and through it the gradient $G$, the flat value $A_{\rm flat}$ and the scales σ and ν. It reads the velocity only through its Taylor polynomial at the origin with the linear part removed, the term that transports the envelope beyond the linear flow, and the stirrer is exactly linear near the origin, so that polynomial is unchanged. It reads the vorticity only through its gradient, and the stirrer's vorticity is the constant $2a$ near the origin. Both facts about the stirrer come from `steering_invisible_aux_jets`. On the disc of radius 2 its velocity is exactly $a\,x^\perp$ and its vorticity exactly $2a$, so every Taylor polynomial of the first at the origin is its linear part and every Taylor polynomial of the second is a constant. From there the congruence runs through every error term, every Duhamel integral and the mean zero correction.

The tower uses the lemma for one precise purpose. `fieldOf` builds each layer on `bg0`, the sum of the layers below it without the stirrer. The recorded tower has its layers built on the true backgrounds, stirrer included, and `history_fields` has to match the two. `BoussinesqBlowup.Evolution.steering_invisible` (`BoussinesqBlowup/Original/Layer/Regularity/RawCongr.lean`) is the step that says they are the same layer.

The consequence is structural. The stirrer reaches a layer only through the layer's kinematic data, which is in the state. The steering law can be designed after the recipe is fixed, and the recipe does not need to know it exists. In the tower equation (8.5) the stirrer appears in exactly two places, in the transport of the phase and in the linear flow of the Jacobian, both through $U_{\rm full}$.

## Parity

::: plain
Every layer is odd in its temperature and velocity and even in its vorticity. The stirrer is odd too. So the velocity of the whole flow vanishes at the origin at every time, the origin never moves, and the gradients read there always refer to the same fluid point.
:::

The {{c08.parity}} of chapter 07 is a hypothesis of each layer: the background velocity and temperature are odd, and the phase is odd. `BoussinesqBlowup.Evolution.layer_parity` (`BoussinesqBlowup/Original/Evolution/Parity.lean`) draws the conclusion for one layer. At every time of its stage the layer's temperature is odd, its vorticity is even and its velocity is odd. The background's vorticity is even because it is the curl of its odd velocity, and the curl of an odd field is even. The layer's velocity is odd because it comes from the layer's even vorticity by the Biot-Savart law.

In the tower the symmetry has to be carried along the solution, because the phases are unknowns. `BoussinesqBlowup.Evolution.Tower.solution_site_stagnation` (`BoussinesqBlowup/Original/Evolution/Parity.lean`) does this. It asks for a path whose phases solve the first law of (8.5) during the stage and are odd on the history before it, and it proves three things at once. Every phase stays odd for the whole stage. The full velocity $U_{\rm full}(n)$ vanishes at the origin for every layer $n$ of the frame and every time of the stage, so the origin is a stagnation point of every flow a layer feels. And every layer, the base included, has odd temperature, even vorticity and odd velocity. The argument is an induction up the tower. An odd phase transported by an odd velocity stays odd, the recipe turns an odd phase on an odd background into an odd layer, and a sum of odd layers plus the odd stirrer is an odd background for the next.

The origin is where every reading in the proof is taken. The site gradients, the flat value, the wave vectors and the coefficients $a$ and $b$ are all values at $x=0$. If the origin drifted, the point where the layers are read would drift with it, and the readings of one stage would not describe the same fluid particle as the next. Parity pins it without any control.

The symmetry also shrinks the phase. An odd polynomial has only odd degree terms. Of the $20{,}489{,}601$ coefficients of a degree 6400 phase, the $3201^2=10{,}246{,}401$ of even degree stay zero along every solution. The state keeps them anyway, since the type does not know about the symmetry.

## Steering laws

::: plain
A steering law chooses the stirring rate from the time, the state and the site gradients. The basic law holds the direction of the parent's wave vector still against the shear of the older layers. The stage law adds the manoeuvre of chapter 05 on top of it, in four phases: wait, ramp and coast, over-tilt, and hold.
:::

A {{c08.steeringlaw}} is a function of the time, the state and the list of site gradients, `BoussinesqBlowup.Evolution.Tower.SteeringLaw` (`BoussinesqBlowup/Original/Evolution/Tower/Layers.lean`), and the stirring rate is its value along the solution. The basic law is `BoussinesqBlowup.Evolution.Tower.lawW` (`BoussinesqBlowup/Original/Evolution/StageLaws/Laws/Regularity.lean`). With η the wave vector of the parent, which is `BoussinesqBlowup.Evolution.Tower.parentXi` (`BoussinesqBlowup/Original/Evolution/StageLaws/Laws/Regularity.lean`), and $S$ the sum of the site gradients of the layers older than the parent, which is `BoussinesqBlowup.Evolution.Tower.sumOlder` (`BoussinesqBlowup/Original/Evolution/StageLaws/Laws/Regularity.lean`), it sets

$$
\psi'=\frac{\langle\eta,S\,\eta^\perp\rangle}{|\eta|^2}. \tag{8.7}
$$

A short computation shows what (8.7) does. The parent's background is exactly the older layers plus the stirrer, so its velocity gradient at the origin is $D=\psi'Q+S$, with $Q$ the rotation by a right angle, and its wave vector obeys $\eta'=-D^{\mathsf T}\eta$. The angle of η then turns at the rate $\langle\eta^\perp,\eta'\rangle/|\eta|^2=\psi'-\langle\eta,S\eta^\perp\rangle/|\eta|^2$. The law (8.7) makes this zero. Under `lawW` the parent's wave direction does not turn at all, whatever the older layers do. In the base stage, where the parent is the base itself, the sum of older layers is empty and the law is zero, which matches the requirement of `BaseOK` that ψ stays at zero while layer 1 grows freely.

The law of a stage is `BoussinesqBlowup.Evolution.Tower.lawU`, and `BoussinesqBlowup.Evolution.Tower.lawU_eq_on_phases` (both in `BoussinesqBlowup/Original/Evolution/StageLaws/StageLaw/Phases.lean`) splits it into four time intervals. It uses the data of a [[BoussinesqBlowup.Evolution.Tower.PhaseData]]: the tilt size $\psi_0$, the slow rate ϖ, the start of the manoeuvre, the crossing time, the initial slope σ of the hump and the hump length $D_{\rm land}$, which is the landing parameter of the next chapter. With slow time $s=\varpi(t-t_{\rm man})$,

- Before the manoeuvre starts, `lawU` equals `lawW`, and the child grows while the parent is held still.
- Between the start and the crossing it is `BoussinesqBlowup.Evolution.Tower.lawO` (`BoussinesqBlowup/Original/Evolution/StageLaws/StageLaw/Phases.lean`), which adds $\varpi\psi_0\,\mathrm{flatStep}'(s)$ to `lawW`. The step [[BoussinesqBlowup.flatStep]] rises from 0 to 1 on $0\le s\le1$, and the crossing comes at slow time at least 1, so this phase turns the parent smoothly through the angle $\psi_0$ and then coasts.
- From the crossing for a time $D_{\rm land}/\varpi$ it is `BoussinesqBlowup.Evolution.Tower.lawV` (`BoussinesqBlowup/Original/Evolution/StageLaws/Laws/Regularity.lean`), the over-tilt control [[BoussinesqBlowup.ReducedSystem.flatOverTiltControl]] with its hump.
- After that it is `BoussinesqBlowup.Evolution.Tower.lawH` (`BoussinesqBlowup/Original/Evolution/StageLaws/Laws/Regularity.lean`), the hold control [[BoussinesqBlowup.holdControl]], which keeps the torque at zero.

These are the controls of [One stage as an ordinary differential equation](#/chapter/one-stage-as-an-ordinary-differential-equation), now acting on the tower. The last two phases feed back on the tilt coordinate of the child relative to the parent,

$$
C=\psi_0\,\frac{\langle\xi,\eta\rangle}{\langle\xi^\perp,\eta\rangle}, \tag{8.8}
$$

with ξ the child's wave vector. This is `BoussinesqBlowup.Evolution.Tower.Cof` (`BoussinesqBlowup/Original/Evolution/StageLaws/Laws/Regularity.lean`), the first of the four reduced numbers of chapter 05 read off the tower, and the law uses it clamped to a fixed interval, with the denominator kept above a floor, by `BoussinesqBlowup.Evolution.Tower.clampC` (`BoussinesqBlowup/Original/Evolution/StageLaws/Laws/Regularity.lean`). The other three reduced numbers, and the estimates that tie the tower to the reduced equation, are the reduced state of the next chapter. The feedback term needs $C'$, and $C'$ involves the stirring rate, which is what the law is computing. The circle is broken by one more cancellation. `BoussinesqBlowup.Evolution.Tower.Cof_deriv_along` (`BoussinesqBlowup/Original/Evolution/StageLaws/LocalStepCore.lean`) proves that along a solution $C'$ equals an expression `BoussinesqBlowup.Evolution.Tower.Cdot` (`BoussinesqBlowup/Original/Evolution/StageLaws/Laws/Regularity.lean`) of the state and the site gradients alone. [[BoussinesqBlowup.Evolution.Tower.Cdot_rigid]] shows why no rate is needed: adding a rigid rotation $a\,x^\perp$ to both velocity gradients leaves that expression unchanged, since turning both wave vectors by the same angle changes neither $\langle\xi,\eta\rangle$ nor $\langle\xi^\perp,\eta\rangle$.

`BoussinesqBlowup.Evolution.Tower.lawU_reg` (`BoussinesqBlowup/Original/Evolution/StageLaws/StageLaw/Regularity.lean`) proves that `lawU` meets the regularity that `tower_field` asks of a law, uniformly over a box of phase data. So the Volterra kit applies to the stage law, and one stage of the tower is one solution of the tower equation. What remains is to choose the phase data so that the stage lands and to show that the solution stays in the region long enough. [Climbing the staircase](#/chapter/climbing-the-staircase) does both, with the landing parameter $D_{\rm land}$ as the free choice.
