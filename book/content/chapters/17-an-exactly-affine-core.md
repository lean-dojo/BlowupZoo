---
number: 17
slug: an-exactly-affine-core
title: An exactly affine core
summary: The third theorem starts from one explicit temperature, a sine layering cut off to a disc, with the fluid at rest. A force first replaces the sine by a profile that is exactly linear near the origin. From then on every field is exactly affine on a small core, the equations there reduce to a closed matrix ordinary differential equation, and each new layer is a plane wave that grows, is steered and lands. The frequencies climb as a tower of powers, and the cascade lemma says the assembled fields stay exactly affine on the core while the force each layer adds is tiny.
phases: [affine-core]
---

::: plain
The first two theorems of the book start from a temperature built for the purpose. The third one starts from a temperature anyone can write down: horizontal bands of warm and cold fluid, warm below and cold above, with the fluid at rest. Near the centre these bands are almost a straight ramp, and the proof makes them exactly a straight ramp on a small disc. On such a disc the fluid equations turn into a handful of ordinary equations for a few numbers, which can be solved exactly, and the whole blowup is steered through them.
:::

The second Boussinesq theorem of the Lean development [@fluid_lean] is [[forced_boussinesq_affine_core_blowup]], which proves the proposition [[AffineCore.External.Theorem1]]. [What is proved](#/chapter/what-is-proved) states it next to the other two. Its data are fixed: for every amplitude $A_0\ge1$ and every radial cutoff $\chi_0$, the fluid starts at rest with the temperature

$$
\theta_{\mathrm{in}}(x)=-\frac{A_0}{N_0}\,\sin(N_0x_1)\,\chi_0(x),\qquad N_0=\Big\lceil \tfrac{\sqrt{A_0}}{2}\Big\rceil . \tag{17.1}
$$

The theorem gives a smooth force, supported in a fixed ball, and a classical solution from these data whose temperature gradient becomes unbounded at a finite time $T$. The same uniqueness clause as in the first theorem holds, among solutions that are only Lipschitz.

This theorem now carries the first one as well. Its library form, [[AffineCore.StaircaseBlowupStatement.proof]], is stated with the definitions of the planar statement at the buoyancy constant $1$. The default proof of `boussinesq_smooth_force_blowup` takes it at $A_0=1$ and one cutoff, drops the clauses that the planar statement does not ask for, and rescales the temperature to reach every $\kappa>0$, as [The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass/from-one-buoyancy-constant-to-all) explains.

The original planar proof of [The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass) tracks each stage through a reduced equation that nobody can solve by hand, and its windows are proved by the interval certificates of [Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel). The proof on the affine core takes another road. It keeps a small ball, the {{c17.affinecore}}, on which the temperature is exactly a linear function and the velocity exactly a linear map, at all times after the first. On that ball the Boussinesq system has no approximation left in it. It becomes a closed ordinary differential equation for one gradient vector and one strain matrix, and every stage can be analysed with constants that are letters rather than numbers. [Letters instead of numbers](#/chapter/letters-instead-of-numbers) describes how those letters are chosen.

The coordinates are numbered $x=(x_0,x_1)$ as in the Lean source, with $x_1$ vertical and $e_1$ the upward unit vector.

## The datum

::: plain
The starting temperature is a sine wave in the vertical direction, multiplied by a function that is one on a disc of radius two and vanishes far away. The frequency is chosen from the amplitude by a fixed rule. At the centre the temperature falls with height at a rate equal to the amplitude, so warm fluid sits under cold fluid.
:::

[[AffineCore.External.Theorem1]] quantifies over $A_0\ge1$ and over every $\chi_0$ that satisfies [[AffineCore.External.IsRadialCutoff]]: smooth, compactly supported, a function of $|x|$ only, and equal to $1$ on $|x|<2$. The datum and the zero velocity read as follows in Lean, with `x 1` the vertical coordinate.

```lean
-- from AffineCore.Statement.External
def datumN0 (A₀ : ℝ) : ℕ := ⌈Real.sqrt A₀ / 2⌉₊

def IsRadialCutoff (χ₀ : R2 → ℝ) : Prop :=
  ContDiff ℝ ∞ χ₀ ∧ HasCompactSupport χ₀ ∧ (∀ x y : R2, ‖x‖ = ‖y‖ → χ₀ x = χ₀ y) ∧
    ∀ x : R2, ‖x‖ < 2 → χ₀ x = 1

def thetaIn (A₀ : ℝ) (χ₀ : R2 → ℝ) (x : R2) : ℝ :=
  -(A₀ / (datumN0 A₀ : ℝ)) * Real.sin ((datumN0 A₀ : ℝ) * x 1) * χ₀ x

def uIn : R2 → R2 := fun _ ↦ 0
```

The frequency grows like the square root of the amplitude, so the amplitude of the sine grows only like $2\sqrt{A_0}$:

| $A_0$ | $N_0=\lceil\sqrt{A_0}/2\rceil$ | amplitude $A_0/N_0$ | slope at the origin |
| --- | --- | --- | --- |
| 1 | 1 | 1 | $-1$ |
| 16 | 2 | 8 | $-16$ |
| 100 | 5 | 20 | $-100$ |
| $10^6$ | 500 | 2000 | $-10^6$ |

The slope column is the same computation every time. The derivative of $\sin(N_0x_1)$ at $0$ is $N_0$, and $\chi_0=1$ near the origin, so $\nabla\theta_{\mathrm{in}}(0)=-A_0e_1$. The temperature falls with height at rate $A_0$. In the Boussinesq system the buoyancy $\theta e_1$ pushes warm fluid up, so this is the unstable arrangement, warm under cold. A perfectly horizontal layering at rest is still an equilibrium, because the pressure can balance buoyancy that depends on height alone. What breaks the balance is a tilt, and the proof will add tilted layers on purpose, one at a time.

Near the origin the datum is close to the linear function $-A_0x_1$, but not equal to it. At $N_0x_1=1/2$ the sine is $\sin(1/2)=0.4794$, which is 4% below $1/2$. At $A_0=1$ the gap $|\theta_{\mathrm{in}}+A_0x_1|$ along the vertical axis is $3.3\times10^{-4}$ at $x_1=1/8$ and $2.6\times10^{-3}$ at $x_1=1/4$. These are small, and they are not zero, and the construction needs zero.

## Swapping the sine for a profile

::: plain
During the first unit of time, a force slowly replaces the sine in the starting temperature by another wave profile that is exactly a straight line near zero. The fluid is not stirred yet. At time one the swap is complete, and near the centre the temperature is now exactly a straight ramp.
:::

The design parameters include a profile $F$, and the admissible range asks that $F$ be smooth, odd, $2\pi$ periodic and equal to $s$ for $|s|\le s_0$ (the field `F_linear` of [[AffineCore.DesignParams.Admissible]]). The witness of the next chapter takes $s_0=1/2$ and

$$
F_W(s)=\arctan\!\Big(\frac{\sin s}{\cos s}\Big)\;\eta_{\mathrm{st}}(4\cos s-2),
$$

with $\eta_{\mathrm{st}}$ the smooth step of Mathlib, `Real.smoothTransition`, which is $0$ below $0$ and $1$ above $1$. Where $4\cos s-2\ge1$, that is for $|s|\le\arccos(3/4)=0.7227$, the step is $1$ and $F_W(s)=s$ exactly. Where $\cos s\le1/2$ the step is $0$ and $F_W$ vanishes, so the jumps of the arctangent at $\pm\pi/2$ never show.

The base temperature swaps one profile for the other with a smooth step $\eta$ in time. [[AffineCore.Fields.baseTheta]] is the profile form, turned by the stirring direction $\hat e_0(t)$, plus a correction that is the full difference to the datum at $t=0$ and nothing after $t=1$. The stream function of the base is the stirring rate times a fixed function $H$.

```lean
-- from AffineCore.Cascade.Statement.LayerFields
@[expose]
def baseTheta0 (P : DesignParams) (S : SkeletonReadout) (t : ℝ) (x : R2) : ℝ :=
  -(P.A0 / P.N0) * P.F (P.N0 * inner ℝ (S.ehat 0 t) x) * P.chi0 x

@[expose]
def baseTheta0Sharp (P : DesignParams) (x : R2) : ℝ :=
  -(P.A0 / P.N0) * P.F (P.N0 * x 1) * P.chi0 x

@[expose]
def baseTheta (P : DesignParams) (S : SkeletonReadout) (t : ℝ) (x : R2) : ℝ :=
  baseTheta0 P S t x + (1 - P.eta t) * (thetaIn P.A0 P.chi0 x - baseTheta0Sharp P x)

@[expose]
def basePsi (P : DesignParams) (S : SkeletonReadout) (t : ℝ) (x : R2) : ℝ :=
  S.psidot t * P.H x
```

Five Lean propositions list what this base does. [[AffineCore.Assembly.BaseProfileSwap]] says that the base temperature equals $\theta_{\mathrm{in}}$ at $t=0$, is odd and supported in the ball of radius $R_0$, equals $\eta\,\theta^\sharp+(1-\eta)\,\theta_{\mathrm{in}}$ for $t\le1$, and equals the profile form for $t\ge1$. It also says that the stream function vanishes for $t\le1$, so nothing moves during the swap. [[AffineCore.Assembly.BaseTemperatureForce]] names the price. The temperature force of the base is $\eta'(t)\,(\theta^\sharp-\theta_{\mathrm{in}})$, which is odd, supported in the ball, and zero once $t>1$. The swap is paid for entirely by the force, and only during the first unit of time.

After $t=1$ the base is $-(A_0/N_0)\,F(N_0\langle\hat e_0(t),x\rangle)\,\chi_0(x)$. On the ball of radius $2$ the cutoff is $1$, and inside the strip $|N_0\langle\hat e_0,x\rangle|<s_0$ the profile is linear, so there the base is exactly $-A_0\langle\hat e_0(t),x\rangle$.

![The datum at A0 = 1, the cores, the witness profile and the error of the datum from its linear part](assets/ch17-affine-core.png "Left: the datum at A0 = N0 = 1 with the witness cutoff, which is 1 inside radius 2 and vanishes beyond radius 3, and, in the inset, the first tube of radius 1/8 and the ball of radius 1/4 that holds every later core. Top right: sin s against the witness profile FW, which equals s on the shaded interval |s| <= s0 = 1/2 and beyond it. Bottom right: the distance |theta_in + A0 x1| of the datum from its linear part along the vertical axis, on a log scale. After the swap this distance is exactly zero inside radius 1/4.")

[Figure 17.1](#/chapter/an-exactly-affine-core/figure-ch17-affine-core) shows the witness at $A_0=1$. The inset marks the first tube, of radius $\ell_1=s_0/(C_{\mathrm{cell}}N_0)=1/8$, and the ball of radius $1/4$ that contains every later core. The bottom right panel is the error the force removes during the first unit of time.

## A rigid rotation on the core

::: plain
After time one the fluid is stirred by turning it like a solid disc near the centre, at a speed the proof chooses. A straight temperature ramp carried by a solid rotation stays a straight ramp and simply turns. The ramp's direction therefore follows the stirring angle, and nothing else about it changes.
:::

The field `H_core` of the admissible range asks $H(x)=|x|^2/2$ on $|x|<R_0+1$. The velocity of the base is the rotated gradient of $\dot\psi(t)H$, so on that ball

$$
u_{\mathrm{base}}=\dot\psi\,\nabla^\perp\tfrac{|x|^2}{2}=\dot\psi\,(-x_1,\;x_0)=\dot\psi\,Rx,\qquad
R=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad \omega_{\mathrm{base}}=2\dot\psi .
$$

$R$ is [[AffineCore.Mat2.rotGen]], the generator of rotations, and the base is a solid rotation with angular speed $\dot\psi$. [[AffineCore.Assembly.BaseRigidRotation]] records $u=\dot\psi Rx$ and $\omega=2\dot\psi$ on the ball of radius $R_0+1$.

The stirring direction is $\hat e_0(t)=(-\sin\psi,\cos\psi)$, the vector $e_1$ turned counterclockwise by the angle $\psi(t)$. A linear temperature $\theta=-A_0\langle\hat e_0,x\rangle$ is carried exactly by the rotation. Its time derivative is $-A_0\dot\psi\langle R\hat e_0,x\rangle$, since $\hat e_0'=\dot\psi R\hat e_0$. Its advection is $\langle\dot\psi Rx,\,-A_0\hat e_0\rangle=A_0\dot\psi\langle x,R\hat e_0\rangle$, because $R$ is antisymmetric. The two cancel, so $\partial_t\theta+u\cdot\nabla\theta=0$ on the core with no force at all. The rotation is chosen by the protocol through $\dot\psi$, and the vorticity equation of the base, which needs a torque to change $\dot\psi$, is balanced by the force.

[[AffineCore.Assembly.BaseLinearAtOrigin]] puts these facts in the form the later layers use: the derivatives at the origin, and the exact linear formula on the ball of radius $2$ intersected with the base strip.

```lean
-- from AffineCore.Assembly.Statement.Base
def BaseLinearAtOrigin (P : DesignParams) (S : SkeletonReadout) : Prop :=
  (∀ t ∈ Ico 0 S.Tstar,
    HasFDerivAt (Fields.baseTheta P S t) (innerSL ℝ ((-P.A0) • S.ehat 0 t)) 0 ∧
    HasFDerivAt (Fields.baseU P S t) (S.psidot t • Mat2.rotGen) 0) ∧
  (∀ t ∈ Ico 0 S.Tstar, 1 ≤ t →
    ∀ x ∈ Metric.ball (0 : R2) 2 ∩ TwoScale.cell P.N0 (S.ehat 0 t) P.s0,
      Fields.baseTheta P S t x = -(P.A0 * inner ℝ (S.ehat 0 t) x))
```

At $A_0=1$ the base strip $|N_0\langle\hat e_0,x\rangle|<1/2$ has half width $1/2$. The ball of radius $1/4$ that holds every core lies inside it for every stirring angle.

## Plane waves on an affine background

::: plain
Take a background in which the temperature is a straight ramp and the velocity is a linear map, and add a single plane wave of temperature and vorticity. The wave does not push itself around, because its own velocity runs along its crests. What remains is a linear effect of the background on the wave, and it is captured exactly by three ordinary differential equations for the wave's direction and its two amplitudes.
:::

Let the background be $\theta=\langle G,x\rangle$ and $u=Dx$ with $\operatorname{tr}D=0$. Add a plane wave with wave vector $\xi$:

$$
\vartheta=\Theta\sin\langle\xi,x\rangle,\qquad \varpi=\Omega\cos\langle\xi,x\rangle,\qquad
v=\frac{\Omega\sin\langle\xi,x\rangle}{|\xi|^2}\,\xi^\perp ,
$$

where $\xi^\perp=(-\xi_1,\xi_0)$ and $v$ is the rotated gradient of the stream function $-\Omega|\xi|^{-2}\cos\langle\xi,x\rangle$. The velocity of the wave is parallel to $\xi^\perp$, while the gradients of $\vartheta$ and $\varpi$ are parallel to $\xi$, so $v\cdot\nabla\vartheta=0$ and $v\cdot\nabla\varpi=0$. The quadratic self-interaction of the wave vanishes identically.

The rest is linear. The background flow carries the wave, the wave velocity carries the background temperature, and the horizontal derivative of temperature makes vorticity. Written out for the wave, that linear system holds exactly when the wave vector and the amplitudes follow the {{c17.affinelaws}}:

$$
\xi'=-D^{\mathsf T}\xi,\qquad
\Theta'=-\frac{\Omega\,\langle\xi^\perp,G\rangle}{|\xi|^2},\qquad
\Omega'=\xi_0\,\Theta . \tag{17.2}
$$

Plane waves on linear flows are the classical exact solutions of Craik and Criminale [@craik1986], and (17.2) is their Boussinesq form.

The Lean proof never treats a free wave. It writes the laws (17.2) straight into the stage equations below, once for each layer, with the gradient and strain of the older layers as $G$ and $D$, and it proves them along the solutions of those equations. So the computation above serves here as the explanation of the stage equations, and the proof of [[AffineCore.External.Theorem1]] works with the stage equations directly.

A worked case shows where growth comes from. Take $D=0$ and $G=-A_0e_1$, the base at rest, and a wave vector $\xi=N(\sin s,\cos s)$ tilted by the angle $s$ from the vertical. Then $\langle\xi^\perp,G\rangle=-A_0\xi_0$, the laws give $\Theta'=A_0\sin s\,\Omega/N$ and $\Omega'=N\sin s\,\Theta$, and so

$$
\Theta''=A_0\sin^2\!s\;\Theta,\qquad \text{growth rate } \sqrt{A_0}\,\sin s .
$$

A horizontal layering, $s=0$, does not grow, which is the equilibrium of the previous section. Any tilt makes the layering unstable. The witness uses the tilt $s_*=1/3600$, so at $A_0=1$ the rate is $\sin(1/3600)=2.78\times10^{-4}$, slow and entirely explicit.

## Two scales and nested cores

::: plain
A real layer cannot be an infinite plane wave, because the fluid must stay in a bounded region. Each layer is a plane wave with a fine vertical wavelength, cut off to a thin tube on a much larger scale. Near the centre of the tube, and within a fraction of one wavelength, the layer is exactly linear. Each new layer is far finer than the last, so its whole core fits inside the linear zone of every older layer.
:::

A layer lives on two scales. Its phase $s=N\langle\zeta,x\rangle$ runs at the high frequency $N$, and its envelope is a bump $f$ evaluated at $M^{-1}x/\ell$, a tube of size $\ell$ carried by the flow map $M$. The level zero term of a layer is $w\,\Theta\,F(s)\,f(\ell^{-1}a)$, [[AffineCore.TwoScale.V0]], evaluated at $s=N\langle\zeta,x\rangle$ and $a=M^{-1}x$ by [[AffineCore.CascadeClasses.natural]]. Three sets describe where the layer is simple.

```lean
-- from AffineCore.Design.Statement.TwoScale
@[expose]
def tube (Minv : Mat2) (ℓ : ℝ) : Set R2 := {x | ‖Minv x‖ ≤ ℓ}

@[expose]
def flatCore (Minv : Mat2) (ℓ : ℝ) : Set R2 := {x | ‖Minv x‖ < ℓ / 2}

@[expose]
def cell (Nm : ℝ) (ζ : R2) (s₀ : ℝ) : Set R2 := {x | |Nm * inner ℝ ζ x| < s₀}
```

On the flat core the bump is $1$ (the admissible bump equals $1$ on $|a|<1/2$), and in the cell the profile is linear. On their intersection the level zero term is exactly $w\Theta N\langle\zeta,x\rangle$, and its stream function has the exact shear velocity $(wBN^2|\zeta|^2\langle\hat\zeta,x\rangle)\,\hat\zeta^\perp$. [[AffineCore.TwoScale.LevelZeroShearStatement]] states both. A full layer is a sum of $J=2k+8$ levels, and the cascade lemma of the last section says the whole sum is exactly affine there.

The sizes are fixed by the schedule. The first tube has $\ell_1=s_0/(C_{\mathrm{cell}}N_0)$, which is $1/8$ for the witness ($s_0=1/2$, $C_{\mathrm{cell}}=4$, $N_0=1$). Later tubes have $\ell_{m+1}=N_m^{-3}$. The cell of layer $j$ is a strip of half width $s_0/(N_j|\zeta_j|)$ around a line through the origin. A core of layer $m$ is a ball of radius $K_m\ell_m$, where $K_m$ bounds the flow maps $M$ and $M^{-1}$. The nesting lemma is split into four Lean propositions. [[AffineCore.TwoScale.NestingTubeBallStatement]] puts the tube of layer $m$ inside the ball of radius $K_m\ell_m$. [[AffineCore.TwoScale.NestingRadiusStatement]] gives $K_m\ell_m\le1/4$ and $N_0K_m\ell_m<s_0$, which puts every core inside the base strip. [[AffineCore.TwoScale.NestingCoreStatement]] says that every later core fits inside the flat core and the cell of every earlier layer, and [[AffineCore.TwoScale.NestingBaseCellStatement]] puts every tube inside the ball of radius $1/4$ and inside the base strip for every unit vector $\hat e_0$.

```lean
-- from AffineCore.Design.Statement.TwoScale
def NestingCoreStatement : Prop :=
  ∀ W : LemmaSWindows, W.Valid → ∀ P : DesignParams, P.Admissible → ∀ (N1 : ℝ) (I : ℕ → Set ℝ)
    (M Minv : ℕ → ℝ → Mat2) (ζ : ℕ → ℝ → R2) (K σ : ℕ → ℝ),
    NestingData W P N1 I M Minv ζ K σ →
    ∀ m j : ℕ, 2 ≤ m → 1 ≤ j → j < m → ∀ t ∈ I m,
      Metric.closedBall (0 : R2) (K m * ell P N1 m)
        ⊆ flatCore (Minv j t) (ell P N1 j) ∩ cell (N P N1 j) (ζ j t) P.s0
```

The inclusion has a lot of room. For $j=1$ and $m=2$ the core radius is of order $N_1^{-3}$ times a power $N_1^{1/16}$ from $K_2$, while the cell of layer 1 is a strip of half width of order $N_1^{-1}$. The core is smaller than the strip by a factor near $N_1^{-2}$, and $N_1$ has millions of digits. The `NestingData` hypothesis bounds $K_m$ by $\sqrt{C_\Sigma}\,N_{m-1}^{1/16}$, and `NestingRadiusStatement` turns that into $K_m\ell_m\le\sqrt{C_\Sigma}\,N_{m-1}^{-47/16}\le\ell_1/2$ for $m\ge2$.

So on the $m$-th core every older layer is exactly linear, the base is exactly linear, and the rotation is exactly a rotation. The whole field there is an affine background.

## The stage equations

::: plain
On the core the temperature is a sum of straight ramps and the velocity a sum of linear maps, one from each layer and one from the rotation. Each layer is a plane wave on the background made by the layers below it. The rules of the previous sections then give an exact system of ordinary differential equations for the rotation angle and for each layer's flow map and two amplitudes.
:::

On the core the total temperature gradient $G$ and velocity gradient $D$ are sums over the layers planted so far. The base contributes $-A_0\hat e_0$ and $\dot\psi R$. Layer $i$ contributes $\rho_i\Theta_iN_i\zeta_i$ to the gradient and $\rho_i\Omega_i\,\hat e_i^\perp\otimes\hat e_i$ to the strain, where $\rho_i$ is its ramp in time, $\zeta_i$ its covector and $\hat e_i$ the unit vector along $\zeta_i$. The shear $\Omega\langle\hat e,x\rangle\hat e^\perp$ has vorticity exactly $\Omega$, so $\Omega_i$ is the vorticity of the layer on the core. The coefficients of each layer's laws read the gradient and strain of the layers below it.

```lean
-- from AffineCore.Design.Statement.Protocol.Readings
@[expose]
def Gbelow {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (j : ℕ) : R2 :=
  -(P.A0 • baseDir x) +
    ∑ i : Fin m, if i.val + 1 < j then (ramp eta P t i * x.Theta i * P.Nlay i) • zeta P x i else 0

@[expose]
def Dbelow {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (psidot : ℝ) (j : ℕ) : Mat2 :=
  psidot • Mat2.rotGen +
    ∑ i : Fin m, if i.val + 1 < j then
      (ramp eta P t i * x.Omega i) • Mat2.outer (Mat2.perp (ehat P x i)) (ehat P x i) else 0

@[expose]
def acoef {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m) (i : Fin m) : ℝ :=
  -(inner ℝ (Mat2.perp (zeta P x i)) (Gbelow eta P t x (i.val + 1))) / (P.Nlay i * ‖zeta P x i‖ ^ 2)

@[expose]
def bcoef {m : ℕ} (P : Planting m) (x : StageState m) (i : Fin m) : ℝ := P.Nlay i * (zeta P x i) 0
```

Layer $i$ reads `Gbelow` and `Dbelow` at $j=i+1$, whose sums keep exactly the layers planted before it. The state of a stage is the angle $\psi$ and, for each layer, a flow map $M_i$ and two amplitudes $\Theta_i,\Omega_i$. The covector is $\zeta_i=M_i^{-\mathsf T}p_i$ for a fixed unit vector $p_i$ chosen at planting. [[AffineCore.StageField.fieldWith]] is the vector field, with the control $u$ as the rate of $\psi$.

```lean
-- from AffineCore.Design.Statement.Protocol.StageField
def fieldWith {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (u : ℝ → StageState m → ℝ) (t : ℝ) (x : StageState m) :
    StageState m :=
  StageState.mk (u t x) (fun i ↦
    Layer.mk ((Readings.Dbelow eta P t x (u t x) (i.val + 1)).comp (x.M i))
      (Readings.acoef eta P t x i * x.Omega i) (Readings.bcoef P x i * x.Theta i))
```

The three lines of the layer are the laws (17.2) with $\xi=N_i\zeta_i$. From $M_i'=D M_i$ follows $\zeta_i'=-D^{\mathsf T}\zeta_i$, and [[AffineCore.Along.hasDerivAt_zeta]] proves it along any solution of the stage field, at every time where $M_i$ is invertible.

```lean
-- from AffineCore.Framework.ODE.Along
theorem hasDerivAt_zeta {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) {t : ℝ} (ht : t ∈ Ioo a b)
      (i : Fin m)
    (hdet : Mat2.det ((x t).M i) ≠ 0) :
    HasDerivAt (fun s ↦ Readings.zeta P (x s) i)
      (-(Mat2.transpose (Readings.Dbelow eta P t (x t) (u t (x t)) (i.val + 1)) (Readings.zeta P
        (x t) i))) t :=
```

The coefficient `acoef` is $-\langle\zeta^\perp,G\rangle/(N|\zeta|^2)$, and multiplying by $\Omega$ gives $-\Omega\langle\xi^\perp,G\rangle/|\xi|^2$. The coefficient `bcoef` is $N\zeta_0$, so $\Omega'=\xi_0\Theta$. This is the exact matrix ordinary differential equation of the {{c17.affinecore}}: finitely many real unknowns, no spatial variable, and no error term.

## One stage, integrated

::: plain
Each stage plants a new layer as a tiny tilted wave and lets it grow until its amplitude reaches a target. Then the stirring turns the layer back towards horizontal, and a final kick of adjustable strength stops its vorticity at the end of the stage. The strength of the kick is found as the first zero of an explicit function. The layer ends flat and still, and adds its gradient to the ramp that the next layer grows on.
:::

The {{c17.protocol}} runs the stages one after another. Stage $m$ receives its inputs from [[AffineCore.Protocol.scheduleOf]]: the tilt, the rate $\Gamma$, the steering rate $\Lambda$, the range $[0,\lambda_{\max}]$ of the kick, the frequency $N_m$, the seed, the target $N_m^{\beta-1}$ and the lengths of the blend and the steer. Its times come from [[AffineCore.Protocol.StageSetup]]:

- $t_{\mathrm{in}}$, the planting time. The first stage starts at $t=1$, when the swap is over.
- $t_a$, the first time the growing amplitude $-\Theta$ reaches the target ([[AffineCore.Protocol.StageSetup.ta]]).
- $t_1=t_a+1/\Gamma$, the end of the blend ([[AffineCore.Protocol.StageSetup.t1]]).
- $t_b=t_1+(1+1/\Lambda)/\Gamma$, the end of the steer ([[AffineCore.Protocol.StageSetup.tb]]).

The new layer is planted in its growing mode. With $a$ and $b$ the two coefficients, the pair $\Theta'=a\Omega$, $\Omega'=b\Theta$ grows at rate $\sqrt{ab}$ along $\Omega=\sqrt{b/a}\,\Theta$. [[AffineCore.Protocol.plantState]] plants exactly that direction, with the identity flow map, $\Theta$ equal to the seed and $\Omega$ equal to $u^*$ times the seed, where $u^*=\sqrt{b/a}$ is [[AffineCore.Readings.ustar]].

```lean
-- from AffineCore.Design.Statement.Protocol.Protocol
def plantState (pr : SteerProfiles) {m : ℕ} (inp : StageInputs) (P : Planting (m + 1)) (tin : ℝ) (x : StageState m) :
    StageState (m + 1) :=
  let pre : StageState (m + 1) := x.plant (Layer.mk (ContinuousLinearMap.id ℝ R2) inp.seed 0)
  let us : ℝ := Readings.ustar pr.eta P tin pre (Fin.last m)
  x.plant (Layer.mk (ContinuousLinearMap.id ℝ R2) inp.seed (us * inp.seed))
```

The seed is $-N_m^{-(k_m+6)}$ ([[AffineCore.thetaSeed]]) and the target is $N_m^{-7/8}$. Growth from one to the other takes the log gain $(k_m+6-7/8)\log N_m=(k_m+5+1/8)\log N_m$, which is [[AffineCore.logGain]]. In the first stage the tilt is $s_*$, $\Gamma=\sqrt{A_0}\sin s_*$, and $\sqrt{ab}=\Gamma$, so the clock $\tau=\Gamma(t-t_{\mathrm{in}})$ counts growth in e-folds.

During the steer the control turns the covector back towards vertical. [[AffineCore.StageField.Zsteer]] prescribes the horizontal component of $\zeta$: its value at $t_1$ times $1-\eta(\Gamma(t-t_1))$, minus a kick $\lambda\,|\zeta(t_1)|\,\eta_2(\Lambda(\Gamma(t-t_1)-1))$ in the last $1/\Lambda$ of the clock, with $\eta_2$ a bump of mass $1$. The control that realises this prescription is [[AffineCore.StageField.control]]. The kick strength $\lambda$ is free. The {{c17.landingroot}} is the least $\lambda\in[0,\lambda_{\max}]$ at which the vorticity of the new layer vanishes at $t_b$:

$$
\mathcal L(\lambda)=\Omega_m(t_b;\lambda),\qquad \lambda_m=\min\{\lambda\in[0,\lambda_{\max}] : \mathcal L(\lambda)=0\}.
$$

These are [[AffineCore.Protocol.StageSetup.landing]] and [[AffineCore.Protocol.StageSetup.lam]]. The trajectory of the stage is the one with $\lambda=\lambda_m$. If any step fails (the flow leaves its open set, the target is never hit, or the landing function has no zero) the definitions fall back to a default, and [[AffineCore.Protocol.StageSetup.NoDefault]] is the proposition that no step fails.

For the first stage the whole system reduces to two lines. The sums in `Gbelow` and `Dbelow` are empty, so $a=A_0\sin s_*/N$ and $b=N\zeta_0$. With $y=\sqrt{A_0}\,\Omega/N$ and $r=\zeta_0/\sin s_*$ the stage becomes

$$
\frac{d\Theta}{d\tau}=y,\qquad \frac{dy}{d\tau}=r(\tau)\,\Theta ,
$$

with $r=1$ during growth and blend, and $r$ following the steer profile afterwards. This system does not depend on $N$, $A_0$ or the seed. [Figure 17.2](#/chapter/an-exactly-affine-core/figure-ch17-stage-timeline) integrates it with the witness profiles.

![The first stage of the protocol, integrated from the Lean definitions](assets/ch17-stage-timeline.png "The first stage with the witness design, on the clock Gamma (t - t_a). Top left: the tilt r = zeta_0 / sin s* of the new layer, 1 during growth and blend, turned down during the steer, then kicked. Top right: the kick in the last 1/Lambda of the steer, down to r = -97, while the vorticity amplitude Y falls to zero. Bottom left: Theta and Omega normalised at t_a, with a log gain of 1.910 from t_a to t_b. Bottom right: the landing function Omega(t_b) / |Omega(t_a)| against lambda / sin s*, with its least root 24.21 inside the range [17.75, 36] of Lemma S.")

The numbers in the figure match the first stage clauses of Lemma S, [[AffineCore.LemmaS.LemSPlus]]. The least root is $\lambda_1/\sin s_*=24.21$, inside the proved range $[\Lambda_1/2-1/4,\;\Lambda_1]=[17.75,36]$ for $\Lambda_1=36$. The log gain of $-\Theta$ from $t_a$ to $t_b$ is $1.910$, inside the proved range $[1+\log2,\;2+1/\Lambda_1]=[1.693,2.028]$. At $\lambda=0$ the landing function is $-4.54$ in units of $|\Omega(t_a)|$. In the figure it rises along a straight line and crosses zero once.

[Figure 17.3](#/chapter/an-exactly-affine-core/figure-ch17-kick-family) runs the stage for many kicks at once, and all the runs agree until the kick. During the kick $\Theta$ barely moves, from $6.69$ to $6.75$ times $\Theta(t_a)$ at the least root, so the kick shifts $\Omega(t_b)$ by close to a fixed multiple of $\lambda$ and the landing function comes out nearly straight.

![An animation of the first stage for five kick strengths. The paths run together up the diagonal of the plane of X and Y, bend flat during the steer, and then drop by different amounts during the kick, one of them landing on Y = 0. Beside it, a flat line of vorticity against kick strength tilts during the kick into a straight landing function that crosses zero at 24.21.](assets/ch17-kick-family.gif "The first stage with the witness design, run once for each kick strength λ, on the clock Γ(t − t_a) from two e-folds before t_a and slowed down across the kick. Left: the layer in the plane of X = Θ/Θ(t_a) and Y = Ω/Ω(t_a) for λ/sin s* = 0, 17.75, 24.21, 36 and 108, with the ray to the least root path, whose slope is V = Y/X. Right: Ω/|Ω(t_a)| at the current time for every kick from 0 to 108, a flat line until the kick that tilts into the landing function, from -4.54 at λ = 0 to 15.64 at the largest kick. Its least root 24.21 lies inside the range [17.75, 36] of Lemma S.")

At $t_b$ the layer has landed. Lemma S proves $\zeta_0(t_b)=0$ and $\Omega(t_b)=0$, with $\log|\zeta(t_b)|$ between $-\varepsilon$ and $\log(3/2)+\varepsilon$ and $\Theta<0$. The layer is a horizontal layering with no vorticity, and its gradient $\Theta N\zeta$ points straight down. The stirring has turned the base by the angle $s_*$ during the steer, so the two gradients differ in direction by that small angle. Lemma S also puts the size of the new gradient, $N_m|\zeta_m|\,|\Theta_m|$ at $t_b$, between $(1-\varepsilon)\sigma_m^2$ and $\sigma_m^2$, with $\sigma_m^2$ of order $N_m^{1/8}$. The unstable ramp for the next layer is much steeper than the base.

The witness makes the first stage slow. At $A_0=1$ the rate is $\Gamma=\sin(1/3600)$, so one unit of the clock is about $3600$ time units, and growth alone takes $(k_1+5.125)\log N_1\times3600$. With the smallest $\log N_1$ the first largeness threshold allows, $203^3$, and $k_1=0$, that is about $1.5\times10^{11}$ time units. The theorem asserts only that the blowup time is positive and finite, and later stages run much faster, because their rate $\Gamma_m$ is about the log gain of the stage times $\sigma_{m-2}$, the square root of a gradient that keeps growing.

## The frequency tower

::: plain
Every layer oscillates far faster than the one before it, and the rule is a tower of powers: each frequency is the previous one raised to a power of about two hundred. The gradient each layer leaves behind is only the eighth root of its frequency, which is still enormous. The cores shrink like the inverse cube of the frequency.
:::

The schedule fixes all sizes from $N_1$ and the design.

```lean
-- from AffineCore.Design.Statement.Schedule
@[expose]
def Q (P : DesignParams) (m : ℕ) : ℕ := P.q0 + m

@[expose]
def N (P : DesignParams) (N1 : ℝ) : ℕ → ℝ
  | 0 => P.N0
  | 1 => N1
  | (m + 2) => N P N1 (m + 1) ^ Q P (m + 2)
```

With $q_0=200$ this gives $N_2=N_1^{202}$, $N_3=N_2^{203}$ and in general

$$
\log N_n=\log N_1\prod_{j=2}^{n}(200+j). \tag{17.3}
$$

The first largeness condition, [[AffineCore.Interface.LargenessN1]], asks $Q_3^3\le\log N_1$, that is $\log N_1\ge203^3=8{,}365{,}427$. At that floor $N_1$ already has about 3.6 million decimal digits. Other clauses of the same largeness hypothesis push $N_1$ much further, as [Letters instead of numbers](#/chapter/letters-instead-of-numbers) shows, so (17.3) at the floor is a lower bound for the tower.

Three exponents describe a layer. The target amplitude is $N_m^{\beta-1}$ with $\beta=1/8$ ([[AffineCore.beta]]), and the layer gradient is that amplitude times $N_m|\zeta_m|$, with $|\zeta_m|$ and the gain of the rest of the stage inside fixed windows. The gradient built by stage $m$ is therefore of order $N_m^{1/8}$. The next core has radius of order $\ell_{m+1}=N_m^{-3}$. The number of derivatives the stage controls is $k_m\le Q_m/120$ ([[AffineCore.KAdmissible]]), chosen by [[AffineCore.kOfMaster]] as the largest admissible value whose threshold is below $\log N_m$, so $k_m$ grows without bound along the tower, and the layer carries $J=2k_m+8$ levels.

![The frequency tower, the gradient scale and the core radii](assets/ch17-frequency-tower.png "The tower N_(m+2) = N_(m+1)^(q0 + m + 2) with q0 = 200, started at the floor log N1 = 203^3 of the first largeness condition. Drawn is log10 of the number of decimal digits of N_n, of the gradient scale N_n^(1/8) and of the inverse core radius N_n^3, for stages 1 to 10.")

[Figure 17.4](#/chapter/an-exactly-affine-core/figure-ch17-frequency-tower) plots the digit counts on a doubly logarithmic scale, where (17.3) is almost a straight line. By stage 10 the number of decimal digits of $N_{10}$ is itself a number with 28 digits, about $2.4\times10^{27}$. The gradient $N_n^{1/8}$ and the inverse radius $N_n^3$ differ from $N_n$ only by a fixed factor in the exponent, a constant shift on this scale.

## What the cascade proves

::: plain
The final assembly adds up the base and all the layers and defines the force as whatever is needed to make the equations hold. Two facts make this a theorem. On the core every layer is exactly the straight ramp and linear shear that the ordinary equations describe, and the extra force each layer needs is smaller than any fixed power of the frequency, in as many derivatives as the stage controls.
:::

The {{c17.cascade}} is the construction of each layer as a finite sum of levels, and its lemma is [[AffineCore.Cascade.CascadeLemma]], which has three conclusions. The second, [[AffineCore.Cascade.CascadeLemmaIi]], is the exactness statement. During the window of stage $m$, on the flat core intersected with the cell, the layer temperature is the ramp times $\Theta_m$ times the linear phase, the layer velocity is the shear with vorticity $\rho_m\Omega_m$, and the layer vorticity is that constant.

```lean
-- from AffineCore.Cascade.Statement.Main
def CascadeLemmaIi (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (L : LayerCoeffs) (Y : ℕ → LevelPair) : Prop :=
  ∀ t ∈ S.Iwin m, ∀ x : R2,
    x ∈ TwoScale.flatCore (S.Minv m t) (ell P N1 m) → x ∈ TwoScale.cell (N P N1 m) (S.zeta m t) P.s0 →
      layerTheta P N1 k S m Y t x
          = S.ramp P N1 k m t * S.Theta m t * (N P N1 m * inner ℝ (S.zeta m t) x) ∧
        layerU P N1 k S m L Y t x
            = (S.ramp P N1 k m t * S.Omega m t * inner ℝ (‖S.zeta m t‖⁻¹ • S.zeta m t) x) •
                Mat2.perp (‖S.zeta m t‖⁻¹ • S.zeta m t) ∧
          layerOmega P N1 k S m L Y t x = S.ramp P N1 k m t * S.Omega m t
```

The amplitudes on the right are those of the stage equations, read off the protocol by [[AffineCore.Protocol.readout]] into a [[AffineCore.SkeletonReadout]]. The third conclusion, [[AffineCore.Cascade.CascadeLemmaIii]], bounds the force that the layer adds. For every order $k\le k_m$, the space and time $C^k$ norm of the layer's temperature force plus that of either component of its velocity force is at most $N_m^{-1/2}$. The force is defined as the residual. [[AffineCore.Fields.IsAssembled]] says that $\theta$ and $u$ are the sums of the base and the layers, and that the forces are the residuals of those sums in the two equations, [[AffineCore.Fields.forceTheta]] for temperature. Exactness on the core and smallness of the layer forces are what turn the residual into an admissible smooth force.

Two more results feed the cascade. {{c17.lemmas}}, [[AffineCore.LemmaS.LemS]], is the analysis of one stage. For valid windows, an admissible and compatible design and every small $\varepsilon$, there is a threshold beyond which every $N_1$ and every admissible $k$ give a protocol with no failed step, together with the facts of [[AffineCore.LemmaS.LemmaSFacts]]: the loop equations of the stage, the landing ranges quoted above, and the bounds on the covectors and amplitudes at every landing. {{c17.theorema}}, [[AffineCore.TheoremA.ThmAClosed]], controls the time regularity of the whole skeleton. It gives constants $C_n$ such that for every stage $m$ and every order $n$ up to $Q_m-1$, the $n$-th time derivative of the strain below, of the flow maps and their inverses, of the stirring rate, of the directions and of the ramps is at most $C_n\Pi_m^n$ times a bound on the quantity itself, with the gauge $\Pi_m=N_{m-1}^4(\log N_m)^{10}$. Each time derivative costs one factor of the gauge. These bounds are what the cascade needs to keep the layer forces below $N_m^{-1/2}$ in $k_m$ derivatives.

Uniqueness is [[AffineCore.Assembly.XClassUniquenessStatement]], proved by the planar energy argument of [Uniqueness without the pressure](#/chapter/uniqueness-without-the-pressure) with buoyancy constant $1$. Every step of this construction is a proposition whose constants are letters with ranges, and [Letters instead of numbers](#/chapter/letters-instead-of-numbers) explains how the ranges are shown to be nonempty and how the pieces are assembled into [[AffineCore.External.Theorem1]].
