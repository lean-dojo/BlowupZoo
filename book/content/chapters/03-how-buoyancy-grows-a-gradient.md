---
number: 3
slug: how-buoyancy-grows-a-gradient
title: How buoyancy grows a gradient
summary: The mechanism behind all three theorems. Oddness pins a stagnation point at the origin, where a sideways temperature gradient spins the fluid. A plane wave of temperature on a linear flow obeys a two-by-two amplitude system that grows at a rate up to the square root of κ times the background gradient, a tilted parked layer turns the stirring angle into shear, the stirrer is a rigid rotation near the origin, and one scaling of the temperature carries a result from one κ to every κ > 0.
phases: [mechanism]
---

::: plain
Warm fluid rises and cold fluid sinks. If the fluid to one side of a point is warmer than the fluid to the other side, the fluid at that point starts to turn. Held at the right tilt by a slow stirring motion, a thin stripe of temperature then feeds on the temperature difference around it and grows exponentially. Everything later in the book is built from this one mechanism.
:::

[What is proved](#/chapter/what-is-proved) wrote the forced Boussinesq equations for a temperature $\theta$, a velocity $u$ and a pressure $p$ in the plane. Their vorticity form is shorter. The curl of a gradient is zero, so taking the curl of the momentum equation removes the pressure. In two dimensions the curl of $(u\cdot\nabla)u$ is $u\cdot\nabla\omega$, because $u$ is divergence-free, and the curl of the buoyancy $\kappa\theta e_1$ is $\kappa\,\partial_0\theta$. With $F_\omega=\partial_0 f_{u,1}-\partial_1 f_{u,0}$ the curl of the force, the pair of equations is

$$
\partial_t\theta+u\cdot\nabla\theta=f_\theta,\qquad
\partial_t\omega+u\cdot\nabla\omega=\kappa\,\partial_0\theta+F_\omega .
$$

Temperature is carried by the flow. Vorticity is carried by the flow too, and it has one source, the horizontal derivative of the temperature. As before, coordinates are numbered from 0, $x=(x_0,x_1)$ with $x_1$ vertical, and positive vorticity means counterclockwise spin.

The construction of Alpöge and Buckmaster [@fluid_lean] uses that source term at one point of the plane. It never has to understand a general flow. It looks at the neighbourhood of the origin, where oddness makes the equations collapse into ordinary differential equations, and everything it needs from buoyancy happens there.

The Lean excerpts of this chapter come from two libraries. A linked declaration is in the default libraries. A declaration written as code with a file under `BoussinesqBlowup/Original/` belongs to the original planar proof of the Boussinesq theorem, the tower of layers that the chapters from [The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass) to [Reading off the blowup](#/chapter/reading-off-the-blowup) follow. That proof is kept as the library `BoussinesqBlowupOriginal`. The default proof of `boussinesq_smooth_force_blowup` is now the affine-core theorem of [An exactly affine core](#/chapter/an-exactly-affine-core) together with the rescaling in the last section of this chapter.

## Oddness and the pinned origin

::: plain
A field is odd when its value at the mirror point through the origin is minus its value at the original point. An odd velocity has to vanish at the origin, because the origin is its own mirror point. So the fluid at the origin never moves, however violent the flow around it becomes.
:::

The theorem asks that the temperature and the velocity be odd at every time, and the same of the two forces. The condition is [[BoussinesqBlowup.InClassP]]: $\theta(-x)=-\theta(x)$ and $u(-x)=-u(x)$ for all $x$. The first consequence is that an odd velocity field vanishes at the origin. The source proves it for the background on which each new layer is built, whose oddness is one of the conditions of [[BoussinesqBlowup.Layer.Background.WellFormed]].

```lean
-- from BoussinesqBlowup.Layer.Amplitude.Kinematics
theorem U_apply_zero (B : Background) (hB : B.WellFormed) : ∀ t ∈ Icc B.tIn B.τ, B.U t 0 = 0 := by
  intro t ht
  have h := hB.oddU t ht 0
  rw [neg_zero] at h
  ext i
  have hi := congrArg (fun v : R2 ↦ v i) h
  simp only [PiLp.neg_apply] at hi
  simp only [PiLp.zero_apply]
  linarith
```

The proof evaluates oddness at $x=0$, where $-0=0$, so each coordinate of $u(0)$ equals minus itself and is zero. The origin is a {{c03.stagnation-point}}. In a general flow a stagnation point drifts. Here it is pinned for all time, so the fluid parcel that sits at the origin stays there, and the equations evaluated at $x=0$ become ordinary differential equations in $t$.

{{c03.oddness}} passes to derivatives with alternating parity. The gradient of an odd function is even, its second derivatives are odd again and so vanish at the origin, and the same holds for $u$. The vorticity, built from first derivatives of $u$, is even. Near the origin the Taylor expansions therefore have no constant and no quadratic term:

$$
\theta(t,x)=G(t)\cdot x+O(|x|^3),\qquad u(t,x)=D(t)\,x+O(|x|^3),
$$

with $G(t)=\nabla\theta(t,0)$ and $D(t)$ the velocity gradient at the origin, which has trace zero because $u$ is divergence-free. To third order the temperature near the origin is a linear function, and the flow is a linear flow.

Oddness is also a symmetry of the equations. If $(\theta,u,p)$ solves them with odd forces, then so does $(-\theta(-x),-u(-x),p(-x))$ with the same forces, and when the data are odd the reflected solution has the same data. The statement asks for oddness at every time, and the layers below are odd by design: a sine of a linear phase is odd and a cosine is even.

Differentiating the temperature equation in $x_i$ and setting $x=0$ shows what the flow does to the gradient at the pinned point. The transport term $u_j\partial_j\theta$ has derivative $(\partial_iu_j)(\partial_j\theta)+u_j\partial_i\partial_j\theta$, and the second part vanishes at the origin. What is left is a linear equation,

$$
\frac{d}{dt}G=-D^{\mathsf T}G+\nabla f_\theta(t,0).
$$

The flow cannot make a gradient at the origin out of nothing. It can turn and stretch one that is there. The velocity gradient $D$ includes the contribution of every layer in the construction. The layers are built so that their own velocity gradient, driven by buoyancy, acts on the gradient of the layer below and turns it into a new and much steeper gradient along the layer's own wave vector.

## The torque law

::: plain
The fluid at the origin does not move, so its spin changes only through buoyancy and the force. A temperature that increases from left to right pushes the right side up and the left side down, which turns the fluid counterclockwise. The rate of turning is the buoyancy constant times that sideways slope.
:::

In the source the vorticity form appears as the definition of the forces. Once the construction has built its temperature, vorticity and velocity, the curl of the force is whatever the vorticity equation leaves over, at each time $t$ and point $x$.

```lean
-- from BoussinesqBlowup.Original.SolutionConstruction.ForceSum
def fOmega (t : ℝ) (x : R2) : ℝ :=
  pdt (omega T) t x + advect (vel T t) (omega T t) x - κ * pd 0 (theta T t) x
```

Here `pdt` is the derivative in time, `advect u g` is $u\cdot\nabla g$ and `pd 0` is $\partial_0$. At the origin the transport term drops out, because it is multiplied by the velocity there, and oddness makes that velocity zero. What is left is the vorticity equation with the transport term removed. In symbols the {{c03.torque-law}} is

$$
\frac{d}{dt}\,\omega(t,0)=\kappa\,\partial_0\theta(t,0)+F_\omega(t,0).
$$

A horizontal temperature gradient at the origin is a torque. If $\partial_0\theta(0)>0$, the fluid to the right of the origin is warmer and is pushed up, the fluid to the left is cooler and is pushed down, and the vorticity at the origin increases. A vertical gradient makes no torque at all, whatever its size, because it only pushes whole horizontal slabs up or down, and the pressure absorbs that.

![Two panels. On the left, an odd temperature field that is positive to the right of the origin and negative to the left, with arrows showing buoyancy pushing up on the right and down on the left. On the right, the vorticity source kappa times the horizontal derivative of temperature, largest at the origin, with the counterclockwise flow it starts from rest.](assets/ch03-torque.png "The torque law for the odd field θ = x₀ exp(−|x|²) with κ = 1. The buoyancy κθ pushes the warm right side up and the cool left side down (left). Its curl κ∂₀θ is the rate at which vorticity is made, and at the origin, where the velocity vanishes, it is the whole right side of the vorticity equation. The flow it starts from rest spins counterclockwise about the origin (right).")

The force term $F_\omega(t,0)$ is there because the theorem is about forced equations. In the construction the force is whatever the designed fields leave over when they are put into the equations, and it is shown to be small in every norm. The growth is done by the torque.

## The plane-wave layer

::: plain
A plane wave is a pattern of parallel stripes, like ripples on sand. Its wave vector points across the stripes, and its length counts the stripes per unit distance. A stripe pattern of temperature comes with a stripe pattern of spin and a velocity that runs along the stripes, so the velocity never carries temperature across them.
:::

The construction adds, one at a time, oscillating layers on top of what is already there. What is already there is summarised by two things at the origin, the temperature gradient $G$ and the velocity gradient $D$, together with the size of $G$ at the moment the new layer starts. In the source these are fields of a background record, and the frozen size is called $A_{\rm flat}$.

```lean
-- from BoussinesqBlowup.Layer.Objects
@[expose]
def G (B : Background) (t : ℝ) : R2 := (pd 0 (B.Th t) 0) • e 0 + (pd 1 (B.Th t) 0) • e 1
@[expose]
def D (B : Background) (t : ℝ) : R2 →L[ℝ] R2 := fderiv ℝ (B.U t) 0
@[expose]
def Aflat (B : Background) : ℝ := ‖B.G B.tIn‖
@[expose]
def sigma (B : Background) (κ : ℝ) : ℝ := Real.sqrt (κ * B.Aflat)
```

The last line defines the rate $\sigma=\sqrt{\kappa A_{\rm flat}}$, which is the fastest growth rate a layer can have on this background, as the next section shows.

A {{c03.plane-wave-layer}} with {{c03.wave-vector}} $\xi$ has a temperature amplitude $\Theta$ and a vorticity amplitude $\Omega$. Its three fields are $\theta=\Theta\sin(\xi\cdot x)$, $\omega=\Omega\cos(\xi\cdot x)$ and $u=(\Omega\sin(\xi\cdot x)/|\xi|^2)\,J\xi$, with $J\xi=(-\xi_1,\xi_0)$ the vector $\xi$ turned a quarter turn counterclockwise ([[BoussinesqBlowup.Frame.rotJ]]). A layer of the construction is a sum of harmonics of one phase, each with a smooth envelope in place of a constant amplitude. The velocity of harmonic $l$ is [[BoussinesqBlowup.Layer.uFr]], for the wave vector $l\xi$, a phase $\Phi$ and a vorticity envelope $g$. Here `perp` is the same quarter turn as `rotJ`.

```lean
-- from BoussinesqBlowup.Layer.Objects
def uFr (ξ : R2) (l : ℕ) (Φ : R2 → ℝ) (g : R2 → ℝ) (x : R2) : R2 :=
  (g x * Real.sin (Φ x) / ‖(l : ℝ) • ξ‖ ^ 2) • perp ((l : ℝ) • ξ)
```

With $l=1$, $\Phi(x)=\xi\cdot x$ and $g=\Omega$ it is the velocity of the plane wave. The velocity is the one whose curl is the vorticity: for $\xi\ne0$, $\operatorname{curl}u=\omega$ and $\nabla\cdot u=0$. The factor $1/|\xi|^2$ is the Biot-Savart law for a single wave: inverting the curl on $\cos(\xi\cdot x)$ costs a factor of $|\xi|$, and the direction $J\xi$ costs another. A fine layer with moderate vorticity barely moves the fluid, but its velocity gradient at the origin, $\Omega\,J\xi\,\xi^{\mathsf T}/|\xi|^2$, has size $|\Omega|$ whatever the frequency.

The velocity points along $J\xi$, which is perpendicular to $\xi$ and so runs along the stripes. It therefore carries neither the layer's own temperature nor its own vorticity: $u\cdot\nabla\theta$ is a multiple of $\langle J\xi,\xi\rangle=0$, and so is $u\cdot\nabla\omega$. This is the transparency of a single wave.

Now put the layer on a background with linear flow $Dx$ and linear temperature $G\cdot x$. The perturbation $(\delta\theta,\delta\omega,\delta u)$ is carried by the background flow, its velocity carries the background temperature, and its temperature makes vorticity through the torque. Written pointwise, the linearised equations are

$$
\partial_t\delta\theta+Dx\cdot\nabla\delta\theta+\delta u\cdot G=0,\qquad
\partial_t\delta\omega+Dx\cdot\nabla\delta\omega=\kappa\,\partial_0\delta\theta .
$$

The background vorticity of a linear flow is constant in space, so the perturbation velocity does not carry it, and there is no term for that. The full nonlinear equations also let $\delta u$ carry $\delta\theta$ and $\delta\omega$. For a single layer those terms are exactly the ones transparency kills, so the two versions agree. A plane wave on an affine temperature and a linear flow is therefore an exact solution of the full equations, not an approximation. This is the class of exact solutions found by Craik and Criminale [@craik1986].

Put the layer in and collect terms. The time derivative of $\Theta\sin(\xi\cdot x)$ is $\Theta'\sin(\xi\cdot x)+\Theta\cos(\xi\cdot x)\,(\xi'\cdot x)$, and transport by $Dx$ adds $\Theta\cos(\xi\cdot x)\,(D^{\mathsf T}\xi\cdot x)$. The term $\delta u\cdot G$ is $\Omega\sin(\xi\cdot x)\langle J\xi,G\rangle/|\xi|^2$. The source computes it for each harmonic in [[BoussinesqBlowup.Layer.inner_uFr_G]], with the coupling [[BoussinesqBlowup.Layer.pCoef]].

```lean
-- from BoussinesqBlowup.Layer.Phase
def pCoef (l : ℕ) (ξ G : R2) : ℝ := -(inner ℝ (perp ((l : ℝ) • ξ)) G) / ‖(l : ℝ) • ξ‖ ^ 2
```

The functions $\sin(\xi\cdot x)$, $\cos(\xi\cdot x)$, $(v\cdot x)\sin(\xi\cdot x)$ and $(w\cdot x)\cos(\xi\cdot x)$ are independent, so each coefficient must vanish on its own. The vorticity equation is treated the same way. The result is three ordinary differential equations. With the coupling $S=\langle J\xi,G\rangle/|\xi|^2$, which is minus `pCoef 1 ξ G`, the layer equations read

$$
\xi'=-D^{\mathsf T}\xi,\qquad
\Theta'=-S\,\Omega,\qquad
\Omega'=\kappa\,\xi_0\,\Theta .
$$

When $D$ has trace zero, $\xi\ne0$ and the amplitudes are not both zero, the layer solves the linearised equations at every point exactly when these three equations hold. In the source the wave vector divided by its constant frequency obeys the first as [[BoussinesqBlowup.Layer.hasDerivWithinAt_xiN]], where the adjoint of $D$ is its transpose. For a layer of the tower the other two are `BoussinesqBlowup.TowerEstimates.TowerData.reduced_amplitude_exact` (`BoussinesqBlowup/Original/TowerEstimates/Reduced.lean`). There `T.Glt m` is the temperature gradient at the origin of everything below layer $m$, and the equations hold exactly once the layer's start-up ramp, of length $1/N$ for the frequency $N$ of the layer below, is over.

```lean
-- from BoussinesqBlowup.Original.TowerEstimates.Reduced
theorem reduced_amplitude_exact (m : ℕ) (hm : 1 ≤ m) (hκ : 0 < κ) (hA4 : 0 < T.Aflat4 m) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hK : T.IsKinOn m τ' R)
...
    ∀ t' ∈ Ioo (T.tIn m + (T.N (m - 1))⁻¹) τ',
      HasDerivAt (T.Theta m)
        (-(inner ℝ (perp (T.xi m t')) (T.Glt m t')) / ‖T.xi m t'‖ ^ 2 * T.Omega m t') t' ∧
      HasDerivAt (T.Omega m) (κ * (T.xi m t') 0 * T.Theta m t') t' := by
```

Each equation has a plain reading. The wave vector is carried by the flow by the same law as the gradient at the origin, which is no accident: $\Theta\xi$ is the gradient of the layer at the origin. The source adds these gradients up in [[BoussinesqBlowup.TowerEstimates.TowerData.GM]], the gradient that layer $i$ sees as the sum of $\Theta\xi$ over the layers below it. The temperature amplitude changes because the layer's velocity carries the background temperature across the stripes. The vorticity amplitude is the vorticity of the layer at the origin, and its equation is the torque law applied to the layer, since $\partial_0\theta(0)=\Theta\xi_0$.

![An animation of temperature stripes in a circular window over grey arrows of a hyperbolic strain flow. The stripes start almost vertical and turn toward horizontal as the wave vector arrow rotates toward the vertical. Two panels beside it show the amplitude growing and then levelling off, and the frozen growth rate falling from near its maximum toward zero.](assets/ch03-plane-wave.gif "The layer equations integrated for κ = 1, the strain D = diag(0.3, −0.3), the gradient G = (0, −1) (warm below) and ξ(0) = (2, 0.4). The strain turns ξ toward the vertical, so the stripes turn toward the horizontal. While the stripes are close to vertical the amplitude grows at nearly the largest possible rate √(κ|G|). As they turn, the frozen rate √(−Sκξ₀) falls and the amplitude levels off.")

## The growth rate

::: plain
Freeze the stripes for a moment. The temperature and spin amplitudes then feed each other, and whether they grow or merely oscillate depends only on how the stripes are tilted against the background gradient. Vertical stripes over fluid that is warm below grow fastest.
:::

If $\xi$ is held fixed, the amplitude equations give $\Theta''=-S\kappa\xi_0\,\Theta$. The amplitude grows exponentially when $-S\kappa\xi_0>0$, with rate $\sqrt{-S\kappa\xi_0}$, and oscillates when the sign is the other way. Both the sign and the size of the coefficient have a closed form. Since $|\langle J\xi,G\rangle|=|\xi|\,|G|\sin\angle(\xi,G)$, with the angle taken in $[0,\pi]$,

$$
-S\kappa\xi_0>0\iff\xi_0\,\langle J\xi,G\rangle<0,\qquad
|S\kappa\xi_0|=\kappa\,|G|\,\frac{|\xi_0|}{|\xi|}\,\sin\angle(\xi,G).
$$

The squared rate is $\kappa|G|$ times two factors of size at most one. The factor $|\xi_0|/|\xi|$ is largest when $\xi$ is horizontal, that is, when the stripes are vertical. The sine of the angle between $\xi$ and $G$ is largest when they are perpendicular, so $G$ should then be vertical. For $\xi=(1,0)$ the rotated vector is $J\xi=(0,1)$, so $\langle J\xi,G\rangle=G_1$, and the sign condition asks $G_1<0$: temperature decreasing with height, warm fluid below cold. In that case the rate is $\sqrt{\kappa|G|}$, the largest possible.

For a vertical $G$ this is the familiar dispersion relation of internal waves. Over a stable stratification, warm above, the layer oscillates at the frequency $\sqrt{\kappa|G|}\,|\xi_0|/|\xi|$. Over an unstable one, warm below, the same formula is a growth rate. The model of a stage below uses exactly this configuration: a background gradient pointing nearly straight down and a new layer started with nearly vertical stripes.

![Growth rate divided by the square root of kappa times the size of G, plotted against the angle of the wave vector from the horizontal, from minus 90 to 90 degrees, for five directions of G. The curve for G pointing down reaches 1 at angle 0. The curve for horizontal G peaks at about 0.71 at 45 degrees. The curve for G pointing up is zero everywhere.](assets/ch03-growth-rate.png "The frozen growth rate of a layer against the angle φ of its wave vector from the horizontal, for five directions of the background gradient G, computed as the largest real eigenvalue of σ·ampGen a b. In units of √(κ|G|) the rate is √(max(0, −sin(γ − φ) cos φ)) for G at angle γ, with maximum √((1 − sin γ)/2). It reaches 1 only for G pointing down and vertical stripes, and it is zero for every tilt when warm fluid lies above cold.")

At the level of the partial differential equation the source normalises the amplitudes. It divides the vorticity amplitude by a factor built from $\kappa$, $A_{\rm flat}$ and the frequency of the layer, and then the amplitude equations become $v'=\sigma\,M v$ for a matrix $M$ with zeros on the diagonal. The matrix is built by [[BoussinesqBlowup.Layer.ampGen]], and its two entries by [[BoussinesqBlowup.Layer.aCoef]] and [[BoussinesqBlowup.Layer.bCoef]]. The wave vector there is [[BoussinesqBlowup.Layer.xiN]], the linear part of a polynomial phase.

```lean
-- from BoussinesqBlowup.Layer.Objects
@[expose]
def ampGen (a b : ℝ) : R2 →L[ℝ] R2 :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight (a • e 0) + (EuclideanSpace.proj (0 : Fin 2)).smulRight (b • e 1)

@[expose]
def xiN {M : ℕ} (Xt : ℝ → Analysis.Poly M) (t : ℝ) : R2 := Analysis.Poly.linVec (Xt t)

@[expose]
def aCoef {M : ℕ} (B : Background) (Xt : ℝ → Analysis.Poly M) (t : ℝ) : ℝ :=
  -(inner ℝ (perp (xiN Xt t)) (B.G t)) / (‖xiN Xt t‖ ^ 2 * B.Aflat)

@[expose]
def bCoef {M : ℕ} (Xt : ℝ → Analysis.Poly M) (t : ℝ) : ℝ := xiN Xt t 0
```

The map `ampGen a b` sends $(v_0,v_1)$ to $(a v_1, b v_0)$, so its matrix is $\begin{pmatrix}0&a\\ b&0\end{pmatrix}$. When `xiN` is the wave vector $\xi$ itself, $a=-S/A_{\rm flat}$ and $b=\xi_0$. To see that these are the amplitude equations, write $v=(\Theta,\lambda\Omega)$. The first row asks $\Theta'=\sigma a\lambda\Omega=-S\Omega$, which gives $\lambda=A_{\rm flat}/\sigma$. The second asks $\lambda\Omega'=\sigma\xi_0\Theta$, which with $\Omega'=\kappa\xi_0\Theta$ gives $\lambda=\sigma/\kappa$. The two agree because $\sigma^2=\kappa A_{\rm flat}$, and $\lambda=\sqrt{A_{\rm flat}/\kappa}$. At the level of the partial differential equation the wave vector is the frequency times `xiN`, and the frequency moves into the normalising factor `nu κ N`, which is $N\sqrt{\kappa/A_{\rm flat}}$. [[BoussinesqBlowup.Layer.harmonic_coupling_eq]] checks both rows for harmonic $l$, whose wave vector is $l$ times `R.xi N t`, the frequency $N$ times `xiN`.

```lean
-- from BoussinesqBlowup.Layer.Amplitude.Kinematics
theorem harmonic_coupling_eq {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (hκ : 0 < κ)
    (hA : 0 < B.Aflat) (N : ℝ) (hN : 0 < N) (l : ℕ) (hl : 1 ≤ l) (t : ℝ) :
    pCoef l (R.xi N t) (B.G t) * (B.nu κ N * l) = B.sigma κ * R.a t ∧
      B.nu κ N * l * (B.sigma κ * R.b t) = κ * ((l : ℝ) * (R.xi N t) 0) := by
```

Here `R.a` and `R.b` are `aCoef` and `bCoef` along the layer's phase. The eigenvalues of $\sigma M$ are $\pm\sigma\sqrt{ab}$, and $\sigma\sqrt{ab}=\sqrt{-S\kappa\xi_0}$ is the frozen rate again. Since $|a b|\le|G(t)|/A_{\rm flat}$, the rate is at most $\sigma$ while the background gradient keeps its starting size.

A worked number shows the time scales. Take $\kappa=10^5$, the value at which the planar construction runs, and a background with $A_{\rm flat}=1$. Then $\sigma=\sqrt{10^5}\approx316$. A layer at the best tilt grows by a factor $e$ in about $0.0032$ time units, and by a factor $10^{10}$ in $23.03/316\approx0.073$. The rate grows like the square root of the background gradient, so a stage built on a background ten orders of magnitude steeper runs a hundred thousand times faster. This is why infinitely many stages fit in a finite time.

## The parked parent and the clock law

::: plain
A layer with horizontal stripes makes no torque, because its temperature changes only with height, so it can sit still. Tilt it slightly and its own temperature starts to spin it, and that spin is a gentle shear flow near the origin. The shear is what turns the next, finer layer, and the tilt is the knob that sets how fast it does so.
:::

A layer whose wave vector is vertical, $\xi_0=0$, has no torque, and on an empty background it does not change at all. With $D=0$, $G=0$ and zero vorticity the layer equations give $\xi'=0$, $\Theta'=0$ and $\Omega'=\kappa\xi_0\Theta=0$, whatever the temperature amplitude.

Such a layer is parked. Its buoyancy pushes horizontal slabs up and down, the pressure absorbs the push, and nothing moves. Each stage of the construction ends with a new layer in this state, and it becomes the parent of the next.

To make use of a parked parent, tilt it. Write $e_1(\psi)=(\cos\psi,\sin\psi)$ and $e_2(\psi)=(-\sin\psi,\cos\psi)$ for the frame turned by the angle $\psi$. The parent has wave vector $\xi_p=\ell\,e_2(\psi)$, close to vertical when $\psi$ is small, and its amplitude $\Theta_p$ satisfies $\Theta_p\ell=-A$. Its gradient at the origin is then $\Theta_p\xi_p=-A\,e_2(\psi)$, of size $A$ and pointing downward: warm below. The clock law says two things about it.

First, the parent does not feed itself: its own gradient is parallel to its wave vector, so the coupling $S$ is zero. Second, the torque on the parent is $\kappa(\xi_p)_0\Theta_p=\kappa A\sin\psi$, since $(e_2(\psi))_0=-\sin\psi$. By the torque law the parent's vorticity amplitude $\Omega_o$ therefore obeys

$$
\Omega_o'=\kappa A\sin\psi .
$$

The tilt is a clock. Held at a small angle, it spins up the parent's vorticity at a steady rate, and switching the tilt off stops the clock with the vorticity where it is.

Near the origin the parent's velocity is linear, with gradient $\Omega_o\,J e_2(\psi)\,e_2(\psi)^{\mathsf T}$. That is a shear flow. On top of it the stirrer of the next section adds a rigid rotation at the rate $\psi'$. The sum is the background flow the child sees. The source builds the same matrix for a whole tower, with one shear term for each layer below, as [[BoussinesqBlowup.Tower.classMGradient]].

```lean
-- from BoussinesqBlowup.TowerData.Increments
@[expose]
def Jop : R2 →L[ℝ] R2 :=
  ContinuousLinearMap.smulRight (innerSL ℝ (e 0)) (e 1) - ContinuousLinearMap.smulRight (innerSL ℝ (e 1)) (e 0)

@[expose]
def classMGradient (a : ℝ) (Ωv : ℕ → ℝ) (v : ℕ → R2) (m : ℕ) : R2 →L[ℝ] R2 :=
  a • Jop + ∑ i ∈ range m, (Ωv i) • ContinuousLinearMap.smulRight (innerSL ℝ (v i)) (perp (v i))
```

Here `Jop` is the quarter turn, and `smulRight (innerSL ℝ v) w` is the map $x\mapsto\langle v,x\rangle\,w$. The rate `a` is $\psi'$, the numbers `Ωv i` are the vorticity amplitudes and the vectors `v i` the unit wave vectors of the layers, and [[BoussinesqBlowup.TowerEstimates.TowerData.DM]] fills them in from the tower. For the parent alone, $v=e_2(\psi)$ and the sum is the shear above. The trace is zero, as the velocity gradient of a divergence-free flow must be: the quarter turn has trace zero, and so does each map $x\mapsto\langle v,x\rangle Jv$, because $\langle Jv,v\rangle=0$.

The child layer is described in the frame that turns with the parent. Its wave vector is $k\,e_1(\psi)+c\,e_2(\psi)$.

Put this wave vector into the layer equations, with $D$ the matrix above for the parent alone, $G=-A\,e_2(\psi)$ and the full time derivative of the turning wave vector. They become four equations for $k$, $c$, $\Theta$ and $\Omega$,

$$
k'=0,\qquad c'=\Omega_ok,\qquad \Theta'=\frac{Ak\,\Omega}{k^2+c^2},\qquad \Omega'=\kappa\,(k\cos\psi-c\sin\psi)\,\Theta,
$$

and the four read as follows.

1. $k'=0$. The frame turns at the rate $\psi'$ and the stirrer turns the fluid at the same rate, so in the frame the rotation disappears. The shear leaves the component along $e_1(\psi)$ alone.
2. $c'=\Omega_ok$. The parent's shear tips the child's wave vector toward $e_2(\psi)$, the direction of the parent's own wave vector, at the rate $\Omega_ok$.
3. $\Theta'=Ak\,\Omega/(k^2+c^2)$. This is $-S\Omega$, since $\langle J\xi,G\rangle=-Ak$ and $|\xi|^2=k^2+c^2$. The child feeds on the parent's gradient, and the feeding weakens as $c$ grows. The coefficient has the sign of $Ak$.
4. $\Omega'=\kappa(k\cos\psi-c\sin\psi)\Theta$. This is the torque law, with $k\cos\psi-c\sin\psi$ the horizontal component of the child's wave vector.

At the start of a stage $\psi$ and $c$ are small and $k=1$. The child's stripes are then nearly vertical over a gradient that points nearly straight down, the best configuration of the previous section, and the child grows at nearly $\sqrt{\kappa A}$. Meanwhile the clock runs, $\Omega_o$ builds up, and $c$ grows. The angle of the child's wave vector from the horizontal is $\psi+\arctan(c/k)$, which is about $27°$ when $\psi$ is near zero, $c=0.5$ and $k=1$. When it reaches $90°$ the horizontal component $k\cos\psi-c\sin\psi$ is zero, the torque on the child is gone, and the child is parked. Its gradient at the origin is then $\Theta\,\xi$, far larger than $A$, and it is the next parent.

In the special case $k=1$ and $A=1/\kappa$ the four equations become an autonomous field on four numbers, $(c,\Omega_o,\Theta,W)$ with $W=\sqrt{A/\kappa}\,\Omega$, and the tilt $\psi$ as input:

$$
c'=\Omega_o,\qquad \Omega_o'=\sin\psi,\qquad \Theta'=\frac{W}{1+c^2},\qquad W'=(\cos\psi-c\sin\psi)\,\Theta .
$$

Scaling by the small tilt $\psi_0$ turns this field into the reduced field `BoussinesqBlowup.rsField` (`BoussinesqBlowup/Original/Reduced.lean`). The substitutions are $C=\psi_0c$, the control $p=\psi/\psi_0$, $V=\psi_0W$, the parent's vorticity $\Phi=\Omega_o$ left alone, and the slow clock $s=\psi_0t$.

```lean
-- from BoussinesqBlowup.Original.Reduced
@[expose]
def torque (ψ₀ p C : ℝ) : ℝ := cos (ψ₀ * p) - C * sin (ψ₀ * p) / ψ₀
...
@[expose]
def feedDen (ψ₀ C : ℝ) : ℝ := ψ₀ ^ 2 + C ^ 2

@[expose]
def rsField (ψ₀ p : ℝ) (x : St) : St :=
  ![x.Φ, sin (ψ₀ * p) / ψ₀, x.V / feedDen ψ₀ x.C, torque ψ₀ p x.C * x.Θ]
```

The second entry is the clock law in slow time, the third the feeding with $1+c^2$ scaled to $\psi_0^2+C^2$, and the last the torque on the child. [One stage as an ordinary differential equation](#/chapter/one-stage-as-an-ordinary-differential-equation) follows that reduced system through a whole stage.

## The stirrer

::: plain
The tilt has to be held and changed on purpose, so something must turn the fluid. The stirrer is a swirling flow that, near the origin, rotates the fluid like a rigid disc. Its angle is the one number the construction steers with, and a smooth force keeps it turning.
:::

The {{c03.stirrer}} is built from a steering profile $H$, a smooth, compactly supported, radial function equal to $|x|^2/2$ on the disc of radius $2$.

```lean
-- from BoussinesqBlowup.Layer.Objects
structure IsSteeringProfile (H : R2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ H
  compact : HasCompactSupport H
  radial : ∀ x y : R2, ‖x‖ = ‖y‖ → H x = H y
  core : ∀ x : R2, ‖x‖ ≤ 2 → H x = ‖x‖ ^ 2 / 2
```

The profiles exist ([[BoussinesqBlowup.Layer.profiles_exist]]): multiplying $|x|^2/2$ by a smooth bump that equals $1$ on the disc of radius $2$ gives one. The stirring velocity is the rotated gradient of $H$ times the rate of the steering angle $\psi(t)$, and its vorticity is the Laplacian of $H$ times the same rate.

```lean
-- from BoussinesqBlowup.TowerData.State
@[expose]
def uSt (t' : ℝ) (x : R2) : R2 := deriv T.ψ t' • perpGrad Pr.H x
@[expose]
def omSt (t' : ℝ) (x : R2) : ℝ := deriv T.ψ t' * Layer.lap Pr.H x
```

The rotated gradient [[BoussinesqBlowup.perpGrad]] is $(-\partial_1H,\partial_0H)$. On the core, where $H=|x|^2/2$, it is $(-x_1,x_0)$, so the stirring velocity is $\psi'(t)(-x_1,x_0)$, a rigid rotation at angular speed $\psi'$ with vorticity $2\psi'$. Its velocity gradient is $\psi' J$, which is the first term of the background matrix. [[BoussinesqBlowup.TowerEstimates.TowerData.steering_site_gradient]] proves it for the stirrer of a tower: the derivative of `uSt` at the origin is `deriv T.ψ t' • Jop`. A rigid rotation turns every stripe by the same angle and changes no amplitude, so its only effect on the layers is the angle $\psi$ of the frame, and through the clock law that angle sets the parent's shear. The whole manoeuvre of a stage is steered by this one scalar function.

The stirring flow is odd, because $H$ is even and its gradient is odd. It is circular, and a radial vorticity carried by a circular flow does not change, so the transport term of the stirrer on its own vorticity is zero. The force that drives it, `BoussinesqBlowup.Tower.fSteer` (`BoussinesqBlowup/Original/TowerData/Ledger.lean`), is the time derivative of its vorticity plus that transport term, and so it comes to $\psi''(t)\,\Delta H$. It vanishes outside the support of $H$. Whether it stays smooth up to the blowup time depends on how the angle is scheduled across infinitely many stages, which [A force that stays smooth](#/chapter/a-force-that-stays-smooth) settles.

![Two panels. On the left, streamlines of the stirring velocity circling the origin inside a disc, shaded by speed, with circles at radii 2 and 3. The streamlines between the circles turn the other way. On the right, the profile H equal to r squared over 2 up to radius 2 and cut off to zero by radius 3, its radial derivative, which dips to about minus 6 near radius 2.6, and the vorticity, equal to 2 on the core and swinging between about minus 27 and 33 in the cutoff ring.](assets/ch03-stirrer.png "The stirrer for ψ′ = 1, with the profile H = g·|x|²/2 in which g is Mathlib's smooth bump, equal to 1 for |x| ≤ 2 and to 0 for |x| ≥ 3. On the core the velocity ∇⊥H = (−x₁, x₀) is a rigid rotation and the vorticity ΔH is 2. In the ring where the bump cuts H off, H′ turns negative, so the flow there runs the other way before it stops at |x| = 3.")

## Rescaling in κ

::: plain
A construction is carried out for one buoyancy constant. A different constant only changes how strongly temperature pushes, so multiplying the temperature by the right factor gives exactly the same push. The same flow, with a rescaled temperature and heat source, is then a solution for any other constant.
:::

The source proves the Boussinesq theorem first for one buoyancy constant and then moves it to every $\kappa>0$. The statement without the quantifier over $\kappa$ is [[BoussinesqBlowup.GradientBlowupAt]], and [[BoussinesqBlowup.gradientBlowup_iff]] says that the full statement is that body for every positive $\kappa$. The {{c03.kappa-rescaling}} lemma [[BoussinesqBlowup.boussinesq_rescale]] moves the body from one constant to another. It holds for every solution family of the statement, not only for a constructed one.

```lean
-- from BoussinesqBlowup.Rescaling
theorem boussinesq_rescale (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : 0 < κ') (h : GradientBlowupAt κ') :
    GradientBlowupAt κ := by
```

Given a solution $(\theta',u,p)$ with forces $(f_\theta',f_u)$ for the constant $\kappa'$, set $c=\kappa'/\kappa$ and

$$
\theta=c\,\theta',\qquad f_\theta=c\,f_\theta',
$$

with $u$, $p$ and $f_u$ unchanged. Then $\kappa\theta=\kappa'\theta'$, so the momentum equation does not change, and the temperature equation is linear in $(\theta,f_\theta)$, so it survives multiplication by $c$. Time and space are not rescaled. The blowup time, the velocity, the vorticity and the force on the velocity are all the same as before. What changes by the factor $c$ is the temperature, the heat source, and the heights of the staircase, which the proof multiplies by $c$ so that the gradient clause $|\nabla\theta(\tau)|\ge A/2$ still holds. Oddness, compact support, the smooth-force conditions and the bound on $|\theta|$ all survive multiplication by a positive constant. The Lipschitz class maps to itself in the same way, and so the uniqueness clause carries over.

The default library applies the lemma at $\kappa'=1$. The affine-core theorem of [An exactly affine core](#/chapter/an-exactly-affine-core), taken at the amplitude $A_0=1$ and one cutoff, gives the body at $\kappa=1$ as [[BoussinesqBlowup.gradientBlowupAt_one_of_affineCore]], and the theorem for every $\kappa$ follows.

```lean
-- from BoussinesqBlowup.Outline
theorem gradientBlowup_of_affineCore : GradientBlowup :=
  gradientBlowup_iff.2 fun κ hκ ↦
    boussinesq_rescale κ 1 hκ one_pos gradientBlowupAt_one_of_affineCore
```

The original planar proof applies it at $\kappa'=10^5$, the constant at which the tower of the next chapters is built, as `BoussinesqBlowup.gradientBlowupAt_of_windows` (`BoussinesqBlowup/Original/Outline.lean`). Its last step is three lines.

```lean
-- from BoussinesqBlowup.Original.Outline
theorem gradientBlowup_of_windows (hB : BogovskiiAnnulusR2) (hP : PotentialTheoryR2) (hW : LandingWindowsW) (hU : FlatWindowsUndressed) :
    GradientBlowup := by
  rw [gradientBlowup_iff]
  intro κ hκ
  exact boussinesq_rescale κ 1e5 hκ (by norm_num) (gradientBlowupAt_of_windows hB hP hW hU)
```

The four hypotheses are two results from the literature, a Bogovskii operator on an annulus and a piece of potential theory in the plane, and two families of numerical windows for the reduced ODE. [The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass) shows how the original proof discharges each, and after that nothing is assumed.

The mechanism of this chapter is local and linear: a pinned point, a torque, a plane wave that is an exact solution, a growth rate $\sqrt{\kappa A}$ and a clock that turns tilt into shear. The difficulty of the construction is everything else. The layers are not plane waves far from the origin, they must be cut off, their errors must be controlled, and infinitely many of them must be stacked so that the force stays smooth. [The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass) maps how the proof does it.
