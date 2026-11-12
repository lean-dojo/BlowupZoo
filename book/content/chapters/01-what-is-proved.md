---
number: 1
slug: what-is-proved
title: What is proved
summary: The five results exactly as their challenge files state them. For Alpöge and Buckmaster, forced Boussinesq in the plane for every buoyancy constant, forced Euler in three dimensions with a diverging Beale, Kato and Majda integral, and forced Boussinesq from an explicit datum at rest, with the short step from the proved statement to the challenge. For OpenAI, the Clay breakdown alternatives (C) and (D) for Navier–Stokes and the unforced Euler singularity with its maximal lifespan, with the encoding choices that make the statements faithful. Then what the Comparator and its list of axioms establish.
phases: [statements]
---

::: plain
Five results are proved. Each says that a fluid which starts smooth develops an infinite gradient or an infinite speed at a finite time. Three of them, due to Alpöge and Buckmaster, push the fluid with a smooth force. Of the two due to OpenAI, the Navier–Stokes result is forced and the Euler result is not. The statements are written in five short files that use only the standard mathematics library of Lean, so a reader can check what is claimed without reading the long constructions. A separate program then confirms that the long proofs prove exactly those statements.
:::

Each statement lives in a short challenge file that imports Mathlib and nothing else. The Boussinesq file has 88 lines, the forced Euler file 75, the file for the theorem from an explicit datum 279, the Navier–Stokes file 286 and the unforced Euler file 186. A file defines the derivatives, the equations and the solution classes from scratch, states its theorems, and proves them with `sorry`. Most of the Lean quoted here comes from those files. The rest of the book explains the proofs, which sit in separate libraries and are joined to the challenges by the {{c01.comparator}}.

## The Alpöge–Buckmaster theorems

The mathematics is from two manuscripts of Levent Alpöge and Tristan Buckmaster, one on the Boussinesq equations and one on the Euler equations [@alpoge_buckmaster]. They are not public, so I follow their Lean proofs in fluid_lean [@fluid_lean] and cite Lean declarations instead. Two of their theorems are about the Boussinesq equations in the plane, where a temperature is carried by the flow and warm fluid is pushed up. The third is about the Euler equations in three dimensions. In all three a force is applied from outside, and in all three the force stays smooth, with every derivative bounded, right up to the time at which the solution breaks down. The singularity is made by the fluid.

![A table with sixteen rows and three columns headed Boussinesq, Euler and affine core. Filled dots mark which clause each theorem contains, empty circles mark clauses it does not state.](assets/ch01-clauses.png "The clauses of the three Alpöge–Buckmaster statements side by side, read from the challenge files. A filled dot means the statement contains the clause. The Euler statement has no temperature, so the rows about θ are empty for it. The affine core statement fixes κ = 1 and the initial data, and adds the rows about one supporting ball, the Biot-Savart law and the pressure at the origin.")

### The forced Boussinesq system

::: plain
The Boussinesq equations describe a fluid whose density changes slightly with temperature. The temperature is carried along by the flow, and warm fluid feels a push upward proportional to how warm it is. Two outside forces are added, one that heats or cools and one that pushes the fluid, and the question is what these equations do when both forces are smooth.
:::

The unknowns are a temperature $\theta(t,x)\in\mathbb R$, a velocity $u(t,x)\in\mathbb R^2$ and a pressure $p(t,x)$, for $t\ge0$ and $x\in\mathbb R^2$. The forces are a heat source $f_\theta(t,x)$ and a body force $f_u(t,x)\in\mathbb R^2$. With a buoyancy constant $\kappa>0$ the equations are

$$
\partial_t\theta+u\cdot\nabla\theta=f_\theta,\qquad
\partial_t u+(u\cdot\nabla)u+\nabla p=\kappa\,\theta\,e_1+f_u,\qquad
\nabla\cdot u=0 .
$$

Coordinates are numbered from 0, as in the Lean source. A point is $x=(x_0,x_1)$, the coordinate $x_1$ is vertical, and $e_1$ is the upward unit vector. The first equation transports temperature. The second is Newton's law for a fluid parcel, with the pressure gradient, the buoyancy $\kappa\theta e_1$ and the force. The third says the flow neither compresses nor expands.

The challenge file builds this system from Mathlib's derivative `fderiv`. Its first definitions are the plane, the unit vectors, the partial derivatives and the few differential operators the equations use.

```lean
-- from ComparatorChallenges.BoussinesqBlowup
abbrev R2 := EuclideanSpace ℝ (Fin 2)

def e (i : Fin 2) : R2 := EuclideanSpace.single i (1 : ℝ)

def pd (i : Fin 2) (g : R2 → ℝ) (x : R2) : ℝ := fderiv ℝ g x (e i)

def pdt (g : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ := derivWithin (fun τ => g τ x) (Ici 0) t

def gradSize (g : R2 → ℝ) (x : R2) : ℝ := ‖fderiv ℝ g x‖

def curl2 (u : R2 → R2) (x : R2) : ℝ :=
  pd 0 (fun y => (u y) 1) x - pd 1 (fun y => (u y) 0) x
```

Three details matter later. The time derivative `pdt` is taken within $[0,\infty)$, so at $t=0$ it is a one-sided derivative and the equations hold at the initial time too. The size `gradSize g x` is the norm of the derivative of $g$ at $x$ as a linear map, and on Euclidean $\mathbb R^2$ that is the length $|\nabla g(x)|$. The planar curl is the scalar $\omega=\partial_0u_1-\partial_1u_0$, the vorticity, which measures how fast the fluid spins. The file also defines the divergence `div2` and the transport term `advect u g x`, which is $u_0\partial_0g+u_1\partial_1g$ at $x$.

A {{c01.classical-solution}} on $[0,T)$ is then a record of seven facts.

```lean
-- from ComparatorChallenges.BoussinesqBlowup
structure ClassicalBoussinesq (κ T : ℝ) (θ p : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2)
    (fθ : ℝ → R2 → ℝ) : Prop where
  smoothθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 => θ z.1 z.2) (Ico 0 T ×ˢ univ)
  smoothu : ContDiffOn ℝ ∞ (fun z : ℝ × R2 => u z.1 z.2) (Ico 0 T ×ˢ univ)
  smoothp : ContDiffOn ℝ ∞ (fun z : ℝ × R2 => p z.1 z.2) (Ico 0 T ×ˢ univ)
  divFree : ∀ t ∈ Ico 0 T, ∀ x, div2 (u t) x = 0
  finiteEnergy : ∀ t ∈ Ico 0 T, MemLp (u t) 2 volume ∧ MemLp (θ t) 2 volume
  eqθ : ∀ t ∈ Ico 0 T, ∀ x, pdt θ t x + advect (u t) (θ t) x = fθ t x
  equ : ∀ t ∈ Ico 0 T, ∀ x, ∀ i : Fin 2,
    pdt (fun τ y => (u τ y) i) t x + advect (u t) (fun y => (u t y) i) x + pd i (p t) x
      = κ * θ t x * (if i = 1 then 1 else 0) + (fu t x) i
```

The three fields are $C^\infty$ jointly in time and space on $[0,T)\times\mathbb R^2$. The velocity is divergence-free at every point. At every time both the velocity and the temperature are square integrable, so the kinetic energy $\tfrac12\int|u|^2$ is finite. The last two fields are the equations, written out component by component: the factor `if i = 1 then 1 else 0` puts the buoyancy in the vertical component only. Nothing is said about $t=T$. The solution exists on the half-open interval, and the theorem is about what happens as $t$ approaches $T$ from below.

### Smooth forces and oddness

::: plain
A force could make anything happen, so the statement has to tie the force down. It asks that the force be infinitely smooth, stay inside one fixed ball, and have every derivative bounded all the way to the final time. It also asks that everything be odd, meaning that the value at the mirror point through the origin is the negative of the value at the original point.
:::

The force condition is the same for all three theorems, and the Euler file repeats it word for word. It is stated for a scalar function on $[0,T)\times E$, and the velocity force is asked to satisfy it one component at a time.

```lean
-- from ComparatorChallenges.BoussinesqBlowup
structure SmoothForce {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (F : ℝ × E → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ F (Ico 0 T ×ˢ univ)
  support : ∃ Rball : ℝ, ∀ t ∈ Ico 0 T, ∀ x : E, Rball < ‖x‖ → F (t, x) = 0
  bounded : ∀ k : ℕ, ∃ M : ℝ, ∀ z ∈ Ico 0 T ×ˢ (univ : Set E),
    ‖iteratedFDerivWithin ℝ k F (Ico 0 T ×ˢ univ) z‖ ≤ M
```

A {{c01.smooth-force}} in this sense is $C^\infty$ on $[0,T)\times E$. One radius works for all times, so the force never leaves a fixed ball. And for each order $k$ the $k$-th derivative, in time and space together, is bounded on the whole of $[0,T)\times E$. The bound may grow with $k$ but not with $t$. This is the clause with teeth. A function whose derivative of order $k+1$ is bounded has a Lipschitz derivative of order $k$, so every derivative of the force is uniformly continuous and extends continuously to the closed interval $[0,T]$. The force arrives at the blowup time as smooth as it started. Whatever goes wrong at $T$, the force did not do it.

The second condition is a symmetry. A pair $(\theta,u)$ is in the class P when both fields are odd under the reflection $x\mapsto-x$ through the origin.

```lean
-- from ComparatorChallenges.BoussinesqBlowup
def InClassP (θ : R2 → ℝ) (u : R2 → R2) : Prop :=
  (∀ x, θ (-x) = -θ x) ∧ (∀ x, u (-x) = -u x)
```

The temperature $\theta(x)=x_0e^{-|x|^2}$ is odd, and so is any velocity field made of odd functions, like the rigid rotation $u(x)=(-x_1,x_0)$. An odd velocity satisfies $u(0)=-u(0)$, so it vanishes at the origin. The origin is then a point the flow cannot move, a stagnation point that stays put for all time. [How buoyancy grows a gradient](#/chapter/how-buoyancy-grows-a-gradient) shows how the whole construction is built around that one point.

### The Boussinesq theorem

::: plain
For every strength of buoyancy there is a smooth start and a smooth force for which the temperature stays bounded but its steepness becomes infinite at a finite time, and the spin of the fluid becomes unbounded. The solution is the only reasonable one with that start and force, so the breakdown is not the result of choosing a bad solution.
:::

Here is the first theorem as the challenge file states it.

```lean
-- from ComparatorChallenges.BoussinesqBlowup
theorem boussinesq_smooth_force_blowup :
    ∀ κ : ℝ, 0 < κ →
    ∃ (T : ℝ) (_ : 0 < T) (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2),
      ClassicalBoussinesq κ T θ p u fu fθ ∧
      (∀ t ∈ Ico 0 T, InClassP (θ t) (u t)) ∧ (∀ t ∈ Ico 0 T, InClassP (fθ t) (fu t)) ∧
      HasCompactSupport (θ 0) ∧ HasCompactSupport (u 0) ∧
      SmoothForce T (fun z => fθ z.1 z.2) ∧ (∀ i : Fin 2, SmoothForce T (fun z => (fu z.1 z.2) i)) ∧
      (∃ g : ℝ → ℝ, Tendsto g (𝓝[<] T) atTop ∧ ∀ τ ∈ Ico 0 T, ∃ x, gradSize (θ τ) x ≥ g τ) ∧
      (∃ M : ℝ, ∀ τ ∈ Ico 0 T, ∀ x, |θ τ x| ≤ M) ∧
      (∀ M : ℝ, ∃ᶠ τ in 𝓝[<] T, ∃ x, |curl2 (u τ) x| ≥ M) ∧
      (∀ T' < T, 0 < T' → InLipschitzClass κ T' θ u fθ fu) ∧
      (∀ T' < T, 0 < T' → ∀ θ' u', InLipschitzClass κ T' θ' u' fθ fu →
          θ' 0 = θ 0 → u' 0 = u 0 → ∀ t ∈ Icc 0 T', θ' t = θ t ∧ u' t = u t) := by
```

In words, for every $\kappa>0$ there are a time $T>0$, fields $\theta,p,u$ and forces $f_\theta,f_u$ such that the following hold.

1. **Classical solution.** $(\theta,u,p)$ is a classical solution of the forced Boussinesq system on $[0,T)$, as above.
2. **Oddness.** At every $t\in[0,T)$ the pair $(\theta(t),u(t))$ is odd, and so is the pair of forces $(f_\theta(t),f_u(t))$.
3. **Compact data.** The initial temperature $\theta(0)$ and the initial velocity $u(0)$ vanish outside a bounded set.
4. **Smooth forces.** $f_\theta$ and both components of $f_u$ are smooth forces on $[0,T)$ in the sense of [[BoussinesqBlowup.SmoothForce]].
5. **Gradient blowup.** Some function $g$ tends to $+\infty$ as $\tau\to T^-$, and for each $\tau\in[0,T)$ some point $x$ has $|\nabla\theta(\tau,x)|\ge g(\tau)$. So $\sup_x|\nabla\theta(\tau,x)|\to\infty$ as $\tau\to T^-$. This is a limit, not a limit superior: the gradient does not come back down.
6. **Bounded temperature.** One constant $M$ bounds $|\theta|$ on all of $[0,T)\times\mathbb R^2$. The temperature does not grow. Only its slope does.
7. **Unbounded vorticity.** For every $M$ there are times $\tau$ arbitrarily close to $T$ at which $|\omega(\tau,x)|\ge M$ somewhere. The symbol `∃ᶠ τ in 𝓝[<] T` reads "frequently as $\tau$ approaches $T$ from below", so $\limsup_{\tau\to T^-}\sup_x|\omega(\tau,x)|=\infty$.
8. **A Lipschitz class solution.** For each $0<T'<T$ the pair $(\theta,u)$ lies in the class [[BoussinesqBlowup.InLipschitzClass]] on $[0,T']$, described in the next section.
9. **Uniqueness.** On each such $[0,T']$ any other pair $(\theta',u')$ in that class, with the same forces and the same initial values, equals $(\theta,u)$ at every time.

The filter `𝓝[<] T` in clauses 5 and 7 is Mathlib's way of saying "as $\tau$ tends to $T$ from the left". `Tendsto g (𝓝[<] T) atTop` is the usual $\lim_{\tau\to T^-}g(\tau)=+\infty$. Stating clause 5 through a lower bound $g$ keeps the statement free of suprema, which would need a separate argument that they are finite before $T$.

Clause 6 is what one expects of transport. Along a particle path $\theta$ changes only by the integral of $f_\theta$ along the path, and $f_\theta$ is bounded. The clause makes the character of the blowup plain. The temperature stays between $-M$ and $M$ while its gradient becomes infinite, so the temperature develops a front of ever steeper slope. The velocity gradient follows, since clause 7 says the vorticity is unbounded too.

Clauses 8 and 9 answer an objection. A statement that some solution blows up would be weak if the equations had other solutions with the same data and force that stay tame. On every interval $[0,T']$ strictly before the blowup, the constructed solution is the only one in a class that asks much less than smoothness. The next section says what that class asks.

### The Lipschitz class

::: plain
To say that no other solution exists, one has to say what counts as a solution. The class used here allows fields that are only Lipschitz, with bounded energy and bounded slopes, and asks the momentum equation to hold only on average against smooth test fields. The pressure then drops out entirely.
:::

The {{c01.lipschitz-class}} is a record of six facts about a pair $(\theta,u)$ on a closed interval $[0,T']$.

```lean
-- from ComparatorChallenges.BoussinesqBlowup
structure InLipschitzClass (κ T' : ℝ) (θ : ℝ → R2 → ℝ) (u : ℝ → R2 → R2)
    (fθ : ℝ → R2 → ℝ) (fu : ℝ → R2 → R2) : Prop where
  lip : LocallyLipschitzOn (Icc 0 T' ×ˢ univ) (fun z : ℝ × R2 => (θ z.1 z.2, u z.1 z.2))
  energy : ∃ M, ∀ t ∈ Icc 0 T', MemLp (u t) 2 volume ∧ MemLp (θ t) 2 volume ∧
    (eLpNorm (u t) 2 volume).toReal ≤ M ∧ (eLpNorm (θ t) 2 volume).toReal ≤ M
  gradBounded : ∃ M, ∀ t ∈ Icc 0 T', ∀ x, ‖fderiv ℝ (θ t) x‖ ≤ M ∧ ‖fderiv ℝ (u t) x‖ ≤ M
  divFree : ∀ t ∈ Icc 0 T', ∀ᵐ x ∂(volume : Measure R2), div2 (u t) x = 0
  solvesθAE : ∀ᵐ z : ℝ × R2 ∂(volume.restrict (Icc 0 T' ×ˢ univ)),
    pdt θ z.1 z.2 + advect (u z.1) (θ z.1) z.2 = fθ z.1 z.2
...
```

The fields are locally Lipschitz in time and space together. Their $L^2$ norms are bounded by one constant on $[0,T']$, and so are their spatial derivatives, pointwise. A Lipschitz function is differentiable almost everywhere, by Rademacher's theorem, so the divergence and the temperature equation are asked to hold almost everywhere. The pressure appears nowhere.

The last field is the momentum equation in {{c01.weak-form}}. It is tested against every smooth, compactly supported vector field $\varphi(t,x)$ that is supported in $(0,T')\times\mathbb R^2$ and divergence-free in $x$ at each time.

```lean
-- from ComparatorChallenges.BoussinesqBlowup
  solvesuWeak : ∀ φ : ℝ × R2 → R2, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo 0 T' ×ˢ univ → (∀ z : ℝ × R2, div2 (fun y => φ (z.1, y)) z.2 = 0) →
    ∫ z : ℝ × R2, ∑ i : Fin 2,
      ( (u z.1 z.2) i * deriv (fun τ => (φ (τ, z.2)) i) z.1
        + ∑ j : Fin 2, (u z.1 z.2) i * (u z.1 z.2) j * pd j (fun y => (φ (z.1, y)) i) z.2
        + (κ * θ z.1 z.2 * (if i = 1 then 1 else 0) + (fu z.1 z.2) i) * (φ z) i ) = 0
```

The integral is what a smooth solution gives after one integration by parts. Multiply the momentum equation by $\varphi$ and integrate over space and time:

$$
\iint\bigl(\partial_tu+(u\cdot\nabla)u+\nabla p-\kappa\theta e_1-f_u\bigr)\cdot\varphi=0 .
$$

Move the time derivative onto $\varphi$, which vanishes near $t=0$ and $t=T'$, to get $-\iint u\cdot\partial_t\varphi$. Write $(u\cdot\nabla)u_i=\sum_j\partial_j(u_iu_j)$, which uses $\nabla\cdot u=0$, and move that derivative onto $\varphi$ to get $-\iint\sum_{i,j}u_iu_j\,\partial_j\varphi_i$. The pressure term becomes $-\iint p\,\nabla\cdot\varphi$, which is zero because $\varphi$ is divergence-free. Changing the overall sign leaves

$$
\iint\sum_i\Bigl(u_i\,\partial_t\varphi_i+\sum_ju_iu_j\,\partial_j\varphi_i+(\kappa\theta\,\delta_{i1}+f_{u,i})\,\varphi_i\Bigr)=0,
$$

the Lean integral term by term. Every derivative now falls on $\varphi$, so the identity makes sense for any $u$ that is merely locally square integrable, and the pressure has gone. A classical solution on $[0,T)$ with bounded energy and bounded slopes on $[0,T']$ is in this class, which is clause 8. The class being pressure-free is what makes clause 9 provable by an energy estimate. [Uniqueness without the pressure](#/chapter/uniqueness-without-the-pressure) gives that proof.

The Bochner integral of Mathlib is defined to be $0$ when the integrand is not integrable. For the constructed solution the integrand is continuous with compact support, so the integral is an honest Lebesgue integral. For a competitor $(\theta',u')$ in the class the fields are bounded on the support of $\varphi$, which is compact, so the same holds.

### The forced Euler theorem

::: plain
The second theorem is about ideal fluid in three dimensions with no temperature at all. A smooth force, kept inside a ball, drives a flow that starts smooth and loses control of its spin at a finite time. The spin grows fast enough that its total over time is infinite, which is exactly what the classical test for breakdown requires.
:::

The unknowns are a velocity $u(t,x)\in\mathbb R^3$ and a pressure $p(t,x)$ on $\mathbb R^3$, driven by a force $f(t,x)\in\mathbb R^3$:

$$
\partial_tu+(u\cdot\nabla)u+\nabla p=f,\qquad\nabla\cdot u=0 .
$$

The Euler challenge file repeats the planar definitions for $\mathbb R^3$ (`R3`, `e3`, `pd3`, `pdt3`, `div3`, `advect3`) and adds the three-dimensional curl. A classical solution is the record [[EulerBlowup.ClassicalEuler]], with the same fields as its planar cousin minus the temperature: $u$ and $p$ smooth on $[0,T)\times\mathbb R^3$, $u(t)$ divergence-free and square integrable, and the momentum equation at every point. The theorem reads as follows.

```lean
-- from ComparatorChallenges.EulerBlowup
theorem euler_smooth_force_blowup :
    ∃ (T : ℝ) (_ : 0 < T) (u f : ℝ → R3 → R3) (p : ℝ → R3 → ℝ),
      ClassicalEuler T u f p ∧
      HasCompactSupport (u 0) ∧
      (∀ i : Fin 3, SmoothForce T (fun z => (f z.1 z.2) i)) ∧
      (∃ g : ℝ → ℝ, Tendsto g (𝓝[<] T) atTop ∧ ∀ τ ∈ Ico 0 T, ∃ x, ‖curl3 (u τ) x‖ ≥ g τ) ∧
      (∀ M : ℝ, ∃ T' ∈ Ico 0 T, ∃ g : ℝ → ℝ, (∀ τ ∈ Icc 0 T', 0 ≤ g τ ∧ ∃ x, ‖curl3 (u τ) x‖ ≥ g τ) ∧
          IntervalIntegrable g volume 0 T' ∧ ∫ τ in (0 : ℝ)..T', g τ ≥ M) ∧
      (∀ T' < T, 0 < T' → InLipschitzClass3 T' u f) ∧
      (∀ T' < T, 0 < T' → ∀ u', InLipschitzClass3 T' u' f → u' 0 = u 0 →
          ∀ t ∈ Icc 0 T', u' t = u t) := by
```

There exist $T>0$, a velocity, a force and a pressure with these properties.

1. **Classical solution** of the forced Euler equations on $[0,T)$.
2. **Compact data.** $u(0)$ vanishes outside a bounded set.
3. **Smooth force.** Each of the three components of $f$ is a smooth force on $[0,T)$, with one supporting ball and every derivative bounded.
4. **Vorticity blowup.** Some $g$ tends to $+\infty$ as $\tau\to T^-$ with $|\operatorname{curl}u(\tau,x)|\ge g(\tau)$ at some point for each $\tau$. So $\|\omega(\tau)\|_\infty\to\infty$.
5. **The {{c01.bkm-integral}} diverges.** For every $M$ there are $T'<T$ and an integrable $g\ge0$ on $[0,T']$ that lies below the vorticity maximum at each time, with $\int_0^{T'}g\ge M$. So $\int_0^T\|\omega(\tau)\|_\infty\,d\tau=\infty$.
6. **A Lipschitz class solution** on every $[0,T']$ with $T'<T$, in the class [[EulerBlowup.InLipschitzClass3]].
7. **Uniqueness** in that class, for the same force and the same initial velocity.

Clause 5 is the one that places this theorem in the classical theory. Beale, Kato and Majda proved that a smooth solution of the Euler equations in three dimensions can be continued past $T$ whenever $\int_0^T\|\omega(t)\|_\infty\,dt$ is finite [@beale1984]. Divergence of this integral is the classical signature of breakdown, and clause 5 says the constructed solution has it. It is not implied by clause 4. The function $g(\tau)=(T-\tau)^{-1/2}$ tends to infinity, but its integral over $[0,T)$ is $2\sqrt T$, which is finite. A vorticity that grew only like that would satisfy clause 4 and not clause 5, so the statement asks for both.

The Lipschitz class for Euler asks for a locally Lipschitz velocity with one bound on its $L^2$ norm and its derivative on $[0,T']$, divergence-free almost everywhere, and the weak form without the buoyancy term.

```lean
-- from ComparatorChallenges.EulerBlowup
structure InLipschitzClass3 (T' : ℝ) (u f : ℝ → R3 → R3) : Prop where
  lip : LocallyLipschitzOn (Icc 0 T' ×ˢ univ) (fun z : ℝ × R3 => u z.1 z.2)
  energyGrad : ∃ M, ∀ t ∈ Icc 0 T', MemLp (u t) 2 volume ∧
    (eLpNorm (u t) 2 volume).toReal ≤ M ∧ ∀ x, ‖fderiv ℝ (u t) x‖ ≤ M
  divFree : ∀ t ∈ Icc 0 T', ∀ᵐ x ∂(volume : Measure R3), div3 (u t) x = 0
...
```

The Euler statement has no oddness clause and says nothing about the shape of the initial velocity beyond its compact support. The construction behind it is a ring of fluid spinning about an axis, and in each cross-section of the ring the angular momentum of the fluid does what the temperature did in the plane. [Swirl plays temperature](#/chapter/swirl-plays-temperature) sets that up. None of this structure is part of the claim, which is only the seven clauses above.

### The theorem from an explicit datum

::: plain
The third theorem names its starting point. The fluid is at rest and the temperature is a single sine wave, cut off smoothly far from the origin. From this one explicit start, a smooth force again produces an infinitely steep temperature gradient at a finite time, and the velocity is the one the vorticity determines through the classical Biot-Savart law.
:::

The first theorem only says that some data blow up. The third fixes them. It works at $\kappa=1$ and has two parameters: a number $A_0\ge1$, the size of the initial temperature gradient at the origin, and a radial cutoff $\chi_0$. The challenge file defines the frequency, the cutoff condition and the initial temperature in the namespace `AffineCore.External`.

```lean
-- from ComparatorChallenges.AffineCore
def datumN0 (A₀ : ℝ) : ℕ := ⌈Real.sqrt A₀ / 2⌉₊
```

```lean
-- from ComparatorChallenges.AffineCore
def IsRadialCutoff (χ₀ : R2 → ℝ) : Prop :=
  ContDiff ℝ ∞ χ₀ ∧ HasCompactSupport χ₀ ∧ (∀ x y : R2, ‖x‖ = ‖y‖ → χ₀ x = χ₀ y) ∧
    ∀ x : R2, ‖x‖ < 2 → χ₀ x = 1
```

```lean
-- from ComparatorChallenges.AffineCore
def thetaIn (A₀ : ℝ) (χ₀ : R2 → ℝ) (x : R2) : ℝ :=
  -(A₀ / (datumN0 A₀ : ℝ)) * Real.sin ((datumN0 A₀ : ℝ) * x 1) * χ₀ x
```

So $N_0=\lceil\sqrt{A_0}/2\rceil$, a positive integer, and

$$
\theta_0(x)=-\frac{A_0}{N_0}\,\sin(N_0x_1)\,\chi_0(x),
$$

where $\chi_0$ is smooth, compactly supported, a function of $|x|$ alone, and equal to $1$ on the open disc of radius $2$. The prose comments of the challenge file number coordinates from 1 and write $\sin(N_0x_2)$. The Lean term is `x 1`, which is the vertical coordinate $x_1$ of this book. The initial velocity `uIn` is the zero field.

Take $A_0=16$. Then $\sqrt{16}/2=2$, so $N_0=2$, the amplitude is $A_0/N_0=8$, and $\theta_0=-8\sin(2x_1)$ on the disc $|x|<2$. The temperature is odd, since $\sin$ is odd and $\chi_0$ is even. At the origin its gradient is $(0,-A_0)=(0,-16)$, and this holds for every choice: $\partial_1\theta_0(0)=-(A_0/N_0)\cdot N_0=-A_0$. The temperature decreases upward, so warm fluid sits below cold fluid, the unstable arrangement. Near the origin $\theta_0$ is close to the affine function $-A_0x_1$, which is where the construction gets its name. Within one percent, $\sin y\ge0.99\,y$ for $0\le y\le0.2453$, so $\theta_0$ is within one percent of $-A_0x_1$ on the disc of radius $0.2453/N_0$. For $A_0=1$, $16$ and $100$ the frequencies are $N_0=1$, $2$ and $5$ and those radii are $0.2453$, $0.1227$ and $0.0491$.

![Three heat maps of the initial temperature for A0 equal to 1, 16 and 100, each with horizontal stripes whose number grows with A0, a dashed circle of radius 2 where the cutoff equals one, and a small circle at the origin. Below them, the temperature along the vertical axis against the affine function.](assets/ch01-datum.png "The initial temperature θ₀ = −(A₀/N₀) sin(N₀x₁)χ₀ for A₀ = 1, 16 and 100, where N₀ = 1, 2 and 5 and the maximum of |θ₀| is 1, 8 and 20. The dashed circle is |x| = 2, inside which χ₀ = 1. The small circle marks where θ₀ stays within one percent of the affine function −A₀x₁, of radius 0.2453, 0.1227 and 0.0491. The lower panel compares θ₀ with −A₀x₁ along the vertical axis. The cutoff is a standard smooth radial step from 1 at radius 2 to 0 at radius 3.")

The statement itself is a proposition `Theorem1`, and the headline theorem asserts it. Here it is with the clauses it shares with the first theorem elided.

```lean
-- from ComparatorChallenges.AffineCore
def Theorem1 : Prop :=
  ∀ A₀ : ℝ, 1 ≤ A₀ → ∀ χ₀ : R2 → ℝ, IsRadialCutoff χ₀ →
  ∃ (T : ℝ) (_ : 0 < T) (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2),
    ClassicalBoussinesq 1 T θ p u fu fθ ∧ (∀ t ∈ Ico 0 T, InClassP (θ t) (u t)) ∧
...
    θ 0 = thetaIn A₀ χ₀ ∧ u 0 = uIn ∧
...
    (∃ R : ℝ, ∀ t ∈ Ico 0 T, ∀ x : R2, R < ‖x‖ →
        θ t x = 0 ∧ curl2 (u t) x = 0 ∧ fθ t x = 0 ∧ fu t x = 0) ∧
    (∀ t ∈ Ico 0 T, Differentiable ℝ (newtonPotential (curl2 (u t))) ∧
        ∀ x : R2, u t x = biotSavart (curl2 (u t)) x) ∧
    (∀ t ∈ Ico 0 T, p t 0 = 0) ∧
    (∀ M : ℝ, ∀ᶠ τ in 𝓝[<] T, ∃ x, gradSize (θ τ) x ≥ M) ∧
...
```

```lean
-- from ComparatorChallenges.AffineCore
theorem forced_boussinesq_affine_core_blowup : AffineCore.External.Theorem1 := by
```

For every $A_0\ge1$ and every radial cutoff $\chi_0$ there are $T>0$ and fields with the following properties, beyond the classical solution, the oddness, the compact data, the smooth forces, the bounded temperature, the unbounded vorticity, the Lipschitz class and uniqueness, which read exactly as in the first theorem with $\kappa=1$.

1. **The datum.** $\theta(0)=\theta_0$ and $u(0)=0$. The fluid starts at rest.
2. **One ball.** A single radius $R$ contains the supports of $\theta(t)$, of the vorticity $\omega(t)$ and of both forces at every $t\in[0,T)$. The ball need not contain the support of the velocity, since a velocity with compactly supported vorticity in the plane decays only like $1/|x|$ in general.
3. **The Biot-Savart law.** At every time the velocity is the one its vorticity determines.
4. **Pressure normalized.** $p(t,0)=0$. The equations fix the pressure only up to a function of time, and this choice removes it.
5. **Gradient blowup.** For every $M$, from some time on before $T$, some point has $|\nabla\theta|\ge M$. This is the statement $\sup_x|\nabla\theta(\tau,x)|\to\infty$ once more, written with `∀ᶠ` ("eventually") instead of a lower bound $g$. The two forms are equivalent.

Clause 3 needs the Newtonian potential. With the logarithmic kernel $G(z)=(2\pi)^{-1}\log|z|$, the potential of a function $F$ is $(G*F)(x)=\int G(x-y)F(y)\,dy$, and the Biot-Savart velocity of a vorticity $\zeta$ is the perpendicular gradient of its potential.

```lean
-- from ComparatorChallenges.AffineCore
def Gfun (z : R2) : ℝ := (2 * π)⁻¹ * Real.log ‖z‖
...
def newtonPotential (F : R2 → ℝ) (x : R2) : ℝ := ∫ y, Gfun (x - y) * F y
...
def biotSavart (ζ : R2 → ℝ) : R2 → R2 := perpGrad (newtonPotential ζ)
```

Here `perpGrad` $\psi=\nabla^\perp\psi=(-\partial_1\psi,\partial_0\psi)$. Since $\Delta(G*\zeta)=\zeta$, the curl of $\nabla^\perp(G*\zeta)$ is $\partial_0\partial_0\psi+\partial_1\partial_1\psi=\zeta$, and its divergence is zero. In the plane a divergence-free velocity is not fixed by its vorticity alone, because a constant flow or a linear strain can be added without changing the curl. The clause rules this out and makes $u$ the decaying velocity of its vorticity. It also asks the potential to be differentiable, so that `perpGrad` means what it says. Since $\omega(t)$ is continuous with compact support, the integral defining the potential is an ordinary convergent integral.

The name "affine core" refers to the proof. Near the origin the constructed fields are exactly affine, so on that core the equations reduce to a closed matrix differential equation with no approximation left in it. [An exactly affine core](#/chapter/an-exactly-affine-core) explains it. The core and its radius are not part of the statement.

### From the proved statement to the challenge

::: plain
The proof produces more than the challenge asks for. It records a staircase of times and heights, and at each time the gradient is at least half the height of the current step. Turning that into the function that tends to infinity takes five lines.
:::

The Boussinesq construction proves a stronger statement, [[BoussinesqBlowup.GradientBlowup]]. It has the same fields and clauses, but instead of an unnamed lower bound $g$ it provides a staircase and reads the gradient off it. A staircase for a time $T$ is an increasing sequence of times tending to $T$ with a sequence of heights that grow faster than any exponential.

```lean
-- from BoussinesqBlowup.Main
structure Staircase (T : ℝ) where
  t : ℕ → ℝ
  A : ℕ → ℝ
  t_zero : t 0 = 0
  t_strictMono : StrictMono t
  t_lt : ∀ n, t n < T
  t_tendsto : Tendsto t atTop (𝓝 T)
  A_pos : ∀ n, 0 < A n
  superexp : ∀ q : ℝ, ∀ᶠ n in atTop, A (n + 1) ≥ q ^ n * A n
```

The stage of a time $\tau$ is the index of the last step it has passed, $\mathrm{stage}(\tau)=\sup\{n:t_n\le\tau\}$, which is [[BoussinesqBlowup.Staircase.stage]]. For $\tau<T$ that set is finite because $t_n\to T$, and it contains $0$ because $t_0=0$. The staircase statement then says that for each $\tau\in[0,T)$ some point has $|\nabla\theta(\tau,x)|\ge A_{\mathrm{stage}(\tau)}/2$, and that $A_{\mathrm{stage}(\tau)}\to\infty$ as $\tau\to T^-$. The heights are those of the flat background of each stage in the construction. [Reading off the blowup](#/chapter/reading-off-the-blowup) proves the bound, and the numbers are striking. At $\kappa=10^5$, with a first height of $1$, the next heights are at least about $10^{23}$, $10^{124}$ and $10^{882}$.

The whole solution module is the step from that statement to the challenge. It unpacks the thirteen clauses of the library theorem [[BoussinesqBlowup.Num.Cert.gradientBlowup]], passes eleven of them on in the order the challenge wants, and builds $g$ from the staircase. In the default library that theorem comes from the theorem with an explicit datum above: its solution at the buoyancy constant $1$, with the temperature rescaled, serves every $\kappa>0$ ([The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass/from-one-buoyancy-constant-to-all)). The original proof, by the planar tower of Part I and its interval certificates, is kept as the library `BoussinesqBlowupOriginal`, where the same statement is `BoussinesqBlowup.Original.boussinesq_smooth_force_blowup` (`BoussinesqBlowup/Original/Solution.lean`).

```lean
-- from BoussinesqBlowup.Solution
  intro κ hκ
  obtain ⟨T, hT, S, θ, p, fθ, u, fu, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    BoussinesqBlowup.Num.Cert.gradientBlowup κ hκ
  refine ⟨T, hT, θ, p, fθ, u, fu, h1, h2, h3, h5, h6, h7, h8, ?_, h11, h12, h4, h13⟩
  exact ⟨fun τ ↦ S.A (S.stage τ) / 2, h10.atTop_div_const (by norm_num), h9⟩
```

The function is $g(\tau)=A_{\mathrm{stage}(\tau)}/2$. Clause `h10` says $A_{\mathrm{stage}(\tau)}\to\infty$, so $g\to\infty$ after division by the positive constant $2$, and `h9` is the pointwise bound. The Euler solution does the same with the certified theorem [[EulerBlowup.Num.Cert.theorem01prime]] at ring radius $1$. It builds $g$ from the clause that the vorticity reaches $A_{\mathrm{stage}(\tau)}/2$ at some point of the ring, and drops the clauses the challenge does not state, among them the fact that this point lies inside the ring. The affine core solution is one line, `AffineCore.External.Theorem1.proof`, a theorem proved in the library over its own copies of the definitions.

## The OpenAI theorems

::: plain
Both OpenAI papers prove that a smooth incompressible flow in three dimensions can become singular at a finite time. For Navier–Stokes a force that stays smooth for all time drives the flow, and the result settles the breakdown alternatives of the Clay Millennium problem. For Euler there is no force at all. A theorem is only as good as the definitions it is stated with, and these two are stated with the definitions of the problem statements.
:::

I state both results as the papers do [@fefferman_clay] [@openai_ns] [@openai_euler] and as the Comparator challenge files do. The Navier–Stokes challenge states alternatives (C) and (D) as `navier_stokes_breakdown_R3` and `navier_stokes_breakdown_periodic`. The Euler challenge states `exists_compact_smooth_euler_singularity`, in which a smooth, compactly supported initial velocity develops an infinite velocity gradient. [Chapter 27](#/chapter/whole-space-and-torus-breakdown) proves the Navier–Stokes statements and [The limiting datum](#/chapter/the-limiting-datum) proves the Euler one.

### The Clay problem

::: plain
The Navier–Stokes equations balance the acceleration of each fluid parcel against pressure, {{c01.viscosity}} and an outside force, and they keep the fluid {{c01.divfree}}. Fefferman's official problem statement fixes what counts as admissible data and what counts as an acceptable solution, in two settings: all of space and a periodic box. The breakdown alternatives ask for admissible data with no acceptable solution, so every word of those two definitions matters.
:::

The Navier–Stokes equations with viscosity $\nu>0$, velocity $u(x,t)\in\mathbb R^3$, pressure $p(x,t)\in\mathbb R$ and external force $f(x,t)$ are

$$
\partial_t u + (u\cdot\nabla)u = \nu\Delta u - \nabla p + f,\qquad \nabla\cdot u = 0,\qquad u(x,0)=u^\circ(x).
$$

The left side is the acceleration of a parcel as it moves: the change of $u$ at a fixed point plus the change from being carried to a place where $u$ is different. The right side lists the forces per unit mass: viscous friction $\nu\Delta u$, which pulls the velocity toward the average of its neighbours, the pressure push $-\nabla p$, and the outside force $f$. The pressure is not given in advance: it is whatever it must be to keep $\nabla\cdot u=0$.

#### The whole space

::: plain
On all of space the data must decay fast together with every derivative, and a solution counts only if it is smooth for all time with bounded energy. The decay rules out cheating with data that are large far away, and the energy bound rules out solutions that are smooth only because they spread infinite energy through space.
:::

On $\mathbb R^3$ the initial velocity $u^\circ$ is smooth and divergence-free, and it and the force decay faster than any power together with all their derivatives:

$$
|\partial_x^\alpha u^\circ(x)|\le C_{\alpha K}(1+|x|)^{-K},\qquad
|\partial_x^\alpha\partial_t^m f(x,t)|\le C_{\alpha m K}(1+|x|+t)^{-K}\quad(t\ge 0),
$$

for every {{c01.multiindex}} $\alpha$, every $m$ and every $K$. A solution is *physically reasonable* when $u$ and $p$ are smooth on $\mathbb R^3\times[0,\infty)$ and the energy is bounded uniformly in time, $\int_{\mathbb R^3}|u(x,t)|^2\,dx<C$ for all $t\ge 0$.

The constants depend on everything: on the derivative $\alpha$, on the time order $m$ and on the power $K$. So the condition says that each derivative falls off faster than $|x|^{-K}$ for every $K$, but it may take longer to start falling for large $K$. The force has the weight $1+|x|+t$, so it must die out in time as well as in space. A force that keeps pumping energy in forever would make unbounded energy trivial. The data of the paper satisfy all of this for a plain reason: the initial velocity is zero, and the force is smooth and vanishes outside a bounded set of $(x,t)$, where the weight $(1+|x|+t)^{K}$ is bounded for each $K$.

Alternative (C) asks for data $u^\circ$, $f$ of this kind for which no physically reasonable solution exists.

#### The torus

::: plain
On the periodic box every field repeats with period one in each coordinate. There is no far away, so no energy bound is needed: a smooth periodic field has finite energy on one cell automatically.
:::

On $\mathbb R^3/\mathbb Z^3$ the data are smooth, divergence-free and periodic in each coordinate with period one, and the force decays in time: $|\partial_x^\alpha\partial_t^m f(x,t)|\le C_{\alpha m K}(1+t)^{-K}$. A solution is smooth on $\mathbb R^3\times[0,\infty)$ and periodic in space. The official statement also requires the pressure to be periodic. Alternative (D) asks for periodic data with no such solution.

The weight here is $(1+t)$ rather than $(1+|x|+t)$, because a periodic field cannot decay in space. The paper reaches (D) from its compactly supported construction. It shrinks the construction by a large factor $\lambda$ until it fits inside one unit cell, shifts time so that the singular time stays at one, and adds a copy in every cell. The copies have disjoint supports, so at each point at most one of them is nonzero, and the sum solves the equations exactly, nonlinear term included.

#### The Navier–Stokes challenge

The challenge file `ComparatorChallenges/NavierStokes.lean` is adapted from the Formal Conjectures project [@formal_conjectures] and imports only Mathlib. Each condition of the problem statement is a named structure: decay of the data, decay of the force, and a solution class whose fields are the equation, incompressibility, smoothness, and energy or periodicity. The two alternatives are its last two theorems, and their proofs are `sorry` on purpose, because a challenge file only states:

```lean
-- from ComparatorChallenges.NavierStokes
/-- (C) Breakdown of Navier–Stokes solutions on ℝ³. -/
theorem navier_stokes_breakdown_R3 (nu : ℝ) (hnu : nu > 0) :
    ∃ (u₀ : ℝ³ → ℝ³) (f : ℝ³ → ℝ → ℝ³),
    InitialVelocityConditionDecay u₀ ∧ ForceConditionDecay f ∧
    ¬ (∃ v p, NavierStokesExistenceAndSmoothnessRn nu u₀ f v p) := by
  sorry
```

```lean
-- from ComparatorChallenges.NavierStokes
/-- (D) Breakdown of Navier–Stokes Solutions on ℝ³/ℤ³. -/
theorem navier_stokes_breakdown_periodic (nu : ℝ) (hnu : nu > 0) :
    ∃ (u₀ : ℝ³ → ℝ³) (f : ℝ³ → ℝ → ℝ³),
    InitialVelocityConditionPeriodic u₀ ∧ ForceConditionPeriodic f ∧
    ¬ (∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f v p) := by
  sorry
```

The quantifier order is the one the problem asks for. The viscosity $\nu$ comes first and is arbitrary, and only then are the data chosen, so the data may depend on $\nu$. The Lean proof uses this: it builds the flow at one viscosity and reaches any $\nu>0$ by a rescaling, `scaledVelocity`, which multiplies velocity and force by $\sqrt\nu$, stretches space by the factor $\sqrt\nu$, and multiplies the pressure by $\nu$. Each of the five terms in the momentum equation then picks up the same factor $\sqrt\nu$, and time is untouched, so the singular time stays at one. The conclusion is a negated existential: no pair $(v,p)$ at all is a solution with the given data.

::: details The data conditions in Lean

[[NavierStokes.Comparator.InitialVelocityConditionDecay]] asks for `div_free`, `smooth` and the decay bound `‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K` for every $m$ and $K$. The $m$th {{c01.frechet}} bounds all partial derivatives of order $m$ at once, so this is the multi-index condition above. [[NavierStokes.Comparator.ForceConditionDecay]] asks the same of $f$ in space and time jointly, with the derivative taken within $\mathbb R^3\times[0,\infty)$.

In the Lean bound the constant $C$ is chosen after $m$ and $K$, which matches the subscripts in $C_{\alpha K}$. One Lean order $m$ covers all multi-indices $\alpha$ with $|\alpha|=m$ at once, and there are finitely many of those, so taking the largest constant over them loses nothing. For the periodic force the weight in the Lean bound is `(1 + t) ^ K`, again matching the problem.

:::

::: details The solution class in Lean

The solution class [[NavierStokes.Comparator.NavierStokesExistenceAndSmoothness]] has five fields. The momentum equation is

```lean
-- from ComparatorChallenges.NavierStokes
  navier_stokes : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      nu • Δ (v · t) x - gradient (p · t) x + f x t
```

Three encoding choices matter here. Position comes before time, `v x t`, as in the problem statement. The time derivative is a derivative within $[0,\infty)$, so at $t=0$ it is one-sided and the equation holds on the closed half-line. The divergence is the trace of the Fréchet derivative, which is the sum of the $\partial_i v_i$ wherever $v$ is differentiable. Smoothness is a separate field, `velocity_smooth`, on $\mathbb R^3\times[0,\infty)$. Lean's derivatives are total functions: `fderiv` and `derivWithin` return zero where a function is not differentiable. The equation therefore has its intended meaning only together with the smoothness fields, and the two must be read as one condition. The whole-space class [[NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessRn]] adds square integrability at each time and a single bound $E$ with $\int\|v(x,t)\|^2\,dx<E$ for all $t\ge 0$. The periodic class [[NavierStokes.Comparator.NavierStokesExistenceAndSmoothnessPeriodic]] adds periodicity of velocity and pressure.

The transport term `fderiv ℝ (v · t) x (v x t)` is the derivative of $v$ in space, applied to the vector $v$ itself, which is $(v\cdot\nabla)v$ written without coordinates. The order of the quantifiers in the energy bound matters too: one $E$ is chosen first and then works for every $t\ge0$. A bound that could grow with $t$ would be satisfied by many flows that spread energy slowly, and it would not be the problem's condition.

:::

#### Tensor bounds and coordinate bounds

The problem statement bounds each partial derivative $\partial_x^\alpha\partial_t^mf$, one choice of coordinate directions at a time. The Lean conditions bound the operator norm of one multilinear map, the $r$th derivative $D^rf$, which carries all directions at once. The two give the same class of data. The tensor bound controls each coordinate derivative, and in the other direction the tensor is at most a fixed multiple of the largest coordinate derivative, a multiple the constants of the decay condition absorb. This equivalence is an argument on paper. The formalization contains no Lean theorem comparing the tensor conditions with a coordinate transcription of the problem.

::: details Why the two kinds of bound agree

Evaluating $D^rf$ on $r$ coordinate unit vectors gives a partial derivative of order $r$, and unit vectors have norm one, so a bound on the tensor bounds every such partial derivative. In the other direction, expand each argument in the coordinate basis. Multilinearity writes the tensor as a sum over index lists, and the triangle inequality gives, for a space of dimension $d$,

$$
\|A\|_{\mathrm{op}}\le\sum_{I\in\{1,\ldots,d\}^r}\|A(e_{I_1},\ldots,e_{I_r})\|\le d^r\max_I\|A(e_{I_1},\ldots,e_{I_r})\| .
$$

The first inequality holds for unit arguments because each coordinate of a unit vector has size at most one. The sum has $d^r$ terms, which gives the second. Different index lists that are rearrangements of each other name the same partial derivative, since mixed partials of a smooth function commute, so the maximum runs over the multi-indices $\alpha$ with $|\alpha|=r$.

For the force, $d=4$, and Lean's norm on $\mathbb R^3\times\mathbb R$ is $\|(x,t)\|=\max(\|x\|,|t|)$, and the decay weight stays $1+\|x\|+t$. The factor $4^r$ does not change the decay rate, because the constant $C$ in `decay` may depend on the order $m$ and on the exponent $K$. At $t=0$ the Lean force condition takes `iteratedFDerivWithin` on $\mathbb R^3\times[0,\infty)$, the one-sided derivatives the problem statement means there.

The max norm on $\mathbb R^3\times\mathbb R$ changes nothing either, because the norm of a multilinear map depends on the norm of the arguments, and the max norm and the Euclidean norm on four coordinates differ by at most a factor $2$.

:::

#### Why the pressure must be periodic

Periodicity of the velocity alone does not pin down the torus problem. Take any smooth $a(t)\in\mathbb R^3$ and set

$$
v(x,t)=a(t),\qquad p(x,t)=-a'(t)\cdot x,\qquad f=0 .
$$

The velocity is constant in space, so it is periodic and divergence-free, $(v\cdot\nabla)v=0$ and $\Delta v=0$, and $\partial_tv=a'(t)=-\nabla p$. A pressure growing linearly in $x$ drives a periodic flow with any mean motion, so the class with periodic velocity alone contains solutions the torus problem was never meant to include. The problem is meant to be about a fluid on a closed box, where the pressure is a function on the box, and there such a slope is impossible. The official problem statement requires the pressure to be periodic, and the Lean class carries this requirement as the field `isOnePeriodic_pressure`.

### The Navier–Stokes theorem

::: plain
The paper proves more, and more concretely, than the alternatives ask for. The flow starts at rest and is driven by a smooth force that vanishes outside a bounded region of space and time. Its energy stays bounded while its largest speed becomes infinite as time approaches one, and a uniqueness argument turns this into alternative (C). Periodizing the construction gives (D).
:::

The paper's Theorem 1.1 reads: for every $\nu>0$ there are a force $f\in C_c^\infty(\mathbb R^3\times(0,\infty);\mathbb R^3)$, a compact set $K\subset\mathbb R^3$, and smooth fields $u$, $p$ on $\mathbb R^3\times[0,1)$ solving the equations with $u(\cdot,0)=0$, such that $\operatorname{supp}u(\cdot,t)\cup\operatorname{supp}p(\cdot,t)\subset K$ for $0\le t<1$ and

$$
\sup_{0\le t<1}\|u(t)\|_{L^2(\mathbb R^3)}<\infty,\qquad \limsup_{t\uparrow 1}\|u(t)\|_{L^\infty(\mathbb R^3)}=\infty .
$$

The first condition says the kinetic energy stays below a fixed bound up to the singular time. The second says the largest speed has no bound as $t$ approaches one. The two sit together only because the region where the speed is large shrinks fast enough. The support condition says the fluid outside $K$ never moves, and in particular the pressure has compact support, which is unusual for Navier–Stokes and comes from the explicit way the paper builds its fields.

Consequently no smooth solution with this force and zero datum can have bounded energy for all $t\ge 0$. A smooth solution with bounded energy on $[0,1]$ would agree with $u$ on $[0,1)$ by a {{c01.weakstrong}} argument, and $u$ is unbounded near $t=1$. The Lean proof of this step is in [Chapter 27](#/chapter/whole-space-and-torus-breakdown).

::: details The uniqueness step

Take the difference $w$ of the two solutions and compute how fast its energy $\int|w|^2$ can grow. The viscous term only removes energy, and the nonlinear term can add energy at a rate bounded by the size of $\nabla u$ times the energy of $w$. On any interval $[0,T]$ with $T<1$ the constructed $u$ is smooth and its gradient is bounded, so Grönwall's inequality keeps the energy of $w$ at zero, since it starts at zero. So the two solutions coincide on $[0,T]$ for every $T<1$, and a solution smooth up to $t=1$ would have bounded speed near $t=1$, which $u$ does not.

:::

::: details The Lean declarations

In Lean the theorem is [[NavierStokesR3.theorem_1_1]], a proof of [[NavierStokesR3.ProblemStatement.breakdownStatement]]. The properties of the constructed fields are the fields of [[NavierStokesR3.ProblemStatement.CandidateProperties]], one for each clause above, and a competing global solution is a [[NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution]]. The companion [[NavierStokesR3.theorem_1_1_with_initial_rest]] records that the velocity and pressure vanish for $|t|\le 3/8$, and [[NavierStokesR3.theorem_1_1_with_dissipation]] adds the energy inequality of Lemma 10.4 for the same fields. The periodic alternative comes from Corollary 10.6, [[NavierStokes.PeriodicPaper.periodic_corollary]], which periodizes the compactly supported construction.

The Comparator solution file restates these under the challenge's names. Its two proofs call the bridge, which supplies the zero datum and the force of the construction as witnesses and translates the candidate properties into the fields of the challenge's structures. The rest period $|t|\le 3/8$ is what makes the force vanish near $t=0$: the flow is identically zero there, so the equation forces $f=0$ as well.

:::

#### A worked example: unbounded speed with finite energy

Why can the speed blow up while the energy stays bounded? The paper's leading vortex core at time $t=1-\tau$ has radial width $\ell_r\asymp\tau^{1/2}$ and axial length $\ell_z\asymp\tau^{1/2-h}$, with a fixed exponent $0<h<1/100$, and on the core the swirl speed is of size $\tau^{-1/2-h}$ (paper, Section 2.1). The constants are fixed by the profile, and [The physics of the blowup](#/chapter/the-physics-of-the-blowup) explains the exponents. The core volume is of order $\ell_r^2\ell_z\asymp\tau^{3/2-h}$, so its kinetic energy is of order

$$
\tau^{-1-2h}\cdot\tau^{3/2-h}=\tau^{1/2-3h}.
$$

The first factor is the speed squared, the second is the volume, and energy is speed squared times volume. The exponent $1/2-3h$ is positive exactly when $h<1/6$, so the paper's range $h<1/100$ is well inside the safe side.

Taking $h=1/100$, the end of the allowed range, the speed grows like $\tau^{-0.51}$ and the energy in the core decays like $\tau^{0.47}$:

| $\tau$ | $\tau^{-0.51}$ | $\tau^{0.47}$ |
| --- | --- | --- |
| $10^{-2}$ | $10.5$ | $0.115$ |
| $10^{-4}$ | $110$ | $0.0132$ |
| $10^{-6}$ | $1150$ | $0.00151$ |

Each step down the table shrinks the remaining time by a factor $100$. The constants of the profile multiply both columns, so the table shows rates, not sizes. The total energy stays bounded because the rest of the flow is controlled separately. The Lean field is `energy_bounded` in [[NavierStokesR3.ProblemStatement.CandidateProperties]]. [Figure 0.5](#/chapter/the-story-without-equations/figure-ch00-timelines) sketches the time course of both theorems.


The two pictures differ in kind. For Navier–Stokes one self-similar core does all the work. For Euler infinitely many separate stages each add a finite amount, and only their accumulation is infinite.

### The unforced Euler theorem

::: plain
For Euler there is no viscosity and no force, so the singularity comes from the starting velocity alone. A smooth start has a smooth solution for a while, and its {{c01.lifespan}} is the longest time that solution lasts. The theorem gives a smooth, compactly supported starting velocity whose lifespan is finite, with the velocity gradient and the time integral of its largest {{c01.vorticity}} both unbounded at the end.
:::

The incompressible Euler equations are Navier–Stokes with $\nu=0$ and $f=0$:

$$
\partial_t u+(u\cdot\nabla)u+\nabla p=0,\qquad \nabla\cdot u=0,\qquad u(\cdot,0)=u_0 .
$$

A smooth, finite-energy initial velocity has a smooth solution on some interval $[0,T)$ [@kato1972]. Write $T^*(u_0)$ for the largest such $T$. By the Beale, Kato and Majda criterion [@beale1984], the solution continues past $T$ whenever $\int_0^T\|\operatorname{curl}u(t)\|_{L^\infty}\,dt<\infty$. So a finite $T^*$ forces this integral to diverge.

Without viscosity energy is conserved, so energy gives no warning, and the vorticity is the only quantity that can go wrong. It is stretched by the velocity gradient, and the velocity gradient is controlled by the vorticity up to a logarithm. The criterion turns that into the statement that a finite time integral of the largest vorticity keeps every higher norm finite.

The paper's Theorem 1.1 gives a smooth, compactly supported, divergence-free $u_0$ with $0<T^*(u_0)<\infty$ whose solution satisfies

$$
\limsup_{t\uparrow T^*}\|\nabla u(t)\|_{L^\infty}=\infty,\qquad \int_0^{T^*}\|\operatorname{curl}u(t)\|_{L^\infty}\,dt=\infty .
$$

The two halves are linked. The vorticity is made from the antisymmetric part of $\nabla u$, so $|\operatorname{curl}u|\le 2\|\nabla u\|$ at each point. If the gradient stayed bounded up to $T^*$, the vorticity integral over the finite interval $[0,T^*)$ would be finite. So the divergent integral forces the unbounded gradient, and the theorem records both.

#### The Euler challenge

The Euler challenge `ComparatorChallenges/Euler.lean` specializes the Navier–Stokes reference to zero viscosity and zero force. Its first theorem, [[Euler.euler_breakdown_R3]], is the Euler analogue of alternative (C): some admissible $u_0$ has no global smooth solution with bounded energy in the class [[Euler.EulerExistenceAndSmoothnessR3]].

The second theorem is the paper's result. A maximal lifespan only makes sense in a fixed solution class, because the lifespan depends on the class. In a class that asks too little, a weak solution might continue past the singular time. In a class that asks too much, local existence might fail from the start. The paper's class is the one where local existence holds by Kato's theorem: smooth in space, with all spatial derivatives in $L^2$ and continuous in time. So the question "how long does the solution last" has one answer, and that answer is $T^*$. The challenge encodes it as [[Euler.EulerSobolevExistenceAndSmoothnessR3On]], on a time set $I$. The velocity path is `SobolevSmoothOn`: every spatial jet `iteratedFDeriv ℝ m (v · t)` is square integrable and depends continuously on $t$ in $L^2$. The time derivative is a strong $L^2$ derivative $w$, itself in the same class, and the equation reads $w+(v\cdot\nabla)v=-\nabla p$ at interior times.

```lean
-- from ComparatorChallenges.Euler
theorem exists_compact_smooth_euler_singularity :
    ∃ (u₀ : ℝ³ → ℝ³) (Tstar : ℝ) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      InitialVelocityConditionDecay u₀ ∧ HasCompactSupport u₀ ∧ u₀ ≠ 0 ∧
      0 < Tstar ∧ Tstar ≤ 1 ∧
      EulerSobolevExistenceAndSmoothnessR3On (Ico 0 Tstar) u₀ v p ∧
      (∃ E : ℝ, ∀ t ∈ Ico (0 : ℝ) Tstar, (∫ x : ℝ³, ‖v x t‖ ^ 2) < E) ∧
      (∀ T : ℝ, 0 < T →
        ((∃ w q, EulerSobolevExistenceAndSmoothnessR3On (Icc 0 T) u₀ w q) ↔ T < Tstar)) ∧
      (∀ T ∈ Ioo 0 Tstar,
        (⨆ t ∈ Icc (0 : ℝ) T, velocityC1Norm (v · t)) < ⊤ ∧
        (∫⁻ t in Ico (0 : ℝ) T, vorticityNorm (v · t)) < ⊤) ∧
      Filter.limsup (fun t : ℝ => velocityC1Norm (v · t)) (𝓝[<] Tstar) = ⊤ ∧
      (∫⁻ t in Ico (0 : ℝ) Tstar, vorticityNorm (v · t)) = ⊤ ∧
      ¬ (∃ w q, EulerExistenceAndSmoothnessR3 u₀ w q) := by
  sorry
```

Read clause by clause, the datum is nonzero, compactly supported and rapidly decaying. The solution lives on $[0,T^*)$ with $0<T^*\le 1$ and bounded energy. The equivalence says $T^*$ is the maximal lifespan: a solution in the class exists on the closed interval $[0,T]$ exactly when $T<T^*$. On every shorter interval the $C^1$ norm is bounded and the vorticity integral is finite, so nothing goes wrong before $T^*$. At $T^*$ the $C^1$ norm has infinite upper limit and the vorticity integral diverges. The last clause excludes a global solution in the classical class.

The clause `u₀ ≠ 0` follows from the others, since the zero datum has the zero solution on every interval and the equivalence would then fail. Stating it makes the nontriviality visible at a glance. The equivalence is what turns "a solution on $[0,T^*)$" into "the solution, and it lasts exactly this long". Its right-to-left half is local existence up to $T^*$, and its left-to-right half says no solution in the class reaches $T^*$, which is the singularity itself.

::: details The norms in the statement

The norms take values in $[0,\infty]$, so an unbounded field has norm $\infty$ rather than a junk real value. [[Euler.velocityC1Norm]] is $\sup_x|v|+\sup_x\|\nabla v\|$, and [[Euler.vorticityNorm]] is $\sup_x|\operatorname{curl}v|$. The solution file also proves [[Euler.exists_compact_smooth_euler_gradient_blowup]], where the upper limit is taken for $\sup_x\|\nabla v(x,t)\|$ alone, which is the paper's statement.

The Lean norms take pointwise suprema over $x$. For a continuous field these suprema are the {{c01.esssup}} that define $L^\infty$ norms: a value strictly above an essential bound would persist on an open set, which has positive volume. The smoothness of each time slice is what makes the pointwise definition the intended one.

The integral `∫⁻` is the lower Lebesgue integral of a function with values in $[0,\infty]$. It always exists, so the statement that it equals `⊤` is a statement about the size of a well defined quantity, not about whether some integral happens to be defined.

:::

#### The Sobolev class and its pressure

::: plain
Two details of the class could make the statement weaker than it looks: the map to square integrable classes is total, and the pressure is barely constrained. Both are handled, and the second only strengthens the nonexistence half of the theorem.
:::

::: details The square integrable class in Lean

The Sobolev class needs the $L^2$ class of a field, and [[Euler.toL2]] is total: it returns the $L^2$ class of $f$ when $f$ is square integrable and $0$ otherwise. For a field outside $L^2$ a continuity condition on `toL2 (v · t)` would say nothing, since every such field is sent to $0$. [[Euler.SobolevSmoothOn]] rules this out with its fields `integrable` and `jets_integrable`, which ask for square integrability of the velocity and of every spatial jet at every time of $I$. The derivative witness $w$ lies in the same class, so each use of `toL2` in the equation takes the square integrable branch. On the development side, [[Euler.ComparatorBridge.toL2_field]] and [[Euler.ComparatorBridge.toL2_jet]] prove that `toL2` of a smooth $L^2$ field is its $L^2$ class, and [[Euler.ComparatorBridge.exists_sobolevSolution_iff]] shows that a solution of the challenge class on $[0,T]$ exists exactly when the construction's scalar-pressure evolution exists on $[0,T]$.

To see the trap concretely: a constant field $v\equiv c\ne0$ is not square integrable on $\mathbb R^3$, so `toL2` sends it to $0$ at every time, and a path of such fields would be continuous in $L^2$ for a vacuous reason. The `integrable` fields exclude it before continuity is ever asked.

:::

The pressure is constrained much less than the velocity. The field `pressure_differentiable` asks only that $p(\cdot,t)$ be differentiable at interior times, and only $\nabla p$ enters the equation. Adding any function of $t$ alone to $p$ gives another solution, and nothing is required of $p$ at $t=0$ or of its time regularity. A larger class makes the nonexistence half of the maximality clause stronger: no pair $(w,q)$ with $q$ of any time regularity solves the equation on $[0,T]$ for $T\ge T^*$. It also means the theorem promises nothing about the regularity of a pressure beyond what the class asks. The bridge builds the pressure of the constructed solution from the scalar pressure of the development's evolution.

## What the Comparator checks

::: plain
The Comparator is a program that checks a long proof against a short statement written separately. For a reader this splits the checking: a person reads the short challenge file, and the machine vouches that the long proof proves exactly that. It confirms that the theorem proved has exactly the type of the theorem stated and that the proof uses no assumptions beyond three standard ones, and it replays the proof in Lean's kernel.
:::

A Lean file can display a theorem that looks right and prove something else. Notation can be redefined, a definition can be weakened, an instance can hide in an implicit argument. The Comparator [@comparator] closes this gap by comparing elaborated terms rather than text. Each challenge has a small configuration next to it.

::: details The configurations and the definitions copies

```json
{
  "challenge_module": "ComparatorChallenges.BoussinesqBlowup",
  "solution_module": "BoussinesqBlowup.Solution",
  "theorem_names": [
    "boussinesq_smooth_force_blowup"
  ],
  "permitted_axioms": [
    "propext",
    "Quot.sound",
    "Classical.choice"
  ],
  "enable_nanoda": false
}
```

The forced Euler and affine core configurations differ only in the module names and in the one theorem name. The solution modules are `EulerBlowup.Solution` and `AffineCore.Solution`. The two OpenAI configurations name two theorems each, with their namespaces.

```json
{
  "challenge_module": "ComparatorChallenges.NavierStokes",
  "solution_module": "NavierStokes.Comparator.Solution",
  "enable_nanoda": false,
  "theorem_names": [
    "NavierStokes.Comparator.navier_stokes_breakdown_R3",
    "NavierStokes.Comparator.navier_stokes_breakdown_periodic"
  ],
  "permitted_axioms": [
    "propext",
    "Quot.sound",
    "Classical.choice"
  ]
}
```

For Euler the solution is `Euler.Comparator.Solution`, and the theorems are `Euler.euler_breakdown_R3` and `Euler.exists_compact_smooth_euler_singularity`.

A solution never imports its challenge. It reaches the definitions through a copy inside the library. For Boussinesq the copy is the module `BoussinesqBlowup.Main`, which imports only Mathlib and defines `R2`, `pd`, `pdt`, `gradSize`, `curl2`, `div2`, `advect`, `InClassP`, `SmoothForce`, `ClassicalBoussinesq` and `InLipschitzClass` in the same words as the challenge, followed by the staircase and the staircase statement. For the forced Euler theorem the copy is the module `EulerBlowup.Ring`, so there are two declarations named `ClassicalEuler`, one in the challenge and one in the library. For the affine core the copy is `AffineCore.Statement.External`, and for the OpenAI results it is `NavierStokes.Comparator.Definitions` or `Euler.Comparator.Definitions`. The Comparator checks that each pair of copies elaborates to the same constants. The copies have to match down to the names of auxiliary proofs that Lean makes up, and [Reading the Lean proof](#/chapter/reading-the-lean-proof) shows what that asks of the order of the definitions.

Keeping the solution away from the challenge gives the comparison its force. If the solution imported the challenge, a changed definition in the challenge would change both sides at once and the comparison would pass trivially. With two copies, any difference between them shows up as a mismatch.

:::

![Five rows, one per challenge. In each row a challenge box on the left and a solution box on the right point at a middle box naming the program and the theorems compared. A box below lists the checks the Comparator makes.](assets/ch01-comparator.png "The five comparator pairs, read from the configuration files. Each challenge module imports only Mathlib. Each solution module imports the library modules that prove the statements. The Comparator requires every named theorem to have the same statement, over the same definitions, on both sides, allows no axioms outside propext, Quot.sound and Classical.choice, and replays the solution in Lean's kernel.")

[Figure 1.3](#/chapter/what-is-proved/figure-ch01-comparator) shows the five pairs. For each name in `theorem_names`, the type in the solution must equal the type in the challenge, and every definition the type mentions must be the same in both. The proof is then replayed from an export of the solution by Lean's own kernel. The Comparator can also hand the export to nanoda, a second kernel written independently in Rust, but all five configurations leave `enable_nanoda` off, for a reason [Reading the Lean proof](#/chapter/reading-the-lean-proof) gives along with the commands. All five challenges passed when the Comparator was last run. Several of the proofs have been shortened since then, and the Comparator has not been run again, as that chapter says.

## The axioms

::: plain
Lean's logic comes with three standard assumptions that all of ordinary mathematics in Lean uses. The proofs are allowed those three and nothing else, so in particular no step is left unproved and no numerical fact is taken on trust.
:::

The permitted list contains exactly the three standard axioms. `propext` says that logically equivalent propositions are equal. `Quot.sound` says that related elements have equal images in a quotient, and it gives function extensionality. `Classical.choice` is the axiom of choice, and it gives excluded middle. Mathlib's real numbers are a quotient of Cauchy sequences, and most of its analysis argues by cases, so every theorem about real functions already uses all three. An unproved step would show up as the axiom `sorryAx`, and the Comparator would reject it.

A short script beside the libraries prints the axioms of every headline theorem and of the library theorems they come from, among them [[BoussinesqBlowup.Num.Cert.gradientBlowup]], [[EulerBlowup.Num.Cert.theorem01prime]], [[AffineCore.StaircaseBlowupStatement.proof]], [[NavierStokesR3.theorem_1_1]] and [[Euler.exists_compact_smooth_euler_gradient_blowup]]. For each the answer is the same three axioms.

Some of the proofs need numbers that no one can compute in closed form. The forced Euler proof, and the original planar proof of the Boussinesq theorem, need to know where the solution of a four-dimensional ordinary differential equation lands, uniformly over a box of parameters. These are proved by interval certificates, whose endpoints are integers divided by $2^{60}$, checked by `decide +kernel`. That tactic asks Lean's kernel to evaluate a decision procedure on those integers, which it does with the fast arithmetic on numerals built into the kernel. This arithmetic is part of what is trusted, as it is for any kernel computation. [Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel) describes the certificates. The affine core proof needs none of them, because on its core every constant is a letter with a proved range, as [Letters instead of numbers](#/chapter/letters-instead-of-numbers) shows, and so the default proof of the Boussinesq theorem, which is derived from it, needs none either. The OpenAI proofs need six explicit constants, such as $e^{1/5}<1.22140275817$, and certify them by exact rational arithmetic in `Core/Numerics/CertifiedBounds.lean`, which the kernel also evaluates.

The checks have a boundary. The Comparator shows that each solution proves its challenge. Whether a challenge says what a reader wants it to say, for instance whether the Navier–Stokes file states the Clay problem faithfully, is for the reader, which is why this chapter quotes the challenge files and reads them clause by clause.
