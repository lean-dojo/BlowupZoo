---
number: 10
slug: a-force-that-stays-smooth
title: A force that stays smooth
summary: The force of the Boussinesq theorem is what the designed fields leave over in the equations. Each layer leaves a residual that is tiny in a number of derivatives that grows as β is halved, the frequency gaps turn these bounds into a geometric series, and for each derivative order only finitely many early layers stay outside it. Inverting the curl on a compact set turns the vorticity residual into the velocity force.
phases: [force]
---

::: plain
The construction never solves the equations and then searches for a force. It builds the temperature and the flow by hand, as a sum of infinitely many layers, and calls the force whatever the equations are missing. The equations then hold by definition. The work is to show that this leftover force stays smooth all the way to the blowup time, while the fields themselves become rougher and rougher.
:::

The staircase of [Climbing the staircase](#/chapter/climbing-the-staircase) is a sequence of stages. In stage $k$ a new layer grows on top of the parked layers below it, and at the end of the stage it parks with a gradient at the origin more than $10^{10}$ times larger than the one before. Adding all layers gives a temperature $\theta$ and a velocity $u$ on $[0,T^*)\times\mathbb R^2$, which I call the {{c10.designed}}. Their gradient is unbounded as $t\uparrow T^*$, which is the point of the construction. [[BoussinesqBlowup.GradientBlowup]] asks for more than a blowup, though. It asks that the blowup be driven by a force that is smooth on $[0,T^*)\times\mathbb R^2$, vanishes outside a fixed ball, and is bounded in every derivative up to $T^*$. A force whose derivatives explode at $T^*$ would make the theorem empty, since such a force can push almost any flow into a singularity.

The force is the {{c10.residual}}: put the designed fields into the equations and keep what is left. `BoussinesqBlowup.SolutionConstruction.exists_velocity_force` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual.lean`) says that what is left is smooth in this strong sense. The difficulty shows at once. Layer $m$ oscillates at a frequency $N_m$, the frequencies grow without bound, and every derivative of a layer costs about one factor of $N_m$. The residual of each layer must be small enough to beat this in every derivative, for all but finitely many layers at once. Three facts make this work. The layer parameter $\beta$ is halved infinitely often, so $\beta\to0$. The number $m_0\approx1/(8\beta)$ of derivatives in which a layer's residual is tiny therefore grows without bound. And the gaps between the frequencies of successive layers are so large that the tiny bounds form a geometric series. The last step recovers the velocity force from the vorticity residual by inverting the curl with an operator that keeps compact support and oddness.

The designed fields, their residuals and the smoothness of the force are those of the planar tower. They belong to the original proof of the Boussinesq theorem, which is kept as the library `BoussinesqBlowupOriginal` in `BoussinesqBlowup/Original/` ([The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass)), and their declarations are named below with their files. The default proof of the theorem takes its force from the affine-core construction instead ([An exactly affine core](#/chapter/an-exactly-affine-core)). The links of this chapter point to the default library, which keeps what the forced Euler proof uses: the schedule with the halving of $\beta$, the bounds on the force of one layer, and the pieces from which the curl is inverted.

## The force as a residual

::: plain
The temperature and the vorticity are sums over layers, each switched on at its own birth time. Putting these sums into the equations defines the force. The velocity equation contains a pressure that nobody prescribes, so the force there is recovered from the vorticity, and the pressure is found afterwards.
:::

The coordinates are $x=(x_0,x_1)$ with $x_1$ vertical and $e_1$ the upward unit vector, as in the Lean source. With buoyancy constant $\kappa$, the forced Boussinesq system of [[BoussinesqBlowup.ClassicalBoussinesq]] is

$$
\partial_t\theta+u\cdot\nabla\theta=f_\theta,\qquad
\partial_tu+(u\cdot\nabla)u+\nabla p=\kappa\theta e_1+f_u,\qquad
\nabla\cdot u=0. \tag{10.1}
$$

The vorticity $\omega=\partial_0u_1-\partial_1u_0$ removes the pressure. For a divergence-free field the curl of $(u\cdot\nabla)u$ is $u\cdot\nabla\omega$, and the curl of $\kappa\theta e_1$ is $\kappa\,\partial_0\theta$, so the curl of the momentum equation reads

$$
\partial_t\omega+u\cdot\nabla\omega-\kappa\,\partial_0\theta=\operatorname{curl}f_u. \tag{10.2}
$$

The designed fields are sums over layers. Layer $m$ carries a temperature $\theta_m$, a vorticity $\omega_m$ and a velocity $u_m$, built in [A layer on a background](#/chapter/a-layer-on-a-background). It is present from its birth time $t_{m-1}$ on, and layers 0 and 1 are both present from $t_0=0$. A steering flow with vorticity $\omega_{\rm st}$ and velocity $u_{\rm st}$, the stirrer of the earlier chapters, is present at all times. The Lean definitions sum with an indicator of the birth time `T.tIn m`, and they define the two residuals as the left sides of (10.1) and (10.2):

```lean
-- from BoussinesqBlowup.Original.SolutionConstruction.ForceSum
@[expose]
def theta (t : ℝ) (x : R2) : ℝ := ∑' m, if T.tIn m ≤ t then T.θL m t x else 0
@[expose]
def omega (t : ℝ) (x : R2) : ℝ := T.omSt t x + ∑' m, if T.tIn m ≤ t then T.omL m t x else 0
@[expose]
def vel (t : ℝ) (x : R2) : R2 := T.uSt t x + ∑' m, if T.tIn m ≤ t then T.uL m t x else 0
@[expose]
def fTheta (t : ℝ) (x : R2) : ℝ := pdt (theta T) t x + advect (vel T t) (theta T t) x
@[expose]
def fOmega (t : ℝ) (x : R2) : ℝ :=
  pdt (omega T) t x + advect (vel T t) (omega T t) x - κ * pd 0 (theta T t) x
```

Here `pdt` is the time derivative (taken within $t\ge0$), `advect v g` is $v\cdot\nabla g$ and `pd 0` is $\partial_0$. At a time $t$ in stage $k$, that is $t_k\le t<t_{k+1}$, the indicator keeps the layers with $t_{m-1}\le t$, which are layers 0 to $k+1$. Layers 0 to $k$ are parked, layer $k+1$ is growing, and all later layers are zero. At each time the infinite sums are finite sums. What changes as $t\uparrow T^*$ is that more and more layers switch on, each finer than the last.

The temperature force is `fTheta` itself. The velocity force takes one more step, because (10.1) contains the pressure. `BoussinesqBlowup.designed_pair_solves` (`BoussinesqBlowup/Original/SolutionConstruction/DesignedSolution.lean`) reduces it to the vorticity. Given any field $f_u$ whose curl is `fOmega` and which is odd, compactly supported and smooth, there is a pressure $p$ such that $(\theta,p,u)$ with the forces $(f_\theta,f_u)$ satisfies [[BoussinesqBlowup.ClassicalBoussinesq]] on $[0,T^*)$. The same theorem gives both parity clauses and the Lipschitz class of [Uniqueness without the pressure](#/chapter/uniqueness-without-the-pressure) on every $[0,T']$ with $T'<T^*$. The pressure comes from `BoussinesqBlowup.designed_classical` (`BoussinesqBlowup/Original/SolutionConstruction/DesignedSolution.lean`), which looks at the field

$$
g=\kappa\theta e_1+f_u-\partial_tu-(u\cdot\nabla)u .
$$

By (10.2) and the choice of $f_u$, the curl of $g$ is zero. A smooth curl-free field on the plane is a gradient, so $g=\nabla p$, and this $p$ makes the momentum equation hold. What remains is to find a smooth $f_u$ with a prescribed curl and to show that `fTheta` and `fOmega` are smooth.

### The ledger of the layer residuals

A residual of a sum is not the sum of the layers' residuals, because transport multiplies a velocity by a gradient and so mixes layers. The ledger fixes a convention for the cross terms. Write $U_{<n}=u_{\rm st}+\sum_{i<n}u_i$ for the velocity of the steering flow and the layers below $n$, and $\Theta_{<m}=\sum_{i<m}\theta_i$. The piece of the temperature residual charged to layer $m$ is

$$
f_{\theta,m}=\partial_t\theta_m+U_{<m+1}\cdot\nabla\theta_m+u_m\cdot\nabla\Theta_{<m}. \tag{10.3}
$$

The vorticity piece $f_{\omega,m}$ has the same form with $\omega$ in place of $\theta$, with $\omega_{\rm st}$ added to the sum of the lower vorticities, and with the extra term $-\kappa\,\partial_0\theta_m$. In Lean:

```lean
-- from BoussinesqBlowup.Original.TowerData.Ledger
def fTheta (uSt : ℝ → R2 → R2) (u : ℕ → ℝ → R2 → R2) (θ : ℕ → ℝ → R2 → ℝ) (m : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  pdt (θ m) t x + advect (velLt uSt u (m + 1) t) (θ m t) x + advect (u m t) (thetaLt θ m t) x
```

Summing (10.3) over $m<n$ gives $\partial_t\Theta_{<n}+U_{<n}\cdot\nabla\Theta_{<n}$. The two transport terms in (10.3) together contain every product $u_i\cdot\nabla\theta_j$ with $i,j<n$ exactly once: the pairs with $i\le j$ come from the middle term of layer $j$, and the pairs with $j<i$ from the last term of layer $i$. So each cross term between two layers is charged to the later one, which has the higher frequency and the smaller error. The steering flow keeps a piece of its own, $\partial_t\omega_{\rm st}+u_{\rm st}\cdot\nabla\omega_{\rm st}$. The theorem `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_zero_aux_total` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/UniformRows.lean`) says that at any time $t<t_K$ the designed residual `fTheta` is the sum of the pieces over $m\le K$, and `fOmega` is the sum of the vorticity pieces plus the steering piece. From here on the residual of layer $m$ means the pair $(f_{\theta,m},f_{\omega,m})$.

::: details The Lean declarations
The designed fields are `BoussinesqBlowup.SolutionConstruction.Designed.theta`, `BoussinesqBlowup.SolutionConstruction.Designed.omega` and `BoussinesqBlowup.SolutionConstruction.Designed.vel` (all in `BoussinesqBlowup/Original/SolutionConstruction/ForceSum.lean`), and the residuals are `BoussinesqBlowup.SolutionConstruction.Designed.fTheta` and `BoussinesqBlowup.SolutionConstruction.Designed.fOmega` (both in `BoussinesqBlowup/Original/SolutionConstruction/ForceSum.lean`). The ledger pieces are `BoussinesqBlowup.Tower.fTheta`, `BoussinesqBlowup.Tower.fOmega` and `BoussinesqBlowup.Tower.fSteer` (all in `BoussinesqBlowup/Original/TowerData/Ledger.lean`), with the partial sums `BoussinesqBlowup.Tower.thetaLt` (`BoussinesqBlowup/Original/TowerData/Ledger.lean`). The telescoping identities are `BoussinesqBlowup.Tower.sum_fTheta_eq` and `BoussinesqBlowup.Tower.sum_fOmega_eq` (both in `BoussinesqBlowup/Original/TowerData/Ledger.lean`). The birth time is [[BoussinesqBlowup.Tower.TowerData.tIn]], and `BoussinesqBlowup.designed_data` (`BoussinesqBlowup/Original/SolutionConstruction/DesignedSolution.lean`) records that the designed velocity is zero at time 0.
:::

## What a smooth force must satisfy

::: plain
Smooth here means smooth in time and space together, with every derivative bounded by a constant that does not depend on the time, all the way up to the blowup time. The fields cannot satisfy such bounds, since their gradients blow up. The force can satisfy them only because each layer is built to solve the equations almost exactly.
:::

The final theorem asks for [[BoussinesqBlowup.SmoothForce]] of the temperature force and of each component of the velocity force. The three fields say that $F(t,x)$ is infinitely differentiable on $[0,T)\times\mathbb R^2$, vanishes outside a ball of radius `Rball` at every time, and has its $k$-th derivative in $(t,x)$ bounded by a constant $M$ that depends on $k$ but not on the point:

```lean
-- from BoussinesqBlowup.Main
structure SmoothForce {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (F : ℝ × E → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ F (Ico 0 T ×ˢ univ)
  support : ∃ Rball : ℝ, ∀ t ∈ Ico 0 T, ∀ x : E, Rball < ‖x‖ → F (t, x) = 0
  bounded : ∀ k : ℕ, ∃ M : ℝ, ∀ z ∈ Ico 0 T ×ˢ (univ : Set E),
    ‖iteratedFDerivWithin ℝ k F (Ico 0 T ×ˢ univ) z‖ ≤ M
```

The `bounded` field is the hard one. Near $T^*$ infinitely many layers have switched on, and a single constant $M$ must serve for all of them. The proof splits a derivative of order $n$ in $(t,x)$ into $j$ time derivatives and $k=n-j$ space derivatives. Space derivatives are measured with the {{c10.cknorm}} of the analysis library, `BoussinesqBlowup.Analysis.cnorm k g`: the supremum of $|\partial_{w}g(x)|$ over all points $x$ and all words $w$ of at most $k$ partial derivatives, a number in $[0,\infty]$. Time derivatives are `Designed.dtj j`, the $j$-th derivative in $t$ at a fixed point $x$. The statement everything reduces to is `BoussinesqBlowup.SolutionConstruction.designed_residual_rows` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/Smoothness.lean`): for every $j$ and $k$ there is one number $\Phi$ with

$$
\big\|\partial_t^j f_\theta(t)\big\|_{C^k}\le\Phi,\qquad \big\|\partial_t^j f_\omega(t)\big\|_{C^k}\le\Phi\qquad\text{for all }t\in[0,T^*). \tag{10.4}
$$

The fields cannot satisfy anything like (10.4). The layer estimates of [A layer on a background](#/chapter/a-layer-on-a-background) bound the $C^k$ norm of $\partial_t^{j}\theta_m$ by a power of $\log N_m$ times $L^{j}\,\theta_{\rm park}\,N_m^{\,j+k}$, where $\theta_{\rm park}=N_m^{-1+\beta}$ is the parked amplitude. One power of the frequency per derivative is the honest size of a wave, and the gradient at the origin, which is what the theorem makes infinite, is the first sign of it. A bound on the force cannot come from bounds on the fields. It has to come from cancellation: each layer is constructed so that it almost solves its piece (10.3) of the equations.

## The residual of one layer

::: plain
Each layer is a wave corrected a fixed number of times, and each correction removes most of the error left by the one before. What is left is tiny, but only in a limited number of derivatives. That number is set by the layer's parameter β: the smaller β, the more derivatives are controlled.
:::

A layer is described by a record of parameters. Its two main numbers are $\beta\in(0,1/80]$ and a growth exponent $\Lambda$, and the quantities below are derived from them:

```lean
-- from BoussinesqBlowup.Layer.Objects
@[expose]
def m0 (p : LayerParams) : ℕ := Nat.floor (1 / (8 * p.β)) - 10
@[expose]
def M (p : LayerParams) : ℕ := Nat.ceil (1 / p.β ^ 2)
@[expose]
def N (p : LayerParams) : ℝ := Real.exp (p.Λ / (p.m0 + p.β))
@[expose]
def ell (p : LayerParams) : ℝ := p.N ^ (-(2 * p.β))
@[expose]
def thetaSeed (p : LayerParams) : ℝ := p.N ^ (-(1 : ℝ) - p.m0)
@[expose]
def thetaPark (p : LayerParams) : ℝ := p.N ^ (-1 + p.β)
```

$N$ is the frequency of the layer's wave, $\ell=N^{-2\beta}$ is the length scale of its spatial envelope, the wave is seeded at amplitude $N^{-1-m_0}$ and parks at amplitude $N^{-1+\beta}$. The number $M=\lceil1/\beta^2\rceil$ counts the correction steps of the layer's recipe, and $m_0=\lfloor1/(8\beta)\rfloor-10$ (in natural numbers, so it is 0 when $1/(8\beta)<10$) is the number of derivatives the estimates control.

[[BoussinesqBlowup.Layer.cnorm_good_forces_le]] is the per-layer estimate. For $N$ above a threshold that depends on $\beta$, the force left by the recipe splits into $M+1$ good pieces and a remainder. Each good piece is at most $N^{-1/2}$ and the remainder at most $N^{-1}$, both measured as the $C^{m_0}$ norm of the temperature part plus the $C^{m_0}$ norm of the velocity field whose curl is the vorticity part. [[BoussinesqBlowup.Layer.cnorm_layer_force_le]] adds them, with a correction term of at most $N^{-1}$, at every time of the layer's interval:

```lean
-- from BoussinesqBlowup.Layer.Stage.StageProposition.Force
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (FlayerTh Pr p R Nprev t) + velCnorm p.m0 (biotSavart (FlayerOm Pr p R Nprev t)) ≤
          ENNReal.ofReal (((p.M : ℝ) + 2) * p.N ^ (-(1 / 2 : ℝ))) := by
```

### Where m0 comes from

Why $m_0\approx1/(8\beta)$? Each derivative of something that varies on the scale $\ell$ costs a factor $\ell^{-1}=N^{2\beta}$. One of the estimates behind `cnorm_good_forces_le`, [[BoussinesqBlowup.Layer.quadratic_term_arith]], shows the bookkeeping on a term that is quadratic in an amplitude $E_1\le2N^{-1+\beta}$ and carries $k+1$ such derivatives. Its size is at most

$$
E_1^2\,\big(N^{2\beta}\big)^{k+1}\le4\,N^{-2+2\beta+2\beta(k+1)}=4\,N^{-2+4\beta+2\beta k}.
$$

If $k\le1/(8\beta)-10$ then $2\beta k\le\tfrac14-20\beta$, and the exponent is at most $-\tfrac74-16\beta$. The quadratic error has $N^{1/4}$ to spare below $N^{-2}$, and $m_0$ is the number of derivatives one can buy with it. Halving $\beta$ makes each derivative cost the square root of what it did, so it roughly doubles the number of derivatives.

The table gives the {{c10.budget}} for the first dyadic values of $\beta$. These are the only values that occur, because the tower starts at $\beta=1/80$ and only ever halves.

| $\beta$ | $1/(8\beta)$ | $m_0$ | $M$ |
|---|---|---|---|
| $1/80$ | 10 | 0 | 6,400 |
| $1/160$ | 20 | 10 | 25,600 |
| $1/320$ | 40 | 30 | 102,400 |
| $1/640$ | 80 | 70 | 409,600 |
| $1/1280$ | 160 | 150 | 1,638,400 |
| $1/2560$ | 320 | 310 | 6,553,600 |

At the starting value $\beta=1/80$ the budget is $m_0=0$: those layers have no controlled derivative at all.

The chain behind `exists_velocity_force` needs a bound on the whole ledger piece (10.3), cross terms included. Once it is born, a layer is built on the background of the steering flow and the layers below it, so its recipe force already contains them, and `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_identJ` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/Smoothness.lean`) shows that the ledger piece of layer $m$ is exactly that recipe force. The chain then uses a weaker bound than `cnorm_layer_force_le`. `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_smallj` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/Smoothness.lean`) gives a constant $K$ and a layer $m_2$ such that for every layer $m\ge1$ with $m\ge m_2$, every space order $k$ with $k+1\le m_0(\beta_m)$, and every time after the layer's birth,

$$
\|f_{\theta,m}(t)\|_{C^k}\le K\,N_m^{-1/8},\qquad\|f_{\omega,m}(t)\|_{C^k}\le K\,N_m^{-1/8}. \tag{10.5}
$$

This is its case without time derivatives. The power $N_m^{-1/8}$ is much weaker than $N_m^{-1/2}$, and the room pays for the factor $M+2$ and for the constants of the layers below. Those constants grow with the layer, and $m_2$ is where they stop mattering: `BoussinesqBlowup.SolutionConstruction.junkRatio_eventually` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/BackgroundRows/Decomposition.lean`) shows that from $m_2$ on their sum is at most $N_{m-1}^{1/5}$. Before its birth the piece is zero.

## Halving β

::: plain
A smaller β buys more derivatives, but it costs frequency: every estimate about a layer with parameter β needs the layer's frequency above a threshold that grows as β shrinks. At each stage the construction checks whether the next stage is rich enough to pay for half the current β, and halves it whenever it is. The staircase grows so fast that this happens infinitely often.
:::

Every layer estimate has the form "there is a threshold $N_{\rm thr}(\beta)$ such that for $N\ge N_{\rm thr}(\beta)$ the bound holds". `exists_velocity_force` carries a list of such thresholds as hypotheses, each dominated by one function $N^\star(\beta)$. The tower may use a smaller $\beta$ only if the next layer's frequency clears $N^\star$ of that smaller $\beta$. The frequencies are tied to the staircase. With $A_k$ the gradient size at the $k$-th parking time, write $\mathfrak A_k=\kappa A_k$ and $\rho_k=A_k/A_{k-1}$ for the growth factor of the stage that ends at $t_k$. The escalation condition `Esc` asks two inequalities of stage $n$ for a candidate value $\beta$:

```lean
-- from BoussinesqBlowup.TowerData.Escalation
structure Esc (NStar : ℝ → ℝ) (κ : ℝ) (frakA rho : ℕ → ℝ) (n : ℕ) (β : ℝ) : Prop where
  a : (5 * (n : ℝ) + 1) * Real.log (frakA n) + 4 * |Real.log κ| + 104 ≤ qβ β * rho n ^ (1 / 2 : ℝ)
  b : Real.log (NStar β) ≤ 5.07 * β * rho n ^ (1 / 2 : ℝ)
```

Clause (b) is the frequency clause. The gauge conditions of the tower, the first part of [[BoussinesqBlowup.Tower.TowerData.StateCore.S7_gauge]], give $\log N_{n+1}\ge5.07\,\beta_{n+1}\,\rho_n^{1/2}$. So when (b) holds for the $\beta$ that the next layer uses, that layer's frequency is above $N^\star(\beta)$ and every estimate applies to it. Clause (a) is a similar affordability condition on logarithms of the staircase and of $\kappa$, with $q_\beta=\beta/(m_0+\beta)$.

The halving rule tries half the current value at every stage and takes it whenever `Esc` holds for it:

```lean
-- from BoussinesqBlowup.TowerData.Escalation
def HalvingRule (NStar : ℝ → ℝ) (κ : ℝ) (frakA rho β : ℕ → ℝ) : Prop :=
  β 1 = 1 / 80 ∧ β 2 = 1 / 80 ∧
  ∀ n, 1 ≤ n → (Esc NStar κ frakA rho (n + 1) (β (n + 1) / 2) → β (n + 2) = β (n + 1) / 2) ∧
    (¬ Esc NStar κ frakA rho (n + 1) (β (n + 1) / 2) → β (n + 2) = β (n + 1))
```

The rule is greedy rather than "halve when needed". It halves as soon as the staircase can pay, whether or not a later estimate would have required it. It never gets stuck either: [[BoussinesqBlowup.SolutionConstruction.Escalation.esc_available]] shows that `Esc` for the current $\beta$ passes from one stage to the next, so keeping $\beta$ is always affordable, and [[BoussinesqBlowup.SolutionConstruction.Escalation.esc_gap]] shows that `Esc` at stage $n$ feeds the gap law of stage $n+1$. The first two layers use $\beta=1/80$, so by the table their budget is zero.

The rule alone does not force $\beta\to0$. If the staircase grew slowly, (b) would fail for every smaller $\beta$, since $N^\star(\beta)$ grows as $\beta$ shrinks while the right side shrinks. The growth comes from the gap law of [Climbing the staircase](#/chapter/climbing-the-staircase), [[BoussinesqBlowup.Tower.Schedule.GapLaw]], which asks $\rho_1\ge2.8\times10^{23}$ at the base value $\mathfrak A_0=10^5$ and, for $n\ge1$,

$$
\rho_{n+1}\ge e^{67}\,\mathfrak A_n^{\,2.5+3.17(n-1)}. \tag{10.6}
$$

The exponent grows with $n$, so the growth factor is superexponential. From it, [[BoussinesqBlowup.SolutionConstruction.Escalation.beta_tendsto_zero_growth_aux]] derives $\log\rho_{n+1}\ge34.87\,(n-1)$ and $\log\mathfrak A_n\le0.4\log\rho_{n+1}$. Now fix a value $b>0$ and look at `Esc` for $b/2$ at a late stage. The left side of (b) is a fixed number and the right side grows like $\rho^{1/2}$. The left side of (a) is $n$ times a logarithm of $\mathfrak A$, which is at most a constant times $(\log\rho)^2$, and the right side is again a multiple of $\rho^{1/2}$. A square root beats any power of a logarithm, so [[BoussinesqBlowup.SolutionConstruction.Escalation.beta_tendsto_zero_esc_aux]] finds, for every $b>0$ and every $m$, a stage $n\ge m$ at which `Esc` holds for $b/2$. If $\beta$ stopped decreasing at some value $b$, the rule would halve it at that stage, a contradiction. Since $\beta$ only takes the values $2^{-i}/80$, it tends to zero:

```lean
-- from BoussinesqBlowup.TowerData.Escalation
theorem beta_tendsto_zero (NStar : ℝ → ℝ) (κ : ℝ) (frakA rho β : ℕ → ℝ)
    (hgl : GapLaw frakA rho) (hH : HalvingRule NStar κ frakA rho β) :
    Tendsto β atTop (𝓝 0) ∧ Tendsto (fun n ↦ (m0 (β n) : ℝ)) atTop atTop := by
```

The second conclusion is the one `exists_velocity_force` uses: the derivative budget $m_0(\beta_n)$ of the layers tends to infinity.

## The geometric tail

::: plain
The logarithm of a layer's frequency at least doubles from one layer to the next. A bound that is a fixed negative power of the frequency therefore falls faster than any geometric sequence, and the controlled layers add up to a small number no matter how many of them have switched on.
:::

The frequencies inherit the growth of the staircase. The fourth part of [[BoussinesqBlowup.Tower.TowerData.StateCore.S7_gauge]] says $2\log N_n\le\log N_{n+1}$, and its second part is the superexponential frequency gap

$$
N_n\le\Big(\frac{\log N_{n+1}}{2\beta_{n+1}}\Big)^{4/\beta_n}:
$$

the frequency of a layer is at most a power of the logarithm of the frequency of the next. The first layer starts high. Its log-frequency is at least $\sqrt{\kappa A_0}=\sqrt{10^5}\approx316.2$, with the base normalisation $\kappa A_0=10^5$. Doubling from there gives

```lean
-- from BoussinesqBlowup.Original.SolutionConstruction.ForceSum
theorem theta_bounded_logN_aux (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∀ m, 1 ≤ m → (316 : ℝ) * 2 ^ (m - 1) ≤ Real.log (T.N m) := by
```

so $N_1\ge e^{316}\approx10^{137}$. A quarter power of the inverse frequency is then $N_m^{-1/4}\le e^{-79\cdot2^{m-1}}\le e^{-79m}$, which is `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_zero_aux_tail` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/UniformRows.lean`). Its square root puts the bound (10.5) under a geometric sequence with ratio $e^{-79/2}$:

```lean
-- from BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.DesignedResidual.UniformRows
theorem designed_residual_rows_aux_tail2 (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (m : ℕ) :
    T.N m ^ (-(1 / 8 : ℝ)) ≤ Real.exp (-(79 / 2)) ^ m := by
```

This is the {{c10.tail}}. `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_geom2` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/UniformRows.lean`) adds $e^{-(79/2)m}$ over any finite set of layers and gets at most 2, a crude but uniform number. The true tail is far smaller. The table lists $\log_{10}$ of the bound $e^{-(79/2)\cdot2^{m-1}}$ that the doubling gives, next to the geometric line $e^{-(79/2)m}$ the proof uses.

| layer $m$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| $\log_{10}\big(e^{-(79/2)\cdot2^{m-1}}\big)$ | $-17.2$ | $-34.3$ | $-68.6$ | $-137.2$ | $-274.5$ | $-548.9$ |
| $\log_{10}\big(e^{-(79/2)m}\big)$ | $-17.2$ | $-34.3$ | $-51.5$ | $-68.6$ | $-85.8$ | $-102.9$ |

The geometric line is enough for (10.4). The time derivatives in the next sections lean on the other half of the growth, the superexponential gap, because there the costs grow with the frequency of the layer below.

![Three bar charts side by side, one per derivative order. In each, the first few layers are drawn as tall hatched red bars and the later layers as blue bars that drop steeply below a dashed orange line.](assets/ch10-finite-plus-tail.png "Finitely many escaped layers plus a geometric tail. For the space orders k = 0, 10 and 50, each layer m of the residual is either escaped (hatched), when k + 1 exceeds its budget m0, shown under the layer number, or in the tail (blue), where its C^k size is at most K N^(-1/8) and the bar shows log10 of the bound exp(-(79/2) * 2^(m-1)) from the doubling of log N, leaving out the constant K. The dashed line is the geometric bound exp(-(79/2) m), whose sum over any set of layers is at most 2. The layers before m2 of (10.5) also escape, and since m2 is not known they are not drawn. Escaped layers have finite bounds without a rate and are drawn at full height. The β schedule is the fastest the halving rule allows, a halving at every stage from the third layer on. The real schedule can only be slower, so it can only move the boundary to the right. Layer 0, the base, is always among the escaped layers and is not drawn.")

## Finitely many escaped layers

::: plain
Fix a number of derivatives. Because β tends to zero, from some layer on every layer can afford that many derivatives, and all those layers sit under the geometric tail. The finitely many layers before that point have no small bound, but each of them is bounded, and a finite sum of bounded things is bounded.
:::

For a fixed space order $k$, the budget $m_0(\beta_m)\to\infty$ gives a first layer $n_0$ from which every layer controls $k$ derivatives with room to spare:

```lean
-- from BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.DesignedResidual.UniformRows
theorem designed_residual_rows_zero_aux_escal (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ m, n₀ ≤ m → k + 1 ≤ (T.P m).m0 := by
```

The layers with $k+1>m_0(\beta_m)$ are the {{c10.escaped}} layers for this $k$, and all of them come before $n_0$. The proof moves $n_0$ up to $m_2$ if it is smaller, so the layers below $m_2$ are treated as escaped too. It gives every layer $m\le n_0$ a bound $B_m$ on its residual in $C^k$, valid on all of $[0,T^*)$ but with no rate. It comes from the field bounds of the layer and of the layers below it, which are finite for each fixed layer even though they grow with $m$. The steering piece has its own bound $B_{\rm st}$. At a time $t$ the residual is a finite sum of ledger pieces, by `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_zero_aux_total` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/UniformRows.lean`). Each piece $m\le n_0$ is at most $B_m$, and each piece $m>n_0$ is at most $Ke^{-(79/2)m}$ by (10.5) and the tail. So

$$
\|f_\theta(t)\|_{C^k},\ \|f_\omega(t)\|_{C^k}\ \le\ \sum_{m\le n_0}B_m+2K+B_{\rm st}=:\Phi_k. \tag{10.7}
$$

This is the case $j=0$ of (10.4), and `BoussinesqBlowup.SolutionConstruction.designed_residual_rows` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/Smoothness.lean`) proves it in this form. The number $\Phi_k$ does not depend on $t$, although the number of layers present at time $t$ does.

A worked example uses the schedule of [Figure 10.1](#/chapter/a-force-that-stays-smooth/figure-ch10-finite-plus-tail), in which layers 1 and 2 have $\beta=1/80$ and every later layer halves. The budgets of layers 1 to 5 are then 0, 0, 10, 30 and 70. For $k=0$ the condition $k+1\le m_0$ first holds at layer 3, so at least layers 0 to 2 escape. For $k=10$ it needs $m_0\ge11$, first at layer 4, and for $k=50$ it needs $m_0\ge51$, first at layer 5. Each new order may push the boundary further out, so no single $n_0$ serves every order. That is why the force is $C^\infty$ with a constant for each order and nothing more, which is exactly what `SmoothForce` asks. [Figure 10.2](#/chapter/a-force-that-stays-smooth/figure-ch10-escape-boundary) raises the order from 0 to 400 and follows the boundary from layer 3 out to layer 8.

![Left: bars for the derivative budget of layers 1 to 8, doubling from layer 3 on, crossed by a horizontal line that climbs as the order grows. Layers whose bar falls below the line get a red cross. Right: the bound for each layer, where the hatched red bars spread to the right as the line climbs and the blue tail bars move further out.](assets/ch10-escape-boundary.gif "The order k rises from 0 to 400 under the fastest schedule the halving rule allows, β = 1/80 for layers 1 and 2 and halved at every later layer. Left: each layer's budget m0(β_m) against the order asked, k + 1, with a cross on every layer whose budget falls short. Right: the bound on each layer's C^k size over K, as in Figure 10.1, hatched where the layer escapes; layer 0 and the layers before m2 also escape and are not drawn. The boundary n0 moves out at k = 10, 30, 70, 150 and 310, so each order has only finitely many escaped layers, but every layer escapes once the order passes its budget.")

## Time derivatives

::: plain
Smoothness in time needs the same bounds for time derivatives of the residual. A time derivative of a layer costs more than a space derivative, because the flow keeps tilting the wave, and the cost involves the frequency of the layer below. The frequency gap makes that cost a power of a logarithm, which the layer's smallness pays for easily.
:::

For $j$ time derivatives the argument repeats with three changes. First, the proof needs bounds on the time derivatives of all fields, and these are proved by induction on $j$. `BoussinesqBlowup.SolutionConstruction.TimeReg` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/TimeRegLayer/LayerRows.lean`) collects what is known at order $j$: bounds on the derivatives of the steering amplitude $\psi$ up to order $j+1$, bounds on every time derivative up to order $j$ of layer 0 and of every other layer (each with its own constant), a rate for the structured part of the layers, and the corresponding facts for the reduced system. `BoussinesqBlowup.SolutionConstruction.timeReg_zero` and `BoussinesqBlowup.SolutionConstruction.timeReg_succ` (both in `BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/TimeRegLayer.lean`) start and advance the induction, and `BoussinesqBlowup.SolutionConstruction.timeReg_all` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/TimeRegLayer.lean`) concludes that `TimeReg` holds for every $j$.

Second, a time derivative spends one unit of the budget. In full, `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_smallj` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/Smoothness.lean`) bounds $\partial_t^jf_{\theta,m}$ and $\partial_t^jf_{\omega,m}$ in $C^k$ by $K^{j+1}N_m^{-1/8}$ for layers $m\ge m_2$ with $j+k+1\le m_0(\beta_m)$. The tail and its sum of at most 2 are the same as before.

Third, the rate of a layer's time derivative involves the frequency $N_{\rm prev}$ of the layer below. The layer estimate `BoussinesqBlowup.Layer.nthrForce_spec` (`BoussinesqBlowup/Original/Layer/TimeRates/Force/Total.lean`) bounds $j$ time derivatives of the recipe force by $L^{j+1}(M+2)N^{-1/4}$, with $L$ that rate. `BoussinesqBlowup.SolutionConstruction.LayersStructGauge` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/FanErrors/StructGauge.lean`) bounds the rate by $K\,K_{\rm reg}(\log N_m)^{E}\,N_{m-1}^3$. Raised to the power $j+1$ this is large, and only the frequency gap keeps it below the layer's smallness. `BoussinesqBlowup.SolutionConstruction.nthrTail_spec` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/UniformRows.lean`) does the arithmetic. If $N_{\rm prev}$ is at most a power of $\log N$, the cost of $j+1$ time derivatives times the size $(J+2)N^{-1/4}$ is at most $N^{-1/8}$, for every $N$ above a threshold:

```lean
-- from BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.DesignedResidual.UniformRows
theorem nthrTail_spec (Pr : Profiles) (Cg : ℝ → ℝ) (β N : ℝ) (hβ : 0 < β) (hN : NthrTail Pr Cg β ≤ N) :
    ∀ (Nprev : ℝ), 1 ≤ Nprev → Nprev ≤ Real.log N ^ Cg β → ∀ j ≤ Tower.m0β β,
      (Layer.Kreg j β * Real.log N ^ EregS7 Pr Cg j β * Nprev ^ 3) ^ (j + 1) * ((((Tower.Jβ β : ℕ) : ℝ) + 2) * N ^ (-(1 / 4 : ℝ))) ≤
        N ^ (-(1 / 8 : ℝ)) := by
```

With these three changes the proof of (10.7) goes through for every $j$. It uses the escalation lemma for the combined order $j+k$, the bounds $B_m$ from `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_LBj` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/Smoothness.lean`) and $B_{\rm st}$ from `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_steerj` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/Smoothness.lean`), the decomposition into ledger pieces from `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_totalj` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/Smoothness.lean`), and gives (10.4) with $\Phi=\sum_{m\le n_0}B_m+2K^{j+1}+B_{\rm st}$:

```lean
-- from BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.DesignedResidual.Smoothness
theorem designed_residual_rows (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
...
    ∀ j k : ℕ, ∃ Φ : ℝ, 0 ≤ Φ ∧ ∀ t ∈ Ico 0 T.Tstar,
      Analysis.cnorm k (Designed.dtj j (Designed.fTheta T) t) ≤ ENNReal.ofReal Φ ∧
      Analysis.cnorm k (Designed.dtj j (Designed.fOmega T) t) ≤ ENNReal.ofReal Φ := by
```

## Why all three are needed

::: plain
Each of the three facts is simple on its own, and each one alone proves nothing. Without the halving the derivative budget stays fixed, without the budget formula the halving buys nothing, and without the gap law the halving stops and the time derivatives cannot be paid for.
:::

The Lean proof establishes the positive statement only. The reasons below are my reading of where each ingredient enters it.

**Without $\beta\to0$.** Suppose $\beta$ stayed at $1/80$. Then $m_0=0$ for every layer, the condition $k+1\le m_0$ never holds, and even for $k=0$ every layer escapes. The escaped bounds $B_m$ come from the fields, which grow like powers of $N_m$, and nothing makes their sum over infinitely many layers converge. If $\beta$ stayed at some smaller value $b$, the residual would be controlled in $C^k$ for $k<m_0(b)$ and nothing more. Every order beyond that would have infinitely many escaped layers. The force would have finitely many bounded derivatives, which is not what the theorem claims.

**Without $m_0\approx1/(8\beta)$.** Halving $\beta$ has a price: the next layer must have a frequency above $N^\star$ of the smaller $\beta$, and the staircase must grow fast enough to provide it. The payoff is the budget. If the per-layer estimate controlled a fixed number of derivatives whatever $\beta$ is, halving would only raise thresholds. The budget grows because a derivative on the envelope scale $\ell=N^{-2\beta}$ costs $N^{2\beta}$ and the quadratic error has $N^{1/4}$ to spare, so the number of affordable derivatives is about $\tfrac14/(2\beta)=1/(8\beta)$.

**Without the gap law.** The gap law has three jobs. It makes `Esc` hold again and again for halved values, and without it the halvings stop and the first case applies. Through the gauge it makes $\log N_m$ grow at least geometrically, which turns (10.5) into a summable series. And through the superexponential frequency gap it bounds the frequency of the layer below by a power of $\log N_m$, which is what lets `nthrTail_spec` absorb the cost of time derivatives. A gap of a fixed power, $N_{m-1}\approx N_m^{c}$, would make $N_{\rm prev}^{3(j+1)}$ a power of $N_m$ that grows with $j$, and for large $j$ no fixed $N_m^{-1/4}$ could pay for it.

Even with all three, the tail starts later for each higher order. For each order the escaped layers are finitely many, but the set grows with the order. The proof never needs a layer that is small in all derivatives, only, for each order, a point beyond which all layers are.

## Recovering the velocity force

::: plain
The vorticity residual prescribes the curl of the velocity force. A velocity field with a given curl is easy to write down, but the standard one does not vanish far away. A cutoff and a correction on a ring make it vanish outside a ball, and averaging with its mirror image makes it odd.
:::

The velocity force is obtained by {{c10.curlinv}}. Its input is a function $F$ on the plane with three properties:

```lean
-- from BoussinesqBlowup.Original.CurlInversion.Basic.Construction
structure EvenMeanZeroData (R : ℝ) (F : R2 → ℝ) : Prop where
  smooth : IsSmoothSupportedIn (ball (0 : R2) R) F
  even : IsEvenFn F
  meanZero : ∫ x, F x = 0
```

Mean zero is necessary: the curl of a compactly supported field integrates to zero. Evenness is what the parity of the construction supplies. The temperature and the velocity are odd under $x\mapsto-x$, so the vorticity and the vorticity residual are even. `BoussinesqBlowup.SolutionConstruction.designed_residuals_smooth_supported` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/Smoothness.lean`) checks smoothness and mean zero for `fOmega` at every time, with one radius $R_0$ outside which $\theta$, $\omega$, $f_\theta$ and $f_\omega$ all vanish, and `BoussinesqBlowup.SolutionConstruction.designed_fOmega_even` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual.lean`) checks that it is even.

The inversion has four steps, shown in [Figure 10.3](#/chapter/a-force-that-stays-smooth/figure-ch10-curl-inversion).

1. **Newton potential.** [[BoussinesqBlowup.CurlInversion.newtonGrad]] is $\nabla(G*F)$ with $G(z)=(2\pi)^{-1}\log|z|$. Its divergence is $\Delta(G*F)=F$. It does not vanish outside the support of $F$. It only decays.
2. **Cutoff.** A cutoff $\chi$ with $\chi=1$ on the closed ball of radius $3R/2$ and support inside the ball of radius $7R/4$ ([[BoussinesqBlowup.CurlInversion.IsCutoff]], built by [[BoussinesqBlowup.CurlInversion.cutoff_exists]]) localizes it. Since $\chi=1$ on the support of $F$, the divergence of $\chi\nabla(G*F)$ is $F$ plus the defect $\nabla\chi\cdot\nabla(G*F)$, which is [[BoussinesqBlowup.CurlInversion.cutoffError]]. The defect lives where $\nabla\chi\ne0$, in a ring between $3R/2$ and $7R/4$, and its integral is zero: integrating by parts, $\int\nabla\chi\cdot\nabla(G*F)=-\int\chi F=-\int F=0$.
3. **Bogovskii correction.** On the annulus between $5R/4$ and $15R/8$, which contains that ring, a Bogovskii operator $B$ ([[BoussinesqBlowup.CurlInversion.BogovskiiOn]]) solves $\operatorname{div}Bg=g$ for smooth $g$ of mean zero supported there, with $Bg$ supported in the annulus and one Sobolev derivative gained. Subtracting $B$ of the defect leaves a field with divergence exactly $F$, supported in the ball of radius $15R/8$:

```lean
-- from BoussinesqBlowup.CurlInversion.Basic.Construction
def recOp (χ : R2 → ℝ) (B : (R2 → ℝ) → (R2 → R2)) (F : R2 → ℝ) (x : R2) : R2 :=
  χ x • newtonGrad F x - B (cutoffError χ F) x
```

4. **Rotation and symmetrization.** The rotation $J(a,b)=(-b,a)$, [[BoussinesqBlowup.Jrot]], turns divergence into curl: $\operatorname{curl}(Jv)=\partial_0v_0+\partial_1v_1=\operatorname{div}v$. The field `BoussinesqBlowup.CurlInversion.forceRec` (`BoussinesqBlowup/Original/CurlInversion/Basic/Construction.lean`) is $\tfrac12\big(J\,v(x)-J\,v(-x)\big)$ with $v$ the output of `recOp`. It is odd by construction, and its curl is $\tfrac12\big(F(x)+F(-x)\big)=F(x)$ because $F$ is even.

`BoussinesqBlowup.CurlInversion.exists_odd_curl_inverse` (`BoussinesqBlowup/Original/CurlInversion/Basic.lean`) packages this as a linear operator `Rec` on the data of `EvenMeanZeroData R`. `Rec F` is smooth, supported in the ball of radius $2R$, odd, and has curl $F$. It gains one derivative in Hölder norms, $\|{\rm Rec}\,F\|_{C^{k+1,\alpha}}\le C\|F\|_{C^{k,\alpha}}$, and has a $C^0$ bound. `exists_velocity_force` needs the operator form, not just a field for each $F$, because linearity is what lets it commute with time derivatives. The two analytic inputs, the Bogovskii operator on an annulus and the potential theory of the Newton kernel, enter as the hypotheses [[BoussinesqBlowup.BogovskiiAnnulusR2]] and [[BoussinesqBlowup.PotentialTheoryR2]]. They are proved in [The analysis underneath](#/chapter/the-analysis-underneath) as [[BoussinesqBlowup.Lit.bogovskii_annulus_R2]] and [[BoussinesqBlowup.Lit.potential_theory_R2]].

![Three panels. Left: a smooth field with two red lobes and a blue centre inside a dashed circle. Middle: streamlines of a rotating flow around the lobes with circles at several radii. Right: three curves of field size against distance from the origin, with a shaded ring.](assets/ch10-curl-inversion.png "Inverting the curl on a compact set. (a) A synthetic residual F, even and of mean zero, supported in the ball of radius R (dashed). (b) The rotated Newton gradient J grad(G * F), whose curl is F, with the circles R, 3R/2 and 7R/4 of the cutoff and 2R of the final support. It decays but does not vanish outside the support of F. (c) The largest size on each circle of the rotated Newton gradient, of the same field after the cutoff chi, and of the defect cutoffError, whose integral vanishes (numerically, -4e-10 against 7.8e-3 for its absolute value), which is why the Bogovskii field on the shaded annulus from 5R/4 to 15R/8 can remove it. The cutoff has the bump radii 13R/8 and 27R/16 of cutoff_exists. F is synthetic, the fields are computed from it by FFT convolution, and the Bogovskii field is not drawn.")

## Assembling the smooth force

::: plain
Apply the curl inversion to the vorticity residual at each time. Because the inversion is linear and does not involve time, it commutes with time derivatives, so the bounds on the residual turn into bounds on the velocity force. Together they give everything the theorem asks of the force.
:::

The assembly `BoussinesqBlowup.SolutionConstruction.exists_velocity_force_of_rows` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual.lean`) takes $R=R_0+1$ and defines $f_u(t)={\rm Rec}\big(f_\omega(t)\big)$, which vanishes outside the ball of radius $2(R_0+1)$. Since ${\rm Rec}$ is linear and acts only in space, $\partial_t^jf_u={\rm Rec}\big(\partial_t^jf_\omega\big)$, which is `BoussinesqBlowup.SolutionConstruction.curlInverse_contDiffOn_iteratedDerivWithin` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual.lean`), and the constants of the planar estimate `BoussinesqBlowup.Layer.exists_odd_curl_inverse_interpolation` (`BoussinesqBlowup/Original/Layer/Force/Total/CurlInverse.lean`) turn (10.4) into bounds on every $\partial_t^jf_u$ in every $C^k$. A joint derivative of order $n$ in $(t,x)$ is controlled by its splittings into $j$ time and $n-j$ space derivatives, which gives a bound of the form $3^n\sum_{j\le n}C_{n-j}\Phi_{j,n-j}$. Smoothness at each point is the easy part, because before any time $t<T^*$ only finitely many layers have switched on. `BoussinesqBlowup.SolutionConstruction.exists_velocity_force` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual.lean`) concludes:

```lean
-- from BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.DesignedResidual
theorem exists_velocity_force (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
...
    ∃ fu : ℝ → R2 → R2, ∃ Rball : ℝ,
      (∀ t ∈ Ico 0 T.Tstar, ∀ x, curl2 (fu t) x = Designed.fOmega T t x) ∧
      (∀ t ∈ Ico 0 T.Tstar, ∀ x, fu t (-x) = -fu t x) ∧
      (∀ t ∈ Ico 0 T.Tstar, ∀ x : R2, Rball < ‖x‖ → fu t x = 0 ∧ Designed.fTheta T t x = 0) ∧
      SmoothForce T.Tstar (fun z : ℝ × R2 ↦ Designed.fTheta T z.1 z.2) ∧
      (∀ i : Fin 2, SmoothForce T.Tstar (fun z : ℝ × R2 ↦ fu z.1 z.2 i)) := by
```

It gives a velocity force $f_u$ whose curl is the vorticity residual, which is odd, which vanishes with $f_\theta$ outside one ball, and which, like $f_\theta$, satisfies `SmoothForce` on $[0,T^*)$. These are exactly the hypotheses of `designed_pair_solves`, so the designed fields, the pressure it produces and the forces $(f_\theta,f_u)$ solve the forced Boussinesq system classically up to $T^*$.

::: details The Lean declarations
The chain is `BoussinesqBlowup.SolutionConstruction.exists_velocity_force`, `BoussinesqBlowup.SolutionConstruction.exists_velocity_force_of_rows`, `BoussinesqBlowup.SolutionConstruction.curlInverse_contDiffOn_iteratedDerivWithin` (all in `BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual.lean`), `BoussinesqBlowup.SolutionConstruction.designed_residuals_smooth_supported` and `BoussinesqBlowup.SolutionConstruction.designed_residual_rows` (both in `BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/Smoothness.lean`). Its proof uses `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_totalj` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/Smoothness.lean`) (which rests on `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_zero_aux_total` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/UniformRows.lean`)), `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_identJ`, `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_smallj` (both in `BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/Smoothness.lean`), `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_tail2` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/UniformRows.lean`) (the square root of `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_zero_aux_tail` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/UniformRows.lean`)), `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_geom2`, `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_zero_aux_escal` (both in `BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/UniformRows.lean`), `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_LBj` and `BoussinesqBlowup.SolutionConstruction.designed_residual_rows_aux_steerj` (both in `BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual/Smoothness.lean`). The time induction is `BoussinesqBlowup.SolutionConstruction.TimeReg` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/TimeRegLayer/LayerRows.lean`) with `BoussinesqBlowup.SolutionConstruction.timeReg_all` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/TimeRegLayer.lean`). The escalation is [[BoussinesqBlowup.SolutionConstruction.Escalation.Esc]], [[BoussinesqBlowup.SolutionConstruction.Escalation.HalvingRule]], [[BoussinesqBlowup.SolutionConstruction.Escalation.beta_tendsto_zero]] and [[BoussinesqBlowup.SolutionConstruction.Escalation.m0]]. The curl inversion is `BoussinesqBlowup.CurlInversion.EvenMeanZeroData` (`BoussinesqBlowup/Original/CurlInversion/Basic/Construction.lean`), [[BoussinesqBlowup.CurlInversion.recOp]], `BoussinesqBlowup.CurlInversion.forceRec` (`BoussinesqBlowup/Original/CurlInversion/Basic/Construction.lean`) and `BoussinesqBlowup.CurlInversion.exists_odd_curl_inverse` (`BoussinesqBlowup/Original/CurlInversion/Basic.lean`).
:::

## Bounded temperature and the blowup time

::: plain
The same layer sums give two facts the final theorem needs. The temperature stays bounded even as its gradient explodes, because the layers get finer and weaker at once. And the blowup time is finite, because the stages get shorter fast enough for infinitely many of them to fit.
:::

`BoussinesqBlowup.SolutionConstruction.theta_bounded` (`BoussinesqBlowup/Original/SolutionConstruction/ForceSum.lean`) gives a constant $M_\theta$ with $|\theta(t,x)|\le M_\theta$ on $[0,T^*)\times\mathbb R^2$. The base layer is a wave $\Theta_0\sin(\xi_0\cdot x)$ under a rotated cutoff profile $\chi_0$, so it contributes at most $|\Theta_0|\sup|\chi_0|$. Layer $m\ge1$ contributes at most $3e^{-m}$, because its parked amplitude $N_m^{-1+\beta_m}$ is at most $e^{-m}$ (`BoussinesqBlowup.SolutionConstruction.theta_bounded_park_aux`, in `BoussinesqBlowup/Original/SolutionConstruction/ForceSum.lean`). The layers add up to less than $3e^{-1}/(1-e^{-1})\approx1.75$. The contrast with the gradient is the whole mechanism: the layers get weaker, but they get finer faster, so the temperature stays bounded while its gradient grows like the staircase.

[[BoussinesqBlowup.SolutionConstruction.Tstar_le]] shows that the stage times $t_k$ are bounded, that their supremum $T^*$ satisfies $T^*\le t_2+0.06$, that $t_k<T^*$ for every $k$, and that $t_k\to T^*$. The stage lengths are bounded by the numbers $\varsigma_k$ of the schedule, and for $k\ge2$ these are at most $1.2\,\mathfrak A_{k-1}^{-1/2}$. With the gap law the square roots of the $\mathfrak A_k$ grow superexponentially, and the sum of the lengths after $t_2$ is tiny. The first conclusion is what makes $T^*$ a finite time, the third is what places every stage before it, and the last is what lets [Reading off the blowup](#/chapter/reading-off-the-blowup) turn a statement about stages into a statement about $t\uparrow T^*$.

::: details The Lean declarations
The temperature bound is `BoussinesqBlowup.SolutionConstruction.theta_bounded` with `BoussinesqBlowup.SolutionConstruction.theta_bounded_layer_aux`, `BoussinesqBlowup.SolutionConstruction.theta_bounded_park_aux` and `BoussinesqBlowup.SolutionConstruction.theta_bounded_red_aux` (all in `BoussinesqBlowup/Original/SolutionConstruction/ForceSum.lean`). The blowup time is [[BoussinesqBlowup.Tower.TowerData.Tstar]], and [[BoussinesqBlowup.SolutionConstruction.Tstar_le]] with [[BoussinesqBlowup.SolutionConstruction.Tstar_le_gap_aux]] bounds it. The log-frequency growth is `BoussinesqBlowup.SolutionConstruction.theta_bounded_logN_aux` (`BoussinesqBlowup/Original/SolutionConstruction/ForceSum.lean`).
:::
