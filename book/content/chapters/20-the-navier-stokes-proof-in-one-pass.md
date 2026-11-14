---
number: 20
slug: the-navier-stokes-proof-in-one-pass
title: The Navier–Stokes proof in one pass
summary: The five steps of the Navier–Stokes construction, each with what is built, the estimate that makes it work, where the paper proves it, and the Lean declaration that closes it, followed by the notation used in the rest of the book.
phases: [ns-outline]
---

::: plain
The proof builds the blowup flow first and defines the force as whatever the flow fails to satisfy. The work is to make that force smooth through the blowup time. The first two steps leave only a stress in a band, the third cancels it, the fourth makes what remains smaller than any power, and the fifth makes the field global.
:::

The physical picture of [The physics of the blowup](#/chapter/the-physics-of-the-blowup) becomes a cancellation problem. At viscosity one, the momentum residual of a pair $(u,p)$ is

$$
R(u,p)=\partial_tu+(u\cdot\nabla)u-\Delta u+\nabla p. \tag{3.1}
$$

The task is to build a divergence-free $u$ whose velocity becomes unbounded as $t\uparrow1$, while $R(u,p)$ and every Cartesian space-time derivative $\partial_x^\alpha\partial_t^bR$ extends smoothly through $t=1$. The force is then $f:=R(u,p)$, extended past $t=1$. The construction has five steps, following the paper's sections 3.1 to 3.5:

1. A concentrating axisymmetric leading field (Theorem 4.6).
2. Corrections of that field to every order in $q^{2h}$, leaving a residual that is the divergence of an annular stress plus a flat remainder (Proposition 5.5).
3. Two families of oscillatory pulses whose averaged momentum flux cancels that stress (Propositions 7.5 and 9.5).
4. A correction cycle that improves the residual one step at a time, and a cutoff summation of all cycles (Propositions 9.6 and 9.9).
5. Localization in space and time and extension of the residual to a smooth force (Proposition 10.1, Lemmas 10.3 and 10.5).

Steps 1 to 4 end in the local Theorem 3.1, and step 5 turns it into the whole-space theorem [[NavierStokesR3.theorem_1_1]]. Chapters 21 to 27 prove the steps in this order, and the last section collects the notation of the paper's section 3.6.

![A flow chart of eight boxes in two rows: the leading field, the corrections to every order, the momentum-carrying pulses, the correction cycles and their summation, then the local theorem, the cutoff and the smooth force, the whole-space theorem with its periodic corollary, and the two breakdown alternatives, each box with its chapter and its paper result or declaration.](assets/ch20-proof-map.png "The order of the Navier–Stokes proof, with the chapter of each step. The first row builds the local field, the second carries the local theorem to the statements of the challenge.")

[Figure 20.1](#/chapter/the-navier-stokes-proof-in-one-pass/figure-ch20-proof-map) draws this order. Theorem, proposition and equation numbers in Part II are those of the paper a chapter follows, so (3.1) is equation 3.1 of the Navier–Stokes paper, and in chapters 28 to 32 the numbers are those of the Euler paper.

## The concentrating leading field

::: plain
New coordinates follow the shrinking core: a {{c20.q}} that goes to zero only at the singular point, a height, and a radius scaled to the core's width. In them the core stands still.
:::

**What is built.** Fix $0<h<1/100$ and set $\tau=1-t$, $A=\frac12+h$, $D=\frac12-h$. The similarity coordinates $(q,\eta,X)$ are defined by

$$
\tau=q(1-\eta^2),\qquad z=q^D\eta,\qquad X=\frac{r^2}{2q},\qquad q>0,\ -1<\eta<1. \tag{3.2}
$$

Eliminating $\eta$ gives one equation for $q$,

$$
q-z^2q^{2h}=\tau,\qquad \partial_q\big(q-z^2q^{2h}\big)=1-2h\eta^2\ge1-2h>0 .
$$

The left side is strictly increasing in $q$, so $q=q(z,\tau)$ is unique, and $q\asymp\tau+|z|^{1/D}$. The coordinate $q$ is the concentration scale, and it goes to zero only at the singular point $(z,\tau)=(0,0)$. On the line $\tau=0$ away from $z=0$ it stays positive, $q=|z|^{1/D}$, and $\eta=\pm1$. So "$q\downarrow0$ at bounded $X$" means approaching the singularity, while $\eta\to\pm1$ with $q>0$ means reaching $t=1$ somewhere else, where the flow will be smooth. [Figure 20.2](#/chapter/the-navier-stokes-proof-in-one-pass/figure-ch20-similarity-geometry) shows the level sets of $q$ and the regions of the construction.

![Left: level sets of q in the z tau half plane, nested arches around the origin, with the curves where eta equals plus or minus one half. Right: in the r z plane at two times, the core, the shaded wave annulus and the exterior boundary, all shrinking toward the axis.](assets/ch20-similarity-geometry.png "The similarity geometry of (3.2), computed exactly with $h=0.15$ (exaggerated, since the proof has $h<1/100$). Left: level sets of $q$ in the $(z,\tau)$ plane and the curves $|\eta|=1/2$. Only the origin has $q=0$. Right: at $\tau=0.04$ and $\tau=0.01$, the core $X\le X_c$, $|\eta|\le1/2$, the pulse annulus $X_a<X<X_b$ (shaded) and the exterior boundary $X=X_{\rm ext}$, with illustrative $X_c=2$, $X_a=4$, $X_b=12$, $X_{\rm ext}=30$.")

The leading field has the form

$$
u_\theta^{(0)}=q^{-A}E(X,\eta),\qquad u_z^{(0)}=q^{-A}U(X,\eta),\qquad ru_r^{(0)}=V_0(X,\eta),\qquad p^{(0)}=q^{-2A}\Pi(X,\eta).
$$

The profiles are built so that $E/\sqrt{2X}$, $U$ and $V_0/X$ are smooth at $X=0$, which makes the Cartesian field smooth at the axis for every $t<1$. At large $X$, $U=V_0=0$ and $E=c_\infty X^{-1/2-h}(1+O(X^{-1}))$, which joins to the heat exterior.

**Key estimate.** On the core $C_\tau=\{X\le X_c,\ |\eta|\le\eta_c\}$ I have $q\asymp\tau$, and

$$
\|u_\theta^{(0)}\|_{L^\infty(C_\tau)}\asymp\tau^{-1/2-h},\qquad \|u_z^{(0)}\|_{L^\infty(C_\tau)}\asymp\tau^{-1/2-h},\qquad \frac{\|u_r^{(0)}\|_{L^\infty(C_\tau)}}{\|u_\theta^{(0)}\|_{L^\infty(C_\tau)}}=O(\tau^h).
$$

On the circle $z=0$, $r=\sqrt{2X_*\tau}$ I have $q=\tau$ and $\eta=0$, so $u_\theta^{(0)}=E(X_*,0)\tau^{-1/2-h}\to\infty$. This is the growth that survives to the end. Axial diffusion is smaller than radial diffusion by $\ell_r^2/\ell_z^2=q^{2h}$, the expansion parameter of step 2.

**Where and Lean.** Paper section 4 and Appendices A to C, proved in [The leading order flow](#/chapter/the-leading-order-flow). In Lean, [[NavierStokes.SimilarityCoordinates.exists_positive_solution]] gives a positive root, [[NavierStokes.SimilarityCoordinates.coordinateQ]] names it, [[NavierStokes.SimilarityCoordinates.eq_coordinateQ]] shows that every positive root equals it, and [[NavierStokes.SimilarityCoordinates.tau_coordinate_identity]] proves $\tau=q(1-\eta^2)$.

### A worked example: the coordinates at $\tau=0.01$

With $h=1/200$ ($D=0.495$, $1/D=2.0202$) and $\tau=0.01$, Newton's method on $q-z^2q^{0.01}=0.01$ gives:

| $z$ | $q$ | $\eta=z/q^{0.495}$ | $q(1-\eta^2)$ | $\tau+\lvert z\rvert^{1/D}$ | $X$ at $r=0.1$ |
|---|---|---|---|---|---|
| $0$ | $0.01000$ | $0$ | $0.01$ | $0.01000$ | $0.500$ |
| $0.05$ | $0.01239$ | $0.439$ | $0.01$ | $0.01235$ | $0.403$ |
| $0.1$ | $0.01961$ | $0.700$ | $0.01$ | $0.01955$ | $0.255$ |
| $0.2$ | $0.04881$ | $0.892$ | $0.01$ | $0.04872$ | $0.102$ |

The comparison $q\asymp\tau+|z|^{1/D}$ is within $0.4\%$ here. At $\tau=0$ and $z=0.1$ the root is $q=0.1^{2.0202}=0.00955$ with $\eta=1$: a point at the terminal time with positive concentration scale, which is regular.

## Construction of the background stress

::: plain
The leading field leaves an error that is the radial divergence of a stress. The profiles are tuned so that this stress sits in a band and points in directions that two families of waves can supply.
:::

**What is built.** Let $R_\theta^{(0)},R_z^{(0)}$ be the tangential residuals of $(u^{(0)},p^{(0)})$, keeping radial viscosity and dropping axial viscosity. Define the stress $T=(T_{r\theta},T_{rz})$ by

$$
R^{(0)}_\theta=-\Big(\partial_r+\frac2r\Big)T_{r\theta},\qquad R^{(0)}_z=-\Big(\partial_r+\frac1r\Big)T_{rz},
$$

with integration constants fixed by regularity at the axis. The profiles are chosen so that $T$ is nonzero exactly on the annulus $X_a<X<X_b$, and so that it is a positive combination of the covariance directions $v_1,v_2$ of the two wave families:

$$
T=c_1v_1+c_2v_2,\qquad c_1,c_2>0\quad\text{where }T\ne0 .
$$

These are the two things the waves of step 3 can do: live in a band and carry flux in two fixed directions with positive weights. The last of the four profile stages adds a radial oscillation with phase $N\log X$ that puts the shear on the cone.

Section 5 then corrects this leading field in powers $q^{2nh}$, $n=1,2,\dots$, accounting for the radial momentum equation, axial viscosity and all lower-order terms. The series need not converge, since the cutoff summation of step 4 turns it into one field.

**Key estimate.** The background $(u_B,p_B)$ satisfies

$$
R(u_B,p_B)=-\Big(\partial_r+\frac2r\Big)T_{{\rm phys},\theta}\,e_\theta-\Big(\partial_r+\frac1r\Big)T_{{\rm phys},z}\,e_z+E_B ,
$$

where $T_{\rm phys}$ is supported in the annulus with leading term $T$, and $E_B$ is {{c20.flat}}: every Cartesian space-time derivative is $O(q^N)$ for every $N$, uniformly on bounded $X$ intervals. Only the stress part is left to cancel.

**Where and Lean.** Paper section 4.6 and Appendices A to C for the profiles, proved in [The leading order flow](#/chapter/the-leading-order-flow), and section 5 (Proposition 5.5) for the background, proved in [Correcting to every order](#/chapter/correcting-to-every-order). The stress identity is [[NavierStokes.AnnularSlowBase.residual_identity]].

::: details The background in Lean

The flatness of $E_B$ is [[NavierStokes.AnnularSlowBase.error_jetRate]], and the support of the stress is [[NavierStokes.AnnularSlowBase.normalizedStress_zero_outside]]. The background is built on [[NavierStokes.AnnularSlowBase.fixedProfile]], an element of [[NavierStokes.AnnularSlowBase.ProfileData]]. The joined nominal profile is [[NavierStokes.NominalProfile.Witness]], and the pointwise cone condition is [[NavierStokes.NominalConeAssembly.IsAdmissible]].

:::

## Oscillations and momentum transport

::: plain
Step three adds divergence-free oscillating pulses whose averaged momentum flux equals the stress, so that flux and stress cancel. Pulses that overlap in space and time are kept from interfering by an extra auxiliary variable on a torus.
:::

**What is built.** Divergence-free pulses $w$ with pressure $\pi$, added to the background. The exact identity

$$
R(u_B+w,p_B+\pi)=R(u_B,p_B)+L_{u_B}(w,\pi)+\nabla\cdot(w\otimes w),
$$

$$
L_{u_B}(w,\pi)=\partial_tw+(u_B\cdot\nabla)w+(w\cdot\nabla)u_B-\Delta w+\nabla\pi,
$$

separates the pulses' evolution in the background (the linear term) from the stress they carry (the quadratic term). The amplitudes, phases and cutoffs vary, so the pulses are built as curls, $w=\nabla\times A_{\rm wave}$, which makes $\nabla\cdot w=0$ exact.

To keep overlapping pulses from interfering, each pulse is first built as an extended field $\tilde w(r,\theta,z,t,Y)$ depending on an auxiliary variable $Y\in\mathbb T^2$, and then evaluated along a fixed {{c20.phasemap}}, $w=\tilde w(\cdot,Y(r,t))$. Overlapping labels get disjoint supports in $Y$, so their products vanish pointwise (Lemma 6.1). At most $2250$ labels meet at a point, and [[NavierStokes.LabelSumBounds.finite_sum_jet_bound]] bounds the jets of a finite label sum by $2250$ times the largest single bound.

**Key estimate.** With $\langle\cdot\rangle$ the combined angular and auxiliary average,

$$
\begin{pmatrix}\langle\tilde w_r\tilde w_\theta\rangle\\ \langle\tilde w_r\tilde w_z\rangle\end{pmatrix}=T+\text{higher-order terms},
$$

where the higher-order terms are smaller by positive powers of $q$ (Corollary 7.8). The amplitude and wavelength scale as

$$
A_{\rm wave}\asymp q^{-1/2-h/2},\qquad \ell_{\rm wave}\asymp q^{1/2+h/2},\qquad \frac{A_{\rm wave}^2}{q^{1/2}}\asymp q^{-3/2-h},
$$

and $q^{-3/2-h}$ is the size of the radial stress divergence, which matches $\partial_tu$, transport and radial viscosity in the tangential equations. Each pulse grows by extracting energy from the shear and then decays by viscosity (Lemmas 7.1 and 7.4), with a Gaussian envelope whose tails are exponentially small.

**Where and Lean.** Paper sections 6 and 7 and Proposition 9.5, proved in [The auxiliary torus](#/chapter/the-auxiliary-torus) and [Oscillations that carry momentum](#/chapter/oscillations-that-carry-momentum). The covariance identity, that the averaged product of the summed pulses equals a partition factor times the leading stress, is proved inside [[NavierStokes.SelectedPrimaryCovariance.averagedDefect_meanClass]]. The pulse equation is [[NavierStokes.SelectedSignedDynamics.unitPulse_ode]], and the inputs to Proposition 7.5 are [[NavierStokes.SelectedPrimaryBounds.local_inputs]].

## Correction and summation

::: plain
Each correction cycle cancels the current error and gains a fixed small power of the concentration scale. Infinitely many cycles are summed with switches that turn each one on only close to the singular point.
:::

**What is built.** Starting from $(u_B+w,p_B+\pi)$, the paper reconstructs the pressure and corrects the angularly averaged velocity and its radial integral defects, giving a pair $(u^{[0]},p^{[0]})$ (Proposition 9.5). At stage $j$ it adds a divergence-free increment,

$$
u^{[j+1]}=u^{[j]}+\delta u_j,\qquad p^{[j+1]}=p^{[j]}+\delta p_j,
$$

$$
R(u^{[j+1]},p^{[j+1]})=R(u^{[j]},p^{[j]})+L_{u^{[j]}}(\delta u_j,\delta p_j)+\nabla\cdot(\delta u_j\otimes\delta u_j).
$$

This is the expansion of step 3 with the current field as the background. One cycle (Proposition 9.6) cancels in turn the nonzero angular modes, the averaged stress, the part of the angular mean with zero auxiliary mean and five radial moments. The linear remainders and quadratic interactions it creates enter the next stage.

**Key estimate.** The residual decay is measured by an exponent $\sigma_j$. For Cartesian derivatives of order $m$, the stage-$j$ bound contains the power $q^{h\sigma_j-K_m}$, where the loss $K_m$ does not depend on $j$ (9.18). Initialization and one cycle give

$$
\sigma_0=\frac15,\qquad \sigma_{j+1}=\sigma_j+\frac1{10},\qquad \sigma_j=\frac15+\frac j{10}\to\infty .
$$

The loss $K_m$ is paid once, while the gain $h\sigma_j$ grows by $h/10$ at every stage, so for each fixed $m$ it eventually beats $K_m$ and any further power one asks for.

**Lean.** [[NavierStokes.SelectedCyclePreservation.next_runInvariant]] proves that one cycle preserves the run invariant and raises the exponent from $\sigma$ to $\sigma+1/10$, given $\sigma\ge1/5$, and [[NavierStokes.SelectedCyclePreservation.state_runInvariant]] gives every stage $j$ the exponent $\sigma_j$. The run invariant [[NavierStokes.SelectedCyclePreservation.RunInvariant]] has three parts: the analytic bounds, the agreement of the stored coefficients between overlapping charts, and their periodicity on the torus. For the state of a stage, the chart part compares three fields between two charts, the mean velocity, the mean pressure and the velocity oscillation ([[NavierStokes.PhysicalResidualNaturality.StateOn]]). These are the only inputs of a later source that come from the state, so the oscillatory pressure and the stored errors of a state are not compared. The original Lean proof compared the whole stored state, seven fields, with the oscillatory pressure and the three stored errors among them. It is kept in the library `NavierStokesOriginal`, with the comparison in `NavierStokes/Original/Waves/Physical/ResidualNaturality.lean` and the invariant of every stage as `NavierStokes.Original.state_runInvariant` in `NavierStokes/Original/Actual.lean`.

::: details The ledger in Lean

The ledger is [[NavierStokes.ExponentLedger.stageParameter]], defined as `1 / 5 + (n : ℝ) / 10`, and [[NavierStokes.SelectedIterationLedger.sigma]] uses it. The analytic content of one operation is [[NavierStokes.CorrectionAnalyticStep.step]], and the five moment rows of Lemma 8.7 are solved on a power-law patch by [[NavierStokes.FiveRowRank.five_rows]].

:::

### A worked example: how slowly the cycle gains

At $q=10^{-3}$ with $h=1/200$, the factor $q^{h\sigma_j}$ is

| $j$ | $\sigma_j$ | $q^{h\sigma_j}$ |
|---|---|---|
| $0$ | $0.2$ | $0.9931$ |
| $1$ | $0.3$ | $0.9897$ |
| $2$ | $0.4$ | $0.9863$ |
| $10$ | $1.2$ | $0.9594$ |
| $100$ | $10.2$ | $0.7031$ |

Each cycle multiplies the bound by $q^{h/10}=0.99655$. For a derivative order whose loss is $K_m=1$, the bound $q^{h\sigma_j-K_m}$ tends to zero with $q$ only once $h\sigma_j>1$, that is $\sigma_j>200$, which needs $j>1998$ cycles. The cycle wins because the exponent is unbounded: for every $m$ and $N$ some finite stage has $h\sigma_j-K_m>N$. That is all the summation needs.

### Summing the stages

The stages are summed with cutoffs on their potentials and pressures, then curled, so the sum stays divergence-free. Lemma 5.4 states the scheme: with a fixed smooth $\chi$ equal to one on $[0,1/2]$ and zero on $[1,\infty)$, and scales $a_{j+1}\ge2a_j$,

$$
U=U_0+\sum_{j\ge1}\Big(\mathrm{curl}\big(\chi(a_jq)A_j\big)+\chi(a_jq)B_j,\ \chi(a_jq)p_j,\ \chi(a_jq)T_j\Big).
$$

Stage $j$ is switched off where $q>1/a_j$ and fully on where $q<1/(2a_j)$. So at any point with $q\ge\delta>0$, every stage with $a_j>1/\delta$ vanishes identically on a neighbourhood, and the sum is finite there. Near $q=0$ the sum is a partial sum plus a tail, and the scales are chosen recursively so that the tail after any fixed number of derivatives is summable (5.37), as in Borel's construction of a smooth function with prescribed Taylor coefficients. The cutoff errors, where $\chi'(a_jq)\ne0$, are harmless because stage $j$ there is already flat to the order needed. [Figure 20.3](#/chapter/the-navier-stokes-proof-in-one-pass/figure-ch20-cutoff-summation) shows the cutoffs and the count of live stages.

![Top: a row of smooth step functions of q, each switching on at half the previous scale, with a vertical marker at the current q. Bottom: bars for stages 1 to 14 showing the cutoff value at that q. The first few equal one, one is in transition, the rest are zero.](assets/ch20-cutoff-summation.png "Shrinking cutoffs $\chi(a_jq)$ of Lemma 5.4 with the schematic doubling $a_j=2^j$ (the proof picks $a_j$ from (5.37), and only $a_{j+1}\ge2a_j$ matters here). At $q=3.3\times10^{-3}$, stages 1 to 7 are fully on, stage 8 is in transition and stages 9 onward vanish.")

![Animation of the cutoff sum as q decreases toward zero.](assets/ch20-cutoff-summation.gif "Animation of Figure 20.3. As $q\downarrow0$ more stages switch on, but at each $q>0$ only finitely many are nonzero.")

::: details Local finiteness in Lean

Local finiteness is one generic lemma, used for the background sum and for the correction sum:

```lean
-- from NavierStokes.Iteration.Diagonal.Solenoidal
theorem eventually_zero_tail {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {q : X → ℝ} {x : X} (hq : ContinuousAt q x) (hqx : 0 < q x)
    (A : ℕ → X → V) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 x, ∀ j : ℕ, N ≤ j → cutStage a q A j y = 0 := by
  obtain ⟨N, hN⟩ := SmoothCutoffs.scaledCutoffs_zero_on_common_neighborhood a ha hqx
  refine ⟨N, ?_⟩
  filter_upwards [hq (lt_mem_nhds (half_lt_self hqx))] with y hy
  intro j hj
  simp only [cutStage, hN j hj (q y) hy, zero_smul]
```

This is [[NavierStokes.SolenoidalDiagonal.eventually_zero_tail]]. It needs only $a_j\to\infty$, and the doubling $a_{j+1}\ge2a_j$ is used for the tail estimate. For the background, [[NavierStokes.SlowBorelBase.slowStage_locally_zero]] and [[NavierStokes.SlowBorelBase.slowSum_smoothOn]] apply it. For the corrections, [[NavierStokes.LocalResidualFlatness.selected_schedule]] produces one schedule $a$ with all-order flatness, and [[NavierStokes.SelectedCandidateAssembly.selected_witness]] assembles the stages on the common domain of Lemma 9.7.

:::

**Where.** Paper sections 8 and 9, proved in [Mean corrections](#/chapter/mean-corrections) and [Closing the iteration](#/chapter/closing-the-iteration), and Lemma 5.4 for the summation, proved in [Correcting to every order](#/chapter/correcting-to-every-order).

### The local theorem

The output of steps 1 to 4 is Theorem 3.1. There are constants $0<h<1/100$, $q_*>0$, $0<X_a<X_{\rm ext}$ and smooth fields on $\Omega_*=\{\tau>0,\ q<q_*\}$ such that:

1. $u=\mathrm{curl}\,A+B\,e_\theta$ with $A$ and $Be_\theta$ smooth at the axis, and $u$ divergence-free (3.3).
2. Every derivative of $A$, $Be_\theta$, $p$ is bounded on compact sets with $c\le q\le c'<q_*$, up to $\tau=0$, with compatible limits.
3. For every $\alpha,b,N$ and every finite $X_1$, $|\partial_x^\alpha\partial_t^bR(u,p)|\le C_{\alpha,b,N,X_1}q^N$ on $0\le X\le X_1$ (3.4). For $X\ge X_{\rm ext}$ the residual vanishes with $A=0$, $B=K(r,\tau)$, $p=-\int_r^\infty K^2/\rho\,d\rho$, $K=r^{-1-2h}H_{\rm ext}(\tau/r^2)$ (3.5).
4. For some $X_{\rm in}\in(0,X_a)$ and $e_0>0$, $u_\theta(\sqrt{2X_{\rm in}\tau},0,0,1-\tau)=\tau^{-A}(e_0+O(\tau^{2h}))$ (3.6).

Item 4 is the blowup. The form $K=r^{-1-2h}H_{\rm ext}(\tau/r^2)$ is the heat exterior of Chapter 19, with the power $2^A$ and $c_\infty$ absorbed into $H_{\rm ext}$. In Lean this is [[NavierStokes.LocalPaper.local_theorem]].

::: details The local theorem in Lean

[[NavierStokes.LocalPaper.local_theorem]] asserts the existence of data satisfying the structure [[NavierStokes.LocalPaper.Properties]]. Its last three fields are items 3 and 4:

```lean
-- from NavierStokes.Local
  residual_flatness : ∀ m : ℕ, ∀ r : ℝ, 0 ≤ r → ∀ X : ℝ, 0 ≤ X →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ w : SpaceTime,
      w.1 < 1 → PhysicalWaveSum.physicalQ h w < δ →
      AxisymmetricFields.radialEnergy w.2 / PhysicalWaveSum.physicalQ h w ≤ X →
      ‖iteratedFDeriv ℝ m (fun z ↦ navierStokesResidual u p z.1 z.2) w‖ ≤
        C * PhysicalWaveSum.physicalQ h w ^ r
  exterior : ∀ w : SpaceTime, w.1 < 1 → PhysicalWaveSum.physicalQ h w < qstar →
    Xext ≤ AxisymmetricFields.radialEnergy w.2 / PhysicalWaveSum.physicalQ h w →
      A w = 0 ∧ D w = BaseExterior.heatVelocity heatNormalization h w ∧
      p w = BaseExterior.heatPressureField heatNormalization h w ∧
      navierStokesResidual u p w.1 w.2 = 0
  angular_growth : AngularRayGrowth h Xa u
```

The ratio `radialEnergy w.2 / physicalQ h w` is $X=r^2/(2q)$, and the full $m$-th Fréchet derivative covers every $\partial_x^\alpha\partial_t^b$ with $|\alpha|+b=m$. In `residual_flatness` the letter `r` is the power $N$, not a radius, and `X` is the bound $X_1$. The growth clause is proved by [[NavierStokes.LocalAngularGrowth.selectedVelocity_angularGrowth]], and the exterior clause is [[NavierStokes.LocalPaper.Properties.exterior]].

:::

## Localization and completion

::: plain
The local field is multiplied by smooth cutoffs in space and time, and its residual becomes the force. Bounded energy and a uniqueness argument finish the whole-space theorem, and periodization gives the torus version.
:::

**What is built.** Using the potential form of item 1, multiply $A$, $B$ and $p_{\rm loc}$ by $c=\chi_x\chi_t$, where $\chi_x$ is smooth, axisymmetric, compactly supported, and $\chi_t$ vanishes on $[0,1-\tau_0]$ for some $0<\tau_0<1/2$, with both equal to one near $(0,1)$. Then take the curl:

$$
u=\mathrm{curl}(cA)+cB\,e_\theta,\qquad p=c\,p_{\rm loc},\qquad u=c\,u_{\rm loc}+\nabla c\times A .
$$

The third equation is the product rule $\mathrm{curl}(cA)=c\,\mathrm{curl}A+\nabla c\times A$. The supports are chosen so that $q<q_*/2$ wherever $c\ne0$ and $t<1$. For $t<1$ set $f=R(u,p)$. Differentiating the cutoffs produces terms such as $(\partial_tc-\Delta c)u_{\rm loc}$, $p_{\rm loc}\nabla c$ and $(c^2-c)(u_{\rm loc}\cdot\nabla)u_{\rm loc}$, all supported in the transition regions, away from $(0,1)$.

**Key estimate.** Near $(0,1)$ the cutoffs are one and $f$ is the local residual, flat by (3.4) for $X\le X_{\rm ext}$ and zero beyond. In the transition regions near $t=1$, item 2 bounds every derivative where $q$ stays positive. Where $r$ stays positive while $q\to0$, the field is the heat swirl with $A=0$, and the heat bounds give the limits. So every derivative of $f$ has a limit as $t\uparrow1$, uniformly on $\mathbb R^3$ (Lemma 10.2). Lemma 10.3 then extends $f$ past $t=1$ to a force in $C_c^\infty(\mathbb R^3\times(0,\infty))$ supported in $K\times[0,2]$, by a Borel sum in time.

Energy is bounded: the core energy is $\asymp\tau^{1/2-3h}$ and the core dissipation $\asymp\tau^{-1/2-3h}$ is integrable since $h<1/6$ (Lemma 10.4). Finally, any smooth solution with the same force, zero initial datum and bounded energy agrees with $u$ on every $[0,T]$, $T<1$ (Lemma 10.5), so it would inherit the blowup. No global smooth bounded-energy solution exists.

**Where and Lean.** Paper section 10, carried out in [Whole space and torus breakdown](#/chapter/whole-space-and-torus-breakdown). The whole-space theorem is [[NavierStokesR3.theorem_1_1]], and the periodic corollary, obtained by compressing the compact candidate into a unit cell, is [[NavierStokes.PeriodicPaper.periodic_corollary]].

::: details The localization in Lean

The compactly supported candidate is [[NavierStokes.R3CompactCandidate.selected_compact_candidate]], and the fields vanish for $|t|\le3/8$ by [[NavierStokes.TimeLocalization.activatedVelocity_zero_early]] and [[NavierStokes.TimeLocalization.activatedPressure_zero_early]]. The force extension is [[NavierStokes.SpacetimeGluing.smoothExtension]] with [[NavierStokes.SpacetimeGluing.smoothExtension_contDiff]], and [[NavierStokes.CandidateFromLimits.force_eq_activated_residual]] identifies the force with the residual before time one. Energy is [[NavierStokesR3.CompactEnergy.uniform_finite_energy]], and uniqueness is [[NavierStokesR3.WholeSpaceUniqueness.classical_uniqueness_on_Icc]].

:::

## Notation

::: plain
Constants may depend on everything fixed before the concentration scale goes to zero, never on the scale itself. Four indices are kept apart: the order of the background expansion, the correction stage, the dyadic band and the Fourier harmonic. The subsections fix the averages, the rescaled coordinates on each band, and the classes that record how large a coefficient is.
:::

All profile choices are fixed before $q\downarrow0$. Constants may depend on those choices and on the derivative order, never on the concentration scale. $O(q^a)$ means a bound $Cq^a$ on the stated domain. Four indices are kept apart: the background expansion order $n$, the correction stage $j$, the dyadic band $\ell$, and the Fourier harmonic.

### Averages

::: plain
Two averages are used: around the axis, and over the auxiliary torus that separates overlapping pulses. Their composition is the fast average that turns products of oscillations into momentum fluxes.
:::

For a scalar $F(r,\theta,z,t,Y)$ on the extended domain, with $Y\in\mathbb T^2=\mathbb R^2/\mathbb Z^2$ independent of the physical coordinates,

$$
\langle F\rangle_\theta=\frac1{2\pi}\int_0^{2\pi}F(r,\vartheta,z,t,Y)\,d\vartheta,\qquad \langle F\rangle_Y=\int_{\mathbb T^2}F(r,\theta,z,t,Y')\,dY', \tag{3.7}
$$

$$
\langle F\rangle=\langle\langle F\rangle_\theta\rangle_Y=\langle\langle F\rangle_Y\rangle_\theta. \tag{3.8}
$$

The two orders in (3.8) agree because both are integrals over the product of a circle and a two-torus, and Fubini's theorem lets the integrations be exchanged for a continuous integrand.

Angular averaging holds $Y$ fixed, while auxiliary averaging holds the physical point fixed. The composition is the fast average for wave fields. Averages act on cylindrical components, and they are taken before evaluating at the phase map $Y(r,t)$. The auxiliary zero-mean part of an angular mean coefficient is

$$
f^\circ=f-\langle f\rangle_Y,\qquad\langle f^\circ\rangle_Y=0, \tag{3.9}
$$

and the radial average used in the profiles is

$$
A_X(f)(X,\eta)=\frac1X\int_0^Xf(X',\eta)\,dX'. \tag{3.10}
$$

The averages act on cylindrical components for a reason: the Cartesian components of a swirling field change sign around the axis, so their angular average would be zero even for a strong swirl. The cylindrical component $u_\theta$ of a pure swirl is its own average.

The auxiliary torus parametrizes oscillations. It is unrelated to the spatial torus $\mathbb T^3$ of the periodic corollary.

### Dyadic charts

::: plain
Each band of concentration scales gets its own rescaled coordinates, in which the core has size of order one, and derivatives are measured in those units. The band carries a small parameter and a slow time scale. With an exponent as small as the proof uses, the small parameter becomes small only on very fine bands, so the argument is qualitative: every condition reads "for a small enough concentration scale".
:::

On a band with index $\ell$, $Q=2^{-\ell}$ is fixed, $q\asymp Q$, and

$$
(R,Z,T)=\Big(\frac r{\sqrt Q},\ \frac z{Q^D},\ \frac\tau Q\Big),\qquad \varepsilon=Q^h,\qquad S_*=\ell^2 .
$$

The three chart coordinates divide by the three scales of the core: width $\sqrt Q$, length $Q^D$ and time $Q$. In them the core on band $\ell$ has size of order one, the same on every band, and all bands can be treated by one set of estimates. The small parameter $\varepsilon=Q^h$ is the square root of the axial diffusion ratio $q^{2h}$ at that band.

The normalized operators carry the factor $\sqrt Q$ that converts physical derivatives to chart units: $D_r=\sqrt Q\,\partial_r$ (with the chain rule for the phase map), $D_z=\sqrt Q\,\partial_z=\varepsilon\partial_Z$, $D_\theta=R^{-1}\partial_\theta$, and

$$
\nabla_*f=(D_rf,D_\theta f,D_zf),\qquad \mathrm{div}_*a=(D_r+R^{-1})a_r+D_\theta a_\theta+D_za_z,
$$

$$
\mathrm{curl}_*a=\big(D_\theta a_z-D_za_\theta,\ D_za_r-D_ra_z,\ (D_r+R^{-1})a_\theta-D_\theta a_r\big). \tag{3.11}
$$

The identity $\sqrt Q\,\partial_z=\varepsilon\partial_Z$ is where $\varepsilon$ enters: $\partial_z=Q^{-D}\partial_Z$, and $\sqrt Q\,Q^{-D}=Q^{1/2-D}=Q^h$. So axial derivatives in chart units come with one factor $\varepsilon$ each, which is the chart form of the statement that axial variation is slow.

The small parameter of a band is $\varepsilon=Q^h$, the slow scale is $S_*=\ell^2$, and the pulse carrier frequency is $k=\lceil\varepsilon^{-1/2}\rceil$, which keeps $\varepsilon k^2$ of order one so viscosity stays in the leading amplitude equation. With $h=1/200$: at $\ell=10$, $Q=9.77\times10^{-4}$, $\varepsilon=0.966$, $S_*=100$, $k=2$, and at $\ell=40$, $Q=9.1\times10^{-13}$, $\varepsilon=0.871$, $S_*=1600$, $k=2$. The estimates of the proof hold "for $q$ sufficiently small", and with $h$ this small $\varepsilon$ becomes small only at very large $\ell$. The argument is qualitative in $q$, and all the conditions it needs are of the form $q<q_*$.

Going further down the bands makes the point sharper. Since $\varepsilon=2^{-h\ell}$, it halves every $200$ bands with $h=1/200$. It is $0.707$ at $\ell=100$ and $0.5$ at $\ell=200$, where $k$ is still $2$. It reaches $0.100$ at $\ell=664$, where $k=4$ and $\varepsilon k^2=1.6$, and $0.031$ at $\ell=1000$, where $k=6$ and $\varepsilon k^2=1.1$. So $\varepsilon k^2$ stays between one and four across all of these, as the choice of $k$ intends, while $Q$ itself is below $10^{-300}$ at $\ell=1000$.

### Coefficient classes

::: plain
Three classes record the size of wave amplitudes, angular means and radial moments as powers of the band's small parameter, with constants uniform over bands, labels and points. The iteration tracks which class each new term falls into.
:::

The classes $W_\alpha$, $M_\alpha$, $S_\alpha$ record wave amplitudes, angular mean coefficients and radial moments in normalized units. With $\partial^I$ ordinary derivatives in the chart and auxiliary coordinates,

$$
f\in M_\alpha\Rightarrow|\partial^If|\le C_{j,I}\varepsilon^\alpha S_*^{b_{j,I}}\zeta\delta^{-d_{j,I}},\qquad a\in W_\alpha\Rightarrow|\partial^Ia|\le C_{j,I}\varepsilon^\alpha S_*^{b_{j,I}}\sqrt\zeta\,\delta^{-d_{j,I}}P_v,
$$

$$
F\in S_\alpha\Rightarrow|\partial^I_{Z,T}F|\le C_{j,I}\varepsilon^\alpha S_*^{b_{j,I}},
$$

where $\zeta,\delta$ are radial edge weights (6.23) and $P_v$ is the pulse envelope (7.12). The constants are uniform in the band, label, rectangle copy and point. Full definitions are Definitions 6.4 and 6.5, treated in [The auxiliary torus](#/chapter/the-auxiliary-torus).

I read the three bounds as one pattern with three weights. The power $\varepsilon^\alpha$ is the size that matters for the iteration. The power of $S_*=\ell^2$ is a polynomial loss in the band index, which any positive power of $\varepsilon=2^{-h\ell}$ eventually beats. The wave class carries $\sqrt\zeta$ where the mean class carries $\zeta$, since a mean coefficient is quadratic in wave amplitudes, and the wave class carries the envelope $P_v$, since a wave lives only while its pulse is on.

### Two conventions

::: plain
A field is regular at the axis when it extends smoothly across the axis in Cartesian coordinates. The relation "much smaller than" means a ratio is required to be small enough given everything already chosen. In Lean this order of choices is the order of the existential quantifiers.
:::

Definition 3.2: a leading field is regular at the axis if its velocity and pressure extend smoothly across $r=0$ in Cartesian coordinates for $t<1$. For scalar profiles it means a smooth extension in $(X,\eta)$ to $X=0$.

Definition 3.3: $\alpha\ll\beta$ means $\alpha/\beta$ is required to be sufficiently small, with the allowed size depending on all data already fixed. In a chain of constants, choices go from right to left, and small reciprocals specify large parameters. In Lean this order is the order of existential choices: the exponent is `SelectedPrimary.h`, taken from the outgoing profile data, and [[NavierStokes.LocalAngularGrowth.selected_exponent_small]] records $0<h<1/100$ for it.

As an example of reading a chain, $a\ll b\ll1$ means $b$ is chosen first, small enough for everything that depends only on it, and then $a$ is chosen small enough given $b$. In Lean such a chain becomes nested existentials, the outer one for $b$ and the inner one for $a$, with the inner witness allowed to depend on the outer.

Table 1 of the paper lists the principal symbols with their definitions. The ones used most in this book are:

- $E,U,V_0,\Pi$ (leading profiles, (4.3), (4.7)).
- $T_0$ and $T=q^{-A-1/2}T_0$ (leading stress, (4.11)).
- $T_{\rm phys}$, $E_B$ (summed stress and flat remainder, (5.41)).
- $u^{[j]},p^{[j]}$ (fields after $j$ cycles, (9.7)).
- $K,H_{\rm ext}$ (exterior swirl, (3.5)).
- $Y$, $J_g$ (auxiliary torus variable and its covering matrix, (6.2), (6.3)).
