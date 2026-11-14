---
number: 9
slug: climbing-the-staircase
title: Climbing the staircase
summary: The construction is an induction on stages. Each stage runs a whole family of manoeuvres, one for every hump length, and keeps the first one whose new layer parks. The landing is known to exist because every error of the partial differential equation is followed into a box that interval certificates cover. A gap law makes the stages shrink so fast that their total time is finite.
phases: [staircase]
---

::: plain
The tower of the last chapter can run one stage. The staircase runs infinitely many, and each stage must end with its new layer parked exactly the way the next stage expects. The only free number in a stage is the length of one hump in the stirring. The proof runs every length at once, keeps the first one that parks the new layer, and then glues the stages into one flow whose stage times add up to a finite blowup time.
:::

The construction of Alpöge and Buckmaster [@fluid_lean] is a staircase. Stage $k$ starts at the time $t_k$ with layer $k$ parked: its vorticity amplitude is zero and its wave vector points straight up. During the stage a new layer $k+1$ grows on top of it, and the stirrer takes the pair through the manoeuvre of [One stage as an ordinary differential equation](#/chapter/one-stage-as-an-ordinary-differential-equation): a ramp and a coast up to a crossing, an over-tilt whose hump has length $D$, and then a hold. The stage ends at $t_{k+1}$, when layer $k+1$ is parked in turn. Its temperature gradient is larger than its parent's by a factor that is itself astronomically large, and the next stage starts from there.

Chapter 05 certified the manoeuvre as an equation in four numbers, chapter 07 built one layer, and chapter 08 wrote all the layers as one Volterra equation. Three things are left. The hump length must be chosen so that the new layer lands, in the tower and not only in the model equation. The tower's errors must stay inside the boxes the certificates cover. And the stages must be stacked forever in finite total time.

The theorems of this chapter, Theorem H for one stage and the tower theorem, are those of the planar staircase. They belong to the original proof of the Boussinesq theorem, which is kept as the library `BoussinesqBlowupOriginal` in `BoussinesqBlowup/Original/` ([The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass)), and they are named below with their files. The forced Euler proof proves their ring twins under `EulerBlowup/StageStep/` and `EulerBlowup/Tower/` ([The ring tower](#/chapter/the-ring-tower)) on top of the planar stage machinery. That machinery is what the default library `BoussinesqBlowup` keeps, and the links of this chapter point to it.

## Tower data

::: plain
The record of a construction lists the parking times, the start of each manoeuvre, the parameters of every layer, the stirrer angle and the layers themselves. Each stage is summarised by one number, the size of the new layer's temperature gradient when it parks. The ratio of two consecutive sizes says how much a stage gained.
:::

The {{c09.towerdata}} are a [[BoussinesqBlowup.Tower.TowerData]]: base and layer parameters $P_m$, parking times $t_k$, manoeuvre starts, the stirrer angle $\psi(t)$, the chosen hump lengths, and every layer with its phase and its propagators. Layer $m$ enters at $t_{m-1}$ and parks at $t_m$. Stage $k$ is the interval $[t_k,t_{k+1}]$, [[BoussinesqBlowup.Tower.TowerData.I]], and its parent is layer $k$.

The {{c09.flatvalue}} of layer $k$ is the size of its temperature gradient at the moment it parks, [[BoussinesqBlowup.Tower.TowerData.Aflat]]. Together with [[BoussinesqBlowup.Tower.TowerData.frakA]], [[BoussinesqBlowup.Tower.TowerData.rho]] and [[BoussinesqBlowup.Tower.TowerData.sigmaFlat]] it gives four numbers per layer,

$$
A_k=|\Theta_k(t_k)|\,|\xi_k(t_k)|,\qquad \mathfrak A_k=\kappa A_k,\qquad \rho_k=\frac{A_k}{A_{k-1}},\qquad \sigma_k=\sqrt{\mathfrak A_k}. \tag{9.1}
$$

The rate $\sigma_k$ is the natural clock of a parked layer. Buoyancy acting on a temperature gradient of size $A_k$ builds vorticity at the rate $\kappa A_k$, so within the time $1/\sigma_k$ it builds a vorticity of size $\sigma_k$, and that vorticity turns the flow near the origin on the same time scale. A layer's vorticity divided by such a rate is its clock, [[BoussinesqBlowup.Tower.TowerData.clock]].

What a tower has achieved by stage $k$ is recorded by [[BoussinesqBlowup.Tower.TowerData.StateRed]], which [[BoussinesqBlowup.Tower.TowerData.State]] extends with thresholds and jet bounds. Its fields read like a checklist. The times start at $t_0=0$ and increase, and each manoeuvre starts strictly inside its stage. At $t_k$ the parent is parked, $\Omega_k(t_k)=0$, every older vorticity is positive, and the parent's wave vector is vertical. Every earlier layer ended its stage with its clock between $2.12$ and $2.42$. The stage lengths obey $t_{j+1}-t_j\le e^{0.0022}\varsigma_j$, the field `lengths`, with a {{c09.stagetime}} $\varsigma_j$ defined below. And the flat values obey a gap law.

## The gap law

::: plain
The gap law says how much each stage must gain. The required factor is a power of the size already reached, and the power grows with the stage number, so the number of digits multiplies at every stage. The stages then shorten so quickly that their lengths add up to a finite time.
:::

The {{c09.gaplaw}} is a property of the two sequences $\mathfrak A$ and $\rho$. It asks for positive sizes, a base of at least $10^5$, the recursion $\mathfrak A_n=\mathfrak A_{n-1}\rho_n$ that (9.1) forces, ratios of at least $10^{10}$, a first ratio of at least $2.8\times10^{23}$ at the base normalisation, and the gap itself:

```lean
-- from BoussinesqBlowup.TowerData.Schedule
structure GapLaw (frakA rho : ℕ → ℝ) : Prop where
  frakA_pos : ∀ n, 0 < frakA n
  frakA0 : (1e5 : ℝ) ≤ frakA 0
  mult : ∀ n, 1 ≤ n → frakA n = frakA (n - 1) * rho n
  rho_floor : ∀ n, 1 ≤ n → (1e10 : ℝ) ≤ rho n
  rho1 : (2.8e23 : ℝ) * (frakA 0 / 1e5) ^ 2 ≤ rho 1
  gap : ∀ n, 1 ≤ n → Real.exp 67 * frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) ≤ rho (n + 1)
```

In formulas the last field reads

$$
\rho_{n+1}\ge e^{67}\,\mathfrak A_n^{\,2.5+3.17(n-1)},\qquad n\ge1. \tag{9.2}
$$

The gap law is not assumed of the tower. The fields `S7_base`, `S7_rho1` and `S7_gap` of `StateRed` record each instance as the stage that produces it lands, and [[BoussinesqBlowup.SolutionConstruction.Tstar_le_gap_aux]] reads the whole law off a finished tower. The instances come from escalation.

The smallest staircase the law allows takes every inequality at equality with $\mathfrak A_0=10^5$. Its first rungs are

| $k$ | $\log_{10}\rho_k$ | $\log_{10}\mathfrak A_k$ | digits gained, as a multiple |
|---|---|---|---|
| 0 | | 5 | |
| 1 | 23.4 | 28.4 | 5.7 |
| 2 | 100.2 | 128.7 | 4.5 |
| 3 | 758.6 | 887.3 | 6.9 |
| 4 | 7,872.6 | 8,760 | 9.9 |
| 5 | 105,236 | 113,996 | 13.0 |

From stage 2 on the number of digits is multiplied by $3.5+3.17(n-1)$ plus a little, so the multiplier itself grows by about $3.17$ at every rung. Any true tower is at least this steep.

The gap law sets the scale of every manoeuvre. The {{c09.stirring}} of layer $m$ is [[BoussinesqBlowup.Tower.Schedule.steerR]], and with [[BoussinesqBlowup.Tower.Schedule.psi0R]] and [[BoussinesqBlowup.Tower.Schedule.varpiR]] it fixes the tilt and the slow rate of the manoeuvre that builds layer $m$:

$$
\mathrm{steer}_m=\begin{cases}0.45/\sqrt2, & m\le2,\\[2pt] 55.2\,\mathfrak A_{m-1}^{1/3}\rho_{m-1}^{-1/2}, & m\ge3,\end{cases}
\qquad
\psi_0(m)=\mathrm{steer}_m\,\mathfrak A_{m-1}^{-1/3},\qquad
\varpi_{m-1}=\mathrm{steer}_m\,\mathfrak A_{m-1}^{1/6}. \tag{9.3}
$$

The slow rate is $\varpi_k=\psi_0(k+1)\,\sigma_k$, the $\varpi$ of chapter 05. For $k\ge2$ the formulas collapse to $\psi_0(k+1)=55.2\,\rho_k^{-1/2}$ and $\varpi_k=55.2\,\sigma_{k-1}$. On the smallest staircase the tilts are $\psi_0(1)=0.00686$, $\psi_0(2)=1.05\times10^{-10}$ and $\psi_0(3)=4.3\times10^{-49}$. The dressed windows, used from layer 2 on, need $\psi_0\le1/800$, and the schedule meets that with seven digits to spare at layer 2 and dozens after.

The stage time is [[BoussinesqBlowup.Tower.TowerData.varsigma]],

$$
\varsigma_k=\frac{1.09}{\sigma_{k-1}}+\frac{3.8}{\varpi_k}. \tag{9.4}
$$

Each term is one part of the stage. The drive records of a stage run, [[BoussinesqBlowup.Tower.StageDrive]], put every time before the manoeuvre starts within $1.09/\sigma_{k-1}$ of $t_k$. This is the free part, in which the child grows before the manoeuvre starts. The manoeuvre lasts at most $3.8$ units of slow time, which is window W4 of chapter 05, and slow time runs at the rate $\varpi_k$. For $k\ge2$, $\varpi_k=55.2\,\sigma_{k-1}$ and the two terms merge into

$$
\varsigma_k=\Big(1.09+\frac{3.8}{55.2}\Big)\mathfrak A_{k-1}^{-1/2}=1.15884\,\mathfrak A_{k-1}^{-1/2}.
$$

On the smallest staircase the base stage ends within $3.8/(\psi_0(1)\sqrt{\kappa A_0})=1.753$ of the start of its manoeuvre, the field `dur1`. Then $\varsigma_1=0.00366$, $\varsigma_2=6.9\times10^{-15}$ and $\varsigma_3=5.4\times10^{-65}$. [[BoussinesqBlowup.Tower.Schedule.tail_time_le]] adds up the tail. If each length from stage 2 on is at most $1.2\,\mathfrak A_{n-1}^{-1/2}$, which $e^{0.0022}\varsigma_n$ is, then consecutive bounds shrink by $\rho_n^{-1/2}\le10^{-5}$, the tail is dominated by a geometric series, and

$$
\sum_{j\ge2}(t_{j+1}-t_j)\le0.06. \tag{9.5}
$$

[[BoussinesqBlowup.SolutionConstruction.Tstar_le]] turns this into the statement about the blowup time. The parking times are bounded, their supremum [[BoussinesqBlowup.Tower.TowerData.Tstar]] satisfies $T^\ast\le t_2+0.06$, every $t_k$ lies strictly below $T^\ast$, and $t_k\to T^\ast$. The bound $0.06$ is generous. On the smallest staircase the tail is $6.9\times10^{-15}$, almost all of it stage 2.

![Left: parking times t1 at 1.753 and t2 to t5 on one line at 1.757, under a band of height 0.06. Right: minus log10 of the stage length, rising from 2.4 at stage 1 to 4380 at stage 5.](assets/ch09-staircase.png "The smallest staircase, 𝔄₀ = 10⁵, each stage at the longest length its bound allows. Left: parking times from the start of the first manoeuvre, under the band of 0.06 that tail_time_le allows. After t₂ the points no longer move. Right: the stage lengths lose digits as fast as the flat values gain them.")

## A family of stages

::: plain
A stage has one free number, the length of the hump in the stirring. The proof does not guess it. It builds one complete stage for every length between 0.2 and 1.6 and records, for each, whether the new layer's vorticity at the end is positive, zero or negative. That record is a continuous function of the length.
:::

A hump length is a [[BoussinesqBlowup.Tower.ControlMember]] of the scheme [[BoussinesqBlowup.Tower.flatScheme]]: a number $D$ with $0.2\le D\le1.60$. The scheme fixes what a manoeuvre with that $D$ is. The ramp runs until the over-tilt reaches $1$ at the crossing time $s_v$, then the control follows the over-tilt profile of length $D$, and the manoeuvre ends at slow time $s_v+D$.

`BoussinesqBlowup.Tower.lemmaH0` (`BoussinesqBlowup/Original/StageStep/TheoremH/StageFamily.lean`) builds the family. For a tower that satisfies `State` at stage $k$ and the stage hypotheses, it returns a map `run` from hump lengths to towers. Each `run c` is a stage run with hump length $D$ that agrees with the old tower before $t_k$, and any other stage run with the same $D$ has the same stirrer angle. Each run extends a little past its end with all its records intact. And the {{c09.landingfn}}, [[BoussinesqBlowup.Tower.TowerData.landingFn]],

$$
f(D)=\hat w_{k+1}\big(t_{k+1}(D)\big), \tag{9.6}
$$

is continuous on $[0.2,1.60]$. Here $t_{k+1}(D)$ is the end of the run with hump length $D$, and $\hat w_{k+1}$ is [[BoussinesqBlowup.Tower.TowerData.whatD]], the entry of the child's amplitude propagator that carries its vorticity. The vorticity amplitude of layer $k+1$ is a fixed nonzero multiple of $\hat w_{k+1}$, so $f(D)=0$ says exactly that the child is parked when its stage ends.

The landing function is read through the reduced state. Chapter 05 wrote the stage as an equation for four numbers $(C,\Phi,\Theta,V)$. [[BoussinesqBlowup.Tower.TowerData.zOf]] reads them off the tower at slow time $s$, that is at $t=t_{\rm ms}+s/\varpi_k$ with $t_{\rm ms}$ the start of the manoeuvre:

$$
C=\text{child tilt},\qquad
\Phi=\frac{\Omega_k(t)-\Omega_k(t_{\rm ms})}{\sqrt{\kappa A_k(t_{\rm ms})}},\qquad
\Theta=\text{growth}_{k+1}(t),\qquad
V=\psi_0\,\lambda_k\,\hat w_{k+1}(t). \tag{9.7}
$$

The child tilt is [[BoussinesqBlowup.Tower.TowerData.childC]], the $C$ of chapter 08, and $\lambda_k$ is a positive level factor, [[BoussinesqBlowup.Tower.TowerData.levelScale]]. The growth is positive. So the sign of $f(D)$ is the sign of $V/\Theta$ at the end of the over-tilt, which is the landing slope $r(s_v+D)$ of chapter 05. `BoussinesqBlowup.Tower.landing_positive_below_aux_dict` (`BoussinesqBlowup/Original/StageStep/Landing/PreCrossing.lean`) proves this dictionary for every member: the manoeuvre ends at slow time $s_v+D$, the end of the slow clock is $t_{k+1}$, and the $V$ of the reduced state at that moment is $\psi_0\lambda_k\hat w_{k+1}(t_{k+1})$. Figure 9.2 runs the family on the reduced equation, one hump length per frame.

![Top left: the over-tilt rises to 1 at the crossing, then follows a hump that gets longer from frame to frame. Bottom left: the landing slope rises, then falls after the crossing, and each new run ends lower. Right: the end values plotted against the hump length, falling through zero once, at 1.5279, between two certified cut points.](assets/ch09-hump-sweep.gif "One stage of the reduced equation at the box point ψ₀ = 1/800, c₀ = 0, w = 0 with the trivial dressing, run for 52 hump lengths D from 0.20 to 1.60. Every run is the same up to the crossing at slow time 1.907. After it the over-tilt follows a hump of length D and the landing slope r = V/Θ falls from 0.2939, ending lower the longer the hump. The end values form the right panel: positive up to the first zero D_land = 1.5279, which lies between the cut points 1.505974 and 1.553974 where the certificates fix the sign for every dressing in the Big box.")

Continuity is `BoussinesqBlowup.Tower.landing_continuous` (`BoussinesqBlowup/Original/StageStep/TheoremH/StageFamily.lean`). Two members of the family are the same tower until the crossing, `BoussinesqBlowup.Evolution.Tower.members_agree_preCrossing` (`BoussinesqBlowup/Original/Evolution/MemberRuns.lean`), because nothing before the crossing depends on $D$. After it, the stirring rates of two members differ by at most a constant times the difference of their hump lengths, `BoussinesqBlowup.Evolution.Tower.members_close_overTilt` (`BoussinesqBlowup/Original/Evolution/MemberRuns.lean`), since the over-tilt control is Lipschitz in $D$. The tower equation depends Lipschitz continuously on its steering law, so the two towers, their end times and their values of $\hat w_{k+1}$ stay close.

![Left: three nearly identical curves of the landing slope against D, falling from 0.27 through zero near 1.53, with bands for the certified positive and negative ranges. Right: a close-up near the root with lines at 1.5060 and 1.5540 and the three roots between them.](assets/ch09-landing-family.png "Floating point runs of the reduced field, one per hump length D, with the trivial dressing at three box points. Left: the landing slope falls through zero once, inside [1.47, 1.60]. Right: near the root, with the cut points 1.505974 and 1.553974 where the Big box certificates fix the sign.")

The curves hardly depend on $\psi_0$ or on the starting data, and each crosses zero once, near $D=1.53$. A continuous function that is positive at one point and not positive at another has a zero in between. The proof needs that sign change for the tower's own landing function, not for these curves, and the next section supplies it.

## Following one error

::: plain
The tower obeys the equation of chapter 05 only approximately, and every approximation is an error term. Each error is bounded, the bounds are packed into a box, and the certificates of chapter 05 were checked for every equation in that box at once. Following one error term the whole way shows how the pieces fit.
:::

I find it easiest to follow the first dressing term $\varepsilon_1$, whose meaning is the simplest, from the tower to the root. Figure 9.4 draws the chain.

**The error.** The second equation of the reduced system freezes the parent's gradient size at the start of the manoeuvre. The tower does not. Its parent gradient drifts, and the dressing of chapter 05 absorbs the drift in the factor $1+\varepsilon_1$. In the tower this factor is [[BoussinesqBlowup.Tower.TowerData.realEps1]],

$$
\varepsilon_1(s)=\frac{A_k(t)}{A_k(t_{\rm ms})}-1,\qquad t=t_{\rm ms}+\frac{s}{\varpi_k}. \tag{9.8}
$$

**The rate.** [[BoussinesqBlowup.TowerEstimates.TowerData.logAgrad_hasDeriv]] differentiates $\log A_k=\log|\Theta_k|+\log|\xi_k|$. The wave vector obeys $\xi_k'=-(\nabla U)^{\mathsf T}\xi_k$ with $\nabla U$ the velocity gradient of the parent's background at the origin, and $\Theta_k'$ is fed by the background temperature gradient through the parent's vorticity. Near the origin every layer is a plane wave up to an error, so $\nabla U$ is a sum of plane wave gradients plus a remainder. `BoussinesqBlowup.TowerEstimates.TowerData.site_coefficients_perturbed` (`BoussinesqBlowup/Original/TowerEstimates/Reduced.lean`) bounds the remainder by $\sum_{i<k}\varepsilon_i\sigma_i$, where $\varepsilon_i$ is the error size of layer $i$. Every $\sigma_i$ with $i<k$ is at most $\sigma_{k-1}$, and the source writes the resulting bound $\big(\sum_{i<k}\varepsilon_i\big)\sigma_{k-1}$ as $1.84\,\bar\varepsilon_{<k}\sigma_{k-1}$, with [[BoussinesqBlowup.TowerEstimates.epsUpTo]] defined as the sum divided by $1.84$. `BoussinesqBlowup.TowerEstimates.TowerData.logAgrad_rate_bounds` (`BoussinesqBlowup/Original/TowerEstimates/TheoremR/Rates.lean`) then bounds the rate from both sides, and three terms remain:

$$
\big|(\log A_k)'\big|\le\underbrace{\frac{|G_{<k}|\,|\Omega_k|}{A_k}}_{\text{own feed}}
+\underbrace{\sum_{i<k}\Omega_i\sin(\varphi_i-\varphi_k)}_{\text{older layers}}
+\underbrace{1.84\,\bar\varepsilon_{<k}\,\sigma_{k-1}}_{\text{PDE error}}. \tag{9.9}
$$

The first is the parent's own buoyancy feed, relative to its size. The background gradient $G_{<k}$ is smaller than $A_k$ by about the factor $\rho_k$, so this term is tiny. The second is the contribution of the older layers. Their vorticities are positive and each of their waves makes an angle between $0$ and $\pi/2$ with the parent's, so this term only pushes the rate up. The third is the price of the layers being plane waves only approximately.

**The size.** `BoussinesqBlowup.Tower.chain_drive_man_budget_aux_rate1` (`BoussinesqBlowup/Original/StageStep/TheoremH/ManoeuvreBudget.lean`) bounds the three terms in the unit $W=\sigma_k\psi_0(k+1)$, which is the slow rate $\varpi_k$ up to a factor near $1$, and in the unit $W_1=\sigma_{k-1}\psi_0(k)$ of the stage before. The elapsed time times $W$ is at most $3.8$, the length of the manoeuvre in slow time. Multiplying out on the two kinds of stage gives

| term of (9.9) | bound in the source | at $k=1$ | at $k\ge2$ |
|---|---|---|---|
| own feed | $1.36\times10^{-13}\,W$ | $1.4\times10^{-13}\,W$ | $1.4\times10^{-13}\,W$ |
| older layers | $0.82068\,W_1$ | $1.1\times10^{-4}\,W$ | $1.6\times10^{-12}\,W$ |
| PDE error | $3.68\times10^{-10}\,W$ | $3.7\times10^{-10}\,W$ | $3.7\times10^{-10}\,W$ |
| sum times $3.8/W$ | | $4.0\times10^{-4}$ | $1.4\times10^{-9}$ |
| budget $B$ | | $0.0013$ | $0.0007$ |

The ratio $W_1/W$ is where the gap law enters. At $k=1$ it is $\rho_1^{-1/6}\le(2.8\times10^{23})^{-1/6}=1.24\times10^{-4}$, and at $k\ge2$ it is below $2\times10^{-12}$. The budget is the condition `BoussinesqBlowup.Tower.ManoeuvreFan` (`BoussinesqBlowup/Original/StageStep/Landing/Prefix/LeverTilt.lean`), which asks the sum in (9.9) times the elapsed time to stay below $B$. The stage meets it with a factor of three to spare at $k=1$ and with five orders of magnitude after that. Integrating (9.9), $|\log(1+\varepsilon_1)|\le B$, and `BoussinesqBlowup.Tower.reduced_dressed_prefix_aux_eps1` (`BoussinesqBlowup/Original/StageStep/Landing/Prefix/DressingBounds.lean`) concludes

$$
|\varepsilon_1|\le0.0014\quad(k=1),\qquad |\varepsilon_1|\le7.36\times10^{-4}\quad(k\ge2).
$$

**The box.** The other dressing terms go through similar ledgers, `BoussinesqBlowup.Tower.ManoeuvreBudget` (`BoussinesqBlowup/Original/StageStep/Landing/Prefix/LeverTilt.lean`) among them. Theorem H then puts one $C^1$ dressing on the whole line in the realized Big box at $k=1$, [[BoussinesqBlowup.ReducedSystem.Dressing.InRealizedBigBox]], with $|\varepsilon_i|\le0.0015$, $|\Lambda|\le3.2\times10^{-4}$ and $|\eta_{\rm add}|\le10^{-10}$ for every $s$, and in the realized Small box at $k\ge2$, [[BoussinesqBlowup.ReducedSystem.Dressing.InRealizedSmallBox]]. Every bound of the ledgers sits inside its box, $0.0014$ inside $0.0015$ for instance. The proportional term $\Lambda C$ is then folded into the additive one, [[BoussinesqBlowup.ReducedSystem.Dressing.fold]]. Along the trajectory $|C|\le5.44$, and the fold uses a $C^1$ function that agrees with $C$ there and stays within $6$ everywhere, so [[BoussinesqBlowup.fold_mem_box]] gives

$$
|\eta|\le6\times3.2\times10^{-4}+10^{-10}=1.92\times10^{-3}<0.002, \tag{9.10}
$$

and the folded dressing lies in the additive box $(\bar\varepsilon,\bar\eta)=(0.0015,0.002)$, [[BoussinesqBlowup.ReducedSystem.Dressing.InAdditiveBox]]. At $k\ge2$ the same fold lands in $(0.0008,0.0002)$ with room for six more digits.

**The certificates.** A certificate does not know the dressing. It encloses the solutions of the dressed over-tilt equation with the four dressing functions replaced by four interval parameters, one for $\eta$ and three for the $\varepsilon_i$. [[BoussinesqBlowup.Num.otOmOK]] checks that the certificate's parameter intervals contain $[-\bar\eta,\bar\eta]$ and $[-\bar\varepsilon,\bar\varepsilon]^3$. It is one clause of [[BoussinesqBlowup.Num.ODChunk.ok]], the check that each chunk of a certificate passes. For the Big box the intervals are [[BoussinesqBlowup.Num.Cert.HB01234.dOmBig]], checked against $(\bar\varepsilon,\bar\eta)=(0.0015,0.002)$, and [[BoussinesqBlowup.Num.Cert.SubBox0.okB_all]] collects the chunk checks of the first cell, each proved by `decide +kernel`. So every dressing in the box, and in particular the tower's, is covered by the same enclosures. In the original library the Big box is covered by the families `HB01234` and `HB567`, split into cells of $\psi_0c_0$, and the Small box has its own. The default library keeps the first cell, where every stage lives, with `HB01234` for the Big box and, for the Small box, the intervals [[BoussinesqBlowup.Num.Cert.SubBox0.dOmSmall]] and chunk checks such as [[BoussinesqBlowup.Num.Cert.SubBox0.okS_all]]. In `HB01234` the hump lengths are cut into chunks. The chunks from $0.27$ to $1.5059742$ prove that the landing slope is positive. The chunks from there to $1.5539742$ prove that the landed state has $3.90\le C\le4.10$ and $2.13\le\Phi\le2.41$, whatever $D$ in that range turns out to be the root, which [[BoussinesqBlowup.Num.ODChunk.landOK]] checks. A chunk at $1.5539742$ proves that the slope is negative. The short lengths $0<D\le0.27$ need no enclosure: a Prüfer angle argument, [[BoussinesqBlowup.Num.slope_pos_smallD_dressed]], shows the slope is positive there for every dressing in the box. How the enclosures themselves are built and checked is the subject of [Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel).

**The window.** [[BoussinesqBlowup.Num.flatWindowsDressedBig_of_certs]] assembles the chunks into [[BoussinesqBlowup.FlatWindowsDressedBig]]. Its sign clause says that for every box point and every dressing in the box the landing slope is positive for $0<D\le$ `rbZlo` and negative at `rbZhi`. The cut points are dyadic rationals, chosen by cell in the original proof. On the first cell, the only one the tower reads and the only one of the default library, [[BoussinesqBlowup.rbZlo]] is $6468109919/2^{32}=1.505974$ and [[BoussinesqBlowup.rbZhi]] is $6674268347/2^{32}=1.553974$, and the Small box uses [[BoussinesqBlowup.rsZlo]] and [[BoussinesqBlowup.rsZhi]], $1.519974$ and $1.535974$. `BoussinesqBlowup.Num.landingWindowsODE_of_certs` (`BoussinesqBlowup/Original/Num/Final.lean`) turns the checked certificates into `BoussinesqBlowup.LandingWindowsODE`, and `BoussinesqBlowup.landingWindowsW_of_ODE` (both in `BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`) converts it into [[BoussinesqBlowup.LandingWindowsW]], the hypothesis `hW` of Theorem H.

**The root.** `BoussinesqBlowup.Tower.hii_of_W` (`BoussinesqBlowup/Original/StageStep/Landing/PreCrossing.lean`) closes the chain. Every member of the family is dressed, so its reduced state is a trajectory of the dressed equation with a dressing in the box and some box point $(\psi_0,c_0,\Theta_0,w)$. The tilt is at most $1/800$ and $c_0\le1$, so $\psi_0c_0\le1/800$ and the first cell applies. At $k=1$ it takes $D_1=1.553974$ and $D_2=1.505974$, reads the signs of the landing slope from the window, and translates them through the dictionary of the last section into $f(D_1)\le0\le f(D_2)$. At $k\ge2$ the same argument uses $1.535974$ and $1.519974$. Both points lie in $[1.47,1.60]$.

![A flow chart in two columns, stage 1 and later stages: the rate budget, the bound on epsilon one, the realized box, the fold, the certificate families, the slope signs at the cut points, and a final box with the first zero in 1.47 to 1.60.](assets/ch09-budget.png "The drift ε₁ of the parent's gradient, followed from the partial differential equation to the landing root: a budget on its log rate, the realized box, the fold, the certificates, and the slope signs at the two cut points that give D_land.")

## Theorem H

::: plain
Theorem H is one stage of the staircase in full. It takes a tower whose layers up to the parent are built and parked, runs the family of stages, and returns the first hump length at which the new layer parks. With that length the tower satisfies everything the next stage needs, with every index moved up by one.
:::

`BoussinesqBlowup.Tower.theoremH` (`BoussinesqBlowup/Original/StageStep/TheoremH/Statement.lean`) states the step. Its hypotheses are the tower at stage $k$, the analytic rows of chapters 07 and 13, the value $\beta_{\rm next}$ of the new layer with its escalation condition, and the windows. Cut to the parts this chapter uses, it reads:

```lean
-- from BoussinesqBlowup.Original.StageStep.TheoremH.Statement
theorem theoremH {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    ...
    (T : TowerData κ Pr) (k : ℕ) (hk : 1 ≤ k) (hS : T.State Cg k) (hbase : T.BaseOK)
    ...
    (βnext : ℝ) (hβ : βnext = (T.P k).β ∨ βnext = (T.P k).β / 2) (hβfloor : (2 : ℝ) ^ (-((k : ℝ) - 1)) / 80 ≤ βnext)
    (hEsc : SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho k βnext)
    ...
    (habs : T.Abs10Sched Cε (k + 1)) (hW : LandingWindowsW) :
    ∃ run : ControlMember flatScheme → TowerData κ Pr,
      (∀ c, T.IsStageRun flatScheme (run c) k c βnext) ∧ (∀ c, (run c).BaseOK) ∧ RunDressed T k run ∧
      ...
      (∀ c, ∀ s ∈ Icc 0 ((run c).slow k ((run c).t (k + 1))),
        |(run c).realEps1 k s| ≤ 0.0015 ∧ |(run c).realEps2 k s| ≤ 0.0015 ∧ |(run c).realEps3 k s| ≤ 0.0015 ∧
        |(run c).realLam k s| ≤ 3.2e-4 ∧ |(run c).realEta k s| ≤ 1e-10) ∧
      ...
      ContinuousOn (TowerData.landingFn flatScheme k run) (Icc flatScheme.u0 flatScheme.Dhi) ∧
      ∃ cstar : ControlMember flatScheme, cstar.D ∈ Icc (1.47 : ℝ) 1.60 ∧
        TowerData.landingFn flatScheme k run cstar.D = 0 ∧
        (∀ D, flatScheme.u0 ≤ D → D < cstar.D → 0 < TowerData.landingFn flatScheme k run D) ∧
        NStar βnext ≤ (run cstar).N (k + 1) ∧
        ((run cstar).P (k + 1)).Λ = Real.log ((run cstar).growth (k + 1) ((run cstar).t (k + 1))) ∧
        0 < (run cstar).growth (k + 1) ((run cstar).t (k + 1)) ∧
        0.634 * T.rho k ^ (1 / 2 : ℝ) ≤ ((run cstar).P (k + 1)).Λ ∧
        (run cstar).t (k + 1) - T.t k ≤ T.varsigma k ∧
        ...
        (run cstar).State Cg (k + 1) ∧
        ...
        SolutionConstruction.Escalation.Esc NStar κ (run cstar).frakA (run cstar).rho (k + 1) βnext ∧
        (run cstar).clock k ((run cstar).t (k + 1)) ∈ Icc (2.12 : ℝ) 2.42 ∧
        ...
        (run cstar).slow k ((run cstar).t (k + 1)) ≤ 3.8 := by
```

The proof runs in the order of the last three sections. `lemmaH0` builds the family and proves the landing function continuous. A bootstrap shows that every member keeps its records to the end of its stage. The records give the dressing estimates of the last section and so `RunDressed`, and `hii_of_W` turns the windows into a sign change. `BoussinesqBlowup.Tower.landing_positive_below` (`BoussinesqBlowup/Original/StageStep/TheoremH/Statement/Landing.lean`) adds that $f(D)>0$ for every $D$ in $[0.2,1.47)$, since all of those lie below `rbZlo`. Finally `BoussinesqBlowup.Tower.theoremH_select` (`BoussinesqBlowup/Original/StageStep/TheoremH/Statement/Landing.lean`) takes the first zero. The set $Z=\{D\in[0.2,1.60]:f(D)\le0\}$ is closed because $f$ is continuous, and it contains $D_1$, so it has a least element,

$$
D_{\rm land}=\inf Z\in[1.47,1.60],\qquad f(D_{\rm land})=0,\qquad f>0\ \text{on}\ [0.2,D_{\rm land}). \tag{9.11}
$$

At $D_{\rm land}$ the function is $\le0$ because $Z$ is closed, and it is $\ge0$ because it is a limit of positive values from the left. Taking the infimum makes the choice definite, and the positivity below it is part of the conclusion. On the curves of Figures 9.2 and 9.3 the root sits near $1.528$ at $\psi_0=1/800$.

With the landed member `run cstar` the conclusion collects what the next stage needs. The parent's clock ends in $[2.12,2.42]$, which is the next entry of the field `S2_land`, the stage lasts at most $\varsigma_k$, and the manoeuvre at most $3.8$ in slow time. The tower satisfies `State` at $k+1$. Two clauses carry the growth. The child's growth factor is positive at its parking time, and its logarithm $\Lambda_{k+1}$ satisfies

$$
\Lambda_{k+1}\ge0.634\,\rho_k^{1/2}.
$$

This bound comes from the free part of the stage, `BoussinesqBlowup.Tower.window_gain_lower` (`BoussinesqBlowup/Original/StageStep/Window.lean`). Before the manoeuvre starts, the shear of the older layers sweeps a normalised tilt of the child from $-1$ to $1$ at a rate between $2.0987\,\sigma_{k-1}$ and $2.6664\,\sigma_{k-1}$, and during the sweep the child grows at a rate of order $\sigma_k$. The log growth is therefore of order $\sigma_k/\sigma_{k-1}=\rho_k^{1/2}$. The growth only increases during the manoeuvre, so `BoussinesqBlowup.Tower.window_gain_lower_parked` (`BoussinesqBlowup/Original/StageStep/Window.lean`) keeps the bound through to the parking time.

The growth then fixes the child's frequency. A layer's frequency and amplitudes are functions of its $\beta$ and its $\Lambda$, [[BoussinesqBlowup.Layer.LayerParams]]. The frequency is $N=\exp(\Lambda/(m_0+\beta))$, [[BoussinesqBlowup.Layer.LayerParams.N]], and the seed amplitude is $N^{-1-m_0}$, so a growth of $e^\Lambda=N^{m_0+\beta}$ carries the seed exactly to the parked amplitude $N^{\beta-1}$. Every estimate of chapter 07 needs the frequency above a threshold $N^\star(\beta)$, [[BoussinesqBlowup.Tower.NStar]]. Because $m_0+\beta\le1/(8\beta)$, [[BoussinesqBlowup.Tower.child_gauge_scalars_aux_logN]] gives the first link of the chain

$$
\log N_{k+1}=\frac{\Lambda_{k+1}}{m_0+\beta}\ge8\beta\Lambda_{k+1}\ge8\times0.634\,\beta\rho_k^{1/2}\ge5.07\,\beta\rho_k^{1/2}\ge\log N^\star(\beta), \tag{9.12}
$$

with $\beta=\beta_{\rm next}$. The last step is the second field of the escalation condition `hEsc`. So $N^\star(\beta_{\rm next})\le N_{k+1}$, and the child is a layer to which chapter 07 applies.

## The bootstrap

::: plain
The estimates that put the dressing in its box assume that the stage is going well, and the stage going well depends on the dressing being in its box. The proof breaks the circle in the usual way: it assumes weak bounds on a first stretch of time, proves strong ones there, and pushes the stretch forward until it covers the stage.
:::

The {{c09.bootstrap}} works with two lists of facts about a run at a time $s$. [[BoussinesqBlowup.Tower.StageCarried]] is the weak list: the stage conditions, a speed limit $|\psi'|\le1$ on the stirrer, the two families of layer bounds, the amplitudes and the lengths. `BoussinesqBlowup.Tower.StageRecords` (`BoussinesqBlowup/Original/TowerData/RunClass/Basic.lean`) is the strong list: the stage conditions, the drive, the partial differential equation rows, the sizes and the jets. Assumptions such as $|C|\le7$ in the rate lemma above are carried the same way on a stretch of the manoeuvre. The windows then improve them, for instance to $|C|\le6.4$.

The step is `BoussinesqBlowup.Tower.theoremH_chain_at` (`BoussinesqBlowup/Original/StageStep/TheoremH/Bootstrap.lean`). If the carried facts hold on $[t_k,t_s)$, then the records and the carried facts hold at $t_s$, and the carried facts hold on $[t_s,t_s+\epsilon)$ for some $\epsilon>0$. The first half is `BoussinesqBlowup.Tower.chain_closed` (`BoussinesqBlowup/Original/StageStep/TheoremH/ChainStep/ClosedHalf.lean`). The stage conditions are closed under limits, and every record at $t_s$ follows from carried facts before it. The second half is `BoussinesqBlowup.Tower.chain_open` (`BoussinesqBlowup/Original/StageStep/TheoremH/ChainStep.lean`), which extends the run a little and uses that the records at $t_s$ are strictly better than the carried facts. The step is kept short enough that the slow time used stays below $3.8$.

[[BoussinesqBlowup.Tower.theoremH_bootstrap_aux_induction]] turns the step into a statement on the whole stage with [[BoussinesqBlowup.Kit.continuity_induction]], the induction principle on an interval of the reals of [The analysis underneath](#/chapter/the-analysis-underneath). A property that holds at the left end, holds at $t$ whenever it holds before $t$, and extends a little past every point where it holds, holds on the whole interval. The interval here ends at the member's own landing time, so the argument runs once for every hump length.

The open half gets its estimates from a package. `BoussinesqBlowup.Tower.rinputs_of_records` (`BoussinesqBlowup/Original/StageStep/TheoremH/LeverBudget.lean`) turns the records on $[t_k,t_s]$ into `BoussinesqBlowup.TowerEstimates.TowerData.RInputs` (`BoussinesqBlowup/Original/TowerEstimates/TheoremR/Rates.lean`), the inputs of the step the development calls Theorem R: the partial run, the state, the partial differential equation rows, the jet bounds and the stage conditions. It reads its bounds from lemmas about this package, `BoussinesqBlowup.TowerEstimates.TowerData.RInputs.feed`, `BoussinesqBlowup.TowerEstimates.TowerData.RInputs.torque` (both in `BoussinesqBlowup/Original/TowerEstimates/TheoremR/OrrStrain/TorqueFeed.lean`) and `BoussinesqBlowup.TowerEstimates.TowerData.RInputs.angles` (`BoussinesqBlowup/Original/TowerEstimates/TheoremR/Angles.lean`) among them. At the parking time Theorem H uses `BoussinesqBlowup.TowerEstimates.TowerData.RInputs.closed` (`BoussinesqBlowup/Original/TowerEstimates/TheoremR/Angles.lean`), which extends the stage conditions from $[t_k,t)$ to the closed interval by a limit. The rows themselves are discharged by `BoussinesqBlowup.TowerEstimates.pde_rows_discharge` (`BoussinesqBlowup/Original/TowerEstimates/PDE.lean`), which carries no numerical budget of its own.

## Escalation

::: plain
Each layer has a parameter β that controls how many derivatives its estimates can afford. Smaller β is better but needs a higher frequency. At each stage the construction checks whether the next layer can afford half of the current β, and halves it when it can.
:::

Theorem H lets the new layer keep the parent's $\beta$ or halve it, the hypothesis `hβ`, and never go below the floor $2^{-(k-1)}/80$, the hypothesis `hβfloor`. Which one is used is decided by {{c09.escalation}}, [[BoussinesqBlowup.SolutionConstruction.Escalation.HalvingRule]]: the first two layers use $\beta=1/80$, and from then on $\beta$ is halved whenever the escalation condition [[BoussinesqBlowup.SolutionConstruction.Escalation.Esc]] holds for the halved value. Its two fields are

$$
(5n+1)\log\mathfrak A_n+4|\log\kappa|+104\le q_\beta\,\rho_n^{1/2},\qquad \log N^\star(\beta)\le5.07\,\beta\,\rho_n^{1/2}, \tag{9.13}
$$

with $m_0=\lfloor1/(8\beta)\rfloor-10$, [[BoussinesqBlowup.SolutionConstruction.Escalation.m0]], and $q_\beta=\beta/(m_0+\beta)$, [[BoussinesqBlowup.SolutionConstruction.Escalation.qβ]]. The second field is the last link of (9.12). The first pays for the gap law of the next stage. [[BoussinesqBlowup.SolutionConstruction.Escalation.esc_gap]] takes `Esc` at stage $n$, together with the record of the stage's growth, [[BoussinesqBlowup.SolutionConstruction.Escalation.MoveOut]], and returns

$$
67+\big(2.5+3.17(n-1)\big)\log\mathfrak A_n+1.5|\log\kappa|\le\log\rho_{n+1},
$$

which is (9.2) with room for $\kappa$. The record `MoveOut` says that the next ratio is at least a constant times $N_{n+1}^{\beta}\,\kappa/(\psi_0(n+1)\,\mathfrak A_n)$, that $\beta\log N_{n+1}=q_\beta\Lambda_{n+1}$, and that $\Lambda_{n+1}\ge0.634\,\rho_n^{1/2}$. So $\log\rho_{n+1}$ is at least $0.634\,q_\beta\rho_n^{1/2}$ minus logarithms of the staircase so far, and the first field of (9.13) is sized so that the result is at least the bound of (9.2). The factor $3.17$ of the gap law is $0.634\times5$, the bound on $\Lambda$ times the coefficient of $n\log\mathfrak A_n$ in the first field, and the constant $67$ is $0.634\times104=65.9$ plus $\log(3.2/(0.45\times2.19))\ge1.07$. Each stage's growth pays for the next instance of the gap law.

Along the fastest schedule, which halves at every stage from the third on and meets the floor with equality, the first field holds by a wide margin. With $|\log\kappa|=30$, the largest value the tower allows, and the smallest staircase:

| $k$ | $\beta_{k+1}$ | $m_0$ | $\log_{10}$ left side | $\log_{10}$ right side |
|---|---|---|---|---|
| 1 | $1/80$ | 0 | 2.79 | 11.72 |
| 2 | $1/160$ | 10 | 3.54 | 46.9 |
| 3 | $1/320$ | 30 | 4.52 | 375.3 |
| 4 | $1/640$ | 70 | 5.63 | 3,931.7 |

The second field cannot be evaluated, because $N^\star$ is chosen by `Classical.choose` from the thresholds of chapter 07. [[BoussinesqBlowup.SolutionConstruction.Escalation.esc_available]] shows that `Esc` for the current $\beta$ passes from one stage to the next, so keeping $\beta$ is always affordable. [[BoussinesqBlowup.SolutionConstruction.Escalation.beta_tendsto_zero]] proves that the halvings happen infinitely often, so $\beta\to0$ and $m_0\to\infty$. Why that matters, and why the gap law is what forces it, is the story of [A force that stays smooth](#/chapter/a-force-that-stays-smooth).

![Left: beta against the stage number, with the floor, the fastest schedule and a slower hand picked one, and m0 equal to 10, 30, 70 and 150 at the first halvings. Right: log10 of the two sides of the first escalation field, the right side rising from 12 to almost a million, the left side below 10.](assets/ch09-escalation.png "Escalation. Left: the floor 2^(1−k)/80 of Theorem H, the fastest schedule that meets it, and a hand picked slower schedule for illustration, since the true schedule depends on thresholds that are never computed. Right: both sides of the first field of Esc along the fastest schedule on the smallest staircase, with |log κ| = 30.")

## The base stage and the glue

::: plain
The first layer is built on the base flow by a separate argument, because there is no parked layer below it yet. After that Theorem H is applied again and again. Each application gives a longer finished tower that agrees with the previous one on every earlier stage, and the infinite tower is the limit of these prefixes.
:::

The base stage builds layer 1 on the base flow. `BoussinesqBlowup.Tower.base_exists` (`BoussinesqBlowup/Original/Tower/BaseRun/Exists.lean`) takes the undressed windows `BoussinesqBlowup.FlatWindowsUndressed` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`) as a hypothesis and the potential theory on the plane from [[BoussinesqBlowup.Lit.potential_theory_R2]]. It produces a tower with its base conditions, `State` at stage 1, layer 1 landed, $N_1\ge139\sqrt{\kappa A_0}$, $\rho_1\ge2.8\times10^{23}$, the escalation condition at stage 1 for $\beta=1/80$, and the duration bound `dur1`. The parent of the base stage is the base flow itself, which is exact, so its reduced equation is the one of chapter 05 with the trivial dressing, and the undressed windows suffice. The family and its selection are `BoussinesqBlowup.Tower.base_family` (`BoussinesqBlowup/Original/Tower/BaseRun/Family.lean`) and `BoussinesqBlowup.Tower.base_select` (`BoussinesqBlowup/Original/Tower/BaseRun/Exists.lean`).

`BoussinesqBlowup.Tower.tower_prefixes` (`BoussinesqBlowup/Original/Tower/TheoremK/Prefixes.lean`) applies Theorem H once per stage. It returns a sequence of towers, where the $n$-th {{c09.prefix}} has layers $1$ to $n$ parked and agrees with the $(n+1)$-th up to time $t_n$, [[BoussinesqBlowup.Tower.TowerData.AgreesUpTo]]. The step `BoussinesqBlowup.Tower.tower_prefixes_aux_step` (`BoussinesqBlowup/Original/Tower/TheoremK/Prefixes.lean`) chooses $\beta_{\rm next}$ by the halving rule and hands the landed member of Theorem H on as the next prefix.

The {{c09.glue}} is a limit that does nothing, because nothing changes once it is fixed. The theorem states that a sequence of prefixes, each agreeing with the next and each with its base conditions, has a single tower that agrees with all of them:

```lean
-- from BoussinesqBlowup.Original.Tower.TheoremK.Prefixes
theorem tower_glue {κ : ℝ} {Pr : Profiles} (seq : ℕ → TowerData κ Pr)
    (hagree : ∀ n, 1 ≤ n → (seq n).AgreesUpTo (seq (n + 1)) n)
    (hmono : ∀ n, 1 ≤ n → (seq (n + 1)).t n < (seq (n + 1)).t (n + 1))
    (hB : ∀ n, 1 ≤ n → (seq n).BaseOK) :
    ∃ T : TowerData κ Pr, T.BaseOK ∧ ∀ n, 1 ≤ n → (seq n).AgreesUpTo T n
```

Every field of the glued tower is the eventual value of the sequence, [[BoussinesqBlowup.Tower.tower_glue_aux_ev]]. The parking time $t_m$ is the value that every prefix from the $m$-th on agrees on, and the same goes for each layer and each time before the corresponding stage ends. `BoussinesqBlowup.Tower.towerExists` (`BoussinesqBlowup/Original/Tower/TheoremK.lean`) runs the three steps in a row, prefixes, glue and `BoussinesqBlowup.Tower.towerSpec_of_glue` (`BoussinesqBlowup/Original/Tower/TheoremK.lean`), and concludes with a tower satisfying [[BoussinesqBlowup.Tower.TowerSpec]]: every stage landed, every record in force, $\beta$ following the halving rule, [[BoussinesqBlowup.Tower.TowerSpec.halving]]. From this specification `Tstar_le` gives a finite $T^\ast$ with $t_k\to T^\ast$, and the gap law gives flat values that grow without bound as $t\to T^\ast$. [Reading off the blowup](#/chapter/reading-off-the-blowup) turns that into the blowup statement.

::: details The Lean declarations
Also used in this chapter: [[BoussinesqBlowup.Tower.Schedule.GapLaw]], [[BoussinesqBlowup.SolutionConstruction.Tstar_le_varsigma_aux]], [[BoussinesqBlowup.Tower.ControlScheme]], [[BoussinesqBlowup.Tower.StageCond]], [[BoussinesqBlowup.Tower.TowerData.ofSlow]], `BoussinesqBlowup.Tower.RunDressed` (`BoussinesqBlowup/Original/TowerData/RunClass/Basic.lean`), [[BoussinesqBlowup.Evolution.Tower.crossed_unique]], [[BoussinesqBlowup.Tower.TowerData.epsJ]], [[BoussinesqBlowup.Tower.TowerData.Abs10Sched]], `BoussinesqBlowup.Num.Cert.HB567.dOmBig` (`BoussinesqBlowup/Original/Num/Cert/HB567/DB3_Params.lean`), [[BoussinesqBlowup.FlatWindowsDressedSmall]], [[BoussinesqBlowup.ReducedSystem.FlatLandingSlope]], `BoussinesqBlowup.Tower.theoremH_bootstrap` (`BoussinesqBlowup/Original/StageStep/TheoremH/Bootstrap.lean`), `BoussinesqBlowup.Tower.runDressed_of_bootstrap` (`BoussinesqBlowup/Original/StageStep/TheoremH/Statement/Landing.lean`), `BoussinesqBlowup.Tower.IsPartialRun` (`BoussinesqBlowup/Original/TowerData/RunClass/Basic.lean`), [[BoussinesqBlowup.Tower.TowerData.BaseOK]].
:::
