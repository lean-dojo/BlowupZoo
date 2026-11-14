---
number: 4
slug: the-boussinesq-proof-in-one-pass
title: The Boussinesq proof in one pass
summary: The whole Boussinesq construction, one idea per section. A stage plants a fine layer on a flat background, tilts it, lets it grow, over-tilts it and parks it, and the parked layer is the next background. The gap law makes the heights climb so fast that the stages fit before a finite time and the residual force stays smooth. The blowup is read off near the origin, uniqueness is an energy estimate, and one scaling moves the result from κ = 10⁵ to every κ. The chapter follows the order of the original Lean proof, which the package keeps as the library BoussinesqBlowupOriginal, and says how the default library now proves the same theorem from the explicit-datum theorem by the same scaling. It sketches the Euler and explicit-datum variants and ends with the notation the later chapters share.
phases: [one-pass]
---

::: plain
The solution is built one stage at a time. In each stage a much finer stripe of temperature is planted at the origin, turned by a slow stirring motion and left to feed on the stripes already there until its gradient dwarfs theirs. Then it is locked in place and becomes the ground for the next stripe. The stages shorten so fast that infinitely many fit before a finite time, at which the gradient is infinite.
:::

[How buoyancy grows a gradient](#/chapter/how-buoyancy-grows-a-gradient) described the mechanism at one point: a plane wave near the origin, a background gradient that feeds it, a tilted parent whose clock law turns tilt into shear, and a stirrer that sets the tilt. The construction of Alpöge and Buckmaster [@fluid_lean] repeats it infinitely often.

This chapter and the seven after it follow that construction, the planar tower, as the original Lean proof of `boussinesq_smooth_force_blowup` carries it out. The package keeps that proof as the library `BoussinesqBlowupOriginal`, in `BoussinesqBlowup/Original/`, where the theorem is `BoussinesqBlowup.Original.boussinesq_smooth_force_blowup` (`BoussinesqBlowup/Original/Solution.lean`). It is not a default target, and `lake build BoussinesqBlowupOriginal` checks it. The default library proves the theorem by another route: the affine-core theorem of [An exactly affine core](#/chapter/an-exactly-affine-core) gives a solution at $\kappa=1$, and the rescaling of the buoyancy constant carries it to every $\kappa>0$, as [From one buoyancy constant to all](#/chapter/the-boussinesq-proof-in-one-pass/from-one-buoyancy-constant-to-all) explains. A declaration named below with a file under `BoussinesqBlowup/Original/` exists only in the original library. A linked declaration is in the default library, which keeps the planar objects and estimates that the affine-core proof and the forced Euler proof use, among them the stage machinery that the ring tower shares with the plane.

## One stage

::: plain
A stage starts with a stripe that has just been locked in place, the parent, and a far finer stripe planted on top of it, the child. The child first grows while the parent is held still. Then the stirrer tilts the parent, the child turns until its stripes lie flat, the manoeuvre carries it slightly past flat so that its spin runs down to zero, and the child is locked in place in turn.
:::

A {{c04.stage}} is a time interval $[t_k,t_{k+1}]$. At its start, layer $k$ has just been parked: its stripes are horizontal and the torque on it is zero. Seen on the tiny scale of the next layer, the parked layers look near the origin like a temperature that changes linearly with height. That is the {{c04.flat-background}} of the stage. Its gradient at the origin is dominated by layer $k$, whose own gradient there has size $A_k$, and it points down, warm below.

Layer $k+1$ is the {{c04.layer}} of the stage, born at $t_k$ as a plane wave of frequency $N$ in an envelope of small radius $\ell$ around the origin, with the tiny seed amplitude $N^{-1-m_0}$. [A layer on a background](#/chapter/a-layer-on-a-background) builds it. At leading order it follows the amplitude equations of the previous chapter, which [One stage as an ordinary differential equation](#/chapter/one-stage-as-an-ordinary-differential-equation) scales into a system for four numbers: $C$, how far the parent's shear has turned the child, its rate $\Phi$, the parent's scaled vorticity, and the child's amplitudes $\Theta$ of temperature and $V$ of scaled vorticity.

The stage has four phases, the laws `lawW`, `lawO`, `lawV` and `lawH` of the single equation for the whole tower in [The tower as one system](#/chapter/the-tower-as-one-system).

1. **Wait.** Until the manoeuvre starts, the parent is held still and the child grows on the flat background. The wait lasts at most $1.09/\sigma_{k-1}$, where $\sigma_m=\sqrt{\kappa A_m}$. By its end the logarithm of the child's growth factor is at least $0.634\sqrt{\rho_k}$, with $\rho_k=A_k/A_{k-1}$. A rate of order $\sigma_k$ for a time of order $1/\sigma_{k-1}$ gives of order $\sigma_k/\sigma_{k-1}=\sqrt{\rho_k}$ e-folds.
2. **Ramp and coast.** The manoeuvre runs in slow time $s$, at the rate $\varpi=\psi_0\sigma_k$. Over the first unit of slow time the stirrer turns the parent smoothly to the small angle $\psi_0$ and holds it there. The tilted parent's vorticity grows by the clock law, its shear turns the child's wave vector, and $C$ climbs toward $1$. The crossing, at slow time $s_v$, is the instant the child's stripes are horizontal and the torque on it is zero.
3. **Over-tilt.** At the crossing the child's vorticity is still positive and still feeding its temperature. For a stretch $D$ of slow time a prescribed hump keeps the child's stripes slightly past horizontal, the torque reverses and the vorticity falls. The landing root $D_{\rm land}$ is the hump length at which the vorticity reaches zero just as the stripes are horizontal again, at the landing time $t_{k+1}$.
4. **Hold.** From the landing on, a hold control keeps the torque on the child at zero, so its vorticity stays zero and its temperature amplitude stays put. The child is parked with gradient $A_{k+1}=\rho_{k+1}A_k$ at the origin, and it is the parent of stage $k+1$.

![Three panels against slow time s from 0 to 4: digits gained by the child's gradient at the origin, about 45 by s = 1 and then nearly flat, the stirrer angle over ψ₀, a smooth step up to 1 that falls to about 0.25 by the landing near s = 3.4, and a strip naming the phases.](assets/ch04-one-stage.png "One manoeuvre of the reduced system at ψ₀ = 0.005, c₀ = 1/2, w = 1, in slow time from the start of the manoeuvre. The crossing is at s_v = 1.906 and the landing at s = 3.435, after the hump D_land = 1.529. The child's gradient at the origin gains 45 digits in the ramp and 47.2 by the landing. The wait is not drawn.")

The stirrer angle falls during the over-tilt because the parent's shear keeps turning the child after the crossing, and the stirrer backs off to keep the child's stripes only a little past horizontal. The over-tilt ratio $C\tan(\psi)/\psi_0$ is $1$ exactly when they are horizontal. A horizontal stripe feels no torque, and its gradient points straight down, which is what the next child feeds on.

::: details Where in Lean
The reduced field is `BoussinesqBlowup.rsField` (`BoussinesqBlowup/Original/Reduced.lean`), with [[BoussinesqBlowup.torque]], [[BoussinesqBlowup.overTilt]] and the ramp [[BoussinesqBlowup.flatStep]]. The hump is built into [[BoussinesqBlowup.ReducedSystem.flatBeta]] and the hold is [[BoussinesqBlowup.holdControl]]. `BoussinesqBlowup.Evolution.Tower.lawU` (`BoussinesqBlowup/Original/Evolution/StageLaws/StageLaw/Phases.lean`) glues the four phases into one law, and the tower data mark the start of the manoeuvre, [[BoussinesqBlowup.Tower.TowerData.manStart]], and the slow clock, [[BoussinesqBlowup.Tower.TowerData.slow]]. The gain bound is reached at the start of the manoeuvre, and `BoussinesqBlowup.Tower.window_gain_lower_parked` (`BoussinesqBlowup/Original/StageStep/Window.lean`) carries it to the landing because the growth factor does not decrease in between.
:::

## The ladder of scales

::: plain
Each layer is described by a few sizes: its frequency, the radius of the disc it lives in, and the amplitudes it is planted and parked at. All are powers of the frequency N, which is tied to the growth of the stage. The tilt is a separate small number set by the earlier heights.
:::

The parameters of a layer form the record [[BoussinesqBlowup.Layer.LayerParams]]. It holds an exponent $\beta\in(0,1/80]$, the log-gain $\Lambda$ of the stage, a steering constant and the scaled height of the background, and every other size is computed from these:

$$
m_0=\Big\lfloor\frac1{8\beta}\Big\rfloor-10,\qquad M=\Big\lceil\frac1{\beta^2}\Big\rceil,\qquad N=e^{\Lambda/(m_0+\beta)},\qquad \ell=N^{-2\beta},
$$

$$
\theta_{\rm seed}=N^{-1-m_0},\qquad \theta_{\rm park}=N^{-1+\beta},\qquad \varepsilon=N^{-3\beta/2}(\log N)^C .
$$

Here $m_0$ counts the derivatives in which the force of the layer will be small, $M$ is the degree of the polynomial phase and the number of correction pieces, $\ell$ is the envelope radius and $\varepsilon$ the size of everything the layer does not track exactly. The amplitudes have ratio $\theta_{\rm park}/\theta_{\rm seed}=N^{m_0+\beta}=e^\Lambda$, so the frequency is chosen so that the growth of the stage carries the seed to the parked amplitude. Times the wave number $N|\xi_N|$, the child's gradient at the origin goes from $N^{-m_0}|\xi_N|$ to $N^{\beta}|\xi_N|$.

Stages are counted from $0$, so stage $k$ grows layer $k+1$. Its tilt is $\psi_0=s\,\mathfrak A^{-1/3}$, where $\mathfrak A=\kappa A$ is the scaled height of the parent at the start of the manoeuvre and $s$ is the steering constant. Stages $0$ and $1$ use $s=0.45/\sqrt2$. From stage $2$ on $s=55.2\,\mathfrak A_k^{1/3}\rho_k^{-1/2}$, so the tilt is about $55.2/\sqrt{\rho_k}$: the larger the last step of the staircase, the gentler the next tilt.

![Two panels. On the left, a vertical axis of exponents of N with rungs for the gradients, the error scale, the envelope radius and the amplitudes of one layer. On the right, bars for stages 0 to 3 on a symmetric logarithmic axis, log10 of the background height, 0, 23, 124 and 882, and of the tilt, minus 2.2, minus 10.0, minus 48.4 and minus 377.6.](assets/ch04-scale-ladder.png "Left: the sizes of one layer as exponents of N at β = 1/80, where m₀ = 0. The growth e^Λ = N^(m₀+β) carries the seed amplitude to the parked amplitude. Right: log₁₀ of the height A = 𝔄/κ at κ = 10⁵ and of the tilt ψ₀ for the first four stages of the smallest staircase the gap law allows.")

Even the smallest staircase the gap law allows has heights $1$, $10^{23}$, $10^{124}$ and $10^{882}$, and the tilt of stage $3$ is below $10^{-377}$ radians. No simulation could follow the second stage, and none is needed: the construction uses only the reduced system of one stage, with parameters in a fixed box, and estimates uniform in $N$.

## The staircase and the gap law

::: plain
The heights of the parked layers form a staircase, and each step must be enormously taller than the last. The gap law says how much taller: each ratio must beat a power of the current height, and the power grows with the stage. Heights that climb this fast make the stages so short that their total length is finite.
:::

The staircase of the construction has the times $t_k$ and the heights $A_k$, the gradient of layer $k$ at the origin at the moment $t_k$ it parks. The ratios are $\rho_k=A_k/A_{k-1}$, and the scaled heights are $\mathfrak A_k=\kappa A_k$. The {{c04.gap-law}} is a condition on these two sequences, and [[BoussinesqBlowup.Tower.Schedule.GapLaw]] records it in the form the source uses.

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

The first scaled height is at least $10^5$, every ratio is at least $10^{10}$, and the first ratio is at least $2.8\cdot10^{23}$ when $\mathfrak A_0=10^5$. The last field is the gap itself,

$$
\rho_{n+1}\ \ge\ e^{67}\,\mathfrak A_n^{\,2.5+3.17(n-1)}\qquad(n\ge1).
$$

So $\log\rho_{n+1}$ is at least $67$ plus a multiple of $\log\mathfrak A_n$ that grows linearly with $n$, and the logarithms of the heights grow faster than any geometric sequence. The readouts use this in the form of [[BoussinesqBlowup.SolutionConstruction.StaircaseFacts]]: for every $q$, eventually $A_{n+1}\ge q^nA_n$.

A stage keeps the gap law because of how much it gains. The next ratio is at least a constant times $N^\beta/(\psi_0A_k)$, and $\beta\log N=q_\beta\Lambda$ with $q_\beta=\beta/(m_0+\beta)$, so with $\Lambda\ge0.634\sqrt{\rho_k}$ the logarithm of the next ratio is at least about $0.634\,q_\beta\sqrt{\rho_k}$. The escalation condition asks that $q_\beta\sqrt{\rho_k}$ beat the logarithmic terms the gap needs and that the frequency clear every threshold of the construction, and [[BoussinesqBlowup.SolutionConstruction.Escalation.esc_gap]] turns it into the gap for $\rho_{k+1}$. The exponent $\beta$ follows a halving rule.

```lean
-- from BoussinesqBlowup.TowerData.Escalation
structure Esc (NStar : ℝ → ℝ) (κ : ℝ) (frakA rho : ℕ → ℝ) (n : ℕ) (β : ℝ) : Prop where
  a : (5 * (n : ℝ) + 1) * Real.log (frakA n) + 4 * |Real.log κ| + 104 ≤ qβ β * rho n ^ (1 / 2 : ℝ)
  b : Real.log (NStar β) ≤ 5.07 * β * rho n ^ (1 / 2 : ℝ)
...
def HalvingRule (NStar : ℝ → ℝ) (κ : ℝ) (frakA rho β : ℕ → ℝ) : Prop :=
  β 1 = 1 / 80 ∧ β 2 = 1 / 80 ∧
  ∀ n, 1 ≤ n → (Esc NStar κ frakA rho (n + 1) (β (n + 1) / 2) → β (n + 2) = β (n + 1) / 2) ∧
    (¬ Esc NStar κ frakA rho (n + 1) (β (n + 1) / 2) → β (n + 2) = β (n + 1))
```

The first two layers use $\beta=1/80$. After that $\beta$ is halved whenever the escalation condition still holds for the halved value, and kept otherwise. Halving costs growth, but $\sqrt{\rho_k}$ eventually beats every logarithmic term for any fixed $\beta$, so the halving never stops: [[BoussinesqBlowup.SolutionConstruction.Escalation.beta_tendsto_zero]] proves $\beta\to0$. Then $m_0\to\infty$, which is why the force will be smooth.

The length of stage $k$ is at most

$$
t_{k+1}-t_k\ \le\ \frac{1.09}{\sqrt{\mathfrak A_{k-1}}}+\frac{3.8}{s\,\mathfrak A_k^{1/6}},
$$

the wait plus at most $3.8$ units of slow time for the manoeuvre, since $s\,\mathfrak A_k^{1/6}$ is the rate $\varpi=\psi_0\sqrt{\mathfrak A_k}$ with the scheduled tilt. This bound is [[BoussinesqBlowup.Tower.TowerData.varsigma]]. From stage $2$ on the schedule gives $s\,\mathfrak A_k^{1/6}=55.2\sqrt{\mathfrak A_k/\rho_k}=55.2\sqrt{\mathfrak A_{k-1}}$, and the whole bound is below $1.2/\sqrt{\mathfrak A_{k-1}}$. [[BoussinesqBlowup.Tower.Schedule.tail_time_le]] sums any sequence of that size.

```lean
-- from BoussinesqBlowup.TowerData.Schedule
theorem tail_time_le (frakA rho : ℕ → ℝ) (h : GapLaw frakA rho) (d : ℕ → ℝ)
    (hd0 : ∀ n, 0 ≤ d n) (hd : ∀ n, 2 ≤ n → d n ≤ 1.2 * frakA (n - 1) ^ (-(1 / 2 : ℝ))) :
    Summable (fun j ↦ d (j + 2)) ∧ ∑' j, d (j + 2) ≤ 0.06 := by
```

So stages $2,3,\dots$ add up to at most $0.06$, and the {{c04.tstar}} $T^*=\sup_kt_k$ is finite. Along the smallest staircase the first term of that sum is already below $10^{-14}$. [Climbing the staircase](#/chapter/climbing-the-staircase) proves the schedule and the gap law.

![An animation in two panels. On the left, the digits of the height on a logarithmic axis against time, a step function with a wall of steps at the right edge; with each zoom a new, higher step slides in from the right until it fills the window. On the right, the whole staircase against the number of zeros in the time left before T*, with a blue line marking the window as it moves right.](assets/ch04-toward-tstar.gif "The smallest staircase the gap law allows at κ = 10⁵, with every stage as long as the bounds of the tower allow, in time from the start of the first manoeuvre, so that T* = 1.757. Each zoom keeps the last stretch of time before T*, down to the last 10⁻⁴³⁸⁰, and brings the start of one more stage in from the right edge. Left: the digits of the height A_k in force; right: the whole staircase, with the window in blue. However far the zoom goes, the later stages are piled up at the right edge.")

[Figure 4.3](#/chapter/the-boussinesq-proof-in-one-pass/figure-ch04-toward-tstar) zooms in on $T^*$ along the smallest staircase. Each zoom uncovers one more stage, whose height is a power of the last and whose length is about one over the square root of the scaled height before it.

## Theorem H and the landing root

::: plain
The tower is proved one stage at a time. Given a tower in good shape up to some stage, the stage theorem builds a whole family of continuations, one for each hump length, and picks the first one that lands. The tower theorem applies it again and again and glues the results into one infinite tower.
:::

The stage theorem is `BoussinesqBlowup.Tower.theoremH` (`BoussinesqBlowup/Original/StageStep/TheoremH/Statement.lean`). Its hypotheses say that the tower `T` is in its good state at stage $k$, that the next exponent is $\beta_k$ or $\beta_k/2$ and not below $2^{-(k-1)}/80$, and that the escalation condition and the landing windows hold. A few lines of the long conclusion carry the story.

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
        (run cstar).clock k ((run cstar).t (k + 1)) ∈ Icc (2.12 : ℝ) 2.42 ∧
...
        (run cstar).slow k ((run cstar).t (k + 1)) ≤ 3.8 := by
```

The object `run` is a family of towers, one for each member `c` of the control scheme [[BoussinesqBlowup.Tower.flatScheme]], that is, for each hump length $D$ between $0.2$ and $1.6$. Each agrees with `T` before stage $k$ and runs stage $k$ with hump length $D$. The landing function [[BoussinesqBlowup.Tower.TowerData.landingFn]] sends $D$ to the child's scaled vorticity at the end of the hump. It is continuous, positive for short humps and negative for long ones, so it has a first zero `cstar`, in $[1.47,1.60]$. That zero is $D_{\rm land}$, and `run cstar` is the continuation. Its frequency clears the threshold $N^*(\beta)$, its log-gain is at least $0.634\sqrt{\rho_k}$, the stage obeys the length bound, and the manoeuvre ends by slow time $3.8$. The parent's clock, its vorticity amplitude over its growth rate, ends between $2.12$ and $2.42$.

The elided hypotheses are thresholds, constants of the layer estimates, a vorticity bound, Taylor rows of the background and facts from potential theory. The elided conclusions bound the dressing, the small coefficients through which the older layers perturb the reduced system of the new stage. For stage $1$ they lie in the box $|\varepsilon_i|\le0.0015$, $|\lambda|\le3.2\cdot10^{-4}$, $|\eta|\le10^{-10}$, and from stage $2$ on in a smaller one with $|\varepsilon_i|\le0.0008$ and $|\lambda|\le4\cdot10^{-12}$. The dressed windows of [One stage as an ordinary differential equation](#/chapter/one-stage-as-an-ordinary-differential-equation) hold for every dressing in those boxes, so one set of numerical facts covers every stage.

Inside one stage the analysis is a bootstrap. `BoussinesqBlowup.TowerEstimates.TowerData.RInputs` (`BoussinesqBlowup/Original/TowerEstimates/TheoremR/Rates.lean`) collects what is known on $[t_k,t)$: the layer estimates, the jets at the origin close to their model values, the errors within budget and the stage conditions before $t$. From these inputs `BoussinesqBlowup.TowerEstimates.TowerData.RInputs.closed` (`BoussinesqBlowup/Original/TowerEstimates/TheoremR/Angles.lean`) shows that the stage conditions hold at $t$ as well. Companion lemmas bound the rest, among them `BoussinesqBlowup.TowerEstimates.TowerData.RInputs.torque` (`BoussinesqBlowup/Original/TowerEstimates/TheoremR/OrrStrain/TorqueFeed.lean`) for the clocks of the older layers and `BoussinesqBlowup.TowerEstimates.TowerData.RInputs.angles` (`BoussinesqBlowup/Original/TowerEstimates/TheoremR/Angles.lean`) for the angles between consecutive layers. Theorem H builds the inputs and calls these lemmas.

The tower theorem `BoussinesqBlowup.Tower.towerExists` (`BoussinesqBlowup/Original/Tower/TheoremK.lean`) starts from stage $0$, built by `BoussinesqBlowup.Tower.base_exists` (`BoussinesqBlowup/Original/Tower/BaseRun/Exists.lean`), and applies a step built from Theorem H over and over. Each step agrees with the previous tower up to the stage just finished, and the final tower takes, for each stage, the value the sequence eventually settles on. It meets [[BoussinesqBlowup.Tower.TowerSpec]].

```lean
-- from BoussinesqBlowup.Tower.TheoremK.Prefixes
structure TowerSpec {κ : ℝ} {Pr : Profiles} (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) : Prop where
  klog : 0 < κ ∧ |Real.log κ| ≤ 30
  base : T.BaseOK
  state : ∀ k, 1 ≤ k → T.State Cg k
  run : ∀ k, 1 ≤ k → ∃ h : flatScheme.u0 ≤ T.Dsel k ∧ T.Dsel k ≤ flatScheme.Dhi,
    T.IsStageRun flatScheme T k ⟨T.Dsel k, h.1, h.2⟩ (T.P (k + 1)).β
  parks : ∀ k, 1 ≤ k → T.whatD (k + 1) (T.t (k + 1)) = 0 ∧ T.Dsel k ∈ Icc (1.47 : ℝ) 1.60
  params : ∀ k, 1 ≤ k →
    (T.P (k + 1)).Λ = Real.log (T.growth (k + 1) (T.t (k + 1))) ∧
    (T.P (k + 1)).aPrev = T.frakAman k ∧
    (T.P (k + 1)).steer = T.steerSched (k + 1)
  gain : ∀ k, 1 ≤ k → 0.634 * T.rho k ^ (1 / 2 : ℝ) ≤ (T.P (k + 1)).Λ ∧ 0 < T.growth (k + 1) (T.t (k + 1))
  length : ∀ k, 1 ≤ k → T.t (k + 1) - T.t k ≤ T.varsigma k
...
  thresholds : ∀ m, 1 ≤ m → NStar (T.P m).β ≤ T.N m
  esc : ∀ k, 1 ≤ k → SolutionConstruction.Escalation.Esc NStar κ T.frakA T.rho k (T.P (k + 1)).β
  halving : SolutionConstruction.Escalation.HalvingRule NStar κ T.frakA T.rho (fun n ↦ (T.P n).β)
...
```

The fields tell the stage story for every $k\ge1$: a hump length `Dsel k` in the landing band, zero vorticity at each landing, parameters tied to the growth, the gain and length bounds, the thresholds and the halving rule. [Climbing the staircase](#/chapter/climbing-the-staircase) proves Theorem H and the tower theorem.

## The residual force

::: plain
The designed temperature and velocity are the sums of all the layers, plus the stirring flow. They do not solve the unforced equations, and the force is whatever is left over when they are put into the equations. The work is to show that this leftover is smooth, with every derivative bounded, right up to the blowup time.
:::

The designed fields are sums over the tower, each layer counted from its birth.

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

The temperature is the sum of the layers. The vorticity and the velocity add the stirrer, `omSt` and `uSt`. The heat source $f_\theta=\partial_t\theta+u\cdot\nabla\theta$ and the vorticity source $F_\omega=\partial_t\omega+u\cdot\nabla\omega-\kappa\,\partial_0\theta$ are what the vorticity form of the equations leaves over, the {{c04.residual-force}}. `BoussinesqBlowup.SolutionConstruction.exists_velocity_force` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual.lean`) proves that it is a smooth force in the sense of the theorem.

```lean
-- from BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.DesignedResidual
theorem exists_velocity_force (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
...
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∃ fu : ℝ → R2 → R2, ∃ Rball : ℝ,
      (∀ t ∈ Ico 0 T.Tstar, ∀ x, curl2 (fu t) x = Designed.fOmega T t x) ∧
      (∀ t ∈ Ico 0 T.Tstar, ∀ x, fu t (-x) = -fu t x) ∧
      (∀ t ∈ Ico 0 T.Tstar, ∀ x : R2, Rball < ‖x‖ → fu t x = 0 ∧ Designed.fTheta T t x = 0) ∧
      SmoothForce T.Tstar (fun z : ℝ × R2 ↦ Designed.fTheta T z.1 z.2) ∧
      (∀ i : Fin 2, SmoothForce T.Tstar (fun z : ℝ × R2 ↦ fu z.1 z.2 i)) := by
```

The theorem produces a force $f_u$ on the velocity whose curl is $F_\omega$, which is odd, which vanishes with $f_\theta$ outside a fixed ball, and whose components, like $f_\theta$, are smooth forces up to $T^*$. A layer of exponent $\beta$ solves the equations up to an error that is small in $m_0$ derivatives. Since $\beta\to0$, for any fixed $j$ all but finitely many layers have errors small in $C^j$, and the gap law makes the frequencies grow so fast that these errors sum in every $C^j$, uniformly up to $T^*$. The stirring flow is $\psi'$ times the perpendicular gradient of a fixed profile $H$, so derivatives of the steering angle $\psi$ enter the force too. The velocity force comes from its curl through the Newtonian potential and a Bogovskii correction on an annulus. [A force that stays smooth](#/chapter/a-force-that-stays-smooth) carries this out, and [The analysis underneath](#/chapter/the-analysis-underneath) supplies the potential theory.

With this force in hand, `BoussinesqBlowup.designed_pair_solves` (`BoussinesqBlowup/Original/SolutionConstruction/DesignedSolution.lean`) finds a pressure for which the designed fields are a classical solution of the forced system on $[0,T^*)$, in the parity class of the theorem, in the Lipschitz class on every $[0,T']$ with $T'<T^*$, and with compactly supported initial data.

## Reading off the blowup

::: plain
Three facts show that the solution breaks down. At every time some point carries a temperature gradient at least half the current height of the staircase, and the heights go to infinity. The temperature itself stays bounded, and the vorticity takes arbitrarily large values near the end.
:::

Each {{c04.readout}} is a statement about the designed fields at a few chosen points. The gradient readout `BoussinesqBlowup.SolutionConstruction.readout_grad` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) is the heart of the theorem.

```lean
-- from BoussinesqBlowup.Original.SolutionConstruction.Readout.Gradient
theorem readout_grad (NStar Cg : ℝ → ℝ) (Kexp : ℕ)
...
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (h : StaircaseFacts T) :
    (∀ τ ∈ Ico 0 T.Tstar, ∃ x,
      gradSize (Designed.theta T τ) x ≥ (staircaseOf T h).A ((staircaseOf T h).stage τ) / 2) ∧
    Tendsto (fun τ ↦ (staircaseOf T h).A ((staircaseOf T h).stage τ)) (𝓝[<] T.Tstar) atTop := by
```

At a time $\tau$ in stage $k$ some point has $|\nabla\theta(\tau)|\ge A_k/2$. The proof compares the origin with $x_h=\pi\xi/|\xi|^2$, half a wavelength of the growing layer away along its wave vector. There the growing layer's gradient is reversed, while the parked layers, with far longer wavelengths, barely change. If $a$ is the parked gradient and $b$ the growing one, the two points carry $a+b$ and roughly $a-b$, and one of these is at least as long as $a$, which has size about $A_k$. The second conjunct says the heights tend to infinity as $\tau\to T^*$.

`BoussinesqBlowup.SolutionConstruction.theta_bounded` (`BoussinesqBlowup/Original/SolutionConstruction/ForceSum.lean`) bounds $|\theta|$ on all of $[0,T^*)\times\mathbb R^2$. The parked amplitude of a layer is $N^{-1+\beta}$, and these sum. The gradient blows up only because the frequencies grow faster than the amplitudes shrink.

`BoussinesqBlowup.SolutionConstruction.readout_vorticity` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`) proves that for every $M$ there are times arbitrarily close to $T^*$ at which $|\omega|\ge M$ somewhere. The point is the origin and the times are the landing times. At $t_k$ with $k\ge2$ the vorticity there is the stirrer's $\psi'\Delta H(0)$ plus the layers'. Layer $k$ has just landed and contributes nothing. Its parent, layer $k-1$, ends the stage with its clock at least $2.12$, so its vorticity amplitude is at least $2.1\,\sigma_{k-1}$, the older layers add a tiny fraction of that, and $|\psi'|\le1$. `BoussinesqBlowup.SolutionConstruction.node_vorticity_lower` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`) keeps what it needs, $|\omega(t_k,0)|\ge\sigma_{k-1}-|\Delta H(0)|$, and $\sigma_k\to\infty$. [Reading off the blowup](#/chapter/reading-off-the-blowup) proves the three readouts.

## Uniqueness

::: plain
The solution is the only one of its kind. Any other solution in the Lipschitz class, with the same forces and the same starting state, agrees with it for as long as both exist. The proof measures the difference of the two solutions by its energy, and the pressure never enters.
:::

[[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz]] takes two pairs in the Lipschitz class on $[0,T']$ with the same forces, the velocity force continuous on $[0,T']\times\mathbb R^2$, and the same data at time $0$, and concludes that they agree on $[0,T']$. The differences satisfy transport equations with coefficients bounded by the Lipschitz constants, the buoyancy couples them by a term of size $\kappa\|\delta\theta\|\|\delta u\|$, and so the sum of the squared $L^2$ norms grows at most exponentially from zero.

The momentum equation of the Lipschitz class is only asked in weak form, against divergence-free test fields, and against those the pressure integrates to zero, so the proof never needs a pressure. It does need a way from the weak form to an energy identity. Since $\delta u$ is only Lipschitz, the proof takes the time derivative of the energy in a weak sense and projects onto divergence-free fields, where the potential theory of the plane enters, and a Grönwall inequality closes the argument. [Uniqueness without the pressure](#/chapter/uniqueness-without-the-pressure) gives the details.

## From one buoyancy constant to all

::: plain
The tower is built for one buoyancy constant, 10⁵. Multiplying the temperature and its heat source by a fixed factor gives a solution, with the same flow, for any other buoyancy constant. The final theorem is that one scaling. The default library applies the same scaling to the solution of the explicit-datum theorem, which is built at the buoyancy constant 1.
:::

The tower theorem accepts any buoyancy constant $\kappa\le10^5$ with $|\log\kappa|\le30$, and the Lean proof builds everything at $\kappa=10^5$, where `BoussinesqBlowup.gradientBlowupAt_of_windows` (`BoussinesqBlowup/Original/Outline.lean`) proves the statement body. [[BoussinesqBlowup.boussinesq_rescale]] moves the body from $\kappa'=10^5$ to any $\kappa>0$ by multiplying $\theta$, $f_\theta$ and the heights of the staircase by $c=\kappa'/\kappa$ and leaving the velocity, the pressure, the velocity force and the times alone. Since $\kappa\,c\,\theta'=\kappa'\theta'$, the momentum equation does not change, and the temperature equation is linear in $(\theta,f_\theta)$. `BoussinesqBlowup.gradientBlowup_of_windows` (`BoussinesqBlowup/Original/Outline.lean`) does this in three lines, quoted in [How buoyancy grows a gradient](#/chapter/how-buoyancy-grows-a-gradient).

The default library uses the lemma once, from $\kappa'=1$. [[BoussinesqBlowup.gradientBlowupAt_one_of_affineCore]] takes the affine-core theorem [[AffineCore.StaircaseBlowupStatement.proof]] at the amplitude $A_0=1$ and the cutoff of an admissible design. That theorem is stated with the definitions of the planar statement and the same staircase record, and it has six clauses more: two on the datum, a common ball outside of which the temperature, the vorticity and the forces vanish, the Biot-Savart law, the pressure at the origin and a gradient bound for all times near $T$. Dropping them leaves the statement body at $\kappa=1$, and [[BoussinesqBlowup.gradientBlowup_of_affineCore]] rescales it to every $\kappa>0$. The affine-core theorem covers every amplitude $A_0\ge1$ and every radial cutoff. One instance is enough here, because the statement asks for one solution for each $\kappa$. No interval certificate enters this proof.

## The order in Lean

::: plain
The original Lean proof runs through the steps above inside one theorem stated for κ = 10⁵. Four hypotheses stand for inputs proved elsewhere, two analytic results and two families of numerical facts about the manoeuvre. Wrappers discharge them, and the last one receives the numerical facts as three lists of certificates checked by the kernel.
:::

The statement of the main assembly of the original proof is short.

```lean
-- from BoussinesqBlowup.Original.Outline
theorem gradientBlowupAt_of_windows (hB : BogovskiiAnnulusR2) (hP : PotentialTheoryR2) (hW : LandingWindowsW) (hU : FlatWindowsUndressed) :
    GradientBlowupAt 1e5 := by
```

Here `hB` is a Bogovskii operator on an annulus, which inverts the divergence with compact support, and `hP` is a package of potential theory in the plane. `hW` holds the landing windows for the dressed reduced system, used by stages $1,2,\dots$, and `hU` those for the undressed system, used by stage $0$, whose parent, layer $0$, is a single sine layer with nothing under it. The body of `gradientBlowupAt_of_windows` then does the following.

1. It checks $0<10^5$ and $|\log10^5|\le30$, the range the tower theorem accepts.
2. It obtains the envelope bump and the steering profile $H$ from [[BoussinesqBlowup.Layer.profiles_exist]].
3. It builds stage $0$ with `BoussinesqBlowup.Tower.base_exists` (`BoussinesqBlowup/Original/Tower/BaseRun/Exists.lean`) at $\kappa=10^5$, using `hU`.
4. It discharges the analytic rows of the layer estimates with `BoussinesqBlowup.TowerEstimates.pde_rows_discharge` (`BoussinesqBlowup/Original/TowerEstimates/PDE.lean`), and the time rows of the stirred background.
5. It takes the threshold $N^*(\beta)$ as the maximum of eleven thresholds.
6. It builds the tower with `BoussinesqBlowup.Tower.towerExists` (`BoussinesqBlowup/Original/Tower/TheoremK.lean`), using `hW`.
7. It gets the velocity force from `BoussinesqBlowup.SolutionConstruction.exists_velocity_force` (`BoussinesqBlowup/Original/SolutionConstruction/TimeRegularity/DesignedResidual.lean`) and the pressure and solution clauses from `BoussinesqBlowup.designed_pair_solves` (`BoussinesqBlowup/Original/SolutionConstruction/DesignedSolution.lean`).
8. It derives the staircase with `BoussinesqBlowup.SolutionConstruction.staircase_facts` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`) and runs the readouts `BoussinesqBlowup.SolutionConstruction.readout_grad` (`BoussinesqBlowup/Original/SolutionConstruction/Readout/Gradient.lean`), `BoussinesqBlowup.SolutionConstruction.theta_bounded` (`BoussinesqBlowup/Original/SolutionConstruction/ForceSum.lean`) and `BoussinesqBlowup.SolutionConstruction.readout_vorticity` (`BoussinesqBlowup/Original/SolutionConstruction/Readout.lean`).
9. It proves that the velocity force is continuous on each $[0,T']\times\mathbb R^2$ and closes with [[BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz]].

![A flow chart of eight boxes in two rows: certified windows, one layer and the first stage, the tower and the gap law, the smooth force, then the designed pair, the readouts, uniqueness and the rescaling to every κ, each box with its chapters and its declaration.](assets/ch04-proof-map.png "The original Boussinesq proof in the order of its Lean assembly. gradientBlowupAt_of_windows proves the body at κ = 10⁵, gradientBlowup_of_windows rescales it, and the library of chapter 13 supplies hB and hP.")

Three wrappers remove the hypotheses. `BoussinesqBlowup.theorem01'` (`BoussinesqBlowup/Original/Outline.lean`) supplies the two results from the literature, and `BoussinesqBlowup.theorem01''` (`BoussinesqBlowup/Original/Outline.lean`) derives both families of windows from one stronger family, `BoussinesqBlowup.LandingWindowsODE` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`).

```lean
-- from BoussinesqBlowup.Original.Outline
theorem theorem01' (hW : LandingWindowsW) (hU : FlatWindowsUndressed) : GradientBlowup := by
  exact gradientBlowup_of_windows Lit.bogovskii_annulus_R2 Lit.potential_theory_R2 hW hU

theorem theorem01'' (hW : LandingWindowsODE) : GradientBlowup := by
  exact theorem01' (landingWindowsW_of_ODE hW) (flatWindowsUndressed_of_ODE hW.undressed)
```

The library of [The analysis underneath](#/chapter/the-analysis-underneath) proves the literature results. `BoussinesqBlowup.Num.gradientBlowup_of_certs` (`BoussinesqBlowup/Original/Outline.lean`) takes a table and two lists of certificates, checks them against the windows with `BoussinesqBlowup.Num.landingWindowsODE_of_certs` (`BoussinesqBlowup/Original/Num/Final.lean`), and hands the result to `theorem01''`. The last step fills in the lists.

```lean
-- from BoussinesqBlowup.Original.Num.Cert.Final01
theorem gradientBlowup : GradientBlowup :=
  gradientBlowup_of_certs hTab hTab_sound subBoxes subBoxes_ok subBoxes_cover
    dSubBoxes dSubBoxes_ok dSubBoxes_cover
```

This is `BoussinesqBlowup.Num.Cert.gradientBlowup` of the original library, the planar theorem with nothing assumed. The three lists are the whole numerical input. The default library has a theorem of the same name, [[BoussinesqBlowup.Num.Cert.gradientBlowup]]. It is [[BoussinesqBlowup.gradientBlowup_of_affineCore]] under the name that the solution module reads, and it uses none of the lists.

- `hTab` is a table of $128$ cells, each holding three polynomials with integer coefficients and three error bounds on $[k/128,(k+1)/128]$, and `hTab_sound` proves that they approximate the smooth ramp and its first two derivatives within those bounds.
- `subBoxes` is one certificate for the undressed windows, which are stated at $c_0=0$, the starting point of stage $0$: it covers the piece of the box of starting points that contains $c_0=0$, and `subBoxes_ok` checks it against the table.
- `dSubBoxes` is eight certificates for the dressed windows, one for each piece of the box of starting points, checked the same way.

The two `cover` facts say that the undressed piece contains $c_0=0$ and that the dressed pieces fill the box, and the kernel decides them by evaluation. [Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel) explains the certificates, and [What is proved](#/chapter/what-is-proved) shows how `GradientBlowup` becomes the challenge statement.

## The Euler theorem

::: plain
The Euler theorem is the same construction in a different setting. In a flow symmetric about an axis and swirling around it, the swirl plays the temperature and a tower of rings replaces the tower of plane layers. Read as a flow in three dimensions, the ring solution has a diverging integral of its largest vorticity.
:::

For axisymmetric flow with swirl, the swirl $\Gamma=r u_\theta$ is carried in the meridional half-plane as temperature is, and the meridional vorticity picks up a buoyancy-like term from $\partial_z(\Gamma^2)$. Near a ring of radius $r_0$ the equations become the planar Boussinesq system plus curvature corrections. [Swirl plays temperature](#/chapter/swirl-plays-temperature) makes this precise, [The ring tower](#/chapter/the-ring-tower) rebuilds the tower with the corrections, and [Into three dimensions](#/chapter/into-three-dimensions) lifts it to $\mathbb R^3$.

The Lean chain mirrors the planar one, with the dressed family only. [[EulerBlowup.Num.Cert.landingWindowsW_cert]] proves the dressed windows from the dressed certificates. [[EulerBlowup.Num.Cert.theorem01prime]] passes them to [[EulerBlowup.Ring3D.theorem01prime]], which gets a ring design from [[EulerBlowup.Ring.SolutionConstruction.ringDesignExists]] and hands it to [[EulerBlowup.Ring3D.theorem01prime_of_design']]. That proof in `EulerBlowup/Outline.lean` assembles the velocity, force, pressure, readouts and uniqueness, using the proved potential-theory and Bogovskii results.

A ring design, [[EulerBlowup.Ring3D.RingDesignExists]], is a design output for every radius $r_0\ge4$ and every operator $K$ with the properties [[EulerBlowup.Ring3D.KaxiFacts]]: linear, smooth on the half-plane, bounded in every $C^j$, and giving the meridional velocity through a stream function. [[EulerBlowup.Ring.SolutionConstruction.ringDesignExists]] takes the mean swirl $10^5r_0^3/2$, which makes the effective buoyancy constant $10^5$, builds the first ring stage with [[EulerBlowup.Ring.Tower.base_exists_ring]] and the tower with [[EulerBlowup.Ring.Tower.towerExists_ring]], and packages it with [[EulerBlowup.Ring.SolutionConstruction.ringDesignOutput_of_tower]]. For $r_0\ge4$, `theorem01prime_of_design'` lifts the poloidal part with [[EulerBlowup.Ring3D.polPair_exists]], proves the solution with [[EulerBlowup.Ring3D.designed_classical3]] and the force with [[EulerBlowup.Ring3D.designed_force3]], reads off the gradient, the vorticity and the diverging vorticity integral with [[EulerBlowup.Ring3D.readout_grad3]], [[EulerBlowup.Ring3D.readout_vort3]] and [[EulerBlowup.Ring3D.readout_bkm3]], and proves boundedness, the Lipschitz class and uniqueness with [[EulerBlowup.Ring3D.designed_bounded3]], [[EulerBlowup.Ring3D.designed_lipschitz3]] and [[EulerBlowup.Ring3D.uniqueness_lipschitz3]]. For $r_0<4$, [[EulerBlowup.Ring3D.statementAt_rescale]] scales from $r_0=4$.

## The theorem from an explicit datum

::: plain
The third theorem starts from a fluid at rest with one explicit temperature profile, almost exactly linear near the origin. The proof keeps a small ball on which the background stays exactly linear for all time. Every constant is a letter with an allowed range, and explicit values are chosen once at the end.
:::

The datum of [[forced_boussinesq_affine_core_blowup]] is $\theta_0=-(A_0/N_0)\sin(N_0x_1)\chi_0$ with zero velocity. Near the origin $\sin(N_0x_1)\approx N_0x_1$, so the datum starts with a nearly linear temperature of gradient $-A_0e_1$. The construction keeps a core ball on which the background is exactly affine at all times, a temperature $\langle G,x\rangle$ and a velocity $Dx$. A plane wave on an affine background keeps its shape, and its wave vector and amplitudes obey ordinary differential equations with no error terms, the affine laws, here with buoyancy constant $1$:

$$
\xi'=-D^{\mathsf T}\xi,\qquad \Theta'=-\frac{\Omega\,\langle\xi^\perp,G\rangle}{|\xi|^2},\qquad \Omega'=\xi_0\,\Theta .
$$

[An exactly affine core](#/chapter/an-exactly-affine-core) builds the stages on that core, and [Letters instead of numbers](#/chapter/letters-instead-of-numbers) explains the constants.

The Lean proof is laid out as leaves, each a proposition stated once and proved by a theorem with the suffix `.proof`. [[AffineCore.External.Theorem1.proof]] calls [[AffineCore.StaircaseBlowupStatement.proof]], forgets the staircase record, and matches the challenge's copies of the definitions with the library's, by definitional equality for the kernel, the potential and the datum and by short equivalences for the solution classes. [[AffineCore.Assembly.StaircaseBlowupOfXClassStatement.proof]] reduces the theorem to a stronger statement [[AffineCore.Assembly.XClassBlowupStatement]], which is assembled from the twenty leaves of [[AffineCore.Assembly.XClassBlowupOfPartsStatement]]. Among them are Lemma S [[AffineCore.LemmaS.LemS]], Theorem A [[AffineCore.TheoremA.ThmAClosed]], the cascade lemma [[AffineCore.Cascade.CascadeLemmaClosed]], the thresholds [[AffineCore.Interface.ThresholdExists]] and uniqueness [[AffineCore.Assembly.XClassUniquenessStatement]], which compares the designed solution with any competitor in a class of its own, the X class. The AffineCore tree imports the Boussinesq library.

## Notation

::: plain
The later chapters share one set of symbols. The first table gives each symbol, its meaning and its name in the source. The second says which part of the source each chapter reads.
:::

Coordinates are numbered from $0$: $x=(x_0,x_1)$ with $x_1$ vertical, so $\partial_0$ is the horizontal derivative. Stage $k$ is $[t_k,t_{k+1}]$, with layer $k$ the parent and layer $k+1$ the child. Indices on $A$, $\mathfrak A$, $\rho$ and $\sigma$ count layers.

### Symbols

The letter $D$ has two meanings in the source: the velocity gradient of a linear background flow and the length of the over-tilt hump. The book writes the hump length that lands as $D_{\rm land}$ and keeps $D$ for the matrix.

| Symbol | Meaning | In the source |
|---|---|---|
| $\kappa$ | buoyancy constant, $10^5$ inside the construction | `κ` |
| $\theta$, $u$, $p$ | temperature, velocity, pressure | `Designed.theta`, `Designed.vel` |
| $\omega$ | vorticity $\partial_0u_1-\partial_1u_0$ | `curl2`, `Designed.omega` |
| $f_\theta$, $f_u$, $F_\omega$ | heat source, force on the velocity, curl of that force | `fTheta`, `fu`, `fOmega` |
| $G$ | temperature gradient of the background at the origin | `Background.G`, `Glt` |
| $D$ | velocity gradient of the background, a trace-free matrix | `Background.D`, `Dlt`, `classMGradient` |
| $\xi$ | wave vector of a layer, $N\xi_N$ | `xi`, `xiN` |
| $\Theta$, $\Omega$ | temperature and vorticity amplitudes of a layer | `Theta`, `Omega` |
| $A_k$ | height of step $k$, the gradient of layer $k$ at $t_k$ | `Aflat` |
| $\mathfrak A_k$ | scaled height $\kappa A_k$ | `frakA` |
| $\rho_k$ | ratio $A_k/A_{k-1}$ | `rho` |
| $\sigma_k$ | growth rate $\sqrt{\kappa A_k}$ on the background of layer $k$ | `sigmaFlat`, `sigmaS2` |
| $\beta$ | exponent of a layer, at most $1/80$, halved as the tower climbs | `LayerParams.β` |
| $\Lambda$ | log-gain of a stage, $\log$ of the growth factor | `LayerParams.Λ` |
| $N$ | frequency, $e^{\Lambda/(m_0+\beta)}$ | `LayerParams.N` |
| $M$ | phase degree and number of corrections, $\lceil1/\beta^2\rceil$ | `LayerParams.M` |
| $m_0$ | derivatives with a small force, $\lfloor1/(8\beta)\rfloor-10$ | `LayerParams.m0` |
| $\ell$ | envelope radius $N^{-2\beta}$ | `LayerParams.ell` |
| $\varepsilon$ | error scale $N^{-3\beta/2}(\log N)^C$ | `TowerData.epsJ` |
| $\psi$, $\psi_0$ | stirrer angle and the tilt of a stage | `ψ` in `TowerData`, `psi0` |
| $s$, $\varpi$ | slow time and its rate $\psi_0\sigma$ | `slow`, `varpiS` |
| $C$, $\Phi$ | scaled turn of the child, and its rate, the parent's scaled vorticity | `C`, `Φ` in `Reduced` |
| $V$ | scaled vorticity amplitude of the child | `V` in `Reduced` |
| $r$ | the ratio $V/\Theta$ | `V / Θ` in the windows |
| $s_v$ | crossing time in slow time | `sv` |
| $\sigma$ (no index) | rate of the over-tilt at the crossing, in chapter 05 | `coastSigma` |
| $D_{\rm land}$ | landing root, the hump length at which the child lands | `D`, `cstar.D`, `Dsel` |
| $T^*$ | blowup time $\sup_kt_k$ | `Tstar` |

[One stage as an ordinary differential equation](#/chapter/one-stage-as-an-ordinary-differential-equation) also writes $\beta$ for the over-tilt ratio, after the source's `flatBeta`, unrelated to the exponent of a layer.

### Source trees and chapters

The source is split into trees, and the ring version of the Euler proof, in `Ring`, reuses the planar names `ReducedSystem`, `Layer`, `Tower`, `Evolution` and `SolutionConstruction`. The library of the original planar proof has the same trees under `BoussinesqBlowup/Original/`. It holds the modules of that proof which the default proof changed or deleted and the modules that import them, and it imports the rest from `BoussinesqBlowup/`, where the default library keeps the part of each tree that the affine-core proof or the forced Euler proof uses.

| Tree | Contents | Chapters |
|---|---|---|
| `CurlInversion` | curl inversion with a cutoff | [A force that stays smooth](#/chapter/a-force-that-stays-smooth), [The analysis underneath](#/chapter/the-analysis-underneath) |
| `Frame` | the quarter turn and the linear velocity field of a constant gradient | [How buoyancy grows a gradient](#/chapter/how-buoyancy-grows-a-gradient) |
| `Reduced`, `ReducedSystem` | the reduced system, dressed and undressed, and the Prüfer clock | [One stage as an ordinary differential equation](#/chapter/one-stage-as-an-ordinary-differential-equation) |
| `Num` | the numerical windows and their certificates | [Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel) |
| `Layer` | a layer on a background, its parameters and profiles | [A layer on a background](#/chapter/a-layer-on-a-background) |
| `Evolution` | the tower as one ordinary differential equation | [The tower as one system](#/chapter/the-tower-as-one-system) |
| `Fan`, `Tower`, `TowerEstimates` | the fan of layers, the hold law, the gap traps, the tower, Theorem H, the schedule, the stage bootstrap and the layer-estimate rows | [Climbing the staircase](#/chapter/climbing-the-staircase) |
| `SolutionConstruction` | the designed fields, the force, the readouts, uniqueness | [A force that stays smooth](#/chapter/a-force-that-stays-smooth), [Reading off the blowup](#/chapter/reading-off-the-blowup), [Uniqueness without the pressure](#/chapter/uniqueness-without-the-pressure) |
| `Lit`, `Kit`, `Analysis` | literature results, tools for ordinary differential equations, continuity induction, Volterra equations, and the Cm24 vocabulary of the layers | [The analysis underneath](#/chapter/the-analysis-underneath) |
| `Ring` | the swirl as temperature and the ring tower | [Swirl plays temperature](#/chapter/swirl-plays-temperature), [The ring tower](#/chapter/the-ring-tower) |
| `Ring3D` | the lift to three dimensions | [Into three dimensions](#/chapter/into-three-dimensions) |
| `AffineCore` | the explicit-datum theorem | [An exactly affine core](#/chapter/an-exactly-affine-core), [Letters instead of numbers](#/chapter/letters-instead-of-numbers) |

[Reading the Lean proof](#/chapter/reading-the-lean-proof) walks through the files themselves.
