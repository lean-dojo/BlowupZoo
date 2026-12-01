/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction
public import Euler.Breakdown.Limit
import Euler.Breakdown.Limit.LocalExistence
import Euler.Breakdown.Limit.StageSupport
import Euler.Breakdown.Limit.DatumSupport
public import Euler.LocalTheory.Continuation.Lifespan

/-!
# §6: the limiting initial datum and its finite lifespan

§5 builds the stages `EulerPacketInduction.packets n`, whose parents are exact Euler solutions
`U_{j-1}` with `j = J + n` and central gradients `|∇U_{j-1}(t_{j-1}, 0)|` that tend to infinity
(`EulerPacketInduction.packets_gradient_atTop`). Their initial data differ, and converge to a
datum `u₀` whose smooth Euler solution has a finite maximal lifespan `T*(u₀) ≤ S_base`. As
`t ↑ T*`, the gradient `‖∇u(t)‖_∞` is unbounded, and the integral of `‖curl u(t)‖_∞` diverges.

## How it works

Each normal stage changes the initial datum by an oscillatory and a mean increment (3.60), and with
the scales (5.3) their `H^m` norms obey the bounds (6.1) and (6.2), which decay fast enough to sum.
The initial data are therefore Cauchy in every Sobolev norm, and their limit `u₀` of (6.3) is
smooth, compactly supported, odd and divergence free. Local existence, a theorem of Kato, gives
`T*(u₀) > 0`. If the solution from `u₀` lived on the whole base horizon, which contains every target
time, it would be bounded there in every Sobolev norm, and the energy inequality (6.5) for its
difference with a late stage solution would keep the two `H³` close up to the stage's target time.
There the central gradient of the stage is at least its prescribed shear minus lower-order terms,
which tends to infinity, while the gradient of the limit solution stays bounded; this contradiction
gives the finite lifespan (6.6). At the endpoint we argue by restarting: a bounded gradient would
bound the `H³` norm by (5.2), and the local theory would extend the solution past `T*`. For the
vorticity we prove the logarithmic bound (6.7) from the Biot–Savart law; Gronwall's inequality then
turns a finite vorticity integral into an `H³` bound, and the same restart applies. This is the
continuation argument of Beale, Kato and Majda, which the paper proves in §6.3.

## The steps, in the order of §6

* §6.1, smooth convergence at the initial time. Each packet adds the oscillatory and mean
  increments of (3.60) to the initial velocity of its parent. By (3.17) and the scales (5.3),
  their `H^m` norms are bounded by the majorants of (6.1) and (6.2), which are summable
  (`Euler.PacketInitial.highIncrement_summable` and `Euler.PacketInitial.meanIncrement_summable`
  in `Euler.Breakdown.Limit.Convergence`). The initial data are therefore Cauchy in every `H^m`,
  and their limit `EulerPacketInduction.initialDatum` is the `u₀` of (6.3)
  (`EulerPacketInduction.tendsto_derivativeSum_sub_initialDatum`). It is smooth, divergence free
  (`EulerPacketInduction.initialDatum_divergence`) and supported in the closed ball of radius 2
  (`EulerPacketInduction.initialDatum_support`).
* §6.2, non-persistence. Local existence gives `T*(u₀) > 0`
  (`EulerPacketInduction.initialDatum_local`). An Euler evolution of `u₀` on the whole base
  horizon `[0, S_base]` of (5.7) would be `H³` close to the late stage solutions on their own
  horizons, by the stability estimate that the paper derives from (6.5). Its gradient at the
  origin would then follow the stage gradients to infinity
  (`EulerPacketInduction.Stage.false_of_evolution`). So there is no such evolution
  (`EulerPacketInduction.initialDatum_no_base`).
* The finite lifespan (6.6). Local existence and the failure at `S_base` give `u₀` a finite
  maximal lifespan `EulerPacketInduction.lifespan` with `0 < T* ≤ S_base`
  (`EulerPacketInduction.initialDatum_finite_lifespan`, `EulerPacketInduction.lifespan_le_base`).
  With `S_base ≤ 1` (§5.2) this gives `T* ≤ 1` in `Euler.Outline`. In
  `Euler.Vorticity.Confinement.Horizons`, `EulerPacketInduction.lifespan_le_packet_horizon`
  bounds `T*` by every stage horizon `S_{j-1}`.
* §6.3, the continuation criteria at the endpoint, which hold for every finite lifespan. If
  `‖∇u‖_∞` stayed bounded near `T*`, the restart argument of §6.3 would extend `u` past `T*`
  (`EulerOrdinarySobolev.FiniteLifespan.gradient_unbounded_near_endpoint`).
  `Euler.Breakdown.C1Breakdown` states this for `sup_x ‖∇u(x, t)‖` and for the C¹ norm, and
  `Euler.Breakdown.C1Limsup` turns it into `limsup_{t ↑ T*} ‖∇u(t)‖_∞ = ∞`. The vorticity
  assertion `∫₀^{T*} ‖curl u(t)‖_∞ dt = ∞` is the Beale–Kato–Majda argument in `Euler/LocalTheory`:
  the logarithmic bound (6.7) (`EulerOrdinarySobolev.logarithmic_gradient_bound`) and Gronwall's
  inequality bound the integral of `‖∇u‖_∞` by an exponential of the integral of `‖ω‖_∞`, so a
  finite vorticity integral would extend `u` past `T*`. This is
  `EulerOrdinarySobolev.FiniteLifespan.vorticity_lintegral_eq_top`
  (`Euler.LocalTheory.Continuation.BKM.Basic`).

## Main definitions

* `EulerPacketInduction.initialDatum`: the limiting initial velocity `u₀` of (6.3).
* `EulerPacketInduction.lifespan`: the finite maximal lifespan of `u₀`.

## Main results

* `EulerPacketInduction.tendsto_derivativeSum_sub_initialDatum`: the convergence (6.3) in every
  `H^s`.
* `EulerPacketInduction.initialDatum_divergence`, `EulerPacketInduction.initialDatum_support`:
  `u₀` is divergence free and supported in the closed ball of radius 2.
* `EulerPacketInduction.initialDatum_local`: local existence, `T*(u₀) > 0`.
* `EulerPacketInduction.initialDatum_no_base`: no Euler evolution of `u₀` on `[0, S_base]`
  (§6.2).
* `EulerPacketInduction.initialDatum_finite_lifespan`, `EulerPacketInduction.lifespan_le_base`:
  the bound `0 < T* ≤ S_base` of (6.6).

## Layout

* `Euler.Breakdown.Limit`: §6.1 and §6.2 for a family of stages, with the limit
  `EulerPacketInduction.Stage.initialDataLimit` and the contradiction of §6.2.
* `Euler.Breakdown.Limit.Convergence`: the summability (6.1)–(6.2) of the initial increments and
  their limit (6.3).
* `Euler.Breakdown.Limit.LocalExistence`: local existence for the limit datum.
* `Euler.Breakdown.Limit.ChoiceSupport`, `Euler.Breakdown.Limit.FirstPacketSupport`,
  `Euler.Breakdown.Limit.StageSupport` and `Euler.Breakdown.Limit.DatumSupport`: the supports of
  the stage data and of `u₀` in the closed ball of radius `2` (Claim 3 of Proposition 3.1, §6.1).
* `Euler.Breakdown.FiniteLifespan`: compact support of `u₀`, `u₀ ≠ 0` and `T* ≤ 1`, from the
  theorem of `Euler.Outline`, for the Comparator solution.
* `Euler.Breakdown.C1Breakdown`: `‖∇u‖_∞` and the C¹ norm are unbounded near `T*` (§6.3).
* `Euler.Breakdown.C1Limsup`: their upper limits at `T*` are infinite (§6.3).

## Implementation notes

The paper assumes `T*(u₀) > T∞`, for the accumulation time `T∞ ≤ S_base` of the target times,
and concludes `T* ≤ T∞`. We assume instead an evolution on all of `[0, S_base]` and conclude
`T* ≤ S_base`, which is the bound that breakdown needs. `Euler.Outline` applies these results to
`EulerPacketInduction.lifespan`, which gives Theorem 1.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1).
  Sections 18 to 20, the limiting initial datum, the smooth comparison, and the continuation
  criteria at the endpoint.
* J. T. Beale, T. Kato and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler
  equations*, Comm. Math. Phys. 94 (1984), no. 1, 61–66,
  [doi:10.1007/BF01212349](https://doi.org/10.1007/BF01212349).
  The maximum norm of the vorticity controls the breakdown of smooth solutions: the continuation
  criterion stated in Section 1.1 of OpenAI's paper; the vorticity argument of its Section 6.3 is of
  this kind.
* T. Kato, *Nonstationary flows of viscous and ideal fluids in R³*, J. Funct. Anal. 9 (1972), no. 3,
  296–305, [doi:10.1016/0022-1236(72)90003-1](https://doi.org/10.1016/0022-1236(72)90003-1).
  Local existence of smooth solutions, `T*(u₀) > 0`, as cited in Section 1 of OpenAI's paper.
-/

public section

noncomputable section

namespace EulerPacketInduction

open Set Filter EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field
  Euler.PhysicalL2Scaling Euler.PacketBaseGuardScales EulerOrdinarySobolev
  EulerMeanSolenoidal EulerMeanClassical
open scoped Topology

/-- The limiting initial velocity `u₀ = lim U_j(0)` of (6.3): the limit, in every `H^s`, of the
initial velocities of the stages `packets` (§6.1). -/
@[expose] def initialDatum : SmoothL2Field ℝ^3 := Stage.initialDataLimit packets le_rfl le_rfl

/-- The convergence (6.3): the initial velocities of the stages `packets n` converge to `u₀` in
every `H^s` (§6.1). -/
theorem tendsto_derivativeSum_sub_initialDatum (s : ℕ) :
    Tendsto (fun n ↦ derivativeSum s
      ((fun x ↦ (packets n).state.evolution.velocity (0, x))-initialDatum.field))
      atTop (𝓝 0) :=
  Stage.initialDataLimit_Hm packets le_rfl le_rfl
    (fun n hn ↦ stages_initial_step constructionScales le_rfl le_rfl n hn) s

/-- Local existence for `u₀`, so `T*(u₀) > 0` (§6.2). The evolution is the limit of the stage
solutions on a common interval (`Stage.exists_local_evolution`). -/
theorem initialDatum_local : ∃ T, HasEulerEvolution initialDatum T := by
  obtain ⟨T, hT, _, U, hU⟩ := Stage.exists_local_evolution packets initialDatum
      tendsto_derivativeSum_sub_initialDatum
  exact ⟨T, hT, U, field_ext hU⟩

/-- Non-persistence (§6.2): `u₀` has no Euler evolution on the whole base horizon `[0, S_base]`
of (5.7). Such an evolution would force its gradient at the origin to follow the stage gradients
to infinity (`Stage.initialDataLimit_no_euler`). -/
theorem initialDatum_no_base :
    ¬ HasEulerEvolution initialDatum (baseHorizon constructionScales.J constructionScales.X) := by
  rintro ⟨hT, U, hU⟩
  have hno := Stage.initialDataLimit_no_euler packets le_rfl le_rfl
    (fun n hn ↦ stages_initial_step constructionScales le_rfl le_rfl n hn)
  exact hno ⟨U, congrArg SmoothL2Field.field hU⟩

/-- `u₀` is divergence free as an `L²` field (6.3), as the initial velocity of the local
evolution of `initialDatum_local`. -/
theorem initialDatum_solenoidal : initialDatum.toLp ∈ solenoidalSpace := by
  obtain ⟨T, hT, U, hU⟩ := initialDatum_local
  exact hU ▸ U.solenoidal ⟨0, le_rfl, hT.le⟩

/-- `u₀` has zero divergence at every point (6.3). -/
theorem initialDatum_divergence (x : ℝ^3) : divergence initialDatum.field x=0 :=
  solenoidal_representative_divergence initialDatum.toLp initialDatum_solenoidal
    initialDatum.field initialDatum.smooth initialDatum.toLp_ae x

/-- The limiting datum is supported in the closed ball of radius 2 (§6.1). -/
theorem initialDatum_support : tsupport initialDatum.field ⊆ Metric.closedBall 0 2 :=
  Stage.initialDataLimit_support_of_physical packets le_rfl le_rfl
    (constructionScales.firstForwardStage_initial_support le_rfl le_rfl)

/-- The bound (6.6) in the form `0 < T*(u₀) ≤ S_base`: local existence and the failure at
`S_base` give `u₀` a finite maximal lifespan at most the base horizon. The paper proves
`T* ≤ T∞ ≤ S_base`; the upper bound `S_base` suffices for breakdown. -/
theorem initialDatum_finite_lifespan :
    ∃ L : FiniteLifespan initialDatum,
      L.duration ≤ baseHorizon constructionScales.J constructionScales.X :=
  exists_finite_lifespan initialDatum
    (baseHorizon constructionScales.J constructionScales.X)
    (baseHorizon_pos constructionScales.J constructionScales.one_le_J constructionScales.x_pos)
    initialDatum_local initialDatum_no_base

/-- The finite maximal lifespan of `u₀`, chosen from `initialDatum_finite_lifespan`. Its
duration is the time `T*(u₀)` of Theorem 1.1. -/
def lifespan : FiniteLifespan initialDatum := initialDatum_finite_lifespan.choose

/-- `T*(u₀) ≤ S_base`, the upper bound of (6.6). -/
theorem lifespan_le_base :
    lifespan.duration ≤ baseHorizon constructionScales.J constructionScales.X :=
  initialDatum_finite_lifespan.choose_spec

end EulerPacketInduction
