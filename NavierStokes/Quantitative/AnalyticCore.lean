/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.Analytic.Uniqueness
import NavierStokes.Quantitative.CriticalNorms
import NavierStokes.Robustness.StageWindow
import NavierStokes.Robustness.Theorem
import Questions.NavierStokes

/-!
# Analyticity in space and the axisymmetric core

## Motivation

Question `analytic` (Hou's third question; thought experiment `analytic-force`): is the velocity
of the construction real-analytic in space near the singular point at the late times, as it
would have to be for a force that is real-analytic in space, locally uniformly in time? This
module answers no on every ball around the origin that reaches beyond a fixed multiple of the
parabolic scale `√(1 - t)`. It also proves the step of the regularity argument for analytic
forces that uses the axisymmetric core.

Constantin, Ignatova and Vicol prove that a flow with two structural features of the forced
Navier–Stokes blowup of Theorem 1.1 (anisotropic bounds for the angular mean, exact axisymmetry
on a core) and a force that is bounded in `C²` and real-analytic in space, locally uniformly in
time, is regular at the singular point. Their proof has three steps: spatial analyticity of the
force gives spatial analyticity of the velocity at every time before the singular time (Kahane's
theorem); a velocity that is analytic on a ball and exactly axisymmetric on a core is
axisymmetric on the whole ball (the identity theorem); an axisymmetric flow with the anisotropic
bounds is regular (their Theorem 1.3). This module proves the second step, for arbitrary fields
and for fields with `NavierStokesR3.RefinedProperties`, whose velocity is exactly axisymmetric on
the ball `‖x‖ < c √(1 - t)` (`NavierStokesR3.RefinedProperties.core`). It also proves, for the
fields that the proof of Theorem 1.1 builds, the fixed-time argument of their Remark 2.6, at the
parabolic scale.

## The idea

Both results are uses of the identity theorem: two real-analytic maps on a connected set that
agree near one point of the set agree on the whole set.

Axisymmetry. Let `R_θ` be the rotation by the angle `θ` about the vertical axis. Let a field `v`
be analytic on a connected set that contains the origin and that every `R_θ` maps into itself,
for example a ball around the origin. Then `x ↦ v (R_θ x)` and `x ↦ R_θ (v x)` are analytic on
this set. If `v` is exactly axisymmetric on a core, a ball of positive radius around the origin,
the two maps agree there. So they agree on the whole set, and `v` is axisymmetric on it.

No analyticity beyond the parabolic scale. Where the radial similarity variable `r² / (2 q)` is
larger than a constant `K` of the profile, the active cone has ended and the base flow is the
heat swirl, which has no axial component. On the plane `z = 0` the similarity scale `q` is
`1 - t`, and at a fixed time before the singular time `q` is continuous in `x`. So at a late time
`t` the velocity is a pure swirl near every point of that plane, on the plateau of the spatial
cutoff, whose distance `r` from the axis has `r² / 2 > K (1 - t)`. At the origin the axial
velocity is `j (1 - t)^(-(1/2 + h))`, which is not zero. A ball around the origin of radius
greater than `√(2 K (1 - t))` contains a point of the first kind. If the velocity were analytic
on the ball, its axial component, which vanishes near that point, would vanish at the origin. So
the velocity is not analytic on such a ball. For a fixed radius `R > 0` the scale
`√(2 K (1 - t))` falls below `R` as `t ↑ 1`, so the velocity is not analytic on the ball of
radius `R` at sufficiently late times, how late depending on `R`.

## Main results

`K` is the constant `swirlThreshold`. The compact velocity is
`NavierStokes.R3CompactCandidate.velocity` of the cut sums of a stage sequence with
`NavierStokes.SelectedExteriorPrefix.ExteriorStages` and of a schedule `a` of cutoff scales, at
viscosity one. The stage sequence of the proof of Theorem 1.1 is one
(`NavierStokes.SelectedCandidateAssembly.exteriorStages`). `q` is the similarity scale of a
point and `r` its distance from the axis.

* **definition** `NavierStokes.AnalyticCore.swirlThreshold`: the larger of the right end of the
  active cone and the exterior radius of the base flow, in the similarity variable `r² / (2 q)`.
  It is a positive number of the profile of the construction.
* **family** `NavierStokes.AnalyticCore.eq_heat_of_scale`: for every stage sequence with
  `ExteriorStages` and every strictly increasing schedule, at a point `(t, x)` with
  `3/4 ≤ t < 1`, `x` on the plateau of the spatial cutoff, `q < Q_Nr`, `2 a₀ q < 1` and
  `K q < r² / 2`, the compact velocity is the heat swirl; in particular its axial component
  vanishes there.
* **family** `NavierStokes.AnalyticCore.exists_eq_heat`: for such stages and schedules with
  `a₀ > 0` there is `T < 1` such that for `T < t < 1` the compact velocity is the heat swirl
  near every point of the plane `z = 0`, on the plateau, with `K (1 - t) < r² / 2`.
* **family** `NavierStokes.AnalyticCore.not_analyticOnNhd_ball_of_scale`: for such stages and
  schedules with `a₀ > 0` there is `T < 1` such that, for `T < t < 1`, the compact velocity is
  not analytic on any open ball around the origin of radius greater than `√(2 K) √(1 - t)`.
* **family** `NavierStokes.AnalyticCore.not_analyticOnNhd_ball`: hence for such stages and
  schedules with `a₀ > 0` and every `R > 0` there is `T < 1`, depending on `R`, such that for
  `T < t < 1` the compact velocity is not analytic on the open ball of radius `R` around the origin.
* **general lemma** `NavierStokesR3.not_analyticOnNhd_ball_scaled`: for every velocity field, under
  the rescaling (10.22) to viscosity `ν > 0` the radius `C √(1 - t)` of such a statement becomes
  `C √(ν (1 - t))`.
* **general lemma** `NavierStokes.AnalyticCore.frame_comm_of_analyticOnNhd`: a field `v : ℝ³ → ℝ³`
  that is analytic on a preconnected set `U` which contains the origin and is invariant under the
  rotations about the vertical axis (for example an open ball around the origin), and that
  commutes with these rotations on a ball of positive radius around the origin, commutes with
  them on `U`.
* **family** `NavierStokesR3.RefinedProperties.frame_comm_of_analyticOnNhd`: for fields with
  `RefinedProperties` there is `T < 1` such that, at every time `T < t < 1`, if the velocity
  `u (t, ·)` is analytic on such a set `U`, then `u (t, R_θ x) = R_θ (u (t, x))` for every `x` in
  `U` and every `θ`. The analyticity is a hypothesis; for the flows that the proof of
  Theorem 1.1 builds no instance of it is known, see below.
* **general lemma** `NavierStokes.AnalyticCore.equivariant_of_eventually`: over any nontrivially
  normed field, if `g` is analytic on a preconnected set `U`, `L` and `M` are continuous linear
  maps, `L` maps `U` into itself, and `g (L x) = M (g x)` for all `x` near one point of `U`, then
  `g (L x) = M (g x)` for all `x` in `U`.
* **general lemma** `NavierStokes.AnalyticCore.not_analyticOnNhd_of_axial_zero`: a field
  `v : ℝ³ → ℝ³` whose axial component vanishes near one point of a preconnected set and is not zero
  at another point of the set is not analytic on the set.
* **general lemma** `NavierStokes.AnalyticCore.analyticOnNhd_ball_of_dilation`: if
  `x ↦ a • v (b • x)` is analytic on the open ball of radius `R` around the origin, with `a ≠ 0` and
  `b > 0`, then `v` is analytic on the open ball of radius `b R`.
* **general lemma** `NavierStokes.AnalyticCore.exists_time_of_sqrt_lt`: a property of a time and a
  radius that holds for `T < t < 1` whenever `c √(1 - t) < R` holds, for every fixed `R > 0`, at all
  times `t < 1` close to `1`.

## Relations

* Uses the identity theorem of Mathlib: `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` and
  its form `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` for a map that
  vanishes near a point. The rotation `R_θ` is `NavierStokes.CylindricalResidual.frame θ`.
* Uses `NavierStokes.CriticalNorms.velocity_eq_base_of_scale` (off the active cone the compact
  velocity is the base velocity), `NavierStokes.AnnularSlowBase.exterior_fields_eq_heat` (past
  the exterior radius the base velocity is the heat swirl),
  `NavierStokes.StageWindow.physicalQ_of_plane` (on the plane `z = 0` the similarity scale is
  `1 - t`) and `NavierStokes.CriticalNorms.exists_velocity_origin` (the velocity at the origin).
* Inside the module, `not_analyticOnNhd_ball` is the corollary of
  `not_analyticOnNhd_ball_of_scale` by `exists_time_of_sqrt_lt`. `frame_comm_of_analyticOnNhd`
  is the case of `equivariant_of_eventually` for the rotations, and
  `NavierStokesR3.RefinedProperties.frame_comm_of_analyticOnNhd` is its case for the core of
  `NavierStokesR3.RefinedProperties.core`. `not_analyticOnNhd_ball_of_scale` applies
  `not_analyticOnNhd_of_axial_zero` to a point of `exists_eq_heat` and to the origin.
* Used later: `NavierStokesR3.QuantitativeProperties.of_flow` takes its field
  `velocity_not_analytic` from `not_analyticOnNhd_ball_of_scale`, and
  `NavierStokesR3.QuantitativeProperties.at_viscosity` carries it to every viscosity `ν > 0` by
  `NavierStokesR3.not_analyticOnNhd_ball_scaled`. So `NavierStokesR3.breakdown_quantitative`
  (`NavierStokes/Quantitative/Theorem.lean`) has the property among the properties of one flow
  for every viscosity `ν > 0`. `NavierStokesR3.QuantitativeProperties.velocity_not_analytic_ball`
  uses `exists_time_of_sqrt_lt`. `NavierStokes.TruncatedFlow.not_analyticOnNhd_ball_of_scale`
  and `NavierStokes.TruncatedFlow.not_analyticOnNhd_ball` are the cases of the stage sum cut
  after finitely many correction cycles. `NavierStokes.LeiRen.HeatExterior` uses
  `eq_heat_of_scale` and `swirlThreshold`; `NavierStokes.SelfSimilar` uses `swirlThreshold` and
  `heatVelocity_axial`.
* The tags `answers` name the questions of `Questions.NavierStokes`.

## What stays open

Not proved in this module:

* Kahane's interior analyticity theorem, which is Theorem 2.1 of the reference: bounds of
  analytic type for the space derivatives of the force on a ball, uniform on a time interval,
  give a velocity that is analytic in space on the ball at the times inside the interval. So
  nothing here is a statement about the force. With that theorem,
  `not_analyticOnNhd_ball_of_scale` would exclude such bounds for the force on a ball of radius
  `R` around the origin on every time interval whose interior contains a time `t` with
  `T < t < 1` and `√(2 K (1 - t)) < R`.
* Theorem 1.3 of the reference (an axisymmetric flow with the anisotropic bounds and a force
  bounded in `C²` is regular) and its Theorem 1.1.
* The anisotropic bounds for the angular mean, the first hypothesis of the reference.
* That the velocity fails to be axisymmetric somewhere.
* An instance of the hypothesis of `RefinedProperties.frame_comm_of_analyticOnNhd` for a flow
  with the properties of Theorem 1.1: no Lean statement proves analyticity of such a velocity
  on any set. (`RefinedProperties` alone has instances that are analytic everywhere, for example
  a velocity that is constant in space; it does not contain the equations or a support
  condition.) For the fields that the proof of Theorem 1.1 builds the hypothesis
  fails, at late times, on every ball around the origin of radius greater than
  `√(2 K (1 - t))` (`not_analyticOnNhd_ball_of_scale`). Inside the core the conclusion is the
  hypothesis `RefinedProperties.core`. So that statement decides nothing about these flows; it
  is the step of the reference, not a statement about the waves.
* Analyticity or its failure on smaller balls or at a point: `not_analyticOnNhd_ball_of_scale`
  is about balls of radius greater than `√(2 K (1 - t))`. Whether `u (t, ·)` is analytic at the
  origin, or on a ball around the origin of radius at most `√(2 K (1 - t))`, is not decided. The
  constant `c` of the axisymmetric core `‖x‖ < c √(1 - t)` (`AxisymmetricCore.exists_core`) is
  not compared with `√(2 K)`.

The times `T` come from existence statements and are not evaluated; in `not_analyticOnNhd_ball`
the time depends on `R`. The constant `K = swirlThreshold` is a number of the profile of the
construction; it does not depend on the stages, the schedule or the viscosity, and it is not
evaluated.

## Implementation notes

`eq_heat_of_scale`, `exists_eq_heat` and the two statements on balls are stated for arbitrary
stage sequences with `ExteriorStages` and arbitrary strictly increasing schedules, in the form
of `NavierStokes.AxisymmetricCore.exists_core`. Where `r² / (2 q)` exceeds the right end of the
active cone and the exterior radius of the base flow, the compact velocity is the base velocity
(`NavierStokes.CriticalNorms.velocity_eq_base_of_scale`) and the base velocity is the heat swirl
(`NavierStokes.AnnularSlowBase.exterior_fields_eq_heat`). On the plane `z = 0` the similarity
scale is `q = 1 - t` (`NavierStokes.StageWindow.physicalQ_of_plane`), and `q` is continuous in
`x` at a fixed time before the singular time, so at a late time these conditions hold near
every point of that plane, on the plateau of the spatial cutoff, with `r² / 2 > K (1 - t)`. Such
a point is far from the axis only in the similarity variable `r² / (2 q)`; its distance from
the axis can be of the order of the parabolic length `√(1 - t)`.

## References

* P. Constantin, M. Ignatova and V. Vicol, *Regularity of asymptotically axisymmetric solutions
  to the 3D Navier-Stokes equations with analytic forcing*,
  [arXiv:2609.20803v2](https://arxiv.org/abs/2609.20803v2). Section 2.1: Theorem 2.1 and
  Corollary 2.2 (spatial analyticity at a fixed time). Section 2.2: the proof of Theorem 1.1
  from Theorem 1.3, of which this file proves the step from (1.8) to the identity `u = R_φ u` on
  the ball at a fixed time, before (2.5). Remark 2.6: the identity theorem for a velocity whose
  meridional part vanishes on an open set, of which this file proves the fixed-time step for
  the axial component. Section A.4, Claim A.3: for the flow of the paper below, (a) the velocity
  is a pure swirl on an open set off the axis that does not depend on time, and (b) the axial
  velocity at the origin is `j₀ τ^(-A)`. For the first fact this library has `eq_heat_of_scale`
  and `exists_eq_heat`: the pure swirl at the points beyond `swirlThreshold` in the similarity
  variable, and, at a late time, near the points of the plane `z = 0` beyond the parabolic
  scale, in a neighbourhood that may depend on the time. For the second it has
  `NavierStokesR3.RefinedProperties.origin`. Section A.6 applies Remark 2.6 to that flow.
* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 3.1 (iii) with (3.5): beyond the exterior radius the local velocity is a pure swirl,
  the heat swirl (4.29); Proposition 10.1: the compact fields; Section 10.4: the rescaling
  (10.22).
-/

noncomputable section

open Set Filter
open scoped Topology

namespace NavierStokes.AnalyticCore

open CylindricalResidual (frame)

/-! ## The identity theorem for an equivariance relation -/

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Equivariance propagates.** Let `g : E → F` be analytic on a preconnected set `U` and let
`L : E →L[𝕜] E`, `M : F →L[𝕜] F` be continuous linear maps with `L` mapping `U` into itself. If
`g (L x) = M (g x)` for all `x` near one point of `U`, then `g (L x) = M (g x)` for all `x` in
`U`.

Why it matters: with a rotation about the vertical axis as `L` and as `M` it gives
`frame_comm_of_analyticOnNhd`: axisymmetry near the origin spreads over a connected set.
Proof idea: this is the identity theorem `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`
for the maps `g ∘ L` and `M ∘ g`, which are analytic on `U`. -/
theorem equivariant_of_eventually {g : E → F} {U : Set E} (hg : AnalyticOnNhd 𝕜 g U)
    (hU : IsPreconnected U) (L : E →L[𝕜] E) (M : F →L[𝕜] F) (hL : MapsTo L U U) {z₀ : E}
    (h₀ : z₀ ∈ U) (he : ∀ᶠ x in 𝓝 z₀, g (L x) = M (g x)) : ∀ x ∈ U, g (L x) = M (g x) :=
  fun _ hx ↦ AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := g ∘ L) (g := M ∘ g)
    (fun y hy ↦ (hg (L y) (hL hy)).comp (L.analyticAt y)) (M.comp_analyticOnNhd hg) hU h₀ he hx

end General

section Dilation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Analyticity on a ball under a dilation.** If `x ↦ a • v (b • x)` is analytic on the open
ball of radius `R` around the origin, with `a ≠ 0` and `b > 0`, then `v` is analytic on the open
ball of radius `b R` around the origin.

Why it matters: `NavierStokesR3.not_analyticOnNhd_ball_scaled` uses it to carry the failure of
analyticity on balls through the rescaling (10.22) to a viscosity `ν > 0`.
Proof idea: on the ball of radius `b R` the map `v` is `a⁻¹` times the composition of the given
analytic map with the dilation `y ↦ b⁻¹ • y`, which maps that ball into the ball of radius
`R`. -/
theorem analyticOnNhd_ball_of_dilation {v : E → F} {a b R : ℝ} (ha : a ≠ 0) (hb : 0 < b)
    (h : AnalyticOnNhd ℝ (fun x : E ↦ a • v (b • x)) (Metric.ball (0 : E) R)) :
    AnalyticOnNhd ℝ v (Metric.ball (0 : E) (b * R)) := by
  intro y hy
  have hx : b⁻¹ • y ∈ Metric.ball (0 : E) R := by
    rw [mem_ball_zero_iff] at hy ⊢
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb), inv_mul_lt_iff₀ hb]
  have h1 : AnalyticAt ℝ (fun z : E ↦ b⁻¹ • z) y :=
    (b⁻¹ • ContinuousLinearMap.id ℝ E).analyticAt y
  have h2 : AnalyticAt ℝ ((fun x : E ↦ a • v (b • x)) ∘ fun z : E ↦ b⁻¹ • z) y :=
    (h (b⁻¹ • y) hx).comp h1
  refine (h2.fun_const_smul (c := a⁻¹)).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Function.comp_apply, smul_smul, inv_mul_cancel₀ ha, mul_inv_cancel₀ hb.ne',
    one_smul]

end Dilation

/-! ## From the parabolic scale to a fixed radius -/

/-- **From the parabolic scale to a fixed radius.** Let `P t R` be a property of a time `t` and
a radius `R` that holds for `T < t < 1` whenever `c √(1 - t) < R`, with `T < 1`. Then for every
`R > 0` there is `T' < 1` such that `P t R` holds for `T' < t < 1`: the scale `c √(1 - t)` falls
below `R` as `t ↑ 1`.

Why it matters: it turns a statement at the parabolic scale into a statement for a fixed radius.
`not_analyticOnNhd_ball` and `NavierStokesR3.QuantitativeProperties.velocity_not_analytic_ball`
are obtained with it.
Proof idea: take `T'` as the larger of `T` and `1 - (R / max c 1)²`; for `T' < t < 1` one has
`√(1 - t) < R / max c 1`, hence `c √(1 - t) < R`. -/
theorem exists_time_of_sqrt_lt {P : ℝ → ℝ → Prop} {c T : ℝ} (hT : T < 1)
    (h : ∀ t : ℝ, T < t → t < 1 → ∀ R : ℝ, c * Real.sqrt (1 - t) < R → P t R) {R : ℝ}
    (hR : 0 < R) : ∃ T' : ℝ, T' < 1 ∧ ∀ t : ℝ, T' < t → t < 1 → P t R := by
  have hc : 0 < max c 1 := lt_max_of_lt_right one_pos
  have hq : 0 < R / max c 1 := div_pos hR hc
  refine ⟨max T (1 - (R / max c 1) ^ 2), max_lt hT (by have := pow_pos hq 2; linarith),
    fun t hTt ht ↦ h t ((le_max_left _ _).trans_lt hTt) ht R ?_⟩
  have h1 : 1 - t < (R / max c 1) ^ 2 := by
    have h2 := (le_max_right T (1 - (R / max c 1) ^ 2)).trans_lt hTt
    linarith
  have h3 : Real.sqrt (1 - t) < R / max c 1 := (Real.sqrt_lt' hq).2 h1
  calc c * Real.sqrt (1 - t) ≤ max c 1 * Real.sqrt (1 - t) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    _ < max c 1 * (R / max c 1) := mul_lt_mul_of_pos_left h3 hc
    _ = R := by field_simp

/-! ## Rotations about the vertical axis -/

/-- **Axisymmetry on a core spreads over a connected set.** Let `v : ℝ³ → ℝ³` be analytic on a
preconnected set `U` that contains the origin and is mapped into itself by every rotation `R_θ`
about the vertical axis (for example an open ball around the origin). If
`v (R_θ x) = R_θ (v x)` for every `θ` and every `x` with `‖x‖ < ρ`, for some `ρ > 0`, then the
same holds for every `x` in `U`. This is the identity theorem; it is the step from the
axisymmetric core to axisymmetry on a ball in the proof of Theorem 1.1 of Constantin, Ignatova
and Vicol.

Why it matters: a force that is real-analytic in space, locally uniformly in time, would make
the velocity analytic in space on a ball at each time (Kahane's theorem, which is not proved
here). This step would then make a velocity with an exactly axisymmetric core axisymmetric on
the whole ball. The statement is for every field; the analyticity of `v` is a hypothesis.
Proof idea: for each `θ` the maps `x ↦ v (R_θ x)` and `x ↦ R_θ (v x)` are analytic on `U` and
agree on the ball of radius `ρ` around the origin, so `equivariant_of_eventually` applies with
`L = M = R_θ`. -/
@[answers analytic : lemma]
theorem frame_comm_of_analyticOnNhd {v : ℝ^3 → ℝ^3} {U : Set ℝ^3} (hv : AnalyticOnNhd ℝ v U)
    (hU : IsPreconnected U) (h0 : (0 : ℝ^3) ∈ U) (hinv : ∀ θ : ℝ, MapsTo (frame θ) U U) {ρ : ℝ}
    (hρ : 0 < ρ) (hcore : ∀ x : ℝ^3, ‖x‖ < ρ → ∀ θ : ℝ, v (frame θ x) = frame θ (v x)) :
    ∀ x ∈ U, ∀ θ : ℝ, v (frame θ x) = frame θ (v x) := by
  intro x hx θ
  refine equivariant_of_eventually hv hU (frame θ) (frame θ) (hinv θ) h0 ?_ x hx
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ^3) hρ] with y hy
  exact hcore y (mem_ball_zero_iff.1 hy) θ

/-- **A field whose axial component vanishes near a point is not analytic.** Let `U` be a
preconnected set of `ℝ³` and `v : ℝ³ → ℝ³` a field whose axial component `v x 2` vanishes for
all `x` near a point `x₀` of `U` and is not zero at a point `y` of `U`. Then `v` is not analytic
on `U`: the identity theorem would carry the vanishing to `y`. This is the argument of
Remark 2.6 of Constantin, Ignatova and Vicol at a fixed time.

Why it matters: `not_analyticOnNhd_ball_of_scale` applies it to the velocity of the
construction at a late time, with `x₀` a point near which the velocity is a pure swirl and `y`
the origin.
Proof idea: the axial component of an analytic field is analytic. By the identity theorem
`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` it would vanish on all of `U`. -/
theorem not_analyticOnNhd_of_axial_zero {v : ℝ^3 → ℝ^3} {U : Set ℝ^3} (hU : IsPreconnected U)
    {x₀ y : ℝ^3} (hx₀ : x₀ ∈ U) (hy : y ∈ U) (hz : ∀ᶠ x in 𝓝 x₀, v x 2 = 0)
    (hne : v y 2 ≠ 0) : ¬ AnalyticOnNhd ℝ v U := fun hv ↦
  hne ((AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    ((EuclideanSpace.proj (2 : Fin 3) : ℝ^3 →L[ℝ] ℝ).comp_analyticOnNhd hv) hU hx₀ hz) hy)

/-! ## Off the axis the late velocity is a pure swirl -/

section Exterior

open ProblemStatement AxisymmetricFields CorrectionInitialization

variable {B Nr : ℕ} {A D : ℕ → VelocityField} {P : ℕ → PressureField} {a : ℕ → ℕ}

/-- The heat swirl `BaseExterior.heatVelocity` has no axial component. -/
theorem heatVelocity_axial (C h : ℝ) (w : SpaceTime) : BaseExterior.heatVelocity C h w 2 = 0 := by
  unfold BaseExterior.heatVelocity AxisymmetricResidual.velocity
  rw [AxisymmetricResidual.pack_two]
  rfl

/-- The value of the radial similarity variable `r² / (2 q)` beyond which the active cone has
ended and the base flow of the construction is the heat swirl: the larger of the right end
`X_b` of the active cone and the exterior radius of the base flow. It depends only on the
profile of the construction. -/
def swirlThreshold : ℝ :=
  max (NominalConeAssembly.activeRight SelectedPrimary.nominal)
    (BaseExterior.nominalExteriorRadius SelectedPrimary.nominal)

/-- The value `swirlThreshold` is positive. -/
theorem swirlThreshold_pos : 0 < swirlThreshold :=
  lt_max_of_lt_left (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal)

/-- **Beyond the cone and the exterior radius the velocity is the heat swirl.** For stage
sequences with `ExteriorStages` and a strictly increasing schedule, at a point `(t, x)` with
`3/4 ≤ t < 1`, `x` on the plateau of the spatial cutoff, similarity scale `q < Q_Nr`,
`2 a₀ q < 1` and `swirlThreshold · q < r² / 2`, the compact velocity built from the cut sums is the
heat swirl `BaseExterior.heatVelocity`: it is the base velocity
(`CriticalNorms.velocity_eq_base_of_scale`), which is the heat swirl past the exterior radius
(`AnnularSlowBase.exterior_fields_eq_heat`). For the local fields this is the exterior form
(3.5) of Theorem 3.1 (iii) of the paper.

Why it matters: the heat swirl has no axial component (`heatVelocity_axial`), so the axial
velocity vanishes at these points. `exists_eq_heat` and `NavierStokes.LeiRen.HeatExterior` use
this statement.
Proof idea: both terms of `swirlThreshold` are used. Beyond the right end of the active cone
the compact velocity is the base velocity, and beyond the exterior radius the base velocity is
the heat swirl. -/
theorem eq_heat_of_scale (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    (hmono : StrictMono a) {t : ℝ} {x : ℝ^3} (ht34 : 3 / 4 ≤ t) (ht : t < 1)
    (hx : x ∈ SpatialLocalization.plateau)
    (hQ : PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < ChartScales.Q Nr)
    (ha : 2 * (a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < 1)
    (hX : swirlThreshold * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < radialEnergy x) :
    R3CompactCandidate.velocity
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, x) =
      BaseExterior.heatVelocity (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
        SelectedPrimary.h (t, x) := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have hqpos : 0 < PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) :=
    PhysicalWaveSum.physicalQ_pos hh hh1 (w := (t, x)) ht
  have hX' : max (NominalConeAssembly.activeRight SelectedPrimary.nominal)
      (BaseExterior.nominalExteriorRadius SelectedPrimary.nominal) *
        PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < radialEnergy x := hX
  have hchart : (SlowBorelBase.cartesianChart SelectedPrimary.h (t, x)).2.1 =
      radialEnergy x / PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) := rfl
  have hext : ((t, x) : SpaceTime) ∈ BaseExterior.cartesianExterior SelectedPrimary.h
      (BaseExterior.nominalExteriorRadius SelectedPrimary.nominal) := by
    refine ⟨ht, ?_⟩
    rw [hchart, lt_div_iff₀ hqpos]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hqpos.le).trans_lt hX'
  exact (CriticalNorms.velocity_eq_base_of_scale E hmono ht34 ht hx hQ ha
    (Or.inr ((mul_le_mul_of_nonneg_right (le_max_left _ _) hqpos.le).trans_lt hX'))).trans
      ((AnnularSlowBase.exterior_fields_eq_heat SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper B).1 hext)

/-- **At a late time the velocity is the heat swirl near the points of the plane `z = 0` beyond
the parabolic scale.** For stage sequences with `ExteriorStages` and a strictly increasing
schedule with `a₀ > 0` there is `T < 1` such that, for every time `T < t < 1` and every point
`x₀` of the plane `z = 0` on the plateau of the spatial cutoff with
`swirlThreshold · (1 - t) < r² / 2`, the compact velocity built from the cut sums equals the heat
swirl `BaseExterior.heatVelocity` at `(t, x)` for all `x` near `x₀`; in particular its axial
component vanishes there. The time `T` does not depend on the point; the neighbourhood depends
on `t` and `x₀`.

Why it matters: at each late time it gives an open set on which the axial velocity vanishes,
and this set comes as close to the axis as the parabolic length `√(2 swirlThreshold (1 - t))`.
`not_analyticOnNhd_ball_of_scale` rests on it.
Proof idea: on the plane `z = 0` the similarity scale is `1 - t`, and at a fixed time the
conditions of `eq_heat_of_scale` are open in `x`. -/
theorem exists_eq_heat (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    (hmono : StrictMono a) (ha0 : 0 < a 0) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → ∀ x₀ : ℝ^3, x₀ 2 = 0 →
      x₀ ∈ SpatialLocalization.plateau → swirlThreshold * (1 - t) < radialEnergy x₀ →
      ∀ᶠ x in 𝓝 x₀, R3CompactCandidate.velocity
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, x) =
        BaseExterior.heatVelocity (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
          SelectedPrimary.h (t, x) := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have ha : (0 : ℝ) < a 0 := Nat.cast_pos.2 ha0
  set ε : ℝ := min (ChartScales.Q Nr) (1 / (2 * (a 0 : ℝ))) with hε
  have hε0 : 0 < ε := lt_min (ChartScales.Q_pos Nr) (by positivity)
  refine ⟨max (3 / 4) (1 - ε), max_lt (by norm_num) (by linarith),
    fun t hT ht x₀ hz hx₀ hK ↦ ?_⟩
  have ht34 : 3 / 4 < t := (le_max_left _ _).trans_lt hT
  have htε : 1 - t < ε := by
    have h := (le_max_right (3 / 4 : ℝ) (1 - ε)).trans_lt hT
    linarith
  -- On the plane `z = 0` the similarity scale is `1 - t`; it is continuous in `x`.
  have hq0 : PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x₀) = 1 - t :=
    StageWindow.physicalQ_of_plane hh hh1 ht hz
  have hqc : ContinuousAt
      (fun x : ℝ^3 ↦ PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x)) x₀ :=
    ContinuousAt.comp (g := PhysicalWaveSum.physicalQ SelectedPrimary.h)
      (f := fun x : ℝ^3 ↦ ((t, x) : SpaceTime))
      (PhysicalWaveSum.physicalQ_smoothAt hh hh1 (w := (t, x₀)) ht).continuousAt
      (continuousAt_const.prodMk continuousAt_id)
  have hc (i : Fin 3) : Continuous fun x : ℝ^3 ↦ x i := (EuclideanSpace.proj i).continuous
  have hrc : Continuous fun x : ℝ^3 ↦ radialEnergy x :=
    (((hc 0).pow 2).add ((hc 1).pow 2)).div_const 2
  have hpl : IsOpen SpatialLocalization.plateau :=
    (isOpen_lt (((hc 0).pow 2).add ((hc 1).pow 2)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (hc 2)) continuous_const)
  -- The conditions of `eq_heat_of_scale` hold at `x₀` and are open in `x`.
  have e1 : ∀ᶠ x in 𝓝 x₀, PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < ε :=
    hqc.eventually_lt continuousAt_const (hq0.trans_lt htε)
  have hK' : swirlThreshold * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x₀) <
      radialEnergy x₀ := by
    rw [hq0]
    exact hK
  have e2 : ∀ᶠ x in 𝓝 x₀,
      swirlThreshold * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < radialEnergy x :=
    (continuousAt_const.mul hqc).eventually_lt hrc.continuousAt hK'
  filter_upwards [e1, e2, hpl.mem_nhds hx₀] with x h1 h2 h3
  refine eq_heat_of_scale E hmono ht34.le ht h3 (h1.trans_le (min_le_left _ _)) ?_ h2
  have h4 := mul_lt_mul_of_pos_left (h1.trans_le (min_le_right _ _)) ha
  have h5 : (a 0 : ℝ) * (1 / (2 * (a 0 : ℝ))) = 1 / 2 := by
    field_simp
  linarith

/-- **Late, the velocity is not analytic on a ball that reaches beyond the parabolic scale.**
For stage sequences with `ExteriorStages` and a strictly increasing schedule with `a₀ > 0` there
is `T < 1` such that, for every time `T < t < 1` and every radius `R` with
`√(2 swirlThreshold) √(1 - t) < R`, the compact velocity built from the cut sums, as a function of
`x`, is not analytic on the open ball of radius `R` around the origin. Such a ball contains a
point of the plane `z = 0` with `swirlThreshold · (1 - t) < r² / 2` near which the axial component
of the velocity vanishes (`exists_eq_heat`), and at the origin the axial component is
`j (1 - t)^(-(1/2 + h)) ≠ 0` (`CriticalNorms.exists_velocity_origin`), so
`not_analyticOnNhd_of_axial_zero` applies. This is the argument of Remark 2.6 of Constantin,
Ignatova and Vicol at a fixed time, for the velocity. The constant `√(2 swirlThreshold)` depends
only on the profile of the construction; `T` depends on the stages and the schedule. Nothing is
proved about the force, about balls of radius at most `√(2 swirlThreshold) √(1 - t)`, or about
analyticity at a point.

Why it matters: this is the field `velocity_not_analytic` of
`NavierStokesR3.QuantitativeProperties`. With Kahane's theorem, which is not proved here, it
would exclude bounds of analytic type for the force on such a ball, uniform on a time interval
whose interior contains such a late time.
Proof idea: `not_analyticOnNhd_of_axial_zero` on the ball, with the origin and the point
`(ρ, 0, 0)` for a `ρ` between the parabolic scale and `min R (1/8)`; the time `T` is so late
that the parabolic scale is below `1/8` and the point lies on the plateau. -/
theorem not_analyticOnNhd_ball_of_scale
    (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P) (hmono : StrictMono a)
    (ha0 : 0 < a 0) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → ∀ R : ℝ,
      Real.sqrt (2 * swirlThreshold) * Real.sqrt (1 - t) < R →
      ¬ AnalyticOnNhd ℝ (fun x : ℝ^3 ↦ R3CompactCandidate.velocity
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, x))
        (Metric.ball (0 : ℝ^3) R) := by
  obtain ⟨T₁, hT₁, hheat⟩ := exists_eq_heat E hmono ha0
  obtain ⟨T₂, hT₂, horigin⟩ := CriticalNorms.exists_velocity_origin E hmono ha0
  have hK := swirlThreshold_pos
  have h128 : 0 < 1 / (128 * swirlThreshold) := by positivity
  refine ⟨max (max T₁ T₂) (1 - 1 / (128 * swirlThreshold)),
    max_lt (max_lt hT₁ hT₂) (by linarith), fun t hT ht R hR ↦ ?_⟩
  have hT₁t : T₁ < t := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hT)
  have hT₂t : T₂ < t := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hT)
  have hτ : 0 < 1 - t := sub_pos.2 ht
  -- The parabolic scale `c = √(2 K) √(1 - t)`, with `c² = 2 K (1 - t) < 1/64`.
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt (2 * swirlThreshold) * Real.sqrt (1 - t) := ⟨_, rfl⟩
  rw [← hc] at hR
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hc2 : c ^ 2 = 2 * swirlThreshold * (1 - t) := by
    rw [hc, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hτ.le]
  have hc8 : c < 1 / 8 := by
    have h1 : 1 - t < 1 / (128 * swirlThreshold) := by
      have h := (le_max_right (max T₁ T₂) (1 - 1 / (128 * swirlThreshold))).trans_lt hT
      linarith
    have h2 := mul_lt_mul_of_pos_left h1 hK
    have h3 : swirlThreshold * (1 / (128 * swirlThreshold)) = 1 / 128 := by
      field_simp
    have h4 : c ^ 2 < (1 / 8 : ℝ) ^ 2 := by
      rw [hc2]
      norm_num
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h4
  -- A point of the ball in the plane `z = 0`, on the plateau, beyond the parabolic scale.
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min ((R + c) / 2) (1 / 8) := ⟨_, rfl⟩
  have hcρ : c < ρ := by
    rw [hρ]
    exact lt_min (by linarith) hc8
  have hρ0 : 0 < ρ := hc0.trans_lt hcρ
  have hρR : ρ < R := by
    rw [hρ]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hρ8 : ρ ≤ 1 / 8 := by
    rw [hρ]
    exact min_le_right _ _
  have hR0 : 0 < R := hρ0.trans hρR
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ^3, x₀ = AxisymmetricResidual.pack ρ 0 0 := ⟨_, rfl⟩
  have hx₀norm : ‖x₀‖ = ρ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [hx₀, AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one,
      AxisymmetricResidual.pack_two, Real.norm_eq_abs, sq_abs]
    rw [show ρ ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = ρ ^ 2 by ring, Real.sqrt_sq hρ0.le]
  have hre : radialEnergy x₀ = ρ ^ 2 / 2 := by
    simp only [radialEnergy, hx₀, AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one]
    ring
  have hz : x₀ 2 = 0 := by
    simp only [hx₀, AxisymmetricResidual.pack_two]
  have hpl : x₀ ∈ SpatialLocalization.plateau := by
    refine ⟨?_, ?_⟩
    · change x₀ 0 ^ 2 + x₀ 1 ^ 2 < 1 / 32
      simp only [hx₀, AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one]
      nlinarith
    · simp only [hx₀, AxisymmetricResidual.pack_two, abs_zero]
      norm_num
  have hKρ : swirlThreshold * (1 - t) < radialEnergy x₀ := by
    have h1 : c ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ hcρ hc0 two_ne_zero
    rw [hc2] at h1
    rw [hre]
    linarith
  -- At the origin the velocity has a positive axial component.
  have hpos : 0 < SelectedPrimary.nominal.axis.j * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h)) :=
    mul_pos SelectedPrimary.nominal.axis.small.j_pos (Real.rpow_pos_of_pos hτ _)
  have hval : R3CompactCandidate.velocity
      (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
      (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, 0) 2 =
      SelectedPrimary.nominal.axis.j * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h)) := by
    rw [horigin t hT₂t ht]
    simp [NavierStokes.ProblemStatement.coordinateVector]
  -- The identity theorem would carry the vanishing of the axial component to the origin.
  exact not_analyticOnNhd_of_axial_zero (convex_ball (0 : ℝ^3) R).isPreconnected
    (mem_ball_zero_iff.2 (hx₀norm.trans_lt hρR)) (Metric.mem_ball_self hR0)
    ((hheat t hT₁t ht x₀ hz hpl hKρ).mono fun x hx ↦
      (congrArg (fun v : ℝ^3 ↦ v 2) hx).trans (heatVelocity_axial _ _ _))
    (hval.trans_ne hpos.ne')

/-- **Late, the velocity is not analytic on a ball of fixed radius around the origin.** For
stage sequences with `ExteriorStages`, a strictly increasing schedule with `a₀ > 0` and every
`R > 0` there is `T < 1`, depending on `R`, such that, for `T < t < 1`, the compact velocity
built from the cut sums, as a function of `x`, is not analytic on the open ball of radius `R`
around the origin: the parabolic scale of `not_analyticOnNhd_ball_of_scale` falls below `R` as
`t ↑ 1` (`exists_time_of_sqrt_lt`). Their Section A.6 applies Remark 2.6 of Constantin,
Ignatova and Vicol to the flow of the paper in this form.

The statement is at viscosity one, for a family of velocities: every stage sequence with
`ExteriorStages` (the stages of the proof of Theorem 1.1 are one) and every strictly increasing
schedule with `a₀ > 0`. It is one step of the argument of Constantin, Ignatova and Vicol, not
their theorem, and it says nothing about the force. It does not exclude that the velocity is
analytic at the origin, or on a ball of radius at most `√(2 swirlThreshold) √(1 - t)`.

Why it matters: a force that is real-analytic in space, with bounds that are uniform on a time
interval, would make the velocity analytic in space on a fixed ball at the times inside the
interval (Kahane's theorem, which is not proved here). For these velocities that fails on every
ball around the origin once the time is late enough.
Proof idea: the corollary of `not_analyticOnNhd_ball_of_scale` for a fixed radius: by
`exists_time_of_sqrt_lt` the scale `√(2 swirlThreshold) √(1 - t)` is below `R` for `t < 1` close
to `1`. -/
@[answers analytic : family]
theorem not_analyticOnNhd_ball (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    (hmono : StrictMono a) (ha0 : 0 < a 0) {R : ℝ} (hR : 0 < R) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 →
      ¬ AnalyticOnNhd ℝ (fun x : ℝ^3 ↦ R3CompactCandidate.velocity
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, x))
        (Metric.ball (0 : ℝ^3) R) := by
  obtain ⟨T, hT, h⟩ := not_analyticOnNhd_ball_of_scale E hmono ha0
  exact exists_time_of_sqrt_lt hT h hR

end Exterior

end NavierStokes.AnalyticCore

namespace NavierStokesR3

open ProblemStatement ViscosityScaling
open NavierStokes
open NavierStokes.CylindricalResidual (frame)

/-! ## Fields with the properties of Theorem 1.1 -/

/-- **Analytic on a connected set means axisymmetric there.** For fields with
`RefinedProperties` there is `T < 1` such that, for every time `T < t < 1` and every preconnected
set `U` of `ℝ³` that contains the origin and is mapped into itself by every rotation `R_θ` about
the vertical axis: if `x ↦ u (t, x)` is analytic on `U`, then `u (t, R_θ x) = R_θ (u (t, x))` for
every `x` in `U` and every `θ`. This is `NavierStokes.AnalyticCore.frame_comm_of_analyticOnNhd`
with the core `‖x‖ < c √(1 - t)` of `RefinedProperties.core`.

The analyticity of the velocity is a hypothesis, not a consequence of a hypothesis on the
force, and for flows with the properties of Theorem 1.1 no instance of it is known. For the
fields that the proof of Theorem 1.1 builds it fails, once `t` is close enough to `1`, on every
ball around the origin of radius greater than a constant times `√(1 - t)`
(`NavierStokes.AnalyticCore.not_analyticOnNhd_ball_of_scale`). Inside the core the conclusion
is `RefinedProperties.core`. So the statement gives no new symmetry of these flows; it is the
step of Constantin, Ignatova and Vicol from the axisymmetric core to axisymmetry on a fixed
set, which they use in a proof by contradiction.

Why it matters: it states that step for the class of fields with `RefinedProperties`, to which
the flows of `NavierStokesR3.breakdown_refined` belong.
Proof idea: `NavierStokes.AnalyticCore.frame_comm_of_analyticOnNhd` at each late time, with the
positive radius `c √(1 - t)` of the core. -/
theorem RefinedProperties.frame_comm_of_analyticOnNhd {u f : VelocityField} {p : PressureField}
    (r : RefinedProperties u p f) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → ∀ U : Set ℝ^3, IsPreconnected U →
      (0 : ℝ^3) ∈ U → (∀ θ : ℝ, MapsTo (frame θ) U U) →
      AnalyticOnNhd ℝ (fun x : ℝ^3 ↦ u (t, x)) U →
      ∀ x ∈ U, ∀ θ : ℝ, u (t, frame θ x) = frame θ (u (t, x)) := by
  obtain ⟨c, hc, T, hT, hcore⟩ := r.core
  exact ⟨T, hT, fun t hTt ht U hU h0 hinv ha ↦
    AnalyticCore.frame_comm_of_analyticOnNhd ha hU h0 hinv
      (mul_pos hc (Real.sqrt_pos.2 (sub_pos.2 ht))) (hcore t hTt ht)⟩

/-- **The rescaling to viscosity `ν` and non-analyticity beyond the parabolic scale.** Let
`ν > 0`. If for `T < t < 1` the velocity `x ↦ u (t, x)` is not analytic on any open ball around
the origin of radius greater than `C √(1 - t)`, then for `T < t < 1` the velocity
`ViscosityScaling.scaledVelocity ν u` of the rescaling (10.22) is not analytic on any open ball
around the origin of radius greater than `C √(ν (1 - t))`: the rescaling dilates space by
`√ν`.

Why it matters: `NavierStokesR3.QuantitativeProperties.at_viscosity` uses it, so the failure of
analyticity beyond the parabolic scale is stated at every viscosity `ν > 0`.
Proof idea: the rescaled velocity is `x ↦ √ν u (t, x / √ν)`. If it were analytic on the ball of
radius `R`, then by `AnalyticCore.analyticOnNhd_ball_of_dilation` the velocity `u (t, ·)` would be
analytic on the ball of radius `R / √ν`, which is greater than `C √(1 - t)`. -/
theorem not_analyticOnNhd_ball_scaled {u : VelocityField} {ν : ℝ} (hν : 0 < ν) {C T : ℝ}
    (h : ∀ t : ℝ, T < t → t < 1 → ∀ R : ℝ, C * Real.sqrt (1 - t) < R →
      ¬ AnalyticOnNhd ℝ (fun x : ℝ^3 ↦ u (t, x)) (Metric.ball (0 : ℝ^3) R))
    {t : ℝ} (hTt : T < t) (ht : t < 1) {R : ℝ} (hR : C * Real.sqrt (ν * (1 - t)) < R) :
    ¬ AnalyticOnNhd ℝ (fun x : ℝ^3 ↦ scaledVelocity ν u (t, x)) (Metric.ball (0 : ℝ^3) R) := by
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  refine fun han ↦ h t hTt ht ((Real.sqrt ν)⁻¹ * R) ?_
    (AnalyticCore.analyticOnNhd_ball_of_dilation (v := fun y : ℝ^3 ↦ u (t, y))
      (a := Real.sqrt ν) (b := (Real.sqrt ν)⁻¹) hs.ne' (inv_pos.2 hs) han)
  rw [lt_inv_mul_iff₀ hs]
  calc Real.sqrt ν * (C * Real.sqrt (1 - t)) = C * (Real.sqrt ν * Real.sqrt (1 - t)) := by ring
    _ = C * Real.sqrt (ν * (1 - t)) := by rw [Real.sqrt_mul hν.le]
    _ < R := hR

end NavierStokesR3
