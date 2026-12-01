/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Quantitative.Theorem
import Questions.NavierStokes

/-!
# The blowup read in the heat exterior

## Motivation

Where, apart from the origin, can the blowup rate be read, and does this reading need the
corrections of the construction? The velocity of the forced Navier–Stokes blowup of the default
library (`NavierStokesR3.breakdown`) is a base flow plus corrections. Let `r` be the distance
from the axis, `s = r² / 2`, `q` the similarity scale (`q = 1 - t` on the plane `z = 0`) and
`X = s / q` the radial similarity variable. Near the singular point the corrections vanish
where `X` is outside the active annulus `[X_a, X_b]`, and beyond an exterior radius the base
flow is a heat swirl: a rotation about the axis with speed `C s^(-(1/2 + h)) H(2 (1 - t) / s)`,
where `H` is the heat factor `RadialHeatProfile.profile (1 + h)` and `C > 0` a constant of the
profile. Lei and Ren read the blowup of their flow in this region: on a curve `z = 0`,
`s = X (1 - t)`, with a fixed `X` beyond the onset of their heat exterior, the speed is
`c (1 - t)^(-(1/2 + h))` with a constant `c > 0` (their exponent `(1 + δ) / 2` is `1/2 + h`
here). The statements of this file on the heat form require
`X > swirlThreshold = e^(1/5) X_b`; the equalities with the base flow require only `X` outside
`[X_a, X_b]`. The default library reads the blowup at the origin, where its base velocity is
`j (1 - t)^(-(1/2 + h)) e_z` (`NavierStokes.AnnularSlowBase.origin`, `axis_tendsto`); for the
compact velocity this is `NavierStokes.CriticalNorms.exists_velocity_origin`, in
`NavierStokes/Quantitative`.

This file proves the reading in the heat exterior for the compact fields built from the stages
of the default library, for every strictly increasing schedule of cutoff scales with `a₀ > 0`:
the exact speed on these curves, with the constant `c = C X^(-(1/2 + h)) H(2 / X)`; on a small
cylinder around the singular point, the equality of the velocity and the pressure with the base
fields where `X` is outside `[X_a, X_b]`, and with the heat swirl and its pressure where
`X > swirlThreshold`; the rescaling to a viscosity `ν > 0`; and a form of
`NavierStokesR3.breakdown_quantitative` that contains both readings of the speed
`(1 - t)^(-(1/2 + h))`.

The module belongs to question `truncation` (Hou's fourth question, thought experiment
`truncate-cycles`): what is left of the blowup when the construction is cut off. The reading in
the heat exterior uses no correction. It holds for every sequence of stages whose corrections
vanish off the active annulus (`SelectedExteriorPrefix.ExteriorStages`), and the stages cut
after finitely many correction cycles are such a sequence
(`NavierStokes.TruncatedFlow.exteriorStages_truncate`). So this part of the blowup is left
after the cut. The last theorem of the module, for the complete flows of the quantitative
theorem, cuts nothing: it is tagged for question `zoom` (Hou's fifth question, thought
experiment `zoom`), what is seen near the singular point.

## The idea

Near the singular point, at late times, the three cutoffs of the construction are inactive: the
time cutoff, the spatial cutoff and the cutoff of the base term. Off the active annulus every
correction stage vanishes, so the compact fields are the base fields there. Beyond the exterior
radius the base flow is a heat swirl, an explicit rotation about the axis whose speed is a power
of the distance from the axis times the heat factor. On a curve along which the similarity
variable is a constant the argument of the heat factor is constant, so the speed is a constant
times `(1 - t)^(-(1/2 + h))`, exactly. A time close to one puts the points of the curve into the
region where the cutoffs are inactive. The rescaling to a viscosity maps a circle to a circle
and multiplies the speed by the square root of the viscosity.

## Main results

Besides lemmas on the heat swirl for arbitrary constants, on arbitrary fields and on the
profile alone, three kinds of statements about the flow occur. A statement for a **family** holds
for arbitrary stage sequences `A`, `D`, `P` with
`SelectedExteriorPrefix.ExteriorStages B Nr A D P` and a schedule `a` of cutoff scales: any
schedule in the pointwise statements for the pressure, a strictly increasing one in those for
the velocity, and a strictly increasing one with `a₀ > 0` where a time `T` or a radius `ε` is
existential. The stages of the construction are an instance
(`SelectedCandidateAssembly.exteriorStages`). A statement for the *named fields* is that
instance, for every strictly increasing schedule with `a₀ > 0`. The last statement is for the
flows of `NavierStokesR3.breakdown_quantitative`, one schedule for each lower bound and gap
function. The profile, and with it `h`, `C`, `j`, `X_a`, `X_b` and
`AnalyticCore.swirlThreshold`, is the profile `SelectedPrimary` of the construction in all of
them.

* **definition** `NavierStokes.LeiRen.HeatExterior.heatRateConstant`:
  `heatRateConstant C h X = C X^(-(1/2 + h)) H(2 / X)`, defined for all real `C`, `h`, `X`. For
  `C ≥ 0`, `h > 0`, `X > 0` and `t < 1` it is the speed of the heat swirl with constant `C` and
  exponent `h` on the curve `s = X (1 - t)`, in units of `(1 - t)^(-(1/2 + h))`
  (`norm_heatVelocity_of_curve`).
* **definition** `NavierStokes.LeiRen.HeatExterior.rateConstant`: `rateConstant X` is
  `heatRateConstant` for the heat normalization and the exponent of the profile of the
  construction. It is positive for `X > 0` (`rateConstant_pos`).
* **family** `NavierStokes.LeiRen.HeatExterior.norm_heatVelocity`: the speed of the heat swirl
  `BaseExterior.heatVelocity C h` off the axis, for all real `C`, `h` and `t`.
  `NavierStokes.LeiRen.HeatExterior.norm_heatVelocity_of_nonneg`: without absolute values, for
  `C ≥ 0`, `h > 0`, `t ≤ 1` and `s > 0`.
  `NavierStokes.LeiRen.HeatExterior.norm_heatVelocity_of_curve`: on a curve `s = X (1 - t)`, for
  `C ≥ 0`, `h > 0`, `t < 1` and `X > 0`.
* **construction** `NavierStokes.LeiRen.HeatExterior.swirlThreshold_eq`:
  `AnalyticCore.swirlThreshold = e^(1/5) X_b`. The statements of the library on the heat form of
  the flow require `X` beyond this value, and so do the statements of this file; for
  `X_b < X ≤ e^(1/5) X_b` this file proves only the equality with the base flow (see "What stays
  open").
* **family** `NavierStokes.LeiRen.HeatExterior.norm_velocity_of_scale`: at a point where
  `AnalyticCore.eq_heat_of_scale` applies, the speed of the compact velocity is
  `C s^(-(1/2 + h)) H(2 (1 - t) / s)`.
* **family** `NavierStokes.LeiRen.HeatExterior.pressure_eq_base_of_scale`,
  `NavierStokes.LeiRen.HeatExterior.pressure_eq_heat_of_scale`: the compact pressure is the base
  pressure off the active annulus and the heat pressure beyond `swirlThreshold`, at the points
  where `CriticalNorms.velocity_eq_base_of_scale` and `AnalyticCore.eq_heat_of_scale` give the
  same for the velocity.
* **family** `NavierStokes.LeiRen.HeatExterior.exists_eq_heat_of_curve`: for
  `X > swirlThreshold` there is `T < 1` such that for `T < t < 1`, at every point of the plane
  `z = 0` with `s = X (1 - t)`, the compact velocity is the heat swirl and its norm is
  `rateConstant X · (1 - t)^(-(1/2 + h))`. This is at viscosity one, and `T` is existential.
* **family** `NavierStokes.LeiRen.HeatExterior.exists_cylinder`: there is `ε > 0` such that for
  `1 - ε < t < 1` and `‖x‖ < ε` the compact velocity and pressure are the base velocity and
  pressure where `X` is outside `[X_a, X_b]`, and the heat swirl and its pressure where
  `X > swirlThreshold`. This is at viscosity one, and there is no statement on the force.
* **general lemma** `NavierStokes.LeiRen.HeatExterior.scaledVelocity_of_circle` (arbitrary fields):
  the rescaling `NavierStokesR3.ViscosityScaling.scaledVelocity` to a viscosity `ν > 0` carries a
  statement on the circle `z = 0`, `s = s₀` to the circle `z = 0`, `s = ν s₀` and multiplies the
  speed by `√ν`.
* **family** `NavierStokes.LeiRen.HeatExterior.exists_eq_heat_of_curve_scaled`: for
  `X > swirlThreshold` there is `T < 1` such that for every viscosity `ν > 0` and `T < t < 1`
  the rescaled velocity is the rescaled heat swirl, of norm
  `√ν · rateConstant X · (1 - t)^(-(1/2 + h))`, at every point of the circle `z = 0`,
  `s = ν X (1 - t)`.
* **family** `NavierStokes.LeiRen.HeatExterior.exists_two_readings`: the same, and moreover the
  circle is not empty, the constants `√ν j` and `√ν · rateConstant X` are positive, and the
  rescaled velocity is `√ν j (1 - t)^(-(1/2 + h)) e_z` at the origin.
* **family** `NavierStokes.LeiRen.HeatExterior.exists_fields_eq_heat_of_curve`,
  `NavierStokes.LeiRen.HeatExterior.exists_fields_cylinder`,
  `NavierStokes.LeiRen.HeatExterior.exists_scheduleVelocity_two_readings`: the named fields, for
  every strictly increasing schedule with `a₀ > 0`. `exists_fields_eq_heat_of_curve` is
  `exists_eq_heat_of_curve` and `exists_fields_cylinder` is `exists_cylinder` for
  `StageWindow.velocity B N0 hN a` and `StageWindow.pressure B N0 hN a`, both at viscosity one;
  `exists_scheduleVelocity_two_readings` is `exists_two_readings` for
  `NavierStokesR3.scheduleVelocity ν a`, for every viscosity `ν > 0`.
* **construction** `NavierStokes.LeiRen.HeatExterior.breakdown_quantitative_exterior`: the
  statement of `NavierStokesR3.breakdown_quantitative` with one more clause for the same
  flows: for every `X > swirlThreshold` there is `T < 1` such that for every viscosity `ν > 0`
  and `T < t < 1` the velocity is `√ν j (1 - t)^(-(1/2 + h)) e_z` at the origin, and at every
  point of the circle `z = 0`, `s = ν X (1 - t)`, which is not empty, it is the rescaled heat
  swirl, of norm `√ν · rateConstant X · (1 - t)^(-(1/2 + h))`. The schedule is existential, one
  for each lower bound and gap function; the statement is about points, not about a supremum
  norm.

## Relations

* For the velocity the module uses `NavierStokes.CriticalNorms.velocity_eq_base_of_scale`
  (the base flow off the annulus), `NavierStokes.AnalyticCore.eq_heat_of_scale` (the heat swirl
  beyond `swirlThreshold`) and `NavierStokes.CriticalNorms.exists_velocity_origin` (the value at
  the origin), all of `NavierStokes/Quantitative`, and
  `NavierStokes.AnnularSlowBase.exterior_fields_eq_heat` of the default library. New here are
  the norm of the heat swirl, the two equalities for the compact pressure, the curves, the
  cylinder and the rescaling.
* Inside the module the statements form a chain of corollaries. `exists_eq_heat_of_curve` gives
  `exists_eq_heat_of_curve_scaled` by `scaledVelocity_of_circle`; with
  `NavierStokes.CriticalNorms.exists_velocity_origin` this gives `exists_two_readings`;
  `exists_scheduleVelocity_two_readings` is its instance for the stages of the construction;
  and `breakdown_quantitative_exterior` joins it with
  `NavierStokesR3.breakdown_quantitative`, for the same schedule. `exists_fields_cylinder` is
  the instance of `exists_cylinder`, and `exists_fields_eq_heat_of_curve` the instance of
  `exists_eq_heat_of_curve`, for the stages of the construction.
* `exists_eq_heat_of_curve` is the case of `NavierStokes.AnalyticCore.exists_eq_heat` at the
  points of the curve, with its plateau hypothesis discharged by the choice of `T`.
* The family contains the stage sums cut after finitely many correction cycles:
  `NavierStokes.TruncatedFlow.exteriorStages_truncate` gives `ExteriorStages` for the cut
  sequences of `NavierStokes.Quantitative.TruncatedFlow`. The instances of
  `exists_eq_heat_of_curve` and `exists_cylinder` for the cut flow are
  `NavierStokes.LeiRen.Relations.exists_truncated_eq_heat_of_curve` and
  `NavierStokes.LeiRen.Relations.exists_truncated_cylinder`.
* Used later: `NavierStokes.SelfSimilar.fields_axis_selfSimilarOn`,
  `NavierStokes.SelfSimilar.fields_exterior_selfSimilarOn`,
  `NavierStokes.SelfSimilar.fields_length_exponent` and
  `NavierStokes.SelfSimilar.AnisotropicZoom.exists_norm_dilate_fields_sub_le` use
  `exists_fields_cylinder`. `NavierStokes.SelfSimilar.swirlThreshold_lt` and
  `NavierStokes.SelfSimilar.limitProfile_eq_heatProfile` use `swirlThreshold_eq`.
  `NavierStokes.Precision.Depth.origin_cut` uses `mem_exteriorDomain_of_scale`.

## What stays open

* No new statement about a supremum norm. The statements give points and the exact speed
  there. The lower bound `c (1 - t)^(-(1/2 + h))` for the `L^∞` norm of the velocity, the form
  of the statement of Lei and Ren, is in `NavierStokes/Quantitative`, not in the default
  library, from the reading near the axis: the property `concentrates` of
  `NavierStokesR3.QuantitativeProperties` with
  `NavierStokes.CriticalNorms.Concentrates.eLpNorm_ge` at `p = ∞`. No upper bound for the
  supremum is proved anywhere, so the exponent `1/2 + h` is a lower bound for the blowup rate
  of the `L^∞` norm, and the exact growth at the points of the statements.
* The heat form of the flow for `X_b < X ≤ e^(1/5) X_b`. There this file proves only the
  equality with the base flow: the exterior radius of the library is `e³` times the heat switch
  (definition `BaseExterior.nominalExteriorRadius`, where this term is the maximum, see the
  proof of `nominalExteriorRadius_eq`), where the premise of
  `NavierStokes.PhysicalHeatCoordinates.editedAngular_eq_pure_heat` asks for `e^(14/5)` times
  the heat switch, which is `X_b`. Lei and Ren's background flow is the heat swirl from the
  right end of the annulus on.
* A comparison of `rateConstant X` with the axis amplitude `j`, and values for `h`, `C`, `j`,
  `X_b`: none of them is evaluated.
* The cylinder form at a viscosity other than one, in this module. For the velocity in the heat
  exterior `NavierStokes.SelfSimilar.scheduleVelocity_exterior_selfSimilarOn` has it at every
  viscosity `ν > 0`, in self-similar form.
* No new estimate for the force or the energy. `breakdown_quantitative_exterior` retains the
  clauses of `NavierStokesR3.breakdown_quantitative` on the force and the bounded energy. The
  finite dissipation in (1.15) of Lei and Ren is not a statement of this file; the default
  library has it for every candidate (`NavierStokesR3.CompactEnergy.candidate_energy_estimates`),
  hence for these fields.
* The times `T` and the radius `ε` are existential in the statements, and the time at which the
  value at the origin is reached is not computed (see the implementation notes).

## Implementation notes

The curves of the statements lie at the parabolic scale: their points tend to the origin as
`t ↑ 1`. The times `T` and the radius `ε` are existential in the statements. The proofs take
`T = max (3/4) (1 - min (min Q_Nr (1 / (2 a₀))) (1 / (64 X)))` in `exists_eq_heat_of_curve` and
`ε = min (δ / 2) (1 / 8)` with `δ = min Q_Nr (1 / (2 a₀))` in `exists_cylinder`, where `Q_Nr` is
the scale of the band `Nr` and `a₀` the first cutoff scale. Where the value at the origin
enters, the time is the larger of that `T` and the time of
`CriticalNorms.exists_velocity_origin`, which is existential there. No time depends on the
viscosity.

For the velocity, the equality with the base flow and with the heat swirl are
`NavierStokes.CriticalNorms.velocity_eq_base_of_scale` and
`NavierStokes.AnalyticCore.eq_heat_of_scale`. They hold at a point `(t, x)` with `3/4 ≤ t < 1`,
`x` on the plateau of the spatial cutoff (`x₀² + x₁² < 1/32`, `|x₂| < 1/8`), `q < Q_Nr` and
`2 a₀ q < 1`, where the time cutoff, the spatial cutoff and the cutoff of the base term are
inactive, and with `X` outside `[X_a, X_b]`, respectively `X > swirlThreshold`. Parts of what
follows exist for the fields of the construction: for its stage sums before the spatial and
the time cutoff, the pressure is the base pressure and the heat pressure in
`NavierStokes.LocalPotentialRebundle.pressure_eq_base` and
`NavierStokes.LocalPotentialRebundle.exterior`; and on the plane `z = 0` the compact velocity
is the heat swirl near every point of the plateau beyond `swirlThreshold` in
`NavierStokes.AnalyticCore.exists_eq_heat`. New here are the norm of the heat swirl, the two
equalities for the compact pressure of a family, the curves with a time `T` that also puts
their points on the plateau, and the cylinder, where `q < δ` follows from the equation
`q - z² q^(2h) = 1 - t` of the similarity scale (`physicalQ_lt_of_cylinder`).

In the docstrings, "Theorem 1.1" without an author is the theorem of the default library
(`NavierStokesR3.breakdown`), and "the properties of Theorem 1.1" are
`NavierStokesR3.ProblemStatement.CandidateProperties`; the theorem of Lei and Ren is cited with
their names.

## References

* Z. Lei and X. Ren, *Finite-Time Blowup for Navier–Stokes with Smooth Forcing, Part II:
  Residual Correction via Oscillatory Pulses*, arXiv:2611.06869. Theorem 1.1 (ii): on a
  cylinder around the singular point the velocity and the pressure are those of the background
  flow outside the active annulus, (1.14), and the force is flat there (no new statement on
  the force here). Theorem 1.1 (iii): the bounds (1.15) for the energy and the dissipation (no
  new statement here) and the lower bound (1.16) for the supremum of the speed, which their
  proof reads on a curve `z = 0`, `r² / 2 = X (1 - t)` in the heat exterior.
-/

noncomputable section

namespace NavierStokes.LeiRen.HeatExterior

open ProblemStatement AxisymmetricFields CorrectionInitialization
open NavierStokesR3 (scheduleVelocity schedulePressure QuantitativeProperties)
open NavierStokesR3.ViscosityScaling (scaledVelocity)

/-! ## Points of space -/

/-- The angular vector `(-x₁, x₀, 0)` at a space-time point `(t, x)` has norm `√(2 s)`, the
distance of `x` from the axis, with `s = (x₀² + x₁²) / 2`. -/
theorem norm_angularVector (z : SpaceTime) :
    ‖BaseResidual.angularVector z‖ = Real.sqrt (2 * radialEnergy z.2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  congr 1
  simp [BaseResidual.angularVector, coordinateVector, radialEnergy]
  ring

/-- The square of the norm of a point `x` of `ℝ³` is `2 s + x₂²`, with
`s = (x₀² + x₁²) / 2`. -/
theorem norm_sq_eq_radialEnergy (x : ℝ^3) : ‖x‖ ^ 2 = 2 * radialEnergy x + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, radialEnergy]
  ring

/-- The variable `s = (x₀² + x₁²) / 2` is homogeneous of degree two. -/
theorem radialEnergy_smul (c : ℝ) (x : ℝ^3) : radialEnergy (c • x) = c ^ 2 * radialEnergy x := by
  simp only [radialEnergy, PiLp.smul_apply, smul_eq_mul]
  ring

/-- For every `s ≥ 0` the plane `x₂ = 0` has a point with `(x₀² + x₁²) / 2 = s`, for example
`(√(2 s), 0, 0)`: the circles of the statements below are not empty. -/
theorem exists_radialEnergy_eq {s : ℝ} (hs : 0 ≤ s) :
    ∃ x : ℝ^3, x 2 = 0 ∧ radialEnergy x = s := by
  refine ⟨AxisymmetricResidual.pack (Real.sqrt (2 * s)) 0 0,
    AxisymmetricResidual.pack_two _ _ _, ?_⟩
  simp only [radialEnergy, AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one]
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- **The similarity scale on a cylinder around the singular point.** Let `0 < h < 1/2`,
`0 < δ ≤ 1` and `ε = min (δ / 2) (1 / 8)`. At every point `(t, x)` with `1 - ε < t < 1` and
`‖x‖ < ε` the time is at least `3/4`, the point `x` lies on the plateau of the spatial cutoff,
and the similarity scale `q` is below `δ`: `q` is the positive root of `q - z² q^(2h) = 1 - t`,
and at `q = δ` the left side is at least `3 δ / 4`, more than `1 - t`. -/
theorem physicalQ_lt_of_cylinder {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) {t : ℝ} (ht1 : 1 - min (δ / 2) (1 / 8) < t) (ht : t < 1) {x : ℝ^3}
    (hx : ‖x‖ < min (δ / 2) (1 / 8)) :
    3 / 4 ≤ t ∧ x ∈ SpatialLocalization.plateau ∧ PhysicalWaveSum.physicalQ h (t, x) < δ := by
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hxδ : ‖x‖ < δ / 2 := hx.trans_le (min_le_left _ _)
  have hx8 : ‖x‖ < 1 / 8 := hx.trans_le (min_le_right _ _)
  have hτδ : 1 - t < δ / 2 := by
    have h1 := min_le_left (δ / 2) (1 / 8 : ℝ)
    linarith
  have ht34 : 3 / 4 ≤ t := by
    have h1 := min_le_right (δ / 2) (1 / 8 : ℝ)
    linarith
  have hn := norm_sq_eq_radialEnergy x
  have hre := radialEnergy_nonneg x
  have hnn := norm_nonneg x
  refine ⟨ht34, ?_, ?_⟩
  · have h1 : ‖x‖ ^ 2 < 1 / 64 := by nlinarith
    refine ⟨?_, abs_lt_of_sq_lt_sq (b := 1 / 8) (by norm_num; linarith) (by norm_num)⟩
    change x 0 ^ 2 + x 1 ^ 2 < 1 / 32
    have h2 : radialEnergy x = (x 0 ^ 2 + x 1 ^ 2) / 2 := rfl
    nlinarith [sq_nonneg (x 2)]
  · have hpow : δ ^ (2 * h) ≤ 1 := Real.rpow_le_one hδ0.le hδ1 (by linarith)
    have h1 : ‖x‖ ^ 2 ≤ (δ / 2) ^ 2 := pow_le_pow_left₀ hnn hxδ.le 2
    have h2 : (δ / 2) ^ 2 ≤ δ / 4 := by nlinarith
    have h3 : x 2 ^ 2 * δ ^ (2 * h) ≤ x 2 ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
    have hf : 1 - t < SimilarityCoordinates.forwardScalar (2 * h) (x 2) δ := by
      unfold SimilarityCoordinates.forwardScalar
      linarith
    change SimilarityCoordinates.coordinateQ (2 * h) (1 - t, x 2) < δ
    exact ModulatedExterior.coordinateQ_lt_of_forward_lt (by linarith) (by linarith) hδ0 hτ hf

/-! ## The speed of the heat swirl -/

/-- The heat normalization `BaseExterior.nominalHeatNormalization W` of a nominal profile is
positive: it is the outgoing amplitude, which is positive, times a real power of the switch
radius, which is positive. -/
theorem nominalHeatNormalization_pos {F : OutgoingProfile.Profile}
    (W : NominalProfile.Witness F) : 0 < BaseExterior.nominalHeatNormalization W :=
  mul_pos (HeatTailEdit.outgoingAmplitude_pos F.data)
    (Real.rpow_pos_of_pos (BaseExterior.nominalHeatSwitch_pos W) _)

/-- **The speed of the heat swirl.** For all real `C`, `h`, `t` and every point `x` off the axis
(`s = (x₀² + x₁²) / 2 > 0`), the heat swirl `BaseExterior.heatVelocity C h` has norm
`|C| s^(-(1/2 + h)) |H(2 (1 - t) / s)|` at `(t, x)`, with `H = RadialHeatProfile.profile (1 + h)`.
The swirl is the coefficient `C s^(1/2 - (1 + h)) H(2 (1 - t) / s) / √(2 s)`
(`BaseExterior.heatCoefficient_eq`) times the angular vector, whose norm is `√(2 s)`. The value
does not depend on the axial coordinate `x₂`. For `t > 1` the identity holds, but `H` is taken
at a negative argument, where it is not the heat factor.

Why it matters: it turns the equality of the flow with the heat swirl into a formula for the
speed.
Proof idea: the swirl is its coefficient times the angular vector `(-x₁, x₀, 0)`, whose norm is
`√(2 s)` (`norm_angularVector`); the factor `√(2 s)` cancels. -/
theorem norm_heatVelocity (C h t : ℝ) {x : ℝ^3} (hs : 0 < radialEnergy x) :
    ‖BaseExterior.heatVelocity C h (t, x)‖ =
      |C| * radialEnergy x ^ (-(1 / 2 + h)) *
        |RadialHeatProfile.profile (1 + h) (2 * (1 - t) / radialEnergy x)| := by
  have hsq : 0 < Real.sqrt (2 * radialEnergy x) := Real.sqrt_pos.2 (by positivity)
  have hcoef : BaseExterior.heatCoefficient C h (profilePoint t x) =
      C * (radialEnergy x ^ (-(1 / 2 + h)) *
        RadialHeatProfile.profile (1 + h) (2 * (1 - t) / radialEnergy x)) /
          Real.sqrt (2 * radialEnergy x) := by
    rw [BaseExterior.heatCoefficient_eq]
    simp only [TerminalStress.physicalHeat, RadialHeatProfile.spatialProfile,
      RadialHeatProfile.spatialExponent, profilePoint]
    rw [show (1 : ℝ) / 2 - (1 + h) = -(1 / 2 + h) by ring]
  rw [BaseExterior.heatVelocity_eq_angularVector, norm_smul, norm_angularVector]
  change ‖BaseExterior.heatCoefficient C h (profilePoint t x)‖ *
    Real.sqrt (2 * radialEnergy x) = _
  rw [hcoef, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hsq,
    abs_of_pos (Real.rpow_pos_of_pos hs _), div_mul_cancel₀ _ hsq.ne', mul_assoc]

/-- **The speed of the heat swirl up to the singular time.** For `C ≥ 0`, `h > 0`, `t ≤ 1` and
a point `x` off the axis (`s = (x₀² + x₁²) / 2 > 0`), the heat swirl
`BaseExterior.heatVelocity C h` has norm `C s^(-(1/2 + h)) H(2 (1 - t) / s)` at `(t, x)`, with
`H = RadialHeatProfile.profile (1 + h)`: the heat factor is positive at arguments `≥ 0`.

Why it matters: up to the singular time the speed of the heat swirl is given without absolute
values, which is the form used for the flow.
Proof idea: `norm_heatVelocity`, with `C ≥ 0` and the positivity of the heat factor at the
argument `2 (1 - t) / s ≥ 0`. -/
theorem norm_heatVelocity_of_nonneg {C h t : ℝ} (hC : 0 ≤ C) (hh : 0 < h) (ht : t ≤ 1)
    {x : ℝ^3} (hs : 0 < radialEnergy x) :
    ‖BaseExterior.heatVelocity C h (t, x)‖ =
      C * radialEnergy x ^ (-(1 / 2 + h)) *
        RadialHeatProfile.profile (1 + h) (2 * (1 - t) / radialEnergy x) := by
  rw [norm_heatVelocity C h t hs, abs_of_nonneg hC, abs_of_pos (RadialHeatProfile.profile_pos
    (by linarith) (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 ht)) hs.le))]

/-- The number `C X^(-(1/2 + h)) H(2 / X)` with `H = RadialHeatProfile.profile (1 + h)`, defined
for all real `C`, `h`, `X`. For `C ≥ 0`, `h > 0`, `X > 0` and `t < 1` it is the speed of the heat
swirl with constant `C` and exponent `h` on the curve `r² / 2 = X (1 - t)`, in units of
`(1 - t)^(-(1/2 + h))` (`norm_heatVelocity_of_curve`). -/
def heatRateConstant (C h X : ℝ) : ℝ :=
  C * X ^ (-(1 / 2 + h)) * RadialHeatProfile.profile (1 + h) (2 / X)

/-- The constant `heatRateConstant C h X` is positive for `C > 0`, `h > 0` and `X > 0`. -/
theorem heatRateConstant_pos {C h X : ℝ} (hC : 0 < C) (hh : 0 < h) (hX : 0 < X) :
    0 < heatRateConstant C h X :=
  mul_pos (mul_pos hC (Real.rpow_pos_of_pos hX _))
    (RadialHeatProfile.profile_pos (by linarith) (div_nonneg zero_le_two hX.le))

/-- **The speed of the heat swirl on a curve `r² / 2 = X (1 - t)`.** For `C ≥ 0`, `h > 0`,
`X > 0`, `t < 1` and every point `x` with `(x₀² + x₁²) / 2 = X (1 - t)`, whatever its axial
coordinate, the heat swirl `BaseExterior.heatVelocity C h` has norm
`heatRateConstant C h X · (1 - t)^(-(1/2 + h))` at `(t, x)`.

Why it matters: on these curves the speed of the heat swirl is exactly a constant times
`(1 - t)^(-(1/2 + h))`, the blowup rate of the flow.
Proof idea: insert `s = X (1 - t)` into `norm_heatVelocity_of_nonneg`; the argument of the heat
factor becomes `2 / X`, and `s^(-(1/2 + h))` splits into the powers of `X` and of `1 - t`. -/
theorem norm_heatVelocity_of_curve {C h t X : ℝ} (hC : 0 ≤ C) (hh : 0 < h) (ht : t < 1)
    (hX : 0 < X) {x : ℝ^3} (hs : radialEnergy x = X * (1 - t)) :
    ‖BaseExterior.heatVelocity C h (t, x)‖ =
      heatRateConstant C h X * (1 - t) ^ (-(1 / 2 + h)) := by
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hpos : 0 < radialEnergy x := by
    rw [hs]
    exact mul_pos hX hτ
  rw [norm_heatVelocity_of_nonneg hC hh ht.le hpos, hs, Real.mul_rpow hX.le hτ.le,
    mul_div_mul_right _ _ hτ.ne', heatRateConstant]
  ring

/-! ## The rescaling to a viscosity -/

/-- The norm of the field `scaledVelocity ν u`, for every real `ν`: the field at `x` is `√ν`
times `u` at `x / √ν`. It is the rescaling to the viscosity `ν` when `ν > 0`. -/
theorem norm_scaledVelocity (ν : ℝ) (u : VelocityField) (t : ℝ) (x : ℝ^3) :
    ‖scaledVelocity ν u (t, x)‖ = Real.sqrt ν * ‖u (t, (Real.sqrt ν)⁻¹ • x)‖ := by
  change ‖Real.sqrt ν • u (t, (Real.sqrt ν)⁻¹ • x)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ν)]

/-- **The rescaling to a viscosity `ν` on a circle.** For arbitrary velocity fields `u` and `w`,
`ν > 0`, a time `t` and real numbers `s`, `c`: if at every point `y` of the plane `y₂ = 0` with
`(y₀² + y₁²) / 2 = s` the velocity `u (t, y)` equals `w (t, y)` and has norm `c`, then at every
point `x` of the plane `x₂ = 0` with `(x₀² + x₁²) / 2 = ν s` the rescaled velocity
`NavierStokesR3.ViscosityScaling.scaledVelocity ν u` equals `scaledVelocity ν w` at `(t, x)` and
has norm `√ν c`. The dilation `x ↦ x / √ν` maps the second circle into the first.

Why it matters: a reading of the speed on a circle at viscosity one becomes a reading at every
viscosity, on a circle whose radius is larger by the factor `√ν`.
Proof idea: the rescaled field at `x` is `√ν` times the field at `x / √ν`, and `s` is
homogeneous of degree two (`radialEnergy_smul`). -/
theorem scaledVelocity_of_circle {u w : VelocityField} {ν : ℝ} (hν : 0 < ν) {t s c : ℝ}
    (h : ∀ y : ℝ^3, y 2 = 0 → radialEnergy y = s → u (t, y) = w (t, y) ∧ ‖u (t, y)‖ = c)
    {x : ℝ^3} (hz : x 2 = 0) (hs : radialEnergy x = ν * s) :
    scaledVelocity ν u (t, x) = scaledVelocity ν w (t, x) ∧
      ‖scaledVelocity ν u (t, x)‖ = Real.sqrt ν * c := by
  have hz' : ((Real.sqrt ν)⁻¹ • x) 2 = 0 := by
    rw [PiLp.smul_apply, hz, smul_zero]
  have hs' : radialEnergy ((Real.sqrt ν)⁻¹ • x) = s := by
    rw [radialEnergy_smul, hs, inv_pow, Real.sq_sqrt hν.le, inv_mul_cancel_left₀ hν.ne']
  obtain ⟨heq, hnorm⟩ := h _ hz' hs'
  exact ⟨congrArg (fun v : ℝ^3 ↦ Real.sqrt ν • v) heq, by rw [norm_scaledVelocity, hnorm]⟩

/-! ## The exterior radius and the constant of the construction -/

/-- **The exterior radius of the base flow.** For every nominal profile `W`, the exterior radius
`BaseExterior.nominalExteriorRadius W`, beyond which the base flow is the heat swirl
(`AnnularSlowBase.exterior_fields_eq_heat`), is `e^(1/5)` times the right end
`NominalConeAssembly.activeRight W` of the active annulus: it is the largest of the outer
radius, the witness radius and `e³` times the heat switch; the first two are below the heat
switch, which is the witness radius times `e^(tailStart + 1/5)`; and the right end of the
annulus is the witness radius times `e^(tailStart + 3)`. -/
theorem nominalExteriorRadius_eq {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F) :
    BaseExterior.nominalExteriorRadius W =
      NominalConeAssembly.activeRight W * Real.exp (1 / 5) := by
  have hsw : BaseExterior.nominalHeatSwitch W =
      W.controls.radius * Real.exp (OutgoingTail.tailStart F.data + 1 / 5) :=
    OutgoingDilation.switchRadius_eq F W.controls.radius
  have hact : NominalConeAssembly.activeRight W =
      W.controls.radius * Real.exp (OutgoingTail.tailStart F.data + 3) := rfl
  have he : BaseExterior.nominalHeatSwitch W * Real.exp 3 =
      NominalConeAssembly.activeRight W * Real.exp (1 / 5) := by
    rw [hsw, hact, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have houter : AssembledSlowBase.nominalOuterX W < BaseExterior.nominalHeatSwitch W :=
    AssembledSlowBase.nominalOuterX_lt_switch W
  have hle : BaseExterior.nominalHeatSwitch W ≤ BaseExterior.nominalHeatSwitch W * Real.exp 3 :=
    le_mul_of_one_le_right (BaseExterior.nominalHeatSwitch_pos W).le
      (Real.one_le_exp (by norm_num))
  have hrad := AssembledSlowBase.nominalOuterX_gt_radius W
  unfold BaseExterior.nominalExteriorRadius
  rw [max_eq_right (by linarith : W.controls.radius ≤
    BaseExterior.nominalHeatSwitch W * Real.exp 3), max_eq_right (by linarith), he]

/-- **The swirl threshold is `e^(1/5) X_b`.** The value `AnalyticCore.swirlThreshold` of the
similarity variable beyond which the velocity is proved to be the heat swirl is `e^(1/5)` times
the right end `X_b` of the active annulus of the profile of the construction
(`nominalExteriorRadius_eq`). For `X_b < X ≤ e^(1/5) X_b` this file proves only the equality
with the base flow.

Why it matters: it says where the heat form of the flow begins in the similarity variable, in
terms of the annulus: a factor `e^(1/5)` beyond its right end.
Proof idea: the threshold is the larger of `X_b` and the exterior radius of the base flow, and
the exterior radius is `e^(1/5) X_b` (`nominalExteriorRadius_eq`), which is at least `X_b`. -/
@[answers truncation : construction]
theorem swirlThreshold_eq : AnalyticCore.swirlThreshold =
    NominalConeAssembly.activeRight SelectedPrimary.nominal * Real.exp (1 / 5) := by
  have hR := LeadingStressWeights.activeRight_pos SelectedPrimary.nominal
  unfold AnalyticCore.swirlThreshold
  rw [nominalExteriorRadius_eq]
  exact max_eq_right (le_mul_of_one_le_right hR.le (Real.one_le_exp (by norm_num)))

/-- The constant of the speed read on the curve `z = 0`, `r² / 2 = X (1 - t)` of the heat
exterior, for the profile of the construction:
`rateConstant X = C X^(-(1/2 + h)) H(2 / X)` with the heat normalization
`C = BaseExterior.nominalHeatNormalization SelectedPrimary.nominal`, the exponent
`h = SelectedPrimary.h` and the heat factor `H = RadialHeatProfile.profile (1 + h)`. It depends
only on the profile and on `X`; it is not evaluated. -/
def rateConstant (X : ℝ) : ℝ :=
  heatRateConstant (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
    SelectedPrimary.h X

/-- The constant `rateConstant X` is positive for `X > 0`.

Why it matters: the speed read on the curves of the heat exterior does blow up, with a positive
constant in front of `(1 - t)^(-(1/2 + h))`.
Proof idea: the heat normalization of the profile is positive, and so is the heat factor at a
positive argument (`heatRateConstant_pos`). -/
theorem rateConstant_pos {X : ℝ} (hX : 0 < X) : 0 < rateConstant X :=
  heatRateConstant_pos (nominalHeatNormalization_pos SelectedPrimary.nominal)
    SelectedPrimary.outgoing.data.h_pos hX

/-! ## Stage sums: points off the active annulus -/

/-- For the profile of the construction and every band `Nr` (no stages enter): a point `(t, x)`
with `t < 1`, similarity scale `q < Q_Nr` and `r² / 2 < X_a q` or `X_b q < r² / 2` lies in the
exterior domain `SelectedExteriorPrefix.exteriorDomain Nr`: its similarity variable
`r² / (2 q)` is outside the active annulus `[X_a, X_b]`. -/
theorem mem_exteriorDomain_of_scale {Nr : ℕ} {t : ℝ} {x : ℝ^3} (ht : t < 1)
    (hQ : PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < ChartScales.Q Nr)
    (hX : radialEnergy x < NominalConeAssembly.activeLeft SelectedPrimary.nominal *
        PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) ∨
      NominalConeAssembly.activeRight SelectedPrimary.nominal *
        PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < radialEnergy x) :
    ((t, x) : SpaceTime) ∈ SelectedExteriorPrefix.exteriorDomain Nr := by
  have hqpos : 0 < PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) :=
    PhysicalWaveSum.physicalQ_pos SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half (w := (t, x)) ht
  refine SelectedExteriorPrefix.mem_exteriorDomain.2 ⟨ht, hQ, fun hact ↦ ?_⟩
  have hchart : (SlowBorelBase.cartesianChart SelectedPrimary.h (t, x)).2.1 =
      radialEnergy x / PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) := rfl
  have hmem : (SlowBorelBase.cartesianChart SelectedPrimary.h (t, x)).2.1 ∈
      Set.Icc (NominalConeAssembly.activeLeft SelectedPrimary.nominal)
        (NominalConeAssembly.activeRight SelectedPrimary.nominal) := hact
  rw [hchart] at hmem
  have h1 := (le_div_iff₀ hqpos).1 hmem.1
  have h2 := (div_le_iff₀ hqpos).1 hmem.2
  rcases hX with h | h <;> linarith

/-- For every pressure field `p`: at a time `t ≥ 3/4` and a point `x` on the plateau of the
spatial cutoff, the compact pressure `R3CompactCandidate.pressure p` is `p`: the time switch and
the spatial cutoff are one there. -/
theorem pressure_eq_of_plateau (p : PressureField) {t : ℝ} {x : ℝ^3} (ht34 : 3 / 4 ≤ t)
    (hx : x ∈ SpatialLocalization.plateau) :
    R3CompactCandidate.pressure p (t, x) = p (t, x) := by
  have hcut : SpatialLocalization.cutPressure p (t, x) = p (t, x) :=
    (SpatialLocalization.cutPressure_eventuallyEq p (z := (t, x)) hx).self_of_nhds
  simp only [R3CompactCandidate.pressure, TimeLocalization.activatedPressure,
    SmoothCutoffs.timeSwitch_one_of_three_quarters_le ht34, one_mul, hcut]

section Stages

variable {B Nr : ℕ} {A D : ℕ → VelocityField} {P : ℕ → PressureField} {a : ℕ → ℕ}

/-- **The pressure sum off the active annulus.** Family: stage sequences with `ExteriorStages`
and any schedule `a`. At a point `w` of the exterior domain with `|a₀ q| < 1/2` the cut sum of
the pressure stages is the base pressure: the stages after the first vanish there, the first is
the base pressure, and its cutoff is one. For the stages of the construction at its budget and
threshold this is `LocalPotentialRebundle.pressure_eq_base`. -/
theorem pressureSum_eq_base (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    {w : SpaceTime} (hw : w ∈ SelectedExteriorPrefix.exteriorDomain Nr)
    (hsmall : |(a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h w| < 1 / 2) :
    SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ SelectedPrimary.h) P w =
      AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B w := by
  have hone : SmoothCutoffs.scaledCutoff (a 0 : ℝ)
      (PhysicalWaveSum.physicalQ SelectedPrimary.h w) = 1 :=
    (SmoothCutoffs.scaledCutoff_eventually_one hsmall).self_of_nhds
  have hzero : ∀ j : ℕ, j ≠ 0 → SolenoidalDiagonal.cutStage (fun j ↦ (a j : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h) P j w = 0 := by
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj
    have hk : P (k + 1) w = 0 := E.pressure_succ k hw
    simp only [SolenoidalDiagonal.cutStage, hk, smul_zero]
  have hsum : SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h) P w =
      SolenoidalDiagonal.cutStage (fun j ↦ (a j : ℝ))
        (PhysicalWaveSum.physicalQ SelectedPrimary.h) P 0 w := tsum_eq_single 0 hzero
  rw [hsum]
  simp only [SolenoidalDiagonal.cutStage, hone, one_smul]
  exact E.pressure_zero hw

/-- **The pressure off the active annulus, in terms of the similarity scale.** Family: stage
sequences with `ExteriorStages` and any schedule `a`. At a point `(t, x)` with `3/4 ≤ t < 1`,
`x` on the plateau of the spatial cutoff, `q < Q_Nr`, `2 a₀ q < 1`, and `r² / 2 < X_a q` or
`X_b q < r² / 2`, the compact pressure built from the cut sum is the base pressure. These are
the premises of `CriticalNorms.velocity_eq_base_of_scale`, which gives the same for the
velocity (for a strictly increasing schedule).

Why it matters: off the active annulus the pressure of the flow, and not only its velocity, is
that of the base flow. The field equality (1.14) of Lei and Ren is for both, and
`exists_cylinder` uses this statement for the pressure.
Proof idea: on the plateau at times `t ≥ 3/4` the compact pressure is the cut sum
(`pressure_eq_of_plateau`), and off the annulus the cut sum is the base pressure
(`pressureSum_eq_base`). -/
theorem pressure_eq_base_of_scale (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    {t : ℝ} {x : ℝ^3} (ht34 : 3 / 4 ≤ t) (ht : t < 1) (hx : x ∈ SpatialLocalization.plateau)
    (hQ : PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < ChartScales.Q Nr)
    (ha : 2 * (a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < 1)
    (hX : radialEnergy x < NominalConeAssembly.activeLeft SelectedPrimary.nominal *
        PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) ∨
      NominalConeAssembly.activeRight SelectedPrimary.nominal *
        PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < radialEnergy x) :
    R3CompactCandidate.pressure
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) P) (t, x) =
      AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B (t, x) := by
  have hqpos : 0 < PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) :=
    PhysicalWaveSum.physicalQ_pos SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half (w := (t, x)) ht
  rw [pressure_eq_of_plateau _ ht34 hx]
  refine pressureSum_eq_base E (mem_exteriorDomain_of_scale ht hQ hX) ?_
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hqpos.le)]
  linarith

/-- **Beyond the annulus and the exterior radius the pressure is the heat pressure.** Family:
stage sequences with `ExteriorStages` and any schedule `a`. At a point `(t, x)` with
`3/4 ≤ t < 1`, `x` on the plateau of the spatial cutoff, `q < Q_Nr`, `2 a₀ q < 1` and
`swirlThreshold · q < r² / 2`, the compact pressure built from the cut sum is the pressure
`BaseExterior.heatPressureField` of the heat swirl: it is the base pressure
(`pressure_eq_base_of_scale`), which is the heat pressure past the exterior radius
(`AnnularSlowBase.exterior_fields_eq_heat`). These are the premises on the point of
`AnalyticCore.eq_heat_of_scale`, which gives the heat swirl for the velocity and needs a
strictly increasing schedule in addition.

Why it matters: beyond the swirl threshold the pressure of the flow is the explicit pressure of
the heat swirl.
Proof idea: the compact pressure is the base pressure there (`pressure_eq_base_of_scale`), and
past the exterior radius the base pressure is the heat pressure. -/
theorem pressure_eq_heat_of_scale (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    {t : ℝ} {x : ℝ^3} (ht34 : 3 / 4 ≤ t) (ht : t < 1) (hx : x ∈ SpatialLocalization.plateau)
    (hQ : PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < ChartScales.Q Nr)
    (ha : 2 * (a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < 1)
    (hX : AnalyticCore.swirlThreshold * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) <
      radialEnergy x) :
    R3CompactCandidate.pressure
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) P) (t, x) =
      BaseExterior.heatPressureField
        (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal) SelectedPrimary.h
        (t, x) := by
  have hqpos : 0 < PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) :=
    PhysicalWaveSum.physicalQ_pos SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half (w := (t, x)) ht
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
  exact (pressure_eq_base_of_scale E ht34 ht hx hQ ha
    (Or.inr ((mul_le_mul_of_nonneg_right (le_max_left _ _) hqpos.le).trans_lt hX'))).trans
      ((AnnularSlowBase.exterior_fields_eq_heat SelectedPrimary.certificate
        SelectedPrimary.modulation SelectedPrimary.upper B).2 hext)

/-! ## Stage sums: the speed in the heat exterior -/

/-- **The speed in the heat exterior, at a point.** Family: stage sequences with
`ExteriorStages` and a strictly increasing schedule. At a point `(t, x)` with `3/4 ≤ t < 1`,
`x` on the plateau of the spatial cutoff, `q < Q_Nr`, `2 a₀ q < 1` and
`swirlThreshold · q < r² / 2` (the premises of `AnalyticCore.eq_heat_of_scale`), the compact
velocity built from the cut sums has norm `C s^(-(1/2 + h)) H(2 (1 - t) / s)`, with
`s = r² / 2`, the heat normalization `C` and the exponent `h` of the profile of the
construction, and `H = RadialHeatProfile.profile (1 + h)`. The point need not lie on the plane
`z = 0`.

Why it matters: it is the speed of the flow at every point of the heat exterior near the
singular point, not only on the curves of the plane `z = 0`.
Proof idea: the velocity is the heat swirl there (`AnalyticCore.eq_heat_of_scale`), and
`norm_heatVelocity_of_nonneg` gives its norm. -/
theorem norm_velocity_of_scale (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    (hmono : StrictMono a) {t : ℝ} {x : ℝ^3} (ht34 : 3 / 4 ≤ t) (ht : t < 1)
    (hx : x ∈ SpatialLocalization.plateau)
    (hQ : PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < ChartScales.Q Nr)
    (ha : 2 * (a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < 1)
    (hX : AnalyticCore.swirlThreshold * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) <
      radialEnergy x) :
    ‖R3CompactCandidate.velocity
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
        (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
          (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, x)‖ =
      BaseExterior.nominalHeatNormalization SelectedPrimary.nominal *
          radialEnergy x ^ (-(1 / 2 + SelectedPrimary.h)) *
        RadialHeatProfile.profile (1 + SelectedPrimary.h) (2 * (1 - t) / radialEnergy x) := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hqpos : 0 < PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) :=
    PhysicalWaveSum.physicalQ_pos hh SelectedPrimary.outgoing.data.h_lt_half (w := (t, x)) ht
  rw [AnalyticCore.eq_heat_of_scale E hmono ht34 ht hx hQ ha hX]
  exact norm_heatVelocity_of_nonneg (nominalHeatNormalization_pos _).le hh ht.le
    ((mul_pos AnalyticCore.swirlThreshold_pos hqpos).trans hX)

/-- **The heat swirl and its speed on the curves `z = 0`, `r² / 2 = X (1 - t)`.** Family: stage
sequences with `ExteriorStages` and a strictly increasing schedule with `a₀ > 0`. For every
`X > swirlThreshold` there is `T < 1` such that, for every time `T < t < 1` and every point `x`
of the plane `z = 0` with `r² / 2 = X (1 - t)`, the compact velocity built from the cut sums is
the heat swirl `BaseExterior.heatVelocity` at `(t, x)`, and its norm is
`rateConstant X · (1 - t)^(-(1/2 + h))`; the constant is positive (`rateConstant_pos`).

`T` is existential. The proof takes `T = max (3/4) (1 - min (min Q_Nr (1 / (2 a₀))) (1 / (64 X)))`:
on the plane `z = 0` the similarity scale is `1 - t`, which is then below `Q_Nr` and
`1 / (2 a₀)`, and `r² = 2 X (1 - t) < 1/32` puts `x` on the plateau of the spatial cutoff, so
`AnalyticCore.eq_heat_of_scale` applies. `T` depends on `Nr`, `a₀` and `X`, not on the point.
The equality with the heat swirl is the case of `AnalyticCore.exists_eq_heat` at the points of
the curve, with its plateau hypothesis discharged by the choice of `T`. This is the curve on
which Lei and Ren read the blowup in the proof of their Theorem 1.1 (iii).

Why it matters: the blowup rate `(1 - t)^(-(1/2 + h))` is attained exactly, with a positive
constant, on curves in a region where every correction vanishes. So this reading of the blowup
needs only the base flow, and it holds for every stage family with `ExteriorStages`, the stages
cut after finitely many correction cycles included.
Proof idea: on the plane `z = 0` the similarity scale is `1 - t`. For `t` close to `1` the point
lies on the plateau of the spatial cutoff and the cutoffs are inactive, so the velocity is the
heat swirl (`AnalyticCore.eq_heat_of_scale`), and `norm_heatVelocity_of_curve` gives the
speed. -/
@[answers truncation : family]
theorem exists_eq_heat_of_curve (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    (hmono : StrictMono a) (ha0 : 0 < a 0) {X : ℝ} (hX : AnalyticCore.swirlThreshold < X) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → ∀ x : ℝ^3, x 2 = 0 →
      radialEnergy x = X * (1 - t) →
      R3CompactCandidate.velocity
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, x) =
        BaseExterior.heatVelocity (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
          SelectedPrimary.h (t, x) ∧
      ‖R3CompactCandidate.velocity
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, x)‖ =
        rateConstant X * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h)) := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  have ha : (0 : ℝ) < a 0 := Nat.cast_pos.2 ha0
  have hX0 : 0 < X := AnalyticCore.swirlThreshold_pos.trans hX
  -- The time `T = max (3/4) (1 - ε)`: for `1 - t < ε` the three cutoffs are inactive.
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ,
    ε = min (min (ChartScales.Q Nr) (1 / (2 * (a 0 : ℝ)))) (1 / (64 * X)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact lt_min (lt_min (ChartScales.Q_pos Nr) (by positivity)) (by positivity)
  have hεQ : ε ≤ ChartScales.Q Nr := by
    rw [hε]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hεa : ε ≤ 1 / (2 * (a 0 : ℝ)) := by
    rw [hε]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hεX : ε ≤ 1 / (64 * X) := by
    rw [hε]
    exact min_le_right _ _
  refine ⟨max (3 / 4) (1 - ε), max_lt (by norm_num) (by linarith),
    fun t hT ht x hz hs ↦ ?_⟩
  have ht34 : 3 / 4 < t := (le_max_left _ _).trans_lt hT
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have htε : 1 - t < ε := by
    have h := (le_max_right (3 / 4 : ℝ) (1 - ε)).trans_lt hT
    linarith
  -- On the plane `z = 0` the similarity scale is `1 - t`.
  have hq : PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) = 1 - t :=
    StageWindow.physicalQ_of_plane hh hh1 ht hz
  -- The point lies on the plateau of the spatial cutoff: `r² = 2 X (1 - t) < 1/32`.
  have hpl : x ∈ SpatialLocalization.plateau := by
    refine ⟨?_, ?_⟩
    · change x 0 ^ 2 + x 1 ^ 2 < 1 / 32
      have h1 : radialEnergy x = (x 0 ^ 2 + x 1 ^ 2) / 2 := rfl
      have h2 := mul_lt_mul_of_pos_left (htε.trans_le hεX) hX0
      have h3 : X * (1 / (64 * X)) = 1 / 64 := by
        field_simp
      linarith
    · rw [hz, abs_zero]
      norm_num
  -- The similarity scale is below the scale of the band `Nr` and below `1 / (2 a₀)`.
  have hQ : PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < ChartScales.Q Nr := by
    rw [hq]
    exact htε.trans_le hεQ
  have ha2 : 2 * (a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < 1 := by
    rw [hq]
    have h4 := mul_lt_mul_of_pos_left (htε.trans_le hεa) ha
    have h5 : (a 0 : ℝ) * (1 / (2 * (a 0 : ℝ))) = 1 / 2 := by
      field_simp
    linarith
  -- The point lies beyond the swirl threshold, so the velocity is the heat swirl there.
  have hK : AnalyticCore.swirlThreshold * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) <
      radialEnergy x := by
    rw [hq, hs]
    exact mul_lt_mul_of_pos_right hX hτ
  have heq := AnalyticCore.eq_heat_of_scale E hmono ht34.le ht hpl hQ ha2 hK
  refine ⟨heq, ?_⟩
  rw [heq]
  exact norm_heatVelocity_of_curve (nominalHeatNormalization_pos _).le hh ht hX0 hs

/-- **The flow on a cylinder around the singular point.** Family: stage sequences with
`ExteriorStages` and a strictly increasing schedule with `a₀ > 0`. The hypothesis
`ExteriorStages` says that the corrections vanish off the annulus; this theorem removes the
three cutoffs on a cylinder. There is `ε > 0` such that
at every point `(t, x)` with `1 - ε < t < 1` and `‖x‖ < ε`, with `s = r² / 2` and `q` the
similarity scale at `(t, x)`:

* if `s < X_a q` or `X_b q < s`, that is, if the similarity variable `X = s / q` is outside the
  active annulus `[X_a, X_b]`, the compact velocity and the compact pressure built from the cut
  sums are the base velocity and the base pressure;
* if `swirlThreshold · q < s`, they are the heat swirl `BaseExterior.heatVelocity` and its
  pressure `BaseExterior.heatPressureField`, and the speed is
  `C s^(-(1/2 + h)) H(2 (1 - t) / s)`, with the heat normalization `C` and the exponent `h` of
  the profile and `H = RadialHeatProfile.profile (1 + h)`.

`ε` is existential. The proof takes `ε = min (δ / 2) (1 / 8)` with `δ = min Q_Nr (1 / (2 a₀))`
(`physicalQ_lt_of_cylinder`); it depends on `Nr` and `a₀` only. The second clause, and the case
`X_b q < s` of the first, concern the late part of the cylinder only: in the cylinder
`q ≥ 1 - t` and `s < ε² / 2`, so a point with `X_b q < s` has `1 - t < ε² / (2 X_b)`. At late
times the points of the curves of `exists_eq_heat_of_curve` are such points.

The first clause has the form of Theorem 1.1 (ii) of Lei and Ren, without its clause on the
force; `exists_fields_cylinder` is the instance for the fields of the construction. Their
cylinder is `‖x‖ < ε`, `1 - ε² < t < 1`; it lies in the cylinder here when `ε ≤ 1`, and the
`ε` of the proof is at most `1/8`. Their background flow is the heat swirl from the right end
of the annulus on; here the heat form is proved beyond `swirlThreshold = e^(1/5) X_b`
(`swirlThreshold_eq`).

Why it matters: on a full cylinder around the singular point the flow is known exactly outside
the active annulus: it is the base flow, and beyond the swirl threshold the heat swirl. This is
the form of the field equality (1.14) of Lei and Ren, Part II, Theorem 1.1 (ii), for the
compact fields of the default library at viscosity one. It holds for every stage family with
`ExteriorStages`, so also after a cut of the correction cycles.
Proof idea: in the cylinder the time is at least `3/4`, the point lies on the plateau of the
spatial cutoff and the similarity scale is below `min Q_Nr (1 / (2 a₀))`
(`physicalQ_lt_of_cylinder`). So the pointwise statements for the velocity and the pressure
apply. -/
@[answers truncation : family]
theorem exists_cylinder (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    (hmono : StrictMono a) (ha0 : 0 < a 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 1 - ε < t → t < 1 → ∀ x : ℝ^3, ‖x‖ < ε →
      (radialEnergy x < NominalConeAssembly.activeLeft SelectedPrimary.nominal *
            PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) ∨
          NominalConeAssembly.activeRight SelectedPrimary.nominal *
            PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < radialEnergy x →
        R3CompactCandidate.velocity
            (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
            (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, x) =
          AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (t, x) ∧
        R3CompactCandidate.pressure
            (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h) P) (t, x) =
          AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (t, x)) ∧
      (AnalyticCore.swirlThreshold * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) <
          radialEnergy x →
        R3CompactCandidate.velocity
            (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
            (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, x) =
          BaseExterior.heatVelocity
            (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
            SelectedPrimary.h (t, x) ∧
        R3CompactCandidate.pressure
            (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h) P) (t, x) =
          BaseExterior.heatPressureField
            (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
            SelectedPrimary.h (t, x) ∧
        ‖R3CompactCandidate.velocity
            (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
            (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h) D) (t, x)‖ =
          BaseExterior.nominalHeatNormalization SelectedPrimary.nominal *
              radialEnergy x ^ (-(1 / 2 + SelectedPrimary.h)) *
            RadialHeatProfile.profile (1 + SelectedPrimary.h)
              (2 * (1 - t) / radialEnergy x)) := by
  have ha : (0 : ℝ) < a 0 := Nat.cast_pos.2 ha0
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (ChartScales.Q Nr) (1 / (2 * (a 0 : ℝ))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min (ChartScales.Q_pos Nr) (by positivity)
  have hδQ : δ ≤ ChartScales.Q Nr := by
    rw [hδ]
    exact min_le_left _ _
  have hδa : δ ≤ 1 / (2 * (a 0 : ℝ)) := by
    rw [hδ]
    exact min_le_right _ _
  refine ⟨min (δ / 2) (1 / 8), lt_min (half_pos hδ0) (by norm_num), fun t ht1 ht x hx ↦ ?_⟩
  obtain ⟨ht34, hpl, hqδ⟩ := physicalQ_lt_of_cylinder SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half hδ0 (hδQ.trans (ChartScales.Q_le_one Nr)) ht1 ht hx
  have hQ : PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < ChartScales.Q Nr :=
    hqδ.trans_le hδQ
  have ha2 : 2 * (a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < 1 := by
    have h4 := mul_lt_mul_of_pos_left (hqδ.trans_le hδa) ha
    have h5 : (a 0 : ℝ) * (1 / (2 * (a 0 : ℝ))) = 1 / 2 := by
      field_simp
    linarith
  exact ⟨fun hX ↦ ⟨CriticalNorms.velocity_eq_base_of_scale E hmono ht34 ht hpl hQ ha2 hX,
      pressure_eq_base_of_scale E ht34 ht hpl hQ ha2 hX⟩,
    fun hX ↦ ⟨AnalyticCore.eq_heat_of_scale E hmono ht34 ht hpl hQ ha2 hX,
      pressure_eq_heat_of_scale E ht34 ht hpl hQ ha2 hX,
      norm_velocity_of_scale E hmono ht34 ht hpl hQ ha2 hX⟩⟩

/-! ## Stage sums at a viscosity -/

/-- **The heat exterior at a viscosity `ν`.** Family: stage sequences with `ExteriorStages` and
a strictly increasing schedule with `a₀ > 0`. For every `X > swirlThreshold` there is `T < 1`
such that, for every viscosity `ν > 0`, every time `T < t < 1` and every point `x` of the plane
`z = 0` with `r² / 2 = ν X (1 - t)`, the compact velocity rescaled to the viscosity `ν`
(`NavierStokesR3.ViscosityScaling.scaledVelocity ν`) is the rescaled heat swirl at `(t, x)`,
and its norm is `√ν · rateConstant X · (1 - t)^(-(1/2 + h))`. The rescaling maps the circle of
radius `√(2 ν X (1 - t))` to the circle of radius `√(2 X (1 - t))` of
`exists_eq_heat_of_curve` and multiplies the velocity by `√ν` (`scaledVelocity_of_circle`).
`T` is existential; it is the time of `exists_eq_heat_of_curve` and serves every viscosity.

Why it matters: the reading of the speed in the heat exterior holds at every viscosity, with
one time `T` for all of them.
Proof idea: `exists_eq_heat_of_curve` at viscosity one and `scaledVelocity_of_circle`. -/
theorem exists_eq_heat_of_curve_scaled (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    (hmono : StrictMono a) (ha0 : 0 < a 0) {X : ℝ} (hX : AnalyticCore.swirlThreshold < X) :
    ∃ T : ℝ, T < 1 ∧ ∀ ν : ℝ, 0 < ν → ∀ t : ℝ, T < t → t < 1 → ∀ x : ℝ^3, x 2 = 0 →
      radialEnergy x = ν * X * (1 - t) →
      scaledVelocity ν (R3CompactCandidate.velocity
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) D)) (t, x) =
        scaledVelocity ν (BaseExterior.heatVelocity
          (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
          SelectedPrimary.h) (t, x) ∧
      ‖scaledVelocity ν (R3CompactCandidate.velocity
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
          (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
            (PhysicalWaveSum.physicalQ SelectedPrimary.h) D)) (t, x)‖ =
        Real.sqrt ν * rateConstant X * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h)) := by
  obtain ⟨T, hT, h⟩ := exists_eq_heat_of_curve E hmono ha0 hX
  refine ⟨T, hT, fun ν hν t hTt ht x hz hs ↦ ?_⟩
  obtain ⟨heq, hnorm⟩ := scaledVelocity_of_circle hν (h t hTt ht) hz
    (hs.trans (mul_assoc _ _ _))
  exact ⟨heq, hnorm.trans (mul_assoc _ _ _).symm⟩

/-- **The speed read at the origin and on a circle of the heat exterior.** Family: stage
sequences with `ExteriorStages` and a strictly increasing schedule with `a₀ > 0`. For every
`X > swirlThreshold` there is `T < 1`
such that for every viscosity `ν > 0`, with `u` the compact velocity built from the cut sums
and rescaled to the viscosity `ν`, the constants `√ν j` and `√ν · rateConstant X` are positive
and for every time `T < t < 1`:

* at the origin, `u (t, 0) = √ν j (1 - t)^(-(1/2 + h)) e_z`, with `j` the axis amplitude of the
  profile (`CriticalNorms.exists_velocity_origin`);
* the circle `z = 0`, `r² / 2 = ν X (1 - t)` is not empty, and at every point `x` of it
  `u (t, x)` is the rescaled heat swirl and
  `‖u (t, x)‖ = √ν · rateConstant X · (1 - t)^(-(1/2 + h))` (`exists_eq_heat_of_curve_scaled`).

`T` is existential: it is the larger of the times of the two statements, and it serves every
viscosity. The positivity of the two constants and the fact that the circle is not empty do not
involve the flow; they are in the statement so that it can be read alone. The constants `j` and
`rateConstant X` are not compared.

Why it matters: the same rate `(1 - t)^(-(1/2 + h))` is attained at two places, at the origin
with an axial velocity and on a circle of the heat exterior with a rotation about the axis.
Proof idea: `exists_eq_heat_of_curve_scaled` for the circle and
`CriticalNorms.exists_velocity_origin` for the origin, after the larger of the two times. -/
theorem exists_two_readings (E : SelectedExteriorPrefix.ExteriorStages B Nr A D P)
    (hmono : StrictMono a) (ha0 : 0 < a 0) {X : ℝ} (hX : AnalyticCore.swirlThreshold < X) :
    ∃ T : ℝ, T < 1 ∧ ∀ ν : ℝ, 0 < ν →
      0 < Real.sqrt ν * SelectedPrimary.nominal.axis.j ∧
      0 < Real.sqrt ν * rateConstant X ∧
      ∀ t : ℝ, T < t → t < 1 →
        scaledVelocity ν (R3CompactCandidate.velocity
            (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
            (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
              (PhysicalWaveSum.physicalQ SelectedPrimary.h) D)) (t, 0) =
          (Real.sqrt ν * SelectedPrimary.nominal.axis.j *
            (1 - t) ^ (-(1 / 2 + SelectedPrimary.h))) • coordinateVector 2 ∧
        (∃ x : ℝ^3, x 2 = 0 ∧ radialEnergy x = ν * X * (1 - t)) ∧
        ∀ x : ℝ^3, x 2 = 0 → radialEnergy x = ν * X * (1 - t) →
          scaledVelocity ν (R3CompactCandidate.velocity
              (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
                (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
              (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
                (PhysicalWaveSum.physicalQ SelectedPrimary.h) D)) (t, x) =
            scaledVelocity ν (BaseExterior.heatVelocity
              (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
              SelectedPrimary.h) (t, x) ∧
          ‖scaledVelocity ν (R3CompactCandidate.velocity
              (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
                (PhysicalWaveSum.physicalQ SelectedPrimary.h) A)
              (SolenoidalDiagonal.potentialSum (fun j ↦ (a j : ℝ))
                (PhysicalWaveSum.physicalQ SelectedPrimary.h) D)) (t, x)‖ =
            Real.sqrt ν * rateConstant X * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h)) := by
  have hX0 : 0 < X := AnalyticCore.swirlThreshold_pos.trans hX
  obtain ⟨T₁, hT₁, hcurve⟩ := exists_eq_heat_of_curve_scaled E hmono ha0 hX
  obtain ⟨T₂, hT₂, horigin⟩ := CriticalNorms.exists_velocity_origin E hmono ha0
  refine ⟨max T₁ T₂, max_lt hT₁ hT₂, fun ν hν ↦
    ⟨mul_pos (Real.sqrt_pos.2 hν) SelectedPrimary.nominal.axis.small.j_pos,
      mul_pos (Real.sqrt_pos.2 hν) (rateConstant_pos hX0), fun t hT ht ↦
        ⟨?_, ?_, hcurve ν hν t ((le_max_left _ _).trans_lt hT) ht⟩⟩⟩
  · simp only [scaledVelocity, NavierStokesR3.ViscosityScaling.rescale, smul_zero,
      horigin t ((le_max_right _ _).trans_lt hT) ht, smul_smul, mul_assoc]
  · have hτ : 0 < 1 - t := sub_pos.2 ht
    exact exists_radialEnergy_eq (by positivity)

end Stages

/-! ## The named fields of the construction -/

section Fields

variable (B : ℕ) {N0 : ℕ} (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {a : ℕ → ℕ}

/-- **The heat exterior of the fields of a schedule, on the curves.** Named fields: the compact
velocity `StageWindow.velocity B N0 hN a` of the stages of the construction with budget `B` and
threshold `N0`, summed with a strictly increasing schedule `a` with `a₀ > 0` (for a
`GappedFlow.Schedule` or a `GappedFlow.Flow`, its fields `mono` and `pos 0`). For every
`X > swirlThreshold` there is `T < 1` such that, for every time `T < t < 1` and every point `x`
of the plane `z = 0` with `r² / 2 = X (1 - t)`, this velocity is the heat swirl at `(t, x)` and
its norm is `rateConstant X · (1 - t)^(-(1/2 + h))`. This is `exists_eq_heat_of_curve` for the
stages of the construction; `T` is existential, with the formula given there for
`Nr = SelectedCandidateConstruction.residualBand B N0`. -/
theorem exists_fields_eq_heat_of_curve (hmono : StrictMono a) (ha0 : 0 < a 0) {X : ℝ}
    (hX : AnalyticCore.swirlThreshold < X) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → ∀ x : ℝ^3, x 2 = 0 →
      radialEnergy x = X * (1 - t) →
      StageWindow.velocity B N0 hN a (t, x) =
        BaseExterior.heatVelocity (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
          SelectedPrimary.h (t, x) ∧
      ‖StageWindow.velocity B N0 hN a (t, x)‖ =
        rateConstant X * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h)) :=
  exists_eq_heat_of_curve (SelectedCandidateAssembly.exteriorStages B N0 hN) hmono ha0 hX

/-- **The fields of a schedule on a cylinder around the singular point.** Named fields: the
compact velocity `StageWindow.velocity B N0 hN a` and pressure `StageWindow.pressure B N0 hN a`
of the stages of the construction with budget `B` and threshold `N0`, summed with a strictly
increasing schedule `a` with `a₀ > 0`. There is `ε > 0` such that at every point `(t, x)` with
`1 - ε < t < 1` and `‖x‖ < ε`: if `r² / 2 < X_a q` or `X_b q < r² / 2`, the fields are the base
velocity and the base pressure; if `swirlThreshold · q < r² / 2`, they are the heat swirl and
its pressure, and the speed is `C s^(-(1/2 + h)) H(2 (1 - t) / s)` with `s = r² / 2`. This is
`exists_cylinder` for the stages of the construction. Its first clause has the form of the
equality (1.14) in Theorem 1.1 (ii) of Lei and Ren, here for the compact fields of the stages
of the construction, for every such schedule, at viscosity one; the statement on the force in
that theorem is not part of it. `ε` is
existential, with the formula given there for
`Nr = SelectedCandidateConstruction.residualBand B N0`.

Why it matters: this is the statement on the cylinder for the fields that the construction
builds, and it is the form that the modules on self-similarity use
(`NavierStokes.SelfSimilar.fields_axis_selfSimilarOn`,
`NavierStokes.SelfSimilar.fields_exterior_selfSimilarOn`).
Proof idea: `exists_cylinder` for the stages of the construction, which have `ExteriorStages`
(`SelectedCandidateAssembly.exteriorStages`). -/
theorem exists_fields_cylinder (hmono : StrictMono a) (ha0 : 0 < a 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 1 - ε < t → t < 1 → ∀ x : ℝ^3, ‖x‖ < ε →
      (radialEnergy x < NominalConeAssembly.activeLeft SelectedPrimary.nominal *
            PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) ∨
          NominalConeAssembly.activeRight SelectedPrimary.nominal *
            PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < radialEnergy x →
        StageWindow.velocity B N0 hN a (t, x) =
          AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (t, x) ∧
        StageWindow.pressure B N0 hN a (t, x) =
          AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (t, x)) ∧
      (AnalyticCore.swirlThreshold * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) <
          radialEnergy x →
        StageWindow.velocity B N0 hN a (t, x) =
          BaseExterior.heatVelocity
            (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
            SelectedPrimary.h (t, x) ∧
        StageWindow.pressure B N0 hN a (t, x) =
          BaseExterior.heatPressureField
            (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
            SelectedPrimary.h (t, x) ∧
        ‖StageWindow.velocity B N0 hN a (t, x)‖ =
          BaseExterior.nominalHeatNormalization SelectedPrimary.nominal *
              radialEnergy x ^ (-(1 / 2 + SelectedPrimary.h)) *
            RadialHeatProfile.profile (1 + SelectedPrimary.h)
              (2 * (1 - t) / radialEnergy x)) :=
  exists_cylinder (SelectedCandidateAssembly.exteriorStages B N0 hN) hmono ha0

end Fields

/-- **The speed read at the origin and on a circle, for the fields of a schedule.** Named
fields: the
velocity `u = NavierStokesR3.scheduleVelocity ν a` of the stages of the proof of Theorem 1.1,
summed with a strictly increasing schedule `a` with `a₀ > 0` and rescaled to a viscosity `ν`.
For every `X > swirlThreshold` there is `T < 1` such that for every `ν > 0` the constants `√ν j`
and `√ν · rateConstant X` are positive and for every time `T < t < 1`:

* `u (t, 0) = √ν j (1 - t)^(-(1/2 + h)) e_z`;
* the circle `z = 0`, `r² / 2 = ν X (1 - t)` is not empty, and at every point `x` of it
  `u (t, x)` is the rescaled heat swirl and
  `‖u (t, x)‖ = √ν · rateConstant X · (1 - t)^(-(1/2 + h))`.

This is `exists_two_readings` for the stages of the construction; `T` is existential and serves
every viscosity. No property of a force is used: the statement holds for every strictly
increasing schedule with `a₀ > 0`, whether or not the summation of the stages accepts it, that
is, whether or not the fields have the properties of Theorem 1.1 with some force.

Why it matters: it is the statement of the two readings for the named velocity of the
quantitative theorem, at every viscosity.
Proof idea: `exists_two_readings` for the stages of the construction
(`SelectedCandidateAssembly.exteriorStages`). -/
theorem exists_scheduleVelocity_two_readings {a : ℕ → ℕ} (hmono : StrictMono a)
    (ha0 : 0 < a 0) {X : ℝ} (hX : AnalyticCore.swirlThreshold < X) :
    ∃ T : ℝ, T < 1 ∧ ∀ ν : ℝ, 0 < ν →
      0 < Real.sqrt ν * SelectedPrimary.nominal.axis.j ∧
      0 < Real.sqrt ν * rateConstant X ∧
      ∀ t : ℝ, T < t → t < 1 →
        scheduleVelocity ν a (t, 0) =
          (Real.sqrt ν * SelectedPrimary.nominal.axis.j *
            (1 - t) ^ (-(1 / 2 + SelectedPrimary.h))) • coordinateVector 2 ∧
        (∃ x : ℝ^3, x 2 = 0 ∧ radialEnergy x = ν * X * (1 - t)) ∧
        ∀ x : ℝ^3, x 2 = 0 → radialEnergy x = ν * X * (1 - t) →
          scheduleVelocity ν a (t, x) =
            scaledVelocity ν (BaseExterior.heatVelocity
              (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
              SelectedPrimary.h) (t, x) ∧
          ‖scheduleVelocity ν a (t, x)‖ =
            Real.sqrt ν * rateConstant X * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h)) :=
  exists_two_readings (SelectedCandidateAssembly.exteriorStages _ _ _) hmono ha0 hX

/-- **Theorem 1.1 with the speed `(1 - t)^(-(1/2 + h))` read at the origin and on circles in
the heat exterior.** There is
a constant `C ≥ 1` such that for every natural number `lower` and every gap function `G` there
is a schedule `a` of cutoff scales with `lower ≤ a₀`, `G j (a_j) ≤ a_(j+1)` and
`3 a_j ≤ a_(j+1)` for every `j`, with the following two properties. For a viscosity `ν > 0` let
`u = NavierStokesR3.scheduleVelocity ν a` and `p = NavierStokesR3.schedulePressure ν a` be the
compact fields of the stages of the proof of Theorem 1.1, summed with `a` and rescaled to the
viscosity `ν`.

* For every `ν > 0`, some force gives `(u, p)` the properties of Theorem 1.1 at viscosity `ν`,
  and every force that does has no global smooth solution of bounded energy from rest and has
  `QuantitativeProperties ν a₀ C u p f`. This clause is the statement of
  `NavierStokesR3.breakdown_quantitative`. Both clauses are stated for the same schedule `a`.
* For every `X > swirlThreshold` there is `T < 1` such that for every `ν > 0` the constants
  `√ν j` and `√ν · rateConstant X` are positive and for every time `T < t < 1`:

  * at the origin, `u (t, 0) = √ν j (1 - t)^(-(1/2 + h)) e_z`;
  * the circle `z = 0`, `r² / 2 = ν X (1 - t)`, of radius `√(2 ν X (1 - t))` around the axis,
    is not empty, and at every point `x` of it `u (t, x)` is the heat swirl rescaled to the
    viscosity `ν`, and `‖u (t, x)‖ = √ν · rateConstant X · (1 - t)^(-(1/2 + h))`.

Here `h = SelectedPrimary.h` is the exponent and `j = SelectedPrimary.nominal.axis.j` the axis
amplitude of the profile of the construction, `swirlThreshold = e^(1/5) X_b` with `X_b` the
right end of its active annulus (`swirlThreshold_eq`), and
`rateConstant X = C_heat X^(-(1/2 + h)) H(2 / X)` with its heat normalization `C_heat` and the
heat factor `H`. So the speed `(1 - t)^(-(1/2 + h))` is attained with the constant `√ν j` at the
origin, where the velocity is axial, and with the constant `√ν · rateConstant X` on a circle in
the heat exterior, where the velocity is a rotation about the axis. The second reading is the
one in the proof of Theorem 1.1 (iii) of Lei and Ren, here for the named fields of the first
clause and as a statement about points. The value at the origin already follows from the first
clause (the properties `reynolds` and `refined.origin` of `QuantitativeProperties`); the
statement on the circle is the new part.

For each `lower` and `G` the statement gives one schedule, which is existential; that schedule
defines the fields for every viscosity `ν > 0`. `T` is existential; it may depend on `X` and
the schedule, and it serves every viscosity. The second
clause uses only that the schedule is strictly increasing with `a₀ > 0`
(`exists_scheduleVelocity_two_readings`); this follows from `3 a_j ≤ a_(j+1)` and `a₀ > 0`,
which is part of `QuantitativeProperties`. The second clause states no supremum norm (for the
`L^∞` norm see the property `concentrates` of `QuantitativeProperties` in the first clause),
the two constants are not compared, and no constant is evaluated.

Why it matters: the flows of the quantitative theorem come with the reading of the blowup rate
in the heat exterior, the place where Lei and Ren read it, in one statement and for the same
schedule.
Proof idea: take the schedule of `NavierStokesR3.breakdown_quantitative`. It is strictly
increasing with `a₀ > 0`, because `3 a_j ≤ a_(j+1)` and `a₀ > 0`, so
`exists_scheduleVelocity_two_readings` applies to it. -/
@[answers zoom : construction]
theorem breakdown_quantitative_exterior :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (lower : ℕ) (G : ℕ → ℕ → ℕ), ∃ a : ℕ → ℕ,
      lower ≤ a 0 ∧ (∀ j, G j (a j) ≤ a (j + 1)) ∧ (∀ j, 3 * a j ≤ a (j + 1)) ∧
      (∀ ν : ℝ, 0 < ν →
        (∃ (f : VelocityField) (K : Set ℝ^3),
          NavierStokesR3.ProblemStatement.CandidateProperties ν (scheduleVelocity ν a)
            (schedulePressure ν a) f K) ∧
        ∀ (f : VelocityField) (K : Set ℝ^3),
          NavierStokesR3.ProblemStatement.CandidateProperties ν (scheduleVelocity ν a)
            (schedulePressure ν a) f K →
          ¬ Nonempty (NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution ν f) ∧
          QuantitativeProperties ν (a 0) C (scheduleVelocity ν a) (schedulePressure ν a) f) ∧
      ∀ X : ℝ, AnalyticCore.swirlThreshold < X → ∃ T : ℝ, T < 1 ∧ ∀ ν : ℝ, 0 < ν →
        0 < Real.sqrt ν * SelectedPrimary.nominal.axis.j ∧
        0 < Real.sqrt ν * rateConstant X ∧
        ∀ t : ℝ, T < t → t < 1 →
          scheduleVelocity ν a (t, 0) =
            (Real.sqrt ν * SelectedPrimary.nominal.axis.j *
              (1 - t) ^ (-(1 / 2 + SelectedPrimary.h))) • coordinateVector 2 ∧
          (∃ x : ℝ^3, x 2 = 0 ∧ radialEnergy x = ν * X * (1 - t)) ∧
          ∀ x : ℝ^3, x 2 = 0 → radialEnergy x = ν * X * (1 - t) →
            scheduleVelocity ν a (t, x) =
              scaledVelocity ν (BaseExterior.heatVelocity
                (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
                SelectedPrimary.h) (t, x) ∧
            ‖scheduleVelocity ν a (t, x)‖ =
              Real.sqrt ν * rateConstant X * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h)) := by
  obtain ⟨C, hC, h⟩ := NavierStokesR3.breakdown_quantitative
  refine ⟨C, hC, fun lower G ↦ ?_⟩
  obtain ⟨a, hlower, hG, hgap, hall⟩ := h lower G
  -- The schedule is strictly increasing with `a₀ > 0`.
  have ha0 : 0 < a 0 := by
    obtain ⟨⟨f, K, hc⟩, hq⟩ := hall 1 one_pos
    exact (hq f K hc).2.large.1
  have hpos : ∀ j, 0 < a j := by
    intro j
    induction j with
    | zero => exact ha0
    | succ j ih =>
      have h3 := hgap j
      omega
  have hmono : StrictMono a := strictMono_nat_of_lt_succ fun j ↦ by
    have h3 := hgap j
    have h4 := hpos j
    omega
  exact ⟨a, hlower, hG, hgap, hall,
    fun X hX ↦ exists_scheduleVelocity_two_readings hmono ha0 hX⟩

end NavierStokes.LeiRen.HeatExterior

end
