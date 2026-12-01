/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.LeiRen.HeatExterior
import NavierStokes.LeiRen.LinearModel
import NavierStokes.LeiRen.RelativeStress
import NavierStokes.LeiRen.Scales
import NavierStokes.Quantitative.TruncatedFlow
import Questions.NavierStokes

/-!
# How the statements of this folder relate to each other and to earlier ones

## Motivation

Several statements of this folder are general forms of statements of the older folders, or have
instances there that the modules do not state. Which statements are cases of which? This module
answers with theorems, so that the relations are checked and not only described. It serves the
questions of the modules that it links: `truncation` (Hou's fourth question, thought experiment
`truncate-cycles`) for the heat exterior, `perturbation` (Hou's first question) for the linear
model and the complete stress, and `zoom` (Hou's fifth question) for the recorded choices of
Lei and Ren.

## The idea

Every theorem below is a short corollary; none contains a new estimate. The reading of the
blowup in the heat exterior holds for every sequence of stages whose corrections vanish off the
active annulus, and the stages cut after finitely many correction cycles are such a sequence, so
the reading holds for the cut flow. The scalar inequalities that the recorded choices of Lei and
Ren satisfy are the scalar hypotheses of the exit bound for the linear model, so the exit bound
holds at the recorded choices. The complete stress differs from its term of order zero by a
constant times `q ^ (2 h)` on the profile rectangle, and for `q ≤ 1` this is at most the same
constant times `q ^ h`, the rate of the older comparison. The quantitative theorem with the
reading in the heat exterior contains the quantitative theorem.

## Main results

* **family** `NavierStokes.LeiRen.Relations.exists_truncated_eq_heat_of_curve`: for the
  flow of the construction cut after `J` correction cycles, with every schedule of
  `NavierStokes.GappedFlow.Schedule`, and every `X > swirlThreshold` there is `T < 1` such that
  for `T < t < 1`, at every point of the plane `z = 0` with `r² / 2 = X (1 - t)`, the cut
  velocity is the heat swirl and its norm is `rateConstant X · (1 - t)^(-(1/2 + h))`. This is at
  viscosity one, and `T` is existential.
* **family** `NavierStokes.LeiRen.Relations.exists_truncated_cylinder`: for the same cut
  flow there is `ε > 0` such that for `1 - ε < t < 1` and `‖x‖ < ε` the cut velocity and
  pressure are the base velocity and pressure where the similarity variable is outside the
  active annulus, and the heat swirl and its pressure beyond `swirlThreshold`. This is at
  viscosity one, and there is no statement on the force.
* **family** `NavierStokes.LeiRen.Relations.three_lt_coneSize_of_choices`: for every record of
  the scalar constraints `NavierStokes.LeiRen.Scales.Choices`, every `0 < h ≤ 1/100`, the zero
  `η₀` of `H∗` and every axis pressure with the two pressure bounds of Lei and Ren, the linear
  model with the axis shift, the core scale and the normalization constant of the record has
  cone size above `3` at the exit radius of the record, for all `|η| ≤ 1`. It is a statement
  about the model, not about a nonlinear core.
* **family** `NavierStokes.LeiRen.Relations.exists_stress_value_sub_le`: for every base flow of
  the family there is `K ≥ 0` such that for `0 < q ≤ 1` and every point of the closed annulus
  `X_a ≤ X ≤ X_b`, `|η| ≤ 1`, the complete stress differs from the order-zero coefficient stress
  by at most `K q ^ h`. This is the clause for the value of
  `NavierStokes.StressComparison.exists_stress_sub_le`.

An `example` at the end checks that the statement of `NavierStokesR3.breakdown_quantitative`
is the statement of `NavierStokes.LeiRen.HeatExterior.breakdown_quantitative_exterior` without
its clause on the heat exterior. It is no second proof: the second theorem is proved from the
first.

## Relations

* `NavierStokes.LeiRen.HeatExterior.exists_eq_heat_of_curve` and
  `NavierStokes.LeiRen.HeatExterior.exists_cylinder` are stated for every sequence of stages
  with `SelectedExteriorPrefix.ExteriorStages`. `exists_truncated_eq_heat_of_curve` and
  `exists_truncated_cylinder` are their instances for the fields
  `NavierStokes.TruncatedFlow.velocity` and `NavierStokes.TruncatedFlow.pressure`, by
  `NavierStokes.TruncatedFlow.exteriorStages_truncate`. They stand beside
  `NavierStokes.TruncatedFlow.origin`, which reads the same rate at the origin of the cut flow.
* `three_lt_coneSize_of_choices` is
  `NavierStokes.LeiRen.LinearModel.three_lt_coneSize_of_pressureBounds` with the scalar
  hypotheses supplied by `NavierStokes.LeiRen.Scales.Choices.model_hypotheses`.
* `exists_stress_value_sub_le` follows from
  `NavierStokes.LeiRen.RelativeStress.exists_coefficient_sub_le`, which has the rate
  `q ^ (2 h)` on the whole profile rectangle and for every `q > 0`.
* `NavierStokes.LeiRen.HeatExterior.breakdown_quantitative_exterior` implies
  `NavierStokesR3.breakdown_quantitative`: its statement is that statement with one more
  clause.
* No module imports this one.

## What stays open

The theorems add no mathematics. `NavierStokes.StressComparison.exists_stress_sub_le` also
bounds the derivative in `X` of the difference of the two stresses; that clause is not a
consequence of this folder, which proves nothing about derivatives of the difference. The cut
flow is the flow of `NavierStokes.Quantitative.TruncatedFlow`; the base expansion cut after
finitely many orders (`NavierStokes.LeiRen.TruncatedBase`) is a different object, and no
statement links the two. The exit bound at the recorded choices is for the linear model; the
recorded constraints are necessary for the construction of Lei and Ren and are not shown to be
sufficient.
-/

noncomputable section

namespace NavierStokes.LeiRen.Relations

open ProblemStatement AxisymmetricFields CorrectionInitialization

/-! ## The heat exterior of the flow cut after finitely many correction cycles -/

section Truncated

variable {B N0 : ℕ} (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {a : ℕ → ℕ}

/-- **The blowup rate of the cut flow, read in the heat exterior.** Let `a` be a schedule of
cutoff scales (`GappedFlow.Schedule B N0 a`: positive, strictly increasing, below the threshold
of the stages) and let the stage sum of the construction be cut after `J` correction cycles.
For every `X > swirlThreshold` there is `T < 1` such that, for every time `T < t < 1` and every
point `x` of the plane `z = 0` with `r² / 2 = X (1 - t)`, the cut velocity
`TruncatedFlow.velocity B N0 hN a J` is the heat swirl at `(t, x)`, and its norm is
`rateConstant X · (1 - t)^(-(1/2 + h))`. This is at viscosity one; `T` is existential and may
depend on `X` and the schedule.

Why it matters: it answers the question what is left of the blowup after the cut in the heat
exterior. The cut flow has the exact rate `(1 - t)^(-(1/2 + h))` on the same curves and with the
same constant as the flow of Theorem 1.1, whatever `J` is.
Proof idea: the cut stages have the exterior description of the stages
(`TruncatedFlow.exteriorStages_truncate`), so `HeatExterior.exists_eq_heat_of_curve` applies. -/
@[answers truncation : family]
theorem exists_truncated_eq_heat_of_curve (S : GappedFlow.Schedule B N0 a) (J : ℕ) {X : ℝ}
    (hX : AnalyticCore.swirlThreshold < X) :
    ∃ T : ℝ, T < 1 ∧ ∀ t : ℝ, T < t → t < 1 → ∀ x : ℝ^3, x 2 = 0 →
      radialEnergy x = X * (1 - t) →
      TruncatedFlow.velocity B N0 hN a J (t, x) =
        BaseExterior.heatVelocity (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
          SelectedPrimary.h (t, x) ∧
      ‖TruncatedFlow.velocity B N0 hN a J (t, x)‖ =
        HeatExterior.rateConstant X * (1 - t) ^ (-(1 / 2 + SelectedPrimary.h)) :=
  HeatExterior.exists_eq_heat_of_curve
    (TruncatedFlow.exteriorStages_truncate (SelectedCandidateAssembly.exteriorStages B N0 hN) J)
    S.mono (S.pos 0) hX

/-- **The cut flow on a cylinder around the singular point.** Let `a` be a schedule of cutoff
scales (`GappedFlow.Schedule B N0 a`) and let the stage sum of the construction be cut after `J`
correction cycles. There is `ε > 0` such that at every point `(t, x)` with `1 - ε < t < 1` and
`‖x‖ < ε`, with `s = r² / 2` and `q` the similarity scale at `(t, x)`:

* if `s < X_a q` or `X_b q < s`, the cut velocity and the cut pressure are the base velocity and
  the base pressure;
* if `swirlThreshold · q < s`, they are the heat swirl and its pressure, and the speed is
  `C s^(-(1/2 + h)) H(2 (1 - t) / s)`, with the heat normalization `C` and the exponent `h` of
  the profile and `H = RadialHeatProfile.profile (1 + h)`.

This is at viscosity one; `ε` is existential, and there is no statement on the force of the cut
flow.

Why it matters: outside the active annulus the cut flow is the flow of Theorem 1.1 near the
singular point, for every number `J` of correction cycles: the cut changes the flow only inside
the annulus.
Proof idea: the cut stages have the exterior description of the stages
(`TruncatedFlow.exteriorStages_truncate`), so `HeatExterior.exists_cylinder` applies. -/
@[answers truncation : family]
theorem exists_truncated_cylinder (S : GappedFlow.Schedule B N0 a) (J : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 1 - ε < t → t < 1 → ∀ x : ℝ^3, ‖x‖ < ε →
      (radialEnergy x < NominalConeAssembly.activeLeft SelectedPrimary.nominal *
            PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) ∨
          NominalConeAssembly.activeRight SelectedPrimary.nominal *
            PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) < radialEnergy x →
        TruncatedFlow.velocity B N0 hN a J (t, x) =
          AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (t, x) ∧
        TruncatedFlow.pressure B N0 hN a J (t, x) =
          AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (t, x)) ∧
      (AnalyticCore.swirlThreshold * PhysicalWaveSum.physicalQ SelectedPrimary.h (t, x) <
          radialEnergy x →
        TruncatedFlow.velocity B N0 hN a J (t, x) =
          BaseExterior.heatVelocity
            (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
            SelectedPrimary.h (t, x) ∧
        TruncatedFlow.pressure B N0 hN a J (t, x) =
          BaseExterior.heatPressureField
            (BaseExterior.nominalHeatNormalization SelectedPrimary.nominal)
            SelectedPrimary.h (t, x) ∧
        ‖TruncatedFlow.velocity B N0 hN a J (t, x)‖ =
          BaseExterior.nominalHeatNormalization SelectedPrimary.nominal *
              radialEnergy x ^ (-(1 / 2 + SelectedPrimary.h)) *
            RadialHeatProfile.profile (1 + SelectedPrimary.h)
              (2 * (1 - t) / radialEnergy x)) :=
  HeatExterior.exists_cylinder
    (TruncatedFlow.exteriorStages_truncate (SelectedCandidateAssembly.exteriorStages B N0 hN) J)
    S.mono (S.pos 0)

end Truncated

/-! ## The linear model at the recorded choices of Lei and Ren -/

/-- **The exit bound of the linear model at the recorded choices.** Let `c` be a record of the
scalar constraints `Scales.Choices`, with the axis shift `j`, the core scale `Λ` and the
normalization constant `C∗`. Let `0 < h ≤ 1/100`, let `η₀ ∈ (-j/4, -j/5)` be a zero of `H∗`, and
let the axis pressure `P` have the two pressure bounds of Lei and Ren
(`AxisData.PressureBounds`). Then for every `|η| ≤ 1` the linear model with the amplitude
`C∗⁻¹ exp(-Λ G)` has cone size above `3` at the point `(R_a, η)`, with the exit radius
`R_a = 4/Λ` of the record.

Why it matters: the numbers that the recorded choices force (`Scales.Choices.j_le` and the
bounds after it) belong to a range of parameters in which the exit bound holds, so the two
statements are about the same model.
Proof idea: `LinearModel.three_lt_coneSize_of_pressureBounds`; its four scalar hypotheses are
`Scales.Choices.model_hypotheses`, and `j > 0` is `Scales.Choices.j_pos`. -/
theorem three_lt_coneSize_of_choices (c : Scales.Choices) {h Ps η₀ η : ℝ} {P : ℝ → ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1 / 100) (b : AxisData.PressureBounds Ps P)
    (hη₀ : η₀ ∈ Set.Ioo (-c.j / 4) (-c.j / 5)) (hroot : NaturalAxisData.H h c.j η₀ = 0)
    (hη : η ∈ Set.Icc (-1 : ℝ) 1) :
    3 < NaturalEntrance.coneSize
      (LinearModel.swirl (LinearModel.amplitude h c.j η₀ c.scale c.normalization) h c.j c.scale)
      (LinearModel.axial h c.j P) (c.exitRadius, η) :=
  LinearModel.three_lt_coneSize_of_pressureBounds ⟨hh, hh1, c.j_pos, c.model_hypotheses.1⟩ b
    c.model_hypotheses.2.1 c.model_hypotheses.2.2.1 c.model_hypotheses.2.2.2 hη₀ hroot hη

/-! ## The complete stress and the older comparison -/

section Stress

open SlowBorelBase AnnularSlowBase

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- **The older comparison of the two stresses, for the value.** For every base flow of the
family (every cone certificate `H`, every finite modulation `v`, every `upper` and every `B`)
there is `K ≥ 0` such that for `0 < q ≤ 1`, `X_a ≤ X ≤ X_b` and `|η| ≤ 1` the normalized stress
`T̂ (q, (X, η))` differs from the order-zero coefficient stress at `(X, η)` by at most `K q ^ h`.
This is the clause for the value of `NavierStokes.StressComparison.exists_stress_sub_le`; its
clause for the derivative in `X` is not covered. The constant is not computed.

Why it matters: the comparison of `NavierStokes/Robustness` with the rate `q ^ h` is, for the
value, a case of the bound of this folder with the rate `q ^ (2 h)`.
Proof idea: `RelativeStress.exists_coefficient_sub_le` on the profile rectangle, which contains
the closed annulus, and `q ^ (2 h) ≤ q ^ h` for `0 < q ≤ 1`. -/
theorem exists_stress_value_sub_le (upper : ℝ) (B : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w : Inner,
      w.1 ∈ Set.Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) →
      w.2 ∈ Set.Icc (-1 : ℝ) 1 →
      ‖normalizedStress H v upper B (q, w) -
          BaseResidual.stressPair (coefficients H v) 0 w‖ ≤ K * q ^ F.data.h := by
  obtain ⟨K, hK, hb⟩ := RelativeStress.exists_coefficient_sub_le H v upper B
  refine ⟨K, hK, fun q hq hq1 w hw hη ↦ (hb q hq w ⟨⟨?_, ?_⟩, hη⟩).trans ?_⟩
  · exact ((NominalConeAssembly.activeLeft_pos W).trans_le hw.1).le
  · exact hw.2.trans (le_max_right _ _)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hq hq1 (by linarith [F.data.h_pos])) hK

end Stress

/-! ## The quantitative theorem

The statement of `NavierStokesR3.breakdown_quantitative` is the statement of
`HeatExterior.breakdown_quantitative_exterior` without the clause on the heat exterior. The
example checks this. It is not a second proof of the quantitative theorem: the theorem with the
exterior clause is proved from it. The example has no name, so the folder has no second
declaration with the statement of a declaration of the older folders. -/

example : type_of% NavierStokesR3.breakdown_quantitative := by
  obtain ⟨C, hC, h⟩ := HeatExterior.breakdown_quantitative_exterior
  refine ⟨C, hC, fun lower G ↦ ?_⟩
  obtain ⟨a, hlower, hG, hgap, hall, -⟩ := h lower G
  exact ⟨a, hlower, hG, hgap, hall⟩

end NavierStokes.LeiRen.Relations

end
