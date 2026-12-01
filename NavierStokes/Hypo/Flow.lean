/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Euler.LocalTheory.Stability.VaryingHorizon
import Euler.LocalTheory.Evolution.Rescaling
import Questions.NavierStokes

/-!
# Euler flows with a source, and the `H³` stability of the difference of two of them

## Motivation

Question `perturbation` (Hou's first question), thought experiment `perturb`: if the datum and
the right side of the Euler equations are changed a little, how far can a smooth solution move
in `H³`? This module answers with one stability estimate for two smooth solutions of the Euler
equations with a source. The comparison theorems of this folder, which answer the questions
`perturbation` and `unforced` with a dissipation as the source, use it.

## The idea

The local theory of level 6 is written for smooth solutions of the Euler equations on
`[0, T] × ℝ³` in the class of fields all of whose derivatives are square integrable, and its
equation has no source term. This module adds one:

`∂ₜu + (u · ∇)u + ∇p = g`, `div u = 0`,

with `g` a path of smooth square-integrable fields. An Euler evolution is the case `g = 0`. The
equations with a damping, a viscosity or a dissipation by jumps are the cases `g = -ν 𝓛u` of
`NavierStokes/Hypo/Dissipation.lean`.

The one estimate is the energy estimate in `H³` for the difference `v - u` of two solutions, as
for two Euler solutions, with the term of the sources carried along. The Euler part of the
difference equation bounds the growth of the three-word energy `E₃(v - u)` by that energy and a
bound `M` for four derivatives of `u`. The sources add the term
`2 ∑_{|w| ≤ 3} ⟨∂^w (v - u), ∂^w (g_V - g_U)⟩`, and the hypothesis bounds it by `2 ρ √E₃(v - u)`.
The envelope `X`, forty times a regularized square root of the energy plus `40 ρ`, then
satisfies `X' ≤ C (X + X²)`, and a scalar comparison keeps `X` below twice its initial bound
times `e^{3 C T}`, as long as that number is at most one half. The hypothesis on the sources is
one sided and uniform in time: a dissipation contributes a term with a sign and costs nothing.

## Main results

* **definition** `NavierStokes.Hypo.Flow`: a smooth solution on `[0, T] × ℝ³` of the Euler
  equations with a source. It has a divergence-free velocity, a gradient pressure force and a
  source, each a path of smooth fields all of whose derivatives are square integrable and
  continuous in time in `L²`, with the equation at every point for `0 < t < T`.
  `NavierStokes.Hypo.Flow.ofEvolution` is the case of an Euler evolution (`g = 0`), and
  `NavierStokes.Hypo.Flow.restrict` is the restriction to a shorter interval.
* **all** `NavierStokes.Hypo.Flow.h3_stability`: let `U` and `V` be two flows on `[0, T]`, let `M`
  bound the four-word norm of the velocity of `U`, and let the difference of the sources satisfy
  `2 ∑_{|w| ≤ 3} ⟨∂^w (v - u), ∂^w (g_V - g_U)⟩ ≤ 2 ρ √E₃(v - u)` at every time, with a constant
  `ρ ≥ 0`, where `E₃` is the three-word energy. If `‖v(0) - u(0)‖_{H³} ≤ ε` with `ε > 0` and
  `(640 ε + 80 ρ) e^{3 C T} ≤ 1/2`, with `C` the stability constant of `M`, then
  `‖v(t) - u(t)‖_{H³} ≤ (640 ε + 80 ρ) e^{3 C T}` on `[0, T]`. Here `‖·‖_{H³}` is `tensorNorm 3`,
  the sum of the `L²` norms of the derivative tensors of order at most three, and the numerical
  constants belong to that convention. The statement is for all pairs of flows.
* **one example** `NavierStokes.Hypo.zeroField_field`, an instance kept for rewriting: the zero
  field of the class vanishes at every point. `NavierStokes.Hypo.Flow.ofEvolution` uses it for
  its source.

## Relations

* `NavierStokes.Hypo.Flow` generalizes `EulerOrdinarySobolev.Evolution` by a source, and
  `NavierStokes.Hypo.Flow.h3_stability` generalizes
  `EulerOrdinarySobolev.Evolution.h3_stability`: for `ρ = 0` and two Euler evolutions it is that
  statement, and the proof is that proof with the term of the sources carried along. The Euler
  theorem keeps its own proof: the lemmas about the difference of two flows repeat those of
  `Euler/LocalTheory/Evolution/Difference.lean` for the larger class.
* The estimates of the Euler difference equation are those of the library
  (`EulerOrdinarySobolev.difference_energy_bound`). The scalar comparison lemma and the bound
  for the regularized energy are the lemmas `quadratic_stability_within` and
  `regularized_energy_bound` of `Euler/LocalTheory/Energy/H3/Envelope.lean`.
* `NavierStokes/Hypo/Dissipation.lean` defines the flows with the source `-ν 𝓛u`
  (`NavierStokes.Hypo.Flow.IsDissipative`) and bounds the production of the difference of two
  such sources.
* `NavierStokes/Hypo/Vanishing.lean` applies `NavierStokes.Hypo.Flow.h3_stability` twice: in
  `NavierStokes.Hypo.Flow.IsDissipative.h3_le_of_residual` (the residual stability, with `ρ`
  forty times a bound for the residual) and in
  `NavierStokes.Hypo.Flow.IsDissipative.norm_fderiv_le_of_close` (two solutions of one
  equation, `ρ = 0`). It also uses `NavierStokes.Hypo.Flow.exists_wordBound`,
  `NavierStokes.Hypo.Flow.norm_fderiv_sub_le` and `NavierStokes.Hypo.Flow.norm_fderiv_le`.
* `NavierStokes/Hypo/Damped.lean` builds the damped flow `NavierStokes.Hypo.Flow.damped`.

## What stays open

The estimate is a comparison of two given flows. This module constructs no flow with a source
that is not zero, and it has no existence theory for the equation with a source. The bound
holds only while `(640 ε + 80 ρ) e^{3 C T} ≤ 1/2`, and the stability constant `C` grows with the
bound `M` for the reference flow, so the estimate says nothing near a time at which the
reference flow loses its bounds. The hypothesis on the sources is a bound at every time; a
bound for a time integral of the production is not treated. The link from
`NavierStokes.Hypo.Flow.h3_stability` to `EulerOrdinarySobolev.Evolution.h3_stability` is proved
in `NavierStokes/Hypo/Relations.lean` (with `recovers`), not here.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.1 and 6.2: the difference estimate (6.5) for two Euler solutions.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal EulerMeanClassical
  EulerOrdinarySobolev Euler.VolterraConvolution Euler.TimeIntervalRestriction Finset
open scoped ContDiff Topology

namespace NavierStokes.Hypo

private local instance : NormedAddCommGroup ℝ^3 := inferInstance
private local instance : NormedSpace ℝ ℝ^3 := inferInstance

/-- A smooth solution on `[0, T] × ℝ³` of the Euler equations with a source,
`∂ₜu + (u · ∇)u + ∇p = g`: a divergence-free velocity, a gradient pressure force and a source,
each a path of smooth fields all of whose derivatives are square integrable and continuous in
time in `L²`, with the equation at every point for `0 < t < T`. -/
structure Flow (T : ℝ) (hT : 0 ≤ T) where
  /-- The velocity field at each time. -/
  velocity : Icc (0 : ℝ) T → SmoothL2Field ℝ^3
  /-- The pressure force `∇p` at each time. -/
  pressureForce : Icc (0 : ℝ) T → SmoothL2Field ℝ^3
  /-- The source `g` at each time. -/
  source : Icc (0 : ℝ) T → SmoothL2Field ℝ^3
  /-- Every `L²` jet of the velocity is continuous in time. -/
  velocity_continuous : ∀ n, Continuous (fun t ↦ (velocity t).jetLp n)
  /-- Every `L²` jet of the pressure force is continuous in time. -/
  pressure_continuous : ∀ n, Continuous (fun t ↦ (pressureForce t).jetLp n)
  /-- Every `L²` jet of the source is continuous in time. -/
  source_continuous : ∀ n, Continuous (fun t ↦ (source t).jetLp n)
  /-- The velocity is divergence free. -/
  solenoidal : ∀ t, (velocity t).toLp ∈ solenoidalSpace
  /-- The pressure force is a gradient. -/
  gradient : ∀ t, (pressureForce t).toLp ∈ gradientSpace
  /-- The equation `∂ₜu = -(u · ∇)u - ∇p + g` holds pointwise on `(0, T)`. -/
  time_law : ∀ t (ht : t ∈ Ioo 0 T) x,
    HasDerivAt (fun r ↦ (velocity (projIcc 0 T hT r)).field x)
      (-fderiv ℝ (velocity ⟨t, ht.1.le, ht.2.le⟩).field x
        ((velocity ⟨t, ht.1.le, ht.2.le⟩).field x) -
          (pressureForce ⟨t, ht.1.le, ht.2.le⟩).field x +
            (source ⟨t, ht.1.le, ht.2.le⟩).field x) t

/-! ### Fields: the zero field, energy productions of sums and multiples, a scalar derivative -/

/-- The zero field of the class vanishes at every point.

Why it matters: it is the rewriting lemma for the source of the flow of an Euler evolution
(`Flow.ofEvolution`, and `Flow.ofEvolution_isDissipative` of
`NavierStokes/Hypo/Dissipation.lean`).
Proof idea: it holds by the definition of the zero field. -/
theorem zeroField_field (x : ℝ^3) : (zeroField : SmoothL2Field ℝ^3).field x = 0 := rfl

/-- The energy production is additive in the field that is paired. -/
theorem integerEnergyProduction_add (m : ℕ) (A Q R : SmoothL2Field ℝ^3) :
    integerEnergyProduction m A (addField Q R) =
      integerEnergyProduction m A Q + integerEnergyProduction m A R := by
  simp only [integerEnergyProduction, wordField_add, toLp_addField, inner_add_right,
    sum_add_distrib, mul_add]

/-- The word derivatives of a scalar multiple, in `L²`. -/
theorem wordField_scaleField_toLp (c : ℝ) (Q : SmoothL2Field ℝ^3) {n : ℕ} (w : Fin n → Fin 3) :
    (wordField (scaleField c Q) w).toLp = c • (wordField Q w).toLp := by
  rw [show scaleField c Q = mapField (c • ContinuousLinearMap.id ℝ ℝ^3) Q from rfl,
    wordField_map]
  exact scaleField_toLp c (wordField Q w)

/-- The energy production of a scalar multiple. -/
theorem integerEnergyProduction_scale (m : ℕ) (c : ℝ) (A Q : SmoothL2Field ℝ^3) :
    integerEnergyProduction m A (scaleField c Q) = c * integerEnergyProduction m A Q := by
  simp only [integerEnergyProduction, wordField_scaleField_toLp, inner_smul_right, ← mul_sum]
  ring

/-- The word energy of a scalar multiple. -/
theorem wordEnergy_scaleField (m : ℕ) (c : ℝ) (A : SmoothL2Field ℝ^3) :
    wordEnergy m (scaleField c A) = c ^ 2 * wordEnergy m A := by
  simp only [wordEnergy, wordField_scaleField_toLp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← mul_sum]

/-- `A - B = A + (-1) B` for smooth fields. -/
theorem fieldSub_eq_addField_scaleField (X Y : SmoothL2Field ℝ^3) :
    fieldSub X Y = addField X (scaleField (-1) Y) := by
  apply field_ext
  funext x
  simp only [fieldSub_field, addField_field, scaleField_field, neg_smul, one_smul,
    sub_eq_add_neg]

/-- The energy production of a difference of fields. -/
theorem integerEnergyProduction_sub (m : ℕ) (A Q R : SmoothL2Field ℝ^3) :
    integerEnergyProduction m A (fieldSub Q R) =
      integerEnergyProduction m A Q - integerEnergyProduction m A R := by
  rw [fieldSub_eq_addField_scaleField, integerEnergyProduction_add, integerEnergyProduction_scale]
  ring

/-- Each pairing of the production is at most the product of the square roots of the energies,
and there are forty words of length at most three: `|production| ≤ 80 √E₃(A) √E₃(Q)`. -/
theorem abs_integerEnergyProduction_le (A Q : SmoothL2Field ℝ^3) :
    |integerEnergyProduction 3 A Q| ≤
      80 * Real.sqrt (wordEnergy 3 A) * Real.sqrt (wordEnergy 3 Q) := by
  have hA := wordBound_sqrt_energy 3 A
  have hQ := wordBound_sqrt_energy 3 Q
  have hh : |∑ n ∈ range 4, ∑ w : Fin n → Fin 3,
      ⟪(wordField A w).toLp, (wordField Q w).toLp⟫_ℝ| ≤
        40 * (Real.sqrt (wordEnergy 3 A) * Real.sqrt (wordEnergy 3 Q)) := by
    calc
      _ ≤ ∑ n ∈ range 4, ∑ w : Fin n → Fin 3,
          |⟪(wordField A w).toLp, (wordField Q w).toLp⟫_ℝ| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ ↦ abs_sum_le_sum_abs _ _)
      _ ≤ ∑ n ∈ range 4, ∑ _w : Fin n → Fin 3,
          Real.sqrt (wordEnergy 3 A) * Real.sqrt (wordEnergy 3 Q) := by
        apply sum_le_sum
        intro n hn
        apply sum_le_sum
        intro w _
        have hn3 : n ≤ 3 := by have := mem_range.mp hn; omega
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hA n hn3 w) (hQ n hn3 w) (norm_nonneg _) (Real.sqrt_nonneg _))
      _ = _ := by norm_num [sum_range_succ]; ring
  unfold integerEnergyProduction
  rw [abs_mul, abs_two]
  linarith

/-- Scalar calculus for the envelope: if `E` has the derivative `E'` at `t` within `s` and
`E t + δ² > 0`, then `40 √(E + δ²) + c` has the derivative `20 E'/√(E t + δ²)` there. -/
theorem hasDerivWithinAt_envelope {E : ℝ → ℝ} {E' δ t : ℝ} {s : Set ℝ}
    (hE : HasDerivWithinAt E E' s t) (hp : 0 < E t + δ ^ 2) (c : ℝ) :
    HasDerivWithinAt (fun r ↦ 40 * Real.sqrt (E r + δ ^ 2) + c)
      (20 * E' / Real.sqrt (E t + δ ^ 2)) s t := by
  refine ((((hE.add_const (δ ^ 2)).sqrt hp.ne').const_mul 40).add_const c).congr_deriv ?_
  ring

namespace Flow

variable {T : ℝ} {hT : 0 ≤ T}

/-- An Euler evolution is a flow with the source zero. -/
def ofEvolution (U : Evolution T hT) : Flow T hT where
  velocity := U.velocity
  pressureForce := U.pressureForce
  source := fun _ ↦ zeroField
  velocity_continuous := U.velocity_continuous
  pressure_continuous := U.pressure_continuous
  source_continuous := fun _ ↦ continuous_const
  solenoidal := U.solenoidal
  gradient := U.gradient
  time_law := fun t ht x ↦ by
    simpa only [zeroField_field, add_zero] using U.time_law t ht x

/-- The velocity of the flow of an Euler evolution. -/
@[simp] theorem ofEvolution_velocity (U : Evolution T hT) (t : Icc (0 : ℝ) T) :
    (ofEvolution U).velocity t = U.velocity t := rfl

/-- The source of the flow of an Euler evolution is zero. -/
@[simp] theorem ofEvolution_source (U : Evolution T hT) (t : Icc (0 : ℝ) T) :
    (ofEvolution U).source t = zeroField := rfl

/-- The right side `-(u · ∇)u - ∇p + g` of the equation of a flow, as a smooth field at each time
of `[0, T]`. On `(0, T)` it is the time derivative of the velocity (`Flow.time_law`). -/
def derivative (U : Flow T hT) (t : Icc (0 : ℝ) T) : SmoothL2Field ℝ^3 :=
  addField (Euler.SmoothEvolution.rhs U.velocity U.velocity_continuous U.pressureForce t)
    (U.source t)

/-- Pointwise formula for `derivative`. -/
theorem derivative_field (U : Flow T hT) (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (U.derivative t).field x = -fderiv ℝ (U.velocity t).field x ((U.velocity t).field x) -
      (U.pressureForce t).field x + (U.source t).field x := by
  rw [derivative, addField_field, Euler.SmoothEvolution.rhs_field]

/-- The jets of the time derivative are continuous in time. -/
theorem derivative_continuous (U : Flow T hT) (n : ℕ) :
    Continuous (fun t ↦ (U.derivative t).jetLp n) :=
  continuous_jetLp_addField _ _
    (Euler.SmoothEvolution.rhs_jet_continuous U.velocity U.velocity_continuous
      U.pressureForce U.pressure_continuous) U.source_continuous n

/-- The velocity difference `V - U`. -/
def difference (U V : Flow T hT) (t : Icc (0 : ℝ) T) : SmoothL2Field ℝ^3 :=
  fieldSub (V.velocity t) (U.velocity t)

/-- The pressure force difference `V - U`. -/
def pressureDifference (U V : Flow T hT) (t : Icc (0 : ℝ) T) : SmoothL2Field ℝ^3 :=
  fieldSub (V.pressureForce t) (U.pressureForce t)

/-- The source difference `V - U`. -/
def sourceDifference (U V : Flow T hT) (t : Icc (0 : ℝ) T) : SmoothL2Field ℝ^3 :=
  fieldSub (V.source t) (U.source t)

/-- The difference of the right sides of two flows. On `(0, T)` it is the time derivative of the
velocity difference (`difference_time_law`). -/
def differenceDerivative (U V : Flow T hT) (t : Icc (0 : ℝ) T) : SmoothL2Field ℝ^3 :=
  fieldSub (V.derivative t) (U.derivative t)

/-- The jets of the velocity difference are continuous in time. -/
theorem difference_continuous (U V : Flow T hT) (n : ℕ) :
    Continuous (fun t ↦ (U.difference V t).jetLp n) :=
  continuous_jet_fieldSub V.velocity U.velocity V.velocity_continuous U.velocity_continuous n

/-- The jets of the difference derivative are continuous in time. -/
theorem differenceDerivative_continuous (U V : Flow T hT) (n : ℕ) :
    Continuous (fun t ↦ (U.differenceDerivative V t).jetLp n) :=
  continuous_jet_fieldSub V.derivative U.derivative V.derivative_continuous
    U.derivative_continuous n

/-- The sum `U + (V - U)` of the velocity and the velocity difference is divergence free. -/
theorem divergence_add_difference (U V : Flow T hT) (t : Icc (0 : ℝ) T) :
    ∀ x, EulerSmoothLimit.divergence (addField (U.velocity t) (U.difference V t)).field x = 0 := by
  have he : (addField (U.velocity t) (U.difference V t)).field = (V.velocity t).field := by
    funext x
    simp only [addField_field, difference, fieldSub_field]
    abel
  rw [he]
  exact solenoidal_representative_divergence _ (V.solenoidal t) _ (V.velocity t).smooth
    (V.velocity t).toLp_ae

/-- The velocity difference is divergence free. -/
theorem difference_solenoidal (U V : Flow T hT) (t : Icc (0 : ℝ) T) :
    (U.difference V t).toLp ∈ solenoidalSpace := by
  rw [difference, toLp_fieldSub]
  exact solenoidalSpace.sub_mem (V.solenoidal t) (U.solenoidal t)

/-- The pressure force difference is a gradient. -/
theorem pressureDifference_gradient (U V : Flow T hT) (t : Icc (0 : ℝ) T) :
    (U.pressureDifference V t).toLp ∈ gradientSpace := by
  rw [pressureDifference, toLp_fieldSub]
  exact gradientSpace.sub_mem (V.gradient t) (U.gradient t)

/-- The derivative of the difference is the right side of the Euler difference equation at `U`,
`V - U` and the pressure difference, plus the difference of the sources. -/
theorem differenceDerivative_eq (U V : Flow T hT) (t : Icc (0 : ℝ) T) :
    U.differenceDerivative V t =
      addField (differenceRhs (U.velocity t) (U.difference V t) (U.pressureDifference V t))
        (U.sourceDifference V t) := by
  apply field_ext
  funext x
  have he : (U.difference V t).field = (V.velocity t).field - (U.velocity t).field :=
    funext (fieldSub_field (V.velocity t) (U.velocity t))
  rw [addField_field, differenceRhs_field, he,
    fderiv_sub ((V.velocity t).smooth.differentiable (by simp) x)
      ((U.velocity t).smooth.differentiable (by simp) x)]
  simp only [differenceDerivative, pressureDifference, sourceDifference, fieldSub_field,
    derivative_field, Pi.sub_apply, sub_apply, map_sub]
  abel_nf

/-- The velocity difference satisfies its pointwise time law on `(0, T)`. -/
theorem difference_time_law (U V : Flow T hT) :
    ∀ t (ht : t ∈ Ioo 0 T) x,
      HasDerivAt (fun r ↦ (U.difference V (projIcc 0 T hT r)).field x)
        ((U.differenceDerivative V ⟨t, ht.1.le, ht.2.le⟩).field x) t := by
  intro t ht x
  have h := (V.time_law t ht x).sub (U.time_law t ht x)
  convert! h using 1
  simp only [differenceDerivative, fieldSub_field, derivative_field]

/-- The three-word energy of the velocity difference as a continuous path. -/
def energyPath (U V : Flow T hT) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ wordEnergy 3 (U.difference V t), by
    exact wordEnergy_continuous _ (U.difference_continuous V) 3⟩

/-- The energy production of the difference: the derivative of `energyPath` within `[0, T]`
(`energy_hasDerivWithinAt`). -/
def energyDerivative (U V : Flow T hT) (t : Icc (0 : ℝ) T) : ℝ :=
  integerEnergyProduction 3 (U.difference V t) (U.differenceDerivative V t)

/-- `energyPath` has derivative `energyDerivative` within `[0, T]`. -/
theorem energy_hasDerivWithinAt (U V : Flow T hT) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (U.energyPath V)) (U.energyDerivative V t)
      (Icc (0 : ℝ) T) t :=
  wordEnergy_hasDerivWithinAt T hT (U.difference V) (U.differenceDerivative V)
    (U.difference_continuous V) (U.differenceDerivative_continuous V) (U.difference_time_law V) 3 t

/-- The difference energy grows at most like `3600 C_P (M + √E) E + 2 ρ √E`, when `M` bounds the
four-word norm of `U` and the production of the source difference is at most `2 ρ √E`. -/
theorem energyDerivative_bound (U V : Flow T hT) (M ρ : ℝ)
    (hM : ∀ t, WordBound 4 M (U.velocity t))
    (hρ : ∀ t, integerEnergyProduction 3 (U.difference V t) (U.sourceDifference V t) ≤
      2 * ρ * Real.sqrt (U.energyPath V t)) (t : Icc (0 : ℝ) T) :
    U.energyDerivative V t ≤
      3600 * h3ProductConstant * (M + Real.sqrt (U.energyPath V t)) * U.energyPath V t +
        2 * ρ * Real.sqrt (U.energyPath V t) := by
  rw [energyDerivative, differenceDerivative_eq, integerEnergyProduction_add]
  exact add_le_add (difference_energy_bound _ _ _ M (hM t) (U.divergence_add_difference V t)
    (U.difference_solenoidal V t) (U.pressureDifference_gradient V t)) (hρ t)

/-- The function `40 √(E₃(V - U) + δ²) + 40 ρ` of time. For `ρ ≥ 0` it majorizes the `H³`
difference (`normEnvelope_majorizes`). -/
def normEnvelope (U V : Flow T hT) (δ ρ : ℝ) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ 40 * Real.sqrt (U.energyPath V t + δ ^ 2) + 40 * ρ,
    (continuous_const.mul (((U.energyPath V).continuous.add continuous_const).sqrt)).add
      continuous_const⟩

/-- The expression `20 E₃'/√(E₃ + δ²)`. For `δ > 0` it is the derivative of the envelope within
`[0, T]` (`normEnvelope_hasDerivWithinAt`). -/
def envelopeDerivative (U V : Flow T hT) (δ : ℝ) (t : Icc (0 : ℝ) T) : ℝ :=
  20 * U.energyDerivative V t / Real.sqrt (U.energyPath V t + δ ^ 2)

/-- The difference energy is nonnegative. -/
theorem energyPath_nonneg (U V : Flow T hT) (t : Icc (0 : ℝ) T) : 0 ≤ U.energyPath V t :=
  wordEnergy_nonneg 3 _

/-- For `δ > 0` the envelope has the derivative `envelopeDerivative` within `[0, T]`. -/
theorem normEnvelope_hasDerivWithinAt (U V : Flow T hT) (δ ρ : ℝ) (hδ : 0 < δ)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (U.normEnvelope V δ ρ)) (U.envelopeDerivative V δ t)
      (Icc (0 : ℝ) T) t := by
  have he : extendPath T hT (U.energyPath V) t = U.energyPath V t := by
    simp only [extendPath, projIcc_of_mem hT t.property]
  have hp : 0 < extendPath T hT (U.energyPath V) t + δ ^ 2 := by
    rw [he]
    nlinarith [U.energyPath_nonneg V t]
  refine (hasDerivWithinAt_envelope (U.energy_hasDerivWithinAt V t) hp (40 * ρ)).congr_deriv ?_
  rw [he, envelopeDerivative]

/-- Under the four-word bound `M` for `U`, the bound `2 ρ √E₃` for the production of the source
difference, `δ > 0` and `ρ ≥ 0`, the envelope satisfies `X' ≤ C (X + X²)` with `C` the stability
constant of `M`. -/
theorem envelopeDerivative_bound (U V : Flow T hT) (M δ ρ : ℝ)
    (hM : ∀ t, WordBound 4 M (U.velocity t)) (hδ : 0 < δ) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ t, integerEnergyProduction 3 (U.difference V t) (U.sourceDifference V t) ≤
      2 * ρ * Real.sqrt (U.energyPath V t)) (t : Icc (0 : ℝ) T) :
    U.envelopeDerivative V δ t ≤ stabilityConstant M *
      (U.normEnvelope V δ ρ t + (U.normEnvelope V δ ρ t) ^ 2) := by
  have hM0 := wordBound_nonneg (hM t)
  have he := U.energyPath_nonneg V t
  set e := U.energyPath V t with hedef
  set s := Real.sqrt (e + δ ^ 2) with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hse : Real.sqrt e ≤ s := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
  have hC1 : 1 ≤ stabilityConstant M := by
    unfold stabilityConstant
    have := h3ProductConstant_nonneg
    nlinarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ 1 + M)]
  -- the Euler part of the energy derivative, in the form of the regularized envelope
  have hreg := regularized_energy_bound e
    (3600 * h3ProductConstant * (M + Real.sqrt e) * e) M δ he hM0 hδ le_rfl
  have hder := U.energyDerivative_bound V M ρ hM hρ t
  -- the sources add at most `40 ρ` to the derivative of the envelope
  have hsplit : U.envelopeDerivative V δ t ≤
      20 * (3600 * h3ProductConstant * (M + Real.sqrt e) * e) / s + 40 * ρ := by
    unfold envelopeDerivative
    rw [← hedef, ← hsdef, div_le_iff₀ hs]
    have h1 : 20 * (3600 * h3ProductConstant * (M + Real.sqrt e) * e) / s * s =
        20 * (3600 * h3ProductConstant * (M + Real.sqrt e) * e) := by field_simp
    have h2 : ρ * Real.sqrt e ≤ ρ * s := mul_le_mul_of_nonneg_left hse hρ0
    rw [add_mul, h1]
    nlinarith
  -- the term `40 ρ` is absorbed, because the stability constant is at least one
  have hfinal : stabilityConstant M * (40 * s + (40 * s) ^ 2) + 40 * ρ ≤
      stabilityConstant M * ((40 * s + 40 * ρ) + (40 * s + 40 * ρ) ^ 2) := by
    have hsq : (40 * s) ^ 2 ≤ (40 * s + 40 * ρ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_right hC1 (by positivity : (0 : ℝ) ≤ 40 * ρ),
      mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ stabilityConstant M)]
  calc U.envelopeDerivative V δ t
      ≤ 20 * (3600 * h3ProductConstant * (M + Real.sqrt e) * e) / s + 40 * ρ := hsplit
    _ ≤ stabilityConstant M * (40 * s + (40 * s) ^ 2) + 40 * ρ := by linarith
    _ ≤ stabilityConstant M * ((40 * s + 40 * ρ) + (40 * s + 40 * ρ) ^ 2) := hfinal

/-- For `ρ ≥ 0` the envelope majorizes the `H³` difference. -/
theorem normEnvelope_majorizes (U V : Flow T hT) (δ ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (t : Icc (0 : ℝ) T) :
    tensorNorm 3 (U.difference V t) ≤ U.normEnvelope V δ ρ t := by
  apply (tensorNorm_le_sqrt_energy _).trans
  have h := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ) :
      wordEnergy 3 (U.difference V t) ≤ wordEnergy 3 (U.difference V t) + δ ^ 2))
    (by norm_num : (0 : ℝ) ≤ 40)
  change _ ≤ 40 * Real.sqrt (wordEnergy 3 (U.difference V t) + δ ^ 2) + 40 * ρ
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 40) hρ0]

/-- With `δ = ε > 0`, an initial difference at most `ε` gives an initial envelope at most
`320 ε + 40 ρ`. -/
theorem normEnvelope_initial (U V : Flow T hT) (ε ρ : ℝ) (hε : 0 < ε)
    (hinit : tensorNorm 3 (U.difference V ⟨0, le_rfl, hT⟩) ≤ ε) :
    U.normEnvelope V ε ρ ⟨0, le_rfl, hT⟩ ≤ 320 * ε + 40 * ρ := by
  have hs := tensorNorm_nonneg 3 (U.difference V ⟨0, le_rfl, hT⟩)
  have hb := energy_le_tensorNorm_sq (U.difference V ⟨0, le_rfl, hT⟩)
  have he := U.energyPath_nonneg V ⟨0, le_rfl, hT⟩
  have hp := pow_le_pow_left₀ hs hinit 2
  have hroot := Real.sq_sqrt (show 0 ≤ U.energyPath V ⟨0, le_rfl, hT⟩ + ε ^ 2 by positivity)
  have hr : Real.sqrt (U.energyPath V ⟨0, le_rfl, hT⟩ + ε ^ 2) ≤ 8 * ε := by
    change U.energyPath V ⟨0, le_rfl, hT⟩ ≤ _ at hb
    nlinarith [Real.sqrt_nonneg (U.energyPath V ⟨0, le_rfl, hT⟩ + ε ^ 2)]
  change 40 * Real.sqrt _ + 40 * ρ ≤ 320 * ε + 40 * ρ
  nlinarith

/-- **`H³` stability of two flows with sources.** Let `M` bound the four-word norm of the
velocity of `U`, and let the production of the source difference be at most `2 ρ √E₃(V - U)` at
every time, with `ρ ≥ 0`. If the initial difference is at most `ε` in `H³`, with `ε > 0`, and
`(640 ε + 80 ρ) e^{3 C T} ≤ 1/2`, with `C` the stability constant of `M`, then
`‖V(t) - U(t)‖_{H³} ≤ (640 ε + 80 ρ) e^{3 C T}` on `[0, T]`. The norm is `tensorNorm 3`. The
statement is for all pairs of flows `U`, `V` on `[0, T]`: nothing is assumed on the sources
beyond the bound for the production of their difference.

Why it matters: it is the one estimate behind the comparison theorems of this folder. For a
dissipation as the source the hypothesis holds with `ρ` forty times a bound for the residual
of the reference flow (`Flow.IsDissipative.production_sourceDifference_le` of
`NavierStokes/Hypo/Dissipation.lean`), and with `ρ = 0` for two solutions of one equation.
Proof idea: the envelope `X = 40 √(E₃(V - U) + ε²) + 40 ρ` majorizes the `H³` norm of the
difference, starts below `320 ε + 40 ρ` and satisfies `X' ≤ C (X + X²)`. The scalar comparison
lemma of the Euler library then gives `X ≤ 2 (320 ε + 40 ρ) e^{3 C T}`. -/
@[answers perturbation : all]
theorem h3_stability (U V : Flow T hT) (M ε ρ : ℝ)
    (hM : ∀ t, WordBound 4 M (U.velocity t)) (hε : 0 < ε) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ t, integerEnergyProduction 3 (U.difference V t) (U.sourceDifference V t) ≤
      2 * ρ * Real.sqrt (wordEnergy 3 (U.difference V t)))
    (hinit : tensorNorm 3 (U.difference V ⟨0, le_rfl, hT⟩) ≤ ε)
    (hsmall : (640 * ε + 80 * ρ) * Real.exp (3 * stabilityConstant M * T) ≤ 1 / 2)
    (t : Icc (0 : ℝ) T) :
    tensorNorm 3 (U.difference V t) ≤
      (640 * ε + 80 * ρ) * Real.exp (3 * stabilityConstant M * T) := by
  have hMp := stabilityConstant_pos (wordBound_nonneg (hM ⟨0, le_rfl, hT⟩))
  -- the scalar comparison for the envelope with `δ = ε`: its initial bound, its derivative
  -- within `[0, T]` and the inequality `X' ≤ C (X + X²)`
  have hb := quadratic_stability_within
    (extendPath T hT (U.normEnvelope V ε ρ))
    (fun r ↦ U.envelopeDerivative V ε (projIcc 0 T hT r))
    (stabilityConstant M) (320 * ε + 40 * ρ) T hMp (by positivity)
    (by nlinarith [hsmall]) (extendPath_continuous T hT (U.normEnvelope V ε ρ)).continuousOn
    (by
      simpa only [extendPath, projIcc_of_mem hT ⟨le_rfl, hT⟩] using
        U.normEnvelope_initial V ε ρ hε hinit)
    (fun r hr ↦ by
      have h := U.normEnvelope_hasDerivWithinAt V ε ρ hε ⟨r, hr.1, hr.2.le⟩
      simpa only [projIcc_of_mem hT ⟨hr.1, hr.2.le⟩] using h)
    (fun r hr ↦ by
      simpa only [extendPath, projIcc_of_mem hT ⟨hr.1, hr.2.le⟩] using
        U.envelopeDerivative_bound V M ε ρ hM hε hρ0 hρ ⟨r, hr.1, hr.2.le⟩)
    t t.property
  -- the envelope majorizes the `H³` norm of the difference
  apply (U.normEnvelope_majorizes V ε ρ hρ0 t).trans
  have hb' : U.normEnvelope V ε ρ t ≤
      2 * (320 * ε + 40 * ρ) * Real.exp (3 * stabilityConstant M * T) := by
    simpa only [extendPath, projIcc_of_mem hT t.property] using hb
  exact hb'.trans_eq (by ring)

/-- The gradients of two flows at a point differ by at most `3 C_emb` times the `H³` norm of
their difference, with `C_emb` the constant of the embedding of `H³` into `C¹`. -/
theorem norm_fderiv_sub_le (U V : Flow T hT) (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    ‖fderiv ℝ (V.velocity t).field x - fderiv ℝ (U.velocity t).field x‖ ≤
      (3 * Euler.SmoothSobolev.smoothEmbeddingConstant) * tensorNorm 3 (U.difference V t) := by
  have hb := Euler.SmoothSobolev.real_smooth_fderiv_le_H3 3 (U.difference V t).field
    (U.difference V t).smooth (fun j _ ↦ (U.difference V t).integrable j) x
  have hf : (U.difference V t).field = (V.velocity t).field - (U.velocity t).field :=
    funext (fieldSub_field _ _)
  rw [hf, fderiv_sub ((V.velocity t).smooth.differentiable (by simp) x)
    ((U.velocity t).smooth.differentiable (by simp) x)] at hb
  rw [tensorNorm_eq, hf]
  exact hb

/-- The restriction of a flow on `[0, T]` to `[0, S]`, where `0 ≤ S ≤ T`. -/
def restrict (U : Flow T hT) (S : ℝ) (hS : 0 ≤ S) (hST : S ≤ T) : Flow S hS where
  velocity t := U.velocity (initialInclusion T S hST t)
  pressureForce t := U.pressureForce (initialInclusion T S hST t)
  source t := U.source (initialInclusion T S hST t)
  velocity_continuous n := (U.velocity_continuous n).comp (initialInclusion T S hST).continuous
  pressure_continuous n := (U.pressure_continuous n).comp (initialInclusion T S hST).continuous
  source_continuous n := (U.source_continuous n).comp (initialInclusion T S hST).continuous
  solenoidal t := U.solenoidal (initialInclusion T S hST t)
  gradient t := U.gradient (initialInclusion T S hST t)
  time_law t ht x := by
    have htT : t ∈ Ioo (0 : ℝ) T := ⟨ht.1, ht.2.trans_le hST⟩
    have hd := U.time_law t htT x
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    rw [projIcc_of_mem hS ⟨hr.1.le, hr.2.le⟩,
      projIcc_of_mem hT ⟨hr.1.le, hr.2.le.trans hST⟩]
    rfl

/-- There is `M ≥ 0` that bounds every word derivative of length at most four of the velocity of
a flow, and its `H³` norm, at every time of `[0, T]`: the jets are continuous on a compact
interval. -/
theorem exists_wordBound (U : Flow T hT) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ t, WordBound 4 M (U.velocity t)) ∧
      ∀ t, tensorNorm 3 (U.velocity t) ≤ M := by
  let f : C(Icc (0 : ℝ) T, ℝ) := ⟨fun t ↦ tensorNorm 4 (U.velocity t), by
    apply continuous_finsetSum
    intro n _
    exact (U.velocity_continuous n).norm⟩
  have hf (t : Icc (0 : ℝ) T) : tensorNorm 4 (U.velocity t) ≤ ‖f‖ := by
    have h := f.norm_coe_le_norm t
    change ‖tensorNorm 4 (U.velocity t)‖ ≤ ‖f‖ at h
    rwa [Real.norm_of_nonneg (tensorNorm_nonneg 4 (U.velocity t))] at h
  refine ⟨‖f‖, norm_nonneg _, fun t n hn w ↦ ?_, fun t ↦ ?_⟩
  · exact (wordBound_tensorNorm 4 (U.velocity t) n hn w).trans (hf t)
  · refine le_trans ?_ (hf t)
    unfold tensorNorm
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by norm_num)) fun _ _ _ ↦ norm_nonneg _

/-- The gradient of the velocity at a point is at most `3 C_emb` times its `H³` norm. -/
theorem norm_fderiv_le (U : Flow T hT) (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    ‖fderiv ℝ (U.velocity t).field x‖ ≤
      (3 * Euler.SmoothSobolev.smoothEmbeddingConstant) * tensorNorm 3 (U.velocity t) := by
  rw [tensorNorm_eq]
  exact Euler.SmoothSobolev.real_smooth_fderiv_le_H3 3 (U.velocity t).field
    (U.velocity t).smooth (fun j _ ↦ (U.velocity t).integrable j) x

end Flow

end NavierStokes.Hypo
