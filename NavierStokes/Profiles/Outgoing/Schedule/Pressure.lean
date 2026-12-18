/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public import NavierStokes.Profiles.Outgoing.Tail.Basic
import NavierStokes.Profiles.Outgoing.Tail.EnergyBounds
public import NavierStokes.Profiles.Pressure.Datum
import CAS.CEGA

/-!
# The axis pressure datum of the outgoing angular schedule

Lemma A.5 defines the axis pressure datum `Π₀(η) = -(1/2)∫ E(y, η)² dy` of (A.21) and proves
it analytic near `[-1, 1]`. For the constructed schedule `finalAngular` the square factors as
`E(y, η)² = g(y)·(1 + η²)^{-2ϑ(y)}` with clock weight `g = clockWeight` and shape exponent
`ϑ = shapeExponent ∈ [0, 1]`, which is the form
`c(y) f(η)^{ϑ(y)}` used in the proof. The clock weight and shape exponent satisfy the
hypotheses of `PressureDatum.Admissible`, so `axisPressure` is the abstract datum
`PressureDatum.pressure`, which is smooth, and its complex extension
`PressureDatum.complexPressure` is analytic on `PressureDatum.strip`. The pressure-neutral
angular-moment correction is a separate operation.

## Main definitions

* `clockWeight`, `shapeExponent`: the factors `g` and `ϑ` of `E²`.
* `axisPressure`: the axis pressure datum `Π₀` of (A.21).

## Main results

* `angular_square_factorization`: `E(y, η)² = g(y)·(1 + η²)^{-2ϑ(y)}`.
* `admissible`: the hypotheses of `PressureDatum.Admissible` with exponent cap one.
* `axisPressure_eq`, `axisPressure_contDiff`: `axisPressure` is the abstract datum and is smooth.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma A.5: the datum (A.21) in the form `c(y) f(η)^{ϑ(y)}`, analytic near `[-1, 1]`.
-/

public section

noncomputable section

namespace NavierStokes.SchedulePressure

open Set Filter MeasureTheory
open OutgoingSchedule OutgoingTail
open scoped Topology ContDiff

/-- The clock weight `g(y) = E(y, 0)²`, the squared angular schedule on the axis `η = 0`. -/
@[expose]
noncomputable def clockWeight (d : TailData) (y : ℝ) : ℝ := finalAngular d (y, 0) ^ 2

/-- The shape exponent `ϑ(y) = 1 - σ((y - endpoint)/flattenLength)`, which decreases from one to
zero during flattening. -/
noncomputable def shapeExponent (d : TailData) (y : ℝ) : ℝ :=
  1 - sigma ((y - d.core.endpoint) / flattenLength)

/-- The axis pressure datum `Π₀(η) = -(1/2)∫ E(y, η)² dy` of (A.21). -/
@[expose] noncomputable def axisPressure (d : TailData) (η : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ y, finalAngular d (y, η) ^ 2

/-- The endpoint of the schedule core is positive. -/
theorem endpoint_pos (d : TailData) : 0 < d.core.endpoint := by
  dsimp [OutgoingSchedule.Parameters.endpoint]
  linarith [d.core.pulseStart_pos, d.core.pulseLength_pos]

/-- The clock weight is smooth. -/
private theorem clockWeight_contDiff (d : TailData) : ContDiff ℝ ∞ (clockWeight d) :=
  ((finalAngular_contDiff d).comp (contDiff_id.prodMk contDiff_const)).pow 2

/-- The clock weight is positive. -/
theorem clockWeight_pos (d : TailData) (y : ℝ) : 0 < clockWeight d y :=
  sq_pos_of_pos (finalAngular_pos d (y, 0))

/-- The shape exponent is smooth. -/
theorem shapeExponent_contDiff (d : TailData) : ContDiff ℝ ∞ (shapeExponent d) :=
  contDiff_const.sub (sigma_contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const flattenLength))

/-- The shape exponent lies in `[0, 1]`. -/
theorem shapeExponent_bounds (d : TailData) (y : ℝ) :
    0 ≤ shapeExponent d y ∧ shapeExponent d y ≤ 1 := by
  dsimp [shapeExponent]
  constructor <;> linarith [sigma_nonneg ((y - d.core.endpoint) / flattenLength),
    sigma_le_one ((y - d.core.endpoint) / flattenLength)]

/-- On the ideal prefix `y ≤ 0` the clock weight is `P²e^{y/5}`. -/
theorem clockWeight_ideal (d : TailData) {y : ℝ} (hy : y ≤ 0) :
    clockWeight d y = d.core.P ^ 2 * Real.exp ((1 / 5 : ℝ) * y) := by
  have hE : finalAngular d (y, 0) = d.core.P * Real.exp (y / 10) := by
    rw [finalAngular_before d 0 (hy.trans (endpoint_pos d).le)]
    simpa [shape] using (angular_ideal (P := d.core.P) (eta := 0)
      (lam := d.core.lam) d.core.dropLength_pos.le hy)
  have he : Real.exp (y / 10) ^ 2 = Real.exp ((1 / 5 : ℝ) * y) := by cas
  rw [clockWeight, hE, mul_pow, he]

/-- The angular schedule factors as `E(y, η) = E(y, 0)·e^{-ϑ(y) log(1 + η²)}`. -/
private theorem angular_factorization (d : TailData) (y η : ℝ) :
    finalAngular d (y, η) = finalAngular d (y, 0) *
      Real.exp (-shapeExponent d y * Real.log (1 + η ^ 2)) := by
  let s := sigma ((y - d.core.endpoint) / flattenLength)
  have he : -Real.log (1 + η ^ 2) + s * (Real.log (1 + η ^ 2) - Real.log 2) =
      s * (-Real.log 2) + -(1 - s) * Real.log (1 + η ^ 2) := by ring
  have hfac : shape η * Real.exp (s * (Real.log (1 + η ^ 2) - Real.log 2)) =
      Real.exp (s * (-Real.log 2)) * Real.exp (-(1 - s) * Real.log (1 + η ^ 2)) := by
    rw [show shape η = Real.exp (-Real.log (1 + η ^ 2)) by
      rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1 + η ^ 2)]; rfl,
      ← Real.exp_add, he, Real.exp_add]
  unfold finalAngular flattened angular flattenFactor
  dsimp only
  change _ = _
  have h0 : shape (0 : ℝ) = 1 := by norm_num [shape]
  have hl0 : logShape (0 : ℝ) = 0 := by norm_num [logShape]
  rw [h0, hl0]
  simp only [mul_one, zero_sub]
  unfold logShape
  change _ = _
  dsimp only [shapeExponent]
  calc
    _ = (radialAmplitude d.core.P d.core.dropLength d.core.lam y *
      (shape η * Real.exp (s * (Real.log (1 + η ^ 2) - Real.log 2)))) *
        Real.exp (releaseAdjustment d (y - d.releaseStart)) *
          (tailShape d (y - tailStart d) / (1 - d.rho)) := by dsimp [s]; ring
    _ = _ := by rw [hfac]; ring

/-- The squared angular schedule factors as `E(y, η)² = g(y)·(1 + η²)^{-2ϑ(y)}`. -/
theorem angular_square_factorization (d : TailData) (y η : ℝ) :
    finalAngular d (y, η) ^ 2 =
      clockWeight d y * PressureDatum.kernel (shapeExponent d y) η := by
  rw [angular_factorization d y η, mul_pow]
  change clockWeight d y * _ = clockWeight d y * _
  congr 1
  rw [← Real.exp_natCast_mul]
  unfold PressureDatum.kernel
  congr 1
  norm_num
  ring

/-- The clock weight is integrable on `ℝ`. -/
theorem clockWeight_integrable (d : TailData) : Integrable (clockWeight d) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := d.core.endpoint), integrableOn_union]
  have hc := (clockWeight_contDiff d).continuous
  refine ⟨?_, ?_⟩
  · rw [← Iic_union_Ioc_eq_Iic (endpoint_pos d).le, integrableOn_union]
    refine ⟨?_, hc.integrableOn_Ioc⟩
    apply ((integrableOn_exp_mul_Iic (by norm_num : 0 < (1 / 5 : ℝ)) 0).const_mul
      (d.core.P ^ 2)).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    exact (clockWeight_ideal d hy).symm
  · apply (TailEnergyBounds.energyDensity_integrable_postPulse d 0).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (clockWeight_pos d y)]
    have he : 1 ≤ Real.exp y := Real.one_le_exp_iff.mpr ((endpoint_pos d).le.trans hy.le)
    exact le_mul_of_one_le_left (clockWeight_pos d y).le he

/-- The clock weight and shape exponent satisfy the hypotheses of `PressureDatum.Admissible` with
exponent cap one. -/
theorem admissible (d : TailData) :
    PressureDatum.Admissible (clockWeight d) (shapeExponent d) 1 where
  cap_nonneg := by norm_num
  integrable := clockWeight_integrable d
  nonneg := fun y ↦ (clockWeight_pos d y).le
  measurable := (shapeExponent_contDiff d).continuous.measurable
  exponent_nonneg := fun y ↦ (shapeExponent_bounds d y).1
  exponent_le := fun y ↦ (shapeExponent_bounds d y).2

/-- `axisPressure` is the abstract pressure datum of the clock weight and shape exponent. -/
theorem axisPressure_eq (d : TailData) :
    axisPressure d = PressureDatum.pressure (clockWeight d) (shapeExponent d) := by
  funext η
  unfold axisPressure PressureDatum.pressure
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y ↦ angular_square_factorization d y η

/-- The shape exponent equals one on the ideal prefix `y ≤ 0`. -/
theorem shapeExponent_ideal (d : TailData) {y : ℝ} (hy : y ≤ 0) :
    shapeExponent d y = 1 := by
  have hs : (y - d.core.endpoint) / flattenLength ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hy.trans (endpoint_pos d).le)) flattenLength_pos.le
  simp [shapeExponent, sigma_zero hs]

/-- For each `η`, `y ↦ E(y, η)²` is integrable. -/
theorem angular_square_integrable (d : TailData) (η : ℝ) :
    Integrable (fun y ↦ finalAngular d (y, η) ^ 2) := by
  apply (PressureDatum.integrable_kernel (admissible d) η).congr
  exact Filter.Eventually.of_forall fun y ↦ (angular_square_factorization d y η).symm

/-- The axis pressure datum is smooth in `η`. -/
theorem axisPressure_contDiff (d : TailData) : ContDiff ℝ ∞ (axisPressure d) := by
  rw [axisPressure_eq]
  exact PressureDatum.pressure_contDiff (admissible d)

end NavierStokes.SchedulePressure
