/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedNodes
public import NavierStokes.Unforced.Cert.Data
public import PDE.Analysis.Complex.Definitions

/-!
# The defect, the actuators and the pins of an extended certificate in the abstract spaces

The defect, the actuators and the pins of an extended certificate are fields on space-time, while
the fixed point argument works in Hilbert spaces of curves in time.
`Breakdown.Cert.extendedDataHolds_of` derives from three node propositions that they define elements
and operators of these spaces with the bounds of the certificate, for example
`‖defectH q‖ ≤ defectBound q`. The bounds are those that the certificate states, and they are
transferred, not checked. `NavierStokes.Unforced.Cert.ExtendedMain` uses it.

## Motivation

The fixed point argument works in Hilbert spaces of curves in time. The data of an extended
certificate are fields on space-time: the defect of the approximate profile, the actuators
(the extra forces) and the pins (fields that fix linear functionals of the gradient). This
module shows that these fields define elements and operators of the abstract spaces with the
bounds that the certificate states. It serves the fixed point argument that leads from an
extended certificate to a weak profile (question `unforced`); the chains certificate and cell
reach it.

## The idea

The defect of an extended certificate is written with the weak second derivative of the
profile and a field in the place of the pressure gradient (`weakDefectField`). It is
measurable and periodic because each of its terms is, and it is square integrable over a
period by the clause `defect_l2`. The solenoidal projection does not increase norms, so the
element `defectH q` of the abstract space has norm at most `defectBound q`, and it pairs with
test fields like the defect itself. The same holds for the actuators, with the inequality of
Cauchy and Schwarz for the sum over the actuators. Each pin is square integrable over a
period, so the pairing of the gradient with it is a bounded functional, and for a reading of
`u` it equals the integral `pinValue`.

## Main results

* **all** `Breakdown.Cert.extendedDataHolds_of`: from `ProjectionHolds`, `TestPairingHolds`
  and `ReadingEnergyHolds`, the proposition `ExtendedDataHolds`. For every extended
  certificate and every parameter `q` of `d.params`: the defect is a periodic square
  integrable field; `defectH q` pairs with test fields like the defect and
  `‖defectH q‖ ≤ defectBound q`; the operator `actuatorH` pairs with test fields like
  `Σ κᵢ bᵢ` and `‖actuatorH κ‖ ≤ actuatorBound |κ|`; an operator with the property `PinSpec`
  exists; and `pinMap u i = pinValue (d.pin i) G` for every reading `(v, G, H)` of `u`.
* **all** `Breakdown.Cert.defect_isPeriodicField` (in `NavierStokes.Unforced.Cert.ExtendedNodes`)
  and `Breakdown.Cert.Internal.ExtendedData.defect_norm`: the first two statements on the defect.
* **all** `Breakdown.Cert.Internal.ExtendedData.actuator_pairing` and
  `Breakdown.Cert.Internal.ExtendedData.actuator_norm_le`: the two statements on the
  actuators.
* **all** `Breakdown.Cert.Internal.ExtendedData.exists_pinSpec` and
  `Breakdown.Cert.Internal.ExtendedData.pinMap_eq`: the two statements on the pins.

And 10 further lemmas on measurability, periodicity and integrability.

## Relations

The module follows `NavierStokes.Unforced.Cert.Data`. The data of the extended certificate
enter through `Breakdown.ExtendedCertificateData.toCertificateData`, and the defect is
`Breakdown.weakDefectField` of `NavierStokes.Unforced.Cert.ExtendedStatement`. The
proposition `Breakdown.Cert.ExtendedDataHolds` is stated in
`NavierStokes.Unforced.Cert.ExtendedNodes`. The theorem is a node of
`Breakdown.extended_certificate_orbit_proved` and a hypothesis of
`Breakdown.Cert.extendedDataContinuityHolds_of`.

## What stays open

The bounds are those that the certificate states: the module transfers them to the abstract
spaces and does not check them. The three propositions in the hypotheses are proved in other
modules.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Filter

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.ExtendedData

open Internal.Data

theorem defect_norm (h1 : ProjectionHolds) {k : ℕ} {d : ExtendedCertificateData k}
    (hd : IsExtendedCertificate d) {q : Fin k → ℝ} (hq : q ∈ d.params) :
    ‖d.defectH q‖ ≤ d.defectBound q := by
  have hb := hd.defect_nonneg q hq
  have hsq : ‖d.defectH q‖ ^ 2 ≤ d.defectBound q ^ 2 :=
    (norm_physToHH_sq_le h1 (defect_isPeriodicField hd hq)).trans
      (ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) (hd.defect_l2 q hq))
  nlinarith [norm_nonneg (d.defectH q), hb.1]

theorem actuator_fin {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d)
    (i : Fin k) : periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)).trans hd.actuator_norm)

theorem pin_fold_meas {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d)
    (i : Fin k) : AEStronglyMeasurable
      (fun z : ℝ × Space => d.pin i (circleRep (z.1 : UnitAddCircle)) z.2) volume :=
  aestronglyMeasurable_fold (hd.pin_measurable i)

theorem pin_fold_period {k : ℕ} (d : ExtendedCertificateData k) (i : Fin k) :
    periodLIntegral (fun σ y => matSq (d.pin i (circleRep (σ : UnitAddCircle)) y)) =
      periodLIntegral (fun σ y => matSq (d.pin i σ y)) := by
  unfold periodLIntegral
  rw [setLIntegral_congr Ico_ae_eq_Icc.symm, setLIntegral_congr Ico_ae_eq_Icc.symm]
  exact setLIntegral_congr_fun measurableSet_Ico fun σ hσ => by
    simp only [circleRep_coe hσ]

theorem pin_fold_fin {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d)
    (i : Fin k) (j : Fin 3) :
    ∫⁻ σ in Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal
      (‖d.pin i (circleRep (σ : UnitAddCircle)) y (unitVector j)‖ ^ 2) < ⊤ := by
  refine lt_of_le_of_lt ?_ ((pin_fold_period d i).symm ▸ hd.pin_finite i)
  refine lintegral_mono fun σ => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
  exact Finset.single_le_sum (f := fun l : Fin 3 =>
    ‖d.pin i (circleRep (σ : UnitAddCircle)) y (unitVector l)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem exists_pin_curve {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d)
    (i : Fin k) (j : Fin 3) : ∃ c : Lp (α := UnitAddCircle) L2R 2,
      ∀ᵐ t : UnitAddCircle, (c t : Space → Space) =ᵐ[volume]
        fun y => d.pin i (circleRep t) y (unitVector j) := by
  obtain ⟨c, hc, -⟩ := exists_curve_of_joint
    (fun σ y => d.pin i (circleRep (σ : UnitAddCircle)) y (unitVector j))
    (((ContinuousLinearMap.apply ℝ Space (unitVector j)).continuous.comp_aestronglyMeasurable
      (pin_fold_meas hd i)).congr (ae_of_all _ fun z => rfl))
    (fun σ y => by simp only [circleRep_coe_add_one]) (pin_fold_fin hd i j)
  exact ⟨c, (ae_coe_iff _).2 hc⟩

theorem exists_pinSpec {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d) :
    ∃ T, PinSpec d.toCertificateData T := by
  choose cp hcp using exists_pin_curve hd
  exact ⟨pinCLM cp, pinSpec_pinCLM d.toCertificateData cp hcp⟩

theorem pinMap_eq (h3 : ReadingEnergyHolds) {k : ℕ} {d : ExtendedCertificateData k}
    (hd : IsExtendedCertificate d) {u : XX} {v G H} (hr : IsReadingOf u v G H) (i : Fin k) :
    pinMap d.toCertificateData u i = pinValue (d.pin i) G := by
  have hex := exists_pinSpec hd
  have hpm : PinSpec d.toCertificateData (pinMap d.toCertificateData) := by
    unfold pinMap
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have hw : IsAdmissibleWeight d.weightFn d.weight :=
    ⟨hd.weight_pos, hd.weightFn_measurable, hd.weightFn_lower, ⟨d.weightMax, hd.weightFn_upper⟩⟩
  have hχ := (h3 d.weightFn d.weight hw u v G H hr).2.2
    (fun σ y => d.pin i (circleRep (σ : UnitAddCircle)) y) (pin_fold_meas hd i)
    (fun σ y => by simp only [circleRep_coe_add_one])
    (by rw [pin_fold_period d i]; exact hd.pin_finite i)
  have hval : pinValue (fun σ y => d.pin i (circleRep (σ : UnitAddCircle)) y) G =
      pinValue (d.pin i) G := by
    unfold pinValue
    rw [integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ico]
    exact setIntegral_congr_fun measurableSet_Ico fun σ hσ => by
      simp only [circleRep_coe hσ]
  rw [hpm u i, ← hval, hχ]
  simp only [coe_circleRep, sliceOf]
  rfl

theorem actuator_pairing (h2 : TestPairingHolds) {k : ℕ} {d : ExtendedCertificateData k}
    (hd : IsExtendedCertificate d) (κ : Fin k → ℝ) (φ : ℝ → Space → Space)
    (hφ : IsSpaceTimeTestField φ) :
    inner ℝ (actuatorH d.toCertificateData κ) (testInHH φ) =
      ∫ z : ℝ × Space, inner ℝ (∑ i, κ i • d.actuator i z.1 z.2) (φ z.1 z.2) := by
  choose c hc _ using fun i => exists_curve_of_joint (d.actuator i) (actuator_periodicField hd i).1
    (actuator_periodicField hd i).2.1 (actuator_periodicField hd i).2.2
  have hcF : ∀ᵐ σ : ℝ, ((∑ i, κ i • c i) (σ : UnitAddCircle) : Space → Space) =ᵐ[volume]
      fun y => ∑ i, κ i • d.actuator i σ y := actuator_sum_curve (d := d.toCertificateData) κ c hc
  have hper : IsTimePeriodic (fun σ y => ∑ i, κ i • d.actuator i σ y) := fun σ y =>
    Finset.sum_congr rfl fun i _ => by rw [hd.actuator_periodic i σ y]
  have hFa : IsPeriodicField (fun σ y => ∑ i, κ i • d.actuator i σ y) :=
    ⟨Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hd.actuator_measurable i).const_smul (κ i),
      hper, by rw [periodLIntegral_eq_of_curve _ hcF]; exact ENNReal.ofReal_lt_top⟩
  have e1 : physToHH (fun σ y => ∑ i, κ i • d.actuator i σ y) =
      ContinuousLinearMap.compLpL 2 volume solProj (∑ i, κ i • c i) := physToHH_eq hper _ hcF
  have e2 : ∀ i, physToHH (d.actuator i) = ContinuousLinearMap.compLpL 2 volume solProj (c i) :=
    fun i => physToHH_eq (hd.actuator_periodic i) (c i) (hc i)
  have hA : actuatorH d.toCertificateData κ =
      ∑ i, κ i • ContinuousLinearMap.compLpL 2 volume solProj (c i) :=
    (actuatorH_apply d.toCertificateData κ).trans
      (Finset.sum_congr rfl fun i _ => congrArg (fun x => κ i • x) (e2 i))
  have hA' : actuatorH d.toCertificateData κ = physToHH (fun σ y => ∑ i, κ i • d.actuator i σ y) :=
    hA.trans ((compLpL_sum solProj κ c).symm.trans e1.symm)
  exact (congrArg (fun x => inner ℝ x (testInHH φ)) hA').trans (h2 _ hFa φ hφ)

theorem actuator_norm_le (h1 : ProjectionHolds) {k : ℕ} {d : ExtendedCertificateData k}
    (hd : IsExtendedCertificate d) (κ : Fin k → ℝ) :
    ‖actuatorH d.toCertificateData κ‖ ≤ d.actuatorBound * vecNorm κ := by
  rw [actuatorH_apply]
  have hx : ∀ i, ‖physToHH (d.actuator i)‖ ^ 2 ≤
      (periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2)).toReal := fun i =>
    norm_physToHH_sq_le h1 (actuator_periodicField hd i)
  have hsum : ∑ i, ‖physToHH (d.actuator i)‖ ^ 2 ≤ d.actuatorBound ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => hx i).trans ?_
    rw [← ENNReal.toReal_sum fun i _ => actuator_fin hd i]
    exact ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hd.actuator_norm
  have hs : Real.sqrt (∑ i, ‖physToHH (d.actuator i)‖ ^ 2) ≤ d.actuatorBound := by
    rw [← Real.sqrt_sq hd.actuatorBound_nonneg]
    exact Real.sqrt_le_sqrt hsum
  calc ‖∑ i, κ i • physToHH (d.actuator i)‖ ≤ ∑ i, ‖κ i • physToHH (d.actuator i)‖ :=
        norm_sum_le _ _
    _ = ∑ i, |κ i| * ‖physToHH (d.actuator i)‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ Real.sqrt (∑ i, |κ i| ^ 2) * Real.sqrt (∑ i, ‖physToHH (d.actuator i)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = vecNorm κ * Real.sqrt (∑ i, ‖physToHH (d.actuator i)‖ ^ 2) := by
        simp only [sq_abs, vecNorm]
    _ ≤ vecNorm κ * d.actuatorBound :=
        mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
    _ = d.actuatorBound * vecNorm κ := mul_comm _ _

end Internal.ExtendedData

open Internal.ExtendedData

/-- The defect, the actuators and the pins of an extended certificate have their bounds in the
abstract spaces. This is `ExtendedDataHolds`, derived from `ProjectionHolds`, `TestPairingHolds` and
`ReadingEnergyHolds`: the defect is a periodic field, `defectH q` and `actuatorH` pair with test
fields like the defect and the actuators, with `‖defectH q‖ ≤ defectBound q`, and the pins have an
operator with `PinSpec`. The proof collects `defect_isPeriodicField`, `defect_norm`,
`actuator_pairing`, `actuator_norm_le`, `exists_pinSpec` and `pinMap_eq`. -/
theorem extendedDataHolds_of (h1 : ProjectionHolds) (h2 : TestPairingHolds)
    (h3 : ReadingEnergyHolds) : ExtendedDataHolds := fun _ hd _ hq =>
  ⟨defect_isPeriodicField hd hq, fun φ hφ => h2 _ (defect_isPeriodicField hd hq) φ hφ, defect_norm h1 hd hq,
    fun κ φ hφ => actuator_pairing h2 hd κ φ hφ, fun κ => actuator_norm_le h1 hd κ,
    exists_pinSpec hd, fun _ _ _ _ hr i => pinMap_eq h3 hd hr i⟩

end Breakdown.Cert
