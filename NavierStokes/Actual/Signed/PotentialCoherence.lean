/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Signed.Coherence

/-!
# Band-independent signed vector potentials and pressure modes

The signed vector potential is formed from the copy-summed signed coefficient, after the native
cutoffs, by dividing by the carrier as in the exact-curl construction of Lemma 7.7. Multiplying
by `Q ^ (-h)` (and the pressure by `Q ^ (-2A)`) removes the band dependence: two bands give the
same rescaled value at points with the same absolute chart. This transport is first proved on
slow overlaps from the request identity of `SelectedSignedCoherence`. The rescaled fields are
then pulled back to space-time through the cylindrical graph of each band, where any two valid
bands agree. This is the overlap agreement of Section 8.7 for the signed potentials.

## Main definitions

* `potential`, `pressureMode`: the band-`n` curl potential and pressure mode.
* `rescaledPotential`, `rescaledPressureMode`: the same fields normalized by `Q ^ (-h)` and
  `Q ^ (-2A)`.
* `cylindricalPotential`, `cylindricalPressureMode`: the rescaled fields pulled back to
  space-time through band `n`.

## Main results

* `potential_of_request`: the potential transforms with the potential weight once the request
  does.
* `rescaled_eq_of_absolute`: points with the same absolute chart give the same rescaled fields.
* `cylindrical_values_eq`: any two valid bands give the same pulled-back fields.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.7: the potential (7.38) and the physical potentials, the chart ones times `Q^{1/2−A}`;
  Section 8.7: the agreement between charts.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.SelectedSignedCoherence (FullPoint)
open NavierStokes.SelectedSignedStageControls (SignedLabel)

noncomputable section

namespace NavierStokes.SelectedSignedPotentialCoherence

open Set Function Filter HarmonicCalculus
open CorrectionInitialization GaugeStateCoherence
open CorrectionInitialization.SelectedPrimary hiding FullPoint
open SelectedSignedCoherence
open scoped Topology ContDiff

variable {B N0 : ℕ}

/-- The coefficient of the band-`n` vector potential: the phase-normal coefficient of the
copy-summed amplitude, divided by the carrier frequency. -/
noncomputable def potentialCoefficient (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) (x : FullPoint) : ComplexVector :=
  CurlClassBounds.inverseCarrier ((copies l u).common.frequency n) •
    CurlClassBounds.normalCoefficient
      ((copies l u).common.normal fullStrip (SelectedSignedStageControls.directions B) n x)
      ((copies l u).common.amplitude n x)

/-- The band-`n` curl potential of the copy-summed signed coefficient. -/
noncomputable def potential (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) : FullPoint → ComplexVector :=
  (copies l u).common.curlPotential fullStrip (SelectedSignedStageControls.directions B) n

/-- The band-`n` pressure mode, with the carrier phase retained. -/
noncomputable def pressureMode (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) : FullPoint → ℂ :=
  mode ((copies l u).common.frequency n) ((copies l u).common.phase n)
    ((copies l u).common.pressure n)

/-- The potential is the vector mode of `potentialCoefficient`. -/
theorem potential_eq_mode (l : SignedLabel B N0) (u : CorrectionState.State Point) (n : ℕ) :
    potential l u n = vectorMode ((copies l u).common.frequency n) ((copies l u).common.phase n)
      (potentialCoefficient l u n) := rfl

/-- The potential weight `bandVelocityScale / bandScale` is the band ratio to the power `h`. -/
private theorem potential_weight (n m : ℕ) :
    bandVelocityScale h n m / bandScale n m =
      PhysicalParticularWave.ratioPower (ChartScales.Q n) (ChartScales.Q m) h := by
  rw [← velocityWeight_eq, ← radiusWeight_eq, PhysicalParticularWave.velocityWeight,
    PhysicalParticularWave.ratioPower_div (ChartScales.Q_pos n) (ChartScales.Q_pos m)]
  unfold CoordinateAlgebra.A
  ring_nf

/-- The pressure weight is the square of the band velocity scale. -/
private theorem pressure_weight (n m : ℕ) :
    bandVelocityScale h n m * bandVelocityScale h n m =
      PhysicalParticularWave.pressureWeight h (ChartScales.Q n) (ChartScales.Q m) := by
  rw [← velocityWeight_eq, PhysicalParticularWave.velocityWeight,
    PhysicalParticularWave.ratioPower_mul (ChartScales.Q_pos n) (ChartScales.Q_pos m)]
  unfold PhysicalParticularWave.pressureWeight
  ring_nf

/-- Scalar identity for dividing a rescaled coefficient by a rescaled carrier. -/
private theorem inverseCarrier_scale (K L b s c : ℝ)
    (hK : K ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) (hKL : K * b = L) :
    CurlClassBounds.inverseCarrier K * ((c / (b * s) : ℝ) : ℂ) =
      ((c/s : ℝ) : ℂ) * CurlClassBounds.inverseCarrier L := by
  rw [← hKL]
  unfold CurlClassBounds.inverseCarrier
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hK, Complex.ofReal_ne_zero.mpr hb,
    Complex.ofReal_ne_zero.mpr hs]

/-- The potential coefficient transforms with the potential weight once the request does. The
inverse carrier absorbs the phase weight, leaving the velocity scale divided by the radius scale. -/
private theorem potentialCoefficient_of_request (l : SignedLabel B N0)
    (u : CorrectionState.State Point)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (x : FullPoint)
    (hR : request B u n x = coefficientWeight n m ^ 2 • request B u m (chart n m k x)) :
    potentialCoefficient l u n x = (bandVelocityScale h n m / bandScale n m) •
      potentialCoefficient l u m (chart n m k x) := by
  change CurlClassBounds.inverseCarrier (ChartScales.carrier h n) •
      CurlClassBounds.normalCoefficient
        ((chartCoefficients l.2 l.1).normal fullStrip
          (SelectedSignedStageControls.directions B) n x)
        ((copies l u).common.amplitude n x) =
    (bandVelocityScale h n m / bandScale n m) •
      (CurlClassBounds.inverseCarrier (ChartScales.carrier h m) •
        CurlClassBounds.normalCoefficient
          ((chartCoefficients l.2 l.1).normal fullStrip (SelectedSignedStageControls.directions B) m
            (chart n m k x)) ((copies l u).common.amplitude m (chart n m k x)))
  rw [normal_transport l n m k hi, common_amplitude_of_request l u n m k hi x hR,
    PhysicalCurlCovariance.normalCoefficient_scale _ _
      (mul_ne_zero (phaseWeight_ne n m) (bandScale_pos n m).ne')]
  have hs := inverseCarrier_scale (ChartScales.carrier h n) (ChartScales.carrier h m)
    (phaseWeight n m) (bandScale n m) (bandVelocityScale h n m)
    (carrier_pos n).ne' (phaseWeight_ne n m) (bandScale_pos n m).ne' (carrier_phaseWeight n m)
  ext i
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc, hs]

/-- The potential transforms with the potential weight once the request does. -/
private theorem potential_of_request (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (x : FullPoint)
    (hR : request B u n x = coefficientWeight n m ^ 2 • request B u m (chart n m k x)) :
    potential l u n x = (bandVelocityScale h n m / bandScale n m) •
      potential l u m (chart n m k x) := by
  have ha := potentialCoefficient_of_request l u n m k hi x hR
  have hc : carrier ((copies l u).common.frequency n) ((copies l u).common.phase n) x =
      carrier ((copies l u).common.frequency m) ((copies l u).common.phase m) (chart n m k x) :=
    PhysicalCurlCovariance.carrier_eq_of_products (carrier_transport l n m k hi x)
  ext i
  simp only [potential_eq_mode, vectorMode, mode, ha, hc, Pi.smul_apply, Complex.real_smul]
  ring

/-- The pressure mode transforms with the square of the velocity scale once the request does. -/
private theorem pressureMode_of_request (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (x : FullPoint)
    (hR : request B u n x = coefficientWeight n m ^ 2 • request B u m (chart n m k x)) :
    pressureMode l u n x = (bandVelocityScale h n m * bandVelocityScale h n m) •
      pressureMode l u m (chart n m k x) := by
  have ha := common_pressure_of_request l u n m k hi x hR
  have hc : carrier ((copies l u).common.frequency n) ((copies l u).common.phase n) x =
      carrier ((copies l u).common.frequency m) ((copies l u).common.phase m) (chart n m k x) :=
    PhysicalCurlCovariance.carrier_eq_of_products (carrier_transport l n m k hi x)
  simp only [pressureMode, mode, ha, hc, Complex.real_smul, mul_assoc]

/-- The potential normalized by `Q ^ (-h)`, which removes its band dependence. -/
noncomputable def rescaledPotential (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) (x : FullPoint) : ComplexVector :=
  ChartScales.Q n ^ (-h) • potential l u n x

/-- The pressure mode normalized by `Q ^ (-2A)`, which removes its band dependence. -/
noncomputable def rescaledPressureMode (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) (x : FullPoint) : ℂ :=
  ChartScales.Q n ^ (-(2 * CoordinateAlgebra.A h)) • pressureMode l u n x

/-! ## Comparing any two valid current-band representatives -/

/-- Two points with the same absolute chart are related by the chart change. -/
private theorem chart_eq_of_absolute (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) (x y : FullPoint)
    (hxy : SelectedPrimaryCoherence.absoluteChart n x =
      SelectedPrimaryCoherence.absoluteChart m y) :
    chart n m k x = y := by
  apply (SelectedPrimaryCoherence.absoluteChart m).injective
  exact (chart_absolute n m k hi x).trans hxy

/-- Two points with the same absolute chart give the same rescaled potential and pressure mode, when
band `m` lies `k` indices above band `n`. -/
private theorem rescaled_eq_of_absolute_of_index (l : SignedLabel B N0)
    (u : CorrectionState.State Point)
    (H : MeanStateRegularity.PrimitiveData SelectedInitialization.geometry.region
      SelectedInitialization.geometry.patch.a SelectedInitialization.geometry.patch.b
      (commonContext B) u)
    (hfixed : (VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
      (commonContext B) u).pressure = u.pressure)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (HS : PhysicalResidualNaturality.StateOn
      (PhysicalMeanDomain.slowDomain (SelectedInitialCoherence.overlap n m))
      (bandChartEquiv h n m k) (bandVelocityScale h n m) u u n m)
    (x y : FullPoint) (hx : x.1.2.1 ∈ standardRegion.carrier)
    (hy : y.1.2.1 ∈ standardRegion.carrier)
    (hxy : SelectedPrimaryCoherence.absoluteChart n x =
      SelectedPrimaryCoherence.absoluteChart m y) :
    rescaledPotential l u n x = rescaledPotential l u m y ∧
      rescaledPressureMode l u n x = rescaledPressureMode l u m y := by
  obtain rfl := chart_eq_of_absolute n m k hi x y hxy
  have hR := fullRequest_transport u H hfixed n m k hi HS x ⟨hx, hy⟩
  have hQ := PhysicalParticularWave.ratioPower_cancel (ChartScales.Q_pos n) (ChartScales.Q_pos m)
  unfold rescaledPotential rescaledPressureMode
  rw [potential_of_request l u n m k hi x hR, pressureMode_of_request l u n m k hi x hR,
    potential_weight, pressure_weight, PhysicalParticularWave.pressureWeight, smul_smul, smul_smul,
    mul_comm, hQ, mul_comm, hQ]
  exact ⟨rfl, rfl⟩

/-- Two points with the same absolute chart give the same rescaled potential and pressure mode, for
bands in either order. The only coherence input is the coherence `HS` of the incoming state on its
full-fiber overlaps. -/
private theorem rescaled_eq_of_absolute (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (H : MeanStateRegularity.PrimitiveData SelectedInitialization.geometry.region
      SelectedInitialization.geometry.patch.a SelectedInitialization.geometry.patch.b
      (commonContext B) u)
    (hfixed : (VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
      (commonContext B) u).pressure = u.pressure)
    (HS : ∀ n m k, CommonWindow.index h n + k = CommonWindow.index h m →
      PhysicalResidualNaturality.StateOn
        (PhysicalMeanDomain.slowDomain (SelectedInitialCoherence.overlap n m))
        (bandChartEquiv h n m k) (bandVelocityScale h n m) u u n m)
    (n m : ℕ) (x y : FullPoint)
    (hx : x.1.2.1 ∈ standardRegion.carrier) (hy : y.1.2.1 ∈ standardRegion.carrier)
    (hxy : SelectedPrimaryCoherence.absoluteChart n x =
      SelectedPrimaryCoherence.absoluteChart m y) :
    rescaledPotential l u n x = rescaledPotential l u m y ∧
      rescaledPressureMode l u n x = rescaledPressureMode l u m y := by
  rcases le_total (CommonWindow.index h n) (CommonWindow.index h m) with hn | hm
  · have hi : CommonWindow.index h n + (CommonWindow.index h m - CommonWindow.index h n) =
        CommonWindow.index h m := Nat.add_sub_of_le hn
    exact rescaled_eq_of_absolute_of_index l u H hfixed n m _ hi (HS n m _ hi) x y hx hy hxy
  · have hi : CommonWindow.index h m + (CommonWindow.index h n - CommonWindow.index h m) =
        CommonWindow.index h n := Nat.add_sub_of_le hm
    have he :=
      rescaled_eq_of_absolute_of_index l u H hfixed m n _ hi (HS m n _ hi) y x hy hx hxy.symm
    exact ⟨he.1.symm, he.2.symm⟩

/-! ## Pullback to space-time through the cylindrical graph -/

/-- The band-`n` native point of a space-time point. `commonGraph` orders the slow coordinates as
`(Z, T)` and the correction state as `(T, Z)`, so the swap is explicit. -/
noncomputable def nativePoint (n : ℕ) (z : ProblemStatement.SpaceTime) : FullPoint :=
  PhysicalResidualTZ.swapCylinder
    ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).map z)

/-- The native point has the physical lift as its absolute chart. -/
theorem nativePoint_absolute (n : ℕ) (z : ProblemStatement.SpaceTime) (hr : 0 < z.2 0) :
    SelectedPrimaryCoherence.absoluteChart n (nativePoint n z) =
      SelectedPrimaryCoherence.physicalLift z :=
  SelectedPrimaryCoherence.absoluteChart_physical n hr

/-- The native point depends smoothly on the space-time point off the axis. -/
theorem nativePoint_smoothAt (n : ℕ) (z : ProblemStatement.SpaceTime) (hr : 0 < z.2 0) :
    ContDiffAt ℝ ∞ (nativePoint n) z :=
  PhysicalResidualTZ.swapCylinder.contDiff.contDiffAt.comp z
    ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) h (CommonWindow.index h n)).map_smoothAt
      (mul_pos (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _) hr).ne')

/-- The rescaled potential pulled back to space-time through band `n`. -/
noncomputable def cylindricalPotential (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) (z : ProblemStatement.SpaceTime) : ComplexVector :=
  rescaledPotential l u n (nativePoint n z)

/-- The rescaled pressure mode pulled back to space-time through band `n`. -/
noncomputable def cylindricalPressureMode (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (n : ℕ) (z : ProblemStatement.SpaceTime) : ℂ :=
  rescaledPressureMode l u n (nativePoint n z)

/-- The space-time points off the axis whose band-`n` slow coordinate lies in the standard
region. -/
noncomputable def physicalDomain (n : ℕ) : Set ProblemStatement.SpaceTime :=
  {z | 0 < z.2 0 ∧ (nativePoint n z).1.2.1 ∈ standardRegion.carrier}

/-- Any two bands valid at a space-time point give the same pulled-back potential and pressure
mode. -/
theorem cylindrical_values_eq (l : SignedLabel B N0) (u : CorrectionState.State Point)
    (H : MeanStateRegularity.PrimitiveData SelectedInitialization.geometry.region
      SelectedInitialization.geometry.patch.a SelectedInitialization.geometry.patch.b
      (commonContext B) u)
    (hfixed : (VariableGaugeMean.reconstructState SelectedInitialization.geometry.gauge
      (commonContext B) u).pressure = u.pressure)
    (HS : ∀ n m k, CommonWindow.index h n + k = CommonWindow.index h m →
      PhysicalResidualNaturality.StateOn
        (PhysicalMeanDomain.slowDomain (SelectedInitialCoherence.overlap n m))
        (bandChartEquiv h n m k) (bandVelocityScale h n m) u u n m)
    (n m : ℕ) (z : ProblemStatement.SpaceTime) (hn : z ∈ physicalDomain n)
    (hm : z ∈ physicalDomain m) :
    cylindricalPotential l u n z = cylindricalPotential l u m z ∧
      cylindricalPressureMode l u n z = cylindricalPressureMode l u m z :=
  rescaled_eq_of_absolute l u H hfixed HS n m _ _ hn.2 hm.2
    ((nativePoint_absolute n z hn.1).trans (nativePoint_absolute m z hn.1).symm)

end NavierStokes.SelectedSignedPotentialCoherence
