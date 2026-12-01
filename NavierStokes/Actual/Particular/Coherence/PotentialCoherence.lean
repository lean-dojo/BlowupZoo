/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Particular.Coherence.Basic

/-!
# Band coherence of the particular potential

The particular wave of step (i) of Proposition 9.6 is realized as the curl of a vector potential
(Section 7.4). For the band charts of Section 6.1 to agree on their overlaps, the potential of
band `n` must be the potential of band `m` pulled back along the band map and multiplied by
`(Q_n/Q_m)^h`, one half below the velocity weight. The harmonic pressure scales with the square
of the velocity weight. Both identities hold for the common coefficient of the current copy,
including its cutoffs. The potential is transported before the curl is taken, and the derivative
identity uses an invertible linear chart, so no smoothness of the phase is needed.

## Main definitions

* `potential`: the curl potential of the current common coefficient.
* `pressureMode`: the harmonic pressure of the current common coefficient.

## Main results

* `vectorPotential_equiv`: pulling a vector potential back along an invertible linear chart.
* `potential_band`: the potentials of two bands match with the weight `(Q_n/Q_m)^h`.
* `pressureMode_band`: the harmonic pressures match with the pressure weight.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.6, Step 1: the increments as curls of potentials; Lemma 7.7: the
  physical potentials and pressures, the chart ones times `Q^{1/2−A}` and `Q^{−2A}`; Section 8.7:
  the agreement between charts.
-/

open NavierStokes.SelectedParticularStageControls (Label)

noncomputable section

namespace NavierStokes.SelectedParticularPotentialCoherence

open Set Function Filter HarmonicCalculus PhysicalParticularWave
open CorrectionInitialization
open CorrectionInitialization.SelectedPrimary hiding Label
open scoped Topology ContDiff

section ExactCalculus

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pulling a vector potential back along an invertible linear chart that scales the radius by `s`
multiplies it by `c / s`. The phase scale `b` cancels against the inverse carrier; the chart also
covers the convention for a nonexistent derivative. -/
private theorem vectorPotential_equiv (e : E ≃L[ℝ] F) {s b K L : ℝ}
    (hs : s ≠ 0) (hb : b ≠ 0) (hK : K ≠ 0) (hKL : K * b = L)
    (r : E → ℝ) (R : F → ℝ) (Sr St Sz : E → E) (Vr Vt Vz : F → F)
    (hr : ∀ x, R (e x) = s * r x)
    (hDr : ∀ x, e (Sr x) = s • Vr (e x))
    (hDt : ∀ x, e (St x) = Vt (e x))
    (hDz : ∀ x, e (Sz x) = s • Vz (e x)) (c : ℝ)
    (Φ : F → ℝ) (a : F → ComplexVector) (x : E) :
    CurlClassBounds.vectorPotential K r Sr St Sz
      (fun y ↦ b * Φ (e y)) (fun y ↦ c • a (e y)) x =
      (c / s) • CurlClassBounds.vectorPotential L R Vr Vt Vz Φ a (e x) := by
  have hN := SelectedPrimaryCoherence.phaseNormal_equiv e hs r R Sr St Sz Vr Vt Vz
    hr hDr hDt hDz b Φ x
  have hphase : carrier K (fun y ↦ b * Φ (e y)) x = carrier L Φ (e x) :=
    PhysicalCurlCovariance.carrier_eq_of_products (by rw [← mul_assoc, hKL])
  have hscale : CurlClassBounds.inverseCarrier K * ((c / (b * s) : ℝ) : ℂ) =
      ((c / s : ℝ) : ℂ) * CurlClassBounds.inverseCarrier L := by
    rw [← hKL]
    unfold CurlClassBounds.inverseCarrier
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hK, Complex.ofReal_ne_zero.mpr hb,
      Complex.ofReal_ne_zero.mpr hs]
  ext i
  simp only [CurlClassBounds.vectorPotential, vectorMode, mode, CurlClassBounds.coefficient,
    hN, PhysicalCurlCovariance.normalCoefficient_scale _ _ (mul_ne_zero hb hs) c,
    hphase, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc (CurlClassBounds.inverseCarrier K), hscale]
  ring

end ExactCalculus

/-- The velocity weight divided by `(Q/Q_r)^{1/2}` is the potential weight `(Q/Q_r)^h`. -/
private theorem potential_weight {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr) (h : ℝ) :
    velocityWeight h Q Qr / ratioPower Q Qr (1 / 2) = ratioPower Q Qr h := by
  rw [velocityWeight, ratioPower_div hQ hQr]
  congr 1
  unfold CoordinateAlgebra.A
  ring

variable {B N0 : ℕ}

/-- The curl potential of the current common coefficient of harmonic `j` in band `n`. -/
noncomputable def potential (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) (n : ℕ) : WaveSpace → ComplexVector :=
  (SelectedReferenceRebase.currentCoefficients x l j).curlPotential
    (UniformBlockBounds.nativeStrip
      SelectedParticularStageControls.associatedStrip)
    (SelectedParticularStageControls.directions (B := B)) n

/-- The harmonic pressure of the current common coefficient, with the same carrier. -/
noncomputable def pressureMode (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) (n : ℕ) : WaveSpace → ℂ :=
  mode ((SelectedReferenceRebase.currentCoefficients x l j).frequency n)
    ((SelectedReferenceRebase.currentCoefficients x l j).phase n)
    ((SelectedReferenceRebase.currentCoefficients x l j).pressure n)

/-- The potential is the curl potential of the common copy coefficient. -/
theorem potential_eq_copyData (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) (n : ℕ) :
    potential x l j n = (SelectedParticularCoherence.copyData x l j).common.curlPotential
      (UniformBlockBounds.nativeStrip
        SelectedParticularStageControls.associatedStrip)
      (SelectedParticularStageControls.directions (B := B)) n := rfl

/-- The harmonic pressure is the mode of the common copy pressure on the background carrier. -/
theorem pressureMode_eq_copyData (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) (n : ℕ) :
    pressureMode x l j n =
      mode ((SelectedParticularCoherence.copyData x l j).background.frequency n)
      ((SelectedParticularCoherence.copyData x l j).background.phase n)
      ((SelectedParticularCoherence.copyData x l j).common.pressure n) := rfl

/-- The potential written out as a vector potential with frequency `j ω_n`. -/
theorem potential_eq (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) (n : ℕ) :
    potential x l j n = CurlClassBounds.vectorPotential
      ((j : ℝ) * (x.coefficients.blocks l).frequency n) (fun y : WaveSpace ↦ y.1.1.1)
      ((SelectedParticularStageControls.directions (B := B)).radialField n)
      (fun _ ↦ (SelectedParticularStageControls.directions (B := B)).angular)
      ((SelectedParticularStageControls.directions (B := B)).axialField
        (UniformBlockBounds.nativeStrip
          SelectedParticularStageControls.associatedStrip) n)
      ((SelectedReferenceRebase.currentCoefficients x l j).phase n)
      ((SelectedReferenceRebase.currentCoefficients x l j).amplitude n) := rfl

/-- If the amplitudes of bands `n` and `m` match with the velocity weight at `z` and the phases
match near `z`, the potentials match with the potential weight. Only the phase needs a germ, since
the amplitude is not differentiated. -/
private theorem potential_band_of_germ (x : CorrectionStep.CycleState (Label B N0))
    (l : Label B N0) (j : ℤ) (n m : ℕ)
    (hKn : (j : ℝ) * (x.coefficients.blocks l).frequency n ≠ 0)
    (hKm : (j : ℝ) * (x.coefficients.blocks l).frequency m ≠ 0) (z : WaveSpace)
    (ha : (SelectedReferenceRebase.currentCoefficients x l j).amplitude n z =
      velocityWeight h (ChartScales.Q n) (ChartScales.Q m) •
        (SelectedReferenceRebase.currentCoefficients x l j).amplitude m
          (SelectedParticularCoherence.bandMap n m z))
    (hp : (SelectedReferenceRebase.currentCoefficients x l j).phase n =ᶠ[𝓝 z]
      fun y ↦ (((j : ℝ) * (x.coefficients.blocks l).frequency m) /
        ((j : ℝ) * (x.coefficients.blocks l).frequency n)) *
          (SelectedReferenceRebase.currentCoefficients x l j).phase m
            (SelectedParticularCoherence.bandMap n m y)) :
    potential x l j n z = ratioPower (ChartScales.Q n) (ChartScales.Q m) h •
      potential x l j m (SelectedParticularCoherence.bandMap n m z) := by
  let d := SelectedParticularStageControls.directions (B := B)
  let s := UniformBlockBounds.nativeStrip
    SelectedParticularStageControls.associatedStrip
  rw [potential_eq, potential_eq]
  rw [PhysicalCurlCovariance.vectorPotential_congr
    ((j : ℝ) * (x.coefficients.blocks l).frequency n) (fun y : WaveSpace ↦ y.1.1.1)
    (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
    (b := fun y ↦ velocityWeight h (ChartScales.Q n) (ChartScales.Q m) •
      (SelectedReferenceRebase.currentCoefficients x l j).amplitude m
        (SelectedParticularCoherence.bandMap n m y)) hp ha]
  have he := vectorPotential_equiv (SelectedParticularCoherence.bandMap n m)
    (L := (j : ℝ) * (x.coefficients.blocks l).frequency m)
    (ratioPower_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m) _).ne'
    (div_ne_zero hKm hKn) hKn (by field_simp [hKn, (mul_ne_zero_iff.mp hKn).2])
    (fun y ↦ y.1.1.1) (fun y ↦ y.1.1.1)
    (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
    (d.radialField m) (fun _ ↦ d.angular) (d.axialField s m)
    (SelectedParticularCoherence.bandMap_radius n m)
    (SelectedParticularCoherence.bandMap_radial B n m)
    (SelectedParticularCoherence.bandMap_angular B n m)
    (SelectedParticularCoherence.bandMap_axial B n m)
    (velocityWeight h (ChartScales.Q n) (ChartScales.Q m))
    ((SelectedReferenceRebase.currentCoefficients x l j).phase m)
    ((SelectedReferenceRebase.currentCoefficients x l j).amplitude m) z
  simpa only [potential_weight (ChartScales.Q_pos n) (ChartScales.Q_pos m)] using he

/-- On the overlap of bands `n` and `m`, the potential of band `n` is `(Q_n/Q_m)^h` times the
potential of band `m` along the band map. The inputs are source continuity, support and order, and
the comparison of the incoming state and blocks. -/
theorem potential_band (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    (I : SelectedParticularCoherence.SourceInputs x l)
    (hfrequency : ∀ n, (x.coefficients.blocks l).frequency n = ChartScales.carrier h n)
    {V : Set Plane} (hV : IsOpen V) (htime : ∀ s ∈ V, 0 < s.1)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (hmap : MapsTo (GaugeStateCoherence.bandSlowEquiv h n m) V standardRegion.carrier)
    (HS : SelectedReferenceRebase.StateComparison x V n m k)
    (HB : SelectedReferenceRebase.BlockComparison x l V n m k)
    (j : ℤ) (hj : j ≠ 0) (z : WaveSpace) (hz : z ∈ SelectedParticularCoherence.waveDomain V) :
    potential x l j n z = ratioPower (ChartScales.Q n) (ChartScales.Q m) h •
      potential x l j m (SelectedParticularCoherence.bandMap n m z) := by
  have hf (a : ℕ) : (x.coefficients.blocks l).frequency a ≠ 0 := by
    rw [hfrequency]
    exact (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h a)).ne'
  apply potential_band_of_germ x l j n m
    (mul_ne_zero (by exact_mod_cast hj) (hf n))
    (mul_ne_zero (by exact_mod_cast hj) (hf m)) z
  · exact (SelectedParticularCoherence.raw_outputs x l I hfrequency hV htime n m k hi HS HB
      j hj z hz (by rw [SelectedParticularCoherence.parameterChange_slow]; exact hmap hz)).1
  · filter_upwards [(SelectedParticularCoherence.waveDomain_open hV).mem_nhds hz] with y hy
    exact SelectedParticularCoherence.phase_band x l n m k hi HB j hj (hf n) (hf m) y hy

/-- On the overlap of bands `n` and `m`, the harmonic pressures match with the pressure weight, the
square of the velocity weight. -/
theorem pressureMode_band (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    (I : SelectedParticularCoherence.SourceInputs x l)
    (hfrequency : ∀ n, (x.coefficients.blocks l).frequency n = ChartScales.carrier h n)
    {V : Set Plane} (hV : IsOpen V) (htime : ∀ s ∈ V, 0 < s.1)
    (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (hmap : MapsTo (GaugeStateCoherence.bandSlowEquiv h n m) V standardRegion.carrier)
    (HS : SelectedReferenceRebase.StateComparison x V n m k)
    (HB : SelectedReferenceRebase.BlockComparison x l V n m k)
    (j : ℤ) (hj : j ≠ 0) (z : WaveSpace) (hz : z ∈ SelectedParticularCoherence.waveDomain V) :
    pressureMode x l j n z = pressureWeight h (ChartScales.Q n) (ChartScales.Q m) •
      pressureMode x l j m (SelectedParticularCoherence.bandMap n m z) := by
  have hf (a : ℕ) : (x.coefficients.blocks l).frequency a ≠ 0 := by
    rw [hfrequency]
    exact (Scaling.carrier_frequency_pos (ChartScales.epsilon_pos h a)).ne'
  have hKn : (j : ℝ) * (x.coefficients.blocks l).frequency n ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hj) (hf n)
  have ha := (SelectedParticularCoherence.raw_outputs x l I hfrequency hV htime n m k hi HS HB
    j hj z hz (by rw [SelectedParticularCoherence.parameterChange_slow]; exact hmap hz)).2.1
  have hc : carrier ((j : ℝ) * (x.coefficients.blocks l).frequency n)
      ((SelectedReferenceRebase.currentCoefficients x l j).phase n) z =
      carrier ((j : ℝ) * (x.coefficients.blocks l).frequency m)
        ((SelectedReferenceRebase.currentCoefficients x l j).phase m)
        (SelectedParticularCoherence.bandMap n m z) :=
    PhysicalCurlCovariance.carrier_eq_of_products (by
      rw [SelectedParticularCoherence.phase_band x l n m k hi HB j hj (hf n) (hf m) z hz,
        ← mul_assoc,
        mul_div_cancel₀ _ hKn])
  change mode ((j : ℝ) * (x.coefficients.blocks l).frequency n) _ _ z =
    _ • mode ((j : ℝ) * (x.coefficients.blocks l).frequency m) _ _ _
  simp only [mode, ha, hc, Complex.real_smul, mul_assoc]

end NavierStokes.SelectedParticularPotentialCoherence
