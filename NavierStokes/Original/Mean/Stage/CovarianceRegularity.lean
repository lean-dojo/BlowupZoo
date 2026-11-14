/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Mean.Gauge.Balance.DebtIncrement
import Core.Integration.ParameterIntegral

/-!
# Regularity of covariances of the harmonic state

The mean equations of Section 8 are driven by the angular covariance of the
waves, whose linearization is the subject of Section 7.3. The covariance of a
finite harmonic state and the covariance increment of a new wave are smooth
and supported in the moving radial annulus, which is the regularity the gauge
debt increment needs. The harmonic fields are summed before the angular
integral is taken. Smoothness of that integral is
`Core.ParameterIntegral.contDiffOn`, so no covariance regularity or covariance
formula is an input.
-/

open NavierStokes.GaugeDebtIncrement (Point)

noncomputable section

namespace NavierStokes.WaveStateRegularity

open Set Function Filter MeasureTheory CorrectionState HarmonicFields
open scoped Topology ContDiff BigOperators Interval

variable {D : Type} {ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Every component of every mode is smooth on the lifted domain `Ω × ℝ`. -/
noncomputable def AngularSmooth (Ω : Set D) (u : Oscillation D) : Prop :=
  ∀ n i, ContDiffOn ℝ ∞ (fun p ↦ u n p i) (HarmonicResidual.liftDomain Ω)

/-- Angular smoothness is closed under addition. -/
theorem AngularSmooth.add {Ω : Set D} {u v : Oscillation D}
    (hu : AngularSmooth Ω u) (hv : AngularSmooth Ω v) : AngularSmooth Ω (u + v) :=
  fun n i ↦ (hu n i).add (hv n i)

/-- The angular average of smooth modes is smooth. -/
private theorem angularAverage_smooth {Ω : Set D} (hΩ : IsOpen Ω)
    {f : OscillatoryScalar D}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (HarmonicResidual.liftDomain Ω)) :
    MeanIncrementBounds.SmoothOn Ω (angularAverage f) := by
  intro n
  exact (Core.ParameterIntegral.contDiffOn hΩ (hf n) 0 (2 * Real.pi)).div_const (2 * Real.pi)

/-- The bilinear covariance of two angularly smooth oscillations is smooth. -/
theorem bilinearCovariance_smooth {Ω : Set D} (hΩ : IsOpen Ω)
    {u v : Oscillation D} (hu : AngularSmooth Ω u) (hv : AngularSmooth Ω v) (i j : Fin 3) :
    MeanIncrementBounds.SmoothOn Ω (bilinearCovariance u v i j) :=
  angularAverage_smooth hΩ (fun n ↦ (hu n i).mul (hv n j))

/-- The covariance increment of two angularly smooth oscillations is smooth. -/
private theorem covarianceIncrement_smooth {Ω : Set D} (hΩ : IsOpen Ω)
    {u w : Oscillation D} (hu : AngularSmooth Ω u) (hw : AngularSmooth Ω w) (i j : Fin 3) :
    MeanIncrementBounds.SmoothOn Ω (SignedMeanGain.covarianceIncrement u w i j) :=
  (bilinearCovariance_smooth hΩ (hu.add hw) (hu.add hw) i j).sub
    (bilinearCovariance_smooth hΩ hu hu i j)

/-! ## Support in the moving radial annulus -/

/-- Every mode component, at every angle, is supported in the moving annulus
`q a ≤ R ≤ q b`. -/
noncomputable def WaveSupport {coord : ℝ} (U : LocalSignedRequest.SlowRegion coord)
    (a b : ℝ) (u : Oscillation Point) : Prop :=
  ∀ n θ i, VariableGaugeMean.SupportedGauge a b (VariableGaugeMean.qLength coord)
    U.carrier (fun x ↦ u n (x, θ) i)

/-- Annular wave support is closed under addition. -/
theorem WaveSupport.add {coord a b : ℝ} {U : LocalSignedRequest.SlowRegion coord}
    {u v : Oscillation Point} (hu : WaveSupport U a b u) (hv : WaveSupport U a b v) :
    WaveSupport U a b (u + v) := by
  intro n θ i x hx hn
  by_cases hz : u n (x, θ) i = 0
  · exact hv n θ i x hx (fun hv0 ↦ hn (by simp [hz, hv0]))
  · exact hu n θ i x hx hz

/-- The angular average of annularly supported modes is annularly supported. -/
private theorem angularAverage_supported {coord a b : ℝ} {U : LocalSignedRequest.SlowRegion coord}
    {f : OscillatoryScalar Point}
    (hs : ∀ n θ, VariableGaugeMean.SupportedGauge a b (VariableGaugeMean.qLength coord)
      U.carrier (fun x ↦ f n (x, θ))) :
    ∀ n, VariableGaugeMean.SupportedGauge a b (VariableGaugeMean.qLength coord)
      U.carrier (angularAverage f n) := by
  intro n x hx hn
  by_contra hout
  have hz (θ : ℝ) : f n (x, θ) = 0 := by
    by_contra hne
    exact hout (hs n θ x hx hne)
  apply hn
  simp only [angularAverage, hz, intervalIntegral.integral_zero, zero_div]

/-- The covariance of smooth waves, one of them annularly supported, is regular. -/
theorem bilinearCovariance_regular {coord a b : ℝ} (U : LocalSignedRequest.SlowRegion coord)
    {u v : Oscillation Point}
    (hu : AngularSmooth (PhysicalMeanDomain.slowDomain U.carrier) u)
    (hv : AngularSmooth (PhysicalMeanDomain.slowDomain U.carrier) v)
    (hs : WaveSupport U a b u) (i j : Fin 3) :
    GaugeDebtIncrement.Regular U a b (bilinearCovariance u v i j) := by
  refine ⟨bilinearCovariance_smooth (PhysicalMeanDomain.slowDomain_open U.isOpen) hu hv i j, ?_⟩
  apply angularAverage_supported
  intro n θ x hx hn
  exact hs n θ i x hx (left_ne_zero_of_mul hn)

/-- Only the new wave needs annular support: outside it the old
covariance cancels in the difference of angular integrals. -/
theorem covarianceIncrement_regular {coord a b : ℝ} (U : LocalSignedRequest.SlowRegion coord)
    {u w : Oscillation Point}
    (hu : AngularSmooth (PhysicalMeanDomain.slowDomain U.carrier) u)
    (hw : AngularSmooth (PhysicalMeanDomain.slowDomain U.carrier) w)
    (hs : WaveSupport U a b w) (i j : Fin 3) :
    GaugeDebtIncrement.Regular U a b (SignedMeanGain.covarianceIncrement u w i j) := by
  refine ⟨covarianceIncrement_smooth (PhysicalMeanDomain.slowDomain_open U.isOpen) hu hw i j, ?_⟩
  intro n x hx hn
  by_contra hout
  have hz (θ : ℝ) (r : Fin 3) : w n (x, θ) r = 0 := by
    by_contra hne
    exact hout (hs n θ r x hx hne)
  apply hn
  simp only [SignedMeanGain.covarianceIncrement, bilinearCovariance, angularAverage,
    Pi.sub_apply, Pi.add_apply, hz, add_zero, sub_self]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- A harmonic field vanishes where all its coefficients vanish. -/
theorem field_eq_zero_of_coefficients {c : Coefficients D} (k : ℝ) (Φ : D → ℝ)
    (kp : ℤ) (x : D) (θ : ℝ) (hz : ∀ j, c j x = 0) : field c k Φ kp (x, θ) = 0 := by
  rw [field_expansion]
  exact Finset.sum_eq_zero (fun j _ ↦ by rw [hz j]; simp)

/-- Annular support of each summand gives annular support of the label sum. -/
theorem fieldSum_support {coord a b : ℝ} {U : LocalSignedRequest.SlowRegion coord}
    {labels : ℕ → Finset ι} {u : ι → Oscillation Point}
    (hs : ∀ n l, l ∈ labels n → ∀ θ i,
      VariableGaugeMean.SupportedGauge a b (VariableGaugeMean.qLength coord)
        U.carrier (fun x ↦ u l n (x, θ) i)) :
    WaveSupport U a b (LabelSumBounds.fieldSum labels u) := by
  intro n θ i x hx hn
  by_contra hout
  apply hn
  apply Finset.sum_eq_zero
  intro l hl
  by_contra hne
  exact hout (hs n l hl θ i x hx hne)

/-! ## Concrete finite-active state adapters -/

end NavierStokes.WaveStateRegularity
