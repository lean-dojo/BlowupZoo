/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Waves.Signed.Request
import NavierStokes.Waves.Primary.Assembly.FieldAssembly
import NavierStokes.Original.Waves.Physical.ResidualNaturality
import NavierStokes.Original.Waves.Periodic.PhaseAssembly

/-!
# Primary data for signed quotient waves

A signed wave realizes the amplitude division (7.31) of the paper, `dΣ = H⁻¹ (Σ / ε)` and
`δa = dΣ / (2 a)`, used in Step 2 of the proof of Proposition 9.6. The division commutes with
the similarity rescaling between band views, and one primary pulse family, together with the
background chart geometry, serves every band view.

## Main definitions

* `coefficientScale`: the scale of the signed quotient coefficient between band views.
* `requestChart`, `stateStrip`, `stateRequest`: the request chart and the current-state request.
* `PrimaryData`: the primary pulse family, with its matrix, cutoff and signed coefficients.
* `PrimaryData.Angular`: the angular conditions on the reference band.
* `ChartGeometry`: the background chart operators.

## Main results

* `fullRequest_of_state`: the current-state request moves to the reference strip.
* `signedVector_transport`: the signed quotient coefficient scales by one constant.
* `ChartGeometry.normal`: in the chart geometry the wave normal is the phase normal of the scaled
  common graph.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition 7.6 and the proof of Proposition 9.6, Step 2: the division (7.31) across band
  views.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.PhysicalResidualBridge (Cylinder)

noncomputable section

namespace NavierStokes.PhysicalSignedWave

open Set Function Filter Matrix HarmonicCalculus WeightedClasses
open ProblemStatement CommonCoverSolve TorusInverse
open scoped ContDiff Topology InnerProductSpace BigOperators

section QuotientAlgebra

/-- The covariance weights are linear in the target. -/
theorem weights_smul_target (H : Mat2) (T : Vec2) (a : ℝ) :
    SmoothCovariance.weights H (a • T) = a • SmoothCovariance.weights H T := by
  ext j
  fin_cases j <;> simp [SmoothCovariance.weights, SmoothCovariance.cramerNumerator,
    Pi.smul_apply, smul_eq_mul] <;> ring

/-- Scaling the target by `a ^ 2` with `0 ≤ a` scales the square-root amplitudes by `a`. -/
private theorem amplitudes_square_scale (H : Mat2) (T : Vec2) {a : ℝ} (ha : 0 ≤ a) :
    SmoothCovariance.amplitudes H (a ^ 2 • T) = a • SmoothCovariance.amplitudes H T := by
  ext j
  simp only [SmoothCovariance.amplitudes, weights_smul_target, Pi.smul_apply, smul_eq_mul]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- The velocity rescaling `velocityScale * √referenceEpsilon / √epsilon` between a view and
its reference band. -/
noncomputable def coefficientScale (epsilon referenceEpsilon velocityScale : ℝ) : ℝ :=
  velocityScale * Real.sqrt referenceEpsilon / Real.sqrt epsilon

/-- The coefficient scale is positive for positive inputs. -/
theorem coefficientScale_pos {epsilon referenceEpsilon velocityScale : ℝ}
    (he : 0 < epsilon) (hr : 0 < referenceEpsilon) (hv : 0 < velocityScale) :
    0 < coefficientScale epsilon referenceEpsilon velocityScale :=
  div_pos (mul_pos hv (Real.sqrt_pos.mpr hr)) (Real.sqrt_pos.mpr he)

/-- The primary square root and the signed inverse quotient have exactly
the same velocity scaling.  The matrix and column are unchanged. -/
theorem primary_scalar_scale (H : Mat2) (T : Vec2) (mask : ℝ)
    {epsilon referenceEpsilon velocityScale : ℝ}
    (he : 0 < epsilon) (hr : 0 < referenceEpsilon) (hv : 0 < velocityScale) (j : Fin 2) :
    PartitionedCovariance.amplitude epsilon mask H
      (coefficientScale epsilon referenceEpsilon velocityScale ^ 2 • T) j =
      velocityScale * PartitionedCovariance.amplitude referenceEpsilon mask H T j := by
  unfold PartitionedCovariance.amplitude
  rw [amplitudes_square_scale H T (coefficientScale_pos he hr hv).le]
  simp only [Pi.smul_apply, smul_eq_mul, coefficientScale]
  field_simp

end QuotientAlgebra

/-! ## A concrete periodic reference phase with native clock germs -/

section CurrentRequest

/-- The primitive is taken from the current-state residual on
every radius and fast coordinate of the stated slow fiber.  Graph-only
agreement is not used in this theorem. -/
private theorem fullRequest_chart (s sr : StripData Point) (P : SignedStressPrimitive.Patch)
    (coord coordr : ℝ) (c cr : CorrectionState.Context Point)
    (u ur : CorrectionState.State Point) (n nr : ℕ)
    {l : ℝ} (hl : 0 < l) (C : Plane →L[ℝ] Plane)
    (gap : ℕ) (sourceScale : ℝ) (t : Plane)
    (hq : 0 < SimilarityCoordinates.coordinateQ coord t)
    {V : Set Plane} (hV : IsOpen V) (ht : C t ∈ V)
    (hθ : ContDiffOn ℝ ∞ (ur.thetaResidual cr nr) (PhysicalMeanDomain.slowDomain V))
    (hz : ContDiffOn ℝ ∞ (ur.axialResidual cr nr) (PhysicalMeanDomain.slowDomain V))
    (hpθ : PhysicalMeanDomain.PeriodicOn V (ur.thetaResidual cr nr))
    (hpz : PhysicalMeanDomain.PeriodicOn V (ur.axialResidual cr nr))
    (hlength : Real.sqrt (SimilarityCoordinates.coordinateQ coordr (C t)) =
      l * Real.sqrt (SimilarityCoordinates.coordinateQ coord t))
    (heθ : ∀ r Y, u.thetaResidual c n (r, (t, Y)) =
      sourceScale * ur.thetaResidual cr nr (l * r, (C t, TemporalMeanUpdate.coverMap gap Y)))
    (hez : ∀ r Y, u.axialResidual c n (r, (t, Y)) =
      sourceScale * ur.axialResidual cr nr (l * r, (C t, TemporalMeanUpdate.coverMap gap Y)))
    (r : ℝ) (Y : Plane) (angle : ℝ) :
    LocalSignedRequest.fullRequest s P coord c u n ((r, (t, Y)), angle) =
      (sourceScale / l * sr.epsilon nr / s.epsilon n) •
        LocalSignedRequest.fullRequest sr P coordr cr ur nr
          ((l * r, (C t, TemporalMeanUpdate.coverMap gap Y)), angle) := by
  have h1 := LocalSignedRequest.physicalBarSigma_chart P 2 hl hq C gap sourceScale
    hV ht hθ hpθ hlength heθ r
  have h2 := LocalSignedRequest.physicalBarSigma_chart P 1 hl hq C gap sourceScale
    hV ht hz hpz hlength hez r
  have hn := (s.epsilon_pos n).ne'
  have hr := (sr.epsilon_pos nr).ne'
  ext j
  fin_cases j
  · simp [LocalSignedRequest.fullRequest, LocalSignedRequest.normalizedRequest,
      LocalSignedRequest.requestedStress, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, h1] ;
    field_simp [hl.ne']
  · simp [LocalSignedRequest.fullRequest, LocalSignedRequest.normalizedRequest,
      LocalSignedRequest.requestedStress, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, h2] ;
    field_simp [hl.ne']

end CurrentRequest

/-! ## The current-state request on the full free lift -/

/-- The linear change of slow coordinates between two scaled charts: the radius is scaled by
`Q / Qr` and the second coordinate by `(Q / Qr) ^ D h`. -/
noncomputable def slowChange (h Q Qr : ℝ) : Plane →L[ℝ] Plane :=
  ((PhysicalParticularWave.ratioPower Q Qr 1) • ContinuousLinearMap.id ℝ ℝ).prodMap
    ((PhysicalParticularWave.ratioPower Q Qr (CoordinateAlgebra.D h)) • ContinuousLinearMap.id ℝ ℝ)

/-- The residual chart change of `PhysicalResidualNaturality`, conjugated by the slow swap
into the coordinates of the signed request. -/
noncomputable def requestChart (h : ℝ) {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr)
    (gap : ℕ) : Point ≃L[ℝ] Point :=
  (PhysicalResidualTZ.swapSlow.toContinuousLinearEquiv.trans
    (PhysicalResidualNaturality.chartEquiv h hQ hQr gap)).trans
      PhysicalResidualTZ.swapSlow.toContinuousLinearEquiv

/-- The request chart acts coordinatewise by the slow change. -/
theorem requestChart_apply (h : ℝ) {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr)
    (gap : ℕ) (x : Point) :
    requestChart h hQ hQr gap x =
      (PhysicalParticularWave.ratioPower Q Qr (1 / 2) * x.1,
        (slowChange h Q Qr x.2.1, TemporalMeanUpdate.coverMap gap x.2.2)) := by
  rw [MeanChartCompatibility.coverMap_eq_coverPower]
  rfl

/-- For positive `Q` and `Qr`, the ratio power is `(Q / Qr) ^ p`. -/
theorem ratioPower_eq_div_rpow {Q Qr : ℝ} (hQ : 0 < Q) (hQr : 0 < Qr) (p : ℝ) :
    PhysicalParticularWave.ratioPower Q Qr p = (Q / Qr) ^ p := by
  exact (Real.div_rpow hQ.le hQr.le p).symm

/-- The strip and input coordinates are moved together. Its epsilon is
definitionally the epsilon of the same full-angle wave strip. -/
noncomputable def stateStrip (s : StripData Cylinder) : StripData Point :=
  SignedWaveUpdate.sectionStrip
    (ParticularWaveBounds.reindexStrip PhysicalResidualTZ.swapCylinder s)

/-- The current-state stress request on the cylinder, read through the state strip. -/
noncomputable def stateRequest (s : StripData Cylinder) (P : SignedStressPrimitive.Patch)
    (h : ℝ) (c : CorrectionState.Context Point) (u : CorrectionState.State Point) :
    ℕ → Cylinder → Vec2 :=
  fun n x ↦ LocalSignedRequest.fullRequest (stateStrip s) P (2 * h) c u n
    (PhysicalResidualTZ.swapCylinder x)

/-- The current-state request is invariant under angular translation. -/
theorem stateRequest_invariant (s : StripData Cylinder) (P : SignedStressPrimitive.Patch)
    (h : ℝ) (c : CorrectionState.Context Point) (u : CorrectionState.State Point) (n : ℕ) :
    CopyAngularInvariance.Invariant (0, 1) (stateRequest s P h c u n) := by
  intro x t
  simp [stateRequest, LocalSignedRequest.fullRequest, PhysicalResidualTZ.swapCylinder_apply]

/-- Naturality of the request is a consequence of primitive
current-state and background coherence on an open free-lift neighborhood
containing the whole integration fiber. No residual or quotient
compatibility is a hypothesis. -/
theorem fullRequest_of_state (s sr : StripData Point) (P : SignedStressPrimitive.Patch)
    {h Q Qr : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hQ : 0 < Q) (hQr : 0 < Qr)
    (c cr : CorrectionState.Context Point) (u ur : CorrectionState.State Point)
    (n nr gap : ℕ) {W : Set Point} (hW : IsOpen W)
    (H : PhysicalResidualNaturality.StateOn W (requestChart h hQ hQr gap)
      (PhysicalParticularWave.velocityWeight h Q Qr)
      (PhysicalParticularWave.ratioPower Q Qr (1 / 2)) u ur n nr)
    (G : PhysicalResidualNaturality.ContextOn W (requestChart h hQ hQr gap)
      (PhysicalParticularWave.velocityWeight h Q Qr)
      (PhysicalParticularWave.ratioPower Q Qr (1 / 2)) c cr n nr)
    (t : Plane) (ht : 0 < t.1)
    (hfiber : ∀ r Y, (r, (t, Y)) ∈ W)
    {V : Set Plane} (hV : IsOpen V) (htV : slowChange h Q Qr t ∈ V)
    (hθ : ContDiffOn ℝ ∞ (ur.thetaResidual cr nr) (PhysicalMeanDomain.slowDomain V))
    (hz : ContDiffOn ℝ ∞ (ur.axialResidual cr nr) (PhysicalMeanDomain.slowDomain V))
    (hpθ : PhysicalMeanDomain.PeriodicOn V (ur.thetaResidual cr nr))
    (hpz : PhysicalMeanDomain.PeriodicOn V (ur.axialResidual cr nr))
    (r : ℝ) (Y : Plane) (angle : ℝ) :
    LocalSignedRequest.fullRequest s P (2 * h) c u n ((r, (t, Y)), angle) =
      coefficientScale (s.epsilon n) (sr.epsilon nr)
        (PhysicalParticularWave.velocityWeight h Q Qr) ^ 2 •
      LocalSignedRequest.fullRequest sr P (2 * h) cr ur nr
        (requestChart h hQ hQr gap (r, (t, Y)), angle) := by
  have hl := PhysicalParticularWave.ratioPower_pos hQ hQr (1 / 2)
  have hθeq (r : ℝ) (Y : Plane) := H.thetaResidual G hW hl.ne' (r, (t, Y)) (hfiber r Y)
  have hzeq (r : ℝ) (Y : Plane) := H.axialResidual G hW hl.ne' (r, (t, Y)) (hfiber r Y)
  simp only [requestChart_apply, PhysicalResidualNaturality.weight_source hQ hQr] at hθeq hzeq
  have hlen : Real.sqrt (SimilarityCoordinates.coordinateQ (2 * h) (slowChange h Q Qr t)) =
      PhysicalParticularWave.ratioPower Q Qr (1 / 2) *
        Real.sqrt (SimilarityCoordinates.coordinateQ (2 * h) t) := by
    have he := SimilarityHomogeneity.coordinateQ_scale_h hh hh1 (div_pos hQ hQr) ht (z := t.2)
    have hq : SimilarityCoordinates.coordinateQ (2 * h) (slowChange h Q Qr t) =
        (Q / Qr) * SimilarityCoordinates.coordinateQ (2 * h) t := by
      change SimilarityCoordinates.coordinateQ (2 * h)
          (PhysicalParticularWave.ratioPower Q Qr 1 * t.1,
            PhysicalParticularWave.ratioPower Q Qr (CoordinateAlgebra.D h) * t.2) = _
      simpa only [ratioPower_eq_div_rpow hQ hQr, Real.rpow_one] using he
    rw [hq, Real.sqrt_mul (div_pos hQ hQr).le, Real.sqrt_eq_rpow, ratioPower_eq_div_rpow hQ hQr]
  have hfac : (PhysicalParticularWave.sourceWeight h Q Qr /
      PhysicalParticularWave.ratioPower Q Qr (1 / 2)) * sr.epsilon nr / s.epsilon n =
      coefficientScale (s.epsilon n) (sr.epsilon nr)
        (PhysicalParticularWave.velocityWeight h Q Qr) ^ 2 := by
    have hsrc : PhysicalParticularWave.sourceWeight h Q Qr /
        PhysicalParticularWave.ratioPower Q Qr (1 / 2) =
        PhysicalParticularWave.velocityWeight h Q Qr ^ 2 := by
      unfold PhysicalParticularWave.sourceWeight PhysicalParticularWave.velocityWeight
      rw [PhysicalParticularWave.ratioPower_div hQ hQr, pow_two,
        PhysicalParticularWave.ratioPower_mul hQ hQr]
      congr 1
      ring
    rw [hsrc, coefficientScale, div_pow, mul_pow, Real.sq_sqrt (sr.epsilon_pos nr).le,
      Real.sq_sqrt (s.epsilon_pos n).le]
  have he := fullRequest_chart s sr P (2 * h) (2 * h) c cr u ur n nr hl
    (slowChange h Q Qr) gap (PhysicalParticularWave.sourceWeight h Q Qr) t
    (SimilarityCoordinates.coordinateQ_spec (by linarith) (by linarith) ht).1 hV htV hθ hz hpθ hpz
    hlen hθeq hzeq r Y angle
  rw [hfac] at he
  simpa only [requestChart_apply] using he

section CoefficientTransport

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact pointwise transport of the signed quotient coefficient
from primitive matrix, targets, mask and primary fundamental identities. -/
theorem signedVector_transport (s : StripData D) (sr : StripData E)
    (H : ℕ → D → Mat2) (Hr : ℕ → E → Mat2)
    (T R : ℕ → D → Vec2) (Tr Rr : ℕ → E → Vec2)
    (mask : ℕ → D → ℝ) (maskr : ℕ → E → ℝ)
    (v : ℕ → D → ℝ^3) (vr : ℕ → E → ℝ^3)
    (n nr : ℕ) (x : D) (xr : E) {c : ℝ} (hc : 0 < c)
    (hH : H n x = Hr nr xr)
    (hT : T n x = coefficientScale (s.epsilon n) (sr.epsilon nr) c ^ 2 • Tr nr xr)
    (hR : R n x = coefficientScale (s.epsilon n) (sr.epsilon nr) c ^ 2 • Rr nr xr)
    (hm : mask n x = maskr nr xr) (hv : v n x = vr nr xr) (j : Fin 2) :
    SignedWaveUpdate.signedVector s H T R mask v j n x =
      c • SignedWaveUpdate.signedVector sr Hr Tr Rr maskr vr j nr xr := by
  have ha := coefficientScale_pos (s.epsilon_pos n) (sr.epsilon_pos nr) hc
  have hinc : SignedCovariance.increment (Hr nr xr)
      (coefficientScale (s.epsilon n) (sr.epsilon nr) c ^ 2 • Tr nr xr)
      (coefficientScale (s.epsilon n) (sr.epsilon nr) c ^ 2 • Rr nr xr) j =
      coefficientScale (s.epsilon n) (sr.epsilon nr) c *
        SignedCovariance.increment (Hr nr xr) (Tr nr xr) (Rr nr xr) j := by
    simp only [SignedCovariance.increment, Matrix.mulVec_smul,
      amplitudes_square_scale _ _ ha.le, Pi.smul_apply, smul_eq_mul]
    by_cases hb : SmoothCovariance.amplitudes (Hr nr xr) (Tr nr xr) j = 0
    · simp only [hb, mul_zero, div_zero]
    · field_simp
  have hn : Real.sqrt (s.epsilon n) ≠ 0 := (Real.sqrt_pos.2 (s.epsilon_pos n)).ne'
  simp only [SignedWaveUpdate.signedVector, SignedWaveUpdate.signedScalar,
    hH, hT, hR, hm, hv, hinc, smul_smul]
  congr 1
  unfold coefficientScale
  field_simp

/-- Rescaling the normal, its derivative, the vector and its action rescales the homogeneous
pressure coefficient by `(rate * c / normalScale) * (Kr / K)`. -/
theorem homogeneousPressure_scale (K Kr rate c normalScale : ℝ)
    (hK : K ≠ 0) (hKr : Kr ≠ 0) (hs : normalScale ≠ 0)
    (N Ndot v Av : ℝ^3) :
    Complex.I * (TangentProjection.pressureCoefficient (normalScale • N)
      ((normalScale * rate) • Ndot) (c • v) ((rate * c) • Av) 0 : ℂ) / (K : ℂ) =
        ((rate * c / normalScale) * (Kr / K)) •
          (Complex.I * (TangentProjection.pressureCoefficient N Ndot v Av 0 : ℂ) / (Kr : ℂ)) := by
  have hk : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  have hkr : (Kr : ℂ) ≠ 0 := by exact_mod_cast hKr
  have hns : (normalScale : ℂ) ≠ 0 := by exact_mod_cast hs
  rw [show (0 : ℝ^3) = (rate * c) • (0 : ℝ^3) by simp,
    NormalScaling.pressureCoefficient_rescale N Ndot v Av 0 rate c hs]
  simp only [smul_zero, Complex.ofReal_mul, Complex.ofReal_div, Complex.real_smul]
  field_simp

end CoefficientTransport

/-! ## One primary pulse family, reused in every view -/

/-- Primary construction data and background fields. The covariance matrix, square roots and
signed quotients are computed from them by the constructors of `SignedWaveUpdate`. -/
structure PrimaryData (U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow) where
  /-- The strip on which the pulses are built. -/
  strip : StripData Cylinder
  /-- The background wave coefficients. -/
  base : LinearWaveBounds.WaveCoefficients Cylinder
  /-- The graph directions of the cylinder coordinates. -/
  directions : LinearWaveBounds.GraphDirections Cylinder
  /-- The phase constructions of the two primary pulses. -/
  pulse : Fin 2 → PrimaryPulseBounds.PhaseConstruction U
  /-- The prefactor of each pulse in band `n`. -/
  prefactor : Fin 2 → ℕ → ℝ
  /-- The slow and slot coordinates at which the pulses are evaluated. -/
  coordinate : ℕ → Cylinder → PhaseCalculus.Slow × ℝ
  /-- The target of the amplitude division. -/
  target : ℕ → Cylinder → Vec2
  /-- The mask multiplying the signed quotient. -/
  mask : ℕ → Cylinder → ℝ
  /-- The normal motion of the carrier. -/
  normalMotion : ℕ → Cylinder → ℝ^3
  /-- The linear action applied to the wave amplitude. -/
  action : ℕ → Cylinder → ℝ^3 →L[ℝ] ℝ^3

namespace PrimaryData

variable {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow} (B : PrimaryData U)

/-- The primary covariance matrix of the two pulses. -/
noncomputable def matrix : ℕ → Cylinder → Mat2 :=
  SignedWaveUpdate.phaseMatrix B.pulse B.prefactor B.coordinate

/-- The primary fundamental vector of pulse `j`. -/
noncomputable def fundamental (j : Fin 2) : ℕ → Cylinder → ℝ^3 :=
  SignedWaveUpdate.phaseFundamental B.pulse B.coordinate j

/-- The single Gaussian slot cutoff of this primary pulse. -/
noncomputable def cutoff (n : ℕ) (x : Cylinder) : ℝ :=
  GaussianTailFlat.profile (B.coordinate n x).2

/-- The signed wave coefficients of column `j` for a given request. -/
noncomputable def coefficients (request : ℕ → Cylinder → Vec2) (j : Fin 2) :
    LinearWaveBounds.WaveCoefficients Cylinder :=
  SignedWaveUpdate.coefficients B.base B.strip B.directions B.matrix B.target request B.mask
    (B.fundamental j) B.normalMotion B.action j

/-- The same reference carrier is pulled back before multiplication by
the target band's frequency. All other background fields remain inputs. -/
noncomputable def viewBase (background : LinearWaveBounds.WaveCoefficients Cylinder)
    (frequency : ℕ → ℝ) (view : ℕ → Cylinder → Cylinder) (reference : ℕ) :
    LinearWaveBounds.WaveCoefficients Cylinder :=
  { background with
    frequency := frequency
    phase := fun n x ↦ (B.base.frequency reference / frequency n) *
      B.base.phase reference (view n x) }

/-- The reference target pulled back by a view and scaled by the square of the coefficient
scale. -/
noncomputable def viewTarget (s : StripData Cylinder) (velocity : ℕ → ℝ)
    (view : ℕ → Cylinder → Cylinder) (reference : ℕ) : ℕ → Cylinder → Vec2 :=
  fun n x ↦ coefficientScale (s.epsilon n) (B.strip.epsilon reference) (velocity n) ^ 2 •
    B.target reference (view n x)

/-- Angular conditions concern the original phase, coordinate and scalar
inputs. In particular the signed coefficient's invariance is a theorem. -/
structure Angular (request : ℕ → Cylinder → Vec2) (reference : ℕ) where
  /-- The angular mode of the reference phase. -/
  mode : ℤ
  /-- The reference phase is affine in the fast angle with the prescribed integer angular mode. -/
  phase : CopyAngularInvariance.AffinePhase (0, 1) (mode / B.base.frequency reference)
    (B.base.phase reference)
  /-- The reference chart coordinate is invariant under fast-angle translation. -/
  coordinate : CopyAngularInvariance.Invariant (0, 1) (B.coordinate reference)
  /-- The reference target is invariant under fast-angle translation. -/
  target : CopyAngularInvariance.Invariant (0, 1) (B.target reference)
  /-- The reference request is invariant under fast-angle translation. -/
  request : CopyAngularInvariance.Invariant (0, 1) (request reference)
  /-- The reference mask is invariant under fast-angle translation. -/
  mask : CopyAngularInvariance.Invariant (0, 1) (B.mask reference)
  /-- The reference normal motion is invariant under fast-angle translation. -/
  normalMotion : CopyAngularInvariance.Invariant (0, 1) (B.normalMotion reference)
  /-- The reference action is invariant under fast-angle translation. -/
  action : CopyAngularInvariance.Invariant (0, 1) (B.action reference)

/-- The signed amplitude with cutoff of column `j` in the reference band. -/
noncomputable def raw (request : ℕ → Cylinder → Vec2) (j : Fin 2) (reference : ℕ) :
    Cylinder → ComplexVector := ((B.coefficients request j).withCutoff B.cutoff).amplitude reference

/-- The signed pressure with cutoff of column `j` in the reference band. -/
noncomputable def rawPressure (request : ℕ → Cylinder → Vec2) (j : Fin 2) (reference : ℕ) :
    Cylinder → ℂ := ((B.coefficients request j).withCutoff B.cutoff).pressure reference

end PrimaryData

/-- The background chart operators, before any wave is formed. -/
structure ChartGeometry (a : LinearWaveBounds.WaveCoefficients Cylinder)
    (s : StripData Cylinder) (d : LinearWaveBounds.GraphDirections Cylinder)
    (n : ℕ) (h Q : ℝ) (cover : ℕ) : Prop where
  /-- The wave radius equals the physical scaled-graph radius. -/
  radius : a.radius n = PhysicalResidualBridge.ScaledGraph.radius
  /-- The wave radial direction equals the common physical graph radial direction. -/
  radial : d.radialField n = (PhysicalResidualBridge.commonGraph Q h cover).radial
  /-- The wave angular direction equals the physical scaled-graph angular direction. -/
  angular : (fun _ ↦ d.angular) = PhysicalResidualBridge.ScaledGraph.angular
  /-- The wave axial direction equals the common physical graph axial direction. -/
  axial : d.axialField s n = (PhysicalResidualBridge.commonGraph Q h cover).axial

/-- In the chart geometry the wave normal is the phase normal of the scaled common graph. -/
theorem ChartGeometry.normal {a : LinearWaveBounds.WaveCoefficients Cylinder}
    {s : StripData Cylinder} {d : LinearWaveBounds.GraphDirections Cylinder}
    {n cover : ℕ} {h Q : ℝ} (G : ChartGeometry a s d n h Q cover) :
    a.normal s d n = phaseNormal PhysicalResidualBridge.ScaledGraph.radius
      (PhysicalResidualBridge.commonGraph Q h cover).radial
        PhysicalResidualBridge.ScaledGraph.angular
      (PhysicalResidualBridge.commonGraph Q h cover).axial (a.phase n) := by
  unfold LinearWaveBounds.WaveCoefficients.normal
  rw [G.radius, G.radial, G.angular, G.axial]

/-- In the chart geometry an angularly affine phase gives an angularly invariant wave
normal. -/
theorem ChartGeometry.normal_invariant {a : LinearWaveBounds.WaveCoefficients Cylinder}
    {s : StripData Cylinder} {d : LinearWaveBounds.GraphDirections Cylinder}
    {n cover : ℕ} {h Q slope : ℝ} (G : ChartGeometry a s d n h Q cover)
    (hphi : CopyAngularInvariance.AffinePhase (0, 1) slope (a.phase n)) :
    CopyAngularInvariance.Invariant (0, 1) (a.normal s d n) := by
  rw [G.normal]
  apply CopyAngularInvariance.phaseNormal_invariant (hΦ := hphi)
  · intro x t
    simp [PhysicalResidualBridge.ScaledGraph.radius]
  · intro x t
    simp [PhysicalResidualBridge.ScaledGraph.radial]
  · exact CopyAngularInvariance.Invariant.const _
  · exact CopyAngularInvariance.Invariant.const _

end NavierStokes.PhysicalSignedWave
