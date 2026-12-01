/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Initialization
import NavierStokes.Original.Waves.Physical.CurlCovariance
import NavierStokes.Original.Iteration.Cycle.TemporalStateCoherence
import CAS.ExactTactic
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Absolute chart of the constructed primary waves

The primary waves built by `CorrectionInitialization.SelectedPrimary` are pulled back, in every
band, from one absolute field that does not depend on the band, and this identification has direct
consequences for Section 7 of the paper: the phase, amplitude, cutoff and directions of band `n`
come from an absolute chart, so the curl correction and the Gaussian term of Section 7.4 transform
by explicit powers of `Q n`, and two common-cover bands of Section 6.3 agree up to the band scales.
The absolute fields are smooth on positive time and invariant under the deck translations of the
torus. The square root of the radial Jacobian is computed by SymLean's `cas` tactic.

## Main definitions

* `absoluteChart`: the linear chart from band coordinates to absolute coordinates.
* `absoluteCutAmplitude`, `absoluteVelocity`, `absoluteGaussianCoefficient`: the absolute cut
  amplitude, velocity and Gaussian coefficient.
* `chartDeck`: the deck translation of chart points by a lattice frequency.

## Main results

* `gaussianCoefficient_representation`: the band Gaussian coefficient is a power of `Q n` times
  the absolute one, as are the band velocity and excluded error.
* `piece_velocity_band`, `piece_pressure_band`, `piece_excluded_band`: two common-cover bands
  agree up to the band scales.
* `piece_velocity_smooth`, `piece_pressure_smooth`: smoothness on positive time.
* `piece_velocity_periodic`, `piece_tangentVelocity_periodic`: invariance under deck
  translations.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: the absolute auxiliary variable `Y` of (6.3) and its band representatives (6.5);
  Section 6.3: the common torus for overlapping bands.
-/

noncomputable section

namespace NavierStokes.SelectedPrimaryCoherence

open Set Function Filter HarmonicCalculus
open scoped Topology ContDiff InnerProductSpace

open CorrectionInitialization
open CorrectionInitialization.SelectedPrimary

section ExactCalculus

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An invertible chart transports the derivative, including at
points where Lean's derivative is defined to be zero. -/
theorem phaseNormal_equiv (e : E ≃L[ℝ] F) {l : ℝ} (hl : l ≠ 0)
    (r : E → ℝ) (R : F → ℝ) (Sr St Sz : E → E) (Vr Vt Vz : F → F)
    (hr : ∀ x, R (e x) = l * r x)
    (hDr : ∀ x, e (Sr x) = l • Vr (e x))
    (hDt : ∀ x, e (St x) = Vt (e x))
    (hDz : ∀ x, e (Sz x) = l • Vz (e x)) (b : ℝ) (Φ : F → ℝ) (x : E) :
    phaseNormal r Sr St Sz (fun y ↦ b * Φ (e y)) x =
      (b*l) • phaseNormal R Vr Vt Vz Φ (e x) := by
  have hd1 := PhysicalResidualNaturality.along_pull e b l Sr Vr Φ x (hDr x)
  have hd2 := PhysicalResidualNaturality.along_pull e b 1 St Vt Φ x (by simpa using hDt x)
  have hd3 := PhysicalResidualNaturality.along_pull e b l Sz Vz Φ x (hDz x)
  simp only [smul_eq_mul, mul_one] at hd1 hd2 hd3
  have hcancel (z : ℝ) : l * (b * (l⁻¹ * z)) = b*z := by grind
  ext i
  fin_cases i <;> simp [phaseNormal, hd1, hd2, hd3,
    smul_eq_mul, hr, div_eq_mul_inv, mul_inv_rev]
  ring_nf
  simp only [mul_left_comm, mul_comm]
  simp only [hcancel]

/-- An invertible chart that scales the radius by `l` transports the cylindrical curl, with the
factor `c l`. -/
theorem cylindricalCurl_equiv (e : E ≃L[ℝ] F) {l : ℝ} (hl : l ≠ 0)
    (r : E → ℝ) (R : F → ℝ) (Sr St Sz : E → E) (Vr Vt Vz : F → F)
    (hr : ∀ x, R (e x) = l * r x)
    (hDr : ∀ x, e (Sr x) = l • Vr (e x))
    (hDt : ∀ x, e (St x) = Vt (e x))
    (hDz : ∀ x, e (Sz x) = l • Vz (e x)) (c : ℝ) (a : F → ComplexVector) (x : E) :
    CurlClassBounds.cylindricalCurl r Sr St Sz (fun y ↦ c • a (e y)) x =
      (c*l) • CurlClassBounds.cylindricalCurl R Vr Vt Vz a (e x) := by
  have hd1 i := PhysicalResidualNaturality.along_pull e c l Sr Vr (fun y ↦ a y i) x (hDr x)
  have hd2 i :=
    PhysicalResidualNaturality.along_pull e c 1 St Vt (fun y ↦ a y i) x (by simpa using hDt x)
  have hd3 i := PhysicalResidualNaturality.along_pull e c l Sz Vz (fun y ↦ a y i) x (hDz x)
  have hc : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  simp only [Complex.real_smul, mul_one, Complex.ofReal_mul] at hd1 hd2 hd3
  ext i
  fin_cases i <;> simp [CurlClassBounds.cylindricalCurl, Pi.smul_apply,
    hd1, hd2, hd3, Complex.real_smul,
    hr, Complex.ofReal_mul, mul_inv_rev] <;> ring_nf <;>
    simp [mul_assoc, mul_comm, hc]

/-- An invertible chart transports the realized curl-corrected coefficient, with the frequency
rescaled from `K` to `K b`. -/
theorem realizedCoefficient_equiv (e : E ≃L[ℝ] F) {l b K L : ℝ}
    (hl : l ≠ 0) (hb : b ≠ 0) (hK : K ≠ 0) (hKL : K * b = L)
    (r : E → ℝ) (R : F → ℝ) (Sr St Sz : E → E) (Vr Vt Vz : F → F)
    (hr : ∀ x, R (e x) = l * r x)
    (hDr : ∀ x, e (Sr x) = l • Vr (e x))
    (hDt : ∀ x, e (St x) = Vt (e x))
    (hDz : ∀ x, e (Sz x) = l • Vz (e x)) (c : ℝ)
    (Φ : F → ℝ) (a : F → ComplexVector) (x : E) :
    CurlClassBounds.realizedCoefficient K r Sr St Sz
      (fun y ↦ b * Φ (e y)) (fun y ↦ c • a (e y)) x =
      c • CurlClassBounds.realizedCoefficient L R Vr Vt Vz Φ a (e x) := by
  have hcoef : CurlClassBounds.coefficient r Sr St Sz
      (fun y ↦ b * Φ (e y)) (fun y ↦ c • a (e y)) =
      fun y ↦ (c/(b*l)) • CurlClassBounds.coefficient R Vr Vt Vz Φ a (e y) := by
    funext y
    unfold CurlClassBounds.coefficient
    rw [phaseNormal_equiv e hl r R Sr St Sz Vr Vt Vz hr hDr hDt hDz]
    exact PhysicalCurlCovariance.normalCoefficient_scale _ _ (mul_ne_zero hb hl) c
  rw [CurlClassBounds.realizedCoefficient, hcoef, CurlClassBounds.curlRemainder,
    cylindricalCurl_equiv e hl r R Sr St Sz Vr Vt Vz hr hDr hDt hDz]
  have hs : (1/K) * (c/(b*l)*l) = c * (1/L) := by grind
  simp only [CurlClassBounds.realizedCoefficient, CurlClassBounds.curlRemainder,
    smul_add, smul_comm Complex.I, smul_smul, hs]

end ExactCalculus

/-! ## The absolute chart and its directions -/

/-- Points of a band chart: a request point and an angle. -/
abbrev ChartPoint := LocalSignedRequest.Point × ℝ
/-- Points of the absolute chart: an absolute point and an angle. -/
abbrev Absolute := AbsolutePoint × ℝ

/-- The linear equivalence from band-`n` chart points to absolute points. -/
noncomputable def absoluteChart (n : ℕ) : ChartPoint ≃L[ℝ] Absolute where
  toFun x := (toAbsolute n x.1, x.2)
  invFun x := (fromAbsolute n x.1, x.2)
  left_inv x := Prod.ext (fromAbsolute_toAbsolute n x.1) rfl
  right_inv x := Prod.ext (toAbsolute_fromAbsolute n x.1) rfl
  map_add' x y := by ext <;> simp [toAbsolute, mul_add]
  map_smul' c x := by ext <;> simp [toAbsolute, mul_assoc, mul_comm]
  continuous_toFun := ((toAbsolute_smooth n).continuous.comp continuous_fst).prodMk continuous_snd
  continuous_invFun :=
    ((fromAbsolute_smooth n).continuous.comp continuous_fst).prodMk continuous_snd

/-- The absolute chart acts by `toAbsolute n` on the point and keeps the angle. -/
@[simp] theorem absoluteChart_apply (n : ℕ) (x : ChartPoint) :
    absoluteChart n x = (toAbsolute n x.1, x.2) := rfl

/-- The inverse absolute chart acts by `fromAbsolute n` and keeps the angle. -/
@[simp] theorem absoluteChart_symm_apply (n : ℕ) (x : Absolute) :
    (absoluteChart n).symm x = (fromAbsolute n x.1, x.2) := rfl

/-- The radius of an absolute point. -/
noncomputable def absoluteRadius (x : Absolute) : ℝ := x.1.1.1

/-- The radial direction field in absolute coordinates, with the radial Jacobian on the fast
part. -/
noncomputable def absoluteRadial (x : Absolute) : Absolute :=
  (((1,(0,0)),
    RadialPullback.radialJacobian (ChartScales.radialExponent h) x.1.1.1 • radialVector), 0)

/-- The constant axial direction in absolute coordinates. -/
noncomputable def absoluteAxial (_ : Absolute) : Absolute := (((0,(1,0)),0),0)
/-- The constant angular direction in absolute coordinates. -/
noncomputable def absoluteAngular (_ : Absolute) : Absolute := (0,1)
/-- The constant fast direction along `temporalVector` in absolute coordinates. -/
noncomputable def absoluteFast (_ : Absolute) : Absolute := (((0,(0,0)),temporalVector),0)

/-- The absolute radius of a chart point is `sqrt (Q n)` times its radius. -/
theorem absoluteChart_radius (n : ℕ) (x : ChartPoint) :
    absoluteRadius (absoluteChart n x) = Real.sqrt (ChartScales.Q n) * x.1.1 := rfl

/-- The chart radial field maps to `sqrt (Q n)` times the absolute radial field. -/
theorem absoluteChart_radial (B n : ℕ) (x : ChartPoint) :
    absoluteChart n ((PrimaryResidualClass.directions (commonContext B)).radialField n x) =
      Real.sqrt (ChartScales.Q n) • absoluteRadial (absoluteChart n x) := by
  have sqrt_radialJacobian {q : ℝ} (hq : 0 < q) (d R : ℝ) :
      q^(d/2) * RadialPullback.radialJacobian d R =
        Real.sqrt q * RadialPullback.radialJacobian d (Real.sqrt q * R) := by
    simp only [RadialPullback.radialJacobian,
      VariableGaugeMean.mul_rpow_of_pos (Real.sqrt_pos.mpr hq)]
    cas using hq
  have cover_inverse_radial (i : ℕ) (a : ℝ) :
      (CommonCoverSolve.coverPower i).symm ((ChartScales.Lambda^i * a) • radialVector) =
        a • radialVector := by
    apply (CommonCoverSolve.coverPower i).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_smul]
    rw [show CommonCoverSolve.coverPower i radialVector = ChartScales.Lambda^i • radialVector from
      CommonBaseContext.coverPower_radial i, smul_smul]
    congr 1
    ring
  have he : (PrimaryResidualClass.directions (commonContext B)).radialField n x =
      ((1, ((0,0), ((ChartScales.Lambda ^ CommonWindow.index h n *
        ChartScales.Q n ^ (ChartScales.radialExponent h / 2)) *
        RadialPullback.radialJacobian (ChartScales.radialExponent h) x.1.1) • radialVector)),
        0) := by
    simp [LinearWaveBounds.GraphDirections.radialField, PrimaryResidualClass.directions,
      commonContext, CommonBaseContext.context, CommonBaseContext.operators,
      CorrectionState.graphOperators, CommonBaseContext.reconstruction,
      CommonBaseContext.radialFrequency, smul_smul, radialVector]
    rfl
  rw [he]
  change (toAbsolute n
    (1, ((0,0), ((ChartScales.Lambda ^ CommonWindow.index h n *
      ChartScales.Q n ^ (ChartScales.radialExponent h / 2)) *
      RadialPullback.radialJacobian (ChartScales.radialExponent h) x.1.1) • radialVector)),0) = _
  simp only [toAbsolute, mul_zero, mul_one]
  rw [mul_assoc, cover_inverse_radial, sqrt_radialJacobian (ChartScales.Q_pos n)]
  simp [absoluteRadial, absoluteChart_apply, toAbsolute, smul_smul]

/-- The chart axial field maps to `sqrt (Q n)` times the absolute axial field. -/
theorem absoluteChart_axial (B n : ℕ) (U : LocalSignedRequest.SlowRegion (2 * h)) (x : ChartPoint) :
    absoluteChart n ((PrimaryResidualClass.directions (commonContext B)).axialField
      (HarmonicWaveInteraction.productStrip (BaseContextAssembly.nativeStrip nominal U)) n x) =
      Real.sqrt (ChartScales.Q n) • absoluteAxial (absoluteChart n x) := by
  have he : ChartScales.Q n ^ CoordinateAlgebra.D h * ChartScales.Q n ^ h =
      Real.sqrt (ChartScales.Q n) := by
    rw [← Real.rpow_add (ChartScales.Q_pos n), Real.sqrt_eq_rpow, CoordinateAlgebra.D,
      sub_add_cancel]
  have hx : (PrimaryResidualClass.directions (commonContext B)).axialField
      (HarmonicWaveInteraction.productStrip (BaseContextAssembly.nativeStrip nominal U)) n x =
      ((0, ((0,ChartScales.Q n ^ h),0)),0) := by
    change ChartScales.Q n ^ h • ((0, ((0,1),0)),0) = _
    simp
  rw [hx]
  change (toAbsolute n (0, ((0,ChartScales.Q n ^ h),0)),0) = _
  simp [toAbsolute, absoluteAxial, he]

/-- The chart angular direction maps to the absolute angular direction. -/
theorem absoluteChart_angular (B n : ℕ) (x : ChartPoint) :
    absoluteChart n (PrimaryResidualClass.directions (commonContext B)).angular =
      absoluteAngular (absoluteChart n x) := by
  change (toAbsolute n 0,1) = (0,1)
  simp [toAbsolute]

/-- The chart fast field maps to `Q n ^ (1 + h)` times the absolute fast field. -/
theorem absoluteChart_fast (B n : ℕ) (x : ChartPoint) :
    absoluteChart n ((PrimaryResidualClass.directions (commonContext B)).fastField n x) =
      ChartScales.Q n ^ (1+h) • absoluteFast (absoluteChart n x) := by
  have cover_inverse_temporal (i : ℕ) (a : ℝ) :
      (CommonCoverSolve.coverPower i).symm ((ChartScales.Tg^i * a) • temporalVector) =
        a • temporalVector := by
    apply (CommonCoverSolve.coverPower i).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, map_smul]
    rw [show CommonCoverSolve.coverPower i temporalVector = ChartScales.Tg^i • temporalVector from
      CommonBaseContext.coverPower_temporal i, smul_smul]
    congr 1
    ring
  have he : (PrimaryResidualClass.directions (commonContext B)).fastField n x =
      ((0, ((0,0), (ChartScales.Tg ^ CommonWindow.index h n *
        ChartScales.Q n ^ (1+h)) • temporalVector)),0) := by
    simp [LinearWaveBounds.GraphDirections.fastField, PrimaryResidualClass.directions,
      commonContext, CommonBaseContext.context, CommonBaseContext.operators,
      CorrectionState.graphOperators, CommonBaseContext.fastCoefficient, temporalVector]
    rfl
  rw [he]
  change (toAbsolute n (0, ((0,0),
    (ChartScales.Tg ^ CommonWindow.index h n * ChartScales.Q n ^ (1+h)) • temporalVector)),0) = _
  simp only [toAbsolute, mul_zero]
  rw [cover_inverse_temporal]
  simp [absoluteFast]

/-! ## The cut coefficient, corrected wave, and Gaussian field -/

variable {B N0 : ℕ}

/-- The absolute amplitude multiplied by the periodic Gaussian. -/
noncomputable def absoluteCutAmplitude (j : Fin 2) (L : Label B N0) (x : Absolute) :
    ComplexVector :=
  periodicGaussian j L x.1.2 • absoluteAmplitude j L x.1

/-- The curl-corrected absolute amplitude at unit frequency. -/
noncomputable def absoluteExactAmplitude (j : Fin 2) (L : Label B N0) : Absolute → ComplexVector :=
  CurlClassBounds.realizedCoefficient 1 absoluteRadius absoluteRadial absoluteAngular absoluteAxial
    (absolutePhase j L) (absoluteCutAmplitude j L)

/-- The real velocity of the unit-frequency mode with the exact absolute amplitude. -/
noncomputable def absoluteVelocity (j : Fin 2) (L : Label B N0) (x : Absolute) : Fin 3 → ℝ :=
  fun i ↦ (vectorMode 1 (absolutePhase j L) (absoluteExactAmplitude j L) x i).re

/-- The fast derivative of the periodic Gaussian times the absolute amplitude. -/
noncomputable def absoluteGaussianCoefficient (j : Fin 2) (L : Label B N0) (x : Absolute) :
    ComplexVector :=
  along absoluteFast (fun y ↦ periodicGaussian j L y.1.2) x • absoluteAmplitude j L x.1

/-- The real vector field of the unit-frequency mode with the Gaussian coefficient. -/
private noncomputable def absoluteGaussian (j : Fin 2) (L : Label B N0) (x : Absolute) :
    Fin 3 → ℝ :=
  fun i ↦ (vectorMode 1 (absolutePhase j L) (absoluteGaussianCoefficient j L) x i).re

/-- The cut chart amplitude in band `n` is `Q n ^ A` times the absolute cut amplitude. -/
theorem cutAmplitude_representation (j : Fin 2) (L : Label B N0) (n : ℕ) :
    ((chartCoefficients j L).withCutoff (chartCutoff j L)).amplitude n =
      fun x ↦ ChartScales.Q n ^ CoordinateAlgebra.A h •
        absoluteCutAmplitude j L (absoluteChart n x) := by
  funext x
  simp only [LinearWaveBounds.WaveCoefficients.withCutoff, chartCutoff, chartCoefficients,
    absoluteCutAmplitude, absoluteChart_apply, smul_smul]
  rw [mul_comm]

/-- The chart phase in band `n` is the absolute phase divided by the carrier frequency. -/
theorem phase_representation (j : Fin 2) (L : Label B N0) (n : ℕ) :
    (chartCoefficients j L).phase n =
      fun x ↦ (1 / (ChartScales.carrier h n : ℝ)) * absolutePhase j L (absoluteChart n x) := by
  funext x
  simp [chartCoefficients, absoluteChart_apply, div_eq_mul_inv, mul_comm]

/-- The exact amplitude of a piece in band `n` is `Q n ^ A` times the exact absolute
amplitude, on the whole fiber. -/
theorem exactAmplitude_representation (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) (x : ChartPoint) :
    (piece U j L).exactCoefficients.amplitude n x =
      ChartScales.Q n ^ CoordinateAlgebra.A h • absoluteExactAmplitude j L (absoluteChart n x) := by
  have hk : (ChartScales.carrier h n : ℝ) ≠ 0 := (chartCoefficients_frequency_pos j L n).ne'
  change CurlClassBounds.realizedCoefficient (ChartScales.carrier h n) (fun y : ChartPoint ↦ y.1.1)
    ((PrimaryResidualClass.directions (commonContext B)).radialField n)
    (fun _ ↦ (PrimaryResidualClass.directions (commonContext B)).angular)
    ((PrimaryResidualClass.directions (commonContext B)).axialField
      (HarmonicWaveInteraction.productStrip (BaseContextAssembly.nativeStrip nominal U)) n)
    ((chartCoefficients j L).phase n)
    (((chartCoefficients j L).withCutoff (chartCutoff j L)).amplitude n) x = _
  rw [phase_representation, cutAmplitude_representation]
  exact realizedCoefficient_equiv (absoluteChart n) (Real.sqrt_pos.mpr (ChartScales.Q_pos n)).ne'
    (one_div_ne_zero hk) hk (mul_one_div_cancel hk) _ _ _ _ _ _ _ _
    (absoluteChart_radius n) (absoluteChart_radial B n) (absoluteChart_angular B n)
    (absoluteChart_axial B n U) _ _ _ x

/-- The piece velocity in band `n` is `Q n ^ A` times the absolute velocity. -/
private theorem piece_velocity_representation (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) (x : ChartPoint) :
    (piece U j L).velocity n x =
      ChartScales.Q n ^ CoordinateAlgebra.A h • absoluteVelocity j L (absoluteChart n x) := by
  funext i
  change ((piece U j L).exactCoefficients.amplitude n x i *
    carrier ((chartCoefficients j L).frequency n) ((chartCoefficients j L).phase n) x).re = _
  rw [exactAmplitude_representation, chartCoefficients_carrier]
  simp only [absoluteVelocity, vectorMode, mode, Pi.smul_apply, Complex.real_smul,
    absoluteChart_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  ring

/-- The excluded slot error in band `n` is `Q n ^ (2A + 1/2)` times the absolute Gaussian
coefficient. -/
theorem gaussianCoefficient_representation (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) (x : ChartPoint) :
    LinearWaveBounds.excludedSlotError (piece U j L).directions (piece U j L).cutoff
      (piece U j L).coefficients.amplitude 0 n x =
      ChartScales.Q n ^ (2 * CoordinateAlgebra.A h + 1/2) •
        absoluteGaussianCoefficient j L (absoluteChart n x) := by
  have hd := PhysicalResidualNaturality.along_pull (absoluteChart n) 1
    (ChartScales.Q n ^ (1+h)) ((PrimaryResidualClass.directions (commonContext B)).fastField n)
    absoluteFast (fun y ↦ periodicGaussian j L y.1.2) x (absoluteChart_fast B n x)
  simp only [one_mul, smul_eq_mul, absoluteChart_apply] at hd
  have hs : ChartScales.Q n ^ (1+h) * ChartScales.Q n ^ CoordinateAlgebra.A h =
      ChartScales.Q n ^ (2 * CoordinateAlgebra.A h + 1/2) := by
    unfold CoordinateAlgebra.A
    cas using ChartScales.Q_pos n
  change along ((PrimaryResidualClass.directions (commonContext B)).fastField n)
    (fun y ↦ periodicGaussian j L (toAbsolute n y.1).2) x •
      (ChartScales.Q n ^ CoordinateAlgebra.A h • absoluteAmplitude j L (toAbsolute n x.1)) +
        (1 - _) • (0 : ComplexVector) = _
  rw [smul_zero, add_zero]
  rw [hd]
  simp only [absoluteGaussianCoefficient, smul_smul, absoluteChart_apply]
  rw [mul_right_comm, hs]

/-! ## Exact comparison of two common-cover bands -/

/-- The band chart equivalence from `n` to `m` commutes with the absolute charts when the cover
indices differ by `k`. -/
theorem toAbsolute_bandChart (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) (x : LocalSignedRequest.Point) :
    toAbsolute m (GaugeStateCoherence.bandChartEquiv h n m k x) = toAbsolute n x := by
  simp only [GaugeStateCoherence.bandChartEquiv_apply, toAbsolute,
    GaugeStateCoherence.bandSlowEquiv_apply]
  apply Prod.ext
  · apply Prod.ext
    · change Real.sqrt (ChartScales.Q m) * (GaugeStateCoherence.bandScale n m * x.1) =
        Real.sqrt (ChartScales.Q n) * x.1
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← mul_assoc]
      rw [GaugeStateCoherence.bandScale, ChartScales.Q_rpow_mul_div_rpow]
    · apply Prod.ext
      · change ChartScales.Q m ^ CoordinateAlgebra.D h *
          ((ChartScales.Q n / ChartScales.Q m) ^ CoordinateAlgebra.D h * x.2.1.2) = _
        rw [← mul_assoc, ChartScales.Q_rpow_mul_div_rpow]
      · change ChartScales.Q m * ((ChartScales.Q n / ChartScales.Q m) * x.2.1.1) = _
        rw [← mul_assoc, mul_div_cancel₀ _ (ChartScales.Q_pos m).ne']
  · change (CommonCoverSolve.coverPower (CommonWindow.index h m)).symm
      (TemporalMeanUpdate.coverMap k x.2.2) = _
    apply (CommonCoverSolve.coverPower (CommonWindow.index h m)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← hi, Nat.add_comm,
      CopySolveCompatibility.coverPower_add, ContinuousLinearEquiv.apply_symm_apply,
      MeanChartCompatibility.coverMap_eq_coverPower]

/-- The piece velocities of two common-cover bands agree up to the band velocity scale. -/
theorem piece_velocity_band (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) (x : ChartPoint) :
    (piece U j L).velocity n x = GaugeStateCoherence.bandVelocityScale h n m •
      (piece U j L).velocity m (GaugeStateCoherence.bandChartEquiv h n m k x.1,x.2) := by
  rw [piece_velocity_representation, piece_velocity_representation]
  simp only [absoluteChart_apply, toAbsolute_bandChart n m k hi, smul_smul]
  congr 1
  rw [GaugeStateCoherence.bandVelocityScale, mul_comm, ChartScales.Q_rpow_mul_div_rpow]

/-- The squared band velocity scale converts `Q m ^ (2A)` into `Q n ^ (2A)`. -/
theorem band_pressure_cancel (n m : ℕ) :
    (GaugeStateCoherence.bandVelocityScale h n m * GaugeStateCoherence.bandVelocityScale h n m) *
      ChartScales.Q m ^ (2 * CoordinateAlgebra.A h) =
        ChartScales.Q n ^ (2 * CoordinateAlgebra.A h) := by
  rw [GaugeStateCoherence.bandVelocityScale,
    ← Real.rpow_add (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)), ← two_mul, mul_comm,
    ChartScales.Q_rpow_mul_div_rpow]

/-- The piece pressures of two common-cover bands agree up to the squared band velocity scale. -/
theorem piece_pressure_band (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) (x : ChartPoint) :
    (piece U j L).pressure n x =
      (GaugeStateCoherence.bandVelocityScale h n m * GaugeStateCoherence.bandVelocityScale h n m) *
        (piece U j L).pressure m (GaugeStateCoherence.bandChartEquiv h n m k x.1,x.2) := by
  rw [piece_pressure_representation, piece_pressure_representation,
    toAbsolute_bandChart n m k hi, ← mul_assoc, band_pressure_cancel]

/-- The excluded fields of two common-cover bands agree up to the squared band velocity scale times
the band scale. -/
theorem piece_excluded_band (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n m k : ℕ)
    (hi : CommonWindow.index h n + k = CommonWindow.index h m) (x : ChartPoint) :
    (piece U j L).excluded n x =
      (GaugeStateCoherence.bandVelocityScale h n m * GaugeStateCoherence.bandVelocityScale h n m *
        GaugeStateCoherence.bandScale n m) •
      (piece U j L).excluded m (GaugeStateCoherence.bandChartEquiv h n m k x.1,x.2) := by
  have piece_excluded_representation (U : LocalSignedRequest.SlowRegion (2*h))
      (j : Fin 2) (L : Label B N0) (n : ℕ) (x : ChartPoint) :
      (piece U j L).excluded n x =
        ChartScales.Q n ^ (2 * CoordinateAlgebra.A h + 1/2) •
          absoluteGaussian j L (absoluteChart n x) := by
    funext i
    change (LinearWaveBounds.excludedSlotError (piece U j L).directions (piece U j L).cutoff
      (piece U j L).coefficients.amplitude 0 n x i *
      carrier ((chartCoefficients j L).frequency n) ((chartCoefficients j L).phase n) x).re = _
    rw [gaussianCoefficient_representation, chartCoefficients_carrier]
    simp only [absoluteGaussian, vectorMode, mode, Pi.smul_apply, Complex.real_smul,
      absoluteChart_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    ring
  have band_source_cancel (n m : ℕ) :
      (GaugeStateCoherence.bandVelocityScale h n m * GaugeStateCoherence.bandVelocityScale h n m *
        GaugeStateCoherence.bandScale n m) * ChartScales.Q m ^ (2 * CoordinateAlgebra.A h + 1/2) =
        ChartScales.Q n ^ (2 * CoordinateAlgebra.A h + 1/2) := by
    rw [GaugeStateCoherence.bandVelocityScale, GaugeStateCoherence.bandScale,
      ← Real.rpow_add (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)),
      ← Real.rpow_add (div_pos (ChartScales.Q_pos n) (ChartScales.Q_pos m)), ← two_mul, mul_comm,
      ChartScales.Q_rpow_mul_div_rpow]
  rw [piece_excluded_representation, piece_excluded_representation]
  simp only [absoluteChart_apply, toAbsolute_bandChart n m k hi, smul_smul]
  rw [band_source_cancel]

/-! ## Ordinary regularity before restricting to a bounded strip -/

/-- Chart points with positive time. -/
noncomputable def positiveChart : Set ChartPoint := {x | 0 < x.1.2.1.1}
/-- Chart points with positive radius and positive time. -/
noncomputable def positiveRadialChart : Set ChartPoint := {x | 0 < x.1.1 ∧ 0 < x.1.2.1.1}
/-- Absolute points with positive time. -/
noncomputable def positiveAbsolute : Set Absolute := {x | 0 < x.1.1.2.2}
/-- Absolute points with positive radius and positive time. -/
noncomputable def positiveRadialAbsolute : Set Absolute := {x | 0 < x.1.1.1 ∧ 0 < x.1.1.2.2}

/-- The positive-time chart set is open. -/
theorem isOpen_positiveChart : IsOpen positiveChart :=
  isOpen_lt continuous_const continuous_fst.snd.fst.fst
/-- The positive radius and time chart set is open. -/
theorem isOpen_positiveRadialChart : IsOpen positiveRadialChart :=
  (isOpen_lt continuous_const continuous_fst.fst).inter isOpen_positiveChart
/-- The positive-time absolute set is open. -/
private theorem isOpen_positiveAbsolute : IsOpen positiveAbsolute :=
  isOpen_lt continuous_const continuous_fst.fst.snd.snd
/-- The positive radius and time absolute set is open. -/
theorem isOpen_positiveRadialAbsolute : IsOpen positiveRadialAbsolute :=
  (isOpen_lt continuous_const continuous_fst.fst.fst).inter isOpen_positiveAbsolute

/-- The slow frequency is smooth at slow points with positive radius and time. -/
theorem contDiffAt_frequencySlow (B n : ℕ) {p : PhaseCalculus.Slow}
    (hR : 0 < p.1) (hT : 0 < p.2.2) :
    ContDiffAt ℝ ∞ (PrimaryGeometryAssembly.frequency certificate modulation upper B n) p := by
  have hs := (BaseContextAssembly.physicalComponent_smoothAt certificate modulation upper B n 1
    (x := BaseContextAssembly.insertSlow p) hT).comp p
      BaseContextAssembly.insertSlow.contDiff.contDiffAt
  have he : (fun y ↦ PrimaryGeometryAssembly.frequency certificate modulation upper B n y) =ᶠ[𝓝 p]
      (fun y ↦ (ChartScales.Q n ^ CoordinateAlgebra.A h *
        AnnularSlowBase.velocity certificate modulation upper B
          (BaseContextAssembly.physicalPoint h n (BaseContextAssembly.insertSlow y)) 1) / y.1) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hR,
      (isOpen_lt continuous_const continuous_snd.snd).mem_nhds hT] with y hyR hyT
    have hh := BaseContextAssembly.angularBase_physical certificate modulation upper B n
      (x := BaseContextAssembly.insertSlow y) hyT hyR
    apply (eq_div_iff hyR.ne').mpr
    simp only [BaseContextAssembly.base, BaseContextAssembly.frequencyBase,
      PrimaryGeometryAssembly.frequency, BaseContextAssembly.insertSlow,
      BaseContextAssembly.slowCoordinates_apply, mul_comm] at hh ⊢
    exact hh
  exact (hs.div contDiffAt_fst hR.ne').congr_of_eventuallyEq he

/-- The slow axial field is smooth at slow points with positive time. -/
theorem contDiffAt_axialSlow (B n : ℕ) {p : PhaseCalculus.Slow} (hT : 0 < p.2.2) :
    ContDiffAt ℝ ∞ (PrimaryGeometryAssembly.axial certificate modulation upper B n) p := by
  have hs := (BaseContextAssembly.physicalComponent_smoothAt certificate modulation upper B n 2
    (x := BaseContextAssembly.insertSlow p) hT).comp p
      BaseContextAssembly.insertSlow.contDiff.contDiffAt
  have he : (fun y ↦ PrimaryGeometryAssembly.axial certificate modulation upper B n y) =ᶠ[𝓝 p]
      (fun y ↦ ChartScales.Q n ^ CoordinateAlgebra.A h *
        AnnularSlowBase.velocity certificate modulation upper B
          (BaseContextAssembly.physicalPoint h n (BaseContextAssembly.insertSlow y)) 2) := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd.snd).mem_nhds hT] with y hyT
    exact BaseContextAssembly.axialBase_physical certificate modulation upper B n
      (x := BaseContextAssembly.insertSlow y) hyT
  exact hs.congr_of_eventuallyEq he

/-- The absolute amplitude is smooth on positive time. -/
theorem absoluteAmplitude_smooth (j : Fin 2) (L : Label B N0) :
    ContDiffOn ℝ ∞ (fun x : Absolute ↦ absoluteAmplitude j L x.1) positiveAbsolute := by
  have hg : ContDiff ℝ ∞ (fun x : Absolute ↦ (nativeSlow L x.1,x.1.2)) :=
    ((nativeSlow_smooth L).comp contDiff_fst).prodMk contDiff_fst.snd
  have hm : MapsTo (fun x : Absolute ↦ (nativeSlow L x.1,x.1.2)) positiveAbsolute
      WaveEdgeExtension.nativeSlowDomain := by
    exact fun x hx ↦ div_pos hx (ChartScales.Q_pos _)
  exact ((uncutAmplitude_smooth j L).comp hg.contDiffOn hm).const_smul _

/-- The absolute pressure coefficient is smooth on positive time. -/
theorem absolutePressureCoefficient_smooth (j : Fin 2) (L : Label B N0) :
    ContDiffOn ℝ ∞ (fun x : Absolute ↦ absolutePressure j L x.1) positiveAbsolute := by
  have hg : ContDiff ℝ ∞ (fun x : Absolute ↦ (nativeSlow L x.1,x.1.2)) :=
    ((nativeSlow_smooth L).comp contDiff_fst).prodMk contDiff_fst.snd
  have hm : MapsTo (fun x : Absolute ↦ (nativeSlow L x.1,x.1.2)) positiveAbsolute
      WaveEdgeExtension.nativeSlowDomain := by
    exact fun x hx ↦ div_pos hx (ChartScales.Q_pos _)
  exact ((uncutPressure_smooth j L).comp hg.contDiffOn hm).const_smul _

/-- The periodic Gaussian read on absolute points is smooth. -/
private theorem absoluteCutoff_smooth (j : Fin 2) (L : Label B N0) :
    ContDiff ℝ ∞ (fun x : Absolute ↦ periodicGaussian j L x.1.2) :=
  (periodicGaussian_smooth j L).comp contDiff_fst.snd

/-- The absolute cut amplitude is smooth on positive time. -/
private theorem absoluteCutAmplitude_smooth (j : Fin 2) (L : Label B N0) :
    ContDiffOn ℝ ∞ (absoluteCutAmplitude j L) positiveAbsolute :=
  (absoluteCutoff_smooth j L).contDiffOn.smul (absoluteAmplitude_smooth j L)

/-- The absolute phase is smooth on positive radius and time. -/
theorem absolutePhase_smooth (j : Fin 2) (L : Label B N0) :
    ContDiffOn ℝ ∞ (absolutePhase j L) positiveRadialAbsolute := by
  intro x hx
  have hR : 0 < (nativeSlow L x.1).1 := div_pos hx.1 (Real.sqrt_pos.mpr (ChartScales.Q_pos _))
  have hT : 0 < (nativeSlow L x.1).2.2 := div_pos hx.2 (ChartScales.Q_pos _)
  have hp := ((nativeSlow_smooth L).comp contDiff_fst).contDiffAt (x := x)
  have hF : ContDiffAt ℝ ∞ (fun y : Absolute ↦ (phases B N0 j).phase.F L (nativeSlow L y.1)) x :=
    (contDiffAt_frequencySlow B _ hR hT).comp x hp
  have hG : ContDiffAt ℝ ∞ (fun y : Absolute ↦ (phases B N0 j).phase.G L (nativeSlow L y.1)) x :=
    (contDiffAt_axialSlow B _ hT).comp x hp
  have hc : ContDiffAt ℝ ∞ (fun y : Absolute ↦
      PeriodicPhaseAssembly.periodicClock (geometry j L) (clockWindow L).cutoff y.1.2) x :=
    ((PeriodicPhaseAssembly.periodicClock_contDiff (geometry j L) (clockWindow L)).comp
      contDiff_fst.snd).contDiffAt
  have hP : ContDiffAt ℝ ∞ (fun y : Absolute ↦ periodicPhase j L (nativeSlow L y.1) y.1.2) x :=
    ((contDiffAt_const.mul hp.snd.fst).add (contDiffAt_const.mul hp.fst)).sub
      (hc.mul ((contDiffAt_const.mul hF).add (contDiffAt_const.mul hG)))
  exact ((contDiffAt_const.mul contDiffAt_snd).add (contDiffAt_const.mul hP)).contDiffWithinAt

/-- The absolute radial field is smooth on positive radius and time. -/
private theorem absoluteRadial_smooth : ContDiffOn ℝ ∞ absoluteRadial positiveRadialAbsolute := by
  intro x hx
  have hr : ContDiffAt ℝ ∞ (fun y : Absolute ↦
      RadialPullback.radialJacobian (ChartScales.radialExponent h) y.1.1.1) x :=
    contDiffAt_const.mul (contDiffAt_fst.fst.fst.rpow_const_of_ne hx.1.ne')
  exact ((contDiffAt_const.prodMk (hr.smul contDiffAt_const)).prodMk
    contDiffAt_const).contDiffWithinAt

/-- The phase normal of the absolute phase along the absolute directions. -/
noncomputable def absoluteNormal (j : Fin 2) (L : Label B N0) : Absolute → ℝ^3 :=
  phaseNormal absoluteRadius absoluteRadial absoluteAngular absoluteAxial (absolutePhase j L)

/-- The absolute normal is smooth on positive radius and time. -/
theorem absoluteNormal_smooth (j : Fin 2) (L : Label B N0) :
    ContDiffOn ℝ ∞ (absoluteNormal j L) positiveRadialAbsolute := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  fin_cases i
  · exact HarmonicCalculus.contDiffOn_along isOpen_positiveRadialAbsolute absoluteRadial_smooth
      (absolutePhase_smooth j L)
  · exact (HarmonicCalculus.contDiffOn_along isOpen_positiveRadialAbsolute contDiffOn_const
      (absolutePhase_smooth j L)).div
      contDiffOn_fst.fst.fst (fun x hx ↦ hx.1.ne')
  · exact HarmonicCalculus.contDiffOn_along isOpen_positiveRadialAbsolute contDiffOn_const
      (absolutePhase_smooth j L)

/-- The absolute phase is affine in the angle, with slope the angular mode. -/
theorem absolutePhase_angular (j : Fin 2) (L : Label B N0) :
    CopyAngularInvariance.AffinePhase ((0 : AbsolutePoint),1)
      (PrimaryGeometryAssembly.angularMode certificate modulation (choice B N0).prepared j L : ℝ)
      (absolutePhase j L) := by
  intro x t
  simp only [absolutePhase, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero,
    Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
  ring

/-- The absolute normal does not vanish on positive radius and time. -/
theorem absoluteNormal_ne (j : Fin 2) (L : Label B N0) {x : Absolute}
    (hx : x ∈ positiveRadialAbsolute) : absoluteNormal j L x ≠ 0 := by
  have hd := (absolutePhase_angular j L).directional_eq
    (((absolutePhase_smooth j L).contDiffAt
      (isOpen_positiveRadialAbsolute.mem_nhds hx)).differentiableAt (by simp))
  have hc : absoluteNormal j L x 1 =
      (PrimaryGeometryAssembly.angularMode certificate modulation (choice B N0).prepared j L : ℝ) /
        x.1.1.1 := by
    simpa only [absoluteNormal, phaseNormal, absoluteAngular, absoluteRadius, along,
      PiLp.single_apply, Matrix.cons_val_one, Matrix.cons_val_zero] using
      congrArg (fun a : ℝ ↦ a / x.1.1.1) hd
  have hp :
      (PrimaryGeometryAssembly.angularMode certificate modulation (choice B N0).prepared j L : ℝ) ≠
        0 :=
    Int.cast_ne_zero.mpr (PrimaryGeometryAssembly.angularMode_ne_zero certificate modulation
      (choice B N0).prepared j L)
  intro hz
  have hh := congrArg (fun v : ℝ^3 ↦ v 1) hz
  change absoluteNormal j L x 1 = 0 at hh
  rw [hc] at hh
  exact div_ne_zero hp hx.1.ne' hh

/-- The exact absolute amplitude is smooth on positive radius and time. -/
theorem absoluteExactAmplitude_smooth (j : Fin 2) (L : Label B N0) :
    ContDiffOn ℝ ∞ (absoluteExactAmplitude j L) positiveRadialAbsolute := by
  have ha : ContDiffOn ℝ ∞ (absoluteCutAmplitude j L) positiveRadialAbsolute :=
    (absoluteCutAmplitude_smooth j L).mono (fun _ hx ↦ hx.2)
  have hb := CurlClassBounds.normalCoefficient_contDiffOn (absoluteNormal_smooth j L) ha
    (fun _ hx ↦ absoluteNormal_ne j L hx)
  have hc := CurlClassBounds.cylindricalCurl_contDiffOn isOpen_positiveRadialAbsolute
    (R := absoluteRadius) (Vθ := absoluteAngular) (Vz := absoluteAxial)
    (contDiffOn_fst.fst.fst.inv (fun x hx ↦ hx.1.ne')) absoluteRadial_smooth
    contDiffOn_const contDiffOn_const hb
  exact ha.add ((hc.const_smul Complex.I).const_smul (1 / (1 : ℝ)))

/-- The profile radius of the native slow point of an absolute point. -/
noncomputable def amplitudeRadius (L : Label B N0) (x : Absolute) : ℝ :=
  PrimaryTargetBounds.profileRadius h (nativeSlow L x.1)

/-- The absolute amplitude vanishes when the amplitude radius leaves the open profile interval. -/
theorem absoluteAmplitude_zero_outside (j : Fin 2) (L : Label B N0) (x : Absolute)
    (hx : amplitudeRadius L x ∉ Ioo (PrimaryTargetBounds.leftRadius nominal)
      (PrimaryTargetBounds.rightRadius nominal)) :
    absoluteAmplitude j L x.1 = 0 := by
  change _ • (∑' k : TorusInverse.Frequency, CurlClassBounds.complexify
    (WaveEdgeExtension.nativeExtension nominal (outerRawVelocity j L)
      (nativeSlow L x.1,(geometry j L).coordinates k x.1.2))) = 0
  have hz : (∑' k : TorusInverse.Frequency, CurlClassBounds.complexify
    (WaveEdgeExtension.nativeExtension nominal (outerRawVelocity j L)
      (nativeSlow L x.1,(geometry j L).coordinates k x.1.2))) = 0 := by
    simpa only [tsum_zero] using (tsum_congr (fun k : TorusInverse.Frequency ↦
      show CurlClassBounds.complexify
          (WaveEdgeExtension.nativeExtension nominal (outerRawVelocity j L)
            (nativeSlow L x.1,(geometry j L).coordinates k x.1.2)) = 0 by
          rw [WaveEdgeExtension.nativeExtension_outside nominal _
            (x := (nativeSlow L x.1,(geometry j L).coordinates k x.1.2)) hx, map_zero]))
  rw [hz, smul_zero]

/-- Outside the closed profile interval the absolute amplitude and pressure vanish near the
point. -/
theorem absolutePair_zero_germ_outside (j : Fin 2) (L : Label B N0) {x : Absolute}
    (hT : x ∈ positiveAbsolute)
    (hx : amplitudeRadius L x ∉ Icc (PrimaryTargetBounds.leftRadius nominal)
      (PrimaryTargetBounds.rightRadius nominal)) :
    ((fun y : Absolute ↦ absoluteAmplitude j L y.1) =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    ((fun y : Absolute ↦ absolutePressure j L y.1) =ᶠ[𝓝 x] fun _ ↦ 0) := by
  have absolutePressure_zero_outside (j : Fin 2) (L : Label B N0) (x : Absolute)
      (hx : amplitudeRadius L x ∉ Ioo (PrimaryTargetBounds.leftRadius nominal)
        (PrimaryTargetBounds.rightRadius nominal)) :
      absolutePressure j L x.1 = 0 := by
    change _ • (∑' k : TorusInverse.Frequency,
      WaveEdgeExtension.nativeExtension nominal (outerRawPressure j L)
        (nativeSlow L x.1,(geometry j L).coordinates k x.1.2)) = 0
    have hz : (∑' k : TorusInverse.Frequency,
      WaveEdgeExtension.nativeExtension nominal (outerRawPressure j L)
        (nativeSlow L x.1,(geometry j L).coordinates k x.1.2)) = 0 := by
      simpa only [tsum_zero] using (tsum_congr (fun k : TorusInverse.Frequency ↦
        show WaveEdgeExtension.nativeExtension nominal (outerRawPressure j L)
          (nativeSlow L x.1,(geometry j L).coordinates k x.1.2) = 0 from
            WaveEdgeExtension.nativeExtension_outside nominal _ hx))
    rw [hz, smul_zero]
  have amplitudeRadius_smoothAt (L : Label B N0) {x : Absolute}
      (hx : x ∈ positiveAbsolute) : ContDiffAt ℝ ∞ (amplitudeRadius L) x := by
    have hy : 0 < (nativeSlow L x.1).2.2 :=
      div_pos hx (ChartScales.Q_pos _)
    have hp : ContDiffAt ℝ ∞ (fun y : Absolute ↦ nativeSlow L y.1) x :=
      ((nativeSlow_smooth L).comp contDiff_fst).contDiffAt
    have hq :=
      BaseChartJets.normalizedCoordinates_q_pos outgoing.data.h_pos outgoing.data.h_lt_half hy
    have hs :=
      (BaseChartJets.normalizedCoordinates_smoothAt outgoing.data.h_pos outgoing.data.h_lt_half
        hy).comp x hp
    exact hp.fst.div (hs.fst.sqrt hq.ne') (Real.sqrt_pos.mpr hq).ne'
  have hn : ∀ᶠ y in 𝓝 x, amplitudeRadius L y ∉
      Icc (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal) :=
    (amplitudeRadius_smoothAt L hT).continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds hx)
  constructor
  · filter_upwards [hn] with y hy
    exact absoluteAmplitude_zero_outside j L y (fun hh ↦ hy ⟨hh.1.le,hh.2.le⟩)
  · filter_upwards [hn] with y hy
    exact absolutePressure_zero_outside j L y (fun hh ↦ hy ⟨hh.1.le,hh.2.le⟩)

/-- Outside the closed profile interval the absolute velocity vanishes near the point. -/
private theorem absoluteVelocity_zero_germ_outside (j : Fin 2) (L : Label B N0) {x : Absolute}
    (hT : x ∈ positiveAbsolute)
    (hx : amplitudeRadius L x ∉ Icc (PrimaryTargetBounds.leftRadius nominal)
      (PrimaryTargetBounds.rightRadius nominal)) :
    absoluteVelocity j L =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have absoluteVelocity_tsupport (j : Fin 2) (L : Label B N0) :
      tsupport (absoluteVelocity j L) ⊆ tsupport (absoluteCutAmplitude j L) := by
    have hc : tsupport (absoluteExactAmplitude j L) ⊆ tsupport (absoluteCutAmplitude j L) := by
      unfold absoluteExactAmplitude CurlClassBounds.realizedCoefficient
        CurlClassBounds.curlRemainder
      exact (tsupport_add _ _).trans (union_subset subset_rfl
        ((tsupport_smul_subset_right _ _).trans ((tsupport_smul_subset_right _ _).trans
          ((CurlClassBounds.cylindricalCurl_tsupport_subset _ _ _ _ _).trans
            (CurlClassBounds.coefficient_tsupport_subset _ _ _ _ _ _)))))
    apply Subset.trans _ hc
    apply closure_mono
    intro x hx hz
    apply hx
    funext i
    simp [absoluteVelocity, vectorMode, mode, hz]
  have ha := (absolutePair_zero_germ_outside j L hT hx).1
  have hc : absoluteCutAmplitude j L =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [ha] with y hy
    simp [absoluteCutAmplitude, hy]
  exact notMem_tsupport_iff_eventuallyEq.mp
    (fun hm ↦ (notMem_tsupport_iff_eventuallyEq.mpr hc) (absoluteVelocity_tsupport j L hm))

/-- At nonpositive radius the amplitude radius lies outside the profile interval. -/
theorem amplitudeRadius_notMem_Icc_of_nonpos (L : Label B N0) {x : Absolute} (hx : x.1.1.1 ≤ 0) :
    amplitudeRadius L x ∉ Icc (PrimaryTargetBounds.leftRadius nominal)
        (PrimaryTargetBounds.rightRadius nominal) :=
  fun hi ↦ (not_lt_of_ge (show amplitudeRadius L x ≤ 0 from div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg hx (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
    ((PrimaryTargetBounds.leftRadius_pos nominal).trans_le hi.1)

/-- The piece velocity is smooth on positive time. -/
theorem piece_velocity_smooth (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((piece U j L).velocity n) positiveChart := by
  have absoluteVelocity_smooth (j : Fin 2) (L : Label B N0) :
      ContDiffOn ℝ ∞ (absoluteVelocity j L) positiveAbsolute := by
    intro x hx
    by_cases hr : 0 < x.1.1.1
    · have hs : ContDiffOn ℝ ∞ (absoluteVelocity j L) positiveRadialAbsolute :=
        contDiffOn_pi.mpr fun i ↦ Complex.reCLM.contDiff.comp_contDiffOn
          (HarmonicCalculus.contDiffOn_mode 1 (absolutePhase_smooth j L)
            (contDiffOn_pi.mp (absoluteExactAmplitude_smooth j L) i))
      exact (hs.contDiffAt (isOpen_positiveRadialAbsolute.mem_nhds ⟨hr,hx⟩)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq
        (absoluteVelocity_zero_germ_outside j L hx
          (amplitudeRadius_notMem_Icc_of_nonpos L (le_of_not_gt hr)))).contDiffWithinAt
  have hm : MapsTo (absoluteChart n) positiveChart positiveAbsolute := by
    exact fun x hx ↦ mul_pos (ChartScales.Q_pos n) hx
  exact (((absoluteVelocity_smooth j L).comp (absoluteChart n).contDiff.contDiffOn hm).const_smul
    (ChartScales.Q n ^ CoordinateAlgebra.A h)).congr
      (fun x _ ↦ piece_velocity_representation U j L n x)

/-- The piece pressure is smooth on positive time. -/
theorem piece_pressure_smooth (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((piece U j L).pressure n) positiveChart := by
  have absolutePressureMode_smooth (j : Fin 2) (L : Label B N0) :
      ContDiffOn ℝ ∞ (absolutePressureMode j L) positiveAbsolute := by
    have hp :
        ContDiffOn ℝ ∞ (fun y : Absolute ↦ absolutePressure j L y.1) positiveRadialAbsolute :=
      (absolutePressureCoefficient_smooth j L).mono (fun _ hx ↦ hx.2)
    have hs : ContDiffOn ℝ ∞ (absolutePressureMode j L) positiveRadialAbsolute :=
      Complex.reCLM.contDiff.comp_contDiffOn
        (HarmonicCalculus.contDiffOn_mode 1 (absolutePhase_smooth j L)
          ((absoluteCutoff_smooth j L).contDiffOn.smul hp))
    intro x hx
    by_cases hr : 0 < x.1.1.1
    · exact (hs.contDiffAt (isOpen_positiveRadialAbsolute.mem_nhds ⟨hr,hx⟩)).contDiffWithinAt
    · have hp := (absolutePair_zero_germ_outside j L hx
        (amplitudeRadius_notMem_Icc_of_nonpos L (le_of_not_gt hr))).2
      have hz : absolutePressureMode j L =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [hp] with y hy
        simp [absolutePressureMode, mode, hy]
      exact (contDiffAt_const.congr_of_eventuallyEq hz).contDiffWithinAt
  have hm : MapsTo (absoluteChart n) positiveChart positiveAbsolute := by
    exact fun x hx ↦ mul_pos (ChartScales.Q_pos n) hx
  exact (contDiffOn_const.mul
    ((absolutePressureMode_smooth j L).comp (absoluteChart n).contDiff.contDiffOn hm)).congr
      (fun x _ ↦ piece_pressure_representation U j L n x)

/-- The piece tangent velocity is smooth on positive time. -/
theorem piece_tangentVelocity_smooth (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((piece U j L).tangentVelocity n) positiveChart := by
  have absoluteTangent_smooth (j : Fin 2) (L : Label B N0) :
      ContDiffOn ℝ ∞ (absoluteTangent j L) positiveAbsolute := by
    have ha : ContDiffOn ℝ ∞ (absoluteCutAmplitude j L) positiveRadialAbsolute :=
      (absoluteCutAmplitude_smooth j L).mono (fun _ hx ↦ hx.2)
    have hs : ContDiffOn ℝ ∞ (absoluteTangent j L) positiveRadialAbsolute := by
      apply contDiffOn_pi.mpr
      intro i
      exact Complex.reCLM.contDiff.comp_contDiffOn (HarmonicCalculus.contDiffOn_mode 1
        (absolutePhase_smooth j L) (contDiffOn_pi.mp ha i))
    intro x hx
    by_cases hr : 0 < x.1.1.1
    · exact (hs.contDiffAt (isOpen_positiveRadialAbsolute.mem_nhds ⟨hr,hx⟩)).contDiffWithinAt
    · have hp := (absolutePair_zero_germ_outside j L hx
        (amplitudeRadius_notMem_Icc_of_nonpos L (le_of_not_gt hr))).1
      have hz : absoluteTangent j L =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [hp] with y hy
        funext i
        simp [absoluteTangent, vectorMode, mode, hy]
      exact (contDiffAt_const.congr_of_eventuallyEq hz).contDiffWithinAt
  have hm : MapsTo (absoluteChart n) positiveChart positiveAbsolute := by
    exact fun x hx ↦ mul_pos (ChartScales.Q_pos n) hx
  exact (((absoluteTangent_smooth j L).comp (absoluteChart n).contDiff.contDiffOn hm).const_smul
    (ChartScales.Q n ^ CoordinateAlgebra.A h)).congr
      (fun x _ ↦ piece_tangent_representation U j L n x)

/-- The absolute Gaussian coefficient is smooth on positive time. -/
theorem absoluteGaussianCoefficient_smooth (j : Fin 2) (L : Label B N0) :
    ContDiffOn ℝ ∞ (absoluteGaussianCoefficient j L) positiveAbsolute := by
  have hd : ContDiffOn ℝ ∞ (along absoluteFast (fun y ↦ periodicGaussian j L y.1.2))
      positiveAbsolute :=
    HarmonicCalculus.contDiffOn_along isOpen_positiveAbsolute contDiffOn_const
      (absoluteCutoff_smooth j L).contDiffOn
  exact hd.smul (absoluteAmplitude_smooth j L)

/-- At a chart point with positive radius and time, the amplitude radius is the radius divided by
`qLength`. -/
theorem amplitudeRadius_chart (L : Label B N0) (n : ℕ) {x : ChartPoint}
    (hT : 0 < x.1.2.1.1) (hR : 0 < x.1.1) :
    amplitudeRadius L (absoluteChart n x) = x.1.1 / VariableGaugeMean.qLength (2*h) x.1.2.1 := by
  change PrimaryTargetBounds.profileRadius h (nativeSlow L (toAbsolute n x.1)) = _
  rw [nativeSlow_toAbsolute_eq_slowChange,
    SelectedSignedGeometry.profileRadius_slowChange (F := outgoing)
      (ChartScales.Q_pos n) (ChartScales.Q_pos _) hT hR]
  unfold PrimaryTargetBounds.profileRadius VariableGaugeMean.qLength
  rw [BaseChartJets.normalizedCoordinates_eq]
  rfl

/-- Where the piece velocity is nonzero, the radius lies in the profile interval scaled by
`qLength`. -/
theorem piece_velocity_support (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ) {x : ChartPoint}
    (hT : 0 < x.1.2.1.1) (hne : (piece U j L).velocity n x ≠ 0) :
    x.1.1 ∈ Icc (VariableGaugeMean.qLength (2*h) x.1.2.1 * PrimaryTargetBounds.leftRadius nominal)
      (VariableGaugeMean.qLength (2*h) x.1.2.1 * PrimaryTargetBounds.rightRadius nominal) := by
  have piece_velocity_zero_germ_nonpositive (U : LocalSignedRequest.SlowRegion (2*h))
      (j : Fin 2) (L : Label B N0) (n : ℕ) {x : ChartPoint}
      (hT : 0 < x.1.2.1.1) (hR : x.1.1 ≤ 0) :
      (piece U j L).velocity n =ᶠ[𝓝 x] fun _ ↦ 0 := by
    have ht : absoluteChart n x ∈ positiveAbsolute := mul_pos (ChartScales.Q_pos n) hT
    have hr : (absoluteChart n x).1.1.1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hR
    have hz :=
      (absoluteVelocity_zero_germ_outside j L ht
        (amplitudeRadius_notMem_Icc_of_nonpos L hr)).comp_tendsto
      (absoluteChart n).continuous.continuousAt
    filter_upwards [hz] with y hy
    change absoluteVelocity j L (absoluteChart n y) = 0 at hy
    rw [piece_velocity_representation, hy, smul_zero]
  have hr : 0 < x.1.1 := by
    by_contra hh
    exact hne ((piece_velocity_zero_germ_nonpositive U j L n hT (le_of_not_gt hh)).self_of_nhds)
  have ht : absoluteChart n x ∈ positiveAbsolute := mul_pos (ChartScales.Q_pos n) hT
  have hm : amplitudeRadius L (absoluteChart n x) ∈
      Icc (PrimaryTargetBounds.leftRadius nominal) (PrimaryTargetBounds.rightRadius nominal) := by
    by_contra hh
    have hz := (absoluteVelocity_zero_germ_outside j L ht hh).self_of_nhds
    apply hne
    rw [piece_velocity_representation, hz, smul_zero]
  rw [amplitudeRadius_chart L n hT hr] at hm
  have hq : 0 < VariableGaugeMean.qLength (2*h) x.1.2.1 :=
    VariableGaugeMean.qLength_pos (by linarith [outgoing.data.h_pos])
      (by linarith [outgoing.data.h_lt_half]) hT
  exact ⟨by simpa only [mul_comm] using (le_div_iff₀ hq).mp hm.1,
    by simpa only [mul_comm] using (div_le_iff₀ hq).mp hm.2⟩

/-! ## Periodicity on the common covers -/

section PeriodicCalculus

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A directional derivative of periodic data along a periodic field is periodic. -/
theorem along_translate (w : E) {f : E → F} {V : E → E}
    (hf : ∀ x, f (x + w) = f x) (hV : ∀ x, V (x + w) = V x) (x : E) :
    along V f (x+w) = along V f x := by
  unfold along
  rw [← fderiv_comp_add_right w, show (fun y ↦ f (y+w)) = f from funext hf, hV]

/-- The realized curl-corrected coefficient of periodic data is periodic. -/
private theorem realizedCoefficient_translate (w : E) (K : ℝ) {R Φ : E → ℝ}
    {Vr Vt Vz : E → E} {a : E → ComplexVector}
    (hR : ∀ x, R (x + w) = R x) (hΦ : ∀ x, Φ (x + w) = Φ x)
    (ha : ∀ x, a (x + w) = a x) (hr : ∀ x, Vr (x + w) = Vr x)
    (ht : ∀ x, Vt (x + w) = Vt x) (hz : ∀ x, Vz (x + w) = Vz x) (x : E) :
    CurlClassBounds.realizedCoefficient K R Vr Vt Vz Φ a (x+w) =
      CurlClassBounds.realizedCoefficient K R Vr Vt Vz Φ a x := by
  have cylindricalCurl_translate (w : E) {R : E → ℝ} {Vr Vt Vz : E → E}
      {a : E → ComplexVector} (hR : ∀ x, R (x+w) = R x)
      (ha : ∀ x, a (x+w) = a x) (hr : ∀ x, Vr (x+w) = Vr x)
      (ht : ∀ x, Vt (x+w) = Vt x) (hz : ∀ x, Vz (x+w) = Vz x) (x : E) :
      CurlClassBounds.cylindricalCurl R Vr Vt Vz a (x+w) =
        CurlClassBounds.cylindricalCurl R Vr Vt Vz a x := by
    have hi i : ∀ y, a (y+w) i = a y i := fun y ↦ congrFun (ha y) i
    have hdr i := along_translate w (f := fun y ↦ a y i) (hi i) hr x
    have hdt i := along_translate w (f := fun y ↦ a y i) (hi i) ht x
    have hdz i := along_translate w (f := fun y ↦ a y i) (hi i) hz x
    simp only [CurlClassBounds.cylindricalCurl, hR, ha,
      hdr, hdt, hdz]
  have phaseNormal_translate (w : E) {R Φ : E → ℝ} {Vr Vt Vz : E → E}
      (hR : ∀ x, R (x+w) = R x) (hΦ : ∀ x, Φ (x+w) = Φ x)
      (hr : ∀ x, Vr (x+w) = Vr x) (ht : ∀ x, Vt (x+w) = Vt x)
      (hz : ∀ x, Vz (x+w) = Vz x) (x : E) :
      phaseNormal R Vr Vt Vz Φ (x+w) = phaseNormal R Vr Vt Vz Φ x := by
    simp only [phaseNormal, hR, along_translate w hΦ hr,
      along_translate w hΦ ht, along_translate w hΦ hz]
  have hc : ∀ y, CurlClassBounds.coefficient R Vr Vt Vz Φ a (y+w) =
      CurlClassBounds.coefficient R Vr Vt Vz Φ a y := by
    intro y
    simp only [CurlClassBounds.coefficient, phaseNormal_translate w hR hΦ hr ht hz, ha]
  simp only [CurlClassBounds.realizedCoefficient, CurlClassBounds.curlRemainder,
    ha, cylindricalCurl_translate w hR hc hr ht hz]

end PeriodicCalculus

/-- The deck translation of chart points by the lattice point of `k`. -/
noncomputable def chartDeck (k : TorusInverse.Frequency) : ChartPoint :=
  ((0, ((0,0), TorusAverages.latticePoint k)),0)

/-- A lattice copy sum over the torus coordinates is invariant under a lattice shift of the cover
point. -/
private theorem native_copy_sum_periodic {E : Type} [NormedAddCommGroup E]
    (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (f : Plane → E) (Y : Plane) (k : TorusInverse.Frequency) :
    (∑' a : TorusInverse.Frequency, f ((geometry j L).coordinates a
      ((CommonCoverSolve.coverPower (CommonWindow.index h n)).symm
        (Y + TorusAverages.latticePoint k)))) =
    ∑' a : TorusInverse.Frequency, f ((geometry j L).coordinates a
      ((CommonCoverSolve.coverPower (CommonWindow.index h n)).symm Y)) := by
  simp only [chartGeometry_coordinates n j L hi]
  change PeriodizedWaveBounds.copySum (fun a Z ↦ f ((chartGeometry n j L).coordinates a Z))
    (Y + TorusAverages.latticePoint k) = _
  apply PeriodizedWaveBounds.copySum_translate _ (fun Z ↦ Z + TorusAverages.latticePoint k)
    (Equiv.addRight (CommonCoverSolve.coverIndex (chartGeometry n j L).gap k))
  exact fun a Z ↦ congrArg f ((chartGeometry n j L).coordinates_deck a k Z)

/-- The periodic clock is invariant under a lattice shift of the cover point. -/
private theorem native_clock_periodic (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (Y : Plane) (k : TorusInverse.Frequency) :
    PeriodicPhaseAssembly.periodicClock (geometry j L) (clockWindow L).cutoff
      ((CommonCoverSolve.coverPower (CommonWindow.index h n)).symm
        (Y + TorusAverages.latticePoint k)) =
    PeriodicPhaseAssembly.periodicClock (geometry j L) (clockWindow L).cutoff
      ((CommonCoverSolve.coverPower (CommonWindow.index h n)).symm Y) :=
  native_copy_sum_periodic j L n hi (fun z ↦ (clockWindow L).cutoff z * z.2) Y k

/-- The chart phase is invariant under deck translations. -/
theorem chart_phase_periodic (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (k : TorusInverse.Frequency) (x : ChartPoint) :
    (chartCoefficients j L).phase n (x + chartDeck k) = (chartCoefficients j L).phase n x := by
  simp only [chartCoefficients, absolutePhase, periodicPhase, nativeSlow, toAbsolute,
    chartDeck, Prod.fst_add, Prod.snd_add, add_zero, native_clock_periodic j L n hi]

/-- The chart amplitude is invariant under deck translations. -/
theorem chart_amplitude_periodic (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (k : TorusInverse.Frequency) (x : ChartPoint) :
    (chartCoefficients j L).amplitude n (x + chartDeck k) =
      (chartCoefficients j L).amplitude n x := by
  simp only [chartCoefficients, absoluteAmplitude, nativeSlow, toAbsolute,
    chartDeck, Prod.fst_add, Prod.snd_add, add_zero, uncutAmplitude]
  exact congrArg (fun a : ComplexVector ↦ ChartScales.Q n ^ CoordinateAlgebra.A h •
    (ChartScales.Q (BaseChartJets.cellBand L) ^ (-CoordinateAlgebra.A h) • a))
    (native_copy_sum_periodic j L n hi
      (fun z ↦
        CurlClassBounds.complexify (attachedRawVelocity j L (nativeSlow L (toAbsolute n x.1), z)))
      x.1.2.2 k)

/-- The chart pressure is invariant under deck translations. -/
theorem chart_pressure_periodic (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (k : TorusInverse.Frequency) (x : ChartPoint) :
    (chartCoefficients j L).pressure n (x + chartDeck k) =
      (chartCoefficients j L).pressure n x := by
  simp only [chartCoefficients, absolutePressure, nativeSlow, toAbsolute,
    chartDeck, Prod.fst_add, Prod.snd_add, add_zero, uncutPressure]
  exact congrArg (fun a : ℂ ↦ ChartScales.Q n ^ (2*CoordinateAlgebra.A h) •
    (ChartScales.Q (BaseChartJets.cellBand L) ^ (-(2*CoordinateAlgebra.A h)) • a))
    (native_copy_sum_periodic j L n hi
      (fun z ↦ attachedRawPressure j L (nativeSlow L (toAbsolute n x.1), z)) x.1.2.2 k)

/-- The chart cutoff is invariant under deck translations. -/
theorem chart_cutoff_periodic (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (k : TorusInverse.Frequency) (x : ChartPoint) :
    chartCutoff j L n (x + chartDeck k) = chartCutoff j L n x := by
  simp only [chartCutoff, periodicGaussian, toAbsolute, chartDeck, Prod.snd_add,
    Prod.fst_add, native_clock_periodic j L n hi]

/-- The exact amplitude of a piece is invariant under deck translations. -/
theorem piece_exactAmplitude_periodic (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (k : TorusInverse.Frequency) (x : ChartPoint) :
    (piece U j L).exactCoefficients.amplitude n (x+chartDeck k) =
      (piece U j L).exactCoefficients.amplitude n x := by
  have chart_radial_periodic (B n : ℕ) (k : TorusInverse.Frequency) (x : ChartPoint) :
      (PrimaryResidualClass.directions (commonContext B)).radialField n (x+chartDeck k) =
        (PrimaryResidualClass.directions (commonContext B)).radialField n x := by
    apply (absoluteChart n).injective
    rw [absoluteChart_radial, absoluteChart_radial]
    simp [absoluteRadial, absoluteChart_apply, toAbsolute, chartDeck]
  apply realizedCoefficient_translate (chartDeck k)
  · intro y
    change (y+chartDeck k).1.1 = y.1.1
    simp [chartDeck]
  · exact chart_phase_periodic j L n hi k
  · intro y
    change chartCutoff j L n (y+chartDeck k) •
      (chartCoefficients j L).amplitude n (y+chartDeck k) = _
    rw [chart_cutoff_periodic j L n hi k, chart_amplitude_periodic j L n hi k]
    rfl
  · exact chart_radial_periodic B n k
  · intro _; rfl
  · intro y; rfl

/-- The piece velocity is invariant under deck translations. -/
theorem piece_velocity_periodic (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (k : TorusInverse.Frequency) (x : ChartPoint) :
    (piece U j L).velocity n (x+chartDeck k) = (piece U j L).velocity n x := by
  funext i
  change ((piece U j L).exactCoefficients.amplitude n (x+chartDeck k) i *
    carrier ((chartCoefficients j L).frequency n) ((chartCoefficients j L).phase n)
      (x+chartDeck k)).re = _
  rw [piece_exactAmplitude_periodic U j L n hi k]
  simp only [carrier, chart_phase_periodic j L n hi k]
  rfl

/-- The piece tangent velocity is invariant under deck translations. -/
theorem piece_tangentVelocity_periodic (U : LocalSignedRequest.SlowRegion (2 * h))
    (j : Fin 2) (L : Label B N0) (n : ℕ)
    (hi : CommonWindow.index h n ≤ ChartScales.nativeIndex h (BaseChartJets.cellBand L))
    (k : TorusInverse.Frequency) (x : ChartPoint) :
    (piece U j L).tangentVelocity n (x+chartDeck k) = (piece U j L).tangentVelocity n x := by
  funext i
  change ((chartCutoff j L n (x+chartDeck k) •
      (chartCoefficients j L).amplitude n (x+chartDeck k)) i *
    carrier ((chartCoefficients j L).frequency n) ((chartCoefficients j L).phase n)
      (x+chartDeck k)).re = _
  rw [chart_cutoff_periodic j L n hi k, chart_amplitude_periodic j L n hi k]
  simp only [carrier, chart_phase_periodic j L n hi k]
  rfl

end NavierStokes.SelectedPrimaryCoherence
