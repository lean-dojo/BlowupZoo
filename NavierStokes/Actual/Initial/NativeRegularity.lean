/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Primary.Bounds
import NavierStokes.Actual.Primary.Coherence

/-!
# Full-chart regularity of the initial native copy coefficients

The Section 7 wave construction copies native pulse coefficients to each rectangle and frequency
before taking curls of supported potentials (Lemma 7.7). The copied amplitude, pressure coefficient
and potential coefficient of the initial stage are smooth on the whole positive chart. The copied
fields use the flat radial attachment, so their regularity holds across its boundary and at zero
radius, not only inside the native estimate domain. The phase normal is smooth and nonzero on the
positive radial chart, which lets the curl-class normal coefficient inherit smoothness. Since the
phase is affine in the angle, the stripped coefficients do not depend on the angular variable.

## Main definitions

* `copyAmplitude`, `copyPressureCoefficient`, `copyPotentialCoefficient`: the copied velocity
  amplitude, pressure coefficient and inverse-carrier potential coefficient of a label.

## Main results

* `copyAmplitude_smooth`, `copyPotentialCoefficient_smooth`,
  `copyPressureCoefficient_smooth_radial`: smoothness on the positive chart.
* `copyPotentialCoefficient_angle`: the copied potential coefficient does not depend on the angle.
-/

open NavierStokes.SelectedSignedGeometry (Native)
open NavierStokes.TorusInverse (Frequency)

noncomputable section

namespace NavierStokes.InitialNativeRegularity

open Set Function Filter
open CorrectionInitialization SelectedPrimaryBounds
open scoped ContDiff Topology BigOperators

/-- Points of the full chart. -/
abbrev Point := SelectedPrimary.FullPoint

variable {B N0 : ℕ}

/-- The same copied amplitude used by `InitialPhysicalData`. -/
noncomputable def copyAmplitude (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : Point) : HarmonicCalculus.ComplexVector :=
  copied (CoordinateAlgebra.A SelectedPrimary.h) cutNativeVelocity l n k (nativeOfFull x)

/-- The pressure scaling exponent is twice the velocity exponent. -/
noncomputable def copyPressureCoefficient (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : Point) : ℂ :=
  copied (2 * CoordinateAlgebra.A SelectedPrimary.h) cutNativePressure l n k (nativeOfFull x)

/-- The inverse-carrier potential formed from the copied amplitude. -/
noncomputable def copyPotentialCoefficient (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : Point) : HarmonicCalculus.ComplexVector :=
  CurlClassBounds.inverseCarrier ((cutCoefficients l).frequency n) •
    CurlClassBounds.normalCoefficient
      ((cutCoefficients l).normal fullStrip (directions B) n x)
      (copyAmplitude l k n x)

/-- The Gaussian profile attached to a label is smooth. -/
private theorem gaussian_smooth (l : SignedLabel B N0) :
    ContDiff ℝ ∞ (SelectedPrimary.gaussian l.2) :=
  GaussianTailFlat.profile_contDiff.comp (contDiff_snd.snd.div_const _)

/-- A copied family of fields smooth on the native slow domain is smooth on the positive chart.
The band cutoff is discrete: in active bands the copy map preserves positive native time, and in
all other bands the field is identically zero. -/
private theorem copied_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : SignedLabel B N0 → Native → E)
    (hf : ∀ l, ContDiffOn ℝ ∞ (f l) WaveEdgeExtension.nativeSlowDomain)
    (l : SignedLabel B N0) (k : Frequency) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun x : Point ↦ copied a f l n k (nativeOfFull x))
      SelectedPrimaryCoherence.positiveChart := by
  classical
  by_cases hn : Near l n
  · simp only [copied, ite_eq_left hn]
    exact ((hf l).comp ((copyPoint_smooth l n k).comp nativeOfFull.contDiff).contDiffOn
      fun x hx ↦ SelectedSignedGeometry.slowChange_time (ChartScales.Q_pos n)
        (ChartScales.Q_pos (spatialLabel l).1) hx).const_smul _
  · simp only [copied, ite_eq_right hn]
    exact contDiffOn_const

/-- The copied amplitude is smooth on the positive chart. -/
private theorem copyAmplitude_smooth (l : SignedLabel B N0) (k : Frequency) (n : ℕ) :
    ContDiffOn ℝ ∞ (copyAmplitude l k n) SelectedPrimaryCoherence.positiveChart :=
  copied_smooth _ cutNativeVelocity (fun l ↦ (gaussian_smooth l).contDiffOn.smul
    ((SelectedPrimary.attachedRawVelocity_smooth B N0 l.1 l.2).continuousLinearMap_comp
      CurlClassBounds.complexify)) l k n

/-- The phase normal of the cut coefficients equals that of the chart coefficients. -/
private theorem cutNormal_eq (l : SignedLabel B N0) (n : ℕ) :
    (cutCoefficients l).normal fullStrip (directions B) n =
      (SelectedPrimary.chartCoefficients l.1 l.2).normal fullStrip (directions B) n := by
  simp only [cutCoefficients, LinearWaveBounds.WaveCoefficients.withCutoff,
    LinearWaveBounds.WaveCoefficients.normal]

/-- The phase normal is smooth on the positive radial chart, since it is a fixed positive multiple
of the absolute normal in the absolute chart. -/
private theorem normal_smooth (l : SignedLabel B N0) (n : ℕ) :
    ContDiffOn ℝ ∞ ((cutCoefficients l).normal fullStrip (directions B) n)
      SelectedPrimaryCoherence.positiveRadialChart := by
  have he : (cutCoefficients l).normal fullStrip (directions B) n = fun x ↦
      ((1 / (ChartScales.carrier SelectedPrimary.h n : ℝ)) * Real.sqrt (ChartScales.Q n)) •
        SelectedPrimaryCoherence.absoluteNormal l.1 l.2
          (SelectedPrimaryCoherence.absoluteChart n x) := by
    rw [cutNormal_eq]
    funext x
    simpa only [SelectedPrimary.piece, fullStrip, strip, directions] using
      (SelectedPrimaryCoherence.chart_normal_absolute (B := B) (N0 := N0) region l.1 l.2 n x)
  rw [he]
  have hm : MapsTo (SelectedPrimaryCoherence.absoluteChart n)
      SelectedPrimaryCoherence.positiveRadialChart
        SelectedPrimaryCoherence.positiveRadialAbsolute := by
    intro x hx
    exact ⟨mul_pos (Real.sqrt_pos.mpr (ChartScales.Q_pos n)) hx.1,
      mul_pos (ChartScales.Q_pos n) hx.2⟩
  exact ((SelectedPrimaryCoherence.absoluteNormal_smooth l.1 l.2).comp
    (SelectedPrimaryCoherence.absoluteChart n).contDiff.contDiffOn hm).const_smul _

/-- The phase normal does not vanish on the positive radial chart. -/
private theorem normal_ne (l : SignedLabel B N0) (n : ℕ) {x : Point}
    (hx : x ∈ SelectedPrimaryCoherence.positiveRadialChart) :
    (cutCoefficients l).normal fullStrip (directions B) n x ≠ 0 := by
  rw [cutNormal_eq]
  simpa only [SelectedPrimary.piece, fullStrip, strip, directions] using
    (SelectedPrimaryCoherence.piece_normal_ne (B := B) (N0 := N0) region l.1 l.2 n hx)

/-- The copied potential coefficient is jointly smooth on the positive radial chart, across every
radial support boundary. -/
theorem copyPotentialCoefficient_smooth (l : SignedLabel B N0) (k : Frequency) (n : ℕ) :
    ContDiffOn ℝ ∞ (copyPotentialCoefficient l k n)
      SelectedPrimaryCoherence.positiveRadialChart :=
  (CurlClassBounds.normalCoefficient_contDiffOn (normal_smooth l n)
    ((copyAmplitude_smooth l k n).mono (fun _ hx ↦ hx.2))
    (fun _ hx ↦ normal_ne l n hx)).const_smul _

/-- The copied pressure coefficient is smooth on the positive radial chart. -/
theorem copyPressureCoefficient_smooth_radial (l : SignedLabel B N0) (k : Frequency) (n : ℕ) :
    ContDiffOn ℝ ∞ (copyPressureCoefficient l k n)
      SelectedPrimaryCoherence.positiveRadialChart :=
  (copied_smooth _ cutNativePressure (fun l ↦ (gaussian_smooth l).contDiffOn.smul
    (SelectedPrimary.attachedRawPressure_smooth B N0 l.1 l.2)) l k n).mono fun _ hx ↦ hx.2

/-- The phase is affine in the angle, so its phase normal is angle-independent, even where
derivatives are defined by totalization. -/
private theorem normal_invariant (l : SignedLabel B N0) (n : ℕ) :
    CopyAngularInvariance.Invariant ((0 : LocalSignedRequest.Point), 1)
      ((cutCoefficients l).normal fullStrip (directions B) n) := by
  let h := SelectedPrimary.chartCoefficients_angular l.1 l.2
  obtain ⟨m, hm⟩ := h.phase n
  exact CopyAngularInvariance.phaseNormal_invariant (h.radius n)
    (PrimaryResidualClass.directions_radial_invariant (SelectedPrimary.commonContext B) n)
    (CopyAngularInvariance.Invariant.const _) (CopyAngularInvariance.Invariant.const _) hm

/-- The copied potential coefficient does not depend on the angle: at angle `θ` it equals its
value at angle zero. The copied amplitude is angle-independent and so is the phase normal. -/
theorem copyPotentialCoefficient_angle (l : SignedLabel B N0) (k : Frequency) (n : ℕ)
    (x : LocalSignedRequest.Point) (θ : ℝ) :
    copyPotentialCoefficient l k n (x, θ) = copyPotentialCoefficient l k n (x, 0) :=
  CopyAngularInvariance.invariant_eq_zeroSlice (((normal_invariant l n).map₂
    (PrimaryResidualClass.invariant_fst fun y ↦ copied (CoordinateAlgebra.A SelectedPrimary.h)
      cutNativeVelocity l n k (SelectedSignedGeometry.meanEquiv.symm y))
    CurlClassBounds.normalCoefficient).map
      (fun z ↦ CurlClassBounds.inverseCarrier ((cutCoefficients l).frequency n) • z)) x θ

end NavierStokes.InitialNativeRegularity
