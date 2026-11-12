/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.Harmonics.Interaction.WaveInteraction
import NavierStokes.Waves.Signed.Physical.WaveUpdate
import NavierStokes.Waves.Particular.Wave.Transport

/-!
# Initial primary residual classes

Lemma 7.7 of the paper makes the primary pulses divergence free by a
cutoff and curl correction, and the residual identity (7.40) splits the
linear residual into a good part and a Gaussian cutoff error. That
construction is cast in the harmonic block form used by the correction
cycle. The primary field is lifted to an explicit angle, and invariance
under angular translation shows that each piece is a single harmonic with
integer angular frequency `kp n`. Its real projection gives the block
coefficients. The good part lies in the wave class with exponent `1 - 3κ`,
and the improved nonlinear bound uses the exact divergence of the curl
before projecting onto finite harmonics. With `κ ≤ 1/10`, the initial
residual block has wave exponent `7/10` and band limit 2.

## Main definitions

* `directions`: the graph directions lifted to the explicit angle.
* `AngularData`: the angular translation data of one primary field.
* `realProjection`: the real part as a real-linear map.

## Main results

* `AngularData.constructedGood`: the good part is invariant under angular translation.
* `pair_field_of_invariant`: an invariant conjugate-pair field is the real
  projection of its complex mode.
-/

noncomputable section

namespace NavierStokes.PrimaryResidualClass

open Set Function Filter HarmonicCalculus HarmonicFields WeightedClasses
open CopyAngularInvariance
open scoped Topology ContDiff BigOperators ComplexConjugate

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The context's graph directions lifted to the explicit angle. -/
noncomputable def directions (c : CorrectionState.Context D) :
    LinearWaveBounds.GraphDirections (D × ℝ) where
  radial := (c.operators.eR, 0)
  auxiliary := (c.operators.vR, 0)
  axial := (c.operators.eZ, 0)
  angular := (0, 1)
  slow := (c.operators.eT, 0)
  fast := (c.operators.vT, 0)
  radialScale := c.operators.radialFrequency
  fastScale := c.operators.fastCoefficient
  radialProfile := fun p ↦ c.operators.radialProfile p.1

/-- The lifted radial direction is the context radial frame direction. -/
theorem directions_radial (c : CorrectionState.Context D) (n : ℕ) :
    (directions c).radialField n =
      HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).radial := by
  funext p
  simp [directions, LinearWaveBounds.GraphDirections.radialField,
    HarmonicResidual.liftDirection, HarmonicResidual.contextFrame, smul_smul]

/-- The lifted axial direction on the product strip is the context axial frame direction. -/
theorem directions_axial (s : StripData D) (c : CorrectionState.Context D)
    (hε : s.epsilon = c.operators.epsilon) (n : ℕ) :
    (directions c).axialField (HarmonicWaveInteraction.productStrip s) n =
      HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).axial := by
  funext p
  simp [directions, LinearWaveBounds.GraphDirections.axialField,
    HarmonicResidual.liftDirection, HarmonicResidual.contextFrame,
    HarmonicWaveInteraction.productStrip, HarmonicWaveInteraction.pullbackStrip, hε]

/-- The lifted time direction on the product strip is the context time frame direction. -/
theorem directions_time (s : StripData D) (c : CorrectionState.Context D)
    (hε : s.epsilon = c.operators.epsilon) (n : ℕ) :
    LinearWaveResidual.timeDirection ((HarmonicWaveInteraction.productStrip s).epsilon n)
      ((directions c).fastField n) (fun _ ↦ (directions c).slow) =
        HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).time := by
  funext p
  simp [directions, LinearWaveBounds.GraphDirections.fastField, LinearWaveResidual.timeDirection,
    HarmonicResidual.liftDirection, HarmonicResidual.contextFrame,
    HarmonicWaveInteraction.productStrip, HarmonicWaveInteraction.pullbackStrip, hε]

/-- Primitive angular translation data for one primary field. -/
structure AngularData (a : LinearWaveBounds.WaveCoefficients (D × ℝ))
    (ψ : ℕ → D × ℝ → ℝ) : Prop where
  /-- The wave radius is invariant under fast-angle translation at every band. -/
  radius : ∀ n, Invariant ((0 : D), 1) (a.radius n)
  /-- The radial base velocity is invariant under fast-angle translation at every band. -/
  radialBase : ∀ n, Invariant ((0 : D), 1) (a.radialBase n)
  /-- The base angular frequency is invariant under fast-angle translation at every band. -/
  frequencyBase : ∀ n, Invariant ((0 : D), 1) (a.frequencyBase n)
  /-- The axial base velocity is invariant under fast-angle translation at every band. -/
  axialBase : ∀ n, Invariant ((0 : D), 1) (a.axialBase n)
  /-- Each band phase is affine with a constant rate under fast-angle translation. -/
  phase : ∀ n, ∃ m, AffinePhase ((0 : D), 1) m (a.phase n)
  /-- The wave amplitude is invariant under fast-angle translation at every band. -/
  amplitude : ∀ n, Invariant ((0 : D), 1) (a.amplitude n)
  /-- The wave pressure is invariant under fast-angle translation at every band. -/
  pressure : ∀ n, Invariant ((0 : D), 1) (a.pressure n)
  /-- The cutoff is invariant under fast-angle translation at every band. -/
  cutoff : ∀ n, Invariant ((0 : D), 1) (ψ n)

/-- A function of the first component alone is invariant under translation of the angle. -/
theorem invariant_fst {E : Type} (f : D → E) :
    Invariant ((0 : D), 1) (fun p : D × ℝ ↦ f p.1) := by
  intro p t
  simp

/-- The lifted radial direction is invariant under translation of the angle. -/
theorem directions_radial_invariant (c : CorrectionState.Context D) (n : ℕ) :
    Invariant ((0 : D), 1) ((directions c).radialField n) := by
  rw [directions_radial]
  exact invariant_fst (fun x ↦ ((HarmonicResidual.contextFrame c n).radial x, (0 : ℝ)))

/-- The corrected amplitude is invariant under angular translation. -/
theorem AngularData.corrected_amplitude {a : LinearWaveBounds.WaveCoefficients (D × ℝ)}
    {ψ : ℕ → D × ℝ → ℝ} (ha : AngularData a ψ) (s : StripData D)
    (c : CorrectionState.Context D) (n : ℕ) :
    Invariant ((0 : D), 1)
      ((a.corrected (HarmonicWaveInteraction.productStrip s) (directions c) ψ).amplitude n) :=
  corrected_amplitude_invariant ψ ha.radius (directions_radial_invariant c)
    (fun _ ↦ Invariant.const _) ha.phase ha.amplitude ha.cutoff n

/-- The corrected pressure is invariant under angular translation. -/
theorem AngularData.corrected_pressure {a : LinearWaveBounds.WaveCoefficients (D × ℝ)}
    {ψ : ℕ → D × ℝ → ℝ} (ha : AngularData a ψ) (s : StripData D)
    (c : CorrectionState.Context D) (n : ℕ) :
    Invariant ((0 : D), 1)
      ((a.corrected (HarmonicWaveInteraction.productStrip s) (directions c) ψ).pressure n) :=
  corrected_pressure_invariant ψ ha.pressure ha.cutoff n

/-- The good part of the constructed residual is invariant under angular translation. -/
theorem AngularData.constructedGood {a : LinearWaveBounds.WaveCoefficients (D × ℝ)}
    {ψ : ℕ → D × ℝ → ℝ} (ha : AngularData a ψ) (s : StripData D)
    (c : CorrectionState.Context D) (n : ℕ) :
    Invariant ((0 : D), 1)
      (a.constructedGood (HarmonicWaveInteraction.productStrip s) (directions c) ψ n) := by
  obtain ⟨m, hm⟩ := ha.phase n
  have hc : Invariant ((0 : D), 1)
      (((a.withCutoff ψ).curlCorrection (HarmonicWaveInteraction.productStrip s) (directions c))
          n) :=
    curlRemainder_invariant (ha.radius n) (directions_radial_invariant c n)
      (Invariant.const _) (Invariant.const _)
      (coefficient_invariant (ha.radius n) (directions_radial_invariant c n)
        (Invariant.const _) (Invariant.const _) hm
        ((ha.cutoff n).map₂ (ha.amplitude n) (fun r v ↦ r • v))) (a.frequency n)
  exact (ParticularWaveAssembly.principal_invariant _ _ (ha.radius n) (ha.frequencyBase n)
    (ha.axialBase n) (directions_radial_invariant c n) (Invariant.const _) (Invariant.const _)
    (Invariant.const _) hm hc (Invariant.const _)).map₂
      (ParticularWaveAssembly.remainder_invariant _ _ (ha.radius n) (ha.radialBase n)
        (ha.frequencyBase n) (ha.axialBase n) (directions_radial_invariant c n) (Invariant.const _)
        (Invariant.const _) (Invariant.const _) (Invariant.const _) hm
        (ha.corrected_amplitude s c n) (ha.corrected_pressure s c n)) (· + ·)

/-- Projection of a complex number to its real part, as a real-linear map. -/
noncomputable def realProjection : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

/-- `realProjection z` is the real part of `z`, as a complex number. -/
@[simp] theorem realProjection_apply (z : ℂ) : realProjection z = (z.re : ℂ) := rfl

/-- For an invariant amplitude with affine phase, the conjugate-pair field is the real projection
of the complex mode. -/
theorem pair_field_of_invariant {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X × ℝ → ℂ} {Φ : X × ℝ → ℝ} (k : ℝ) (kp : ℤ)
    (hf : Invariant ((0 : X), 1) f)
    (hΦ : ∀ x θ, k * Φ (x, θ) = k * Φ (x, 0) + (kp : ℝ) * θ) (p : X × ℝ) :
    field (ErrorHarmonics.conjugatePair 1 (fun x ↦ f (x, 0))) k
      (fun x ↦ Φ (x, 0)) kp p = realProjection (mode k Φ f p) := by
  rw [ErrorHarmonics.field_conjugatePair, ← hΦ p.1 p.2]
  have hc := character_eq_carrier 1 k Φ p
  simp only [Int.cast_one, mul_one] at hc
  rw [hc]
  change ((f (p.1, 0) * carrier k Φ p).re : ℂ) = ((f p * carrier k Φ p).re : ℂ)
  rw [invariant_eq_zeroSlice hf p.1 p.2]

end NavierStokes.PrimaryResidualClass
