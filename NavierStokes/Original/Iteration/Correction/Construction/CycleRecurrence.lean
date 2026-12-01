/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Construction.CycleParameters

/-!
# Native equations and the cycle recurrence

Step (i) of Proposition 9.6 works with the native amplitude equations: on the native coordinates
the harmonic residual of each band wave is the linear wave residual of the context applied to its
modes. A cycle is a recurrence on the state together with its coefficient data and axisymmetric
alias, and its representation is preserved by every step. The later sections prove the uniform gains
of the constructed waves, the pressure debt of the wave means, the signed family of a cycle and
uniform bounds on the periodized coefficients.

## Main definitions

* `CycleState`: a represented state with its coefficients and axisymmetric alias.
* `CycleState.step`, `CycleState.iterate`: one cycle and its iterates.
* `signedFamily`: the signed wave family of one cycle.

## Main results

* `native_context_residual`: the harmonic residual of a band wave is the linear wave residual.
* `CycleState.iterate_representation`: every iterate is represented by its coefficients.
* `waveStage_residual_uniform`, `meanStage_residual_uniform`: the wave and mean stages keep the
  uniform residual estimates.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.6, Step 1: the amplitude equations for the supported harmonics, solved
  by Proposition 7.2.
-/

noncomputable section

namespace NavierStokes.CorrectionStep

open UniformBlockBounds (nativeStrip)

open Set WeightedClasses MeanIncrementBounds
open scoped ContDiff BigOperators

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

section NativeEquations

open Set Filter WeightedClasses HarmonicCalculus CorrectionState
open scoped ContDiff Topology

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- If the amplitude and pressure vanish near `x`, so does the harmonic residual. -/
theorem harmonicResidual_zero_germ
    (a : LinearWaveBounds.WaveCoefficients D) (s : StripData D)
    (d : LinearWaveBounds.GraphDirections D) {n : ℕ} {x : D}
    (ha : a.amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) (hp : a.pressure n =ᶠ[𝓝 x] fun _ ↦ 0) :
    a.harmonicResidual s d n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hv : vectorMode (a.frequency n) (a.phase n) (a.amplitude n) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [ha] with y hy
    ext j
    simp only [vectorMode, mode, hy, Pi.zero_apply, zero_mul]
  have hpr : mode (a.frequency n) (a.phase n) (a.pressure n) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hp] with y hy
    simp only [mode, hy, zero_mul]
  have hh := ParticularWaveAssembly.linearResidual_germ hv hpr (s.epsilon n) (a.radius n)
    (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
    (LinearWaveResidual.timeDirection (s.epsilon n) (d.fastField n) (fun _ ↦ d.slow))
    (LinearWaveResidual.complexBase (a.radius n) (a.radialBase n) (a.frequencyBase n)
        (a.axialBase n))
  simp only [PeriodizedWaveBounds.linearResidual_zero] at hh
  exact hh

/-- Where the localized amplitude and pressure of copy `i` vanish near `x`, the corrected
residual plus the source equals the local good and Gaussian remainders. -/
theorem local_cancellation_of_zero_germs
    (a : PeriodizedWaveBounds.CopyData D I) (s : StripData D)
    (d : LinearWaveBounds.GraphDirections D) {n : ℕ} {i : I} {x : D}
    (ha : (a.localized i).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0)
    (hp : (a.localized i).pressure n =ᶠ[𝓝 x] fun _ ↦ 0)
    (hg : a.localGaussian d n i =ᶠ[𝓝 x] fun _ ↦ 0)
    (hf : a.source n =ᶠ[𝓝 x] fun _ ↦ 0) :
    (a.corrected s d i).harmonicResidual s d n x +
        (fun j ↦ a.source n x j * carrier (a.background.frequency n) (a.background.phase n) x) =
      (fun j ↦ (a.localGood s d n i x j + a.localGaussian d n i x j) *
        carrier (a.background.frequency n) (a.background.phase n) x) := by
  have hz := (LocalizedWaveBounds.nativeFamily a).outputs_zero_germs s d ha hp
  have hcor : (a.corrected s d i).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0 := hz.2.1
  have hgood : a.localGood s d n i =ᶠ[𝓝 x] fun _ ↦ 0 := hz.2.2
  have hres := harmonicResidual_zero_germ (a.corrected s d i) s d hcor hp
  rw [hres.self_of_nhds, hf.self_of_nhds, hgood.self_of_nhds, hg.self_of_nhds]
  ext j
  simp

end NativeEquations

section PeriodizedSignedLinear
open Set Filter WeightedClasses HarmonicCalculus CorrectionState
open scoped ContDiff Topology

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

namespace PeriodizedSignedParameters
variable {p : PeriodizedSignedParameters D I} {s : StripData D}
  {P : ℕ → D → ℝ} {κ β : ℝ}
  {request : ℕ → D × ℝ → Vec2}

/-- The frame match of the label carries over to its common coefficients. -/
theorem frame_common (p : PeriodizedSignedParameters D I) (s : StripData D)
    (request : ℕ → D × ℝ → Vec2) {c : Context D}
    (hm : WaveFrameMatch c (HarmonicWaveInteraction.productStrip s) p.directions p.base) :
    WaveFrameMatch c (HarmonicWaveInteraction.productStrip s) p.directions
      ((p.copyData s request).commonCorrected (HarmonicWaveInteraction.productStrip s)
          p.directions) :=
  ⟨hm.epsilon, hm.radius, hm.radial, hm.angular, hm.axial, hm.time,
    hm.radialBase, hm.angularBase, hm.axialBase⟩

/-- The exact block of a signed label has no zero angular mode. -/
theorem exactBlock_zero (p : PeriodizedSignedParameters D I) (s : StripData D)
    (request : ℕ → D × ℝ → Vec2) :
    HarmonicWaveInteraction.ZeroMode (p.exactBlock s request) :=
  (SignedWaveUpdate.coefficientBlock_zero_coefficient _ _ _ _ _).1

/-- The exact block of a signed label has zero pressure in the zero mode. -/
theorem exactBlock_pressure_zero (p : PeriodizedSignedParameters D I) (s : StripData D)
    (request : ℕ → D × ℝ → Vec2) :
    ∀ n, (p.exactBlock s request).pressure n 0 = 0 :=
  (SignedWaveUpdate.coefficientBlock_zero_coefficient _ _ _ _ _).2

end PeriodizedSignedParameters

end PeriodizedSignedLinear

section ParticularLinear
open Set WeightedClasses HarmonicCalculus
open ParticularWaveBounds LinearWaveBounds
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reindexing coefficients, strip and directions by an isometry reindexes the harmonic
residual. -/
private theorem harmonicResidual_reindex (e : D ≃ₗᵢ[ℝ] E) (a : WaveCoefficients E)
    (s : StripData E) (d : GraphDirections E) (n : ℕ) (x : D) :
    (reindexCoefficients e a).harmonicResidual (reindexStrip e s) (reindexDirections e d) n x =
      a.harmonicResidual s d n (e x) := by
  have ht : LinearWaveResidual.timeDirection ((reindexStrip e s).epsilon n)
      ((reindexDirections e d).fastField n) (fun _ ↦ (reindexDirections e d).slow) =
      reindexVector e (LinearWaveResidual.timeDirection (s.epsilon n)
        (d.fastField n) (fun _ ↦ d.slow)) := by
    funext y
    simp only [LinearWaveResidual.timeDirection, GraphDirections.fastField,
      reindexDirections, reindexStrip, reindexVector, map_sub, map_smul]
  unfold WaveCoefficients.harmonicResidual
  rw [reindex_radialField, reindex_axialField, ht]
  exact StateReindex.linearResidual_field_pull e (s.epsilon n) (a.radius n)
    (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
    (LinearWaveResidual.timeDirection (s.epsilon n) (d.fastField n) (fun _ ↦ d.slow))
    (LinearWaveResidual.complexBase (a.radius n) (a.radialBase n) (a.frequencyBase n)
        (a.axialBase n))
    (vectorMode (a.frequency n) (a.phase n) (a.amplitude n))
    (mode (a.frequency n) (a.phase n) (a.pressure n)) x

open CorrectionState TorusInverse CommonCoverSolve ParticularWaveAssembly CopyAngularInvariance
open scoped ContDiff BigOperators

namespace ParticularParameters
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {p : ParticularParameters Q} {s : StripData (Q × Plane)}
  {c : Context (Q × Plane)} {u : State (Q × Plane)} {b : HarmonicBlock (Q × Plane)}
  {G A : HarmonicResidual.BlockCoefficients (Q × Plane)} {j : ℤ}
  {W : ℕ → (Q × ℝ) × Plane → ℝ} {α κ : ℝ}

/-- Shuffling the angle back sends the native strip to the product strip. -/
private theorem angleStrip_nativeStrip (s : StripData (Q × Plane)) :
    reindexStrip angleShuffle (nativeStrip s) = HarmonicWaveInteraction.productStrip s := by rfl

/-- On the native coordinates, the harmonic residual of the band `j` wave is the linear
wave residual of the context applied to its modes. -/
theorem native_context_residual (p : ParticularParameters Q) (s : StripData (Q × Plane))
    (c : Context (Q × Plane)) (u : State (Q × Plane)) (b : HarmonicBlock (Q × Plane))
    (G A : HarmonicResidual.BlockCoefficients (Q × Plane)) (j : ℤ)
    (hm : WaveFrameMatch c (HarmonicWaveInteraction.productStrip s)
      (reindexDirections angleShuffle p.directions) (reindexCoefficients angleShuffle p.background))
    (n : ℕ) (x : (Q × Plane) × ℝ) :
    (p.wave s c u b G A j).harmonicResidual (nativeStrip s) p.directions n (angleShuffle x) =
      LinearWaveResidual.linearResidual (c.operators.epsilon n)
        (fun y : (Q × Plane) × ℝ ↦ c.operators.radius y.1) (radialDirection c n) angularDirection
        (axialDirection c n) (timeDirection c n) (complexBase c n)
        (fun y ↦ vectorMode ((p.wave s c u b G A j).frequency n) ((p.wave s c u b G A j).phase n)
          ((p.wave s c u b G A j).amplitude n) (angleShuffle y))
        (fun y ↦ mode ((p.wave s c u b G A j).frequency n) ((p.wave s c u b G A j).phase n)
          ((p.wave s c u b G A j).pressure n) (angleShuffle y)) x := by
  have hw : WaveFrameMatch c (HarmonicWaveInteraction.productStrip s)
      (reindexDirections angleShuffle p.directions)
      (reindexCoefficients angleShuffle (p.wave s c u b G A j)) :=
    ⟨hm.epsilon, hm.radius, hm.radial, hm.angular, hm.axial, hm.time,
      hm.radialBase, hm.angularBase, hm.axialBase⟩
  rw [← harmonicResidual_reindex angleShuffle (p.wave s c u b G A j) (nativeStrip s) p.directions,
    angleStrip_nativeStrip, hw.harmonicResidual]
  rfl

end ParticularParameters

end ParticularLinear

section Recurrence
open Set CorrectionState WeightedClasses
open scoped BigOperators

/-- The axisymmetric part of the alias error, stored separately from the labeled
coefficients. -/
abbrev AxisymmetricAlias := ℕ → CyclePoint → Fin 3 → ℝ

/-- The real field of the coefficients `a` on the carrier of the block `b`. -/
noncomputable def coefficientField (b : HarmonicBlock CyclePoint)
    (a : HarmonicResidual.BlockCoefficients CyclePoint) : Oscillation CyclePoint :=
  fun n x i ↦
      (HarmonicFields.field (a n i) (b.frequency n) (b.phase n) (b.angularFrequency n) x).re

/-- The axisymmetric alias is kept separately from the spatial labels.
No slot support is imposed on a zero angular mode. -/
structure CycleRepresentation {ι : Type} (v : CycleCoefficients ι)
    (u : State CyclePoint) (axis : AxisymmetricAlias) : Prop where
  /-- The oscillatory state velocity is the finite sum of the active block velocities. -/
  velocity : ∀ n x i, u.oscillation n x i = ∑ l ∈ v.labels n, (v.blocks l).oscillation n x i
  /-- The oscillatory state pressure is the finite sum of the active block pressures. -/
  pressure : ∀ n x, u.oscillatoryPressure n x = ∑ l ∈
      v.labels n, (v.blocks l).oscillatoryPressure n x
  /-- The Gaussian state error is the finite sum of the active Gaussian coefficient fields. -/
  gaussian : ∀ n x i, u.errors.gaussian n x i = ∑ l ∈
      v.labels n, coefficientField (v.blocks l) (v.gaussian l) n x i
  /-- The state alias is the sum of the active alias fields and the axisymmetric alias. -/
  aliasError : ∀ n x i, u.errors.aliasError n x i =
    (∑ l ∈ v.labels n, coefficientField (v.blocks l) (v.aliasCoefficients l) n x i) + axis n x.1 i

/-- A common integer bound for stored coefficient values, including errors. -/
structure CoefficientBands {ι : Type} (v : CycleCoefficients ι) : Prop where
  /-- Every block's velocity and pressure coefficients are limited to the residual band. -/
  velocityPressure : ∀ l, (v.blocks l).BandLimited v.residualBand
  /-- Every Gaussian coefficient is limited to the residual band. -/
  gaussian : ∀ l n i, HarmonicFields.BandLimited (v.gaussian l n i) v.residualBand
  /-- Every alias coefficient is limited to the residual band. -/
  aliasError : ∀ l n i, HarmonicFields.BandLimited (v.aliasCoefficients l n i) v.residualBand

namespace CycleParameters
variable {ι : Type} (p : CycleParameters ι) (v : CycleCoefficients ι)
    (c : Context CyclePoint) (u : State CyclePoint)

/-- The particular block of each label has the carrier of the current block. -/
theorem particular_carrier (l : ι) :
    LabelSumBounds.SameCarrier (v.blocks l) (p.particularBlock v c u l) :=
  ⟨rfl, rfl, rfl⟩

/-- The new nonzero harmonic data are sums of the old and
constructed coefficients. All new mean aliases remain in the separate field. -/
noncomputable def nextCoefficients : CycleCoefficients ι where
  labels := v.labels
  blocks := p.finalBlock v c u
  gaussian := fun l ↦ v.gaussian l + (p.particularGaussianBlock v c u l).velocity +
    (p.signedGaussianBlock v c u l).velocity
  aliasCoefficients := v.aliasCoefficients
  residualBand := 2 * max v.residualBand 1

/-- The axisymmetric alias after one cycle: the temporal alias and the change in the
radial pressure alias are added. -/
noncomputable def nextAxisymmetricAlias (axis : AxisymmetricAlias) : AxisymmetricAlias :=
  fun n x i ↦ axis n x i +
    VariableGaugeMean.temporalAliasState p.gauge p.timeExponent p.commonIndex c
        (p.afterSigned v c u) n (x, 0) i +
    (VariableGaugeMean.pressureAliasState p.gauge c (p.afterRank v c u) n (x, 0) i -
      VariableGaugeMean.pressureAliasState p.gauge c u n (x, 0) i)

/-- The oscillation of the final block is the sum of the current, particular and signed
oscillations. -/
theorem finalBlock_oscillation
    (hc : ∀ l, LabelSumBounds.SameCarrier (v.blocks l) (p.signedBlock v c u l)) (l : ι) :
    (p.finalBlock v c u l).oscillation = (v.blocks l).oscillation +
      (p.particularBlock v c u l).oscillation + (p.signedBlock v c u l).oscillation := by
  have hs :
      LabelSumBounds.SameCarrier
        (HarmonicWaveInteraction.addBlock (v.blocks l) (p.particularBlock v c u l))
        (p.signedBlock v c u l) :=
    ⟨(hc l).frequency, (hc l).phase, (hc l).angular⟩
  rw [finalBlock, LabelSumBounds.addBlock_oscillation _ _ hs,
      LabelSumBounds.addBlock_oscillation _ _ (p.particular_carrier v c u l)]

/-- The pressure of the final block is the sum of the current, particular and signed
pressures. -/
theorem finalBlock_pressure
    (hc : ∀ l, LabelSumBounds.SameCarrier (v.blocks l) (p.signedBlock v c u l)) (l : ι) :
    (p.finalBlock v c u l).oscillatoryPressure = (v.blocks l).oscillatoryPressure +
      (p.particularBlock v c u l).oscillatoryPressure +
          (p.signedBlock v c u l).oscillatoryPressure := by
  have hs :
      LabelSumBounds.SameCarrier
        (HarmonicWaveInteraction.addBlock (v.blocks l) (p.particularBlock v c u l))
        (p.signedBlock v c u l) :=
    ⟨(hc l).frequency, (hc l).phase, (hc l).angular⟩
  rw [finalBlock, addBlock_pressure _ _ hs, addBlock_pressure _ _ (p.particular_carrier v c u l)]

/-- The Gaussian field of the next coefficients adds the particular and signed Gaussian
fields to the current one. -/
theorem nextCoefficients_gaussian_field
    (hc : ∀ l, LabelSumBounds.SameCarrier (v.blocks l) (p.signedBlock v c u l))
    (l : ι) (n : ℕ) (x : CyclePoint × ℝ) (i : Fin 3) :
    coefficientField ((p.nextCoefficients v c u).blocks l) ((p.nextCoefficients v c u).gaussian l) n
        x i =
      coefficientField (v.blocks l) (v.gaussian l) n x i +
        (p.particularGaussianBlock v c u l).oscillation n x i +
        (p.signedGaussianBlock v c u l).oscillation n x i := by
  have hs : LabelSumBounds.SameCarrier (v.blocks l) (p.signedGaussianBlock v c u l) :=
    ⟨(hc l).frequency, (hc l).phase, (hc l).angular⟩
  have hp : LabelSumBounds.SameCarrier (v.blocks l) (p.particularGaussianBlock v c u l) :=
    ⟨rfl, rfl, rfl⟩
  change (HarmonicFields.field (v.gaussian l n i +
      (p.particularGaussianBlock v c u l).velocity n i +
          (p.signedGaussianBlock v c u l).velocity n i)
      ((v.blocks l).frequency n) ((v.blocks l).phase n) ((v.blocks l).angularFrequency n) x).re = _
  rw [HarmonicResidual.field_add, HarmonicResidual.field_add, Complex.add_re, Complex.add_re]
  simp only [coefficientField, HarmonicBlock.oscillation, hp.frequency, hp.phase, hp.angular,
    hs.frequency, hs.phase, hs.angular]

/-- One cycle preserves the representation of the state by its coefficients. -/
theorem next_representation {axis : AxisymmetricAlias}
    (hrep : CycleRepresentation v u axis)
    (hc : ∀ l, LabelSumBounds.SameCarrier (v.blocks l) (p.signedBlock v c u l)) :
    CycleRepresentation (p.nextCoefficients v c u) (p.next v c u)
      (p.nextAxisymmetricAlias v c u axis) := by
  constructor
  · intro n x i
    rw [p.next_oscillation]
    simp only [Pi.add_apply, hrep.velocity n x i, particularVelocity, signedVelocity,
      LabelSumBounds.fieldSum, nextCoefficients, p.finalBlock_oscillation v c u hc,
      Finset.sum_add_distrib]
  · intro n x
    rw [p.next_oscillatoryPressure]
    simp only [Pi.add_apply, hrep.pressure n x, particularPressure, signedPressure,
      nextCoefficients, p.finalBlock_pressure v c u hc, Finset.sum_add_distrib]
  · intro n x i
    rw [p.next_gaussian_error]
    simp only [Pi.add_apply, hrep.gaussian n x i, particularGaussian, signedGaussian,
      LabelSumBounds.fieldSum, p.nextCoefficients_gaussian_field v c u hc,
      show (p.nextCoefficients v c u).labels = v.labels from rfl, Finset.sum_add_distrib]
  · intro n x i
    rw [p.next_alias_error]
    simp only [Pi.add_apply, Pi.sub_apply, hrep.aliasError n x i, nextCoefficients,
      coefficientField, finalBlock, HarmonicWaveInteraction.addBlock, nextAxisymmetricAlias]
    simp only [VariableGaugeMean.temporalAliasState, VariableGaugeMean.pressureAliasState]
    ring

/-- One cycle preserves the common coefficient bands. -/
theorem next_coefficient_bands (h : CoefficientBands v) :
    CoefficientBands (p.nextCoefficients v c u) := by
  have hn : max v.residualBand 1 ≤ 2 * max v.residualBand 1 := by omega
  have hb l : (p.finalBlock v c u l).BandLimited (max v.residualBand 1) := by
    simpa only [max_self] using p.finalBlock_band v c u h.velocityPressure l
  have hg l n i : HarmonicFields.BandLimited
      ((p.nextCoefficients v c u).gaussian l n i) (max v.residualBand 1) := by
    exact (((h.gaussian l n i).mono (le_max_left _ _)).add
      (((p.particularGaussianBlock_band v c u l).1 n i).mono (le_max_left _ _))).add
      ((((p.signed l).gaussianBlock_band p.strip (p.signedRequest v c u)).1 n i).mono
          (le_max_right _ _))
  exact ⟨fun l ↦ ⟨fun n i ↦ ((hb l).1 n i).mono hn, fun n ↦ ((hb l).2 n).mono hn⟩,
    fun l n i ↦ (hg l n i).mono hn,
    fun l n i ↦ (h.aliasError l n i).mono ((le_max_left _ _).trans hn)⟩

/-- The residual value bound of the next state is derived from
stored coefficient bands, independently of a norm estimate. -/
theorem next_residual_band (h : CoefficientBands v) (l : ι) :
    (HarmonicResidual.residualBlock c (p.next v c u)
      ((p.nextCoefficients v c u).blocks l) ((p.nextCoefficients v c u).gaussian l)
      ((p.nextCoefficients v c u).aliasCoefficients l)).BandLimited
      (p.nextCoefficients v c u).residualBand := by
  have hb : (p.finalBlock v c u l).BandLimited (max v.residualBand 1) := by
    simpa only [max_self] using p.finalBlock_band v c u h.velocityPressure l
  have hg n i : HarmonicFields.BandLimited
      ((p.nextCoefficients v c u).gaussian l n i) (max v.residualBand 1) := by
    exact (((h.gaussian l n i).mono (le_max_left _ _)).add
      (((p.particularGaussianBlock_band v c u l).1 n i).mono (le_max_left _ _))).add
      ((((p.signed l).gaussianBlock_band p.strip (p.signedRequest v c u)).1 n i).mono
          (le_max_right _ _))
  have ha n i : HarmonicFields.BandLimited
      ((p.nextCoefficients v c u).aliasCoefficients l n i) (max v.residualBand 1) :=
    (h.aliasError l n i).mono (le_max_left _ _)
  have he := HarmonicResidual.residualBlock_band c (p.next v c u) (p.finalBlock v c u l)
    ((p.nextCoefficients v c u).gaussian l) ((p.nextCoefficients v c u).aliasCoefficients l) hb hg
        ha
  have hn : max (max v.residualBand 1 + max v.residualBand 1) (max v.residualBand 1) =
      2 * max v.residualBand 1 := by omega
  simp only [hn] at he
  exact he

end CycleParameters

/-- The represented state and its coefficient data evolve together. -/
structure CycleState (ι : Type) where
  /-- The represented correction state. -/
  state : State CyclePoint
  /-- The coefficient data that represent the state. -/
  coefficients : CycleCoefficients ι
  /-- The axisymmetric part of the alias error. -/
  axisymmetricAlias : AxisymmetricAlias

namespace CycleState
variable {ι : Type}

/-- One cycle applied to the stored state, coefficients and axisymmetric alias. -/
noncomputable def step (p : CycleParameters ι) (c : Context CyclePoint) (u : CycleState ι) :
    CycleState ι where
  state := p.next u.coefficients c u.state
  coefficients := p.nextCoefficients u.coefficients c u.state
  axisymmetricAlias := p.nextAxisymmetricAlias u.coefficients c u.state u.axisymmetricAlias

/-- The state after `n` cycles, using the parameters `p k` at cycle `k`. -/
noncomputable def iterate (p : ℕ → CycleParameters ι) (c : Context CyclePoint)
    (seed : CycleState ι) : ℕ → CycleState ι
  | 0 => seed
  | n + 1 => (iterate p c seed n).step (p n) c

/-- Every iterate keeps the representation of its seed. -/
theorem iterate_representation (p : ℕ → CycleParameters ι) (c : Context CyclePoint)
    (seed : CycleState ι)
    (hseed : CycleRepresentation seed.coefficients seed.state seed.axisymmetricAlias)
    (hc : ∀ n l, let v := iterate p c seed n
      LabelSumBounds.SameCarrier (v.coefficients.blocks l)
          ((p n).signedBlock v.coefficients c v.state l)) :
    ∀ n, let v := iterate p c seed n
      CycleRepresentation v.coefficients v.state v.axisymmetricAlias := by
  intro n
  induction n with
  | zero => exact hseed
  | succ n ih =>
    exact (p n).next_representation (iterate p c seed n).coefficients c (iterate p c seed n).state
        ih (hc n)

end CycleState

end Recurrence

section PeriodizedCurl
open Set Filter WeightedClasses HarmonicCalculus CorrectionState
open scoped ContDiff Topology InnerProductSpace

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

open CommonCoverSolve TorusInverse ParticularWaveAssembly ParticularWaveBounds LinearWaveBounds

namespace ParticularParameters
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {p : ParticularParameters Q} {s : StripData (Q × Plane)}
  {c : Context (Q × Plane)} {u : State (Q × Plane)} {b : HarmonicBlock (Q × Plane)}
  {G A : HarmonicResidual.BlockCoefficients (Q × Plane)} {j : ℤ}
  {W : ℕ → (Q × ℝ) × Plane → ℝ} {α κ : ℝ}

/-- On the native coordinates, the cylindrical divergence of the context equals the one
built from the particular directions. -/
theorem native_context_divergence (p : ParticularParameters Q) (s : StripData (Q × Plane))
    (c : Context (Q × Plane))
    (hm : WaveFrameMatch c (HarmonicWaveInteraction.productStrip s)
      (reindexDirections angleShuffle p.directions) (reindexCoefficients angleShuffle p.background))
    (a : ((Q × ℝ) × Plane) → ComplexVector) (n : ℕ) (x : (Q × Plane) × ℝ) :
    cylindricalDivergence (fun y ↦ c.operators.radius y.1) (radialDirection c n)
      angularDirection (axialDirection c n) (fun y ↦ a (angleShuffle y)) x =
      cylindricalDivergence (p.background.radius n) (p.directions.radialField n)
        (fun _ ↦ p.directions.angular) (p.directions.axialField (nativeStrip s) n) a
            (angleShuffle x) := by
  have hr : StateReindex.vector (angleShuffle (P := Q)) (p.directions.radialField n) =
      radialDirection c n :=
    (reindex_radialField (angleShuffle (P := Q)) p.directions n).symm.trans (hm.radial n)
  have hz :
      StateReindex.vector (angleShuffle (P := Q)) (p.directions.axialField (nativeStrip s) n) =
      axialDirection c n := by
    change reindexVector (angleShuffle (P := Q)) (p.directions.axialField (nativeStrip s) n) = _
    rw [← reindex_axialField (angleShuffle (P := Q)) p.directions (nativeStrip s) n,
        angleStrip_nativeStrip]
    exact hm.axial n
  have hθ : StateReindex.vector (angleShuffle (P := Q)) (fun _ ↦ p.directions.angular) =
      angularDirection (D := Q × Plane) := by
    funext _
    exact hm.angular
  have hR : (fun y ↦ p.background.radius n (angleShuffle y)) =
      (fun y : (Q × Plane) × ℝ ↦ c.operators.radius y.1) := hm.radius n
  rw [← hr, ← hz, ← hθ, ← hR]
  simp only [cylindricalDivergence, StateReindex.along_pull_component]

end ParticularParameters

end PeriodizedCurl

section UniformCycleGains
open Set Filter WeightedClasses MeanIncrementBounds CorrectionState
open LabelSumBounds UniformHarmonicInteraction
open scoped ContDiff Topology
variable {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Coefficient extraction preserves constants chosen before the spatial
label. The identity concerns the linear field and retained Gaussian. -/
theorem linearGoodBlock_cancel_uniform {s : StripData D} {P : ι → ℕ → D → ℝ} {γ : ℝ}
    (c : Context D) (a b source good : ι → HarmonicBlock D)
    (g : ι → HarmonicResidual.BlockCoefficients D)
    (hr : ∀ n, ContDiffOn ℝ ∞ (HarmonicResidual.contextFrame c n).radial s.domain)
    (hz : ∀ n, ContDiffOn ℝ ∞ (HarmonicResidual.contextFrame c n).axial s.domain)
    (hB : SmoothTriple s.domain c.base)
    (hb : ∀ l n i, HarmonicResidual.SmoothCoefficients s.domain ((b l).velocity n i))
    (hp : ∀ l n, HarmonicResidual.SmoothCoefficients s.domain ((b l).pressure n))
    (hΦ : ∀ l n, ContDiffOn ℝ ∞ ((a l).phase n) s.domain)
    (hkp : ∀ l n, (a l).angularFrequency n ≠ 0)
    (hs : ∀ l n i, HarmonicFields.ConjugateSymmetric ((source l).velocity n i))
    (hg : ∀ l n i, HarmonicFields.ConjugateSymmetric ((good l).velocity n i))
    (hgood : UniformVelocity s P γ good)
    (hcancel : ∀ l n x, x ∈ s.domain → ∀ θ i, linearBlockField c (a l) (b l) n (x, θ) i +
      (HarmonicWaveInteraction.withCarrier (a l) (source l)).oscillation n (x, θ) i =
      (HarmonicWaveInteraction.withCarrier (a l) (good l)).oscillation n (x, θ) i +
      (HarmonicFields.field (g l n i) ((a l).frequency n) ((a l).phase n)
        ((a l).angularFrequency n) (x, θ)).re) :
    ∀ i j, j ≠ 0 → UniformWaveClass s P γ (fun l n x ↦ (source l).velocity n i j x +
      (HarmonicWaveInteraction.linearGoodBlock c (a l) (b l) (g l)).velocity n i j x) := by
  intro i j hj
  apply (hgood i j hj).congr
  intro l n x hx
  exact (linearGoodBlock_cancel s.isOpen_domain c (a l) (b l) (source l) (good l) (g l) n
    (hr n) (hz n) (fun k ↦ HarmonicMeanInteraction.tripleField_smooth hB n k)
    (hb l n) (hp l n) (hΦ l n) (hkp l n) (hs l n) (hg l n) hx j hj i
    (fun θ ↦ hcancel l n x hx θ i)).symm

/-- The exact nonlinear update preserves the joint label/band estimate.
All three wave products and the support-local mean interaction are retained. -/
theorem waveStage_residual_uniform {s : StripData D} {P : ι → ℕ → D → ℝ}
    {κ α β H γ : ℝ} {C : ℕ → ι → Set D}
    (c : Context D) (ho : OperatorBounds s c.operators κ) (hκ : κ ≤ 1 / 2)
    (hR : ∀ x ∈ s.domain, 0 < c.operators.radius x)
    (u v : State D) (hmean : v.mean = u.mean) (hm : IncrementBounds s H u.mean)
    (hbase : SmoothTriple s.domain c.base)
    (a b : ι → HarmonicBlock D) {M N : ℕ}
    (ha : UniformVelocity s P α a) (hb : UniformVelocity s P β b)
    (ha0 : ∀ l, HarmonicWaveInteraction.ZeroMode (a l))
    (hb0 : ∀ l, HarmonicWaveInteraction.ZeroMode (b l))
    (hM : ∀ l, (a l).BandLimited M) (hN : ∀ l, (b l).BandLimited N)
    (hΦ : ∀ l n, ContDiffOn ℝ ∞ ((a l).phase n) s.domain)
    (hk : ∀ l n, (a l).frequency n ≠ 0) (hkp : ∀ l n, (a l).angularFrequency n ≠ 0)
    (hda : ∀ l, HarmonicWaveInteraction.ModeSolenoidal s c (a l))
    (hdb : ∀ l,
        HarmonicWaveInteraction.ModeSolenoidal s c
        (HarmonicWaveInteraction.withCarrier (a l) (b l)))
    (hNormal : ∀ i, LocalizedWaveBounds.LocalUnweighted s C 0
      (fun n l x ↦ HarmonicMeanInteraction.slowNormal c ho hR (a l).phase n x i))
    (hFreq : LocalizedWaveBounds.LocalUnweighted s C (-(1 / 2)) (fun n l _ ↦ (a l).frequency n))
    (hAng : LocalizedWaveBounds.LocalUnweighted s C (-(1 / 2))
        (fun n l _ ↦ ((a l).angularFrequency n : ℝ)))
    (hz : ∀ n l x, x ∈ s.domain → x ∉ C n l →
      ∀ i j, j ≠ 0 → (b l).velocity n i j =ᶠ[𝓝 x] fun _ ↦ 0)
    (hP0 : ∀ l n x, x ∈ s.domain → 0 ≤ P l n x)
    (hP1 : ∀ l n x, x ∈ s.domain → P l n x ≤ 1)
    (hpa : ∀ l n, HarmonicResidual.SmoothCoefficients s.domain ((a l).pressure n))
    (hpb : ∀ l n, HarmonicResidual.SmoothCoefficients s.domain ((b l).pressure n))
    (G g A₀ A₁ : ι → HarmonicResidual.BlockCoefficients D)
    (hA : ∀ l n i, HarmonicFields.BandLimited (A₁ l n i - A₀ l n i) 0)
    (hlinear : ∀ i j, j ≠ 0 → UniformWaveClass s P γ (fun l n x ↦
      (HarmonicResidual.residualBlock c u (a l) (G l) (A₀ l)).velocity n i j x +
        (HarmonicWaveInteraction.linearGoodBlock c (a l) (b l) (g l)).velocity n i j x))
    (hγm : γ ≤ β + H - 1 / 2) (hγc : γ ≤ α + β - κ) (hγs : γ ≤ 2 * β - κ) :
    UniformVelocity s P γ (fun l ↦ HarmonicResidual.residualBlock c v
      (HarmonicWaveInteraction.addBlock (a l) (b l)) (G l + g l) (A₁ l)) := by
  have hca l := block_waveBounds_all (a l) (waveBounds_each ha l) (ha0 l) (hP0 l)
  have hcb l := block_waveBounds_all (b l) (waveBounds_each hb l) (hb0 l) (hP0 l)
  intro i j hj
  have hnon := UniformHarmonicInteraction.interactionBlock_uniform c ho hκ hR hm ha hb ha0 hb0 hM hN
    hΦ hk hda hdb hNormal hFreq hAng hz hP0 hP1 hj i
  apply ((hlinear i j hj).add (hnon.mono_exponent (le_min hγm (le_min hγc hγs)))).congr
  intro l n x hx
  have hr : ContDiffOn ℝ ∞ (HarmonicResidual.contextFrame c n).radial s.domain :=
    contDiffOn_const.add ((contDiffOn_const.mul (ho.radialProfile.smooth 0)).smul contDiffOn_const)
  have he := HarmonicWaveInteraction.residualBlock_wave_update_split s.isOpen_domain c u v hmean
    (a l) (b l) (G l) (g l) (A₀ l) (A₁ l) (hA l) n hr (hΦ l n) (hkp l n)
    (fun k ↦ HarmonicMeanInteraction.tripleField_smooth hbase n k)
    (fun k ↦ HarmonicMeanInteraction.tripleField_smooth hm.smooth n k)
    (fun k m ↦ (hca l k m).smooth n) (fun k m ↦ (hcb l k m).smooth n) (hpa l n) (hpb l n) hx j i
  change _ = _ at he
  linear_combination -he

/-- The unchanged oscillation retains a uniform residual estimate after
a mean increment; pressure recomputation and axisymmetric aliases
may change freely. -/
theorem meanStage_residual_uniform {s : StripData D} {P : ι → ℕ → D → ℝ}
    {κ α H γ : ℝ} {C : ℕ → ι → Set D}
    (c : Context D) (ho : OperatorBounds s c.operators κ) (hκ : κ ≤ 1 / 2)
    (hR : ∀ x ∈ s.domain, 0 < c.operators.radius x)
    (u v : State D) (h : Triple D) (he : v.mean = updated u.mean h)
    (hbase : SmoothTriple s.domain c.base) (hm : SmoothTriple s.domain u.mean)
    (hh : IncrementBounds s H h) (b : ι → HarmonicBlock D) (hb : UniformVelocity s P α b)
    (hNormal : ∀ i, LocalizedWaveBounds.LocalUnweighted s C 0
      (fun n l x ↦ HarmonicMeanInteraction.slowNormal c ho hR (b l).phase n x i))
    (hFreq : LocalizedWaveBounds.LocalUnweighted s C (-(1 / 2)) (fun n l _ ↦ (b l).frequency n))
    (hAng : LocalizedWaveBounds.LocalUnweighted s C (-(1 / 2))
        (fun n l _ ↦ ((b l).angularFrequency n : ℝ)))
    (hz : ∀ n l x, x ∈ s.domain → x ∉ C n l →
      ∀ i j, j ≠ 0 → (b l).velocity n i j =ᶠ[𝓝 x] fun _ ↦ 0)
    (G A₀ A₁ : ι → HarmonicResidual.BlockCoefficients D)
    (hA : ∀ l n i, HarmonicFields.BandLimited (A₁ l n i - A₀ l n i) 0)
    (hold : UniformVelocity s P γ (fun l ↦ HarmonicResidual.residualBlock c u (b l) (G l) (A₀ l)))
    (hγ : γ ≤ α + H - 1 / 2) :
    UniformVelocity s P γ (fun l ↦ HarmonicResidual.residualBlock c v (b l) (G l) (A₁ l)) := by
  intro i j hj
  have hdelta := LocalizedMeanInteraction.uniform_realMeanCross_class c ho hκ hR hh hb
    hNormal hFreq hAng hz hj i
  apply ((hold i j hj).add (hdelta.mono_exponent hγ)).congr
  intro l n x hx
  have hm' := (s.isOpen_domain.mem_nhds hx)
  have hd := HarmonicMeanInteraction.residualBlock_axisymmetric_alias_update c u v h he (b l)
    (G l) (A₀ l) (A₁ l) (hA l) n
    (fun
        k ↦ ((HarmonicMeanInteraction.tripleField_smooth hbase n k).contDiffAt
          hm').differentiableAt (by simp))
    (fun k ↦ ((HarmonicMeanInteraction.tripleField_smooth hm n k).contDiffAt hm').differentiableAt
        (by simp))
    (fun
        k ↦ ((HarmonicMeanInteraction.tripleField_smooth hh.smooth n k).contDiffAt
          hm').differentiableAt (by simp))
    hj i
  change _ = _ at hd
  linear_combination -hd

end UniformCycleGains

section ConstructedWaveGains
open Set Filter WeightedClasses MeanIncrementBounds CorrectionState
open HarmonicCalculus ParticularWaveAssembly ParticularWaveBounds
open scoped ContDiff Topology InnerProductSpace
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Cumulative mean bounds give increment bounds with exponent `9/10`. -/
theorem meanIncrement_of_cumulative {s : StripData D} {m : Triple D}
    (h : MeanIncrementBounds.CumulativeBounds s m) : IncrementBounds s (9/10) m :=
  ⟨by convert! h.radial using 1; norm_num, h.angular, h.axial⟩

end ConstructedWaveGains

section ConstructedWaveMeans
open Set Filter WeightedClasses MeanIncrementBounds CorrectionState VariableGaugeMean
    LocalSignedRequest
open scoped ContDiff BigOperators Topology

section CovarianceAssembly
variable {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The assembled covariance increment lies in the tensor class of exponent `α + β`. -/
theorem assembledCovarianceIncrement_mem
    {s : StripData D} {P : ι → ℕ → D → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    {d h : ℝ} {vr vt : Plane}
    {sys : PartitionedCovariance.SlotSystem d h vr vt}
    (labels : ℕ → Finset ι) (label : ℕ → ι → SlotColoring.Label)
    (hinj : ∀ n, Set.InjOn (label n) (labels n : Set ι))
    (hlevel : ∀ n l, l ∈ labels n → 1 ≤ (label n l).1)
    (χ : ℕ → D → LabelSumBounds.WindowPoint) (hχ : ∀ n, ContinuousOn (χ n) s.domain)
    (Y : ℕ → D → Plane)
    (a b : ι → HarmonicBlock D) (N : ℕ)
    (hNa : ∀ l, (a l).BandLimited N) (hNb : ∀ l, (b l).BandLimited N)
    (hcarrier : ∀ l, LabelSumBounds.SameCarrier (a l) (b l))
    (ha : UniformHarmonicInteraction.UniformVelocity s P α a)
    (hb : UniformHarmonicInteraction.UniformVelocity s P β b)
    (ha0 : ∀ l, HarmonicWaveInteraction.ZeroMode (a l))
    (hb0 : ∀ l, HarmonicWaveInteraction.ZeroMode (b l))
    (hP0 : ∀ l n x, x ∈ s.domain → 0 ≤ P l n x)
    (hP1 : ∀ l n x, x ∈ s.domain → P l n x ≤ 1)
    (hkp : ∀ l n, (a l).angularFrequency n ≠ 0)
    (hsu : LabelSumBounds.SupportedOscillations sys label χ Y s.domain (fun l ↦ (a l).oscillation))
    (hsv : LabelSumBounds.SupportedOscillations sys label χ Y s.domain (fun l ↦ (b l).oscillation))
    (u : State D)
    (hrep : u.oscillation = LabelSumBounds.fieldSum labels (fun l ↦ (a l).oscillation)) :
    SignedMeanGain.TensorClass s (α + β)
      (SignedMeanGain.covarianceIncrement u.oscillation
        (LabelSumBounds.fieldSum labels (fun l ↦ (b l).oscillation))) := by
  rw [hrep]
  exact fun i j ↦ LabelSumBounds.harmonic_covariance_increment_sum_mem hαβ labels label hinj hlevel
    χ hχ Y a b N hNa hNb hcarrier
    (LabelSumBounds.uniform_coefficients_of_nonzero a ha ha0 hP0)
    (LabelSumBounds.uniform_coefficients_of_nonzero b hb hb0 hP0) hP0 hP1 hkp hsu hsv i j

end CovarianceAssembly

section WavePressureDebt
variable {coord cL cR : ℝ} (U : SlowRegion coord) (g : GaugeData Plane)
    (ha : 0 < g.radial.inner) (hd : 0 < g.radial.exponent) (hcL : 0 < cL) (hcR : 0 < cR)
    (ε L : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hell : ∀ n, g.length n = qLength coord)
local notation "st" =>
    movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL
local notation "ss" => PhysicalMeanDomain.localSlowStripData U.carrier U.isOpen ε L hε hεone hL
variable (c : Context Point) (u : State Point) (w : Oscillation Point)
    (q : OscillatoryScalar Point) (gaussian : Oscillation Point)
    (hop : LocalRankDefect.LocalOperators U.carrier c.operators)
    (hbase : SmoothTriple (LocalRankDefect.positiveDomain U.carrier) c.base)
    (hm : GaugeDebtIncrement.RegularTriple U g.radial.inner g.radial.outer u.mean)
    (hW : ∀ i j, GaugeDebtIncrement.Regular U g.radial.inner g.radial.outer (u.covariance i j))
    (hX : ∀ i j, GaugeDebtIncrement.Regular U g.radial.inner g.radial.outer
      (SignedMeanGain.covarianceIncrement u.oscillation w i j))
    {κ α : ℝ}
    (ho : OperatorBounds
          (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL)
          c.operators κ)
    (hcX : SignedMeanGain.TensorClass
        (movingStripData U g.radial.inner g.radial.outer cL cR ha hcL hcR ε L hε hεone hL) α
        (SignedMeanGain.covarianceIncrement u.oscillation w))

include hd hell hop hbase hm hW hX ho hcX in
/-- Under a fixed pressure reconstruction, the gauge wave stage changes the mean by an
increment of exponent `β`. -/
theorem gaugeWaveStage_mean_from_covariance
    (hfixed : (reconstructState g c u).pressure = u.pressure)
    (hb : BaseBounds st c.base) (hu : CorrectionState.CumulativeBounds st u)
    (hα : 9 / 10 ≤ α - κ) {β : ℝ} (hβ : β ≤ α - κ)
    (hθ : MeanClass st β (u.thetaResidual c))
    (hz : MeanClass st β (u.axialResidual c))
    (hdebt : ∀ i : Fin 3, UnweightedClass ss β (fun n x ↦ debt c u n x i)) :
    let v := SignedMeanGain.waveStage g c u w q gaussian
    MeanClass st (α-κ) (SignedMeanGain.pressureChange g c u w q gaussian) ∧
    CorrectionState.CumulativeBounds st v ∧
    MeanClass st β (v.thetaResidual c) ∧
    MeanClass st β (v.axialResidual c) ∧
    (∀ i : Fin 3, UnweightedClass ss β (fun n x ↦ debt c v n x i)) := by
  let v := SignedMeanGain.waveStage g c u w q gaussian
  have hmu := GaugeDebtIncrement.waveStage_mean_regular U g c u w q gaussian hm
  have hvW := GaugeDebtIncrement.waveStage_covariance_regular U g c u w q gaussian hW hX
  have hgu := hm.gr ha g.radial.inner_lt_outer hbase hop u.covariance hW
  have hgv := hmu.gr ha g.radial.inner_lt_outer hbase hop v.covariance hvW
  have hgr : MeanClass st (α-κ) (v.gr c - u.gr c) := by
    apply class_congr (SignedMeanGain.radialCovarianceChange_mem ho hcX)
    intro n x hx
    exact GaugeDebtIncrement.waveStage_gr_agree U ha g.radial.inner_lt_outer g c u w q gaussian
      hop hbase hm hW hX n hx.1
  have hp := reconstructState_pressure_change_class U g ha hd hcL hcR ε L hε hεone hL hell
    c v u hgv.smooth hgu.smooth hgv.supported hgu.supported hgr
  rw [hfixed] at hp
  have hWs : ∀ i j, SmoothOn (st).domain (u.covariance i j) :=
    fun i j n ↦ ((hW i j).smooth n).mono (fun _ hx ↦ hx.1)
  have ht : MeanClass st (α-κ) (v.thetaResidual c - u.thetaResidual c) := by
    apply class_congr (SignedMeanGain.thetaCovarianceChange_mem ho hcX)
    exact SignedMeanGain.waveStage_theta_change (st).isOpen_domain g c u w q gaussian
      hb.smooth hu.velocity.smooth hWs (fun i j ↦ (hcX i j).smooth)
  have hz' : MeanClass st (α-κ) (v.axialResidual c - u.axialResidual c) := by
    apply class_congr ((SignedMeanGain.axialCovarianceChange_mem ho hcX).add
      ((ho.dz hp).mono_exponent (by linarith)))
    exact SignedMeanGain.waveStage_axial_change (st).isOpen_domain g c u w q gaussian
      hb.smooth hu.velocity.smooth hWs (fun i j ↦ (hcX i j).smooth) hu.pressure.smooth hp.smooth
  refine ⟨hp, gaugeWaveStage_cumulative g c u w q ⟨0, gaussian, 0⟩ hu hp hα, ?_, ?_, ?_⟩
  · apply class_congr (hθ.add (ht.mono_exponent hβ))
    intro n x _
    change v.thetaResidual c n x =
        u.thetaResidual c n x + (v.thetaResidual c n x - u.thetaResidual c n x)
    ring
  · apply class_congr (hz.add (hz'.mono_exponent hβ))
    intro n x _
    change v.axialResidual c n x =
        u.axialResidual c n x + (v.axialResidual c n x - u.axialResidual c n x)
    ring
  · exact GaugeDebtIncrement.debt_mem_after_change ss c u v le_rfl hβ hdebt
      (GaugeDebtIncrement.waveStage_debt_change_mem U ha g.radial.inner_lt_outer hcL hcR
        ε L hε hεone hL g c u w q gaussian hop hbase hm hW hX ho hcX)

end WavePressureDebt

end ConstructedWaveMeans

section CycleSignedFamily
open Set Filter WeightedClasses MeanIncrementBounds CorrectionState
open scoped ContDiff Topology BigOperators

namespace CycleParameters
variable {ι : Type} (p : CycleParameters ι) (v : CycleCoefficients ι)
    (c : Context CyclePoint) (u : State CyclePoint)

/-- The block of label `l` before the signed stage: the current block plus the
particular block. -/
noncomputable def beforeSignedBlock (l : ι) : HarmonicBlock CyclePoint :=
  HarmonicWaveInteraction.addBlock (v.blocks l) (p.particularBlock v c u l)

/-- The tangent part of the signed block of label `l`. -/
noncomputable def signedTangent (l : ι) : HarmonicBlock CyclePoint :=
  (p.signed l).tangentBlock p.strip (p.signedRequest v c u)

/-- The curl part of the signed block of label `l`. -/
noncomputable def signedCurl (l : ι) : HarmonicBlock CyclePoint :=
  (p.signed l).curlBlock p.strip (p.signedRequest v c u)

/-- The state after the particular stage is represented by the blocks before the signed
stage. -/
theorem beforeSignedBlock_represents {axis : AxisymmetricAlias}
    (hrep : CycleRepresentation v u axis) :
    (p.afterParticular v c u).oscillation =
      LabelSumBounds.fieldSum v.labels (fun l ↦ (p.beforeSignedBlock v c u l).oscillation) := by
  funext n x i
  change u.oscillation n x i + p.particularVelocity v c u n x i = _
  rw [hrep.velocity n x i]
  simp
      only [beforeSignedBlock,
        LabelSumBounds.addBlock_oscillation _ _ (p.particular_carrier v c u _),
    LabelSumBounds.fieldSum, particularVelocity, Pi.add_apply, Finset.sum_add_distrib]

/-- The signed velocity splits into its tangent and curl parts. -/
theorem signedVelocity_split :
    p.signedVelocity v c u =
      LabelSumBounds.fieldSum v.labels (fun l ↦ (p.signedTangent v c u l).oscillation) +
      LabelSumBounds.fieldSum v.labels (fun l ↦ (p.signedCurl v c u l).oscillation) := by
  funext n x i
  simp only [signedVelocity, signedBlock, signedTangent, signedCurl,
    PeriodizedSignedParameters.exactBlock_split, LabelSumBounds.fieldSum,
    Pi.add_apply, Finset.sum_add_distrib]

/-- The signed covariance expansion uses the field after the particular
update as its old field. Its Fourier support lies in `max N residualBand`;
the tangent and curl terms add only modes of bandwidth one. A common
bandwidth therefore suffices without changing any decay exponent. The
carrier equalities are inherited from the original blocks because these
coefficient updates leave frequency and phase unchanged. -/
noncomputable def signedFamily
    (primary : ι → HarmonicBlock CyclePoint) (P : ι → ℕ → CyclePoint → ℝ)
    {σ κ : ℝ} (hσ : 1 / 5 ≤ σ) (N : ℕ)
    (hprimary : ∀ l, (primary l).BandLimited N) (hband : CoefficientBands v)
    (hcp : ∀ l, LabelSumBounds.SameCarrier (v.blocks l) (primary l))
    (hcs : ∀ l, LabelSumBounds.SameCarrier (v.blocks l) (p.signedBlock v c u l))
    (hold : ∀ i j, LabelSumBounds.UniformWaveClass p.strip P (1 / 2)
      (fun l n x ↦ (v.blocks l).velocity n i j x))
    (hdiff : ∀ i j, LabelSumBounds.UniformWaveClass p.strip P (17 / 25)
      (fun l n x ↦ (v.blocks l).velocity n i j x - (primary l).velocity n i j x))
    (hpart : ∀ i j, LabelSumBounds.UniformWaveClass p.strip P (1 / 2 + σ)
      (fun l n x ↦ (p.particularBlock v c u l).velocity n i j x))
    (htangent : ∀ i j, LabelSumBounds.UniformWaveClass p.strip P (1 / 2 + σ - κ)
      (fun l n x ↦ (p.signedTangent v c u l).velocity n i j x))
    (hcurl : ∀ i j, LabelSumBounds.UniformWaveClass p.strip P (1 + σ - 2 * κ)
      (fun l n x ↦ (p.signedCurl v c u l).velocity n i j x))
    (hP0 : ∀ l n x, x ∈ p.strip.domain → 0 ≤ P l n x)
    (hP1 : ∀ l n x, x ∈ p.strip.domain → P l n x ≤ 1)
    (hkp : ∀ l n, (v.blocks l).angularFrequency n ≠ 0) :
    LabelSumBounds.SignedFamily p.strip P (1/2) (17/25) (1/2+σ-κ) (1+σ-2*κ) where
  primary := primary
  old := p.beforeSignedBlock v c u
  tangent := p.signedTangent v c u
  curl := p.signedCurl v c u
  bandwidth := max (max N v.residualBand) 1
  primary_band l :=
      HarmonicBlock.BandLimited.mono (hprimary l) ((le_max_left _ _).trans (le_max_left _ _))
  old_band l := HarmonicBlock.BandLimited.mono
    (show (p.beforeSignedBlock v c u l).BandLimited v.residualBand from by
      have hb := addBlock_band (hband.velocityPressure l) (p.particularBlock_band v c u l)
      simp only [max_self] at hb
      exact hb)
    ((le_max_right _ _).trans (le_max_left _ _))
  tangent_band l :=
      HarmonicBlock.BandLimited.mono ((p.signed l).tangentBlock_band _ _) (le_max_right _ _)
  curl_band l := HarmonicBlock.BandLimited.mono
    (show (p.signedCurl v c u l).BandLimited 1 from by
      have hb := subBlock_band ((p.signed l).exactBlock_band p.strip (p.signedRequest v c u))
        ((p.signed l).tangentBlock_band p.strip (p.signedRequest v c u))
      simp only [max_self] at hb
      exact hb) (le_max_right _ _)
  primary_carrier l := ⟨(hcp l).frequency, (hcp l).phase, (hcp l).angular⟩
  tangent_carrier l := ⟨(hcs l).frequency, (hcs l).phase, (hcs l).angular⟩
  curl_carrier l := ⟨(hcs l).frequency, (hcs l).phase, (hcs l).angular⟩
  old_bounds i j := (hold i j).add ((hpart i j).mono_exponent (by linarith))
  difference_bounds i j := by
    apply ((hdiff i j).add ((hpart i j).mono_exponent (by linarith))).congr
    intro l n x hx
    change (v.blocks l).velocity n i j x - (primary l).velocity n i j x +
      (p.particularBlock v c u l).velocity n i j x =
      (v.blocks l).velocity n i j x + (p.particularBlock v c u l).velocity n i j x -
        (primary l).velocity n i j x
    ring
  tangent_bounds := htangent
  curl_bounds := hcurl
  envelope_nonneg := hP0
  envelope_le_one := hP1
  angular_ne_zero := hkp

end CycleParameters

end CycleSignedFamily

section UniformPeriodizedCoefficients
open Set Filter Function WeightedClasses CorrectionState
open scoped ContDiff Topology
variable {D I ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The joint background family over labels and copies, with zero amplitude and
pressure. -/
noncomputable def jointRawBackground (a : ι → PeriodizedWaveBounds.CopyData D I) :
    LocalizedWaveBounds.WaveFamily D (ι × I) :=
  LocalizedWaveBounds.WaveFamily.ofCoefficients (fun j ↦
    {(a j.1).background with amplitude := 0, pressure := 0})

/-- The joint family of the raw coefficients over labels and copies. -/
noncomputable def jointRawCoefficients (a : ι → PeriodizedWaveBounds.CopyData D I) :
    LocalizedWaveBounds.WaveFamily D (ι × I) :=
  LocalizedWaveBounds.WaveFamily.ofCoefficients (fun j ↦ (a j.1).raw j.2)

/-- Uniform local bounds on the amplitudes and pressures of every label give the input
bounds of the joint raw family. -/
theorem uniform_localInput_of_coefficients
    (a : ι → PeriodizedWaveBounds.CopyData D I) {s : StripData D}
    {C : ι → ℕ → I → Set D} {W : ι → ℕ → D → ℝ} {α κ : ℝ}
    {d : LinearWaveBounds.GraphDirections D}
    (h : LocalizedWaveBounds.InputBounds s (fun n (j : ι × I) ↦ C j.1 n j.2)
      (fun n j x ↦ W j.1 n x) 0 κ d (jointRawBackground a))
    (hW : ∀ l n x, x ∈ s.domain → 0 ≤ W l n x)
    (ha : PeriodizedWaveBounds.UniformLocalJets s (fun l n x ↦ Real.sqrt (s.zeta x) * W l n x)
      α C (fun l ↦ (a l).amplitude))
    (hp : PeriodizedWaveBounds.UniformLocalJets s (fun l n x ↦ Real.sqrt (s.zeta x) * W l n x)
      (α + 1 / 2) C (fun l ↦ (a l).pressure)) :
    LocalizedWaveBounds.InputBounds s (fun n (j : ι × I) ↦ C j.1 n j.2)
      (fun n j x ↦ W j.1 n x) α κ d (jointRawCoefficients a) := by
  have hw l n x hx := mul_nonneg (Real.sqrt_nonneg (s.zeta x)) (hW l n x hx)
  exact ⟨h.loss_nonneg, h.radial_profile, h.radial_scale, h.fast_scale, h.frequency_scale,
    h.radius, h.inverse_radius, h.radial_base, h.frequency_base, h.axial_base,
    h.radial_base_aux, h.frequency_base_aux, h.axial_base_aux, h.normal, h.defect,
    fun j ↦
        (LocalizedWaveBounds.LocalClass.of_uniformLocalJets hw ha).map (ContinuousLinearMap.proj j),
    LocalizedWaveBounds.LocalClass.of_uniformLocalJets hw hp⟩

/-- The native solver estimates enter before summation over copies or
spatial labels. All bounds on the background remain local to `C`. -/
theorem uniform_common_bounds_from_raw
    (a : ι → PeriodizedWaveBounds.CopyData D I) (K : ι → PeriodizedWaveBounds.Cells D I)
    (hs : ∀ l n i, support ((a l).cutoff n i) ⊆ (K l).carrier n i)
    {s : StripData D} {C : ι → ℕ → I → Set D} {W : ι → ℕ → D → ℝ} {α κ : ℝ}
    {d : LinearWaveBounds.GraphDirections D}
    (hW : ∀ l n x, x ∈ s.domain → 0 ≤ W l n x)
    (h : LocalizedWaveBounds.InputBounds s (fun n (j : ι × I) ↦ C j.1 n j.2)
      (fun n j x ↦ W j.1 n x) 0 κ d (jointRawBackground a))
    (ha : PeriodizedWaveBounds.UniformLocalJets s (fun l n x ↦ Real.sqrt (s.zeta x) * W l n x)
      α C (fun l ↦ (a l).amplitude))
    (hp : PeriodizedWaveBounds.UniformLocalJets s (fun l n x ↦ Real.sqrt (s.zeta x) * W l n x)
      (α + 1 / 2) C (fun l ↦ (a l).pressure))
    (hcut : PeriodizedWaveBounds.UniformLocalJets s (fun _ _ _ ↦ 1) 0 C (fun l ↦ (a l).cutoff))
    (hκ : κ ≤ 1 / 2) {lo hi : ℝ} (hlo : 0 < lo)
    (hLower : ∀ l n i x, x ∈ s.domain → x ∈ C l n i → lo ≤ ‖(a l).background.normal s d n x‖)
    (hUpper : ∀ l n i x, x ∈ s.domain → x ∈ C l n i → ‖(a l).background.normal s d n x‖ ≤ hi)
    (hfreq : LocalizedWaveBounds.LocalUnweighted s (fun n (j : ι × I) ↦ C j.1 n j.2) (1 / 2)
      (fun n j _ ↦ 1 / (a j.1).background.frequency n))
    (hcover : ∀ l n i x, x ∈ s.domain → x ∈ (K l).carrier n i → x ∈ C l n i ∨
      (((a l).localized i).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (((a l).localized i).pressure n =ᶠ[𝓝 x] fun _ ↦ 0)) :
    LabelSumBounds.UniformWaveClass s W α (fun l ↦ (a l).common.amplitude) ∧
    LabelSumBounds.UniformWaveClass s W α (fun l ↦ ((a l).commonCorrected s d).amplitude) ∧
    LabelSumBounds.UniformWaveClass s W (α+1/2) (fun l ↦ (a l).common.pressure) ∧
    LabelSumBounds.UniformWaveClass s W (α+1/2-κ) (fun l ↦ (a l).common.curlCorrection s d) ∧
    LabelSumBounds.UniformWaveClass s W (α+1/2-3*κ) (fun l ↦ (a l).globalGood s d) := by
  have hin := uniform_localInput_of_coefficients a h hW ha hp
  have hout := hin.with_cutoff
    (LocalizedWaveBounds.LocalClass.of_uniformLocalJets (fun _ _ _ _ ↦ zero_le_one) hcut)
  exact LocalizedWaveBounds.uniform_common_bounds_of_supported_native a K hs C hW hout
    hκ hlo hLower hUpper hfreq hcover

namespace PeriodizedSignedParameters
variable (p : ι → PeriodizedSignedParameters D I) (s : StripData D)
    (request : ℕ → D × ℝ → Vec2)

/-- Stored coefficients inherit the joint estimates of the
common solves, including the exact-minus-tangent curl. -/
theorem uniform_block_bounds
    {P : ι → ℕ → D → ℝ} {α κ : ℝ}
    (ha : LabelSumBounds.UniformWaveClass (HarmonicWaveInteraction.productStrip s)
      (fun l n x ↦ P l n x.1) α (fun l ↦ ((p l).copyData s request).common.amplitude))
    (he : LabelSumBounds.UniformWaveClass (HarmonicWaveInteraction.productStrip s)
      (fun l n x ↦ P l n x.1) α (fun l ↦
        (((p l).copyData s request).commonCorrected (HarmonicWaveInteraction.productStrip s)
            (p l).directions).amplitude))
    (hp : LabelSumBounds.UniformWaveClass (HarmonicWaveInteraction.productStrip s)
      (fun l n x ↦ P l n x.1) (α + 1 / 2) (fun l ↦ ((p l).copyData s request).common.pressure))
    (hc : LabelSumBounds.UniformWaveClass (HarmonicWaveInteraction.productStrip s)
      (fun l n x ↦ P l n x.1) (α + 1 / 2 - κ) (fun l ↦
        ((p l).copyData s request).common.curlCorrection (HarmonicWaveInteraction.productStrip s)
            (p l).directions))
    (hg : LabelSumBounds.UniformWaveClass (HarmonicWaveInteraction.productStrip s)
      (fun l n x ↦ P l n x.1) (α + 1 / 2 - 3 * κ) (fun l ↦
        ((p l).copyData s request).globalGood (HarmonicWaveInteraction.productStrip s)
            (p l).directions)) :
    (∀ i j,
        LabelSumBounds.UniformWaveClass s P α
        (fun l n x ↦ ((p l).tangentBlock s request).velocity n i j x)) ∧
    (∀ i j,
        LabelSumBounds.UniformWaveClass s P α
        (fun l n x ↦ ((p l).exactBlock s request).velocity n i j x)) ∧
    (∀ j,
        LabelSumBounds.UniformWaveClass s P (α+1/2)
        (fun l n x ↦ ((p l).exactBlock s request).pressure n j x)) ∧
    (∀ i j,
        LabelSumBounds.UniformWaveClass s P (α+1/2-κ)
        (fun l n x ↦ ((p l).curlBlock s request).velocity n i j x)) ∧
    (∀ i j,
        LabelSumBounds.UniformWaveClass s P (α+1/2-3*κ)
        (fun l n x ↦ ((p l).goodBlock s request).velocity n i j x)) := by
  have ht := UniformBlockBounds.blockOfCoefficients_product_uniform
    (fun l ↦ ((p l).copyData s request).common) (fun l ↦ (p l).angularFrequency) ha hp
  have hx := UniformBlockBounds.blockOfCoefficients_product_uniform
    (fun l ↦ ((p l).copyData s request).commonCorrected (HarmonicWaveInteraction.productStrip s)
        (p l).directions)
    (fun l ↦ (p l).angularFrequency) he hp
  have hd := UniformBlockBounds.commonCorrected_product_difference_uniform
    (fun l ↦ (p l).copyData s request) (fun l ↦ (p l).directions)
        (fun l ↦ (p l).angularFrequency) hc
  have hgs := UniformBlockBounds.uniform_slice (s := s)
    (w := fun l n x ↦ Real.sqrt (s.zeta x) * P l n x) hg
  have hgb := UniformBlockBounds.coefficientBlock_uniform
    (fun l ↦ (p l).base.frequency) (fun l n x ↦ (p l).base.phase n (x, 0))
        (fun l ↦ (p l).angularFrequency)
    hgs (LabelSumBounds.UniformClass.zero (E := ℂ) (α := (0:ℝ)) hgs.weight_nonneg)
  exact ⟨ht.1, hx.1, hx.2, hd, hgb.1⟩

end PeriodizedSignedParameters

end UniformPeriodizedCoefficients

end NavierStokes.CorrectionStep
