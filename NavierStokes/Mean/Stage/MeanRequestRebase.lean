/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Physical.Signed
import NavierStokes.Mean.Stage.StateRegularity

/-!
# A common-torus signed request with native wave geometry

The torus-averaged signed request is independent of the free fast coordinate and angle at
which it is evaluated, in the same way as Lemma 6.2 makes normalized Haar averages independent
of the torus on which they are computed. The common state can therefore stay on its original
torus while the primary wave uses native fast coordinates. Freezing the band index at `m` preserves
every derivative and average, and the identity band views retain the supplied primary.

## Main definitions

* `freezeContext`, `freezeState`: the context and the state frozen at band index `m`.
* `identityViews`: band views whose coordinate changes are all the identity.
* `stateData`: the frozen common objects as state data.

## Main results

* `stateData_referenceRequest_fast`: the reference request of the state data is the signed
  request at the native fast coordinate.
-/

open NavierStokes.LocalSignedRequest (Point)
open NavierStokes.PhysicalResidualBridge (Cylinder)

noncomputable section

namespace NavierStokes.TorusMeanRequestRebase

open Set Function WeightedClasses CorrectionState
open scoped Topology ContDiff

section Freeze

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The strip whose `ε` and slow scale are frozen at band index `m`. -/
noncomputable def freezeStrip (s : StripData D) (m : ℕ) : StripData D :=
  { s with
    epsilon := fun _ ↦ s.epsilon m
    epsilon_pos := fun _ ↦ s.epsilon_pos m
    epsilon_le_one := fun _ ↦ s.epsilon_le_one m
    slow := fun _ ↦ s.slow m
    one_le_slow := fun _ ↦ s.one_le_slow m }

/-- The triple frozen at band index `m`. -/
noncomputable def freezeTriple (v : MeanIncrementBounds.Triple D) (m : ℕ) :
    MeanIncrementBounds.Triple D :=
  ⟨fun _ ↦ v.radial m, fun _ ↦ v.angular m, fun _ ↦ v.axial m⟩

/-- The context frozen at band index `m`. -/
noncomputable def freezeContext (c : Context D) (m : ℕ) : Context D where
  operators := { c.operators with
    epsilon := fun _ ↦ c.operators.epsilon m
    radialFrequency := fun _ ↦ c.operators.radialFrequency m
    fastCoefficient := fun _ ↦ c.operators.fastCoefficient m }
  base := freezeTriple c.base m
  virtualTheta := fun _ ↦ c.virtualTheta m
  virtualAxial := fun _ ↦ c.virtualAxial m

/-- The correction state frozen at band index `m`. -/
noncomputable def freezeState (u : State D) (m : ℕ) : State D where
  mean := freezeTriple u.mean m
  pressure := fun _ ↦ u.pressure m
  oscillation := fun _ ↦ u.oscillation m
  oscillatoryPressure := fun _ ↦ u.oscillatoryPressure m
  errors := ⟨fun _ ↦ u.errors.base m, fun _ ↦ u.errors.gaussian m,
    fun _ ↦ u.errors.aliasError m⟩

/-- The wave coefficients frozen at band index `m`. -/
noncomputable def freezeWave (a : LinearWaveBounds.WaveCoefficients D) (m : ℕ) :
    LinearWaveBounds.WaveCoefficients D where
  radius := fun _ ↦ a.radius m
  radialBase := fun _ ↦ a.radialBase m
  frequencyBase := fun _ ↦ a.frequencyBase m
  axialBase := fun _ ↦ a.axialBase m
  phase := fun _ ↦ a.phase m
  amplitude := fun _ ↦ a.amplitude m
  pressure := fun _ ↦ a.pressure m
  frequency := fun _ ↦ a.frequency m

/-- The graph directions with scales frozen at band index `m`. -/
noncomputable def freezeDirections (d : LinearWaveBounds.GraphDirections D) (m : ℕ) :
    LinearWaveBounds.GraphDirections D :=
  { d with radialScale := fun _ ↦ d.radialScale m, fastScale := fun _ ↦ d.fastScale m }

/-- The frozen state has the angular residual of band `m` at every index. -/
@[simp] theorem freezeState_theta (c : Context D) (u : State D) (m n : ℕ) :
    (freezeState u m).thetaResidual (freezeContext c m) n = u.thetaResidual c m := rfl

/-- The frozen state has the axial residual of band `m` at every index. -/
@[simp] theorem freezeState_axial (c : Context D) (u : State D) (m n : ℕ) :
    (freezeState u m).axialResidual (freezeContext c m) n = u.axialResidual c m := rfl

/-- The frozen context has the frame of band `m` at every index. -/
@[simp] theorem freezeContext_frame (c : Context D) (m n : ℕ) :
    HarmonicResidual.contextFrame (freezeContext c m) n = HarmonicResidual.contextFrame c m := rfl

end Freeze

/-! ## The evaluation point carries no torus or angle dependence -/

/-! ## Identity band views of the native primary -/

/-- The slow change between equal scales is the identity. -/
private theorem slowChange_self (h : ℝ) {Q : ℝ} (hQ : 0 < Q) (z : Plane) :
    PhysicalSignedWave.slowChange h Q Q z = z := by
  simp [PhysicalSignedWave.slowChange, PhysicalParticularWave.ratioPower_self hQ]

/-- The request chart between equal scales is the identity. -/
private theorem requestChart_self (h : ℝ) {Q : ℝ} (hQ : 0 < Q) :
    PhysicalSignedWave.requestChart h hQ hQ 0 = ContinuousLinearEquiv.refl ℝ Point := by
  ext x <;>
  simp [PhysicalSignedWave.requestChart_apply, PhysicalParticularWave.ratioPower_self hQ,
    slowChange_self h hQ, TemporalMeanUpdate.coverMap]

variable {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow}

/-- The dummy band index repeats one physical scale and one native cover.
Every coordinate change is the identity; the supplied primary is retained. -/
noncomputable def identityViews (B : PhysicalSignedWave.PrimaryData U) (m : ℕ)
    (h Q : ℝ) (cover : ℕ) (hQ : 0 < Q) (hfrequency : B.base.frequency m ≠ 0) : B.Views m where
  exponent := h
  referenceScale := Q
  referenceScale_pos := hQ
  referenceCover := cover
  scale _ := Q
  scale_pos _ := hQ
  cover _ := cover
  cover_le _ := le_rfl
  frequency _ := B.base.frequency m
  frequency_ne _ := hfrequency
  strip := B.strip
  directions := B.directions
  background := B.base

/-! ## The common state supplies the request of these native views -/

section IdentityStateData

variable (B : PhysicalSignedWave.PrimaryData U) (m : ℕ)
  (h Q : ℝ) (cover : ℕ) (hQ : 0 < Q) (hfrequency : B.base.frequency m ≠ 0)
  (hh : 0 < h) (hh1 : h < 1 / 2)
  (R : LocalSignedRequest.SlowRegion (2 * h)) (P : SignedStressPrimitive.Patch)
  (c : Context Point) (u : State Point)
  (H : MeanStateRegularity.PrimitiveData R P.a P.b c u)
  (hp : GaugeMomentBalances.MovingField R P.a P.b u.pressure)
  (hslow : ∀ x ∈ B.strip.domain, (x.1.2.1.2, x.1.2.1.1) ∈ R.carrier)

/-- Both stored states and both contexts are the same frozen common objects.
Only their dummy band index is changed. The native primary is left intact.
Residual regularity and periodicity are derived from the primitive data. -/
noncomputable def stateData : (identityViews B m h Q cover hQ hfrequency).StateData where
  patch := P
  context := freezeContext c m
  referenceContext := freezeContext c m
  current := freezeState u m
  referenceState := freezeState u m
  exponent_pos := hh
  exponent_lt_half := hh1
  domain _ := PhysicalMeanDomain.slowDomain R.carrier
  domain_open _ := PhysicalMeanDomain.slowDomain_open R.isOpen
  state_coherent n := by
    change PhysicalResidualNaturality.StateOn (PhysicalMeanDomain.slowDomain R.carrier)
      (PhysicalSignedWave.requestChart h hQ hQ (cover - cover))
      (PhysicalParticularWave.velocityWeight h Q Q)
      (freezeState u m) (freezeState u m) n m
    simp only [Nat.sub_self, requestChart_self, PhysicalParticularWave.velocityWeight,
      PhysicalParticularWave.ratioPower_self hQ]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp [PhysicalResidualNaturality.ScalarOn, freezeState, freezeTriple]
  context_coherent n := by
    change PhysicalResidualNaturality.ContextOn (PhysicalMeanDomain.slowDomain R.carrier)
      (PhysicalSignedWave.requestChart h hQ hQ (cover - cover))
      (PhysicalParticularWave.velocityWeight h Q Q) (PhysicalParticularWave.ratioPower Q Q (1 / 2))
      (freezeContext c m) (freezeContext c m) n m
    simp only [Nat.sub_self, requestChart_self, PhysicalParticularWave.velocityWeight,
      PhysicalParticularWave.ratioPower_self hQ]
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [freezeContext_frame]
    all_goals simp [PhysicalResidualNaturality.ScalarOn, freezeContext, freezeTriple]
  time_pos x hx := R.time_pos _ (hslow x hx)
  fibers _ x hx _ _ := hslow x hx
  referenceSlow _ := R.carrier
  referenceSlow_open _ := R.isOpen
  referenceSlow_mem _ x hx := by
    change PhysicalSignedWave.slowChange h Q Q (x.1.2.1.2, x.1.2.1.1) ∈ R.carrier
    rw [slowChange_self h hQ]
    exact hslow x hx
  -- `rw` with the lemmas: the kernel then does not compare the frozen fields as functions.
  reference_theta_smooth _ := by
    rw [freezeState_theta]
    exact (H.theta P.a_pos P.a_lt_b).smooth m
  reference_axial_smooth _ := by
    rw [freezeState_axial]
    exact (H.axial P.a_pos P.a_lt_b hp).smooth m
  reference_theta_periodic _ := by
    rw [freezeState_theta]
    exact (H.theta P.a_pos P.a_lt_b).periodic m
  reference_axial_periodic _ := by
    rw [freezeState_axial]
    exact (H.axial P.a_pos P.a_lt_b hp).periodic m

/-- The reference request of the state data is the full signed request at the native fast
coordinate. -/
theorem stateData_referenceRequest_fast (s : StripData Point)
    (hepsilon : B.strip.epsilon m = s.epsilon m) (mapFast : Plane → Plane) (x : Cylinder) :
    (stateData B m h Q cover hQ hfrequency hh hh1 R P c u H hp hslow).referenceRequest m x =
      LocalSignedRequest.fullRequest s P (2 * h) c u m
        (PhysicalResidualTZ.swapCylinder ((x.1.1, (x.1.2.1, mapFast x.1.2.2)), x.2)) := by
  change (B.strip.epsilon m)⁻¹ • LocalSignedRequest.requestedStress P (2 * h)
    (freezeContext c m) (freezeState u m) m _ = (s.epsilon m)⁻¹ • _
  rw [hepsilon]
  -- `rw` with the lemmas: the kernel then does not compare the frozen fields as functions.
  simp only [LocalSignedRequest.requestedStress]
  rw [freezeState_theta, freezeState_axial]
  rfl

end IdentityStateData

end NavierStokes.TorusMeanRequestRebase
