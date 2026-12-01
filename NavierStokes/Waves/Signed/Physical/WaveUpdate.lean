/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Mean.Moments.StressPrimitive
import NavierStokes.Waves.Particular.Wave.Bounds
import NavierStokes.Torus.Harmonics.Interaction.ErrorHarmonics

/-!
# Constructed signed wave increments

The signed coefficient is the inverse of the same integrated primary matrix, divided by twice
the same positive primary amplitude. Its sign is unrestricted. The homogeneous pressure, exact
curl, signed square, and slot-cutoff error are retained as fields. In the paper this is the
amplitude increment `δa = dΣ / (2 a)` with `dΣ = H⁻¹(Σ / ε)` of (7.31), applied to the stress
request given by the compact primitive of Lemma 8.2. The velocity is the curl of the potential
(7.38), the pressure is (7.13) and the retained error is the slot-cutoff residual (7.40). The
last sections read the signed and error blocks at the zero angle for the correction state.

## Main definitions

* `signedScalar`, `signedVector`: the signed scalar and vector amplitudes.
* `coefficients`: the signed wave coefficients.
* `phaseMatrix`: the integrated primary covariance matrix.
* `coefficientBlock`, `blockOfCoefficients`: the first-harmonic block of the coefficients.
* `AngularInputs`: angular invariance of the primitive inputs.

## Main results

* `signedScalar_frozen`: the signed amplitude is frozen along the fast orbit.
* `blockOfCoefficients_represents`: the zero-angle block represents the cylindrical field.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.6, Step 2: the increments (7.31) for the compactly supported
  stress, with the curl of (7.38), the pressure (7.13) and the cutoff residual (7.40).
-/

noncomputable section

namespace NavierStokes.SignedWaveUpdate

open Set Function Filter MeasureTheory Matrix
open WeightedClasses HarmonicCalculus
open scoped ContDiff Topology BigOperators ComplexConjugate InnerProductSpace

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## The requested stress is the negative primitive of the state -/

/-! ## Inverse jets and the signed quotient -/

/-- The signed scalar amplitude `√ε · δa · mask`. -/
noncomputable def signedScalar (s : StripData D) (H : ℕ → D → Mat2)
    (T R : ℕ → D → Vec2) (mask : ℕ → D → ℝ) (j : Fin 2) : ℕ → D → ℝ :=
  fun n x ↦ Real.sqrt (s.epsilon n) * SignedCovariance.increment (H n x) (T n x) (R n x) j *
      mask n x

/-- The signed scalar amplitude times the homogeneous fundamental. -/
noncomputable def signedVector (s : StripData D) (H : ℕ → D → Mat2)
    (T R : ℕ → D → Vec2) (mask : ℕ → D → ℝ) (v : ℕ → D → ℝ^3) (j : Fin 2) :
    ℕ → D → ℝ^3 := fun n x ↦ signedScalar s H T R mask j n x • v n x

/-! ## The same homogeneous fundamental and its constructed pressure -/

/-- Wave coefficients with a given real amplitude and its projected pressure
(7.13), keeping the background geometry of `a`. -/
noncomputable def homogeneousCoefficients (a : LinearWaveBounds.WaveCoefficients D)
    (s : StripData D) (d : LinearWaveBounds.GraphDirections D)
    (v Ndot : ℕ → D → ℝ^3) (A : ℕ → D → ℝ^3 →L[ℝ] ℝ^3) :
    LinearWaveBounds.WaveCoefficients D :=
  { a with
    amplitude := fun n x ↦ CurlClassBounds.complexify (v n x)
    pressure := fun n ↦ ParticularWaveBounds.projectedPressure (a.frequency n)
      (a.normal s d n) (Ndot n) (v n) (fun x ↦ A n x (v n x)) (fun _ ↦ 0) }

/-- The signed wave coefficients: the homogeneous coefficients of the signed
vector amplitude. -/
noncomputable def coefficients (a : LinearWaveBounds.WaveCoefficients D)
    (s : StripData D) (d : LinearWaveBounds.GraphDirections D)
    (H : ℕ → D → Mat2) (T R : ℕ → D → Vec2) (mask : ℕ → D → ℝ)
    (v Ndot : ℕ → D → ℝ^3) (A : ℕ → D → ℝ^3 →L[ℝ] ℝ^3) (j : Fin 2) :
    LinearWaveBounds.WaveCoefficients D :=
  homogeneousCoefficients a s d (signedVector s H T R mask v j) Ndot A

/-- Equality along a straight fast orbit, imposed on the primitive
slow data, not on the signed solve or its derivatives. -/
def FrozenAlong (v : D) (f : ℕ → D → E) : Prop :=
  ∀ n x (t : ℝ), f n (x + t • v) = f n x

/-- A family frozen along `v` has zero derivative in the direction `v`. -/
theorem FrozenAlong.derivative {v : D} {f : ℕ → D → E}
    (hf : FrozenAlong v f) (n : ℕ) {x : D} :
    fderiv ℝ (f n) x v = 0 := by
  by_cases hd : DifferentiableAt ℝ (f n) x
  swap
  · rw [fderiv_zero_of_not_differentiableAt hd, _root_.zero_apply]
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hh : HasDerivAt (fun t : ℝ ↦ f n (x + t • v)) (fderiv ℝ (f n) x v) 0 := by
    apply HasFDerivAt.comp_hasDerivAt 0 _ hl
    simpa only [zero_smul, add_zero] using hd.hasFDerivAt
  have he : (fun t : ℝ ↦ f n (x + t • v)) = fun _ ↦ f n x := funext (hf n x)
  rw [he] at hh
  exact hh.unique (hasDerivAt_const (0 : ℝ) (f n x))

/-- The signed scalar amplitude is frozen along any direction along which all of
its inputs are frozen. -/
theorem signedScalar_frozen {s : StripData D} {H : ℕ → D → Mat2} {T R : ℕ → D → Vec2}
    {mask : ℕ → D → ℝ} {v : D}
    (hH : FrozenAlong v H) (hT : FrozenAlong v T) (hR : FrozenAlong v R)
    (hm : FrozenAlong v mask) (j : Fin 2) :
    FrozenAlong v (signedScalar s H T R mask j) := by
  intro n x t
  simp only [signedScalar, hH n x t, hT n x t, hR n x t, hm n x t]

/-- The Leibniz rule for the directional derivative of a scalar multiple. -/
theorem along_smul (V : D → D) {f : D → ℝ} {g : D → E} {x : D}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    along V (fun y ↦ f y • g y) x = along V f x • g x + f x • along V g x := by
  simp only [along, fderiv_fun_smul hf hg, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, _root_.smul_apply]
  exact add_comm _ _

/-- The projected right side is linear in the velocity and its action. -/
theorem projectedRhs_smul (N Ndot v Av : ℝ^3) (δ c : ℝ) :
    TangentProjection.projectedRhs N Ndot (c • v) (c • Av) 0 δ =
      c • TangentProjection.projectedRhs N Ndot v Av 0 δ := by
  ext i
  simp [TangentProjection.projectedRhs, TangentProjection.tangentProj,
    inner_smul_right, PiLp.smul_apply]
  ring

/-- The shear term is linear in a pointwise scalar factor. -/
theorem shear_smul (R F G : D → ℝ) (Vr : D → D) (v : D → ComplexVector)
    (c : D → ℝ) (x : D) :
    LinearWaveResidual.shear R F G Vr (fun y ↦ c y • v y) x =
      c x • LinearWaveResidual.shear R F G Vr v x := by
  ext i
  fin_cases i <;> simp [LinearWaveResidual.shear, Complex.real_smul] <;> ring

/-! ## Instantiation with the constructed primary phase and pulse -/

/-- The integrated primary covariance matrix of the two constructed phases, read
in the chart `χ`. -/
noncomputable def phaseMatrix {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow}
    (F : Fin 2 → PrimaryPulseBounds.PhaseConstruction U) (pref : Fin 2 → ℕ → ℝ)
    (χ : ℕ → D → PhaseCalculus.Slow × ℝ) : ℕ → D → Mat2 :=
  PrimaryPulseBounds.chartCovariance pref (fun j ↦ (F j).frame)
    (fun j ↦ (F j).lam) (fun j ↦ (F j).u) (fun j ↦ (F j).L) χ

/-- The normalized primary pulse of phase `j`, read in the chart `χ`. -/
noncomputable def phaseFundamental {U : PhaseJetBounds.Domain ℕ PhaseCalculus.Slow}
    (F : Fin 2 → PrimaryPulseBounds.PhaseConstruction U)
    (χ : ℕ → D → PhaseCalculus.Slow × ℝ) (j : Fin 2) : ℕ → D → ℝ^3 :=
  fun n x ↦ PrimaryPulseBounds.normalizedPulse ((F j).frame n)
    ((F j).lam n) ((F j).u n) ((F j).L n) (χ n x)

/-! ## Harmonic blocks, with the same carrier metadata -/

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The conjugate pair of first harmonics, evaluated at harmonic `j`. -/
theorem conjugatePair_apply (a : D → ℂ) (j : ℤ) (x : D) :
    ErrorHarmonics.conjugatePair 1 a j x =
      (if j = 1 then a x / 2 else 0) + conj (if -j = 1 then a x / 2 else 0) := by
  classical
  change Finsupp.single (1 : ℤ) (fun x ↦ a x / 2) j x +
    conj (Finsupp.single (1 : ℤ) (fun x ↦ a x / 2) (-j) x) = _
  by_cases hj : j = 1 <;> by_cases hjn : -j = 1 <;>
    simp [hj, hjn, eq_comm]

/-- The harmonic block with first-harmonic velocity `v` and pressure `p` at the
given frequency and phase. -/
noncomputable def coefficientBlock (frequency : ℕ → ℝ) (phase : ℕ → D → ℝ)
    (angularFrequency : ℕ → ℤ) (v : ℕ → D → ComplexVector) (p : ℕ → D → ℂ) :
    CorrectionState.HarmonicBlock D where
  velocity n i := ErrorHarmonics.conjugatePair 1 (fun x ↦ v n x i)
  pressure n := ErrorHarmonics.conjugatePair 1 (p n)
  frequency := frequency
  phase := phase
  angularFrequency := angularFrequency

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- A coefficient block is band limited to the first harmonic. -/
theorem coefficientBlock_band (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ)
    (v : ℕ → D → ComplexVector) (p : ℕ → D → ℂ) :
    (coefficientBlock k Φ kp v p).BandLimited 1 :=
  ⟨fun n i ↦ ErrorHarmonics.band_conjugatePair 1 (fun x ↦ v n x i),
    fun n ↦ ErrorHarmonics.band_conjugatePair 1 (p n)⟩

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The velocity and pressure of a coefficient block are conjugate symmetric. -/
theorem coefficientBlock_symmetric (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ)
    (v : ℕ → D → ComplexVector) (p : ℕ → D → ℂ) :
    (∀ n i, HarmonicFields.ConjugateSymmetric ((coefficientBlock k Φ kp v p).velocity n i)) ∧
    ∀ n, HarmonicFields.ConjugateSymmetric ((coefficientBlock k Φ kp v p).pressure n) :=
  ⟨fun n i ↦ ErrorHarmonics.conjugatePair_symmetric 1 (fun x ↦ v n x i),
    fun n ↦ ErrorHarmonics.conjugatePair_symmetric 1 (p n)⟩

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- A coefficient block has zero zeroth harmonic. -/
theorem coefficientBlock_zero_coefficient (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ)
    (v : ℕ → D → ComplexVector) (p : ℕ → D → ℂ) :
    (∀ n i, (coefficientBlock k Φ kp v p).velocity n i 0 = 0) ∧
    ∀ n, (coefficientBlock k Φ kp v p).pressure n 0 = 0 := by
  constructor
  · intro n i
    ext x
    simp only [coefficientBlock, conjugatePair_apply]
    norm_num
  · intro n
    ext x
    simp only [coefficientBlock, conjugatePair_apply]
    norm_num

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The oscillating velocity of a coefficient block is the real part of the
first-harmonic field. -/
theorem coefficientBlock_velocity (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ)
    (v : ℕ → D → ComplexVector) (p : ℕ → D → ℂ) (n : ℕ) (x : D × ℝ) (i : Fin 3) :
    (coefficientBlock k Φ kp v p).oscillation n x i =
      (v n x.1 i * HarmonicFields.character 1 (k n * Φ n x.1 + (kp n : ℝ) * x.2)).re :=
  ErrorHarmonics.pairedBlock_evaluation 1 k Φ kp v n x i

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The oscillating pressure of a coefficient block is the real part of the
first-harmonic pressure. -/
theorem coefficientBlock_pressure (k : ℕ → ℝ) (Φ : ℕ → D → ℝ) (kp : ℕ → ℤ)
    (v : ℕ → D → ComplexVector) (p : ℕ → D → ℂ) (n : ℕ) (x : D × ℝ) :
    (coefficientBlock k Φ kp v p).oscillatoryPressure n x =
      (p n x.1 * HarmonicFields.character 1 (k n * Φ n x.1 + (kp n : ℝ) * x.2)).re := by
  have h := congrArg Complex.re (ErrorHarmonics.field_conjugatePair 1 (p n) (k n) (Φ n) (kp n) x)
  simp only [Complex.ofReal_re] at h
  exact h

/-- The conjugate pair keeps the class of its coefficient. -/
theorem conjugatePair_class {s : StripData D} {w : ℕ → D → ℝ} {α : ℝ}
    {a : ℕ → D → ℂ} (ha : MemClass s w α a) (j : ℤ) :
    MemClass s w α (fun n x ↦ ErrorHarmonics.conjugatePair 1 (a n) j x) := by
  have hp := ha.map (ContinuousLinearMap.mul ℝ ℂ (1 / 2))
  have hn := hp.map (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  by_cases hj : j = 1
  · subst j
    simpa [conjugatePair_apply, div_eq_mul_inv,
      mul_comm] using hp
  by_cases hjn : -j = 1
  · simpa [conjugatePair_apply, hj, hjn, div_eq_mul_inv, mul_comm] using hn
  · simpa [conjugatePair_apply, hj, hjn] using
      (MemClass.zero (E := ℂ) (α := α) ha.weight_nonneg)

/-- The full cylindrical construction is evaluated at angle zero to obtain
the coefficient algebra. Its physical angle is reintroduced by the unchanged
integer carrier, as proved in `blockOfCoefficients_represents`. -/
noncomputable def blockOfCoefficients (a : LinearWaveBounds.WaveCoefficients (D × ℝ))
    (kp : ℕ → ℤ) : CorrectionState.HarmonicBlock D :=
  coefficientBlock a.frequency (fun n x ↦ a.phase n (x, 0)) kp
    (fun n x ↦ a.amplitude n (x, 0)) (fun n x ↦ a.pressure n (x, 0))

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- For angle-independent coefficients with affine angular phase, the block
velocity and pressure are the real parts of the wave modes. -/
theorem blockOfCoefficients_represents
    (a : LinearWaveBounds.WaveCoefficients (D × ℝ)) (kp : ℕ → ℤ)
    (ha : ErrorHarmonics.AngleIndependent a.amplitude)
    (hp : ErrorHarmonics.AngleIndependent a.pressure)
    (hphase : ∀ n x θ, a.frequency n * a.phase n (x, θ) =
      a.frequency n * a.phase n (x, 0) + (kp n : ℝ) * θ) :
    (blockOfCoefficients a kp).oscillation =
      (fun n x i ↦ (vectorMode (a.frequency n) (a.phase n) (a.amplitude n) x i).re) ∧
    (blockOfCoefficients a kp).oscillatoryPressure =
      (fun n x ↦ (mode (a.frequency n) (a.phase n) (a.pressure n) x).re) := by
  constructor
  · funext n x i
    rw [blockOfCoefficients, coefficientBlock_velocity]
    have hc := HarmonicFields.character_eq_carrier 1 (a.frequency n) (a.phase n) x
    simp only [Int.cast_one, mul_one] at hc
    rw [← hphase, hc]
    simp only [vectorMode, mode, ha n x.1 x.2]
  · funext n x
    rw [blockOfCoefficients, coefficientBlock_pressure]
    have hc := HarmonicFields.character_eq_carrier 1 (a.frequency n) (a.phase n) x
    simp only [Int.cast_one, mul_one] at hc
    rw [← hphase, hc]
    simp only [mode, hp n x.1 x.2]

/-! ## The bar operation preserves the flat mean class -/

/-- The stress primitive of the lifted torus average is the bar primitive. -/
theorem sigma_liftedTorusAverage (p : SignedStressPrimitive.Patch) (e : ℕ)
    (f : PressureStream.Lift E → ℝ) (x : PressureStream.Lift E) :
    SignedStressPrimitive.sigma p e (MeanMomentBounds.liftedTorusAverage f) x =
      SignedStressPrimitive.barSigma p e f (x.1, x.2.1) := by rfl

/-! ## Angular independence is proved before taking a zero-angle section -/

/-- Angular invariance of every primitive input: background, phase, primary
matrix and targets, mask, fundamental, normal motion, action and cutoff. -/
structure AngularInputs (s : StripData D) (d : LinearWaveBounds.GraphDirections D)
    (a : LinearWaveBounds.WaveCoefficients D) (H : ℕ → D → Mat2) (T R : ℕ → D → Vec2)
    (mask : ℕ → D → ℝ) (v Ndot : ℕ → D → ℝ^3) (A : ℕ → D → ℝ^3 →L[ℝ] ℝ^3)
    (ψ : ℕ → D → ℝ) (m : ℕ → ℝ) : Prop where
  /-- The copy radius is frozen along the angular direction. -/
  radius : FrozenAlong d.angular a.radius
  /-- The radial base coefficient is frozen along the angular direction. -/
  radial_base : FrozenAlong d.angular a.radialBase
  /-- The frequency base coefficient is frozen along the angular direction. -/
  frequency_base : FrozenAlong d.angular a.frequencyBase
  /-- The axial base coefficient is frozen along the angular direction. -/
  axial_base : FrozenAlong d.angular a.axialBase
  /-- The radial profile is invariant under angular translation. -/
  radial_profile : CopyAngularInvariance.Invariant d.angular d.radialProfile
  /-- Each carrier phase is affine along the angular direction with slope `m n`. -/
  phase : ∀ n, CopyAngularInvariance.AffinePhase d.angular (m n) (a.phase n)
  /-- Each carrier phase is smooth on the strip domain. -/
  phase_smooth : ∀ n, ContDiffOn ℝ ∞ (a.phase n) s.domain
  /-- The covariance matrix is frozen along the angular direction. -/
  matrix : FrozenAlong d.angular H
  /-- The primary target is frozen along the angular direction. -/
  primary_target : FrozenAlong d.angular T
  /-- The signed target is frozen along the angular direction. -/
  signed_target : FrozenAlong d.angular R
  /-- The copy mask is frozen along the angular direction. -/
  mask : FrozenAlong d.angular mask
  /-- The fundamental matrix is frozen along the angular direction. -/
  fundamental : FrozenAlong d.angular v
  /-- The normal-motion term is frozen along the angular direction. -/
  normal_motion : FrozenAlong d.angular Ndot
  /-- The action matrix is frozen along the angular direction. -/
  action : FrozenAlong d.angular A
  /-- The pulse cutoff is frozen along the angular direction. -/
  cutoff : FrozenAlong d.angular ψ

namespace AngularInputs

variable {s : StripData D} {d : LinearWaveBounds.GraphDirections D}
  {a : LinearWaveBounds.WaveCoefficients D} {H : ℕ → D → Mat2} {T R : ℕ → D → Vec2}
  {mask : ℕ → D → ℝ} {v Ndot : ℕ → D → ℝ^3} {A : ℕ → D → ℝ^3 →L[ℝ] ℝ^3}
  {ψ : ℕ → D → ℝ} {m : ℕ → ℝ}

/-- The radial field is angularly invariant. -/
theorem radialField (h : AngularInputs s d a H T R mask v Ndot A ψ m) (n : ℕ) :
    CopyAngularInvariance.Invariant d.angular (d.radialField n) := by
  intro x t
  simp only [LinearWaveBounds.GraphDirections.radialField, h.radial_profile x t]

/-- The normal is angularly invariant. -/
theorem normal (h : AngularInputs s d a H T R mask v Ndot A ψ m) (n : ℕ) :
    CopyAngularInvariance.Invariant d.angular (a.normal s d n) :=
  CopyAngularInvariance.phaseNormal_invariant (h.radius n) (h.radialField n)
    (CopyAngularInvariance.Invariant.const _) (CopyAngularInvariance.Invariant.const _) (h.phase n)

/-- The signed amplitude is angularly invariant. -/
theorem amplitude (h : AngularInputs s d a H T R mask v Ndot A ψ m) (j : Fin 2) (n : ℕ) :
    CopyAngularInvariance.Invariant d.angular
      ((coefficients a s d H T R mask v Ndot A j).amplitude n) := by
  intro x t
  simp only [coefficients, homogeneousCoefficients, signedVector, signedScalar,
    h.matrix n x t, h.primary_target n x t, h.signed_target n x t,
    h.mask n x t, h.fundamental n x t]

/-- The signed pressure is angularly invariant. -/
theorem pressure (h : AngularInputs s d a H T R mask v Ndot A ψ m) (j : Fin 2) (n : ℕ) :
    CopyAngularInvariance.Invariant d.angular
      ((coefficients a s d H T R mask v Ndot A j).pressure n) := by
  intro x t
  simp only [coefficients, homogeneousCoefficients, ParticularWaveBounds.projectedPressure,
    signedVector, signedScalar, h.matrix n x t, h.primary_target n x t,
    h.signed_target n x t, h.mask n x t, h.fundamental n x t, h.action n x t,
    h.normal_motion n x t, h.normal n x t]

end AngularInputs

/-! ## Restriction of coefficient jets to the angular section -/

/-- The zero-angle section `x ↦ (x, 0)`. -/
noncomputable def zeroSection : D →L[ℝ] (D × ℝ) := (ContinuousLinearMap.id ℝ D).prod 0

/-- The zero section has norm at most one. -/
theorem zeroSection_norm_le : ‖zeroSection (D := D)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp [zeroSection, Prod.norm_def]

/-- The strip restricted to the zero-angle section. -/
noncomputable def sectionStrip (s : StripData (D × ℝ)) : StripData D where
  domain := (zeroSection (D := D)) ⁻¹' s.domain
  isOpen_domain := s.isOpen_domain.preimage (zeroSection (D := D)).continuous
  epsilon := s.epsilon
  epsilon_pos := s.epsilon_pos
  epsilon_le_one := s.epsilon_le_one
  slow := s.slow
  one_le_slow := s.one_le_slow
  delta := fun x ↦ s.delta (zeroSection x)
  delta_pos := fun _ hx ↦ s.delta_pos _ hx
  zeta := fun x ↦ s.zeta (zeroSection x)
  zeta_smooth := s.zeta_smooth.comp (zeroSection (D := D)).contDiff.contDiffOn (fun _ hx ↦ hx)
  zeta_nonneg := fun _ hx ↦ s.zeta_nonneg _ hx

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The angular average of the real part of a harmonic field is the real part
of its angular mean. -/
theorem angularAverage_re_field (c : HarmonicFields.Coefficients D) (k : ℝ)
    (Φ : D → ℝ) (kp : ℤ) (x : D) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, (HarmonicFields.field c k Φ kp (x, θ)).re) / (2 * Real.pi) =
      (HarmonicFields.angularMean (fun θ ↦ HarmonicFields.field c k Φ kp (x, θ))).re := by
  have hi := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
    ((HarmonicFields.field_angular_continuous c k Φ kp x).intervalIntegrable (0 : ℝ) (2 * Real.pi))
  change (∫ θ in (0 : ℝ)..2 * Real.pi, (HarmonicFields.field c k Φ kp (x, θ)).re) =
    (∫ θ in (0 : ℝ)..2 * Real.pi, HarmonicFields.field c k Φ kp (x, θ)).re at hi
  rw [hi]
  simp [HarmonicFields.angularMean, HarmonicFields.period, Complex.mul_re, div_eq_mul_inv,
    ← Complex.ofReal_inv, mul_comm]

/-! ## Homogeneous ODE under the native clock -/

/-! ## The constructed curl, pressure, and retained linear error -/

/-! ## The same native pulse blocks in the exact covariance identity -/

/-! ## Exported blocks for the correction state -/

end NavierStokes.SignedWaveUpdate
