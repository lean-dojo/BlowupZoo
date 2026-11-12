/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.Harmonics.Residual.Basic
import NavierStokes.Waves.Signed.Physical.WaveUpdate
import NavierStokes.Waves.Gaussian.EnvelopeTransport

/-!
# Transport of particular waves to the band charts

The residual source of the particular inverse (Proposition 7.2 of the paper) is the
coefficient of `HarmonicResidual.residualBlock`. All signed nonzero harmonics are kept inside
their original spatial label, and the harmonic blocks are assembled over the finite range
`modes N`. One fixed reference solve on the common torus (§6.3) is transported to every band
chart, and the transported velocity and pressure agree with the reference. Angular invariance
of the inputs passes to the complex solve and to the retained differential error. The last
sections localize the periodized copy sum to a single copy and transport germs through the
differential operators.

## Main definitions

* `modes`, `residualSource`, `assembledBlock`: the signed range, the sources and their sum.
* `transportTangent`, `transportSource`: tangent data and sources pulled back to a band chart.
* `Reference`, `BandCharts`: the reference solve of a label and its band charts.
* `residualCarrier`: the carrier built from the residual block.

## Main results

* `residualSource_reconstruct`: the residual sources reassemble the block.
* `copySolve_transport`: transport of the copy solve.
* `complexCopyVelocity_angle`: the complex copy velocity of lifted data does not see the angle.
* `linearResidual_germ`: the linear residual respects germs.
-/

open NavierStokes.HarmonicCalculus (ComplexVector)

noncomputable section

namespace NavierStokes.ParticularWaveAssembly

open Set Function HarmonicFields ErrorHarmonics CorrectionState
open HarmonicCalculus WeightedClasses
open scoped BigOperators Topology ContDiff ComplexConjugate

/-- One finite signed harmonic range, without the mean coefficient. -/
noncomputable def modes (N : ℕ) : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).erase 0

/-- Membership in the finite signed range. -/
@[simp] theorem mem_modes (N : ℕ) (j : ℤ) :
    j ∈ modes N ↔ j ≠ 0 ∧ j.natAbs ≤ N := by
  simp only [modes, Finset.mem_erase, Finset.mem_Icc]
  omega

/-- The finite signed range is symmetric. -/
private theorem neg_mem_modes (N : ℕ) (j : ℤ) : -j ∈ modes N ↔ j ∈ modes N := by norm_num

/-- The conjugate pair of `a` at harmonic `m`: `a / 2` at `j` plus the conjugate
of `a / 2` at `-j`. -/
theorem pair_apply {D : Type} (j m : ℤ) (a : D → ℂ) (x : D) :
    conjugatePair j a m x =
      (if m = j then a x / 2 else 0) + conj (if -m = j then a x / 2 else 0) := by
  classical
  change Finsupp.single j (fun x ↦ a x / 2) m x +
    conj (Finsupp.single j (fun x ↦ a x / 2) (-m) x) = _
  by_cases hm : j = m <;> by_cases hn : j = -m
  · simp only [Finsupp.single_apply, ite_eq_left hm, ite_eq_left hn, ite_eq_left hm.symm,
      ite_eq_left hn.symm]
  · simp only [Finsupp.single_apply, ite_eq_left hm, ite_eq_right hn, ite_eq_left hm.symm,
      ite_eq_right (Ne.symm hn), Pi.zero_apply]
  · simp only [Finsupp.single_apply, ite_eq_right hm, ite_eq_left hn, ite_eq_right (Ne.symm hm),
      ite_eq_left hn.symm, Pi.zero_apply]
  · simp only [Finsupp.single_apply, ite_eq_right hm, ite_eq_right hn, ite_eq_right (Ne.symm hm),
      ite_eq_right (Ne.symm hn), Pi.zero_apply]

/-- Pairing each signed Fourier source introduces no extra factor of two.
Every coefficient is recovered exactly, including the absent mean. -/
private theorem signed_pairs_reconstruct {D : Type} (c : Coefficients D) (N : ℕ)
    (hc : ConjugateSymmetric c) (h0 : c 0 = 0) (hN : BandLimited c N) :
    (∑ j ∈ modes N, conjugatePair j (c j)) = c := by
  classical
  ext m x
  have he : (∑ j ∈ modes N, conjugatePair j (c j)) m x =
      (if m ∈ modes N then c m x / 2 else 0) +
        conj (if -m ∈ modes N then c (-m) x / 2 else 0) := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_apply]
    simp only [pair_apply, Finset.sum_add_distrib]
    congr 1
    · simp []
    · rw [← map_sum]
      simp []
  rw [he]
  simp only [neg_mem_modes]
  by_cases hm : m ∈ modes N
  · simp only [ite_eq_left hm, hc m x, map_div₀, map_ofNat, starRingEnd_self_apply]
    ring
  · have hz : c m = 0 := by
      by_cases hm0 : m = 0
      · simpa [hm0] using h0
      · apply Finsupp.notMem_support_iff.mp
        intro hs
        exact hm ((mem_modes N m).mpr ⟨hm0, hN m hs⟩)
    simp only [ite_eq_right hm, hz, Pi.zero_apply, map_zero, add_zero]

/-- The source coefficient, with no convention-dependent scaling. -/
noncomputable def residualSource {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (c : Context D) (u : State D) (b : HarmonicBlock D)
    (G A : HarmonicResidual.BlockCoefficients D) (j : ℤ) (n : ℕ) (x : D) : ComplexVector :=
  fun i ↦ (HarmonicResidual.residualBlock c u b G A).velocity n i j x

/-- The residual source has zero mean harmonic. -/
theorem residualSource_zero {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (c : Context D) (u : State D) (b : HarmonicBlock D)
    (G A : HarmonicResidual.BlockCoefficients D) (n : ℕ) (x : D) :
    residualSource c u b G A 0 n x = 0 := by
  funext i
  simp only [residualSource, HarmonicResidual.residualBlock_zero_mode, Pi.zero_apply]

/-- A pair at the original label's carrier, for both velocity and pressure. -/
noncomputable def modeBlock {D : Type} (j : ℤ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ)
    (kp : ℕ → ℤ) (v : ℕ → D → ComplexVector) (p : ℕ → D → ℂ) : HarmonicBlock D where
  velocity n i := conjugatePair j (fun x ↦ v n x i)
  pressure n := conjugatePair j (p n)
  frequency := k
  phase := Φ
  angularFrequency := kp

/-- The sum of the mode blocks over the signed range `modes N`. -/
noncomputable def assembledBlock {D : Type} (N : ℕ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ)
    (kp : ℕ → ℤ) (v : ℤ → ℕ → D → ComplexVector) (p : ℤ → ℕ → D → ℂ) : HarmonicBlock D :=
  sumBlock (modes N) k Φ kp (fun j ↦ modeBlock j k Φ kp (v j) (p j))

/-- The assembled block is band limited by `N`. -/
theorem assembledBlock_band {D : Type} (N : ℕ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ)
    (kp : ℕ → ℤ) (v : ℤ → ℕ → D → ComplexVector) (p : ℤ → ℕ → D → ℂ) :
    (assembledBlock N k Φ kp v p).BandLimited N := by
  refine sumBlock_band _ _ _ _ _ _ fun j hj ↦ ⟨fun n i ↦ ?_, fun n ↦ ?_⟩ <;>
    exact (band_conjugatePair j _).mono ((mem_modes N j).mp hj).2

/-- The assembled block is real. -/
theorem assembledBlock_real {D : Type} (N : ℕ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ)
    (kp : ℕ → ℤ) (v : ℤ → ℕ → D → ComplexVector) (p : ℤ → ℕ → D → ℂ) :
    RealBlock (assembledBlock N k Φ kp v p) :=
  sumBlock_real _ _ _ _ _ fun j _ ↦
    ⟨fun n i ↦ conjugatePair_symmetric j (fun x ↦ v j n x i),
        fun n ↦ conjugatePair_symmetric j (p j n)⟩

/-- Reassemble the signed residual sources, without changing label,
phase, frequency, or normalization. -/
theorem residualSource_reconstruct {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (c : Context D) (u : State D) (b : HarmonicBlock D)
    (G A : HarmonicResidual.BlockCoefficients D) (N : ℕ)
    (hN : (HarmonicResidual.residualBlock c u b G A).BandLimited N) (n : ℕ) (i : Fin 3) :
    (assembledBlock N b.frequency b.phase b.angularFrequency
      (residualSource c u b G A) (fun _ _ _ ↦ 0)).velocity n i =
      (HarmonicResidual.residualBlock c u b G A).velocity n i :=
  signed_pairs_reconstruct _ N (HarmonicResidual.residualBlock_conjugate c u b G A n i)
    (HarmonicResidual.residualBlock_zero_mode c u b G A n i) (hN.1 n i)

/-! ## A fixed native clock and reference geometry -/

section ReferenceTransport

open CommonCoverSolve TorusInverse

variable {P Q H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Transport only the input data. The physical native clock and anchor
are retained, and the cover is refined by a specified integer power. -/
noncomputable def transportTangent (t : TangentData P H) (φ : Q → P)
    (gap : ℕ) (amplitude : ℝ) : TangentData Q H where
  normal z := t.normal (φ z.1, z.2)
  normalDot z := t.normalDot (φ z.1, z.2)
  action z := t.action (φ z.1, z.2)
  damping z := t.damping (φ z.1, z.2)
  source z := amplitude • t.source (φ z.1, coverPower gap z.2)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [CompleteSpace H] in
/-- The linear data of the transported tangent data is the transformed and
rescaled linear data. -/
private theorem transportTangent_linearData (t : TangentData P H) (φ : Q → P)
    (gap : ℕ) (amplitude : ℝ) :
    (transportTangent t φ gap amplitude).linearData =
      CopySolveCompatibility.scaleSource
        (CopySolveCompatibility.transformData t.linearData φ gap) amplitude := rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- The copy solve of the transported data is the rescaled copy solve of the
original data at the transported point. -/
private theorem copySolve_transport (t : TangentData P H) (φ : Q → P)
    (g : Geometry) {a b : ℝ} (hab : a ≤ b) (gap : ℕ) (amplitude : ℝ)
    (copy : Frequency) (q : Q) (Y : Plane) :
    (transportTangent t φ gap amplitude).linearData.copySolve
      (CopySolveCompatibility.refineGeometry g gap) hab copy (q, Y) =
        amplitude • t.linearData.copySolve g hab copy (φ q, coverPower gap Y) := by
  rw [transportTangent_linearData, CopySolveCompatibility.copySolve_scaleSource,
    CopySolveCompatibility.copySolve_transform]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- Pressure transports with its own inverse carrier frequency. -/
private theorem copyPressure_transport (t : TangentData P H) (φ : Q → P)
    (g : Geometry) {a b : ℝ} (hab : a ≤ b) (gap : ℕ) (amplitude referenceFrequency frequency : ℝ)
    (hreference : referenceFrequency ≠ 0) (hfrequency : frequency ≠ 0)
    (copy : Frequency) (q : Q) (Y : Plane) :
    ParticularWaveBounds.copyPressure (transportTangent t φ gap amplitude)
      (CopySolveCompatibility.refineGeometry g gap) hab copy frequency (q, Y) =
        (amplitude * referenceFrequency / frequency) •
          ParticularWaveBounds.copyPressure t g hab copy referenceFrequency
            (φ q, coverPower gap Y) := by
  have hr : (referenceFrequency : ℂ) ≠ 0 := by exact_mod_cast hreference
  have hf : (frequency : ℂ) ≠ 0 := by exact_mod_cast hfrequency
  simp only [ParticularWaveBounds.copyPressure, ParticularWaveBounds.copyPressureReal]
  rw [copySolve_transport]
  simp only [transportTangent, ParticularWaveBounds.nativePoint,
    CopySolveCompatibility.coordinates_refine, TangentProjection.pressureCoefficient, map_smul,
    real_inner_smul_right, Complex.ofReal_mul, Complex.ofReal_div, Complex.real_smul]
  push_cast
  field_simp

end ReferenceTransport

/-! ## Full angular fields and grouped coefficient classes -/

/-- The assembled block has zero mean harmonic. -/
theorem assembledBlock_zero {D : Type} (N : ℕ) (k : ℕ → ℝ) (Φ : ℕ → D → ℝ)
    (kp : ℕ → ℤ) (v : ℤ → ℕ → D → ComplexVector) (p : ℤ → ℕ → D → ℂ) :
    (∀ n i, (assembledBlock N k Φ kp v p).velocity n i 0 = 0) ∧
    (∀ n, (assembledBlock N k Φ kp v p).pressure n 0 = 0) := by
  refine ⟨fun n i ↦ ?_, fun n ↦ ?_⟩
  · change (∑ j ∈ modes N, (modeBlock j k Φ kp (v j) (p j)).velocity n i) 0 = 0
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j hj ↦ funext fun x ↦ ?_
    simp only [modeBlock, pair_apply, neg_zero, ite_eq_right (Ne.symm ((mem_modes N j).mp hj).1),
      map_zero, add_zero, Pi.zero_apply]
  · change (∑ j ∈ modes N, (modeBlock j k Φ kp (v j) (p j)).pressure n) 0 = 0
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j hj ↦ funext fun x ↦ ?_
    simp only [modeBlock, pair_apply, neg_zero, ite_eq_right (Ne.symm ((mem_modes N j).mp hj).1),
      map_zero, add_zero, Pi.zero_apply]

/-! ## Complex reference transport, including pressure -/

section ComplexTransport

open CommonCoverSolve TorusInverse ParticularWaveBounds

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The source pulled back to a band chart and scaled by `amplitude`. -/
noncomputable def transportSource (f : P × Plane → ComplexVector) (φ : Q → P)
    (gap : ℕ) (amplitude : ℝ) : Q × Plane → ComplexVector :=
  fun q ↦ amplitude • f (φ q.1, coverPower gap q.2)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- Taking the real part commutes with transport. -/
private theorem realData_transport (t : TangentData P ℝ^3)
    (f : P × Plane → ComplexVector) (φ : Q → P) (gap : ℕ) (amplitude : ℝ) :
    realData (transportTangent t φ gap amplitude) (transportSource f φ gap amplitude) =
      transportTangent (realData t f) φ gap amplitude := by
  unfold realData transportTangent transportSource
  congr 1
  funext q
  exact map_smul realPart amplitude _

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- Taking the imaginary part commutes with transport. -/
private theorem imagData_transport (t : TangentData P ℝ^3)
    (f : P × Plane → ComplexVector) (φ : Q → P) (gap : ℕ) (amplitude : ℝ) :
    imagData (transportTangent t φ gap amplitude) (transportSource f φ gap amplitude) =
      transportTangent (imagData t f) φ gap amplitude := by
  unfold imagData transportTangent transportSource
  congr 1
  funext q
  exact map_smul imagPart amplitude _

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- The complex copy pressure transports with the frequency ratio of the chart. -/
private theorem complexCopyPressure_transport (t : TangentData P ℝ^3)
    (f : P × Plane → ComplexVector) (φ : Q → P)
    (g : Geometry) {a b : ℝ} (hab : a ≤ b) (gap : ℕ)
    (amplitude referenceFrequency frequency : ℝ)
    (hreference : referenceFrequency ≠ 0) (hfrequency : frequency ≠ 0)
    (copy : Frequency) (q : Q) (Y : Plane) :
    complexCopyPressure (transportTangent t φ gap amplitude) (transportSource f φ gap amplitude)
      (CopySolveCompatibility.refineGeometry g gap) hab copy frequency (q,Y) =
        (amplitude * referenceFrequency / frequency) •
          complexCopyPressure t f g hab copy referenceFrequency (φ q, coverPower gap Y) := by
  simp only [complexCopyPressure, realData_transport, imagData_transport,
    copyPressure_transport _ _ _ _ _ _ _ _ hreference hfrequency, smul_add, Complex.real_smul]
  ring

end ComplexTransport

/-! ## One physical reference for every band view -/

section FixedReference

open CommonCoverSolve TorusInverse ParticularWaveBounds

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The choices are made once for a spatial label. The native interval,
center, cover, and cutoff are shared by all its band views and harmonics. -/
structure Reference (P : Type) where
  /-- The band index of the reference chart. -/
  band : ℕ
  /-- The native cover geometry of the reference. -/
  geometry : Geometry
  /-- The length `L` of the native time slot `[0, L]`. -/
  length : ℝ
  /-- The reference frame interval has positive length. -/
  length_pos : 0 < length
  /-- The frame tangent data of each harmonic, before transport to other bands. -/
  tangent : ℤ → TangentData P ℝ^3
  /-- The native slot cutoff on the plane. -/
  cutoff : Plane → ℝ
  /-- The reference cutoff has compact support. -/
  cutoff_compact : HasCompactSupport cutoff

/-- Only chart/source input data, never an independently chosen solution. -/
structure BandCharts (P : Type) where
  /-- The parameter change carrying band `n` to the reference band. -/
  parameter : ℕ → P → P
  /-- The covering gap used in band `n`. -/
  gap : ℕ → ℕ
  /-- The velocity weight of band `n` relative to the reference band. -/
  amplitude : ℕ → ℝ

end FixedReference

/-! ## Angular invariance is inherited by the complex solve -/

section AngularConstruction

open CommonCoverSolve TorusInverse ParticularWaveBounds CopyAngularInvariance

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The complex copy velocity is invariant along any direction along which the
tangent data and the source are. -/
theorem complexCopyVelocity_invariant {θ : P} {t : TangentData P ℝ^3}
    {source : P × Plane → ComplexVector} (ht : TangentInvariant θ t)
    (hs : Invariant (θ, (0 : Plane)) source) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (k : Frequency) : Invariant (θ, (0 : Plane)) (complexCopyVelocity t source g hab k) := by
  have hr : TangentInvariant θ (realData t source) :=
    ⟨ht.normal, ht.normalDot, ht.action, ht.damping, hs.map ParticularWaveBounds.realPart⟩
  have hi : TangentInvariant θ (imagData t source) :=
    ⟨ht.normal, ht.normalDot, ht.action, ht.damping, hs.map imagPart⟩
  exact ((hr.copySolve_invariant g hab k).map CurlClassBounds.complexify).map₂
    ((hi.copySolve_invariant g hab k).map CurlClassBounds.complexify) (fun v w ↦ v + Complex.I • w)

/-- The complex copy pressure is invariant along any direction along which the
tangent data and the source are. -/
theorem complexCopyPressure_invariant {θ : P} {t : TangentData P ℝ^3}
    {source : P × Plane → ComplexVector} (ht : TangentInvariant θ t)
    (hs : Invariant (θ, (0 : Plane)) source) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (k : Frequency) (frequency : ℝ) :
    Invariant (θ, (0 : Plane)) (complexCopyPressure t source g hab k frequency) := by
  have hr : TangentInvariant θ (realData t source) :=
    ⟨ht.normal, ht.normalDot, ht.action, ht.damping, hs.map ParticularWaveBounds.realPart⟩
  have hi : TangentInvariant θ (imagData t source) :=
    ⟨ht.normal, ht.normalDot, ht.action, ht.damping, hs.map imagPart⟩
  exact (hr.copyPressure_invariant g hab k frequency).map₂
    (hi.copyPressure_invariant g hab k frequency) (fun v w ↦ v + Complex.I * w)

/-- A field on `P × Plane` viewed as an angle-independent field on
`(P × ℝ) × Plane`. -/
noncomputable def angleLift {E : Type} (f : P × Plane → E) : (P × ℝ) × Plane → E :=
  fun z ↦ f (z.1.1, z.2)

/-- An angle lift is invariant in the angle. -/
theorem angleLift_invariant {E : Type} (f : P × Plane → E) :
    Invariant (((0 : P), (1 : ℝ)), (0 : Plane)) (angleLift f) := by
  rintro ⟨⟨p,θ⟩,Y⟩ t
  simp [angleLift]

/-- Tangent data lifted to angle-independent data. -/
noncomputable def angleTangent (t : TangentData P ℝ^3) :
    TangentData (P × ℝ) ℝ^3 where
  normal := angleLift t.normal
  normalDot := angleLift t.normalDot
  action := angleLift t.action
  damping := angleLift t.damping
  source := angleLift t.source

/-- Lifted tangent data is invariant in the angle. -/
theorem angleTangent_invariant (t : TangentData P ℝ^3) :
    TangentInvariant ((0 : P), (1 : ℝ)) (angleTangent t) :=
  ⟨angleLift_invariant _, angleLift_invariant _, angleLift_invariant _,
    angleLift_invariant _, angleLift_invariant _⟩

/-- An isometry retaining the physical angular coordinate, while moving it
into the slow-parameter product used by the Volterra construction. -/
noncomputable def angleShuffle : ((P × Plane) × ℝ) ≃ₗᵢ[ℝ] ((P × ℝ) × Plane) where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv := by rintro ⟨⟨p,Y⟩,θ⟩; rfl
  right_inv := by rintro ⟨⟨p,θ⟩,Y⟩; rfl
  map_add' := by intro x y; rfl
  map_smul' := by intro r x; rfl
  norm_map' := by
    rintro ⟨⟨p,Y⟩,θ⟩
    change max (max ‖p‖ ‖θ‖) ‖Y‖ = max (max ‖p‖ ‖Y‖) ‖θ‖
    ac_rfl

/-- An angle-invariant field takes the same value at every angle after the
shuffle. -/
theorem invariant_angleShuffle {E : Type} {f : (P × ℝ) × Plane → E}
    (hf : Invariant (((0 : P), (1 : ℝ)), (0 : Plane)) f) (x : P × Plane) (θ : ℝ) :
    f (angleShuffle (x,θ)) = f (angleShuffle (x,0)) := by
  simpa [angleShuffle] using hf (angleShuffle (x,0)) θ

end AngularConstruction

/-! ## Angular invariance of the retained differential error -/

section OperatorInvariance

open CopyAngularInvariance LinearWaveResidual LinearWaveBounds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {θ : E} {R b F G Φ : E → ℝ} {Vr Vθ Vz Vf Vs : E → E}
variable {a : E → ComplexVector} {p : E → ℂ} {m : ℝ}

/-- The principal operator of invariant inputs is invariant. -/
theorem principal_invariant (ε K : ℝ) (hR : Invariant θ R)
    (hF : Invariant θ F) (hG : Invariant θ G)
    (hr : Invariant θ Vr) (hθ : Invariant θ Vθ) (hz : Invariant θ Vz)
    (hf : Invariant θ Vf) (hΦ : AffinePhase θ m Φ)
    (ha : Invariant θ a) (hp : Invariant θ p) :
    Invariant θ (principal ε K R F G Vr Vθ Vz Vf Φ a p) := by
  have hN := phaseNormal_invariant hR hr hθ hz hΦ
  intro x t
  have hsh : shear R F G Vr a (x + t • θ) = shear R F G Vr a x := by
    simp only [shear, hF x t, hR x t, ha x t,
      hF.along hr x t, hG.along hr x t]
  funext i
  simp only [principal, hsh, hN x t, ha x t, hp x t, (ha.component i).along hf x t]

/-- The differential remainder of invariant inputs is invariant. -/
theorem remainder_invariant (ε K : ℝ) (hR : Invariant θ R) (hb : Invariant θ b)
    (hF : Invariant θ F) (hG : Invariant θ G)
    (hr : Invariant θ Vr) (hθ : Invariant θ Vθ) (hz : Invariant θ Vz)
    (hf : Invariant θ Vf) (hs : Invariant θ Vs) (hΦ : AffinePhase θ m Φ)
    (ha : Invariant θ a) (hp : Invariant θ p) :
    Invariant θ (remainder ε K R b F G Vr Vθ Vz Vf Vs Φ a p) := by
  have hN := phaseNormal_invariant hR hr hθ hz hΦ
  have hB := base_invariant hR hb hF hG
  have ht : Invariant θ (timeDirection ε Vf Vs) := hf.map₂ hs (fun v w ↦ v - ε • w)
  intro x t
  have hdef : materialPhaseDefect R b F G Vr Vθ Vz (timeDirection ε Vf Vs) Φ (x + t • θ) =
      materialPhaseDefect R b F G Vr Vθ Vz (timeDirection ε Vf Vs) Φ x := by
    simp only [materialPhaseDefect, hb x t, hF x t, hG x t,
      hΦ.along_invariant ht x t, hΦ.along_invariant hr x t,
      hΦ.along_invariant hθ x t, hΦ.along_invariant hz x t]
  have hvis : viscousRemainder R Vr Vθ Vz K Φ a (x + t • θ) =
      viscousRemainder R Vr Vθ Vz K Φ a x := by
    funext i
    simp only [viscousRemainder, hR x t, ha x t, hN x t,
      (ha.component i).along hr x t, (ha.component i).along hz x t,
      ((ha.component i).along hr).along hr x t, ((ha.component i).along hz).along hz x t,
      (hN.map (fun N ↦ N 0)).along hr x t, (hN.map (fun N ↦ N 2)).along hz x t]
  have hder : baseDerivativeRemainder R b F G Vr Vz a (x + t • θ) =
      baseDerivativeRemainder R b F G Vr Vz a x := by
    funext i
    simp only [baseDerivativeRemainder, ha x t, hb x t, hR x t,
      hb.along hr x t, (hB.component i).along hz x t]
  have hslow : slowTransport ε b G Vs Vr Vz a (x + t • θ) =
      slowTransport ε b G Vs Vr Vz a x := by
    funext i
    simp only [slowTransport, hb x t, hG x t, (ha.component i).along hs x t,
      (ha.component i).along hr x t, (ha.component i).along hz x t]
  have hgrad : strippedPressureGradient Vr Vz p (x + t • θ) =
      strippedPressureGradient Vr Vz p x := by
    simp only [strippedPressureGradient, hp.along hr x t, hp.along hz x t]
  funext i
  simp only [remainder, hslow, hdef, ha x t, hder, hgrad, hvis]

/-- The retained good part of invariant coefficients is invariant. -/
theorem constructedGood_invariant {s : StripData E} {d : GraphDirections E}
    {a : WaveCoefficients E} (ψ : ℕ → E → ℝ)
    (hR : ∀ n, Invariant d.angular (a.radius n))
    (hb : ∀ n, Invariant d.angular (a.radialBase n))
    (hF : ∀ n, Invariant d.angular (a.frequencyBase n))
    (hG : ∀ n, Invariant d.angular (a.axialBase n))
    (hr : ∀ n, Invariant d.angular (d.radialField n))
    (hz : ∀ n, Invariant d.angular (d.axialField s n))
    (hΦ : ∀ n, ∃ m, AffinePhase d.angular m (a.phase n))
    (ha : ∀ n, Invariant d.angular (a.amplitude n))
    (hp : ∀ n, Invariant d.angular (a.pressure n))
    (hψ : ∀ n, Invariant d.angular (ψ n)) (n : ℕ) :
    Invariant d.angular (a.constructedGood s d ψ n) := by
  obtain ⟨m, hm⟩ := hΦ n
  have hcut : Invariant d.angular ((a.withCutoff ψ).amplitude n) :=
    (hψ n).map₂ (ha n) (fun r v ↦ r • v)
  have hcor : Invariant d.angular ((a.withCutoff ψ).curlCorrection s d n) :=
    curlRemainder_invariant (hR n) (hr n) (Invariant.const _) (hz n)
      (coefficient_invariant (hR n) (hr n) (Invariant.const _) (hz n) hm hcut) (a.frequency n)
  have hcorr := corrected_amplitude_invariant ψ hR hr hz hΦ ha hψ n
  have hpcorr := corrected_pressure_invariant (s := s) ψ hp hψ n
  exact (principal_invariant (s.epsilon n) (a.frequency n) (hR n) (hF n) (hG n)
    (hr n) (Invariant.const _) (hz n) (Invariant.const _) hm hcor (Invariant.const 0)).map₂
    (remainder_invariant (s.epsilon n) (a.frequency n) (hR n) (hb n) (hF n) (hG n)
      (hr n) (Invariant.const _) (hz n) (Invariant.const _) (Invariant.const _) hm hcorr hpcorr)
    (fun u v ↦ u + v)

end OperatorInvariance

/-! ## Copy localization from an injective padded native chart -/

section NativeLocalization

open CommonCoverSolve TorusInverse TorusAverages ParticularWaveBounds

/-- On a set where the quotient map is injective at most one copy lands. -/
theorem native_copy_unique (g : Geometry) {Ω : Set Plane}
    (hinj : InjOn quotientPoint ((fun z ↦ g.center + g.basis z) '' Ω))
    {k l : Frequency} {Y : Plane}
    (hk : g.coordinates k Y ∈ Ω) (hl : g.coordinates l Y ∈ Ω) : k = l := by
  have hk' : latticePoint (-k) + coverPower g.gap Y ∈
      (fun z ↦ g.center + g.basis z) '' Ω :=
    ⟨g.coordinates k Y, hk, WaveEnvelopeTransport.native_coordinate_lattice g k Y⟩
  have hl' : latticePoint (-l) + coverPower g.gap Y ∈
      (fun z ↦ g.center + g.basis z) '' Ω :=
    ⟨g.coordinates l Y, hl, WaveEnvelopeTransport.native_coordinate_lattice g l Y⟩
  exact neg_injective (latticeTranslate_unique hinj hk' hl')

end NativeLocalization

/-! ## The forced coefficients from the residual source -/

section ForcedCoefficients

open CommonCoverSolve TorusInverse ParticularWaveBounds CopyAngularInvariance LinearWaveBounds

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The angle lift is a transport with zero gap and unit amplitude. -/
private theorem angleTangent_eq_transport (t : TangentData P ℝ^3) :
    angleTangent t = transportTangent t Prod.fst 0 1 := by
  unfold angleTangent transportTangent angleLift
  congr 1
  funext p
  simp only [coverPower, ContinuousLinearEquiv.refl_apply, one_smul]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The angle lift of a source is a transport with zero gap and unit amplitude. -/
private theorem angleSource_eq_transport (f : P × Plane → ComplexVector) :
    angleLift f = transportSource f Prod.fst 0 1 := by
  funext p
  simp only [angleLift, transportSource, coverPower, ContinuousLinearEquiv.refl_apply, one_smul]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The complex copy velocity of lifted data does not depend on the angle. -/
theorem complexCopyVelocity_angle (t : TangentData P ℝ^3)
    (source : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (copy : Frequency) (p : P) (θ : ℝ) (Y : Plane) :
    complexCopyVelocity (angleTangent t) (angleLift source) g hab copy ((p,θ),Y) =
      complexCopyVelocity t source g hab copy (p,Y) := by rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The complex copy pressure of lifted data does not depend on the angle. -/
theorem complexCopyPressure_angle (t : TangentData P ℝ^3)
    (source : P × Plane → ComplexVector) (g : Geometry) {a b : ℝ} (hab : a ≤ b)
    (copy : Frequency) {K : ℝ} (p : P) (θ : ℝ) (Y : Plane) :
    complexCopyPressure (angleTangent t) (angleLift source) g hab copy K ((p,θ),Y) =
      complexCopyPressure t source g hab copy K (p,Y) := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp [complexCopyPressure, ParticularWaveBounds.copyPressure]
  have he :=
    complexCopyPressure_transport t source (Prod.fst : P × ℝ → P) g hab 0 1 K K hK hK copy (p,θ) Y
  simpa only [← angleTangent_eq_transport, ← angleSource_eq_transport,
    CopySolveCompatibility.refineGeometry, Nat.add_zero, coverPower,
    ContinuousLinearEquiv.refl_apply, one_mul, div_self hK, one_smul] using he

/-- Frequency and phase are constructed from the original residual block.
Only the background fields of `base` are retained. -/
noncomputable def residualCarrier (base : WaveCoefficients ((P × ℝ) × Plane))
    (b : HarmonicBlock (P × Plane)) (j : ℤ) : WaveCoefficients ((P × ℝ) × Plane) :=
  { base with
    phase := fun n z ↦ b.phase n (z.1.1,z.2) + (b.angularFrequency n : ℝ) / b.frequency n * z.1.2
    frequency := fun n ↦ (j : ℝ) * b.frequency n }

/-- The phase of the carrier is the block phase plus the angular term. -/
theorem residualCarrier_phase (base : WaveCoefficients ((P × ℝ) × Plane))
    (b : HarmonicBlock (P × Plane)) (j : ℤ) (hfrequency : ∀ n, b.frequency n ≠ 0)
    (n : ℕ) (x : P × Plane) (θ : ℝ) :
    (residualCarrier base b j).frequency n *
      (residualCarrier base b j).phase n (angleShuffle (x,θ)) =
      (j : ℝ) * (b.frequency n * b.phase n x + (b.angularFrequency n : ℝ) * θ) := by
  change ((j : ℝ) * b.frequency n) *
    (b.phase n x + (b.angularFrequency n : ℝ) / b.frequency n * θ) = _
  field_simp [hfrequency n]

/-- The carrier phase is affine in the angle. -/
theorem residualCarrier_affine (base : WaveCoefficients ((P × ℝ) × Plane))
    (b : HarmonicBlock (P × Plane)) (j : ℤ) (n : ℕ) :
    AffinePhase (((0 : P), (1 : ℝ)), (0 : Plane))
      ((b.angularFrequency n : ℝ) / b.frequency n) ((residualCarrier base b j).phase n) := by
  rintro ⟨⟨p,θ⟩,Y⟩ t
  simp only [residualCarrier, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero, smul_eq_mul, mul_one]
  ring

end ForcedCoefficients

/-! ## Germ transport through the differential operators -/

section DifferentialGerms

open Filter LinearWaveResidual
open CurlClassBounds

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Directional derivatives respect germs. -/
theorem along_germ {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (V : E → E) :
    along V f =ᶠ[𝓝 x] along V g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  simp only [along, hy]

/-- The cylindrical curl respects germs. -/
theorem curl_germ {a b : E → ComplexVector} {x : E} (h : a =ᶠ[𝓝 x] b)
    (R : E → ℝ) (Vr Vθ Vz : E → E) :
    cylindricalCurl R Vr Vθ Vz a =ᶠ[𝓝 x] cylindricalCurl R Vr Vθ Vz b := by
  have hr (i : Fin 3) := along_germ (h.fun_comp (fun v ↦ v i)) Vr
  have hθ (i : Fin 3) := along_germ (h.fun_comp (fun v ↦ v i)) Vθ
  have hz (i : Fin 3) := along_germ (h.fun_comp (fun v ↦ v i)) Vz
  filter_upwards [h, Filter.eventually_all.mpr hr, Filter.eventually_all.mpr hθ,
    Filter.eventually_all.mpr hz] with y hy hyr hyθ hyz
  dsimp only [Function.comp_def] at hyr hyθ hyz
  simp only [cylindricalCurl, hyr, hyθ, hyz, hy]

/-- The realized coefficient respects germs. -/
theorem realizedCoefficient_germ {a b : E → ComplexVector} {x : E} (h : a =ᶠ[𝓝 x] b)
    (K : ℝ) (R : E → ℝ) (Vr Vθ Vz : E → E) (Φ : E → ℝ) :
    realizedCoefficient K R Vr Vθ Vz Φ a =ᶠ[𝓝 x]
      realizedCoefficient K R Vr Vθ Vz Φ b := by
  have hc : coefficient R Vr Vθ Vz Φ a =ᶠ[𝓝 x] coefficient R Vr Vθ Vz Φ b := by
    filter_upwards [h] with y hy
    simp only [coefficient, hy]
  filter_upwards [h, curl_germ hc R Vr Vθ Vz] with y hy hcy
  simp only [realizedCoefficient, curlRemainder, hy, hcy]

omit [NormedSpace ℝ E] in
/-- Vector modes respect germs. -/
theorem vectorMode_germ {a b : E → ComplexVector} {x : E} (h : a =ᶠ[𝓝 x] b)
    (K : ℝ) (Φ : E → ℝ) : vectorMode K Φ a =ᶠ[𝓝 x] vectorMode K Φ b := by
  filter_upwards [h] with y hy
  funext i
  simp only [vectorMode, mode, hy]

omit [NormedSpace ℝ E] in
/-- Scalar modes respect germs. -/
theorem mode_germ {p q : E → ℂ} {x : E} (h : p =ᶠ[𝓝 x] q)
    (K : ℝ) (Φ : E → ℝ) : mode K Φ p =ᶠ[𝓝 x] mode K Φ q := by
  filter_upwards [h] with y hy
  simp only [mode, hy]

/-- The cylindrical vector Laplacian respects germs. -/
private theorem vectorLaplacian_germ {a b : E → ComplexVector} {x : E} (h : a =ᶠ[𝓝 x] b)
    (R : E → ℝ) (Vr Vθ Vz : E → E) :
    cylindricalVectorLaplacian R Vr Vθ Vz a =ᶠ[𝓝 x] cylindricalVectorLaplacian R Vr Vθ Vz b := by
  have hl (i : Fin 3) : cylindricalLaplacian R Vr Vθ Vz (fun y ↦ a y i) =ᶠ[𝓝 x]
      cylindricalLaplacian R Vr Vθ Vz (fun y ↦ b y i) := by
    have h := h.fun_comp (fun v ↦ v i)
    filter_upwards [along_germ (along_germ h Vr) Vr, along_germ h Vr,
      along_germ (along_germ h Vθ) Vθ, along_germ (along_germ h Vz) Vz] with y hrr hr hθθ hzz
    simp only [cylindricalLaplacian, Function.comp_def] at hrr hr hθθ hzz ⊢
    rw [hrr, hr, hθθ, hzz]
  have hθ (i : Fin 3) := along_germ (h.fun_comp (fun v ↦ v i)) Vθ
  filter_upwards [h, Filter.eventually_all.mpr hl, Filter.eventually_all.mpr hθ] with y hy hly hyθ
  dsimp only [Function.comp_def] at hyθ
  have he : (fun i ↦ along Vθ (fun y ↦ a y i) y) = (fun i ↦ along Vθ (fun y ↦ b y i) y) :=
    funext hyθ
  funext i
  simp only [cylindricalVectorLaplacian, hly, he, hy]

/-- The linear residual respects germs of amplitude and pressure. -/
theorem linearResidual_germ {a b : E → ComplexVector} {p q : E → ℂ} {x : E}
    (ha : a =ᶠ[𝓝 x] b) (hp : p =ᶠ[𝓝 x] q)
    (ε : ℝ) (R : E → ℝ) (Vr Vθ Vz Vt : E → E) (B : E → ComplexVector) :
    linearResidual ε R Vr Vθ Vz Vt B a p =ᶠ[𝓝 x] linearResidual ε R Vr Vθ Vz Vt B b q := by
  have hr (i : Fin 3) := along_germ (ha.fun_comp (fun v ↦ v i)) Vr
  have hθ (i : Fin 3) := along_germ (ha.fun_comp (fun v ↦ v i)) Vθ
  have hz (i : Fin 3) := along_germ (ha.fun_comp (fun v ↦ v i)) Vz
  have ht (i : Fin 3) := along_germ (ha.fun_comp (fun v ↦ v i)) Vt
  filter_upwards [ha, Filter.eventually_all.mpr hr, Filter.eventually_all.mpr hθ,
    Filter.eventually_all.mpr hz, Filter.eventually_all.mpr ht,
    along_germ hp Vr, along_germ hp Vθ, along_germ hp Vz,
    vectorLaplacian_germ ha R Vr Vθ Vz] with y hay hry hθy hzy hty hpr hpθ hpz hl
  dsimp only [Function.comp_def] at hry hθy hzy hty
  funext i
  simp only [linearResidual, transport, LinearWaveResidual.gradient,
    hry, hθy, hzy, hty, hay, hpr, hpθ, hpz, hl]

end DifferentialGerms

end NavierStokes.ParticularWaveAssembly
