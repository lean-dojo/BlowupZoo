/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Periodic.PeriodizedWaveBounds

/-!
# Support of the harmonic residual supplied to a copy solve

The source of a copy solve is the nonconstant real part of the harmonic residual, minus the
excluded errors. Its support follows from the harmonic derivatives, convolutions, real projection
and removal of the zeroth harmonic, each of which preserves the property that every nonzero
harmonic vanishes outside a closed set. Only nonzero input harmonics need to be localized, so a
spatially global zeroth harmonic such as an axisymmetric pressure alias creates no new slot. On
the angular lift the localizing set is the union of the native copies of a compact cell, which is
closed because the copies are locally finite. Outside that union the source vanishes on a
neighborhood, which gives the complement input for the Gaussian estimates of the periodized waves.

## Main definitions

* `NonzeroSupported`, `NonzeroSupportedOn`: every nonzero harmonic vanishes outside a set.
* `nativeUnion`: the union of the native copies of a set.
* `InputSupportOn`: support data for an incoming block and its excluded errors.

## Main results

* `nonlinearResidual_supported`: the nonlinear residual keeps a common closed support.
* `nativeUnion_closed`: the union of the native copies of a compact cell is closed.
* `residualSource_zero_germ_on`: the source vanishes near every uncovered point.
-/

noncomputable section

namespace NavierStokes.HarmonicSourceSupport

open Set Function Filter HarmonicFields HarmonicResidual HarmonicCalculus
open scoped Topology ContDiff BigOperators ComplexConjugate

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Every nonzero harmonic vanishes outside the specified spatial set.
The zero coefficient is unrestricted. -/
def NonzeroSupported (K : Set D) (c : HarmonicFields.Coefficients D) : Prop :=
  ∀ j : ℤ, j ≠ 0 → ∀ x : D, x ∉ K → c j x = 0

namespace NonzeroSupported

variable {K : Set D} {c d : HarmonicFields.Coefficients D}

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The zero coefficients are supported anywhere. -/
theorem zero : NonzeroSupported K (0 : HarmonicFields.Coefficients D) := by
  intro j _ x _
  rfl

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Supports are closed under addition. -/
theorem add (hc : NonzeroSupported K c) (hd : NonzeroSupported K d) :
    NonzeroSupported K (c + d) := by
  intro j hj x hx
  change c j x + d j x = 0
  rw [hc j hj x hx, hd j hj x hx, add_zero]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Supports are closed under negation. -/
theorem neg (hc : NonzeroSupported K c) : NonzeroSupported K (-c) := by
  intro j hj x hx
  change -c j x = 0
  rw [hc j hj x hx, neg_zero]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Supports are closed under subtraction. -/
theorem sub (hc : NonzeroSupported K c) (hd : NonzeroSupported K d) :
    NonzeroSupported K (c - d) := by
  simpa only [sub_eq_add_neg] using hc.add hd.neg

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- In a nonzero convolution mode, at least one input index is nonzero. -/
theorem mul (hc : NonzeroSupported K c) (hd : NonzeroSupported K d) :
    NonzeroSupported K (c * d) := by
  intro j hj x hx
  rw [HarmonicFields.convolution_apply]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hi0 : i = 0
  · subst i
    simp only [sub_zero, hd j hj x hx, mul_zero]
  · simp only [hc i hi0 x hx, zero_mul]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- A constant coefficient has no nonzero harmonic. -/
theorem constant (f : D → ℂ) : NonzeroSupported K (constantCoefficient f) := by
  intro j hj x _
  simp [constantCoefficient, hj]

/-- Fréchet differentiation is local, including when no regularity
of the coefficient is assumed on the other side of the support. -/
theorem differentiate (hc : NonzeroSupported K c) (hK : IsClosed K)
    (V : D → D) (k : ℝ) (Φ : D → ℝ) :
    NonzeroSupported K (HarmonicFields.differentiate V k Φ c) := by
  intro j hj x hx
  have he : c j =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact hc j hj y hy
  simp only [differentiate_apply, derivativeCoefficient, along, he.fderiv_eq,
    fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, hc j hj x hx, mul_zero, add_zero]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Angular differentiation keeps the support. -/
theorem angular (hc : NonzeroSupported K c) (kp : ℤ) :
    NonzeroSupported K (angularDifferentiate kp c) := by
  intro j hj x hx
  simp only [angularDifferentiate_apply, hc j hj x hx, mul_zero]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Real projection keeps the support. -/
theorem realProjection (hc : NonzeroSupported K c) : NonzeroSupported K (realCoefficients c) := by
  intro j hj x hx
  simp only [realCoefficients_apply, hc j hj x hx, hc (-j) (neg_ne_zero.mpr hj) x hx,
    map_zero, add_zero, mul_zero]

end NonzeroSupported

/-- The nonlinear residual keeps a common closed support: the frame rotation, transport,
gradient and Laplacians are built from differentiations, convolutions and constant factors. -/
private theorem nonlinearResidual_supported {K : Set D} (hK : IsClosed K)
    (g : HarmonicResidual.Frame D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
    {B a : HarmonicResidual.VectorCoefficients D} {p : HarmonicFields.Coefficients D}
    (hB : ∀ i, NonzeroSupported K (B i)) (ha : ∀ i, NonzeroSupported K (a i))
    (hp : NonzeroSupported K p) :
    ∀ i, NonzeroSupported K (HarmonicResidual.nonlinearResidual g k Φ kp B a p i) := by
  have hrot {a : HarmonicResidual.VectorCoefficients D} (ha : ∀ i, NonzeroSupported K (a i)) :
      ∀ i, NonzeroSupported K (rotate a i) := by
    intro i
    fin_cases i
    · exact (ha 1).neg
    · exact ha 0
    · exact NonzeroSupported.zero
  have hT {a b : HarmonicResidual.VectorCoefficients D}
      (ha : ∀ i, NonzeroSupported K (a i)) (hb : ∀ i, NonzeroSupported K (b i)) :
      ∀ i, NonzeroSupported K (HarmonicResidual.transport g k Φ kp a b i) := fun i ↦
    (((ha 0).mul ((hb i).differentiate hK g.radial k Φ)).add
      (((ha 1).mul (NonzeroSupported.constant _)).mul
        (((hb i).angular kp).add (hrot hb i)))).add
          ((ha 2).mul ((hb i).differentiate hK g.axial k Φ))
  have hS {c : HarmonicFields.Coefficients D} (hc : NonzeroSupported K c) :
      NonzeroSupported K (scalarLaplacian g k Φ kp c) :=
    (((hc.differentiate hK g.radial k Φ).differentiate hK g.radial k Φ).add
      ((NonzeroSupported.constant _).mul (hc.differentiate hK g.radial k Φ))).add
        ((NonzeroSupported.constant _).mul ((hc.angular kp).angular kp)) |>.add
          ((hc.differentiate hK g.axial k Φ).differentiate hK g.axial k Φ)
  have hG : ∀ i, NonzeroSupported K (HarmonicResidual.gradient g k Φ kp p i) := by
    intro i
    fin_cases i
    · exact hp.differentiate hK g.radial k Φ
    · exact (NonzeroSupported.constant _).mul (hp.angular kp)
    · exact hp.differentiate hK g.axial k Φ
  intro i
  exact (((((ha i).differentiate hK g.time k Φ).add (hT hB ha i)).add (hT ha hB i)).add
    (hG i) |>.sub ((NonzeroSupported.constant _).mul ((hS (ha i)).add
      ((NonzeroSupported.constant _).mul (((NonzeroSupported.constant _).mul
        (hrot (fun j ↦ (ha j).angular kp) i)).add (hrot (hrot ha) i)))))).add (hT ha ha i)

/-! ## Coverage by all native copies -/

section NativeCoverage

open CommonCoverSolve TorusInverse TorusAverages

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The union of the native copies of `K` over all lattice frequencies. -/
noncomputable def nativeUnion (g : Geometry) (K : Set Plane) : Set (P × Plane) :=
  ⋃ k : Frequency, PeriodizedWaveBounds.nativeCell g K k

omit [NormedSpace ℝ P] in
/-- The union of native copies of a compact set is closed. -/
theorem nativeUnion_closed (g : Geometry) {K : Set Plane} (hK : IsCompact K) :
    IsClosed (nativeUnion (P := P) g K) :=
  (PeriodizedWaveBounds.nativeCell_locallyFinite g hK).isClosed_iUnion
    (PeriodizedWaveBounds.nativeCell_closed g hK.isClosed)

end NativeCoverage

/-! ## Relative support on the open strip -/

/-- Nonzero coefficients are supported in `K` relative to `U`.  Values
outside `U` are not constrained. -/
def NonzeroSupportedOn (U K : Set D) (c : HarmonicFields.Coefficients D) : Prop :=
  ∀ j : ℤ, j ≠ 0 → ∀ x : D, x ∈ U → x ∉ K → c j x = 0

namespace NonzeroSupportedOn

variable {U K : Set D} {c : HarmonicFields.Coefficients D}

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Relative support in `K` on `U` is support in `Uᶜ ∪ K`. -/
theorem enlarge (hc : NonzeroSupportedOn U K c) : NonzeroSupported (Uᶜ ∪ K) c := by
  intro j hj x hx
  apply hc j hj x
  · by_contra hn
    exact hx (Or.inl hn)
  · exact fun hk ↦ hx (Or.inr hk)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Support in `Uᶜ ∪ K` is relative support in `K` on `U`. -/
private theorem of_enlarge (hc : NonzeroSupported (Uᶜ ∪ K) c) : NonzeroSupportedOn U K c :=
  fun j hj x hx hn ↦ hc j hj x (by simpa using And.intro hx hn)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Relative supports are closed under addition. -/
theorem add (hc : NonzeroSupportedOn U K c) {d : HarmonicFields.Coefficients D}
    (hd : NonzeroSupportedOn U K d) : NonzeroSupportedOn U K (c + d) :=
  of_enlarge (hc.enlarge.add hd.enlarge)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Relative supports are closed under subtraction. -/
theorem sub (hc : NonzeroSupportedOn U K c) {d : HarmonicFields.Coefficients D}
    (hd : NonzeroSupportedOn U K d) : NonzeroSupportedOn U K (c - d) :=
  of_enlarge (hc.enlarge.sub hd.enlarge)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Real projection keeps the relative support. -/
theorem realProjection (hc : NonzeroSupportedOn U K c) :
    NonzeroSupportedOn U K (realCoefficients c) :=
  of_enlarge hc.enlarge.realProjection

end NonzeroSupportedOn

/-- Primitive support data for the incoming block and its two excluded
error families.  There is no assumption about its residual or derivatives. -/
structure InputSupportOn (U : Set D) (K : ℕ → Set D)
    (b : CorrectionState.HarmonicBlock D) (G A : HarmonicResidual.BlockCoefficients D) : Prop where
  /-- Every nonconstant real velocity coefficient is supported in the prescribed carrier on the
  region. -/
  velocity : ∀ n i, NonzeroSupportedOn U (K n) (realCoefficients (b.velocity n i))
  /-- Every nonconstant real pressure coefficient is supported in the prescribed carrier on the
  region. -/
  pressure : ∀ n, NonzeroSupportedOn U (K n) (realCoefficients (b.pressure n))
  /-- Every nonconstant real Gaussian coefficient is supported in the prescribed carrier on the
  region. -/
  gaussian : ∀ n i, NonzeroSupportedOn U (K n) (realCoefficients (G n i))
  /-- Every nonconstant real alias coefficient is supported in the prescribed carrier on the
  region. -/
  aliasError : ∀ n i, NonzeroSupportedOn U (K n) (realCoefficients (A n i))

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Input support from vanishing of the velocity, pressure and error fields. -/
theorem InputSupportOn.of_fields
    (b : CorrectionState.HarmonicBlock D) (G A : HarmonicResidual.BlockCoefficients D)
    {U : Set D} {K : ℕ → Set D} (hkp : ∀ n, b.angularFrequency n ≠ 0)
    (hv : ∀ n x, x ∈ U → x ∉ K n → ∀ θ i, b.oscillation n (x, θ) i = 0)
    (hp : ∀ n x, x ∈ U → x ∉ K n → ∀ θ, b.oscillatoryPressure n (x, θ) = 0)
    (hG : ∀ n x, x ∈ U → x ∉ K n → ∀ θ i,
      (HarmonicResidual.vectorField (G n) (b.frequency n) (b.phase n)
        (b.angularFrequency n) (x, θ) i).re = 0)
    (hA : ∀ n x, x ∈ U → x ∉ K n → ∀ θ i,
      (HarmonicResidual.vectorField (A n) (b.frequency n) (b.phase n)
        (b.angularFrequency n) (x, θ) i).re = 0) :
    InputSupportOn U K b G A := by
  have hf {c : HarmonicFields.Coefficients D} {n : ℕ} (hc : ∀ x, x ∈ U → x ∉ K n → ∀ θ,
      (HarmonicFields.field c (b.frequency n) (b.phase n) (b.angularFrequency n) (x, θ)).re = 0) :
      NonzeroSupportedOn U (K n) (realCoefficients c) := by
    intro j _ x hx hn
    rw [← extract_field (realCoefficients c) (b.frequency n) (b.phase n) (hkp n) j x]
    simp only [extract, field_realCoefficients, hc x hx hn, Complex.ofReal_zero, zero_mul]
    simp [HarmonicFields.angularMean]
  exact ⟨fun n i ↦ hf fun x hx hn θ ↦ hv n x hx hn θ i, fun n ↦ hf (hp n),
    fun n i ↦ hf fun x hx hn θ ↦ hG n x hx hn θ i,
    fun n i ↦ hf fun x hx hn θ ↦ hA n x hx hn θ i⟩

/-- The source vanishes on a neighborhood of every uncovered point
of the open strip. Only incoming coefficient support on that strip is used. -/
theorem residualSource_zero_germ_on
    (c : CorrectionState.Context D) (u : CorrectionState.State D)
    (b : CorrectionState.HarmonicBlock D) (G A : HarmonicResidual.BlockCoefficients D)
    {U : Set D} {K : ℕ → Set D} (hU : IsOpen U) (hK : ∀ n, IsClosed (K n))
    (hs : InputSupportOn U K b G A) (j : ℤ) (n : ℕ) {x : D}
    (hx : x ∈ U) (hn : x ∉ K n) :
    ParticularWaveAssembly.residualSource c u b G A j n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  apply PeriodizedWaveBounds.zero_germ_of_support (hU.isClosed_compl.union (hK n))
  · have hKn := hU.isClosed_compl.union (hK n)
    intro x hx
    by_contra hnot
    apply hx
    by_cases hj : j = 0
    · subst j
      exact ParticularWaveAssembly.residualSource_zero c u b G A n x
    ext i
    have hsrc : ParticularWaveAssembly.residualSource c u b G A j n x i =
        realCoefficients (HarmonicResidual.nonlinearResidual (contextFrame c n)
          (b.frequency n) (b.phase n) (b.angularFrequency n)
          (constantVector (contextBase c n + stateMean u n))
          (ofBlock b G A n).velocity (ofBlock b G A n).pressure i) j x -
        realCoefficients (G n i) j x - realCoefficients (A n i) j x := by
      change nonconstant (realCoefficients (_ - _ - _)) j x = _
      simp only [HarmonicResidual.nonconstant, AddMonoidAlgebra.coeff_erase, Finsupp.erase_ne hj,
        HarmonicResidual.realCoefficients_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        Pi.sub_apply]
      rfl
    rw [Pi.zero_apply, hsrc, (hs.gaussian n i).enlarge j hj x hnot,
      (hs.aliasError n i).enlarge j hj x hnot, sub_zero, sub_zero]
    exact (nonlinearResidual_supported hKn _ _ _ _ (fun _ ↦ NonzeroSupported.constant _)
      (fun i ↦ (hs.velocity n i).enlarge) (hs.pressure n).enlarge i).realProjection j hj x hnot
  · simpa using And.intro hx hn

end NavierStokes.HarmonicSourceSupport
