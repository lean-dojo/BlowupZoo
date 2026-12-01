/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.Harmonics.Interaction.MeanInteraction

/-!
# Harmonic wave-update interactions

Adding a wave block `b` to a block `a` with the same label changes the residual by a linear part,
the cross advection of the mean with the new block, and three quadratic terms. Each quadratic term
is a finite convolution of harmonics, and the harmonic `m` of a product collects the pairs
`j + l = m`, as in (6.31) of Proposition 6.6. To bound one ordered kernel, the slow classes are
lifted to `D × ℝ` and restricted back to angle zero along linear maps of norm at most one. The
divergence equation of the advecting harmonic cancels its carrier derivative, so each quadratic
term loses only the `κ` of the radial derivative in (6.32). The mixed terms have order
`α + β - κ` and the self term of the new block has order `2β - κ`. Band limits add under the
convolution, and the output block has no zeroth harmonic.

## Main definitions

* `orderedKernel`: the coefficient from one harmonic advecting another.
* `interactionBlock`: the nonconstant real part of the interaction coefficients.
* `ModeSolenoidal`: each nonzero harmonic of a block is divergence free.

## Main results

* `orderedKernel_eq_fullCoefficient`: the ordered kernel is the lifted coefficient at angle zero.
* `transport_convolution`: transport is a finite convolution of ordered kernels.
* `residualBlock_wave_update_split`: a wave update changes the residual block by the linear good
  block plus the interaction block.
* `modeSolenoidal_of_full`: a divergence-free block is divergence free harmonic by harmonic.
-/

noncomputable section

namespace NavierStokes.HarmonicWaveInteraction

open Set Filter Function HarmonicCalculus HarmonicFields WeightedClasses WaveInteractionBounds
open HarmonicMeanInteraction
open scoped Topology ContDiff BigOperators ComplexConjugate

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The strip data pulled back along a linear map. -/
noncomputable def pullbackStrip (s : StripData D) (L : E →L[ℝ] D) : StripData E where
  domain := L ⁻¹' s.domain
  isOpen_domain := s.isOpen_domain.preimage L.continuous
  epsilon := s.epsilon
  epsilon_pos := s.epsilon_pos
  epsilon_le_one := s.epsilon_le_one
  slow := s.slow
  one_le_slow := s.one_le_slow
  delta := fun x ↦ s.delta (L x)
  delta_pos := fun x hx ↦ s.delta_pos (L x) hx
  zeta := fun x ↦ s.zeta (L x)
  zeta_smooth := s.zeta_smooth.comp L.contDiff.contDiffOn (fun _ hx ↦ hx)
  zeta_nonneg := fun x hx ↦ s.zeta_nonneg (L x) hx

/-- Class membership survives pullback along a linear map of norm at most one. -/
private theorem class_pullback {s : StripData D} {w : ℕ → D → ℝ} {α : ℝ} {f : ℕ → D → F}
    (hf : MemClass s w α f) (L : E →L[ℝ] D) (hL : ‖L‖ ≤ 1) :
    MemClass (pullbackStrip s L) (fun n x ↦ w n (L x)) α (fun n x ↦ f n (L x)) := by
  refine ⟨fun n x hx ↦ hf.weight_nonneg n (L x) hx,
    fun n ↦ (hf.smooth n).comp L.contDiff.contDiffOn (fun _ hx ↦ hx), ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨C, hC, p, ?_⟩
  intro n x hx j hj
  have hc := JetBounds.norm_jet_comp_linear s.isOpen_domain (hf.smooth n) L hx j
  have hpow : ‖L‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg L) hL
  exact (hc.trans (mul_le_of_le_one_right (norm_nonneg _) hpow)).trans (hb n (L x) hx j hj)

/-- The projection `(x, θ) ↦ x`. -/
noncomputable def projection : D × ℝ →L[ℝ] D := ContinuousLinearMap.fst ℝ D ℝ
/-- The inclusion `x ↦ (x, 0)`. -/
noncomputable def inclusion : D →L[ℝ] D × ℝ :=
  (ContinuousLinearMap.id ℝ D).prod (0 : D →L[ℝ] ℝ)

/-- The projection has norm at most one. -/
theorem projection_norm : ‖projection (D := D)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖x.1‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using norm_fst_le x

/-- The inclusion has norm at most one. -/
theorem inclusion_norm : ‖inclusion (D := D)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp [inclusion, Prod.norm_def]

/-- The strip data on `D × ℝ`, independent of the angle. -/
noncomputable def productStrip (s : StripData D) : StripData (D × ℝ) := pullbackStrip s projection

/-- Angle independent lifts keep class membership. -/
theorem class_lift {s : StripData D} {w : ℕ → D → ℝ} {α : ℝ} {f : ℕ → D → F}
    (hf : MemClass s w α f) :
    MemClass (productStrip s) (fun n p ↦ w n p.1) α (fun n p ↦ f n p.1) :=
  class_pullback hf projection projection_norm

/-- Restriction to angle zero keeps class membership. -/
theorem class_slice {s : StripData D} {w : ℕ → D → ℝ} {α : ℝ} {f : ℕ → D × ℝ → F}
    (hf : MemClass (productStrip s) (fun n p ↦ w n p.1) α f) :
    MemClass s w α (fun n x ↦ f n (x, 0)) := by
  have he : pullbackStrip (productStrip s) (inclusion (D := D)) = s := by rfl
  exact he ▸ class_pullback hf inclusion inclusion_norm

/-- The slow geometry lifted to `D × ℝ`. -/
noncomputable def liftedGeometry {s : StripData D} {κ : ℝ} (G : Geometry s κ) :
    Geometry (productStrip s) κ where
  radius := fun n p ↦ G.radius n p.1
  radial := fun n p ↦ (G.radial n p.1, 0)
  angular := fun _ _ ↦ (0, 1)
  axial := fun n p ↦ (G.axial n p.1, 0)
  radius_pos := fun n p hp ↦ G.radius_pos n p.1 hp
  radial_class := (class_lift G.radial_class).map inclusion
  axial_class := (class_lift G.axial_class).map inclusion
  inverse_radius_class := class_lift G.inverse_radius_class

/-- The phase `Φ(x) + (kp/k) θ` on `D × ℝ`, whose carrier `e^{ik·}` is the full harmonic carrier. -/
noncomputable def fullPhase (b : CorrectionState.HarmonicBlock D) (n : ℕ) (p : D × ℝ) : ℝ :=
  b.phase n p.1 + ((b.angularFrequency n : ℝ) / b.frequency n) * p.2

/-- The real-projected vector amplitude of harmonic `j`. -/
noncomputable def amplitude (b : CorrectionState.HarmonicBlock D) (j : ℤ)
    (n : ℕ) (x : D) : ComplexVector := fun i ↦ blockAmplitude b n i j x

/-- The vector field of one harmonic of a block. -/
noncomputable def singleMode (b : CorrectionState.HarmonicBlock D) (j : ℤ)
    (n : ℕ) (p : D × ℝ) : ComplexVector :=
  HarmonicResidual.vectorField (fun i ↦ AddMonoidAlgebra.single j (fun x ↦ amplitude b j n x i))
    (b.frequency n) (b.phase n) (b.angularFrequency n) p

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- For `k ≠ 0` one harmonic is a vector mode of the full phase. -/
theorem singleMode_eq (b : CorrectionState.HarmonicBlock D) (j : ℤ) (n : ℕ)
    (hk : b.frequency n ≠ 0) :
    singleMode b j n = vectorMode (b.frequency n * (j : ℝ)) (fullPhase b n)
      (fun p ↦ amplitude b j n p.1) := by
  ext p i
  simp only [singleMode, HarmonicResidual.vectorField, field, evaluate_single,
    vectorMode, mode, character, carrier, phaseFactor, fullPhase]
  congr 1
  congr 1
  have hkc : (b.frequency n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  push_cast
  field_simp

/-- Each nonzero harmonic of the block is divergence free. -/
def ModeSolenoidal (s : StripData D) (c : CorrectionState.Context D)
    (b : CorrectionState.HarmonicBlock D) : Prop :=
  ∀ j : ℤ, j ≠ 0 → ∀ n p, p.1 ∈ s.domain →
    cylindricalDivergence (fun q ↦ c.operators.radius q.1)
      (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).radial)
      HarmonicResidual.angularDirection
      (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).axial)
      (singleMode b j n) p = 0

/-- Lifted amplitudes are angle independent. -/
theorem lifted_amplitude_angularIndependent {s : StripData D} {κ α : ℝ} {P : ℕ → D → ℝ}
    (G : Geometry s κ) {b : CorrectionState.HarmonicBlock D} (hb : b.WaveBounds s P α)
    {j : ℤ} (hj : j ≠ 0) :
    AngularIndependent (liftedGeometry G) (fun n p ↦ amplitude b j n p.1) := by
  intro n i p hp
  rcases p with ⟨x, θ⟩
  have hs := class_lift (blockAmplitude_class hb hj i)
  have hd := ((hs.smooth n).contDiffAt
    ((productStrip s).isOpen_domain.mem_nhds hp)).differentiableAt (by simp)
  change DifferentiableAt ℝ (fun q : D × ℝ ↦ amplitude b j n q.1 i) (x, θ) at hd
  change along HarmonicResidual.angularDirection (fun q ↦ amplitude b j n q.1 i) (x, θ) = 0
  rw [HarmonicResidual.along_angularDirection hd]
  simp

/-- Lifted directions differentiate lifts through the slow variable. -/
theorem along_fst (V : D → D) {f : D → F} {p : D × ℝ}
    (hf : DifferentiableAt ℝ f p.1) :
    along (HarmonicResidual.liftDirection V) (fun q ↦ f q.1) p = along V f p.1 := by
  have hd := hf.hasFDerivAt.comp p (projection (D := D)).hasFDerivAt
  change HasFDerivAt (fun q : D × ℝ ↦ f q.1) ((fderiv ℝ f p.1).comp projection) p at hd
  simp only [along, hd.fderiv]
  rfl

/-- The derivative of the full phase. -/
theorem fullPhase_hasFDerivAt (b : CorrectionState.HarmonicBlock D) (n : ℕ) {p : D × ℝ}
    (hΦ : DifferentiableAt ℝ (b.phase n) p.1) :
    HasFDerivAt (fullPhase b n)
      ((fderiv ℝ (b.phase n) p.1).comp projection +
        ((b.angularFrequency n : ℝ) / b.frequency n) • ContinuousLinearMap.snd ℝ D ℝ) p := by
  exact (hΦ.hasFDerivAt.comp p (projection (D := D)).hasFDerivAt).add
    ((ContinuousLinearMap.snd ℝ D ℝ).hasFDerivAt.const_mul _)

/-- The exact ordered coefficient from harmonic `j` advecting harmonic `l`.
The first index is carried by the first input function; `l` enters the derivatives. -/
noncomputable def orderedKernel (g : HarmonicResidual.Frame D) (k : ℝ) (Φ : D → ℝ) (kp l : ℤ)
    (a b : D → ComplexVector) (x : D) (i : Fin 3) : ℂ :=
  a x 0 * derivativeCoefficient g.radial k Φ l (fun y ↦ b y i) x +
    (a x 1 / (g.radius x : ℂ)) *
      ((((l * kp : ℤ) : ℂ) * Complex.I) * b x i + angularGenerator (b x) i) +
    a x 2 * derivativeCoefficient g.axial k Φ l (fun y ↦ b y i) x

/-- The ordered kernel equals the lifted same-label coefficient at angle zero. -/
theorem orderedKernel_eq_fullCoefficient {s : StripData D} {κ : ℝ}
    (c : CorrectionState.Context D) (ho : MeanIncrementBounds.OperatorBounds s c.operators κ)
    (hR : ∀ x ∈ s.domain, 0 < c.operators.radius x)
    (carrierData : CorrectionState.HarmonicBlock D) (a b : Family D) (l : ℤ) (n : ℕ)
    {x : D} (hx : x ∈ s.domain) (hk : carrierData.frequency n ≠ 0)
    (hΦ : DifferentiableAt ℝ (carrierData.phase n) x)
    (hb : ∀ i, DifferentiableAt ℝ (fun y ↦ b n y i) x) (i : Fin 3) :
    orderedKernel (HarmonicResidual.contextFrame c n) (carrierData.frequency n)
      (carrierData.phase n) (carrierData.angularFrequency n) l (a n) (b n) x i =
    sameCoefficient (liftedGeometry (slowGeometry c ho hR)) (fullPhase carrierData)
      (fun n ↦ carrierData.frequency n * (l : ℝ))
      (fun n p ↦ a n p.1) (fun n p ↦ b n p.1) n (x, 0) i := by
  have hF := (fullPhase_hasFDerivAt carrierData n (p := (x, 0)) hΦ).fderiv
  have hp (V : D → D) : along (HarmonicResidual.liftDirection V) (fullPhase carrierData n) (x, 0) =
      along V (carrierData.phase n) x := by
    simp only [along, hF, _root_.add_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply]
    change (fderiv ℝ (carrierData.phase n) x) (V x) +
      ((carrierData.angularFrequency n : ℝ) / carrierData.frequency n) * 0 = _
    ring
  have hθ : along HarmonicResidual.angularDirection (fullPhase carrierData n) (x, 0) =
      (carrierData.angularFrequency n : ℝ) / carrierData.frequency n := by
    simp only [along, hF, _root_.add_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply]
    change (fderiv ℝ (carrierData.phase n) x) 0 +
      ((carrierData.angularFrequency n : ℝ) / carrierData.frequency n) * 1 = _
    simp
  have hd (V : D → D) (j : Fin 3) := along_fst V (p := (x, 0)) (hb j)
  simp only [sameCoefficient, strippedTransport, liftedGeometry, slowGeometry, normalDot,
    phaseNormal]
  change orderedKernel _ _ _ _ _ _ _ _ _ =
    a n x 0 * along (HarmonicResidual.liftDirection _) (fun p ↦ b n p.1 i) (x, 0) +
    (a n x 1 / (c.operators.radius x : ℂ)) * angularGenerator (b n x) i +
    a n x 2 * along (HarmonicResidual.liftDirection _) (fun p ↦ b n p.1 i) (x, 0) +
    phaseFactor (carrierData.frequency n * (l : ℝ)) *
      (normalDot (phaseNormal (fun p ↦ c.operators.radius p.1)
        (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).radial)
        HarmonicResidual.angularDirection
        (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).axial)
        (fullPhase carrierData n) (x, 0)) (a n x)) * b n x i
  simp only [normalDot, phaseNormal, hp, hθ, hd, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, orderedKernel, derivativeCoefficient, HarmonicResidual.contextFrame,
    phaseFactor, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast, Int.cast_mul]
  have hkc : (carrierData.frequency n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hrc : (c.operators.radius x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR x hx).ne'
  field_simp ; ring

/-- Oscillatory input blocks have no stored velocity at harmonic zero. -/
def ZeroMode (b : CorrectionState.HarmonicBlock D) : Prop :=
  ∀ n i, b.velocity n i 0 = 0

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- A block without zeroth harmonic has zero amplitude at harmonic zero. -/
theorem amplitude_zero {b : CorrectionState.HarmonicBlock D} (hb : ZeroMode b) (n : ℕ) :
    amplitude b 0 n = 0 := by
  ext x i
  have hzero := hb n i
  simp [amplitude, blockAmplitude, HarmonicResidual.realCoefficients_apply, hzero]

/-- The ordered kernel vanishes when the advecting amplitude vanishes. -/
theorem orderedKernel_zero_left (g : HarmonicResidual.Frame D) (k : ℝ) (Φ : D → ℝ)
    (kp l : ℤ) (b : D → ComplexVector) (x : D) (i : Fin 3) :
    orderedKernel g k Φ kp l 0 b x i = 0 := by
  simp [orderedKernel]

/-- The ordered kernel vanishes when the advected amplitude vanishes. -/
theorem orderedKernel_zero_right (g : HarmonicResidual.Frame D) (k : ℝ) (Φ : D → ℝ)
    (kp l : ℤ) (a : D → ComplexVector) (x : D) (i : Fin 3) :
    orderedKernel g k Φ kp l a 0 x i = 0 := by
  simp only [orderedKernel, Pi.zero_apply, mul_zero]
  fin_cases i <;> simp [angularGenerator, derivativeCoefficient, along]

/-- A common finite range is fixed for the whole family, not chosen anew on
each band. This is the finiteness needed by the uniform class estimates. -/
noncomputable def harmonicRange (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- A band-limited coefficient is supported in the harmonic range. -/
theorem band_support_range {a : Coefficients D} {N : ℕ} (ha : BandLimited a N) :
    a.support ⊆ harmonicRange N := by
  intro j hj
  have hh := ha j hj
  simp only [harmonicRange, Finset.mem_Icc]
  omega

/-- Transport of harmonic coefficients is a finite convolution of ordered kernels. -/
theorem transport_convolution (g : HarmonicResidual.Frame D) (k : ℝ) (Φ : D → ℝ)
    (kp : ℤ) (a b : HarmonicResidual.VectorCoefficients D) (K : Finset ℤ)
    (ha : ∀ i, (a i).support ⊆ K) (m : ℤ) (x : D) (i : Fin 3) :
    HarmonicResidual.transport g k Φ kp a b i m x =
      ∑ j ∈ K, orderedKernel g k Φ kp (m - j)
        (fun y r ↦ a r j y) (fun y r ↦ b r (m - j) y) x i := by
  have hK (a b : Coefficients D) (ha : a.support ⊆ K) :
      (a * b) m x = ∑ j ∈ K, a j x * b (m - j) x := by
    rw [convolution_apply]
    exact Finset.sum_subset ha fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.mp hj]
  simp only [HarmonicResidual.transport, coeff_add]
  rw [mul_assoc, hK _ _ (ha 0), hK _ _ (ha 1), hK _ _ (ha 2),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [orderedKernel, constant_mul, coeff_add, angularDifferentiate_apply,
    differentiate_apply, rotate_apply, div_eq_mul_inv]
  ring

/-- Coefficients evaluated using the original label's carrier. -/
noncomputable def withCarrier (carrierData b : CorrectionState.HarmonicBlock D) :
    CorrectionState.HarmonicBlock D where
  velocity := b.velocity
  pressure := b.pressure
  frequency := carrierData.frequency
  phase := carrierData.phase
  angularFrequency := carrierData.angularFrequency

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Block amplitudes add. -/
theorem blockAmplitude_addBlock (a b : CorrectionState.HarmonicBlock D) (n : ℕ) :
    blockAmplitude (addBlock a b) n = blockAmplitude a n + blockAmplitude b n := by
  funext i
  exact realCoefficients_add _ _

/-- Transport of block `b` by block `a` with the carrier of `carrierData`. -/
noncomputable def blockTransport (c : CorrectionState.Context D)
    (carrierData a b : CorrectionState.HarmonicBlock D) : HarmonicResidual.BlockCoefficients D :=
  fun n ↦ HarmonicResidual.transport (HarmonicResidual.contextFrame c n)
    (carrierData.frequency n) (carrierData.phase n) (carrierData.angularFrequency n)
    (blockAmplitude a n) (blockAmplitude b n)

/-- The three quadratic terms introduced by adding the wave block `b` to `a`. -/
noncomputable def nonlinearCoefficients (c : CorrectionState.Context D)
    (a b : CorrectionState.HarmonicBlock D) : HarmonicResidual.BlockCoefficients D :=
  blockTransport c a a b + blockTransport c a b a + blockTransport c a b b

/-! ## Identification with the differentiated residual -/

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Fields that agree in the angle have the same coefficients, since `kp ≠ 0`. -/
theorem coefficient_eq_of_field_eq_at (a b : Coefficients D) (k : ℝ) (Φ : D → ℝ)
    {kp : ℤ} (hkp : kp ≠ 0) (j : ℤ) (x : D)
    (he : ∀ θ, field a k Φ kp (x, θ) = field b k Φ kp (x, θ)) : a j x = b j x := by
  rw [← HarmonicResidual.extract_field a k Φ hkp j x,
    ← HarmonicResidual.extract_field b k Φ hkp j x]
  simp only [HarmonicResidual.extract, he]


/-- The coefficient identity is extracted from the proved product rules for
the cylindrical differential operators. -/
private theorem nonlinear_update_coefficients {U : Set D} (hU : IsOpen U)
    (g : HarmonicResidual.Frame D) (hr : ContDiffOn ℝ ∞ g.radial U)
    (hz : ContDiffOn ℝ ∞ g.axial U) (k : ℝ) {Φ : D → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ U) {kp : ℤ} (hkp : kp ≠ 0)
    (B a b : HarmonicResidual.VectorCoefficients D) (p q : Coefficients D)
    (hB : ∀ i, HarmonicResidual.SmoothCoefficients U (B i))
    (ha : ∀ i, HarmonicResidual.SmoothCoefficients U (a i))
    (hb : ∀ i, HarmonicResidual.SmoothCoefficients U (b i))
    (hp : HarmonicResidual.SmoothCoefficients U p) (hq : HarmonicResidual.SmoothCoefficients U q)
    {x : D} (hx : x ∈ U) (j : ℤ) (i : Fin 3) :
    HarmonicResidual.nonlinearResidual g k Φ kp B (a + b) (p + q) i j x -
      HarmonicResidual.nonlinearResidual g k Φ kp B a p i j x =
      HarmonicResidual.linearResidual g k Φ kp B b q i j x +
        HarmonicResidual.transport g k Φ kp a b i j x +
        HarmonicResidual.transport g k Φ kp b a i j x +
        HarmonicResidual.transport g k Φ kp b b i j x := by
  change (HarmonicResidual.nonlinearResidual g k Φ kp B (a + b) (p + q) i -
    HarmonicResidual.nonlinearResidual g k Φ kp B a p i) j x =
    (HarmonicResidual.linearResidual g k Φ kp B b q i +
      HarmonicResidual.transport g k Φ kp a b i +
      HarmonicResidual.transport g k Φ kp b a i +
      HarmonicResidual.transport g k Φ kp b b i) j x
  apply coefficient_eq_of_field_eq_at _ _ k Φ hkp j x
  intro θ
  have hxθ : (x, θ) ∈ HarmonicResidual.liftDomain U := ⟨hx, trivial⟩
  have hnew := HarmonicResidual.field_nonlinearResidual hU g hr hz (a := a + b) hB
    (fun r ↦ (ha r).add (hb r)) (hp.add hq) hΦ k kp hxθ
  have hold := HarmonicResidual.field_nonlinearResidual hU g hr hz hB ha hp hΦ k kp hxθ
  have hlin := HarmonicResidual.field_linearResidual hU g hr hz hB hb hq hΦ k kp hxθ
  have hab := HarmonicResidual.field_transport hU g a hb hΦ k kp hxθ
  have hba := HarmonicResidual.field_transport hU g b ha hΦ k kp hxθ
  have hbb := HarmonicResidual.field_transport hU g b hb hΦ k kp hxθ
  have hva : HarmonicResidual.vectorField (a + b) k Φ kp =
      HarmonicResidual.vectorField a k Φ kp + HarmonicResidual.vectorField b k Φ kp := by
    ext p i
    exact HarmonicResidual.field_add (a i) (b i) k Φ kp p
  have hsa : field (p + q) k Φ kp = field p k Φ kp + field q k Φ kp :=
    funext (HarmonicResidual.field_add p q k Φ kp)
  simp only [HarmonicResidual.field_sub, HarmonicResidual.field_add]
  change (HarmonicResidual.vectorField _ k Φ kp (x, θ)) i -
    (HarmonicResidual.vectorField _ k Φ kp (x, θ)) i =
    (HarmonicResidual.vectorField _ k Φ kp (x, θ)) i +
    (HarmonicResidual.vectorField _ k Φ kp (x, θ)) i +
    (HarmonicResidual.vectorField _ k Φ kp (x, θ)) i +
    (HarmonicResidual.vectorField _ k Φ kp (x, θ)) i
  rw [hnew, hold, hlin, hab, hba, hbb, hva, hsa]
  have he := HarmonicResidual.Pointwise.nonlinearResidual_add_sub
    (Vθ := HarmonicResidual.angularDirection)
    (HarmonicResidual.liftDomain_open hU) g.viscosity (fun y ↦ g.radius y.1)
    (HarmonicResidual.liftDirection g.time) (HarmonicResidual.liftDirection_smooth hr)
    contDiffOn_const (HarmonicResidual.liftDirection_smooth hz)
    (HarmonicResidual.vectorField B k Φ kp) (HarmonicResidual.vectorField a k Φ kp)
    (HarmonicResidual.vectorField b k Φ kp) (field p k Φ kp) (field q k Φ kp)
    (fun r ↦ HarmonicResidual.field_smoothOn (ha r) hΦ k kp)
    (fun r ↦ HarmonicResidual.field_smoothOn (hb r) hΦ k kp)
    (HarmonicResidual.field_smoothOn hp hΦ k kp) (HarmonicResidual.field_smoothOn hq hΦ k kp) hxθ
  exact congrFun he i

/-- The linear residual of the new block about the base flow, in the carrier of `carrierData`. -/
noncomputable def linearCoefficients (c : CorrectionState.Context D)
    (carrierData b : CorrectionState.HarmonicBlock D) : HarmonicResidual.BlockCoefficients D :=
  fun n ↦ HarmonicResidual.linearResidual (HarmonicResidual.contextFrame c n)
    (carrierData.frequency n) (carrierData.phase n) (carrierData.angularFrequency n)
    (HarmonicResidual.constantVector (HarmonicResidual.contextBase c n))
    (blockAmplitude b n) (HarmonicResidual.realCoefficients (b.pressure n))

/-- The mean cross term and the quadratic terms of a wave update. -/
noncomputable def interactionCoefficients (c : CorrectionState.Context D)
    (u : CorrectionState.State D) (a b : CorrectionState.HarmonicBlock D) :
    HarmonicResidual.BlockCoefficients D :=
  meanCross c u.mean (withCarrier a b) + nonlinearCoefficients c a b

/-- The nonconstant real part of the interaction coefficients, as a pressure-free block. -/
noncomputable def interactionBlock (c : CorrectionState.Context D) (u : CorrectionState.State D)
    (a b : CorrectionState.HarmonicBlock D) : CorrectionState.HarmonicBlock D where
  velocity := fun n i ↦ HarmonicResidual.nonconstant
    (HarmonicResidual.realCoefficients (interactionCoefficients c u a b n i))
  pressure := fun _ ↦ 0
  frequency := a.frequency
  phase := a.phase
  angularFrequency := a.angularFrequency

/-- The nonconstant real part of the linear residual minus the prescribed good part. -/
noncomputable def linearGoodBlock (c : CorrectionState.Context D)
    (a b : CorrectionState.HarmonicBlock D) (g : HarmonicResidual.BlockCoefficients D) :
    CorrectionState.HarmonicBlock D where
  velocity := fun n i ↦ HarmonicResidual.nonconstant
    (HarmonicResidual.realCoefficients (linearCoefficients c a b n i - g n i))
  pressure := fun _ ↦ 0
  frequency := a.frequency
  phase := a.phase
  angularFrequency := a.angularFrequency

/-- A wave update changes the residual block by the linear good block plus the interaction block.
Adding the mean `M` and the wave `b` changes the nonlinear residual by the linear residual of `b`,
the cross advections of `M` with `b` and the three quadratic terms. The axisymmetric alias change
lives in the zeroth harmonic, which the residual block removes. -/
theorem residualBlock_wave_update_split {U : Set D} (hU : IsOpen U)
    (c : CorrectionState.Context D) (u₀ u₁ : CorrectionState.State D) (he : u₁.mean = u₀.mean)
    (a b : CorrectionState.HarmonicBlock D) (G g A₀ A₁ : HarmonicResidual.BlockCoefficients D)
    (hA : ∀ n i, BandLimited (A₁ n i - A₀ n i) 0)
    (n : ℕ) (hr : ContDiffOn ℝ ∞ (HarmonicResidual.contextFrame c n).radial U)
    (hΦ : ContDiffOn ℝ ∞ (a.phase n) U) (hkp : a.angularFrequency n ≠ 0)
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ HarmonicResidual.contextBase c n y i) U)
    (hM : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ HarmonicResidual.stateMean u₀ n y i) U)
    (ha : ∀ i, HarmonicResidual.SmoothCoefficients U (a.velocity n i))
    (hb : ∀ i, HarmonicResidual.SmoothCoefficients U (b.velocity n i))
    (hp : HarmonicResidual.SmoothCoefficients U (a.pressure n))
    (hq : HarmonicResidual.SmoothCoefficients U (b.pressure n))
    {x : D} (hx : x ∈ U) (j : ℤ) (i : Fin 3) :
    (HarmonicResidual.residualBlock c u₁ (addBlock a b) (G + g) A₁).velocity n i j x -
      (HarmonicResidual.residualBlock c u₀ a G A₀).velocity n i j x =
      (linearGoodBlock c a b g).velocity n i j x +
        (interactionBlock c u₀ a b).velocity n i j x := by
  have hz : ContDiffOn ℝ ∞ (HarmonicResidual.contextFrame c n).axial U := by
    fun_prop [HarmonicResidual.contextFrame]
  by_cases hj : j = 0
  · subst j
    simp [HarmonicResidual.residualBlock_zero_mode, linearGoodBlock, interactionBlock,
      HarmonicResidual.nonconstant]
  have hstate : HarmonicResidual.stateMean u₁ n = HarmonicResidual.stateMean u₀ n := by
    change tripleField u₁.mean n = tripleField u₀.mean n
    rw [he]
  let N₀ := HarmonicResidual.nonlinearResidual (HarmonicResidual.contextFrame c n)
    (a.frequency n) (a.phase n) (a.angularFrequency n)
    (HarmonicResidual.constantVector
      (HarmonicResidual.contextBase c n + HarmonicResidual.stateMean u₀ n))
    (blockAmplitude a n) (HarmonicResidual.realCoefficients (a.pressure n))
  let N₁ := HarmonicResidual.nonlinearResidual (HarmonicResidual.contextFrame c n)
    (a.frequency n) (a.phase n) (a.angularFrequency n)
    (HarmonicResidual.constantVector
      (HarmonicResidual.contextBase c n + HarmonicResidual.stateMean u₀ n))
    (blockAmplitude a n + blockAmplitude b n)
    (HarmonicResidual.realCoefficients (a.pressure n) +
      HarmonicResidual.realCoefficients (b.pressure n))
  have hd (m : ℤ) : N₁ i m x - N₀ i m x =
      linearCoefficients c a b n i m x + interactionCoefficients c u₀ a b n i m x := by
    have hn := nonlinear_update_coefficients hU (HarmonicResidual.contextFrame c n) hr hz
      (a.frequency n) hΦ hkp (HarmonicResidual.constantVector
        (HarmonicResidual.contextBase c n + HarmonicResidual.stateMean u₀ n))
      (blockAmplitude a n) (blockAmplitude b n) (HarmonicResidual.realCoefficients (a.pressure n))
      (HarmonicResidual.realCoefficients (b.pressure n))
      (fun r ↦ HarmonicResidual.smoothCoefficients_constant ((hB r).add (hM r)))
      (fun r ↦ (ha r).realCoefficients) (fun r ↦ (hb r).realCoefficients)
      hp.realCoefficients hq.realCoefficients hx m i
    have hdB := ((hB i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdM := ((hM i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have ht : tripleField u₀.mean n = HarmonicResidual.stateMean u₀ n := rfl
    change N₁ i m x - N₀ i m x = _ at hn
    rw [hn]
    simp only [ht, blockAmplitude, linearCoefficients, interactionCoefficients, meanCross,
      withCarrier, nonlinearCoefficients, blockTransport, crossCoefficients,
      HarmonicResidual.linearResidual,
      Pi.add_apply, coeff_add, coeff_sub, transport_constant_left, transport_constant_right,
      along_add _ hdB hdM, HarmonicResidual.Pointwise.angularGenerator_add]
    ring
  have hX (m : ℤ) (hm : m ≠ 0) : ((N₁ i - (G n i + g n i) - A₁ n i) - (N₀ i - G n i - A₀ n i)) m x =
      (linearCoefficients c a b n i - g n i + interactionCoefficients c u₀ a b n i) m x := by
    have hz := congrFun (band_zero_coefficient (hA n i) hm) x
    simp only [coeff_sub, coeff_add, Pi.zero_apply] at hz ⊢
    linear_combination hd m - hz
  change HarmonicResidual.nonconstant _ j x - HarmonicResidual.nonconstant _ j x =
    HarmonicResidual.nonconstant _ j x + HarmonicResidual.nonconstant _ j x
  simp only [nonconstant_apply_of_ne _ hj, HarmonicResidual.LabelData.residualCoefficients,
    HarmonicResidual.ofBlock, addBlock, realCoefficients_add, hstate]
  change HarmonicResidual.realCoefficients (N₁ i - (G n i + g n i) - A₁ n i) j x -
    HarmonicResidual.realCoefficients (N₀ i - G n i - A₀ n i) j x = _
  rw [← coeff_sub, ← HarmonicResidual.realCoefficients_sub, ← coeff_add, ← realCoefficients_add]
  simp only [HarmonicResidual.realCoefficients_apply, hX j hj, hX (-j) (neg_ne_zero.mpr hj)]

/-! ## Extracting the divergence condition -/

/-- The coefficients of the cylindrical divergence `D_r a_r + R⁻¹ a_r + R⁻¹ ∂_θ a_θ + D_z a_z`. -/
noncomputable def divergenceCoefficients (g : HarmonicResidual.Frame D)
    (k : ℝ) (Φ : D → ℝ) (kp : ℤ) (a : HarmonicResidual.VectorCoefficients D) : Coefficients D :=
  differentiate g.radial k Φ (a 0) +
    constantCoefficient (fun x ↦ ((g.radius x)⁻¹ : ℝ) : D → ℂ) * a 0 +
    constantCoefficient (fun x ↦ ((g.radius x)⁻¹ : ℝ) : D → ℂ) * angularDifferentiate kp (a 1) +
    differentiate g.axial k Φ (a 2)

/-- The divergence coefficients evaluate to the cylindrical divergence of the field. -/
theorem field_divergenceCoefficients {U : Set D} (hU : IsOpen U)
    (g : HarmonicResidual.Frame D) (k : ℝ) {Φ : D → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (kp : ℤ) (a : HarmonicResidual.VectorCoefficients D)
    (ha : ∀ i, HarmonicResidual.SmoothCoefficients U (a i))
    {p : D × ℝ} (hp : p ∈ HarmonicResidual.liftDomain U) :
    field (divergenceCoefficients g k Φ kp a) k Φ kp p =
      cylindricalDivergence (fun y ↦ g.radius y.1) (HarmonicResidual.liftDirection g.radial)
        HarmonicResidual.angularDirection (HarmonicResidual.liftDirection g.axial)
        (HarmonicResidual.vectorField a k Φ kp) p := by
  simp only [divergenceCoefficients, HarmonicResidual.field_add, field_mul,
    HarmonicResidual.field_constant,
    HarmonicResidual.field_differentiate hU (ha 0) hΦ g.radial k kp hp,
    HarmonicResidual.field_differentiate hU (ha 2) hΦ g.axial k kp hp,
    HarmonicResidual.field_angularDifferentiate hU (ha 1) hΦ k kp hp,
    cylindricalDivergence, HarmonicResidual.vectorField, Complex.real_smul]

/-- The divergence of one harmonic stays in that harmonic. -/
theorem divergenceCoefficients_single (g : HarmonicResidual.Frame D)
    (k : ℝ) (Φ : D → ℝ) (kp : ℤ) (a : HarmonicResidual.VectorCoefficients D) (j : ℤ) :
    divergenceCoefficients g k Φ kp (fun i ↦ AddMonoidAlgebra.single j (a i j)) =
      AddMonoidAlgebra.single j (divergenceCoefficients g k Φ kp a j) := by
  ext m x
  by_cases hm : m = j
  · subst m
    simp [divergenceCoefficients, constantCoefficient, -LaurentPolynomial.single_eq_C_mul_T]
  · simp [divergenceCoefficients, constantCoefficient, hm,
      derivativeCoefficient, along, -LaurentPolynomial.single_eq_C_mul_T]

/-- A single smooth harmonic has smooth coefficients. -/
theorem smoothCoefficients_single {U : Set D} {f : D → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (j : ℤ) :
    HarmonicResidual.SmoothCoefficients U (AddMonoidAlgebra.single j f) := by
  intro l
  change ContDiffOn ℝ ∞ ((Finsupp.single j f) l) U
  by_cases hl : l = j
  · subst l
    simpa only [Finsupp.single_eq_same] using hf
  · rw [Finsupp.single_eq_of_ne hl]
    exact contDiffOn_const

/-- A divergence-free block is divergence free harmonic by harmonic. -/
theorem modeSolenoidal_of_full {s : StripData D} (c : CorrectionState.Context D)
    (b : CorrectionState.HarmonicBlock D)
    (hΦ : ∀ n, ContDiffOn ℝ ∞ (b.phase n) s.domain)
    (hkp : ∀ n, b.angularFrequency n ≠ 0)
    (hb : ∀ n i, HarmonicResidual.SmoothCoefficients s.domain (b.velocity n i))
    (hdiv : ∀ n p, p.1 ∈ s.domain →
      cylindricalDivergence (fun q ↦ c.operators.radius q.1)
        (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).radial)
        HarmonicResidual.angularDirection
        (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).axial)
        (fun q i ↦ (b.oscillation n q i : ℂ)) p = 0) : ModeSolenoidal s c b := by
  intro j _ n p hp
  have hp' : p ∈ HarmonicResidual.liftDomain s.domain := ⟨hp, trivial⟩
  have hb' i := (hb n i).realCoefficients
  have hfield : HarmonicResidual.vectorField (blockAmplitude b n)
      (b.frequency n) (b.phase n) (b.angularFrequency n) =
        fun q i ↦ (b.oscillation n q i : ℂ) := by
    ext q i
    exact HarmonicResidual.field_realCoefficients _ _ _ _ _
  have hz : divergenceCoefficients (HarmonicResidual.contextFrame c n)
      (b.frequency n) (b.phase n) (b.angularFrequency n) (blockAmplitude b n) j p.1 = 0 := by
    have he := coefficient_eq_of_field_eq_at
      (divergenceCoefficients (HarmonicResidual.contextFrame c n)
        (b.frequency n) (b.phase n) (b.angularFrequency n) (blockAmplitude b n))
      0 (b.frequency n) (b.phase n) (hkp n) j p.1
    apply he
    intro θ
    rw [field_divergenceCoefficients s.isOpen_domain (HarmonicResidual.contextFrame c n)
        (b.frequency n) (hΦ n) (b.angularFrequency n) (blockAmplitude b n) hb'
        (p := (p.1, θ)) ⟨hp, trivial⟩,
      hfield, HarmonicResidual.field_zero]
    exact hdiv n (p.1, θ) hp
  change cylindricalDivergence (fun q ↦ (HarmonicResidual.contextFrame c n).radius q.1)
    (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).radial)
    HarmonicResidual.angularDirection
    (HarmonicResidual.liftDirection (HarmonicResidual.contextFrame c n).axial)
    (HarmonicResidual.vectorField
      (fun i ↦ AddMonoidAlgebra.single j (blockAmplitude b n i j))
      (b.frequency n) (b.phase n) (b.angularFrequency n)) p = 0
  rw [← field_divergenceCoefficients s.isOpen_domain (HarmonicResidual.contextFrame c n)
      (b.frequency n) (hΦ n) (b.angularFrequency n)
      (fun i ↦ AddMonoidAlgebra.single j (blockAmplitude b n i j))
      (fun i ↦ smoothCoefficients_single (hb' i j) j) hp', divergenceCoefficients_single]
  simp only [field, evaluate_single, hz, zero_mul]

/-- Wave bounds without a zeroth harmonic give smooth coefficients. -/
theorem waveBounds_smooth {s : StripData D} {P : ℕ → D → ℝ} {α : ℝ}
    {b : CorrectionState.HarmonicBlock D} (hb : b.WaveBounds s P α) (h0 : ZeroMode b)
    (n : ℕ) (i : Fin 3) : HarmonicResidual.SmoothCoefficients s.domain (b.velocity n i) := by
  intro j
  by_cases hj : j = 0
  · subst j
    rw [h0 n i]
    exact contDiffOn_const
  exact (hb i j hj).smooth n

/-! ## Finite harmonic values, realness, and label reconstruction -/

end NavierStokes.HarmonicWaveInteraction
