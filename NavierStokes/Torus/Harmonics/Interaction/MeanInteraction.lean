/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.Harmonics.Residual.Basic
import NavierStokes.Waves.Bounds.Interaction

/-!
# Harmonic residual changes under a mean increment

The wave and its pressure are held fixed while the mean velocity changes by an increment `m`.
The coefficients are those of the differential residual in `HarmonicResidual`, and excluded errors
are kept as separate additive differences. Adding `m` changes the nonlinear residual by the two
cross advections of `m` with the wave, harmonic by harmonic. The cross term splits into a slow
mean-wave coefficient and an angular carrier term; with frequencies of order `-1/2` both lose one
half, so a mean of order `H` and a wave of order `α` produce a wave of order `α + H - 1/2`, in the
spirit of the product rule `M_α W_β ⊂ W_{α+β}` of (6.30). An axisymmetric alias change affects only
the zeroth harmonic and cancels in the nonzero harmonics.

## Main definitions

* `crossCoefficients`: the two cross advections at coefficient level.
* `meanCross`: the cross advections of the mean increment with a harmonic block.
* `angularCarrierTerm`: the angular phase part of the cross term.

## Main results

* `meanCross_eq`: the cross term splits into the slow mean-wave coefficient and the angular
  carrier term.
* `residualBlock_axisymmetric_alias_update`: the change of the nonzero harmonics of the residual
  block under a mean increment.
-/

noncomputable section

namespace NavierStokes.HarmonicMeanInteraction

open Set Filter Function HarmonicCalculus HarmonicFields WeightedClasses
open WaveInteractionBounds
open scoped Topology ContDiff BigOperators ComplexConjugate

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Coefficients of a sum. -/
@[simp] theorem coeff_add (a b : Coefficients D) (j : ℤ) (x : D) :
    (a + b) j x = a j x + b j x := rfl

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Coefficients of a difference. -/
@[simp] theorem coeff_sub (a b : Coefficients D) (j : ℤ) (x : D) :
    (a - b) j x = a j x - b j x := rfl

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Multiplying by a constant coefficient scales every harmonic. -/
@[simp] theorem constant_mul (f : D → ℂ) (a : Coefficients D) (j : ℤ) (x : D) :
    (constantCoefficient f * a) j x = f x * a j x := by
  rw [constantCoefficient, AddMonoidAlgebra.coeff_single_zero_mul]
  rfl

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The frame rotation acts on each harmonic by the angular generator. -/
theorem rotate_apply (a : HarmonicResidual.VectorCoefficients D) (j : ℤ) (x : D) (i : Fin 3) :
    HarmonicResidual.rotate a i j x = angularGenerator (fun l ↦ a l j x) i := by
  fin_cases i <;> rfl

/-- Transport by a mean vector acting on a wave, harmonic by harmonic. -/
theorem transport_constant_left (g : HarmonicResidual.Frame D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
    (m : D → ComplexVector) (a : HarmonicResidual.VectorCoefficients D) (j : ℤ) (x : D)
    (i : Fin 3) :
    HarmonicResidual.transport g k Φ kp (HarmonicResidual.constantVector m) a i j x =
      m x 0 * derivativeCoefficient g.radial k Φ j (a i j) x +
      (m x 1 / (g.radius x : ℂ)) *
        ((((j * kp : ℤ) : ℂ) * Complex.I) * a i j x + angularGenerator (fun l ↦ a l j x) i) +
      m x 2 * derivativeCoefficient g.axial k Φ j (a i j) x := by
  have hcc (f g : D → ℂ) : constantCoefficient f * constantCoefficient g =
      constantCoefficient (fun x ↦ f x * g x) := by
    ext j x
    rw [constant_mul]
    by_cases hj : j = 0 <;> simp [constantCoefficient, hj]
  simp only [HarmonicResidual.transport, HarmonicResidual.constantVector, coeff_add, constant_mul,
    hcc, angularDifferentiate_apply, differentiate_apply, rotate_apply, div_eq_mul_inv]

/-- Transport of a mean vector by a wave, harmonic by harmonic. -/
theorem transport_constant_right (g : HarmonicResidual.Frame D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
    (a : HarmonicResidual.VectorCoefficients D) (m : D → ComplexVector) (j : ℤ) (x : D)
    (i : Fin 3) :
    HarmonicResidual.transport g k Φ kp a (HarmonicResidual.constantVector m) i j x =
      a 0 j x * along g.radial (fun y ↦ m y i) x +
      (a 1 j x / (g.radius x : ℂ)) * angularGenerator (m x) i +
      a 2 j x * along g.axial (fun y ↦ m y i) x := by
  have hmul (a : Coefficients D) (f : D → ℂ) : (a * constantCoefficient f) j x = a j x * f x := by
    rw [constantCoefficient, AddMonoidAlgebra.coeff_mul_single_zero]
    rfl
  have hd (V : D → D) (f : D → ℂ) :
      differentiate V k Φ (constantCoefficient f) = constantCoefficient (along V f) := by
    ext j x
    by_cases hj : j = 0
    · subst j
      simp [differentiate_apply, derivativeCoefficient, constantCoefficient, phaseFactor]
    · simp [differentiate_apply, derivativeCoefficient_zero, constantCoefficient, hj]
  have hθ (f : D → ℂ) : angularDifferentiate kp (constantCoefficient f) = 0 := by
    ext j x
    by_cases hj : j = 0
    · subst j
      simp [angularDifferentiate_apply]
    · simp [angularDifferentiate_apply, constantCoefficient, hj]
  have hrot : HarmonicResidual.rotate (HarmonicResidual.constantVector m) i =
      constantCoefficient (fun x ↦ angularGenerator (m x) i) := by
    ext j x
    fin_cases i <;>
      simp [HarmonicResidual.rotate, HarmonicResidual.constantVector, angularGenerator,
        constantCoefficient] <;> split_ifs <;> simp
  simp only [HarmonicResidual.transport, HarmonicResidual.constantVector, coeff_add, hd, hmul, hθ,
    zero_add, hrot, div_eq_mul_inv]

/-- The two cross advections at coefficient level, before any zero-mode deletion. -/
noncomputable def crossCoefficients (g : HarmonicResidual.Frame D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
    (m : D → ComplexVector) (a : HarmonicResidual.VectorCoefficients D) :
    HarmonicResidual.VectorCoefficients D := fun i ↦
  HarmonicResidual.transport g k Φ kp (HarmonicResidual.constantVector m) a i +
    HarmonicResidual.transport g k Φ kp a (HarmonicResidual.constantVector m) i

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Real projection is additive. -/
theorem realCoefficients_add (a b : Coefficients D) :
    HarmonicResidual.realCoefficients (a + b) =
      HarmonicResidual.realCoefficients a + HarmonicResidual.realCoefficients b := by
  ext j x
  simp only [HarmonicResidual.realCoefficients_apply, coeff_add, map_add]
  ring

/-- The mean increment as a complex vector `(u_r, u_θ, u_z)`. -/
noncomputable def tripleField (h : MeanIncrementBounds.Triple D) (n : ℕ) (x : D) : ComplexVector :=
  ![(h.radial n x : ℂ), (h.angular n x : ℂ), (h.axial n x : ℂ)]

/-- The real-projected velocity coefficients of a harmonic block. -/
noncomputable def blockAmplitude (b : CorrectionState.HarmonicBlock D) (n : ℕ) :
    HarmonicResidual.VectorCoefficients D :=
  fun i ↦ HarmonicResidual.realCoefficients (b.velocity n i)

/-- The cross advections of the mean increment with a harmonic block. -/
noncomputable def meanCross (c : CorrectionState.Context D) (h : MeanIncrementBounds.Triple D)
    (b : CorrectionState.HarmonicBlock D) (n : ℕ) : HarmonicResidual.VectorCoefficients D :=
  crossCoefficients (HarmonicResidual.contextFrame c n) (b.frequency n) (b.phase n)
    (b.angularFrequency n) (tripleField h n) (blockAmplitude b n)

/-! ## Bounds on the original coefficient domain -/

/-- The slow coefficient geometry, with zero angular direction field. The angular carrier is
accounted for separately by `angularCarrierTerm`. -/
noncomputable def slowGeometry {s : StripData D} {κ : ℝ} (c : CorrectionState.Context D)
    (ho : MeanIncrementBounds.OperatorBounds s c.operators κ)
    (hR : ∀ x ∈ s.domain, 0 < c.operators.radius x) : Geometry s κ where
  radius := fun _ ↦ c.operators.radius
  radial := fun n ↦ (HarmonicResidual.contextFrame c n).radial
  angular := fun _ _ ↦ 0
  axial := fun n ↦ (HarmonicResidual.contextFrame c n).axial
  radius_pos := fun _ x hx ↦ hR x hx
  radial_class := by
    convert! graph_vector_class ho.kappa_nonneg ho.radialFrequency ho.radialProfile
      c.operators.eR c.operators.vR using 1
    ext n x
    simp [HarmonicResidual.contextFrame, smul_smul]
  axial_class := by
    simpa only [HarmonicResidual.contextFrame, ho.epsilon_eq] using
      axial_vector_class s c.operators.eZ
  inverse_radius_class := ho.invRadius

/-- The phase normal in the slow geometry. -/
noncomputable def slowNormal {s : StripData D} {κ : ℝ} (c : CorrectionState.Context D)
    (ho : MeanIncrementBounds.OperatorBounds s c.operators κ)
    (hR : ∀ x ∈ s.domain, 0 < c.operators.radius x) (Φ : ℕ → D → ℝ) (n : ℕ) (x : D) :
    ℝ^3 :=
  phaseNormal ((slowGeometry c ho hR).radius n) ((slowGeometry c ho hR).radial n)
    ((slowGeometry c ho hR).angular n) ((slowGeometry c ho hR).axial n) (Φ n) x

/-- The increment of order `H` gives a mean vector of order `H`. -/
theorem tripleField_bound {s : StripData D} {H : ℝ} {h : MeanIncrementBounds.Triple D}
    (hh : MeanIncrementBounds.IncrementBounds s H h) : MeanVector s H (tripleField h) := by
  refine ⟨?_, ?_, ?_⟩
  · exact hh.radial.map Complex.ofRealCLM
  · exact hh.angular.map Complex.ofRealCLM
  · exact hh.axial.map Complex.ofRealCLM

/-- The nonzero harmonics of a wave block are wave vectors of the same order. -/
theorem blockAmplitude_class {s : StripData D} {P : ℕ → D → ℝ} {α : ℝ}
    {b : CorrectionState.HarmonicBlock D} (hb : b.WaveBounds s P α) {j : ℤ} (hj : j ≠ 0) :
    WaveVector s P α (fun n x i ↦ blockAmplitude b n i j x) := by
  intro i
  apply MemClass.congr (class_const_cmul ((hb i j hj).add (class_conj (hb i (-j)
    (neg_ne_zero.mpr hj)))) ((2 : ℂ)⁻¹))
  intro n x _
  exact (HarmonicResidual.realCoefficients_apply (b.velocity n i) j x).symm

/-- The separate angular phase term has the same carrier loss as the slow phase term. -/
noncomputable def angularCarrierTerm (c : CorrectionState.Context D)
    (b : CorrectionState.HarmonicBlock D) (h : MeanIncrementBounds.Triple D) (j : ℤ)
    (n : ℕ) (x : D) (i : Fin 3) : ℂ :=
  phaseFactor ((b.angularFrequency n : ℝ) * (j : ℝ)) *
    (tripleField h n x 1 / (c.operators.radius x : ℂ)) * blockAmplitude b n i j x

/-- The mean cross term splits into the slow mean-wave coefficient and the angular carrier term. -/
theorem meanCross_eq {s : StripData D} {κ : ℝ} (c : CorrectionState.Context D)
    (ho : MeanIncrementBounds.OperatorBounds s c.operators κ)
    (hR : ∀ x ∈ s.domain, 0 < c.operators.radius x)
    (h : MeanIncrementBounds.Triple D) (b : CorrectionState.HarmonicBlock D)
    (j : ℤ) (n : ℕ) (x : D) (i : Fin 3) :
    meanCross c h b n i j x =
      waveMeanCoefficient (slowGeometry c ho hR) b.phase (fun n ↦ b.frequency n * (j : ℝ))
        (tripleField h) (fun n x i ↦ blockAmplitude b n i j x) n x i +
        angularCarrierTerm c b h j n x i := by
  simp only [meanCross, crossCoefficients, coeff_add, transport_constant_left,
    transport_constant_right, derivativeCoefficient, waveMeanCoefficient, strippedTransport,
    normalDot, phaseNormal,
    slowGeometry, HarmonicResidual.contextFrame, angularCarrierTerm, phaseFactor,
    along, map_zero, zero_mul,
    Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_mul, div_eq_mul_inv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Complex.ofReal_zero, zero_mul, add_zero]
  ring

/-! ## The output residual blocks -/

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Removing the zeroth harmonic does not change the others. -/
theorem nonconstant_apply_of_ne (a : Coefficients D) {j : ℤ} (hj : j ≠ 0) (x : D) :
    HarmonicResidual.nonconstant a j x = a j x := by
  change a.coeff.erase 0 j x = a.coeff j x
  rw [Finsupp.erase_ne hj]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Coefficients of band limit zero vanish at nonzero harmonics. -/
theorem band_zero_coefficient {a : Coefficients D} (ha : BandLimited a 0)
    {j : ℤ} (hj : j ≠ 0) : a j = 0 := by
  have hnj : j ∉ a.support := by
    intro hmem
    exact hj (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (ha j hmem)))
  exact Finsupp.notMem_support_iff.mp hnj

/-- Under a mean increment the nonzero harmonics of the residual block change by the real part
of the two cross advections of the increment with the wave. An axisymmetric alias change has no
effect on them, and the Gaussian field is unchanged, so both cancel without a size assumption. -/
theorem residualBlock_axisymmetric_alias_update
    (c : CorrectionState.Context D) (s₀ s₁ : CorrectionState.State D)
    (h : MeanIncrementBounds.Triple D) (he : s₁.mean = MeanIncrementBounds.updated s₀.mean h)
    (b : CorrectionState.HarmonicBlock D) (G A₀ A₁ : HarmonicResidual.BlockCoefficients D)
    (hA : ∀ n i, BandLimited (A₁ n i - A₀ n i) 0) (n : ℕ) {x : D}
    (hB : ∀ i, DifferentiableAt ℝ (fun y ↦ HarmonicResidual.contextBase c n y i) x)
    (hM : ∀ i, DifferentiableAt ℝ (fun y ↦ HarmonicResidual.stateMean s₀ n y i) x)
    (hh : ∀ i, DifferentiableAt ℝ (fun y ↦ tripleField h n y i) x)
    {j : ℤ} (hj : j ≠ 0) (i : Fin 3) :
    (HarmonicResidual.residualBlock c s₁ b G A₁).velocity n i j x -
      (HarmonicResidual.residualBlock c s₀ b G A₀).velocity n i j x =
      HarmonicResidual.realCoefficients (meanCross c h b n i) j x := by
  have hzj := congrArg (fun f : D → ℂ ↦ f x) (band_zero_coefficient (hA n i) hj)
  have hzn := congrArg (fun f : D → ℂ ↦ f x) (band_zero_coefficient (hA n i) (neg_ne_zero.mpr hj))
  change A₁ n i j x - A₀ n i j x = 0 at hzj
  change A₁ n i (-j) x - A₀ n i (-j) x = 0 at hzn
  trans HarmonicResidual.realCoefficients
    (meanCross c h b n i - (G n i - G n i) - (A₁ n i - A₀ n i)) j x
  swap
  · simp only [sub_self, sub_zero, HarmonicResidual.realCoefficients_apply, coeff_sub, hzj, hzn]
  have hsum : HarmonicResidual.contextBase c n + HarmonicResidual.stateMean s₁ n =
      (HarmonicResidual.contextBase c n + HarmonicResidual.stateMean s₀ n) + tripleField h n := by
    have hm : HarmonicResidual.stateMean s₁ n =
        HarmonicResidual.stateMean s₀ n + tripleField h n := by
      ext y l
      fin_cases l <;>
        simp [HarmonicResidual.stateMean, tripleField, he, MeanIncrementBounds.updated]
    rw [hm]
    abel
  let N₀ := HarmonicResidual.nonlinearResidual (HarmonicResidual.contextFrame c n)
    (b.frequency n) (b.phase n) (b.angularFrequency n)
    (HarmonicResidual.constantVector
      (HarmonicResidual.contextBase c n + HarmonicResidual.stateMean s₀ n))
    (blockAmplitude b n) (HarmonicResidual.realCoefficients (b.pressure n)) i
  let N₁ := HarmonicResidual.nonlinearResidual (HarmonicResidual.contextFrame c n)
    (b.frequency n) (b.phase n) (b.angularFrequency n)
    (HarmonicResidual.constantVector
      ((HarmonicResidual.contextBase c n + HarmonicResidual.stateMean s₀ n) + tripleField h n))
    (blockAmplitude b n) (HarmonicResidual.realCoefficients (b.pressure n)) i
  have hd (l : ℤ) : N₁ l x - N₀ l x = meanCross c h b n i l x := by
    have hBM : ∀ t, DifferentiableAt ℝ (fun y ↦ (HarmonicResidual.contextBase c n +
        HarmonicResidual.stateMean s₀ n) y t) x := fun t ↦ (hB t).add (hM t)
    dsimp only [N₀, N₁]
    generalize HarmonicResidual.contextBase c n + HarmonicResidual.stateMean s₀ n = B at hBM ⊢
    simp only [HarmonicResidual.nonlinearResidual, HarmonicResidual.linearResidual,
      meanCross, crossCoefficients, coeff_add, coeff_sub, transport_constant_left,
      transport_constant_right, Pi.add_apply, along_add _ (hBM i) (hh i),
      HarmonicResidual.Pointwise.angularGenerator_add]
    ring
  change HarmonicResidual.nonconstant _ j x - HarmonicResidual.nonconstant _ j x = _
  simp only [nonconstant_apply_of_ne _ hj, HarmonicResidual.LabelData.residualCoefficients, hsum]
  change HarmonicResidual.realCoefficients (N₁ - G n i - A₁ n i) j x -
    HarmonicResidual.realCoefficients (N₀ - G n i - A₀ n i) j x = _
  rw [← coeff_sub, ← HarmonicResidual.realCoefficients_sub]
  simp only [HarmonicResidual.realCoefficients_apply, coeff_sub, ← hd, map_sub]
  ring

/-- The components of a smooth increment are smooth. -/
theorem tripleField_smooth {U : Set D} {h : MeanIncrementBounds.Triple D}
    (hh : MeanIncrementBounds.SmoothTriple U h) (n : ℕ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun x ↦ tripleField h n x i) U := by
  fin_cases i
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hh.radial n)
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hh.angular n)
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hh.axial n)

end NavierStokes.HarmonicMeanInteraction
