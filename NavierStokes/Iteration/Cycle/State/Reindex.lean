/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Particular.Wave.Bounds
import NavierStokes.Torus.Harmonics.Residual.Basic
import NavierStokes.Mean.Local.LiftedResidual
import CAS.CEGA

/-!
# Isometric reindexing of the correction state

The chart comparisons of Section 8.7 move fields between coordinate
systems related by a linear isometry. Pullback along `e : D ≃ₗᵢ[ℝ] E` sends
fields, harmonic coefficients, operators, contexts and states on `E` to the
same objects on `D`, and vector directions are transported by `e.symm`. The
lemmas show that every operator used by the correction step (derivatives,
harmonic calculus, residuals, pressure source) commutes with this pullback,
and that pulling back along `e.symm` and then `e` is the identity.

## Main definitions

* `label`: the pullback of the data of one harmonic label.
* `strip`: the pullback of the strip data of the weighted classes.

## Main results

* `norm_iteratedFDeriv_pull`: pullback preserves the norms of iterated derivatives.
* `residualBlock_pull`: the residual block commutes with pullback.
* `linearResidual_field_pull`: the linear residual commutes with pullback.
* `context_roundtrip`: pulling back along `e.symm` and then `e` is the identity.
* `block_bandLimited`: pullback preserves band limitation.
-/

noncomputable section

namespace NavierStokes.StateReindex

open Set Filter Function HarmonicCalculus
open scoped Topology ContDiff BigOperators ComplexConjugate

variable {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The isometry `e × id` on cylinders `D × ℝ`. -/
noncomputable def cylinder (e : D ≃ₗᵢ[ℝ] E) : (D × ℝ) ≃ₗᵢ[ℝ] (E × ℝ) where
  toLinearEquiv := e.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
  norm_map' x := by
    change max ‖e x.1‖ ‖x.2‖ = max ‖x.1‖ ‖x.2‖
    rw [e.norm_map]

/-- The cylinder isometry acts by `e` on the base and fixes the angle. -/
@[simp] theorem cylinder_apply (e : D ≃ₗᵢ[ℝ] E) (x : D × ℝ) :
    cylinder e x = (e x.1, x.2) := rfl

/-- The inverse cylinder isometry acts by `e.symm` on the base. -/
@[simp] theorem cylinder_symm_apply (e : D ≃ₗᵢ[ℝ] E) (x : E × ℝ) :
    (cylinder e).symm x = (e.symm x.1, x.2) := rfl

/-- Transport of a vector field on `E` to `D` by `x ↦ e.symm (V (e x))`. -/
noncomputable def vector (e : D ≃ₗᵢ[ℝ] E) (V : E → E) : D → D :=
  ParticularWaveBounds.reindexVector e V

/-- The derivative of a pullback is the derivative at the image point in the image direction. -/
theorem fderiv_pull (e : D ≃ₗᵢ[ℝ] E) (f : E → F) (x v : D) :
    fderiv ℝ (fun y ↦ f (e y)) x v = fderiv ℝ f (e x) (e v) := by
  change fderiv ℝ (f ∘ e.toContinuousLinearEquiv) x v = _
  rw [e.toContinuousLinearEquiv.comp_right_fderiv]
  rfl

/-- Differentiation along a transported vector field commutes with pullback. -/
theorem along_pull (e : D ≃ₗᵢ[ℝ] E) (V : E → E) (f : E → F) :
    along (vector e V) (fun x ↦ f (e x)) = fun x ↦ along V f (e x) := by
  funext x
  unfold along vector ParticularWaveBounds.reindexVector
  rw [fderiv_pull, e.apply_symm_apply]

/-- Componentwise form of `along_pull`. -/
theorem along_pull_component {ι : Type*} (e : D ≃ₗᵢ[ℝ] E) (V : E → E)
    (f : E → ι → F) (i : ι) :
    along (vector e V) (fun x ↦ f (e x) i) =
      fun x ↦ along V (fun y ↦ f y i) (e x) := along_pull e V (fun y ↦ f y i)

/-- Pullback along an isometry preserves the norm of every iterated derivative. This restates
`LinearIsometryEquiv.norm_iteratedFDeriv_comp_right`. -/
theorem norm_iteratedFDeriv_pull (e : D ≃ₗᵢ[ℝ] E) (f : E → F) (m : ℕ) (x : D) :
    ‖iteratedFDeriv ℝ m (fun y ↦ f (e y)) x‖ = ‖iteratedFDeriv ℝ m f (e x)‖ :=
  e.norm_iteratedFDeriv_comp_right f x m

/-- Pullback of a band-indexed scalar field. -/
noncomputable def field (e : D ≃ₗᵢ[ℝ] E) (f : MeanIncrementBounds.Field E) :
    MeanIncrementBounds.Field D := fun n x ↦ f n (e x)

/-- Pullback of a mean triple, componentwise. -/
noncomputable def triple (e : D ≃ₗᵢ[ℝ] E) (b : MeanIncrementBounds.Triple E) :
    MeanIncrementBounds.Triple D := ⟨field e b.radial, field e b.angular, field e b.axial⟩

/-- Pullback of the mean operators: every coefficient is pulled back and every direction
transported. -/
noncomputable def operators (e : D ≃ₗᵢ[ℝ] E) (o : MeanIncrementBounds.Operators E) :
    MeanIncrementBounds.Operators D where
  epsilon := o.epsilon
  radialFrequency := o.radialFrequency
  fastCoefficient := o.fastCoefficient
  radius := fun x ↦ o.radius (e x)
  radialProfile := fun x ↦ o.radialProfile (e x)
  eR := e.symm o.eR
  eZ := e.symm o.eZ
  eT := e.symm o.eT
  vR := e.symm o.vR
  vT := e.symm o.vT

/-- Pullback of a correction context. -/
noncomputable def context (e : D ≃ₗᵢ[ℝ] E) (c : CorrectionState.Context E) :
    CorrectionState.Context D where
  operators := operators e c.operators
  base := triple e c.base
  virtualTheta := field e c.virtualTheta
  virtualAxial := field e c.virtualAxial

/-- Pullback of an oscillation along the cylinder isometry. -/
noncomputable def oscillation (e : D ≃ₗᵢ[ℝ] E) (u : CorrectionState.Oscillation E) :
    CorrectionState.Oscillation D := fun n x ↦ u n (cylinder e x)

/-- Pullback of the excluded errors. -/
noncomputable def errors (e : D ≃ₗᵢ[ℝ] E) (a : CorrectionState.ExcludedErrors E) :
    CorrectionState.ExcludedErrors D :=
  ⟨oscillation e a.base, oscillation e a.gaussian, oscillation e a.aliasError⟩

/-- Pullback of a correction state. -/
noncomputable def state (e : D ≃ₗᵢ[ℝ] E)
    (u : CorrectionState.State E) : CorrectionState.State D where
  mean := triple e u.mean
  pressure := field e u.pressure
  oscillation := oscillation e u.oscillation
  oscillatoryPressure := fun n x ↦ u.oscillatoryPressure n (cylinder e x)
  errors := errors e u.errors

/-! ## Finite harmonic coefficients -/

/-- Pullback of harmonic coefficients. -/
noncomputable def coefficients (e : D ≃ₗᵢ[ℝ] E) (a : HarmonicFields.Coefficients E) :
    HarmonicFields.Coefficients D :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun f : E → ℂ ↦ fun x ↦ f (e x)) rfl a.coeff)

/-- Pullback of harmonic coefficients evaluated at a mode. -/
@[simp] theorem coefficients_apply (e : D ≃ₗᵢ[ℝ] E) (a : HarmonicFields.Coefficients E)
    (j : ℤ) (x : D) : coefficients e a j x = a j (e x) := rfl

/-- Pullback of harmonic coefficients at a mode, as a function. -/
theorem coefficients_fun (e : D ≃ₗᵢ[ℝ] E) (a : HarmonicFields.Coefficients E) (j : ℤ) :
    coefficients e a j = fun x ↦ a j (e x) := rfl

/-- Pullback keeps the set of active modes. -/
private theorem coefficients_support (e : D ≃ₗᵢ[ℝ] E) (a : HarmonicFields.Coefficients E) :
    (coefficients e a).support = a.support := by
  ext j
  simp only [Finsupp.mem_support_iff]
  apply not_congr
  constructor
  · intro h
    funext y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact congrFun h x
  · intro h
    funext x
    exact congrFun h (e x)

/-- Pullback of zero coefficients is zero. -/
@[simp] private theorem coefficients_zero (e : D ≃ₗᵢ[ℝ] E) : coefficients e 0 = 0 := by rfl

/-- Pullback of coefficients is additive. -/
private theorem coefficients_add (e : D ≃ₗᵢ[ℝ] E) (a b : HarmonicFields.Coefficients E) :
    coefficients e (a + b) = coefficients e a + coefficients e b := by
  ext j x
  rfl

/-- Pullback of coefficients commutes with subtraction. -/
private theorem coefficients_sub (e : D ≃ₗᵢ[ℝ] E) (a b : HarmonicFields.Coefficients E) :
    coefficients e (a - b) = coefficients e a - coefficients e b := by
  ext j x
  rfl

/-- Pullback of coefficients commutes with negation. -/
private theorem coefficients_neg (e : D ≃ₗᵢ[ℝ] E) (a : HarmonicFields.Coefficients E) :
    coefficients e (-a) = -coefficients e a := by
  ext j x
  rfl

/-- Pullback of coefficients is multiplicative. -/
private theorem coefficients_mul (e : D ≃ₗᵢ[ℝ] E) (a b : HarmonicFields.Coefficients E) :
    coefficients e (a * b) = coefficients e a * coefficients e b := by
  ext j x
  simp only [coefficients_apply, HarmonicFields.convolution_apply, coefficients_support]

/-- Pullback of a constant coefficient is the constant coefficient of the pullback. -/
private theorem coefficients_constant (e : D ≃ₗᵢ[ℝ] E) (a : E → ℂ) :
    coefficients e (HarmonicFields.constantCoefficient a) =
      HarmonicFields.constantCoefficient (fun x ↦ a (e x)) := by
  ext j x
  by_cases hj : j = 0
  · subst j
    simp [coefficients_apply, HarmonicFields.constantCoefficient]
  · simp [coefficients_apply, HarmonicFields.constantCoefficient, hj]

/-- Evaluation of harmonic coefficients commutes with pullback. -/
private theorem evaluate_pull (e : D ≃ₗᵢ[ℝ] E) (a : HarmonicFields.Coefficients E)
    (x : D) (theta : ℝ) :
    HarmonicFields.evaluate (coefficients e a) x theta = HarmonicFields.evaluate a (e x) theta := by
  simp only [HarmonicFields.evaluate, Finsupp.sum, coefficients_support, coefficients_apply]

/-- The harmonic field of pulled-back coefficients is the pulled-back harmonic field. -/
private theorem harmonicField_pull (e : D ≃ₗᵢ[ℝ] E) (a : HarmonicFields.Coefficients E)
    (k : ℝ) (Phi : E → ℝ) (kp : ℤ) (x : D × ℝ) :
    HarmonicFields.field (coefficients e a) k (fun y ↦ Phi (e y)) kp x =
      HarmonicFields.field a k Phi kp (cylinder e x) := by
  exact evaluate_pull e a x.1 _

/-- Pullback preserves band limitation. -/
private theorem bandLimited_pull (e : D ≃ₗᵢ[ℝ] E) {a : HarmonicFields.Coefficients E} {N : ℕ}
    (ha : HarmonicFields.BandLimited a N) : HarmonicFields.BandLimited (coefficients e a) N := by
  simpa only [HarmonicFields.BandLimited, coefficients_support] using ha

/-- Harmonic differentiation along a transported field commutes with pullback. -/
private theorem differentiate_pull (e : D ≃ₗᵢ[ℝ] E) (V : E → E) (k : ℝ)
    (Phi : E → ℝ) (a : HarmonicFields.Coefficients E) :
    HarmonicFields.differentiate (vector e V) k (fun x ↦ Phi (e x)) (coefficients e a) =
      coefficients e (HarmonicFields.differentiate V k Phi a) := by
  ext j x
  simp only [HarmonicFields.differentiate_apply, coefficients_apply, coefficients_fun,
    HarmonicFields.derivativeCoefficient, along_pull]

/-- Angular differentiation commutes with pullback. -/
private theorem angularDifferentiate_pull (e : D ≃ₗᵢ[ℝ] E) (kp : ℤ)
    (a : HarmonicFields.Coefficients E) :
    HarmonicFields.angularDifferentiate kp (coefficients e a) =
      coefficients e (HarmonicFields.angularDifferentiate kp a) := by
  ext j x
  rfl

/-- Taking real coefficients commutes with pullback. -/
theorem realCoefficients_pull (e : D ≃ₗᵢ[ℝ] E) (a : HarmonicFields.Coefficients E) :
    HarmonicResidual.realCoefficients (coefficients e a) =
      coefficients e (HarmonicResidual.realCoefficients a) := by
  ext j x
  simp only [HarmonicResidual.realCoefficients_apply, coefficients_apply]

/-- Removing the constant mode commutes with pullback. -/
private theorem nonconstant_pull (e : D ≃ₗᵢ[ℝ] E) (a : HarmonicFields.Coefficients E) :
    HarmonicResidual.nonconstant (coefficients e a) =
      coefficients e (HarmonicResidual.nonconstant a) := by
  ext j x
  by_cases hj : j = 0
  · subst j
    simp [HarmonicResidual.nonconstant, coefficients_apply]
  · simp [HarmonicResidual.nonconstant, coefficients_apply, hj]

/-- Pullback of a harmonic block. -/
noncomputable def block (e : D ≃ₗᵢ[ℝ] E) (b : CorrectionState.HarmonicBlock E) :
    CorrectionState.HarmonicBlock D where
  velocity n i := coefficients e (b.velocity n i)
  pressure n := coefficients e (b.pressure n)
  frequency := b.frequency
  phase n x := b.phase n (e x)
  angularFrequency := b.angularFrequency

/-- Pullback of block coefficients. -/
noncomputable def blockCoefficients (e : D ≃ₗᵢ[ℝ] E) (a : HarmonicResidual.BlockCoefficients E) :
    HarmonicResidual.BlockCoefficients D := fun n i ↦ coefficients e (a n i)

/-- The oscillation of a pulled-back block is the pulled-back oscillation. -/
theorem block_oscillation (e : D ≃ₗᵢ[ℝ] E) (b : CorrectionState.HarmonicBlock E) :
    (block e b).oscillation = oscillation e b.oscillation := by
  funext n x i
  exact congrArg Complex.re (harmonicField_pull e (b.velocity n i) (b.frequency n)
    (b.phase n) (b.angularFrequency n) x)

/-- The pressure of a pulled-back block is the pulled-back pressure. -/
theorem block_pressure (e : D ≃ₗᵢ[ℝ] E) (b : CorrectionState.HarmonicBlock E) :
    (block e b).oscillatoryPressure = fun n x ↦ b.oscillatoryPressure n (cylinder e x) := by
  funext n x
  exact congrArg Complex.re (harmonicField_pull e (b.pressure n) (b.frequency n)
    (b.phase n) (b.angularFrequency n) x)

/-! ## The coefficient residual -/

/-- Pullback of a harmonic residual frame. -/
noncomputable def frame (e : D ≃ₗᵢ[ℝ] E)
    (g : HarmonicResidual.Frame E) : HarmonicResidual.Frame D where
  radius := fun x ↦ g.radius (e x)
  radial := vector e g.radial
  axial := vector e g.axial
  time := vector e g.time
  viscosity := g.viscosity

/-- Rotation of vector coefficients commutes with pullback. -/
private theorem rotate_pull (e : D ≃ₗᵢ[ℝ] E) (a : HarmonicResidual.VectorCoefficients E) :
    HarmonicResidual.rotate (fun i ↦ coefficients e (a i)) =
      fun i ↦ coefficients e (HarmonicResidual.rotate a i) := by
  funext i
  fin_cases i <;> simp [HarmonicResidual.rotate, coefficients_neg]

/-- The scalar harmonic Laplacian commutes with pullback. -/
private theorem scalarLaplacian_pull (e : D ≃ₗᵢ[ℝ] E) (g : HarmonicResidual.Frame E)
    (k : ℝ) (Phi : E → ℝ) (kp : ℤ) (a : HarmonicFields.Coefficients E) :
    HarmonicResidual.scalarLaplacian (frame e g) k (fun x ↦ Phi (e x)) kp (coefficients e a) =
      coefficients e (HarmonicResidual.scalarLaplacian g k Phi kp a) := by
  simp only [HarmonicResidual.scalarLaplacian, frame, coefficients_add, coefficients_mul,
    coefficients_constant, differentiate_pull, angularDifferentiate_pull]

/-- The vector harmonic Laplacian commutes with pullback. -/
private theorem vectorLaplacian_pull (e : D ≃ₗᵢ[ℝ] E) (g : HarmonicResidual.Frame E)
    (k : ℝ) (Phi : E → ℝ) (kp : ℤ) (a : HarmonicResidual.VectorCoefficients E) :
    HarmonicResidual.vectorLaplacian (frame e g) k (fun x ↦ Phi (e x)) kp
      (fun i ↦ coefficients e (a i)) =
      fun i ↦ coefficients e (HarmonicResidual.vectorLaplacian g k Phi kp a i) := by
  funext i
  simp only [HarmonicResidual.vectorLaplacian, scalarLaplacian_pull, angularDifferentiate_pull,
    rotate_pull]
  simp only [frame, coefficients_add,
    coefficients_mul, coefficients_constant]

/-- Harmonic transport coefficients commute with pullback. -/
private theorem transportCoefficients_pull (e : D ≃ₗᵢ[ℝ] E) (g : HarmonicResidual.Frame E)
    (k : ℝ) (Phi : E → ℝ) (kp : ℤ) (a b : HarmonicResidual.VectorCoefficients E) :
    HarmonicResidual.transport (frame e g) k (fun x ↦ Phi (e x)) kp
      (fun i ↦ coefficients e (a i)) (fun i ↦ coefficients e (b i)) =
      fun i ↦ coefficients e (HarmonicResidual.transport g k Phi kp a b i) := by
  funext i
  simp only [HarmonicResidual.transport, frame, differentiate_pull, angularDifferentiate_pull,
    rotate_pull, coefficients_add, coefficients_mul, coefficients_constant]

/-- Harmonic gradient coefficients commute with pullback. -/
private theorem gradientCoefficients_pull (e : D ≃ₗᵢ[ℝ] E) (g : HarmonicResidual.Frame E)
    (k : ℝ) (Phi : E → ℝ) (kp : ℤ) (a : HarmonicFields.Coefficients E) :
    HarmonicResidual.gradient (frame e g) k (fun x ↦ Phi (e x)) kp (coefficients e a) =
      fun i ↦ coefficients e (HarmonicResidual.gradient g k Phi kp a i) := by
  funext i
  fin_cases i <;> simp [HarmonicResidual.gradient, frame, differentiate_pull,
    angularDifferentiate_pull, coefficients_mul, coefficients_constant]

/-- Linear residual coefficients commute with pullback. -/
private theorem linearCoefficients_pull (e : D ≃ₗᵢ[ℝ] E) (g : HarmonicResidual.Frame E)
    (k : ℝ) (Phi : E → ℝ) (kp : ℤ) (B a : HarmonicResidual.VectorCoefficients E)
    (p : HarmonicFields.Coefficients E) :
    HarmonicResidual.linearResidual (frame e g) k (fun x ↦ Phi (e x)) kp
      (fun i ↦ coefficients e (B i)) (fun i ↦ coefficients e (a i)) (coefficients e p) =
      fun i ↦ coefficients e (HarmonicResidual.linearResidual g k Phi kp B a p i) := by
  funext i
  simp only [HarmonicResidual.linearResidual, transportCoefficients_pull, vectorLaplacian_pull,
    gradientCoefficients_pull]
  simp only [frame, differentiate_pull, coefficients_add,
    coefficients_sub, coefficients_mul, coefficients_constant]

/-- Nonlinear residual coefficients commute with pullback. -/
private theorem nonlinearCoefficients_pull (e : D ≃ₗᵢ[ℝ] E) (g : HarmonicResidual.Frame E)
    (k : ℝ) (Phi : E → ℝ) (kp : ℤ) (B a : HarmonicResidual.VectorCoefficients E)
    (p : HarmonicFields.Coefficients E) :
    HarmonicResidual.nonlinearResidual (frame e g) k (fun x ↦ Phi (e x)) kp
      (fun i ↦ coefficients e (B i)) (fun i ↦ coefficients e (a i)) (coefficients e p) =
      fun i ↦ coefficients e (HarmonicResidual.nonlinearResidual g k Phi kp B a p i) := by
  funext i
  simp only [HarmonicResidual.nonlinearResidual, linearCoefficients_pull,
    transportCoefficients_pull, coefficients_add]

/-- Constant vector coefficients commute with pullback. -/
private theorem constantVector_pull (e : D ≃ₗᵢ[ℝ] E) (B : E → ComplexVector) :
    HarmonicResidual.constantVector (fun x ↦ B (e x)) =
      fun i ↦ coefficients e (HarmonicResidual.constantVector B i) := by
  funext i
  exact (coefficients_constant e (fun x ↦ B x i)).symm

/-- Pullback of label data. -/
noncomputable def label (e : D ≃ₗᵢ[ℝ] E) (d : HarmonicResidual.LabelData E) :
    HarmonicResidual.LabelData D where
  frequency := d.frequency
  phase := fun x ↦ d.phase (e x)
  angularFrequency := d.angularFrequency
  velocity := fun i ↦ coefficients e (d.velocity i)
  pressure := coefficients e d.pressure
  gaussian := fun i ↦ coefficients e (d.gaussian i)
  aliasError := fun i ↦ coefficients e (d.aliasError i)

/-- The residual coefficients of pulled-back label data are the pulled-back coefficients. -/
private theorem labelResidual_pull (e : D ≃ₗᵢ[ℝ] E) (d : HarmonicResidual.LabelData E)
    (g : HarmonicResidual.Frame E) (B M : E → ComplexVector) :
    (label e d).residualCoefficients (frame e g) (fun x ↦ B (e x)) (fun x ↦ M (e x)) =
      fun i ↦ coefficients e (d.residualCoefficients g B M i) := by
  have hbase : HarmonicResidual.constantVector ((fun x ↦ B (e x)) + (fun x ↦ M (e x))) =
      fun i ↦ coefficients e (HarmonicResidual.constantVector (B + M) i) :=
    constantVector_pull e (B + M)
  funext i
  unfold HarmonicResidual.LabelData.residualCoefficients
  simp only [label]
  rw [← realCoefficients_pull, coefficients_sub, coefficients_sub, hbase,
    nonlinearCoefficients_pull]

/-- The wave residual of pulled-back label data is the pulled-back wave residual. -/
private theorem labelWaveResidual_pull (e : D ≃ₗᵢ[ℝ] E) (d : HarmonicResidual.LabelData E)
    (g : HarmonicResidual.Frame E) (B M : E → ComplexVector) :
    (label e d).waveResidualCoefficients (frame e g) (fun x ↦ B (e x)) (fun x ↦ M (e x)) =
      fun i ↦ coefficients e (d.waveResidualCoefficients g B M i) := by
  funext i
  simp only [HarmonicResidual.LabelData.waveResidualCoefficients, labelResidual_pull,
    nonconstant_pull]

/-- The frame of a pulled-back context is the pulled-back frame. -/
theorem contextFrame_pull (e : D ≃ₗᵢ[ℝ] E) (c : CorrectionState.Context E) (n : ℕ) :
    HarmonicResidual.contextFrame (context e c) n =
      frame e (HarmonicResidual.contextFrame c n) := by
  unfold HarmonicResidual.contextFrame context operators frame
  congr 1 <;> funext x <;>
    simp only [vector, ParticularWaveBounds.reindexVector, map_add, map_smul, map_sub]

/-- The base of a pulled-back context is the pulled-back base. -/
private theorem contextBase_pull (e : D ≃ₗᵢ[ℝ] E) (c : CorrectionState.Context E) (n : ℕ) :
    HarmonicResidual.contextBase (context e c) n =
      fun x ↦ HarmonicResidual.contextBase c n (e x) := rfl

/-- The mean of a pulled-back state is the pulled-back mean. -/
private theorem stateMean_pull (e : D ≃ₗᵢ[ℝ] E) (u : CorrectionState.State E) (n : ℕ) :
    HarmonicResidual.stateMean (state e u) n = fun x ↦ HarmonicResidual.stateMean u n (e x) := rfl

/-- Block residual data commute with pullback. -/
private theorem ofBlock_pull (e : D ≃ₗᵢ[ℝ] E) (b : CorrectionState.HarmonicBlock E)
    (G A : HarmonicResidual.BlockCoefficients E) (n : ℕ) :
    HarmonicResidual.ofBlock (block e b) (blockCoefficients e G) (blockCoefficients e A) n =
      label e (HarmonicResidual.ofBlock b G A n) := by
  simp only [HarmonicResidual.ofBlock, block, label, realCoefficients_pull]
  rfl

/-- The residual block of pulled-back data is the pullback of the residual block, including the
Gaussian and alias subtraction. -/
theorem residualBlock_pull (e : D ≃ₗᵢ[ℝ] E)
    (c : CorrectionState.Context E) (u : CorrectionState.State E)
    (b : CorrectionState.HarmonicBlock E) (G A : HarmonicResidual.BlockCoefficients E) :
    HarmonicResidual.residualBlock (context e c) (state e u) (block e b)
      (blockCoefficients e G) (blockCoefficients e A) =
      block e (HarmonicResidual.residualBlock c u b G A) := by
  change CorrectionState.HarmonicBlock.mk _ _ _ _ _ = CorrectionState.HarmonicBlock.mk _ _ _ _ _
  congr 1
  · funext n
    rw [ofBlock_pull, contextFrame_pull, contextBase_pull, stateMean_pull, labelWaveResidual_pull]
    rfl

/-! ## The full differential residual -/

/-- The cylindrical scalar Laplacian commutes with pullback. -/
private theorem scalarLaplacian_field_pull (e : D ≃ₗᵢ[ℝ] E) (R : E → ℝ)
    (Vr Vt Vz : E → E) (f : E → F) (x : D) :
    HarmonicCalculus.cylindricalLaplacian (fun y ↦ R (e y))
      (vector e Vr) (vector e Vt) (vector e Vz) (fun y ↦ f (e y)) x =
      HarmonicCalculus.cylindricalLaplacian R Vr Vt Vz f (e x) := by
  simp only [HarmonicCalculus.cylindricalLaplacian, along_pull]

/-- Componentwise form of `scalarLaplacian_field_pull`. -/
private theorem scalarLaplacian_component_pull {ι : Type*} (e : D ≃ₗᵢ[ℝ] E) (R : E → ℝ)
    (Vr Vt Vz : E → E) (f : E → ι → F) (i : ι) (x : D) :
    HarmonicCalculus.cylindricalLaplacian (fun y ↦ R (e y))
      (vector e Vr) (vector e Vt) (vector e Vz) (fun y ↦ f (e y) i) x =
      HarmonicCalculus.cylindricalLaplacian R Vr Vt Vz (fun y ↦ f y i) (e x) :=
  scalarLaplacian_field_pull e R Vr Vt Vz (fun y ↦ f y i) x

/-- The wave transport term commutes with pullback. -/
private theorem transport_field_pull (e : D ≃ₗᵢ[ℝ] E) (R : E → ℝ)
    (Vr Vt Vz : E → E) (u v : E → ComplexVector) (x : D) :
    LinearWaveResidual.transport (fun y ↦ R (e y)) (vector e Vr) (vector e Vt) (vector e Vz)
      (fun y ↦ u (e y)) (fun y ↦ v (e y)) x =
      LinearWaveResidual.transport R Vr Vt Vz u v (e x) := by
  funext i
  simp only [LinearWaveResidual.transport, along_pull_component]

/-- The cylindrical vector Laplacian commutes with pullback. -/
private theorem vectorLaplacian_field_pull (e : D ≃ₗᵢ[ℝ] E) (R : E → ℝ)
    (Vr Vt Vz : E → E) (a : E → ComplexVector) (x : D) :
    HarmonicCalculus.cylindricalVectorLaplacian (fun y ↦ R (e y))
      (vector e Vr) (vector e Vt) (vector e Vz) (fun y ↦ a (e y)) x =
      HarmonicCalculus.cylindricalVectorLaplacian R Vr Vt Vz a (e x) := by
  funext i
  simp only [HarmonicCalculus.cylindricalVectorLaplacian, scalarLaplacian_component_pull,
    along_pull_component]

/-- The linear wave residual commutes with pullback. -/
theorem linearResidual_field_pull (e : D ≃ₗᵢ[ℝ] E) (epsilon : ℝ) (R : E → ℝ)
    (Vr Vt Vz Vtime : E → E) (B a : E → ComplexVector) (p : E → ℂ) (x : D) :
    LinearWaveResidual.linearResidual epsilon (fun y ↦ R (e y))
      (vector e Vr) (vector e Vt) (vector e Vz) (vector e Vtime)
      (fun y ↦ B (e y)) (fun y ↦ a (e y)) (fun y ↦ p (e y)) x =
      LinearWaveResidual.linearResidual epsilon R Vr Vt Vz Vtime B a p (e x) := by
  funext i
  simp only [LinearWaveResidual.linearResidual, LinearWaveResidual.gradient,
    transport_field_pull, vectorLaplacian_field_pull, along_pull, along_pull_component]

/-- The radial direction of a pulled-back context is the transported direction. -/
theorem radialDirection_pull (e : D ≃ₗᵢ[ℝ] E) (c : CorrectionState.Context E) (n : ℕ) :
    LiftedMeanResidual.radialDirection (context e c) n =
      vector (cylinder e) (LiftedMeanResidual.radialDirection c n) := by
  funext x
  simp only [LiftedMeanResidual.radialDirection, HarmonicResidual.liftDirection,
    LiftedMeanResidual.radialVector, context, operators, vector, ParticularWaveBounds.reindexVector,
    cylinder_apply, cylinder_symm_apply, map_add, map_smul]

/-- The axial direction of a pulled-back context is the transported direction. -/
theorem axialDirection_pull (e : D ≃ₗᵢ[ℝ] E) (c : CorrectionState.Context E) (n : ℕ) :
    LiftedMeanResidual.axialDirection (context e c) n =
      vector (cylinder e) (LiftedMeanResidual.axialDirection c n) := by
  funext x
  simp only [LiftedMeanResidual.axialDirection, HarmonicResidual.liftDirection,
    LiftedMeanResidual.axialVector, context, operators, vector, ParticularWaveBounds.reindexVector,
      cylinder_symm_apply, map_smul]

/-- The time direction of a pulled-back context is the transported direction. -/
theorem timeDirection_pull (e : D ≃ₗᵢ[ℝ] E) (c : CorrectionState.Context E) (n : ℕ) :
    LiftedMeanResidual.timeDirection (context e c) n =
      vector (cylinder e) (LiftedMeanResidual.timeDirection c n) := by
  funext x
  simp only [LiftedMeanResidual.timeDirection, HarmonicResidual.liftDirection,
    LiftedMeanResidual.temporalVector, context, operators, vector,
      ParticularWaveBounds.reindexVector, cylinder_symm_apply, map_sub, map_smul]

/-! ## Exact return from the alternate layout -/

/-- Pulling back a field along `e.symm` and then `e` is the identity. -/
private theorem field_roundtrip (e : D ≃ₗᵢ[ℝ] E) (f : MeanIncrementBounds.Field D) :
    field e (field e.symm f) = f := by cas

/-- Pulling back a context along `e.symm` and then `e` is the identity. -/
theorem context_roundtrip (e : D ≃ₗᵢ[ℝ] E) (c : CorrectionState.Context D) :
    context e (context e.symm c) = c := by
  cases c with
  | mk o b t z =>
    cases o
    cases b
    simp only [context, operators, triple, LinearIsometryEquiv.symm_symm,
      e.symm_apply_apply, field_roundtrip]

/-! ## The same weighted classes, without loss of exponents -/

/-- Pullback of strip data. -/
noncomputable def strip (e : D ≃ₗᵢ[ℝ] E) (s : WeightedClasses.StripData E) :
    WeightedClasses.StripData D := ParticularWaveBounds.reindexStrip e s

/-! ## Real linearization and the mean equations -/

/-- Pullback preserves band limitation of a harmonic block. -/
theorem block_bandLimited (e : D ≃ₗᵢ[ℝ] E) {b : CorrectionState.HarmonicBlock E} {N : ℕ}
    (hb : b.BandLimited N) : (block e b).BandLimited N :=
  ⟨fun n i ↦ bandLimited_pull e (hb.1 n i), fun n ↦ bandLimited_pull e (hb.2 n)⟩

end NavierStokes.StateReindex
