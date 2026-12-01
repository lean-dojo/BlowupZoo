/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.Harmonics.Residual.Operators

/-!
# Grouping the residual by harmonic label

Each label of the correction carries its own slow phase, angular frequency, velocity, pressure,
Gaussian error and alias error. When the label waves have disjoint closed supports, the good
residual splits into the residual of the mean flow, the virtual forcing, and one coefficient
field per label, the grouping of Proposition 6.6 of the paper. The angular mean of the good
residual is its zeroth harmonic, so removing it leaves the nonconstant coefficients that force
the copy solves of Step 2. The last part reads the labels off the stored correction state and
reconstructs its full residual with every excluded error restored once.

## Main definitions

* `LabelData`: the data of one label.
* `goodResidual`, `goodWaveResidual`: the good residual of all labels and its nonconstant part.
* `BlockRepresentation`: the labels of a stored correction state.
* `residualBlock`: the block carrying the nonconstant residual of one label.

## Main results

* `LabelData.residualCoefficients_field`: the residual coefficients of one label evaluate to its
  pointwise residual.
* `realAngularMean_field`: the angular mean of a real field is its zeroth harmonic.
* `BlockRepresentation.goodResidual_eq`, `BlockRepresentation.goodWaveResidual_eq`: the stored
  residuals in terms of the labels.
* `residualBlock_band`, `residualBlock_conjugate`, `residualBlock_zero_mode`: band, symmetry and
  zero mode of the residual block.
-/

noncomputable section

namespace NavierStokes.HarmonicResidual

open Set Function Filter MeasureTheory
open HarmonicFields HarmonicCalculus
open scoped Topology ContDiff BigOperators ComplexConjugate

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Regularity of the graph directions, with the cylindrical radius nonzero. -/
structure Frame.Regular (g : Frame D) (U : Set D) : Prop where
  /-- The frame radius is smooth on the region. -/
  radius : ContDiffOn ℝ ∞ g.radius U
  /-- The frame radius is nonzero on the region. -/
  radius_ne : ∀ x ∈ U, g.radius x ≠ 0
  /-- The radial frame vector field is smooth on the region. -/
  radial : ContDiffOn ℝ ∞ g.radial U
  /-- The axial frame vector field is smooth on the region. -/
  axial : ContDiffOn ℝ ∞ g.axial U
  /-- The temporal frame vector field is smooth on the region. -/
  time : ContDiffOn ℝ ∞ g.time U

/-- The rotation `(a₀, a₁, a₂) ↦ (-a₁, a₀, 0)` preserves smooth coefficients. -/
private theorem smooth_rotate {U : Set D} {a : VectorCoefficients D}
    (ha : ∀ i, SmoothCoefficients U (a i)) : ∀ i, SmoothCoefficients U (rotate a i) := by
  intro i
  fin_cases i
  · exact (ha 1).neg
  · exact ha 0
  · exact smoothCoefficients_zero U

/-- The reciprocal radius `R⁻¹` of a regular frame is a smooth zeroth harmonic. -/
theorem Frame.Regular.invRadius {g : Frame D} {U : Set D} (hg : g.Regular U) :
    SmoothCoefficients U (constantCoefficient (fun x ↦ ((g.radius x)⁻¹ : ℝ) : D → ℂ)) :=
  smoothCoefficients_constant
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hg.radius.inv hg.radius_ne))

/-- The reciprocal square radius `R⁻²` of a regular frame is a smooth zeroth harmonic. -/
private theorem Frame.Regular.invSquare {g : Frame D} {U : Set D} (hg : g.Regular U) :
    SmoothCoefficients U (constantCoefficient (fun x ↦ (((g.radius x) ^ 2)⁻¹ : ℝ) : D → ℂ)) :=
  smoothCoefficients_constant (Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((hg.radius.pow 2).inv (fun x hx ↦ pow_ne_zero 2 (hg.radius_ne x hx))))

/-- The coefficient nonlinear residual of smooth data is smooth: each operator of
`nonlinearResidual` preserves smooth coefficients. -/
private theorem smooth_nonlinearResidual {U : Set D} (hU : IsOpen U) {g : Frame D}
    (hg : g.Regular U) {Φ : D → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ U) (k : ℝ) (kp : ℤ)
    {B a : VectorCoefficients D} (hB : ∀ i, SmoothCoefficients U (B i))
    (ha : ∀ i, SmoothCoefficients U (a i)) {c : Coefficients D} (hc : SmoothCoefficients U c) :
    ∀ i, SmoothCoefficients U (nonlinearResidual g k Φ kp B a c i) := by
  have hri : SmoothCoefficients U (constantCoefficient (fun x ↦ (g.radius x : ℂ)⁻¹)) := by
    simpa only [Complex.ofReal_inv] using hg.invRadius
  have htr {a b : VectorCoefficients D} (ha : ∀ i, SmoothCoefficients U (a i))
      (hb : ∀ i, SmoothCoefficients U (b i)) i : SmoothCoefficients U (transport g k Φ kp a b i) :=
    (((ha 0).mul ((hb i).differentiate hU hg.radial hΦ k)).add
      (((ha 1).mul hri).mul (((hb i).angular kp).add (smooth_rotate hb i)))).add
        ((ha 2).mul ((hb i).differentiate hU hg.axial hΦ k))
  have hgr i : SmoothCoefficients U (gradient g k Φ kp c i) := by
    fin_cases i
    · exact hc.differentiate hU hg.radial hΦ k
    · exact hg.invRadius.mul (hc.angular kp)
    · exact hc.differentiate hU hg.axial hΦ k
  have hlap i : SmoothCoefficients U (vectorLaplacian g k Φ kp a i) :=
    ((((((ha i).differentiate hU hg.radial hΦ k).differentiate hU hg.radial hΦ k).add
      (hg.invRadius.mul ((ha i).differentiate hU hg.radial hΦ k))).add
      (hg.invSquare.mul (((ha i).angular kp).angular kp))).add
      (((ha i).differentiate hU hg.axial hΦ k).differentiate hU hg.axial hΦ k)).add
    (hg.invSquare.mul (((smoothCoefficients_constant contDiffOn_const).mul
      (smooth_rotate (fun j ↦ (ha j).angular kp) i)).add (smooth_rotate (smooth_rotate ha) i)))
  intro i
  exact (((((ha i).differentiate hU hg.time hΦ k).add (htr hB ha i)).add (htr ha hB i)).add
    (hgr i) |>.sub ((smoothCoefficients_constant contDiffOn_const).mul (hlap i))).add (htr ha ha i)

/-- A spatial vector field carried entirely in the zeroth harmonic. -/
noncomputable def constantVector (a : D → ComplexVector) : VectorCoefficients D :=
  fun i ↦ constantCoefficient (fun x ↦ a x i)

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- A zeroth-harmonic vector field is independent of the fast phase and of `θ`. -/
@[simp] private theorem vectorField_constantVector (a : D → ComplexVector) (k : ℝ) (Φ : D → ℝ)
    (kp : ℤ) (p : D × ℝ) : vectorField (constantVector a) k Φ kp p = a p.1 := by
  ext i
  exact field_constant _ _ _ _ _

/-- A label retains its own slow phase and native angular frequency. -/
structure LabelData (D : Type) where
  /-- The fast frequency `k` multiplying the slow phase. -/
  frequency : ℝ
  /-- The slow phase `Φ`, so the carrier is `k Φ + kp θ`. -/
  phase : D → ℝ
  /-- The native angular frequency `kp` of the label. -/
  angularFrequency : ℤ
  /-- The harmonic coefficients of the velocity. -/
  velocity : VectorCoefficients D
  /-- The harmonic coefficients of the pressure. -/
  pressure : Coefficients D
  /-- The coefficients of the Gaussian error, subtracted from the residual. -/
  gaussian : VectorCoefficients D
  /-- The coefficients of the alias error, subtracted from the residual. -/
  aliasError : VectorCoefficients D

/-- The complex velocity field of one label. -/
noncomputable def LabelData.wave (d : LabelData D) : D × ℝ → ComplexVector :=
  vectorField d.velocity d.frequency d.phase d.angularFrequency

/-- The complex pressure field of one label. -/
noncomputable def LabelData.pressureField (d : LabelData D) : D × ℝ → ℂ :=
  field d.pressure d.frequency d.phase d.angularFrequency

/-- The complex Gaussian error field of one label. -/
noncomputable def LabelData.gaussianField (d : LabelData D) : D × ℝ → ComplexVector :=
  vectorField d.gaussian d.frequency d.phase d.angularFrequency

/-- The complex alias error field of one label. -/
noncomputable def LabelData.aliasField (d : LabelData D) : D × ℝ → ComplexVector :=
  vectorField d.aliasError d.frequency d.phase d.angularFrequency

/-- Smoothness of the phase, velocity and pressure coefficients of one label on `U`. -/
structure LabelData.Regular (d : LabelData D) (U : Set D) : Prop where
  /-- The label phase is smooth on the region. -/
  phase : ContDiffOn ℝ ∞ d.phase U
  /-- Every label velocity coefficient is smooth on the region. -/
  velocity : ∀ i, SmoothCoefficients U (d.velocity i)
  /-- The label pressure coefficients are smooth on the region. -/
  pressure : SmoothCoefficients U d.pressure

/-- The residual of the mean flow `M` over the base `B` with pressure `p`, carried in the zeroth
harmonic. -/
noncomputable def meanCoefficients (g : Frame D) (B M : D → ComplexVector) (p : D → ℂ) :
    VectorCoefficients D :=
  nonlinearResidual g 0 (fun _ ↦ 0) 1 (constantVector B) (constantVector M) (constantCoefficient p)

/-- Gaussian and alias fields are subtracted after the nonlinear differential residual. -/
noncomputable def LabelData.residualCoefficients (d : LabelData D) (g : Frame D)
    (B M : D → ComplexVector) : VectorCoefficients D := fun i ↦
  realCoefficients (nonlinearResidual g d.frequency d.phase d.angularFrequency
    (constantVector (B + M)) d.velocity d.pressure i - d.gaussian i - d.aliasError i)

/-- The nonconstant part of the residual coefficients of one label. -/
noncomputable def LabelData.waveResidualCoefficients (d : LabelData D) (g : Frame D)
    (B M : D → ComplexVector) : VectorCoefficients D := fun i ↦
  nonconstant (d.residualCoefficients g B M i)

/-- The pointwise real residual of base, mean and all label waves, with the virtual forcing added
and the Gaussian and alias errors of each label removed. -/
noncomputable def goodResidual {ι : Type*} (labels : Finset ι) (data : ι → LabelData D)
    (g : Frame D) (B M : D → ComplexVector) (p : D → ℂ) (virtual : D → Fin 3 → ℝ)
    (x : D × ℝ) (i : Fin 3) : ℝ :=
  (Pointwise.nonlinearResidual g.viscosity (fun y ↦ g.radius y.1)
    (liftDirection g.radial) angularDirection (liftDirection g.axial) (liftDirection g.time)
    (fun y ↦ B y.1) ((fun y ↦ M y.1) + ∑ l ∈ labels, (data l).wave)
    ((fun y ↦ p y.1) + ∑ l ∈ labels, (data l).pressureField) x i).re + virtual x.1 i -
      ∑ l ∈ labels, ((data l).gaussianField x i).re -
      ∑ l ∈ labels, ((data l).aliasField x i).re


/-- On `U × ℝ` the field of the mean coefficients is the pointwise residual of the mean flow. -/
theorem meanCoefficients_field {U : Set D} (hU : IsOpen U) (g : Frame D)
    (hr : ContDiffOn ℝ ∞ g.radial U) (hz : ContDiffOn ℝ ∞ g.axial U)
    (B M : D → ComplexVector) (p : D → ℂ)
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ B y i) U)
    (hM : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ M y i) U) (hp : ContDiffOn ℝ ∞ p U)
    {x : D × ℝ} (hx : x ∈ liftDomain U) :
    Pointwise.nonlinearResidual g.viscosity (fun y ↦ g.radius y.1)
      (liftDirection g.radial) angularDirection (liftDirection g.axial) (liftDirection g.time)
      (fun y ↦ B y.1) (fun y ↦ M y.1) (fun y ↦ p y.1) x =
      fun i ↦ meanCoefficients g B M p i 0 x.1 := by
  have he := field_nonlinearResidual hU g hr hz
    (fun i ↦ smoothCoefficients_constant (hB i)) (fun i ↦ smoothCoefficients_constant (hM i))
    (smoothCoefficients_constant hp) (Φ := fun _ ↦ 0) contDiffOn_const 0 1 hx
  have hconst (a : D → ComplexVector) :
      vectorField (constantVector a) 0 (fun _ ↦ 0) 1 = fun y : D × ℝ ↦ a y.1 := by
    funext y
    exact vectorField_constantVector a _ _ _ y
  have hpconst : field (constantCoefficient p) 0 (fun _ ↦ 0) 1 = fun y : D × ℝ ↦ p y.1 := by
    funext y
    exact field_constant _ _ _ _ _
  change vectorField (meanCoefficients g B M p) 0 (fun _ ↦ 0) 1 x =
    Pointwise.nonlinearResidual g.viscosity (fun y ↦ g.radius y.1)
      (liftDirection g.radial) angularDirection (liftDirection g.axial) (liftDirection g.time)
      (vectorField (constantVector B) 0 (fun _ ↦ 0) 1)
      (vectorField (constantVector M) 0 (fun _ ↦ 0) 1)
      (field (constantCoefficient p) 0 (fun _ ↦ 0) 1) x at he
  rw [hconst, hconst, hpconst] at he
  rw [← he]
  ext i
  have hband : BandLimited (meanCoefficients g B M p i) 0 :=
    band_nonlinearResidual g 0 (fun _ ↦ 0) 1 (fun _ ↦ band_constantCoefficient _)
      (fun _ ↦ band_constantCoefficient _) (band_constantCoefficient _) i
  have hc : meanCoefficients g B M p i = constantCoefficient (meanCoefficients g B M p i 0) := by
    ext j y
    change _ = (Finsupp.single 0 (meanCoefficients g B M p i 0) : ℤ →₀ (D → ℂ)) j y
    by_cases hj : j = 0
    · simp [hj]
    · have hnj : j ∉ (meanCoefficients g B M p i).support := fun h ↦
        hj (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (hband j h)))
      simp [Finsupp.notMem_support_iff.mp hnj, hj]
  change field _ _ _ _ x = _
  nth_rewrite 1 [hc]
  exact field_constant _ _ _ _ _


/-- On `U × ℝ` the field of the residual coefficients of one label is the pointwise interaction of
its wave with base and mean, minus its Gaussian and alias errors. -/
theorem LabelData.residualCoefficients_field {U : Set D} (hU : IsOpen U) (g : Frame D)
    (hr : ContDiffOn ℝ ∞ g.radial U) (hz : ContDiffOn ℝ ∞ g.axial U)
    (B M : D → ComplexVector) (hB : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ B y i) U)
    (hM : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ M y i) U)
    (d : LabelData D) (hd : d.Regular U) {x : D × ℝ} (hx : x ∈ liftDomain U) (i : Fin 3) :
    (field (d.residualCoefficients g B M i) d.frequency d.phase d.angularFrequency x).re =
      (Pointwise.nonlinearResidual g.viscosity (fun y ↦ g.radius y.1)
        (liftDirection g.radial) angularDirection (liftDirection g.axial) (liftDirection g.time)
        ((fun y ↦ B y.1) + (fun y ↦ M y.1)) d.wave d.pressureField x i).re -
          (d.gaussianField x i).re - (d.aliasField x i).re := by
  have he := field_nonlinearResidual hU g hr hz
    (fun i ↦ smoothCoefficients_constant ((hB i).add (hM i))) hd.velocity hd.pressure hd.phase
    d.frequency d.angularFrequency hx
  have hconst : vectorField (constantVector (B + M)) d.frequency d.phase d.angularFrequency =
      (fun y : D × ℝ ↦ B y.1) + (fun y ↦ M y.1) := by
    funext y
    exact vectorField_constantVector (B + M) _ _ _ y
  change vectorField (nonlinearResidual g d.frequency d.phase d.angularFrequency
    (constantVector (B + M)) d.velocity d.pressure) d.frequency d.phase d.angularFrequency x =
    Pointwise.nonlinearResidual g.viscosity (fun y ↦ g.radius y.1) (liftDirection g.radial)
      angularDirection (liftDirection g.axial) (liftDirection g.time)
      (vectorField (constantVector (B + M)) d.frequency d.phase d.angularFrequency)
      d.wave d.pressureField x at he
  rw [hconst] at he
  simp only [residualCoefficients, field_realCoefficients, Complex.ofReal_re, field_sub,
    Complex.sub_re]
  rw [← he]
  rfl


/-- The nonconstant residual coefficients of a regular label are smooth. -/
theorem LabelData.waveResidualCoefficients_smooth {U : Set D} (hU : IsOpen U)
    {g : Frame D} (hg : g.Regular U) (B M : D → ComplexVector)
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ B y i) U)
    (hM : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ M y i) U)
    (d : LabelData D) (hd : d.Regular U)
    (hgaussian : ∀ i, SmoothCoefficients U (d.gaussian i))
    (halias : ∀ i, SmoothCoefficients U (d.aliasError i)) :
    ∀ i, SmoothCoefficients U (d.waveResidualCoefficients g B M i) := by
  intro i
  exact (((smooth_nonlinearResidual hU hg hd.phase d.frequency d.angularFrequency
    (fun i ↦ smoothCoefficients_constant ((hB i).add (hM i))) hd.velocity hd.pressure i).sub
      (hgaussian i)).sub (halias i)).realCoefficients.nonconstant

/-- The normalized angular integral `(2π)⁻¹ ∫₀^{2π} f` of a real function. -/
noncomputable def realAngularMean (f : ℝ → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..period, f θ) / period

/-- The angular mean of a constant is the constant. -/
theorem realAngularMean_const (a : ℝ) : realAngularMean (fun _ ↦ a) = a := by
  simp only [realAngularMean, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [period_ne_zero]

/-- The angular mean is additive on continuous functions. -/
theorem realAngularMean_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    realAngularMean (fun θ ↦ f θ + g θ) = realAngularMean f + realAngularMean g := by
  simp only [realAngularMean]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    add_div]

/-- The angular mean commutes with finite sums of continuous functions. -/
theorem realAngularMean_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ l ∈ s, Continuous (f l)) :
    realAngularMean (fun θ ↦ ∑ l ∈ s, f l θ) = ∑ l ∈ s, realAngularMean (f l) := by
  simp only [realAngularMean]
  rw [intervalIntegral.integral_finsetSum (fun l hl ↦ (hf l hl).intervalIntegrable _ _),
    Finset.sum_div]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- For a nonzero angular frequency the angular mean of the real part of a field is the real part of
its zeroth harmonic. -/
theorem realAngularMean_field (c : Coefficients D) (k : ℝ) (Φ : D → ℝ)
    {kp : ℤ} (hkp : kp ≠ 0) (x : D) :
    realAngularMean (fun θ ↦ (field c k Φ kp (x, θ)).re) = (c 0 x).re := by
  have hi := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
    ((field_angular_continuous c k Φ kp x).intervalIntegrable (0 : ℝ) period)
  have he := congrArg Complex.re (angularMean_field c k Φ hkp x)
  simp only [Complex.reCLM_apply] at hi
  simp only [angularMean, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at he
  rw [← hi] at he
  simpa only [realAngularMean, div_eq_mul_inv, mul_comm] using he

/-- The zeroth harmonic of the good residual: mean residual, virtual forcing and the zero modes of
every label. -/
noncomputable def meanResidualValue {ι : Type*} (labels : Finset ι) (data : ι → LabelData D)
    (g : Frame D) (B M : D → ComplexVector) (p : D → ℂ) (virtual : D → Fin 3 → ℝ)
    (x : D) (i : Fin 3) : ℝ :=
  (meanCoefficients g B M p i 0 x).re + virtual x i +
    ∑ l ∈ labels, (data l |>.residualCoefficients g B M i 0 x).re

/-- The good residual minus its angular mean. -/
noncomputable def goodWaveResidual {ι : Type*} (labels : Finset ι) (data : ι → LabelData D)
    (g : Frame D) (B M : D → ComplexVector) (p : D → ℂ) (virtual : D → Fin 3 → ℝ)
    (x : D × ℝ) (i : Fin 3) : ℝ :=
  goodResidual labels data g B M p virtual x i -
    realAngularMean (fun θ ↦ goodResidual labels data g B M p virtual (x.1, θ) i)

/-! ## The stored correction state and its grouped residual -/

/-- The normalized graph frame of the correction context at band `n`. -/
noncomputable def contextFrame (c : CorrectionState.Context D) (n : ℕ) : Frame D where
  radius := c.operators.radius
  radial := fun x ↦ c.operators.eR +
    (c.operators.radialFrequency n * c.operators.radialProfile x) • c.operators.vR
  axial := fun _ ↦ c.operators.epsilon n • c.operators.eZ
  time := fun _ ↦
    c.operators.fastCoefficient n • c.operators.vT - c.operators.epsilon n • c.operators.eT
  viscosity := c.operators.epsilon n

/-- The base flow of the correction context at band `n` as a complex vector. -/
noncomputable def contextBase (c : CorrectionState.Context D) (n : ℕ) (x : D) : ComplexVector :=
  ![(c.base.radial n x : ℂ), (c.base.angular n x : ℂ), (c.base.axial n x : ℂ)]

/-- The mean correction of the stored state at band `n` as a complex vector. -/
noncomputable def stateMean (s : CorrectionState.State D) (n : ℕ) (x : D) : ComplexVector :=
  ![(s.mean.radial n x : ℂ), (s.mean.angular n x : ℂ), (s.mean.axial n x : ℂ)]

/-- The mean plus oscillatory perturbation of the stored state at band `n`. -/
noncomputable def statePerturbation (s : CorrectionState.State D) (n : ℕ) (x : D × ℝ) :
    ComplexVector :=
  ![(s.mean.radial n x.1 + s.oscillation n x 0 : ℝ),
    (s.mean.angular n x.1 + s.oscillation n x 1 : ℝ),
    (s.mean.axial n x.1 + s.oscillation n x 2 : ℝ)]

/-- The total pressure increment of the stored state at band `n`. -/
noncomputable def statePressure (s : CorrectionState.State D) (n : ℕ) (x : D × ℝ) : ℂ :=
  (s.totalPressureIncrement n x : ℝ)

/-- The virtual forcing of the correction context: minus the radial divergences of the
virtual angular and axial fields. -/
noncomputable def contextVirtual (c : CorrectionState.Context D) (n : ℕ) (x : D) : Fin 3 → ℝ :=
  ![0, -(c.operators.radialDiv 2 c.virtualTheta n x), -(c.operators.radialDiv 1 c.virtualAxial n x)]

/-- The same full normalized differential field used by the correction cycle. -/
noncomputable def stateFullResidual (c : CorrectionState.Context D) (s : CorrectionState.State D)
    (n : ℕ) (x : D × ℝ) (i : Fin 3) : ℝ :=
  (Pointwise.nonlinearResidual (contextFrame c n).viscosity (fun y ↦ (contextFrame c n).radius y.1)
    (liftDirection (contextFrame c n).radial) angularDirection
    (liftDirection (contextFrame c n).axial) (liftDirection (contextFrame c n).time)
    (fun y ↦ contextBase c n y.1) (statePerturbation s n) (statePressure s n) x i).re +
    contextVirtual c n x.1 i + s.errors.base n x i

/-- The full residual of the stored state minus its total stored error. -/
noncomputable def stateGoodResidual (c : CorrectionState.Context D) (s : CorrectionState.State D) :
    CorrectionState.Oscillation D := stateFullResidual c s - s.errors.total

/-- The good residual of the stored state minus its angular average. -/
noncomputable def stateGoodWaveResidual (c : CorrectionState.Context D)
    (s : CorrectionState.State D) (n : ℕ) (x : D × ℝ) (i : Fin 3) : ℝ :=
  stateGoodResidual c s n x i -
    CorrectionState.angularAverage (fun m y ↦ stateGoodResidual c s m y i) n x.1

/-- Vector coefficients indexed by the band. -/
abbrev BlockCoefficients (D : Type) := ℕ → VectorCoefficients D

/-- Input blocks are interpreted as their real fields. The real projection
does not enlarge the largest harmonic value and is the identity for conjugate data. -/
noncomputable def ofBlock (b : CorrectionState.HarmonicBlock D)
    (gaussian aliasError : BlockCoefficients D) (n : ℕ) : LabelData D where
  frequency := b.frequency n
  phase := b.phase n
  angularFrequency := b.angularFrequency n
  velocity := fun i ↦ realCoefficients (b.velocity n i)
  pressure := realCoefficients (b.pressure n)
  gaussian := gaussian n
  aliasError := aliasError n

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The wave of a block label is the stored real oscillation. -/
private theorem ofBlock_wave (b : CorrectionState.HarmonicBlock D)
    (gaussian aliasError : BlockCoefficients D) (n : ℕ) (x : D × ℝ) (i : Fin 3) :
    (ofBlock b gaussian aliasError n).wave x i = (b.oscillation n x i : ℂ) :=
  field_realCoefficients _ _ _ _ _


omit [NormedSpace ℝ D] in
/-- The wave of a block label has the support of the stored oscillation. -/
theorem ofBlock_tsupport_wave (b : CorrectionState.HarmonicBlock D)
    (gaussian aliasError : BlockCoefficients D) (n : ℕ) :
    tsupport (ofBlock b gaussian aliasError n).wave = tsupport (b.oscillation n) := by
  simp only [tsupport, Function.support, ne_eq, funext_iff, ofBlock_wave, Pi.zero_apply,
    Complex.ofReal_eq_zero]

/-- Only representations of the stored fields are inputs; no residual identity is assumed.
The finite label set may vary with the band. -/
structure BlockRepresentation {ι : Type*} (labels : ℕ → Finset ι)
    (blocks : ι → CorrectionState.HarmonicBlock D)
    (gaussianCoeffs aliasCoeffs : ι → BlockCoefficients D) (s : CorrectionState.State D) :
    Prop where
  /-- The state oscillatory velocity is the finite sum of the label-block velocities. -/
  velocity : ∀ n x i, s.oscillation n x i = ∑ l ∈ labels n, (blocks l).oscillation n x i
  /-- The state oscillatory pressure is the finite sum of the label-block pressures. -/
  pressure : ∀ n x, s.oscillatoryPressure n x = ∑ l ∈ labels n, (blocks l).oscillatoryPressure n x
  /-- The state Gaussian error is the sum of the real Gaussian label fields. -/
  gaussian : ∀ n x i, s.errors.gaussian n x i =
    ∑ l ∈ labels n, ((ofBlock (blocks l) (gaussianCoeffs l) (aliasCoeffs l) n).gaussianField x i).re
  /-- The state alias error is the sum of the real alias label fields. -/
  aliasError : ∀ n x i, s.errors.aliasError n x i =
    ∑ l ∈ labels n, ((ofBlock (blocks l) (gaussianCoeffs l) (aliasCoeffs l) n).aliasField x i).re

/-- The fixed base error cancels exactly; Gaussian and alias errors stay additive. The state
perturbation is the mean plus the waves of all labels, and the state pressure is the mean pressure
plus the pressures of all labels. -/
theorem BlockRepresentation.goodResidual_eq {ι : Type*} {labels : ℕ → Finset ι}
    {blocks : ι → CorrectionState.HarmonicBlock D} {gaussian aliasError : ι → BlockCoefficients D}
    {s : CorrectionState.State D} (hrep : BlockRepresentation labels blocks gaussian aliasError s)
    (c : CorrectionState.Context D) (n : ℕ) (x : D × ℝ) (i : Fin 3) :
    stateGoodResidual c s n x i = goodResidual (labels n)
      (fun l ↦ ofBlock (blocks l) (gaussian l) (aliasError l) n)
      (contextFrame c n) (contextBase c n) (stateMean s n) (fun y ↦ (s.pressure n y : ℂ))
      (contextVirtual c n) x i := by
  have hu : statePerturbation s n = (fun x ↦ stateMean s n x.1) +
      ∑ l ∈ labels n, (ofBlock (blocks l) (gaussian l) (aliasError l) n).wave := by
    ext x i
    fin_cases i <;>
      simp [statePerturbation, stateMean, Finset.sum_apply, ofBlock_wave, hrep.velocity,
        Complex.ofReal_sum, Complex.ofReal_add]
  have hp : statePressure s n = (fun x ↦ (s.pressure n x.1 : ℂ)) +
      ∑ l ∈ labels n, (ofBlock (blocks l) (gaussian l) (aliasError l) n).pressureField := by
    ext x
    simp [statePressure, CorrectionState.State.totalPressureIncrement, Finset.sum_apply,
      LabelData.pressureField, ofBlock, field_realCoefficients, hrep.pressure, Complex.ofReal_sum,
      Complex.ofReal_add, CorrectionState.HarmonicBlock.oscillatoryPressure]
  simp only [stateGoodResidual, Pi.sub_apply, stateFullResidual, goodResidual]
  rw [hu, hp]
  simp only [CorrectionState.ExcludedErrors.total, Pi.add_apply]
  rw [hrep.gaussian n x i, hrep.aliasError n x i]
  ring

/-- The harmonic block carrying the nonconstant residual of one label, with zero pressure. -/
noncomputable def residualBlock (c : CorrectionState.Context D) (s : CorrectionState.State D)
    (b : CorrectionState.HarmonicBlock D) (gaussian aliasError : BlockCoefficients D) :
    CorrectionState.HarmonicBlock D where
  velocity := fun n ↦ (ofBlock b gaussian aliasError n).waveResidualCoefficients
    (contextFrame c n) (contextBase c n) (stateMean s n)
  pressure := fun _ ↦ 0
  frequency := b.frequency
  phase := b.phase
  angularFrequency := b.angularFrequency

/-- A block representation identifies the stored good wave residual with `goodWaveResidual` of its
labels. -/
theorem BlockRepresentation.goodWaveResidual_eq {ι : Type*} {labels : ℕ → Finset ι}
    {blocks : ι → CorrectionState.HarmonicBlock D} {gaussian aliasError : ι → BlockCoefficients D}
    {s : CorrectionState.State D} (hrep : BlockRepresentation labels blocks gaussian aliasError s)
    (c : CorrectionState.Context D) (n : ℕ) (x : D × ℝ) (i : Fin 3) :
    stateGoodWaveResidual c s n x i = goodWaveResidual (labels n)
      (fun l ↦ ofBlock (blocks l) (gaussian l) (aliasError l) n)
      (contextFrame c n) (contextBase c n) (stateMean s n) (fun y ↦ (s.pressure n y : ℂ))
      (contextVirtual c n) x i := by
  simp only [stateGoodWaveResidual, goodWaveResidual, CorrectionState.angularAverage,
    realAngularMean, period]
  simp_rw [hrep.goodResidual_eq c n]

/-- The zeroth harmonic of the stored good residual assembled from a block representation. -/
noncomputable def stateMeanCoefficientValue {ι : Type*} (labels : ℕ → Finset ι)
    (blocks : ι → CorrectionState.HarmonicBlock D) (gaussian aliasError : ι → BlockCoefficients D)
    (c : CorrectionState.Context D) (s : CorrectionState.State D) (n : ℕ) (x : D) (i : Fin 3) : ℝ :=
  meanResidualValue (labels n) (fun l ↦ ofBlock (blocks l) (gaussian l) (aliasError l) n)
    (contextFrame c n) (contextBase c n) (stateMean s n) (fun y ↦ (s.pressure n y : ℂ))
    (contextVirtual c n) x i

/-- The residual block of a block in band `N` with errors in band `E` lies in band
`max (N + N) E`. -/
theorem residualBlock_band (c : CorrectionState.Context D) (s : CorrectionState.State D)
    (b : CorrectionState.HarmonicBlock D) (gaussian aliasError : BlockCoefficients D)
    {N E : ℕ} (hb : b.BandLimited N)
    (hg : ∀ n i, BandLimited (gaussian n i) E) (ha : ∀ n i, BandLimited (aliasError n i) E) :
    (residualBlock c s b gaussian aliasError).BandLimited (max (N + N) E) := by
  refine ⟨fun n i ↦ band_nonconstant (band_realCoefficients (band_sub (band_sub ?_ ?_) ?_)),
    fun _ ↦ band_zero _⟩
  · exact (band_nonlinearResidual _ _ _ _ (fun _ ↦ band_constantCoefficient _)
      (fun j ↦ band_realCoefficients (hb.1 n j)) (band_realCoefficients (hb.2 n)) i).mono
        (Nat.le_max_left _ _)
  · exact (hg n i).mono (Nat.le_max_right _ _)
  · exact (ha n i).mono (Nat.le_max_right _ _)

/-- The residual block has conjugate symmetric velocity coefficients. -/
theorem residualBlock_conjugate (c : CorrectionState.Context D) (s : CorrectionState.State D)
    (b : CorrectionState.HarmonicBlock D) (gaussian aliasError : BlockCoefficients D) (n : ℕ)
    (i : Fin 3) :
    ConjugateSymmetric ((residualBlock c s b gaussian aliasError).velocity n i) :=
  nonconstant_conjugate (realCoefficients_conjugate _)


/-- The residual block has no zeroth harmonic. -/
theorem residualBlock_zero_mode (c : CorrectionState.Context D) (s : CorrectionState.State D)
    (b : CorrectionState.HarmonicBlock D) (gaussian aliasError : BlockCoefficients D) (n : ℕ)
    (i : Fin 3) :
    (residualBlock c s b gaussian aliasError).velocity n i 0 = 0 :=
  Finsupp.erase_same

/-- The graph formula gives smooth directions whenever its primitive radius
and radial profile are smooth on the annular domain. -/
theorem contextFrame_regular {U : Set D} (c : CorrectionState.Context D) (n : ℕ)
    (hR : ContDiffOn ℝ ∞ c.operators.radius U)
    (hRn : ∀ x ∈ U, c.operators.radius x ≠ 0)
    (hprofile : ContDiffOn ℝ ∞ c.operators.radialProfile U) :
    (contextFrame c n).Regular U := by
  refine ⟨hR, hRn, ?_, contDiffOn_const, contDiffOn_const⟩
  exact contDiffOn_const.add ((contDiffOn_const.mul hprofile).smul contDiffOn_const)

end NavierStokes.HarmonicResidual
