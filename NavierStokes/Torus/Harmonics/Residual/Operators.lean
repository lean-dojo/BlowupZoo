/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Correction.State
import NavierStokes.Torus.Harmonics.Residual.Linear

/-!
# Harmonic coefficient operators for the cylindrical residual

A field with finitely many angular harmonics is stored as its coefficients, following the
harmonic ansatz of Proposition 6.6 of the paper. The Laplacian, transport, gradient and nonlinear
residual act on these coefficients, and each operator evaluates to its cylindrical differential
counterpart on the lifted domain `U × ℝ`. Band limits bound the largest harmonic value `|j|`,
and products of harmonics `m` and `m′` land in band `m + m′` as in (6.31). The real projection
`(c_j + conj c_{-j}) / 2` and the removal of the zeroth harmonic prepare the angular averaging
of Step 2. A nested namespace holds the pointwise operators and their additivity over
fields of disjoint support.

## Main definitions

* `realCoefficients`, `nonconstant`: the real projection and the removal of the zeroth harmonic.
* `Frame`: the graph directions and the cylindrical radius.
* `vectorLaplacian`, `transport`, `linearResidual`, `nonlinearResidual`: the coefficient
  operators.

## Main results

* `field_linearResidual`, `field_nonlinearResidual`: the coefficient residuals evaluate to the
  residuals of the fields.
* `band_nonlinearResidual`: band `N` data have a residual in band `2N`.
* `Pointwise.nonlinearResidual_add_sub`: the change of the pointwise residual under an added
  field.
-/

noncomputable section

namespace NavierStokes.HarmonicResidual

open Set Function Filter MeasureTheory
open HarmonicFields HarmonicCalculus
open scoped Topology ContDiff BigOperators ComplexConjugate

variable {D : Type}

/-- Harmonic coefficients of a complex three-vector field. -/
abbrev VectorCoefficients (D : Type) := Fin 3 → Coefficients D

/-! ## Coefficient algebra: fields, band limits, real projection and extraction -/

/-- Fields are additive in their coefficients. -/
@[simp] theorem field_add (c d : Coefficients D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ) (p : D × ℝ) :
    field (c + d) k Φ kp p = field c k Φ kp p + field d k Φ kp p :=
  evaluate_add c d p.1 _

/-- The zero coefficients give the zero field. -/
@[simp] theorem field_zero (k : ℝ) (Φ : D → ℝ) (kp : ℤ) (p : D × ℝ) :
    field (0 : Coefficients D) k Φ kp p = 0 := evaluate_zero _ _

/-- Fields commute with negation. -/
@[simp] private theorem field_neg (c : Coefficients D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ) (p : D × ℝ) :
    field (-c) k Φ kp p = -field c k Φ kp p := (evaluateHom p.1 _).map_neg c

/-- Fields are subtractive in their coefficients. -/
@[simp] theorem field_sub (c d : Coefficients D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ) (p : D × ℝ) :
    field (c - d) k Φ kp p = field c k Φ kp p - field d k Φ kp p := (evaluateHom p.1 _).map_sub c d

/-- A constant coefficient gives an angle independent field. -/
@[simp] theorem field_constant (f : D → ℂ) (k : ℝ) (Φ : D → ℝ) (kp : ℤ) (p : D × ℝ) :
    field (constantCoefficient f) k Φ kp p = f p.1 := by
  unfold field constantCoefficient
  rw [evaluate_single, character_zero, mul_one]

/-- The complex vector field of vector coefficients. -/
noncomputable def vectorField (a : VectorCoefficients D) (k : ℝ) (Φ : D → ℝ)
    (kp : ℤ) (p : D × ℝ) : ComplexVector := fun i ↦ field (a i) k Φ kp p

/-- The frame rotation `(a_r, a_θ, a_z) ↦ (-a_θ, a_r, 0)` on coefficients. -/
noncomputable def rotate (a : VectorCoefficients D) : VectorCoefficients D := ![-a 1, a 0, 0]

/-- The frame rotation acts on fields by the angular generator. -/
@[simp] private theorem vectorField_rotate (a : VectorCoefficients D) (k : ℝ) (Φ : D → ℝ)
    (kp : ℤ) (p : D × ℝ) :
    vectorField (rotate a) k Φ kp p = angularGenerator (vectorField a k Φ kp p) := by
  ext i
  fin_cases i <;> simp [vectorField, rotate, angularGenerator]

/-- The zero coefficients have every band limit. -/
theorem band_zero (N : ℕ) : BandLimited (0 : Coefficients D) N := fun j hj ↦ by
  simp at hj

/-- Negation keeps the band limit. -/
private theorem band_neg {c : Coefficients D} {N : ℕ} (hc : BandLimited c N) :
    BandLimited (-c) N := by
  intro j hj
  have hj' : j ∈ (-c.coeff).support := hj
  rw [Finsupp.support_neg] at hj'
  exact hc j hj'

/-- Subtraction keeps a common band limit. -/
theorem band_sub {c d : Coefficients D} {N : ℕ} (hc : BandLimited c N)
    (hd : BandLimited d N) : BandLimited (c - d) N := by
  simpa only [sub_eq_add_neg] using hc.add (band_neg hd)

/-- Multiplying by a constant coefficient keeps the band limit. -/
private theorem band_constant_mul (f : D → ℂ) {c : Coefficients D} {N : ℕ}
    (hc : BandLimited c N) : BandLimited (constantCoefficient f * c) N := by
  simpa only [zero_add] using (band_constantCoefficient f).mul hc

/-- The frame rotation keeps the band limit. -/
private theorem band_rotate {a : VectorCoefficients D} {N : ℕ} (ha : ∀ i, BandLimited (a i) N) :
    ∀ i, BandLimited (rotate a i) N := by
  intro i
  fin_cases i
  · exact band_neg (ha 1)
  · exact ha 0
  · exact band_zero N

/-- Canonical real projection, with exactly the conjugate negative harmonics. -/
noncomputable def realCoefficients (c : Coefficients D) : Coefficients D :=
  constantCoefficient (fun _ : D ↦ (2 : ℂ)⁻¹) * (c + conjugateReverse c)

/-- The real projection is `(c_j + conj c_{-j}) / 2`. -/
@[simp] theorem realCoefficients_apply (c : Coefficients D) (j : ℤ) (x : D) :
    realCoefficients c j x = (2 : ℂ)⁻¹ * (c j x + conj (c (-j) x)) := by
  rw [realCoefficients, constantCoefficient, AddMonoidAlgebra.coeff_single_zero_mul]
  rfl

/-- The real projection commutes with subtraction. -/
theorem realCoefficients_sub (a b : Coefficients D) :
    realCoefficients (a - b) = realCoefficients a - realCoefficients b := by
  ext j x
  change realCoefficients (a - b) j x = realCoefficients a j x - realCoefficients b j x
  simp only [realCoefficients_apply]
  change (2 : ℂ)⁻¹ * (a j x - b j x + conj (a (-j) x - b (-j) x)) = _
  rw [map_sub]
  ring

/-- Real projections are conjugate symmetric. -/
theorem realCoefficients_conjugate (c : Coefficients D) :
    ConjugateSymmetric (realCoefficients c) := by
  intro j x
  have htwo : conj (2 : ℂ) = (2 : ℂ) := Complex.conj_ofReal 2
  simp [realCoefficients_apply, map_mul, map_add, htwo, add_comm]

/-- Conjugate symmetric coefficients are their own real projection. -/
theorem realCoefficients_eq_self {c : Coefficients D} (hc : ConjugateSymmetric c) :
    realCoefficients c = c := by
  ext j x
  rw [realCoefficients_apply, hc j x]
  simp
  ring

/-- The real projection evaluates to the real part of the field. -/
theorem field_realCoefficients (c : Coefficients D) (k : ℝ) (Φ : D → ℝ)
    (kp : ℤ) (p : D × ℝ) :
    field (realCoefficients c) k Φ kp p = ((field c k Φ kp p).re : ℂ) := by
  simp only [realCoefficients, HarmonicFields.field_mul, field_constant, field_add]
  rw [show field (conjugateReverse c) k Φ kp p = conj (field c k Φ kp p) from
    evaluate_conjugateReverse c p.1 _]
  rw [Complex.add_conj]
  push_cast
  ring

/-- Real projection keeps the band limit. -/
theorem band_realCoefficients {c : Coefficients D} {N : ℕ} (hc : BandLimited c N) :
    BandLimited (realCoefficients c) N := by
  refine band_constant_mul _ (hc.add fun j hj ↦ ?_)
  have hj' : -j ∈ c.support := by
    by_contra hh
    apply Finsupp.mem_support_iff.mp hj
    ext x
    simp [Finsupp.notMem_support_iff.mp hh]
  simpa only [Int.natAbs_neg] using hc (-j) hj'

/-- Extraction is integration against the conjugate carrier, including its slow phase. -/
noncomputable def extract (f : D × ℝ → ℂ) (k : ℝ) (Φ : D → ℝ) (kp j : ℤ)
    (x : D) : ℂ :=
  angularMean (fun θ ↦ f (x, θ) *
    field (AddMonoidAlgebra.single (-j) (fun _ : D ↦ (1 : ℂ))) k Φ kp (x, θ))

/-- Extraction recovers each coefficient of a field when `kp ≠ 0`. -/
theorem extract_field (c : Coefficients D) (k : ℝ) (Φ : D → ℝ)
    {kp : ℤ} (hkp : kp ≠ 0) (j : ℤ) (x : D) :
    extract (field c k Φ kp) k Φ kp j x = c j x := by
  unfold extract
  simp_rw [← HarmonicFields.field_mul]
  rw [angularMean_field _ k Φ hkp x]
  change (c * AddMonoidAlgebra.single (-j) (fun _ : D ↦ (1 : ℂ))).coeff 0 x = _
  rw [AddMonoidAlgebra.coeff_mul_single_apply]
  simp

/-- The coefficients with the zeroth harmonic removed. -/
noncomputable def nonconstant (c : Coefficients D) : Coefficients D := c.erase 0

/-- Removing the zeroth harmonic subtracts its constant coefficient. -/
theorem nonconstant_eq_sub (c : Coefficients D) :
    nonconstant c = c - constantCoefficient (c 0) := by
  ext j x
  change c.erase 0 j x = c j x - Finsupp.single 0 (c 0) j x
  by_cases hj : j = 0
  · simp [hj]
  · simp [Finsupp.erase_ne hj, hj]

/-- Removing the zeroth harmonic subtracts its value from the field. -/
theorem field_nonconstant (c : Coefficients D) (k : ℝ) (Φ : D → ℝ)
    (kp : ℤ) (p : D × ℝ) :
    field (nonconstant c) k Φ kp p = field c k Φ kp p - c 0 p.1 := by
  rw [nonconstant_eq_sub, field_sub, field_constant]

/-- Removing the zeroth harmonic keeps conjugate symmetry. -/
theorem nonconstant_conjugate {c : Coefficients D} (hc : ConjugateSymmetric c) :
    ConjugateSymmetric (nonconstant c) := by
  intro j x
  by_cases hj : j = 0
  · simp [nonconstant, hj]
  · simp [nonconstant, Finsupp.erase_ne hj, Finsupp.erase_ne (neg_ne_zero.mpr hj), hc j x]

/-- Removing the zeroth harmonic keeps the band limit. -/
theorem band_nonconstant {c : Coefficients D} {N : ℕ} (hc : BandLimited c N) :
    BandLimited (nonconstant c) N := by
  intro j hj
  exact hc j ((Finset.mem_erase.mp (show j ∈ c.support.erase 0 by
    simpa only [nonconstant, HarmonicFields.Coefficients.support, AddMonoidAlgebra.coeff_erase,
      Finsupp.support_erase] using hj)).2)

/-! ## Operators on the lifted domain -/

section Operators

variable [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The lift `U × ℝ` of a slow domain to the angular variable. -/
noncomputable def liftDomain (U : Set D) : Set (D × ℝ) := U ×ˢ univ

omit [NormedSpace ℝ D] in
/-- The lift of an open set is open. -/
theorem liftDomain_open {U : Set D} (hU : IsOpen U) : IsOpen (liftDomain U) :=
  hU.prod isOpen_univ

/-- The lift `(V, 0)` of a slow direction field. -/
noncomputable def liftDirection (V : D → D) (p : D × ℝ) : D × ℝ := (V p.1, 0)
/-- The angular direction `(0, 1)`. -/
noncomputable def angularDirection (_p : D × ℝ) : D × ℝ := (0, 1)

/-- A smooth spatial direction lifts to a smooth direction on the cylinder `U × ℝ`. -/
theorem liftDirection_smooth {U : Set D} {V : D → D} (hV : ContDiffOn ℝ ∞ V U) :
    ContDiffOn ℝ ∞ (liftDirection V) (liftDomain U) :=
  (hV.comp contDiffOn_fst (fun _ ↦ And.left)).prodMk contDiffOn_const

/-- Every coefficient function is smooth on `U`. -/
def SmoothCoefficients (U : Set D) (c : Coefficients D) : Prop :=
  ∀ j : ℤ, ContDiffOn ℝ ∞ (c j) U

/-- The zero coefficients are smooth. -/
theorem smoothCoefficients_zero (U : Set D) : SmoothCoefficients U 0 := fun _ ↦ contDiffOn_const

/-- Smooth coefficients are closed under addition. -/
theorem SmoothCoefficients.add {U : Set D} {c d : Coefficients D}
    (hc : SmoothCoefficients U c) (hd : SmoothCoefficients U d) : SmoothCoefficients U (c + d) :=
  fun j ↦ (hc j).add (hd j)

/-- Smooth coefficients are closed under negation. -/
theorem SmoothCoefficients.neg {U : Set D} {c : Coefficients D}
    (hc : SmoothCoefficients U c) : SmoothCoefficients U (-c) := fun j ↦ (hc j).neg

/-- Smooth coefficients are closed under subtraction. -/
theorem SmoothCoefficients.sub {U : Set D} {c d : Coefficients D}
    (hc : SmoothCoefficients U c) (hd : SmoothCoefficients U d) : SmoothCoefficients U (c - d) :=
  fun j ↦ (hc j).sub (hd j)

/-- Smooth coefficients are closed under convolution. -/
theorem SmoothCoefficients.mul {U : Set D} {c d : Coefficients D}
    (hc : SmoothCoefficients U c) (hd : SmoothCoefficients U d) : SmoothCoefficients U (c * d) := by
  intro j
  have he : (c * d) j = fun x ↦ ∑ i ∈ c.support, c i x * d (j - i) x := by
    funext x
    exact HarmonicFields.convolution_apply c d j x
  rw [he]
  exact ContDiffOn.sum (fun i _ ↦ (hc i).mul (hd (j - i)))

/-- A smooth function gives smooth constant coefficients. -/
theorem smoothCoefficients_constant {U : Set D} {f : D → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) : SmoothCoefficients U (constantCoefficient f) := by
  intro j
  by_cases hj : j = 0
  · simpa [constantCoefficient, hj] using hf
  · change ContDiffOn ℝ ∞ ((Finsupp.single (0 : ℤ) f) j) U
    rw [Finsupp.single_eq_of_ne hj]
    exact contDiffOn_const

/-- Differentiation along a smooth field keeps coefficients smooth. -/
theorem SmoothCoefficients.differentiate {U : Set D} (hU : IsOpen U)
    {V : D → D} {Φ : D → ℝ} (hV : ContDiffOn ℝ ∞ V U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (k : ℝ) {c : Coefficients D} (hc : SmoothCoefficients U c) :
    SmoothCoefficients U (differentiate V k Φ c) :=
  fun j ↦ derivativeCoefficient_contDiffOn hU hV hΦ (hc j) k j

/-- Angular differentiation keeps coefficients smooth. -/
theorem SmoothCoefficients.angular {U : Set D} {c : Coefficients D}
    (hc : SmoothCoefficients U c) (kp : ℤ) : SmoothCoefficients U (angularDifferentiate kp c) :=
  fun j ↦ contDiffOn_const.mul (hc j)

/-- Smooth coefficients and phase give a smooth field on the lifted domain. -/
theorem field_smoothOn {U : Set D} {c : Coefficients D} (hc : SmoothCoefficients U c)
    {Φ : D → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ U) (k : ℝ) (kp : ℤ) :
    ContDiffOn ℝ ∞ (field c k Φ kp) (liftDomain U) := by
  have hfst : MapsTo (Prod.fst : D × ℝ → D) (liftDomain U) U := fun _ hp ↦ hp.1
  have hphase : ContDiffOn ℝ ∞ (fun p : D × ℝ ↦ k * Φ p.1 + (kp : ℝ) * p.2) (liftDomain U) :=
    (contDiffOn_const.mul (hΦ.comp contDiffOn_fst hfst)).add
      (contDiffOn_const.mul contDiffOn_snd)
  unfold field evaluate HarmonicFields.Coefficients.sum Finsupp.sum
  apply ContDiffOn.sum
  intro j _
  apply ((hc j).comp contDiffOn_fst hfst).mul
  unfold character
  exact ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hphase)).mul
    contDiffOn_const).cexp

/-- Differentiation along the angular direction is the angle derivative. -/
theorem along_angularDirection {f : D × ℝ → ℂ} {x : D} {θ : ℝ}
    (hf : DifferentiableAt ℝ f (x, θ)) :
    along angularDirection f (x, θ) = deriv (fun t ↦ f (x, t)) θ := by
  have hi : HasDerivAt (fun t : ℝ ↦ (x, t)) (0, 1) θ :=
    (hasDerivAt_const θ x).prodMk (hasDerivAt_id θ)
  have hd := hf.hasFDerivAt.comp_hasDerivAt θ hi
  exact hd.deriv.symm

/-- Coefficient differentiation along `V` is differentiation of the field along the lift of `V`. -/
theorem field_differentiate {U : Set D} (hU : IsOpen U) {c : Coefficients D}
    (hc : SmoothCoefficients U c) {Φ : D → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (V : D → D) (k : ℝ) (kp : ℤ) {p : D × ℝ} (hp : p ∈ liftDomain U) :
    field (differentiate V k Φ c) k Φ kp p = along (liftDirection V) (field c k Φ kp) p := by
  rcases p with ⟨x, θ⟩
  have hf := ((field_smoothOn hc hΦ k kp).contDiffAt
    ((liftDomain_open hU).mem_nhds hp)).differentiableAt (by simp)
  have hi : HasFDerivAt (fun y : D ↦ (y, θ))
      ((ContinuousLinearMap.id ℝ D).prod (0 : D →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const θ x)
  have hd := hf.hasFDerivAt.comp x hi
  simp only [Function.comp_def] at hd
  have hl : along (liftDirection V) (field c k Φ kp) (x, θ) =
      along V (fun y ↦ field c k Φ kp (y, θ)) x := by
    unfold along liftDirection
    rw [hd.fderiv]
    rfl
  rw [hl]
  exact (along_field_slow V k Φ kp c θ
    ((hΦ.contDiffAt (hU.mem_nhds hp.1)).differentiableAt (by simp))
    (fun j _ ↦ ((hc j).contDiffAt (hU.mem_nhds hp.1)).differentiableAt (by simp))).symm

/-- Angular coefficient differentiation is the angle derivative of the field. -/
theorem field_angularDifferentiate {U : Set D} (hU : IsOpen U) {c : Coefficients D}
    (hc : SmoothCoefficients U c) {Φ : D → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (k : ℝ) (kp : ℤ) {p : D × ℝ} (hp : p ∈ liftDomain U) :
    field (angularDifferentiate kp c) k Φ kp p = along angularDirection (field c k Φ kp) p := by
  rcases p with ⟨x, θ⟩
  have hd := ((field_smoothOn hc hΦ k kp).contDiffAt
    ((liftDomain_open hU).mem_nhds hp)).differentiableAt (by simp)
  rw [along_angularDirection hd]
  exact (field_hasDerivAt_angle c k Φ kp x θ).deriv.symm

/-- The directions and the cylindrical radius of one normalized graph. -/
structure Frame (D : Type) where
  /-- The cylindrical radius `R`. -/
  radius : D → ℝ
  /-- The radial graph direction of `D_r`. -/
  radial : D → D
  /-- The axial graph direction of `D_z`. -/
  axial : D → D
  /-- The time graph direction of `D_t`. -/
  time : D → D
  /-- The viscosity multiplying the vector Laplacian. -/
  viscosity : ℝ

/-- The coefficients of the cylindrical scalar Laplacian `D_r² + R⁻¹ D_r + R⁻² ∂_θ² + D_z²`. -/
noncomputable def scalarLaplacian (g : Frame D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
    (c : Coefficients D) : Coefficients D :=
  differentiate g.radial k Φ (differentiate g.radial k Φ c) +
    constantCoefficient (fun x ↦ ((g.radius x)⁻¹ : ℝ) : D → ℂ) * differentiate g.radial k Φ c +
    constantCoefficient (fun x ↦ (((g.radius x) ^ 2)⁻¹ : ℝ) : D → ℂ) *
      angularDifferentiate kp (angularDifferentiate kp c) +
    differentiate g.axial k Φ (differentiate g.axial k Φ c)

/-- The coefficients of the cylindrical vector Laplacian, including the frame connection terms. -/
noncomputable def vectorLaplacian (g : Frame D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
    (a : VectorCoefficients D) : VectorCoefficients D := fun i ↦
  scalarLaplacian g k Φ kp (a i) +
    constantCoefficient (fun x ↦ (((g.radius x) ^ 2)⁻¹ : ℝ) : D → ℂ) *
      (constantCoefficient (fun _ : D ↦ (2 : ℂ)) *
          rotate (fun j ↦ angularDifferentiate kp (a j)) i +
        rotate (rotate a) i)

/-- The coefficients of the cylindrical advection `(a · ∇) b`, including the frame rotation term. -/
noncomputable def transport (g : Frame D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
    (a b : VectorCoefficients D) : VectorCoefficients D := fun i ↦
  a 0 * differentiate g.radial k Φ (b i) +
    (a 1 * constantCoefficient (fun x ↦ ((g.radius x : ℂ)⁻¹))) *
      (angularDifferentiate kp (b i) + rotate b i) +
    a 2 * differentiate g.axial k Φ (b i)

/-- The coefficients of the cylindrical gradient `(D_r p, R⁻¹ ∂_θ p, D_z p)`. -/
noncomputable def gradient (g : Frame D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
    (p : Coefficients D) : VectorCoefficients D :=
  ![differentiate g.radial k Φ p,
    constantCoefficient (fun x ↦ ((g.radius x)⁻¹ : ℝ) : D → ℂ) * angularDifferentiate kp p,
    differentiate g.axial k Φ p]

/-- The coefficients of the linearized residual `∂_t a + (B · ∇) a + (a · ∇) B + ∇p - ν Δa`. -/
noncomputable def linearResidual (g : Frame D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
    (B a : VectorCoefficients D) (p : Coefficients D) : VectorCoefficients D := fun i ↦
  differentiate g.time k Φ (a i) + transport g k Φ kp B a i + transport g k Φ kp a B i +
    gradient g k Φ kp p i -
    constantCoefficient (fun _ : D ↦ (g.viscosity : ℂ)) * vectorLaplacian g k Φ kp a i

/-- The coefficients of the Navier–Stokes residual of `B + a`: the linear residual plus
`(a · ∇) a`. -/
noncomputable def nonlinearResidual (g : Frame D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
    (B a : VectorCoefficients D) (p : Coefficients D) : VectorCoefficients D := fun i ↦
  linearResidual g k Φ kp B a p i + transport g k Φ kp a a i

/-- The transport coefficients evaluate to the cylindrical advection of the fields. -/
theorem field_transport {U : Set D} (hU : IsOpen U) (g : Frame D)
    (a : VectorCoefficients D) {b : VectorCoefficients D}
    (hb : ∀ i, SmoothCoefficients U (b i))
    {Φ : D → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ U) (k : ℝ) (kp : ℤ)
    {p : D × ℝ} (hp : p ∈ liftDomain U) :
    vectorField (transport g k Φ kp a b) k Φ kp p =
      LinearWaveResidual.transport (fun q ↦ g.radius q.1) (liftDirection g.radial)
        angularDirection (liftDirection g.axial) (vectorField a k Φ kp)
          (vectorField b k Φ kp) p := by
  ext i
  change field (transport g k Φ kp a b i) k Φ kp p = _
  simp only [transport, field_add, HarmonicFields.field_mul, field_constant,
    field_differentiate hU (hb i) hΦ g.radial k kp hp,
    field_differentiate hU (hb i) hΦ g.axial k kp hp,
    field_angularDifferentiate hU (hb i) hΦ k kp hp]
  change _ + (_ * _) * (_ + vectorField (rotate b) k Φ kp p i) + _ = _
  rw [vectorField_rotate]
  rfl

/-- The linear residual coefficients evaluate to the linearized residual of the fields. -/
theorem field_linearResidual {U : Set D} (hU : IsOpen U) (g : Frame D)
    (hr : ContDiffOn ℝ ∞ g.radial U) (hz : ContDiffOn ℝ ∞ g.axial U)
    {B a : VectorCoefficients D} (hB : ∀ i, SmoothCoefficients U (B i))
    (ha : ∀ i, SmoothCoefficients U (a i)) {c : Coefficients D} (hc : SmoothCoefficients U c)
    {Φ : D → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ U) (k : ℝ) (kp : ℤ)
    {p : D × ℝ} (hp : p ∈ liftDomain U) :
    vectorField (linearResidual g k Φ kp B a c) k Φ kp p =
      LinearWaveResidual.linearResidual g.viscosity (fun q ↦ g.radius q.1)
        (liftDirection g.radial) angularDirection (liftDirection g.axial)
        (liftDirection g.time) (vectorField B k Φ kp) (vectorField a k Φ kp)
        (field c k Φ kp) p := by
  have hv : vectorField (vectorLaplacian g k Φ kp a) k Φ kp p =
      cylindricalVectorLaplacian (fun q ↦ g.radius q.1) (liftDirection g.radial)
        angularDirection (liftDirection g.axial) (vectorField a k Φ kp) p := by
    have hang : vectorField (fun i ↦ angularDifferentiate kp (a i)) k Φ kp p =
        fun i ↦ along angularDirection (fun q ↦ vectorField a k Φ kp q i) p := by
      ext i
      exact field_angularDifferentiate hU (ha i) hΦ k kp hp
    ext i
    have hs : field (scalarLaplacian g k Φ kp (a i)) k Φ kp p =
        cylindricalLaplacian (fun q ↦ g.radius q.1) (liftDirection g.radial)
          angularDirection (liftDirection g.axial) (field (a i) k Φ kp) p := by
      have h2 {V : D → D} (hV : ContDiffOn ℝ ∞ V U) :
          field (differentiate V k Φ (differentiate V k Φ (a i))) k Φ kp p =
            along (liftDirection V) (along (liftDirection V) (field (a i) k Φ kp)) p := by
        rw [field_differentiate hU ((ha i).differentiate hU hV hΦ k) hΦ V k kp hp]
        exact along_congr (liftDomain_open hU)
          (fun _ hy ↦ field_differentiate hU (ha i) hΦ V k kp hy) hp
      have hθ : field (angularDifferentiate kp (angularDifferentiate kp (a i))) k Φ kp p =
          along angularDirection (along angularDirection (field (a i) k Φ kp)) p := by
        rw [field_angularDifferentiate hU ((ha i).angular kp) hΦ k kp hp]
        exact along_congr (liftDomain_open hU)
          (fun _ hy ↦ field_angularDifferentiate hU (ha i) hΦ k kp hy) hp
      simp only [scalarLaplacian, field_add, HarmonicFields.field_mul, field_constant, h2 hr,
        h2 hz, field_differentiate hU (ha i) hΦ g.radial k kp hp, hθ, cylindricalLaplacian,
        Complex.real_smul]
    change field (vectorLaplacian g k Φ kp a i) k Φ kp p = _
    simp only [vectorLaplacian, field_add, HarmonicFields.field_mul, field_constant]
    rw [hs]
    change _ + _ * ((2 : ℂ) * vectorField (rotate _) k Φ kp p i +
      vectorField (rotate (rotate a)) k Φ kp p i) = _
    rw [vectorField_rotate, vectorField_rotate, vectorField_rotate, hang]
    rfl
  have hg : vectorField (gradient g k Φ kp c) k Φ kp p =
      LinearWaveResidual.gradient (fun q ↦ g.radius q.1) (liftDirection g.radial)
        angularDirection (liftDirection g.axial) (field c k Φ kp) p := by
    ext i
    fin_cases i <;> simp [gradient, vectorField, LinearWaveResidual.gradient,
      HarmonicFields.field_mul, field_differentiate hU hc hΦ _ k kp hp,
      field_angularDifferentiate hU hc hΦ k kp hp, Complex.real_smul]
  ext i
  change field (linearResidual g k Φ kp B a c i) k Φ kp p = _
  simp only [linearResidual, field_sub, field_add, HarmonicFields.field_mul, field_constant,
    field_differentiate hU (ha i) hΦ g.time k kp hp]
  change _ + vectorField (transport _ _ _ _ _ _) k Φ kp p i +
    vectorField (transport _ _ _ _ _ _) k Φ kp p i +
    vectorField (gradient _ _ _ _ _) k Φ kp p i -
    _ * vectorField (vectorLaplacian _ _ _ _ _) k Φ kp p i = _
  rw [field_transport hU g B ha hΦ k kp hp, field_transport hU g a hB hΦ k kp hp,
    hg, hv]
  rfl

/-- The nonlinear residual coefficients evaluate to the nonlinear residual of the fields. -/
theorem field_nonlinearResidual {U : Set D} (hU : IsOpen U) (g : Frame D)
    (hr : ContDiffOn ℝ ∞ g.radial U) (hz : ContDiffOn ℝ ∞ g.axial U)
    {B a : VectorCoefficients D} (hB : ∀ i, SmoothCoefficients U (B i))
    (ha : ∀ i, SmoothCoefficients U (a i)) {c : Coefficients D} (hc : SmoothCoefficients U c)
    {Φ : D → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ U) (k : ℝ) (kp : ℤ)
    {p : D × ℝ} (hp : p ∈ liftDomain U) :
    vectorField (nonlinearResidual g k Φ kp B a c) k Φ kp p =
      LinearWaveResidual.linearResidual g.viscosity (fun q ↦ g.radius q.1)
        (liftDirection g.radial) angularDirection (liftDirection g.axial)
        (liftDirection g.time) (vectorField B k Φ kp) (vectorField a k Φ kp)
        (field c k Φ kp) p +
      LinearWaveResidual.transport (fun q ↦ g.radius q.1) (liftDirection g.radial)
        angularDirection (liftDirection g.axial) (vectorField a k Φ kp)
        (vectorField a k Φ kp) p := by
  ext i
  change field (linearResidual _ _ _ _ _ _ _ i + transport _ _ _ _ _ _ i) _ _ _ _ = _
  rw [field_add]
  exact congrFun (congrArg₂ (· + ·) (field_linearResidual hU g hr hz hB ha hc hΦ k kp hp)
    (field_transport hU g a ha hΦ k kp hp)) i

/-! ## Band limits and smoothness of the operators -/

/-- Transport adds band limits. -/
private theorem band_transport (g : Frame D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
    {a b : VectorCoefficients D} {M N : ℕ}
    (ha : ∀ i, BandLimited (a i) M) (hb : ∀ i, BandLimited (b i) N) :
    ∀ i, BandLimited (transport g k Φ kp a b i) (M + N) := fun i ↦
  (((ha 0).mul ((hb i).differentiate _ _ _)).add
    (((ha 1).mul (band_constantCoefficient _)).mul
      (((hb i).angularDifferentiate kp).add (band_rotate hb i)))).add
    ((ha 2).mul ((hb i).differentiate _ _ _))

/-- The nonlinear residual about a constant base `B` of fields with band limit `N` has band
limit `2N`. The bound concerns harmonic values `|j|`, not the number of terms. -/
theorem band_nonlinearResidual (g : Frame D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
    {B a : VectorCoefficients D} {c : Coefficients D} {N : ℕ}
    (hB : ∀ i, BandLimited (B i) 0) (ha : ∀ i, BandLimited (a i) N)
    (hc : BandLimited c N) :
    ∀ i, BandLimited (nonlinearResidual g k Φ kp B a c i) (N + N) := by
  intro i
  have hL {c : Coefficients D} (hc : BandLimited c N) :
      BandLimited (scalarLaplacian g k Φ kp c) N :=
    (((hc.differentiate _ _ _).differentiate _ _ _).add
      (band_constant_mul _ (hc.differentiate _ _ _))).add
      (band_constant_mul _ ((hc.angularDifferentiate kp).angularDifferentiate kp)) |>.add
        ((hc.differentiate _ _ _).differentiate _ _ _)
  have hV : BandLimited (vectorLaplacian g k Φ kp a i) N :=
    (hL (ha i)).add (band_constant_mul _ ((band_constant_mul _ (band_rotate
      (fun j ↦ (ha j).angularDifferentiate kp) i)).add (band_rotate (band_rotate ha) i)))
  have hG : BandLimited (gradient g k Φ kp c i) N := by
    fin_cases i
    · exact hc.differentiate _ _ _
    · exact band_constant_mul _ (hc.angularDifferentiate kp)
    · exact hc.differentiate _ _ _
  have hBa : BandLimited (transport g k Φ kp B a i) N := by
    simpa only [zero_add] using band_transport g k Φ kp hB ha i
  have haB : BandLimited (transport g k Φ kp a B i) N := by
    simpa only [add_zero] using band_transport g k Φ kp ha hB i
  exact ((band_sub ((((ha i).differentiate _ _ _).add hBa).add haB |>.add hG)
    (band_constant_mul _ hV)).mono (Nat.le_add_right _ _)).add (band_transport g k Φ kp ha ha i)

/-- Conjugate reversal keeps coefficients smooth. -/
theorem SmoothCoefficients.conjugateReverse {U : Set D} {c : Coefficients D}
    (hc : SmoothCoefficients U c) : SmoothCoefficients U (conjugateReverse c) :=
  fun j ↦ Complex.conjCLE.contDiff.comp_contDiffOn (hc (-j))

/-- Real projection keeps coefficients smooth. -/
theorem SmoothCoefficients.realCoefficients {U : Set D} {c : Coefficients D}
    (hc : SmoothCoefficients U c) : SmoothCoefficients U (realCoefficients c) :=
  (smoothCoefficients_constant contDiffOn_const).mul (hc.add hc.conjugateReverse)

/-- Removing the zeroth harmonic keeps coefficients smooth. -/
theorem SmoothCoefficients.nonconstant {U : Set D} {c : Coefficients D}
    (hc : SmoothCoefficients U c) : SmoothCoefficients U (nonconstant c) := by
  rw [nonconstant_eq_sub]
  exact hc.sub (smoothCoefficients_constant (hc 0))

namespace Pointwise

/-- The angular generator is additive. -/
theorem angularGenerator_add (a b : ComplexVector) :
    angularGenerator (a + b) = angularGenerator a + angularGenerator b := by
  ext i
  fin_cases i <;> simp [angularGenerator]
  abel

/-- Cylindrical advection is additive in the advecting field. -/
private theorem transport_add_left (R : D → ℝ) (Vr Vθ Vz : D → D)
    (a b v : D → ComplexVector) (x : D) :
    LinearWaveResidual.transport R Vr Vθ Vz (a + b) v x =
      LinearWaveResidual.transport R Vr Vθ Vz a v x +
        LinearWaveResidual.transport R Vr Vθ Vz b v x := by
  ext i
  simp only [LinearWaveResidual.transport, Pi.add_apply]
  ring

/-- Cylindrical advection is additive in the advected field. -/
private theorem transport_add_right (R : D → ℝ) (Vr Vθ Vz : D → D)
    (u a b : D → ComplexVector) {x : D}
    (ha : ∀ i, DifferentiableAt ℝ (fun y ↦ a y i) x)
    (hb : ∀ i, DifferentiableAt ℝ (fun y ↦ b y i) x) :
    LinearWaveResidual.transport R Vr Vθ Vz u (a + b) x =
      LinearWaveResidual.transport R Vr Vθ Vz u a x +
        LinearWaveResidual.transport R Vr Vθ Vz u b x := by
  ext i
  simp only [LinearWaveResidual.transport, Pi.add_apply, angularGenerator_add,
    along_add _ (ha i) (hb i)]
  ring

/-- The linearized residual is additive on smooth fields. -/
private theorem linearResidual_add {U : Set D} (hU : IsOpen U) (ε : ℝ) (R : D → ℝ)
    {Vr Vθ Vz : D → D} (Vt : D → D) (hr : ContDiffOn ℝ ∞ Vr U)
    (hθ : ContDiffOn ℝ ∞ Vθ U) (hz : ContDiffOn ℝ ∞ Vz U)
    (B a b : D → ComplexVector) (p q : D → ℂ)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ b y i) U)
    (hp : ContDiffOn ℝ ∞ p U) (hq : ContDiffOn ℝ ∞ q U)
    {x : D} (hx : x ∈ U) :
    LinearWaveResidual.linearResidual ε R Vr Vθ Vz Vt B (a + b) (p + q) x =
      LinearWaveResidual.linearResidual ε R Vr Vθ Vz Vt B a p x +
        LinearWaveResidual.linearResidual ε R Vr Vθ Vz Vt B b q x := by
  have da i := ((ha i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have db i := ((hb i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have dp := (hp.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have dq := (hq.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hL : cylindricalVectorLaplacian R Vr Vθ Vz (a + b) x =
      cylindricalVectorLaplacian R Vr Vθ Vz a x + cylindricalVectorLaplacian R Vr Vθ Vz b x := by
    have hadd {f g : D → ℂ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
        cylindricalLaplacian R Vr Vθ Vz (f + g) x =
          cylindricalLaplacian R Vr Vθ Vz f x + cylindricalLaplacian R Vr Vθ Vz g x := by
      have hd {h : D → ℂ} (hh : ContDiffOn ℝ ∞ h U) {y : D} (hy : y ∈ U) :
          DifferentiableAt ℝ h y := (hh.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      have h2 {V : D → D} (hV : ContDiffOn ℝ ∞ V U) :
          along V (along V (f + g)) x = along V (along V f) x + along V (along V g) x := by
        have heq : EqOn (along V (f + g)) (along V f + along V g) U :=
          fun y hy ↦ along_add V (hd hf hy) (hd hg hy)
        rw [along_congr hU heq hx]
        exact along_add V (hd (contDiffOn_along hU hV hf) hx) (hd (contDiffOn_along hU hV hg) hx)
      have h1 : along Vr (f + g) x = along Vr f x + along Vr g x :=
        along_add Vr (hd hf hx) (hd hg hx)
      simp only [cylindricalLaplacian, h2 hr, h2 hθ, h2 hz, h1, smul_add]
      abel
    have hL i : cylindricalLaplacian R Vr Vθ Vz (fun y ↦ a y i + b y i) x =
        cylindricalLaplacian R Vr Vθ Vz (fun y ↦ a y i) x +
          cylindricalLaplacian R Vr Vθ Vz (fun y ↦ b y i) x :=
      hadd (ha i) (hb i)
    have hD i := along_add Vθ
      (((ha i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      (((hb i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    ext i
    fin_cases i <;>
      simp [cylindricalVectorLaplacian, angularGenerator, hL 0, hL 1, hL 2,
        hD 0, hD 1, Complex.real_smul] <;> ring
  have hG : LinearWaveResidual.gradient R Vr Vθ Vz (p + q) x =
      LinearWaveResidual.gradient R Vr Vθ Vz p x + LinearWaveResidual.gradient R Vr Vθ Vz q x := by
    ext i
    have hd (V : D → D) : along V (p + q) x = along V p x + along V q x := along_add V dp dq
    fin_cases i <;> simp [LinearWaveResidual.gradient, hd, smul_add]
  ext i
  simp only [LinearWaveResidual.linearResidual, Pi.add_apply, along_add _ (da i) (db i),
    transport_add_left, transport_add_right R Vr Vθ Vz B a b da db, hG, hL]
  ring

/-- Exact residual of a perturbation of a fixed base, before the virtual
stress and the separately retained base residual are added. -/
noncomputable def nonlinearResidual (ε : ℝ) (R : D → ℝ) (Vr Vθ Vz Vt : D → D)
    (B a : D → ComplexVector) (p : D → ℂ) (x : D) : ComplexVector :=
  LinearWaveResidual.linearResidual ε R Vr Vθ Vz Vt B a p x +
    LinearWaveResidual.transport R Vr Vθ Vz a a x

/-- The nonlinear residual of `a + b` minus that of `a` is the linear residual of `b` plus the two
cross advections and `(b · ∇) b`. -/
theorem nonlinearResidual_add_sub {U : Set D} (hU : IsOpen U) (ε : ℝ) (R : D → ℝ)
    {Vr Vθ Vz : D → D} (Vt : D → D) (hr : ContDiffOn ℝ ∞ Vr U)
    (hθ : ContDiffOn ℝ ∞ Vθ U) (hz : ContDiffOn ℝ ∞ Vz U)
    (B a b : D → ComplexVector) (p q : D → ℂ)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ b y i) U)
    (hp : ContDiffOn ℝ ∞ p U) (hq : ContDiffOn ℝ ∞ q U)
    {x : D} (hx : x ∈ U) :
    nonlinearResidual ε R Vr Vθ Vz Vt B (a + b) (p + q) x -
        nonlinearResidual ε R Vr Vθ Vz Vt B a p x =
      LinearWaveResidual.linearResidual ε R Vr Vθ Vz Vt B b q x +
        LinearWaveResidual.transport R Vr Vθ Vz a b x +
        LinearWaveResidual.transport R Vr Vθ Vz b a x +
        LinearWaveResidual.transport R Vr Vθ Vz b b x := by
  have da i := ((ha i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have db i := ((hb i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [nonlinearResidual, linearResidual_add hU ε R Vt hr hθ hz B a b p q ha hb hp hq hx,
    transport_add_left, transport_add_right R Vr Vθ Vz a a b da db,
    transport_add_right R Vr Vθ Vz b a b da db, nonlinearResidual]
  abel

/-- Advection is additive over finite sums in the advecting field. -/
theorem transport_sum_left {ι : Type*} (s : Finset ι) (R : D → ℝ) (Vr Vθ Vz : D → D)
    (u : ι → D → ComplexVector) (v : D → ComplexVector) (x : D) :
    LinearWaveResidual.transport R Vr Vθ Vz (∑ l ∈ s, u l) v x =
      ∑ l ∈ s, LinearWaveResidual.transport R Vr Vθ Vz (u l) v x :=
  map_sum (AddMonoidHom.mk' (fun u ↦ LinearWaveResidual.transport R Vr Vθ Vz u v x)
    (transport_add_left R Vr Vθ Vz · · v x)) u s

/-- Advection is additive over finite sums in the advected field. -/
theorem transport_sum_right {ι : Type*} (s : Finset ι) (R : D → ℝ) (Vr Vθ Vz : D → D)
    (u : D → ComplexVector) (v : ι → D → ComplexVector) {x : D}
    (hv : ∀ l ∈ s, ∀ i, DifferentiableAt ℝ (fun y ↦ v l y i) x) :
    LinearWaveResidual.transport R Vr Vθ Vz u (∑ l ∈ s, v l) x =
      ∑ l ∈ s, LinearWaveResidual.transport R Vr Vθ Vz u (v l) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      ext i
      fin_cases i <;> simp [LinearWaveResidual.transport, along, angularGenerator]
  | @insert l s hl ih =>
      rw [Finset.sum_insert hl, Finset.sum_insert hl]
      have hlv := hv l (Finset.mem_insert_self l s)
      have hsv := fun j hj ↦ hv j (Finset.mem_insert_of_mem hj)
      have hsum (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ (∑ j ∈ s, v j) y i) x := by fun_prop
      rw [transport_add_right R Vr Vθ Vz u (v l) _ hlv hsum, ih hsv]

/-- The linearized residual is additive over finite sums. -/
theorem linearResidual_sum {ι : Type*} (s : Finset ι) {U : Set D} (hU : IsOpen U)
    (ε : ℝ) (R : D → ℝ) {Vr Vθ Vz : D → D} (Vt : D → D)
    (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U) (hz : ContDiffOn ℝ ∞ Vz U)
    (B : D → ComplexVector) (u : ι → D → ComplexVector) (p : ι → D → ℂ)
    (hu : ∀ l ∈ s, ∀ i, ContDiffOn ℝ ∞ (fun y ↦ u l y i) U)
    (hp : ∀ l ∈ s, ContDiffOn ℝ ∞ (p l) U) {x : D} (hx : x ∈ U) :
    LinearWaveResidual.linearResidual ε R Vr Vθ Vz Vt B (∑ l ∈ s, u l) (∑ l ∈ s, p l) x =
      ∑ l ∈ s, LinearWaveResidual.linearResidual ε R Vr Vθ Vz Vt B (u l) (p l) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hzero (V : D → D) : along V (fun _ : D ↦ (0 : ℂ)) = 0 := by
        funext y
        simp [along]
      ext i
      fin_cases i <;>
        simp [LinearWaveResidual.linearResidual, LinearWaveResidual.transport,
          LinearWaveResidual.gradient, cylindricalVectorLaplacian, cylindricalLaplacian,
          hzero, along, angularGenerator]
  | @insert l s hl ih =>
      rw [Finset.sum_insert hl, Finset.sum_insert hl, Finset.sum_insert hl]
      have hlu := hu l (Finset.mem_insert_self l s)
      have hlp := hp l (Finset.mem_insert_self l s)
      have hsu := fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
      have hsp := fun j hj ↦ hp j (Finset.mem_insert_of_mem hj)
      have hsum (i : Fin 3) : ContDiffOn ℝ ∞ (fun y ↦ (∑ j ∈ s, u j) y i) U := by
        simpa only [Finset.sum_apply] using ContDiffOn.sum (fun j hj ↦ hsu j hj i)
      have hsump : ContDiffOn ℝ ∞ (∑ j ∈ s, p j) U := by
        convert! ContDiffOn.sum hsp using 1
        ext y
        simp only [Finset.sum_apply]
      rw [linearResidual_add hU ε R Vt hr hθ hz B (u l) _ (p l) _ hlu hsum hlp
        hsump hx, ih hsu hsp]

/-- The nonlinear residual of a mean change plus waves about a base. -/
theorem nonlinearResidual_mean_add {U : Set D} (hU : IsOpen U)
    (ε : ℝ) (R : D → ℝ) {Vr Vθ Vz : D → D} (Vt : D → D)
    (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U) (hz : ContDiffOn ℝ ∞ Vz U)
    (B M a : D → ComplexVector) (p q : D → ℂ)
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ B y i) U)
    (hM : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ M y i) U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) U)
    (hp : ContDiffOn ℝ ∞ p U) (hq : ContDiffOn ℝ ∞ q U)
    {x : D} (hx : x ∈ U) :
    nonlinearResidual ε R Vr Vθ Vz Vt B (M + a) (p + q) x =
      nonlinearResidual ε R Vr Vθ Vz Vt B M p x +
      nonlinearResidual ε R Vr Vθ Vz Vt (B + M) a q x := by
  have he := nonlinearResidual_add_sub hU ε R Vt hr hθ hz B M a p q hM ha hp hq hx
  have hb' : nonlinearResidual ε R Vr Vθ Vz Vt (B + M) a q x =
      LinearWaveResidual.linearResidual ε R Vr Vθ Vz Vt B a q x +
      LinearWaveResidual.transport R Vr Vθ Vz M a x +
      LinearWaveResidual.transport R Vr Vθ Vz a M x +
      LinearWaveResidual.transport R Vr Vθ Vz a a x := by
    have hd {e : D → ComplexVector} (he : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ e y i) U) i :=
      ((he i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    ext i
    simp only [nonlinearResidual, LinearWaveResidual.linearResidual, transport_add_left,
      transport_add_right R Vr Vθ Vz a B M (hd hB) (hd hM), Pi.add_apply]
    ring
  rw [hb']
  ext i
  have hei := congrFun he i
  simp only [Pi.sub_apply, Pi.add_apply] at hei ⊢
  linear_combination hei

end Pointwise

end Operators

end NavierStokes.HarmonicResidual
