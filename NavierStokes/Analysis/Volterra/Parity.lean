/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Calculus.ODE.NilpotentVolterra

/-!
# Symmetric extension and parity for the Volterra solution

In the parity part of Step 3 in the proof of Lemma 5.1, the regular radial integral equation is
extended across the axis `ξ = 0`, and the solution has even first four coordinates and odd last two.

The negative half solves the reflected equation, in which the coefficients and the forcing change
sign under `r ↦ -r`. Two half-interval solutions with the same axis trace are glued by `glue`, and
`glue_integralEquation` shows that the glued function solves the integral equation on the whole
symmetric interval.

Parity is proved from uniqueness, not from the definition of the glue. The diagonal sign `parityVec`
commutes with the radial inverse (`parityPath_inverse`) and transforms a positive solution into a
solution of the reflected equation (`parity_transforms_equation`). Uniqueness of the positive
Volterra problem then gives `symmetricSolution_parity`, and `first_components_even` is the component
form used by the smooth even-descent theorem.

## Main definitions

* `parityVec`: the diagonal parity operator.
* `glue`: the gluing of two half-interval fields.
* `symmetricSolution`: the solution on the symmetric interval.

## Main results

* `glue_integralEquation`: the glued field solves the equation on the symmetric interval.
* `symmetricSolution_spec`: existence on a symmetric radial interval.
* `symmetricSolution_parity`, `first_components_even`: the parity of the solution.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 5.1, Step 3: the extension across `ξ = 0` and the parities given by uniqueness.
-/

public section

noncomputable section

namespace NavierStokes.VolterraParity

open Set Filter MeasureTheory
open scoped Topology
open VolterraAnalyticBounds
open NilpotentVolterra (equationRHS)

/-- The sign `+1` on the first four coordinates and `-1` on the last two. -/
@[expose] noncomputable def paritySign (i : Fin 6) : ℂ := if i.val < 4 then 1 else -1

/-- The diagonal parity operator on `Vec`, with entries `paritySign`. -/
@[expose] noncomputable def parityVec : Vec →L[ℂ] Vec :=
  ContinuousLinearMap.pi (fun i ↦ paritySign i • ContinuousLinearMap.proj i)

/-- Entry `i` of `parityVec v` is `paritySign i * v i`. -/
@[simp] theorem parityVec_apply (v : Vec) (i : Fin 6) :
    parityVec v i = paritySign i * v i := by rfl

@[simp] private theorem paritySign_mul_self (i : Fin 6) : paritySign i * paritySign i = 1 := by
  by_cases hi : i.val < 4 <;> simp [paritySign, hi]

@[simp] private theorem parityVec_involutive (v : Vec) : parityVec (parityVec v) = v := by
  funext i
  simp only [parityVec_apply, ← mul_assoc, paritySign_mul_self, one_mul]

/-- Coefficient parity on `S × U`: `A (-r) z i j = -(paritySign i * paritySign j) * A r z i j`. -/
@[expose] def CoefficientParityOn (S : Set ℝ) (U : Set ℂ) (A : Coeff) : Prop :=
  ∀ r ∈ S, ∀ z ∈ U, ∀ i j,
    A (-r) z i j = -(paritySign i * paritySign j) * A r z i j

/-- The forcing satisfies `f (-r) z = -parityVec (f r z)` on `S × U`, the parity compatible with
`CoefficientParityOn`. -/
@[expose] def ForcingParityOn (S : Set ℝ) (U : Set ℂ) (f : Field) : Prop :=
  ∀ r ∈ S, ∀ z ∈ U, ∀ i, f (-r) z i = -(paritySign i) * f r z i

/-- `CoefficientParityOn` on all radii and parameters. -/
@[expose] def CoefficientParity (A : Coeff) : Prop :=
  ∀ r z i j, A (-r) z i j = -(paritySign i * paritySign j) * A r z i j

/-- `ForcingParityOn` on all radii and parameters. -/
@[expose] def ForcingParity (f : Field) : Prop :=
  ∀ r z i, f (-r) z i = -(paritySign i) * f r z i

/-- Radial reflection `W (-r) z` of a field. -/
noncomputable def reflectField (W : Field) : Field := fun r z ↦ W (-r) z

/-- The coefficient of the reflected equation, `-A (-r) z`. -/
noncomputable def reflectCoeff (A : Coeff) : Coeff := fun r z ↦ -A (-r) z

/-- The forcing of the reflected equation, `-f (-r) z`. -/
noncomputable def reflectedForcing (f : Field) : Field := fun r z ↦ -f (-r) z

@[simp] private theorem reflectCoeff_twice (A : Coeff) : reflectCoeff (reflectCoeff A) = A := by
  funext r z
  simp [reflectCoeff]

@[simp] private theorem reflectedForcing_twice (f : Field) :
    reflectedForcing (reflectedForcing f) = f := by
  funext r z
  simp [reflectedForcing]

/-- The right side of the reflected equation evaluated at a reflected field is the reflected right
side. -/
private theorem equationRHS_reflect (A₀ A₁ : Coeff) (f W : Field) :
    equationRHS (reflectCoeff A₀) (reflectCoeff A₁) (reflectedForcing f) (reflectField W) =
      reflectedForcing (equationRHS A₀ A₁ f W) := by
  funext r z i
  simp [equationRHS, reflectCoeff, reflectedForcing, reflectField, matrixAction,
    parameterDeriv, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  ring

/-- The sign from radial reflection is the sign in the reflected forcing, as an identity of Bochner
integrals. -/
private theorem radialInverse_reflect (F : Field) :
    radialInverse (reflectedForcing F) = reflectField (radialInverse F) := by
  funext r z i
  simp [radialInverse, reflectedForcing, reflectField, smul_neg,
    intervalIntegral.integral_neg, mul_neg, neg_smul]

/-- The regular integral equation on a specified radial set. -/
@[expose] def IntegralEquationOn (S : Set ℝ) (U : Set ℂ) (A₀ A₁ : Coeff) (f W : Field) : Prop :=
  ∀ r ∈ S, ∀ z ∈ U, W r z = radialInverse (equationRHS A₀ A₁ f W) r z

/-- A solution of the reflected equation on `[0, R]` gives, after reflection, a solution of the
original equation on `[-R, 0]`. -/
private theorem negativeHalf_equation {R : ℝ} {U : Set ℂ} {A₀ A₁ : Coeff} {f W : Field}
    (h : IntegralEquationOn (Icc 0 R) U (reflectCoeff A₀) (reflectCoeff A₁)
      (reflectedForcing f) W) :
    IntegralEquationOn (Icc (-R) 0) U A₀ A₁ f (reflectField W) := by
  intro r hr z hz
  rw [← reflectCoeff_twice A₀, ← reflectCoeff_twice A₁, ← reflectedForcing_twice f,
    equationRHS_reflect, radialInverse_reflect]
  exact h (-r) ⟨neg_nonneg.mpr hr.2, by linarith [hr.1]⟩ z hz

/-- Glue a positive-half field `Wp` with a negative-half field `Wm`, read at `-r` for `r < 0`. -/
@[expose] noncomputable def glue (Wp Wm : Field) : Field :=
  fun r z ↦ if 0 ≤ r then Wp r z else Wm (-r) z

/-- On `r ≥ 0` the glued field is the positive half. -/
private theorem glue_nonneg (Wp Wm : Field) {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    glue Wp Wm r z = Wp r z := by simp [glue, hr]

/-- On `r ≤ 0` the glued field is the reflected negative half, given equal axis traces. -/
private theorem glue_nonpos {Wp Wm : Field} (h0 : ∀ z, Wp 0 z = Wm 0 z)
    {r : ℝ} (hr : r ≤ 0) (z : ℂ) : glue Wp Wm r z = Wm (-r) z := by
  rcases hr.lt_or_eq with hr | rfl
  · simp [glue, hr.not_ge]
  · simpa [glue] using h0 z

/-- The right side at radius `r` depends on the field only through its values at `r`. -/
private theorem equationRHS_congr_at {A₀ A₁ : Coeff} {f W V : Field} {r : ℝ}
    (h : ∀ z, W r z = V r z) (z : ℂ) :
    equationRHS A₀ A₁ f W r z = equationRHS A₀ A₁ f V r z := by
  have hd : parameterDeriv W r z = parameterDeriv V r z := by
    funext i
    apply congrArg (fun g : ℂ → ℂ ↦ deriv g z)
    funext w
    exact congrFun (h w) i
  simp only [equationRHS, matrixAction]
  rw [h z, hd]

/-- The radial inverse at `r` depends only on the values on the segment from `0` to `r`. -/
theorem radialInverse_congr_at {F G : Field} {r : ℝ} {z : ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, F (t * r) z = G (t * r) z) :
    radialInverse F r z = radialInverse G r z := by
  funext i
  unfold radialInverse
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  change t ^ exponent i • F (t * r) z i = t ^ exponent i • G (t * r) z i
  rw [congrFun (h t (by simpa only [uIcc_of_le zero_le_one] using ht)) i]

/-- Gluing solves the equation on the entire symmetric interval. Equality
of the axis traces is the only matching fact needed for this identity. -/
private theorem glue_integralEquation {R : ℝ} {U : Set ℂ} {A₀ A₁ : Coeff}
    {f Wp Wm : Field} (h0 : ∀ z, Wp 0 z = Wm 0 z)
    (hp : IntegralEquationOn (Icc 0 R) U A₀ A₁ f Wp)
    (hm : IntegralEquationOn (Icc 0 R) U (reflectCoeff A₀) (reflectCoeff A₁)
      (reflectedForcing f) Wm) :
    IntegralEquationOn (Icc (-R) R) U A₀ A₁ f (glue Wp Wm) := by
  intro r hr z hz
  by_cases hs : 0 ≤ r
  · rw [glue_nonneg Wp Wm hs, hp r ⟨hs, hr.2⟩ z hz]
    exact radialInverse_congr_at fun t ht ↦
      (equationRHS_congr_at (fun w ↦ glue_nonneg Wp Wm (mul_nonneg ht.1 hs) w) z).symm
  · have hs' : r ≤ 0 := le_of_not_ge hs
    have he := negativeHalf_equation hm r ⟨hr.1, hs'⟩ z hz
    change Wm (-r) z = _ at he
    rw [glue_nonpos h0 hs', he]
    exact radialInverse_congr_at fun t ht ↦ (equationRHS_congr_at
      (fun w ↦ glue_nonpos h0 (mul_nonpos_of_nonneg_of_nonpos ht.1 hs') w) z).symm

/-- The glued field is holomorphic in the parameter at every radius of `[-R, R]`. -/
private theorem glue_parameter_holomorphic {R : ℝ} {U : Set ℂ} {Wp Wm : Field}
    (hp : ∀ r ∈ Icc 0 R, ∀ i, DifferentiableOn ℂ (fun z ↦ Wp r z i) U)
    (hm : ∀ r ∈ Icc 0 R, ∀ i, DifferentiableOn ℂ (fun z ↦ Wm r z i) U)
    {r : ℝ} (hr : r ∈ Icc (-R) R) (i : Fin 6) :
    DifferentiableOn ℂ (fun z ↦ glue Wp Wm r z i) U := by
  by_cases hs : 0 ≤ r
  · simpa [glue, hs] using hp r ⟨hs, hr.2⟩ i
  · have hn : -r ∈ Icc 0 R := ⟨neg_nonneg.mpr (le_of_not_ge hs), by linarith [hr.1]⟩
    simpa [glue, hs] using hm (-r) hn i

/-- The glued field is jointly continuous on `[-R, R] × U` when the halves agree on the axis. -/
private theorem glue_jointly_continuous {R : ℝ} {U : Set ℂ} {Wp Wm : Field}
    (h0 : ∀ z ∈ U, Wp 0 z = Wm 0 z)
    (hp : ContinuousOn (fun p : ℝ × ℂ ↦ Wp p.1 p.2) (Icc 0 R ×ˢ U))
    (hm : ContinuousOn (fun p : ℝ × ℂ ↦ Wm p.1 p.2) (Icc 0 R ×ˢ U)) :
    ContinuousOn (fun p : ℝ × ℂ ↦ glue Wp Wm p.1 p.2) (Icc (-R) R ×ˢ U) := by
  apply ContinuousOn.if
  · intro p h
    have he : (0 : ℝ) = p.1 :=
      frontier_le_subset_eq continuous_const continuous_fst h.2
    simpa only [← he, neg_zero] using h0 p.2 h.1.2
  · apply hp.mono
    intro p h
    have hh : 0 ≤ p.1 := by
      simpa only [(isClosed_le continuous_const continuous_fst).closure_eq, Set.mem_ofPred_eq]
        using h.2
    exact ⟨⟨hh, h.1.1.2⟩, h.1.2⟩
  · apply hm.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
    intro p h
    have hh : p.1 ≤ 0 :=
      closure_lt_subset_le continuous_fst continuous_const
        (show p ∈ closure {p : ℝ × ℂ | p.1 < 0} by simpa only [not_le] using h.2)
    exact ⟨⟨neg_nonneg.mpr hh, show -p.1 ≤ R by linarith [h.1.1.1]⟩, h.1.2⟩

/-- The symmetric regular integral solution, before the radial smoothness bootstrap. -/
structure IsSymmetricIntegralSolution (R : ℝ) (U : Set ℂ)
    (A₀ A₁ : Coeff) (f W : Field) : Prop where
  /-- The solution is jointly continuous on the symmetric radial parameter cylinder. -/
  jointly_continuous : ContinuousOn (fun p : ℝ × ℂ ↦ W p.1 p.2) (Icc (-R) R ×ˢ U)
  /-- Every solution component is holomorphic in the parameter at each radial point. -/
  parameter_holomorphic : ∀ r ∈ Icc (-R) R, ∀ i,
    DifferentiableOn ℂ (fun z ↦ W r z i) U
  /-- The solution satisfies the Volterra integral equation on the symmetric interval. -/
  integral_equation : IntegralEquationOn (Icc (-R) R) U A₀ A₁ f W
  /-- The solution vanishes at the axis for every allowed parameter. -/
  axis_zero : ∀ z ∈ U, W 0 z = 0

/-- Continuous paths on the symmetric interval `[-R, R]`. -/
abbrev SymmetricPath (R : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc (-R) R, E)
/-- Continuous coefficient paths on the symmetric interval `[-R, R]`. -/
abbrev SymmetricCoefficientPath (R : ℝ) := SymmetricPath R (Vec →L[ℂ] Vec)

/-- The inclusion `[0, R] → [-R, R]`. -/
noncomputable def positiveEmbedding {R : ℝ} (hR : 0 ≤ R) :
    C(Icc (0 : ℝ) R, Icc (-R) R) :=
  ⟨fun x ↦ ⟨x.val, ⟨(neg_nonpos.mpr hR).trans x.property.1, x.property.2⟩⟩,
    continuous_subtypeVal.subtype_mk _⟩

/-- The reflected inclusion `r ↦ -r` from `[0, R]` to `[-R, R]`. -/
noncomputable def negativeEmbedding {R : ℝ} (hR : 0 ≤ R) :
    C(Icc (0 : ℝ) R, Icc (-R) R) :=
  ⟨fun x ↦ ⟨-x.val, ⟨neg_le_neg x.property.2, (neg_nonpos.mpr x.property.1).trans hR⟩⟩,
    continuous_subtypeVal.neg.subtype_mk _⟩

/-- The positive embedding for `false` and the negative one for `true`. -/
noncomputable def sideEmbedding {R : ℝ} (hR : 0 ≤ R) (b : Bool) :
    C(Icc (0 : ℝ) R, Icc (-R) R) :=
  if b then negativeEmbedding hR else positiveEmbedding hR

/-- Restriction of a symmetric path to one half, as a continuous linear map. -/
noncomputable def signedRestriction {R : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hR : 0 ≤ R) (b : Bool) :
    SymmetricPath R E →L[ℂ] C(Icc (0 : ℝ) R, E) :=
  (if b then (-1 : ℂ) else 1) • ContinuousMap.compCLM ℂ E (sideEmbedding hR b)

/-- The half-interval data of one side, pointwise in the parameter. -/
noncomputable def sideData {R : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hR : 0 ≤ R) (b : Bool)
    (F : ℂ → SymmetricPath R E) : ℂ → C(Icc (0 : ℝ) R, E) :=
  fun z ↦ signedRestriction hR b (F z)

@[simp] private theorem sideData_false {R : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hR : 0 ≤ R)
    (F : ℂ → SymmetricPath R E) (z : ℂ) (x : Icc (0 : ℝ) R) :
    sideData hR false F z x = F z (positiveEmbedding hR x) := by
  simp [sideData, signedRestriction, ContinuousMap.compCLM, sideEmbedding]

@[simp] private theorem sideData_true {R : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hR : 0 ≤ R)
    (F : ℂ → SymmetricPath R E) (z : ℂ) (x : Icc (0 : ℝ) R) :
    sideData hR true F z x = -F z (negativeEmbedding hR x) := by
  simp [sideData, signedRestriction, ContinuousMap.compCLM, sideEmbedding]

/-- Restricting to one side preserves holomorphy in the parameter. -/
private theorem sideData_holomorphic {R : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hR : 0 ≤ R) (b : Bool)
    {F : ℂ → SymmetricPath R E} {U : Set ℂ} (hF : DifferentiableOn ℂ F U) :
    DifferentiableOn ℂ (sideData hR b F) U :=
  (signedRestriction (E := E) hR b).differentiable.comp_differentiableOn hF

/-- The field on `ℝ × ℂ` represented by a symmetric forcing path. -/
@[expose] noncomputable def symmetricRawField {R : ℝ} (hR : 0 ≤ R)
    (F : ℂ → SymmetricPath R Vec) : Field :=
  fun r z ↦ F z (projIcc (-R) R (by linarith) r)

/-- The coefficient on `ℝ × ℂ` represented by a symmetric coefficient path. -/
@[expose] noncomputable def symmetricRawCoefficient {R : ℝ} (hR : 0 ≤ R)
    (A : ℂ → SymmetricCoefficientPath R) : Coeff :=
  fun r z ↦ LinearMap.toMatrix' (A z (projIcc (-R) R (by linarith) r)).toLinearMap

/-- The positive side forcing is the symmetric forcing on `[0, R]`. -/
private theorem sideRawField_pos {R : ℝ} (hR : 0 ≤ R)
    (F : ℂ → SymmetricPath R Vec) {r : ℝ} (hr : r ∈ Icc 0 R) (z : ℂ) :
    NilpotentVolterra.rawField hR (sideData hR false F) r z =
      symmetricRawField hR F r z := by
  simp only [NilpotentVolterra.rawField, NilpotentVolterra.extendPath, sideData_false,
    symmetricRawField]
  rw [projIcc_of_mem hR hr, projIcc_of_mem (by linarith : -R ≤ R)
    ⟨(neg_nonpos.mpr hR).trans hr.1, hr.2⟩]
  rfl

/-- The negative side forcing is the reflected symmetric forcing on `[0, R]`. -/
private theorem sideRawField_neg {R : ℝ} (hR : 0 ≤ R)
    (F : ℂ → SymmetricPath R Vec) {r : ℝ} (hr : r ∈ Icc 0 R) (z : ℂ) :
    NilpotentVolterra.rawField hR (sideData hR true F) r z =
      reflectedForcing (symmetricRawField hR F) r z := by
  simp only [NilpotentVolterra.rawField, NilpotentVolterra.extendPath, sideData_true,
    symmetricRawField, reflectedForcing]
  rw [projIcc_of_mem hR hr, projIcc_of_mem (by linarith : -R ≤ R)
    ⟨neg_le_neg hr.2, (neg_nonpos.mpr hr.1).trans hR⟩]
  rfl

/-- The positive side coefficient is the symmetric coefficient on `[0, R]`. -/
private theorem sideRawCoefficient_pos {R : ℝ} (hR : 0 ≤ R)
    (A : ℂ → SymmetricCoefficientPath R) {r : ℝ} (hr : r ∈ Icc 0 R) (z : ℂ) :
    NilpotentVolterra.rawCoefficient hR (sideData hR false A) r z =
      symmetricRawCoefficient hR A r z := by
  simp only [NilpotentVolterra.rawCoefficient, sideData_false, symmetricRawCoefficient]
  rw [projIcc_of_mem hR hr, projIcc_of_mem (by linarith : -R ≤ R)
    ⟨(neg_nonpos.mpr hR).trans hr.1, hr.2⟩]
  rfl

/-- The negative side coefficient is the reflected symmetric coefficient on `[0, R]`. -/
private theorem sideRawCoefficient_neg {R : ℝ} (hR : 0 ≤ R)
    (A : ℂ → SymmetricCoefficientPath R) {r : ℝ} (hr : r ∈ Icc 0 R) (z : ℂ) :
    NilpotentVolterra.rawCoefficient hR (sideData hR true A) r z =
      reflectCoeff (symmetricRawCoefficient hR A) r z := by
  simp only [NilpotentVolterra.rawCoefficient, sideData_true, symmetricRawCoefficient,
    reflectCoeff]
  rw [projIcc_of_mem hR hr, projIcc_of_mem (by linarith : -R ≤ R)
    ⟨neg_le_neg hr.2, (neg_nonpos.mpr hr.1).trans hR⟩]
  ext i j
  rfl

/-- The derivative-coefficient shape of Lemma 5.1, Step 2 holds on each side. -/
private theorem side_shape {R : ℝ} (hR : 0 ≤ R)
    {A : ℂ → SymmetricCoefficientPath R}
    (hA : DerivativeShape (symmetricRawCoefficient hR A)) (b : Bool) :
    DerivativeShape (NilpotentVolterra.rawCoefficient hR (sideData hR b A)) := by
  intro r z i j hij
  let s := projIcc 0 R hR r
  have hs : NilpotentVolterra.rawCoefficient hR (sideData hR b A) r z =
      NilpotentVolterra.rawCoefficient hR (sideData hR b A) s z := by
    simp only [NilpotentVolterra.rawCoefficient, s, projIcc_val]
  rw [hs]
  cases b with
  | false => rw [sideRawCoefficient_pos hR A s.property z]; exact hA s z i j hij
  | true =>
      rw [sideRawCoefficient_neg hR A s.property z]
      change -symmetricRawCoefficient hR A (-s) z i j = 0
      rw [hA (-s) z i j hij, neg_zero]

/-- The positive solver's lifted function satisfies the normalized integral
equation, including its value at zero. -/
private theorem lifted_integralEquation {R : ℝ} (hR : 0 ≤ R)
    {A₀ A₁ : ℂ → NilpotentVolterra.CoefficientPath R}
    {f W : ℂ → NilpotentVolterra.Path R} {U : Set ℂ}
    (hU : IsOpen U) (hWholo : DifferentiableOn ℂ W U)
    (hW : ∀ z ∈ U, W z = NilpotentVolterra.pathInverse hR exponent
      (NilpotentVolterra.rhsPath A₀ A₁ f W z)) :
    IntegralEquationOn (Icc 0 R) U (NilpotentVolterra.rawCoefficient hR A₀)
      (NilpotentVolterra.rawCoefficient hR A₁) (NilpotentVolterra.rawField hR f)
      (NilpotentVolterra.liftedField hR A₀ A₁ f W) := by
  intro r hr z hz
  change radialInverse (fun s z ↦ NilpotentVolterra.extendPath hR
    (NilpotentVolterra.rhsPath A₀ A₁ f W z) s) r z = _
  exact radialInverse_congr_at fun t ht ↦
    NilpotentVolterra.liftedField_rhs hR A₀ A₁ f W hU hWholo hW
    (NilpotentVolterra.scaled_radius_mem hr ht) hz

/-- The integral equation on `[0, R]` is unchanged when the data are replaced by data that agree on
`[0, R] × U`. -/
private theorem positive_equation_change_data {R : ℝ} {U : Set ℂ}
    {A₀ A₁ B₀ B₁ : Coeff} {f g W : Field}
    (h : IntegralEquationOn (Icc 0 R) U A₀ A₁ f W)
    (h₀ : ∀ r ∈ Icc 0 R, ∀ z ∈ U, A₀ r z = B₀ r z)
    (h₁ : ∀ r ∈ Icc 0 R, ∀ z ∈ U, A₁ r z = B₁ r z)
    (hf : ∀ r ∈ Icc 0 R, ∀ z ∈ U, f r z = g r z) :
    IntegralEquationOn (Icc 0 R) U B₀ B₁ g W := by
  intro r hr z hz
  rw [h r hr z hz]
  apply radialInverse_congr_at
  intro t ht
  have htr := NilpotentVolterra.scaled_radius_mem hr ht
  simp only [equationRHS, matrixAction, h₀ _ htr _ hz, h₁ _ htr _ hz, hf _ htr _ hz]

/-- The regular Volterra solution of one side. -/
noncomputable def sideSolution {R : ℝ} (hR : 0 ≤ R) (b : Bool)
    (A₀ A₁ : ℂ → SymmetricCoefficientPath R) (f : ℂ → SymmetricPath R Vec) : Field :=
  NilpotentVolterra.liftedField hR (sideData hR b A₀) (sideData hR b A₁) (sideData hR b f)
    (NilpotentVolterra.integralSolution hR
      (sideData hR b A₀) (sideData hR b A₁) (sideData hR b f))

/-- The two half-interval solutions glued at their common zero axis trace. -/
@[expose] noncomputable def symmetricSolution {R : ℝ} (hR : 0 ≤ R)
    (A₀ A₁ : ℂ → SymmetricCoefficientPath R) (f : ℂ → SymmetricPath R Vec) : Field :=
  glue (sideSolution hR false A₀ A₁ f) (sideSolution hR true A₀ A₁ f)

/-- Each side solution is jointly continuous, holomorphic in the parameter, solves its integral
equation on `[0, R]`, and vanishes on the axis. -/
theorem sideSolution_spec {R : ℝ} (hR : 0 ≤ R) (b : Bool)
    {A₀ A₁ : ℂ → SymmetricCoefficientPath R} {f : ℂ → SymmetricPath R Vec}
    {U : Set ℂ} (hU : IsOpen U)
    (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hf : DifferentiableOn ℂ f U)
    (hshape : DerivativeShape (symmetricRawCoefficient hR A₁)) :
    ContinuousOn (fun p : ℝ × ℂ ↦ sideSolution hR b A₀ A₁ f p.1 p.2) (Icc 0 R ×ˢ U) ∧
    (∀ r ∈ Icc (0 : ℝ) R, ∀ i, DifferentiableOn ℂ (fun z ↦ sideSolution hR b A₀ A₁ f r z i) U) ∧
    IntegralEquationOn (Icc 0 R) U
      (NilpotentVolterra.rawCoefficient hR (sideData hR b A₀))
      (NilpotentVolterra.rawCoefficient hR (sideData hR b A₁))
      (NilpotentVolterra.rawField hR (sideData hR b f)) (sideSolution hR b A₀ A₁ f) ∧
    ∀ z, sideSolution hR b A₀ A₁ f 0 z = 0 := by
  obtain ⟨hholo, heq⟩ := NilpotentVolterra.integralSolution_spec_open hR hU
    (sideData_holomorphic hR b hA₀) (sideData_holomorphic hR b hA₁)
    (sideData_holomorphic hR b hf) (side_shape hR hshape b)
  exact ⟨NilpotentVolterra.liftedField_jointly_continuous hR _ _ _ _ hholo heq,
    fun r hr i ↦ NilpotentVolterra.liftedField_holomorphic hR _ _ _ _ hholo heq hr i,
    lifted_integralEquation hR hU hholo heq, NilpotentVolterra.liftedField_axis_zero hR _ _ _ _⟩

/-- Existence on a symmetric radial interval. Only holomorphy in
the parameter and continuity in the radial coordinate are used here. -/
theorem symmetricSolution_spec {R : ℝ} (hR : 0 ≤ R)
    {A₀ A₁ : ℂ → SymmetricCoefficientPath R} {f : ℂ → SymmetricPath R Vec}
    {U : Set ℂ} (hU : IsOpen U)
    (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hf : DifferentiableOn ℂ f U)
    (hshape : DerivativeShape (symmetricRawCoefficient hR A₁)) :
    IsSymmetricIntegralSolution R U (symmetricRawCoefficient hR A₀)
      (symmetricRawCoefficient hR A₁) (symmetricRawField hR f)
      (symmetricSolution hR A₀ A₁ f) := by
  obtain ⟨hpc, hph, hpEq, hpZero⟩ := sideSolution_spec hR false hU hA₀ hA₁ hf hshape
  obtain ⟨hmc, hmh, hmEq, hmZero⟩ := sideSolution_spec hR true hU hA₀ hA₁ hf hshape
  have hzero : ∀ z, sideSolution hR false A₀ A₁ f 0 z =
      sideSolution hR true A₀ A₁ f 0 z := by grind
  have hpEq' : IntegralEquationOn (Icc 0 R) U (symmetricRawCoefficient hR A₀)
      (symmetricRawCoefficient hR A₁) (symmetricRawField hR f)
      (sideSolution hR false A₀ A₁ f) :=
    positive_equation_change_data hpEq
      (fun r hr z _ ↦ sideRawCoefficient_pos hR A₀ hr z)
      (fun r hr z _ ↦ sideRawCoefficient_pos hR A₁ hr z)
      (fun r hr z _ ↦ sideRawField_pos hR f hr z)
  have hmEq' : IntegralEquationOn (Icc 0 R) U (reflectCoeff (symmetricRawCoefficient hR A₀))
      (reflectCoeff (symmetricRawCoefficient hR A₁)) (reflectedForcing (symmetricRawField hR f))
      (sideSolution hR true A₀ A₁ f) :=
    positive_equation_change_data hmEq
      (fun r hr z _ ↦ sideRawCoefficient_neg hR A₀ hr z)
      (fun r hr z _ ↦ sideRawCoefficient_neg hR A₁ hr z)
      (fun r hr z _ ↦ sideRawField_neg hR f hr z)
  exact {
    jointly_continuous := glue_jointly_continuous (fun z _ ↦ hzero z) hpc hmc
    parameter_holomorphic := fun _ hr i ↦ glue_parameter_holomorphic hph hmh hr i
    integral_equation := glue_integralEquation hzero hpEq' hmEq'
    axis_zero := fun z _ ↦ (glue_nonneg _ _ le_rfl z).trans (hpZero z) }

/-- Under coefficient parity, the reflected coefficient intertwines `parityVec`. -/
private theorem reflected_matrix_parity {S : Set ℝ} {U : Set ℂ} {A : Coeff}
    (hA : CoefficientParityOn S U A) {r : ℝ} (hr : r ∈ S)
    {z : ℂ} (hz : z ∈ U) (v : Vec) :
    (reflectCoeff A r z).mulVec (parityVec v) = parityVec ((A r z).mulVec v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, parityVec_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (-A (-r) z i j) * (paritySign j * v j) = paritySign i * (A r z i j * v j)
  rw [hA r hr z hz i j]
  calc
    _ = paritySign i * A r z i j * (paritySign j * paritySign j) * v j := by ring
    _ = _ := by rw [paritySign_mul_self]; ring

/-- Under forcing parity, the reflected forcing is `parityVec` of the forcing. -/
private theorem reflected_forcing_parity {S : Set ℝ} {U : Set ℂ} {f : Field}
    (hf : ForcingParityOn S U f) {r : ℝ} (hr : r ∈ S) {z : ℂ} (hz : z ∈ U) :
    reflectedForcing f r z = parityVec (f r z) := by
  funext i
  change -f (-r) z i = paritySign i * f r z i
  rw [hf r hr z hz i]
  ring

/-- `parityVec` applied pointwise to a radial path. -/
noncomputable def parityPath (R : ℝ) :
    NilpotentVolterra.Path R →L[ℂ] NilpotentVolterra.Path R :=
  ContinuousLinearMap.compLeftContinuous ℂ (Icc (0 : ℝ) R) parityVec

/-- `parityPath` commutes with the parameter derivative. -/
private theorem parityPath_deriv {R : ℝ} {W : ℂ → NilpotentVolterra.Path R} {z : ℂ}
    (hW : DifferentiableAt ℂ W z) :
    deriv (fun w ↦ parityPath R (W w)) z = parityPath R (deriv W z) :=
  ((parityPath R).hasFDerivAt.comp_hasDerivAt z hW.hasDerivAt).deriv

/-- The diagonal parity action commutes with the radial integral. -/
private theorem parityPath_inverse {R : ℝ} (hR : 0 ≤ R) (W : NilpotentVolterra.Path R) :
    parityPath R (NilpotentVolterra.pathInverse hR exponent W) =
      NilpotentVolterra.pathInverse hR exponent (parityPath R W) := by
  ext r i
  change paritySign i • ((r : ℝ) • (∫ t in (0 : ℝ)..1,
      (t ^ exponent i) • NilpotentVolterra.extendPath hR W (t * r) i)) =
    (r : ℝ) • (∫ t in (0 : ℝ)..1,
      (t ^ exponent i) • (paritySign i • NilpotentVolterra.extendPath hR W (t * r) i))
  rw [smul_comm (paritySign i), ← intervalIntegral.integral_smul]
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ smul_comm _ _ _

/-- Coefficient parity relates the negative side coefficient to the positive one through
`parityVec`. -/
private theorem sideData_coefficient_parity {R : ℝ} (hR : 0 ≤ R)
    {A : ℂ → SymmetricCoefficientPath R} {U : Set ℂ}
    (hA : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A))
    {z : ℂ} (hz : z ∈ U) (r : Icc (0 : ℝ) R) (v : Vec) :
    sideData hR true A z r (parityVec v) = parityVec (sideData hR false A z r v) := by
  have hh := reflected_matrix_parity hA r.property hz v
  rw [← sideRawCoefficient_neg hR A r.property z, ← sideRawCoefficient_pos hR A r.property z] at hh
  simpa only [NilpotentVolterra.rawCoefficient_mulVec, projIcc_val] using hh

/-- Forcing parity makes the negative side forcing `parityVec` of the positive one. -/
private theorem sideData_forcing_parity {R : ℝ} (hR : 0 ≤ R)
    {f : ℂ → SymmetricPath R Vec} {U : Set ℂ}
    (hf : ForcingParityOn (Icc 0 R) U (symmetricRawField hR f))
    {z : ℂ} (hz : z ∈ U) (r : Icc (0 : ℝ) R) :
    sideData hR true f z r = parityVec (sideData hR false f z r) := by
  have hh := reflected_forcing_parity hf r.property hz
  rw [← sideRawField_neg hR f r.property z, ← sideRawField_pos hR f r.property z] at hh
  simpa only [NilpotentVolterra.rawField, NilpotentVolterra.extendPath, projIcc_val] using hh

/-- Parity carries the positive right side at `W` to the negative right side at `parityPath W`. -/
private theorem rhsPath_parity {R : ℝ} (hR : 0 ≤ R)
    {A₀ A₁ : ℂ → SymmetricCoefficientPath R} {f : ℂ → SymmetricPath R Vec}
    {W : ℂ → NilpotentVolterra.Path R} {U : Set ℂ}
    (hA₀ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₀))
    (hA₁ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₁))
    (hf : ForcingParityOn (Icc 0 R) U (symmetricRawField hR f))
    {z : ℂ} (hz : z ∈ U) (hW : DifferentiableAt ℂ W z) :
    NilpotentVolterra.rhsPath (sideData hR true A₀) (sideData hR true A₁)
      (sideData hR true f) (fun w ↦ parityPath R (W w)) z =
    parityPath R (NilpotentVolterra.rhsPath (sideData hR false A₀)
      (sideData hR false A₁) (sideData hR false f) W z) := by
  unfold NilpotentVolterra.rhsPath
  rw [parityPath_deriv hW]
  ext r i
  change (sideData hR true f z r + ((sideData hR true A₀ z r) (parityVec (W z r)) +
    (sideData hR true A₁ z r) (parityVec (deriv W z r)))) i =
    (parityVec (sideData hR false f z r +
      ((sideData hR false A₀ z r) (W z r) +
        (sideData hR false A₁ z r) (deriv W z r)))) i
  rw [sideData_forcing_parity hR hf hz r,
    sideData_coefficient_parity hR hA₀ hz r,
    sideData_coefficient_parity hR hA₁ hz r, map_add, map_add]

/-- Parity transforms a solution of the positive equation into a solution
of the reflected positive equation. -/
private theorem parity_transforms_equation {R : ℝ} (hR : 0 ≤ R)
    {A₀ A₁ : ℂ → SymmetricCoefficientPath R} {f : ℂ → SymmetricPath R Vec}
    {W : ℂ → NilpotentVolterra.Path R} {U : Set ℂ} (hU : IsOpen U)
    (hW : DifferentiableOn ℂ W U)
    (hA₀ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₀))
    (hA₁ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₁))
    (hf : ForcingParityOn (Icc 0 R) U (symmetricRawField hR f))
    (heq : ∀ z ∈ U, W z = NilpotentVolterra.pathInverse hR exponent
      (NilpotentVolterra.rhsPath (sideData hR false A₀) (sideData hR false A₁)
        (sideData hR false f) W z)) :
    ∀ z ∈ U, parityPath R (W z) = NilpotentVolterra.pathInverse hR exponent
      (NilpotentVolterra.rhsPath (sideData hR true A₀) (sideData hR true A₁)
        (sideData hR true f) (fun w ↦ parityPath R (W w)) z) := by
  intro z hz
  rw [rhsPath_parity hR hA₀ hA₁ hf hz (hW.differentiableAt (hU.mem_nhds hz)),
    heq z hz, parityPath_inverse]

/-- The half-interval solutions have the required relation by uniqueness
of the integral equation. -/
private theorem side_curves_parity {R : ℝ} (hR : 0 ≤ R)
    {A₀ A₁ : ℂ → SymmetricCoefficientPath R} {f : ℂ → SymmetricPath R Vec}
    {U : Set ℂ} (hU : IsOpen U)
    (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hf : DifferentiableOn ℂ f U)
    (hshape : DerivativeShape (symmetricRawCoefficient hR A₁))
    (hpA₀ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₀))
    (hpA₁ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₁))
    (hpf : ForcingParityOn (Icc 0 R) U (symmetricRawField hR f)) :
    EqOn
      (NilpotentVolterra.integralSolution hR (sideData hR true A₀)
        (sideData hR true A₁) (sideData hR true f))
      (fun z ↦ parityPath R (NilpotentVolterra.integralSolution hR
        (sideData hR false A₀) (sideData hR false A₁) (sideData hR false f) z)) U := by
  obtain ⟨hp, hpEq⟩ := NilpotentVolterra.integralSolution_spec_open hR hU
    (sideData_holomorphic hR false hA₀) (sideData_holomorphic hR false hA₁)
    (sideData_holomorphic hR false hf) (side_shape hR hshape false)
  obtain ⟨hm, hmEq⟩ := NilpotentVolterra.integralSolution_spec_open hR hU
    (sideData_holomorphic hR true hA₀) (sideData_holomorphic hR true hA₁)
    (sideData_holomorphic hR true hf) (side_shape hR hshape true)
  exact NilpotentVolterra.integral_solution_unique hR hU
    (sideData_holomorphic hR true hA₀) (sideData_holomorphic hR true hA₁)
    hm ((parityPath R).differentiable.comp_differentiableOn hp)
    (side_shape hR hshape true) hmEq
    (parity_transforms_equation hR hU hp hpA₀ hpA₁ hpf hpEq)

/-- The negative side solution is `parityVec` of the positive side solution. -/
private theorem sideSolution_parity {R : ℝ} (hR : 0 ≤ R)
    {A₀ A₁ : ℂ → SymmetricCoefficientPath R} {f : ℂ → SymmetricPath R Vec}
    {U : Set ℂ} (hU : IsOpen U)
    (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hf : DifferentiableOn ℂ f U)
    (hshape : DerivativeShape (symmetricRawCoefficient hR A₁))
    (hpA₀ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₀))
    (hpA₁ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₁))
    (hpf : ForcingParityOn (Icc 0 R) U (symmetricRawField hR f))
    {r : ℝ} (hr : r ∈ Icc 0 R) {z : ℂ} (hz : z ∈ U) :
    sideSolution hR true A₀ A₁ f r z =
      parityVec (sideSolution hR false A₀ A₁ f r z) := by
  obtain ⟨_, hpEq⟩ := NilpotentVolterra.integralSolution_spec_open hR hU
    (sideData_holomorphic hR false hA₀) (sideData_holomorphic hR false hA₁)
    (sideData_holomorphic hR false hf) (side_shape hR hshape false)
  obtain ⟨_, hmEq⟩ := NilpotentVolterra.integralSolution_spec_open hR hU
    (sideData_holomorphic hR true hA₀) (sideData_holomorphic hR true hA₁)
    (sideData_holomorphic hR true hf) (side_shape hR hshape true)
  unfold sideSolution
  rw [NilpotentVolterra.liftedField_eq_trace hR _ _ _ _ (hmEq z hz) hr,
    NilpotentVolterra.liftedField_eq_trace hR _ _ _ _ (hpEq z hz) hr]
  exact congrArg (fun V : NilpotentVolterra.Path R ↦ V (projIcc 0 R hR r))
    (side_curves_parity hR hU hA₀ hA₁ hf hshape hpA₀ hpA₁ hpf hz)

/-- The symmetric solution has the prescribed vector parity. The coefficient and source parity
hypotheses are transformed through the integral equation, and equality follows from holomorphic
uniqueness. -/
theorem symmetricSolution_parity {R : ℝ} (hR : 0 ≤ R)
    {A₀ A₁ : ℂ → SymmetricCoefficientPath R} {f : ℂ → SymmetricPath R Vec}
    {U : Set ℂ} (hU : IsOpen U)
    (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hf : DifferentiableOn ℂ f U)
    (hshape : DerivativeShape (symmetricRawCoefficient hR A₁))
    (hpA₀ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₀))
    (hpA₁ : CoefficientParityOn (Icc 0 R) U (symmetricRawCoefficient hR A₁))
    (hpf : ForcingParityOn (Icc 0 R) U (symmetricRawField hR f))
    {r : ℝ} (hr : r ∈ Icc (-R) R) {z : ℂ} (hz : z ∈ U) :
    symmetricSolution hR A₀ A₁ f (-r) z =
      parityVec (symmetricSolution hR A₀ A₁ f r z) := by
  have hzero : ∀ w, sideSolution hR false A₀ A₁ f 0 w =
      sideSolution hR true A₀ A₁ f 0 w := by
    intro w
    exact (NilpotentVolterra.liftedField_axis_zero hR _ _ _ _ w).trans
      (NilpotentVolterra.liftedField_axis_zero hR _ _ _ _ w).symm
  unfold symmetricSolution
  by_cases hs : 0 ≤ r
  · rw [glue_nonpos hzero (neg_nonpos.mpr hs), neg_neg, glue_nonneg _ _ hs]
    exact sideSolution_parity hR hU hA₀ hA₁ hf hshape hpA₀ hpA₁ hpf ⟨hs, hr.2⟩ hz
  · have hs' : r ≤ 0 := le_of_not_ge hs
    have hn : -r ∈ Icc 0 R := ⟨neg_nonneg.mpr hs', by linarith [hr.1]⟩
    rw [glue_nonneg _ _ hn.1, glue_nonpos hzero hs',
      sideSolution_parity hR hU hA₀ hA₁ hf hshape hpA₀ hpA₁ hpf hn hz,
      parityVec_involutive]

/-- The first four components of a field with the parity of `parityVec` are even in `r`. This is
the component form used by the smooth even-descent theorem. -/
theorem first_components_even {W : Field} {R : ℝ} {U : Set ℂ}
    (hW : ∀ r ∈ Icc (-R) R, ∀ z ∈ U, W (-r) z = parityVec (W r z))
    (i : Fin 6) (hi : i.val < 4) {z : ℂ} (hz : z ∈ U) :
    ∀ r ∈ Ioo (-R) R, W (-r) z i = W r z i := by
  intro r hr
  simpa [parityVec_apply, paritySign, hi] using congrFun (hW r ⟨hr.1.le, hr.2.le⟩ z hz) i

end NavierStokes.VolterraParity
