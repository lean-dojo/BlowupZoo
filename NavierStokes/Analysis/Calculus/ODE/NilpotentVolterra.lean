/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Core.Topology.ContinuousMap
import Mathlib.Analysis.Complex.LocallyUniformLimit
public import NavierStokes.Analysis.Volterra.AnalyticBounds

/-!
# Regular Volterra inverses and the sparse parameter-derivative system

The system (5.7) in the proof of Lemma 5.1 has a regular singular point at the axis, and Step 2 of
that proof solves it in integral form. That integral form is set up for a six-component system
`W' + (c/ξ) W = f + A₀ W + A₁ ∂_z W` on a fixed radial interval `[0, R]`, with a complex parameter
`z` in an open set.

The radial inverse of `d/dξ + c/ξ` is the interval integral `regularPrimitive`, whose regularity at
the axis is proved directly rather than by dividing by zero. The solution is the sum over binary
words of iterated inverses (`layer`, `solutionSeries`). The word estimates come from
`VolterraAnalyticBounds`, and compactness of closed disks supplies all coefficient bounds.
`liftedField` turns the path solution into a field of radius and parameter.

## Main definitions

* `regularPrimitive`: the radial inverse of `d/dξ + c/ξ`.
* `layer`, `solutionSeries`, `integralSolution`: the Picard layers, their sum and the solution.
* `liftedField`: the solution as a field of radius and parameter.

## Main results

* `solutionSeries_holomorphic`, `solutionSeries_equation`: the series is holomorphic and solves
  the equation.
* `integralSolution_spec_open`: existence.
* `integral_solution_unique`: uniqueness.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 5.1, Step 2: the Picard series for the system (5.7) and its uniqueness.
-/

public section

noncomputable section

namespace NavierStokes.NilpotentVolterra

open Set Filter MeasureTheory
open scoped Topology ContDiff
open VolterraAnalyticBounds (Vec)

section RadialInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The normalized integral in the regular inverse of `d/dξ+c/ξ`. -/
@[expose] def weightedMean (c : ℕ) (f : ℝ → E) (ξ : ℝ) : E :=
  ∫ t in (0 : ℝ)..1, (t ^ c) • f (t * ξ)

/-- The zero-axis Volterra inverse. -/
@[expose] def regularPrimitive (c : ℕ) (f : ℝ → E) (ξ : ℝ) : E :=
  ξ • weightedMean c f ξ

/-- The weighted mean of a continuous function is continuous. -/
private theorem weightedMean_continuous (c : ℕ) {f : ℝ → E} (hf : Continuous f) :
    Continuous (weightedMean c f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((continuous_snd.pow c).smul (hf.comp (continuous_snd.mul continuous_fst))) 0 1

/-- The regular primitive of a continuous function is continuous. -/
private theorem regularPrimitive_continuous (c : ℕ) {f : ℝ → E} (hf : Continuous f) :
    Continuous (regularPrimitive c f) :=
  continuous_id.smul (weightedMean_continuous c hf)

/-- The regular primitive vanishes on the axis. -/
@[simp] private theorem regularPrimitive_zero (c : ℕ) (f : ℝ → E) :
    regularPrimitive c f 0 = 0 := by simp [regularPrimitive]

/-- On the axis the weighted mean is `f 0 / (c + 1)`. -/
private theorem weightedMean_zero [CompleteSpace E] (c : ℕ) (f : ℝ → E) :
    weightedMean c f 0 = (1 / ((c : ℝ) + 1)) • f 0 := by
  simp only [weightedMean, mul_zero, intervalIntegral.integral_smul_const,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero c), sub_zero]

/-- Multiplication by the integrating factor gives the ordinary primitive. -/
private theorem regularPrimitive_integratingFactor (c : ℕ) (f : ℝ → E) (ξ : ℝ) :
    ξ ^ c • regularPrimitive c f ξ = ∫ s in (0 : ℝ)..ξ, s ^ c • f s := by
  calc
    ξ ^ c • regularPrimitive c f ξ =
        ξ • ∫ t in (0 : ℝ)..1, (t * ξ) ^ c • f (t * ξ) := by
      unfold regularPrimitive weightedMean
      rw [smul_comm, ← intervalIntegral.integral_smul]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      simp only [mul_pow, smul_smul]
      rw [mul_comm]
    _ = _ := by
      simpa only [zero_mul, one_mul] using
        intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
          (fun s ↦ s ^ c • f s) ξ

/-- A bound `M` on `f` along `[0, ξ]` gives `‖regularPrimitive c f ξ‖ ≤ |ξ| M`. -/
private theorem regularPrimitive_norm_le (c : ℕ) (f : ℝ → E) (ξ M : ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ‖f (t * ξ)‖ ≤ M) :
    ‖regularPrimitive c f ξ‖ ≤ |ξ| * M := by
  rw [regularPrimitive, norm_smul, Real.norm_eq_abs]
  gcongr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M) (f := fun t ↦ (t ^ c) • f (t * ξ)) fun t ht ↦ ?_
  · simpa only [weightedMean, sub_zero, abs_one, mul_one] using h
  rw [uIoc_of_le zero_le_one] at ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1.le c)]
  exact (mul_le_mul (pow_le_one₀ ht.1.le ht.2) (hf t ⟨ht.1.le, ht.2⟩) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul M)

/-- The regular primitive has derivative `f ξ - c • weightedMean c f ξ` everywhere, the axis
included. At the axis this is the slope limit; elsewhere it is the derivative of
`ξ^{-c} ∫₀^ξ s^c f(s) ds`. -/
theorem regularPrimitive_hasDerivAt [CompleteSpace E] (c : ℕ)
    {f : ℝ → E} (hf : Continuous f) (ξ : ℝ) :
    HasDerivAt (regularPrimitive c f) (f ξ - (c : ℝ) • weightedMean c f ξ) ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hd : HasDerivAt (regularPrimitive c f) (weightedMean c f 0) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine ((weightedMean_continuous c hf).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [zero_add, regularPrimitive, zero_smul, sub_zero,
        inv_smul_smul₀ (show t ≠ 0 from ht)]
    convert hd using 1
    rw [weightedMean_zero]
    match_scalars
    field_simp
    ring
  have he : regularPrimitive c f =ᶠ[𝓝 ξ]
      fun x : ℝ ↦ (x ^ c)⁻¹ • ∫ s in (0 : ℝ)..x, s ^ c • f s := by
    filter_upwards [eventually_ne_nhds hξ] with x hx
    rw [← regularPrimitive_integratingFactor, inv_smul_smul₀ (pow_ne_zero c hx)]
  have hg : Continuous fun s : ℝ ↦ s ^ c • f s := (continuous_id.pow c).smul hf
  have hd := ((hasDerivAt_pow c ξ).fun_inv (pow_ne_zero c hξ)).fun_smul
    (hg.integral_hasStrictDerivAt 0 ξ).hasDerivAt
  have hfactor : -((c : ℝ) * ξ ^ (c - 1)) / (ξ ^ c) ^ 2 * ξ ^ c * ξ = -(c : ℝ) := by
    cases c with
    | zero => simp
    | succ n =>
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp
  convert! hd.congr_of_eventuallyEq he using 1
  rw [inv_smul_smul₀ (pow_ne_zero c hξ), ← regularPrimitive_integratingFactor c f ξ,
    regularPrimitive, smul_smul, smul_smul, hfactor, neg_smul, sub_eq_add_neg]

end RadialInverse

/-- Continuous paths on the full fixed radial interval. -/
abbrev Path (R : ℝ) := C(Icc (0 : ℝ) R, Vec)

/-- Continuous matrix-valued coefficient paths on `[0, R]`. -/
abbrev CoefficientPath (R : ℝ) := C(Icc (0 : ℝ) R, Vec →L[ℂ] Vec)

/-- Extension of a path on `[0, R]` to all of `ℝ` by clamping to the endpoints. -/
@[expose] def extendPath {R : ℝ} (hR : 0 ≤ R) (f : Path R) (ξ : ℝ) : Vec :=
  f (projIcc 0 R hR ξ)

/-- The clamped extension of a continuous path is continuous. -/
private theorem extendPath_continuous {R : ℝ} (hR : 0 ≤ R) (f : Path R) :
    Continuous (extendPath hR f) :=
  f.continuous.comp continuous_projIcc

/-- Componentwise regular primitive of a path, with exponent `c i` in component `i`. -/
@[expose] def pathInverseValue {R : ℝ} (hR : 0 ≤ R) (c : Fin 6 → ℕ) (f : Path R) : Path R :=
  ⟨fun ξ i ↦ regularPrimitive (c i) (fun s ↦ extendPath hR f s i) ξ, by
    exact continuous_pi fun i ↦
      (regularPrimitive_continuous (c i)
        ((continuous_apply i).comp (extendPath_continuous hR f))).comp continuous_subtypeVal⟩

/-- The componentwise inverse has operator bound `R`. -/
theorem norm_pathInverseValue_le {R : ℝ} (hR : 0 ≤ R)
    (c : Fin 6 → ℕ) (f : Path R) : ‖pathInverseValue hR c f‖ ≤ R * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hR (norm_nonneg f))).mpr
  intro ξ
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hR (norm_nonneg f))).mpr
  intro i
  change ‖regularPrimitive (c i) (fun s ↦ extendPath hR f s i) ξ‖ ≤ R * ‖f‖
  refine (regularPrimitive_norm_le (c i) _ ξ ‖f‖ ?_).trans ?_
  · intro t _
    exact (norm_le_pi_norm (extendPath hR f (t * ξ)) i).trans (f.norm_coe_le_norm _)
  · exact mul_le_mul_of_nonneg_right
      ((abs_of_nonneg ξ.property.1).le.trans ξ.property.2) (norm_nonneg f)

/-- The diagonal integral operator is bounded and complex linear on paths. -/
@[expose] def pathInverse {R : ℝ} (hR : 0 ≤ R) (c : Fin 6 → ℕ) : Path R →L[ℂ] Path R :=
  LinearMap.mkContinuous {
    toFun := pathInverseValue hR c
    map_add' := by
      intro f g
      ext ξ i
      change (ξ : ℝ) • (∫ t in (0 : ℝ)..1,
          (t ^ c i) • (extendPath hR f (t * ξ) i + extendPath hR g (t * ξ) i)) = _
      simp only [smul_add]
      rw [intervalIntegral.integral_add, smul_add]
      · rfl
      · exact ((continuous_id.pow (c i)).smul
          (((continuous_apply i).comp (extendPath_continuous hR f)).comp
            (continuous_id.mul continuous_const))).intervalIntegrable _ _
      · exact ((continuous_id.pow (c i)).smul
          (((continuous_apply i).comp (extendPath_continuous hR g)).comp
            (continuous_id.mul continuous_const))).intervalIntegrable _ _
    map_smul' := by
      intro a f
      ext ξ i
      change (ξ : ℝ) • (∫ t in (0 : ℝ)..1,
          (t ^ c i) • (a • extendPath hR f (t * ξ) i)) =
        a • ((ξ : ℝ) • ∫ t in (0 : ℝ)..1, (t ^ c i) • extendPath hR f (t * ξ) i)
      conv_lhs => arg 2; arg 1; ext t; rw [smul_comm (t ^ c i) a]
      rw [intervalIntegral.integral_smul, smul_comm]
  } R (norm_pathInverseValue_le hR c)

/-- Pointwise formula for the componentwise inverse. -/
theorem pathInverse_apply {R : ℝ} (hR : 0 ≤ R) (c : Fin 6 → ℕ)
    (f : Path R) (ξ : Icc (0 : ℝ) R) (i : Fin 6) :
    pathInverse hR c f ξ i =
      (ξ : ℝ) • ∫ t in (0 : ℝ)..1, (t ^ c i) • extendPath hR f (t * ξ) i := by rfl

/-- Pointwise matrix action is the bilinear lift of evaluation to radial paths. -/
@[expose] def coefficientAction {R : ℝ} : CoefficientPath R →L[ℂ] Path R →L[ℂ] Path R :=
  (ContinuousLinearMap.id ℂ ((Fin 6 → ℂ) →L[ℂ] (Fin 6 → ℂ))).compLeftContinuous₂ (Icc 0 R)

/-- The coefficient action is pointwise matrix multiplication. -/
theorem coefficientAction_apply {R : ℝ} (A : CoefficientPath R) (f : Path R)
    (ξ : Icc (0 : ℝ) R) : coefficientAction A f ξ = A ξ (f ξ) := by rfl

/-- One Volterra step: invert either `A₀ F` (letter `false`) or `A₁ ∂_z F` (letter `true`). -/
def pathLetter {R : ℝ} (hR : 0 ≤ R) (c : Fin 6 → ℕ)
    (A₀ A₁ : ℂ → CoefficientPath R) (b : Bool) (F : ℂ → Path R) : ℂ → Path R :=
  fun z ↦ pathInverse hR c
    (if b then coefficientAction (A₁ z) (deriv F z) else coefficientAction (A₀ z) (F z))

/-- The composite of the letters of a binary word applied to `F`. -/
def pathWord {R : ℝ} (hR : 0 ≤ R) (c : Fin 6 → ℕ)
    (A₀ A₁ : ℂ → CoefficientPath R) : List Bool → (ℂ → Path R) → ℂ → Path R
  | [], F => F
  | b :: w, F => pathLetter hR c A₀ A₁ b (pathWord hR c A₀ A₁ w F)

/-- A letter maps holomorphic path families to holomorphic path families. -/
private theorem pathLetter_holomorphic {R : ℝ} (hR : 0 ≤ R) (c : Fin 6 → ℕ)
    {A₀ A₁ : ℂ → CoefficientPath R} {F : ℂ → Path R} {U : Set ℂ}
    (hU : IsOpen U) (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hF : DifferentiableOn ℂ F U) (b : Bool) :
    DifferentiableOn ℂ (pathLetter hR c A₀ A₁ b F) U := by
  have hAction : Differentiable ℂ (coefficientAction (R := R)) :=
    ContinuousLinearMap.differentiable (𝕜 := ℂ)
      (E := CoefficientPath R) (F := Path R →L[ℂ] Path R) coefficientAction
  cases b
  · exact (pathInverse hR c).differentiable.comp_differentiableOn
      ((hAction.comp_differentiableOn hA₀).clm_apply hF)
  · exact (pathInverse hR c).differentiable.comp_differentiableOn
      ((hAction.comp_differentiableOn hA₁).clm_apply (hF.deriv hU))

/-- Every finite word is holomorphic before any convergence is asserted. -/
private theorem pathWord_holomorphic {R : ℝ} (hR : 0 ≤ R) (c : Fin 6 → ℕ)
    {A₀ A₁ : ℂ → CoefficientPath R} {F : ℂ → Path R} {U : Set ℂ}
    (hU : IsOpen U) (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hF : DifferentiableOn ℂ F U) (w : List Bool) :
    DifferentiableOn ℂ (pathWord hR c A₀ A₁ w F) U := by
  induction w with
  | nil => exact hF
  | cons b w ih => exact pathLetter_holomorphic hR c hU hA₀ hA₁ ih b

/-- Evaluation of a path at a radius and a component, as a continuous linear functional. -/
private def pathEvaluation {R : ℝ} (ξ : Icc (0 : ℝ) R) (i : Fin 6) : Path R →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousMap.evalCLM ℂ ξ)

/-- Coordinate evaluation commutes with the complex derivative. -/
private theorem pathEvaluation_deriv {R : ℝ} {F : ℂ → Path R} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) (ξ : Icc (0 : ℝ) R) (i : Fin 6) :
    deriv (fun w ↦ F w ξ i) z = deriv F z ξ i :=
  ((pathEvaluation ξ i).hasFDerivAt.comp_hasDerivAt z hF.hasDerivAt).deriv

/-- A holomorphic path family viewed as a field of radius and parameter. -/
@[expose] def rawField {R : ℝ} (hR : 0 ≤ R) (F : ℂ → Path R) : VolterraAnalyticBounds.Field :=
  fun r z ↦ extendPath hR (F z) r

/-- A coefficient path family viewed as a matrix field of radius and parameter. -/
@[expose] def rawCoefficient {R : ℝ} (hR : 0 ≤ R) (A : ℂ → CoefficientPath R) :
    VolterraAnalyticBounds.Coeff :=
  fun r z ↦ LinearMap.toMatrix' (A z (projIcc 0 R hR r)).toLinearMap

/-- The matrix of `rawCoefficient` acts as the underlying linear map. -/
theorem rawCoefficient_mulVec {R : ℝ} (hR : 0 ≤ R) (A : ℂ → CoefficientPath R)
    (r : ℝ) (z : ℂ) (v : Vec) :
    (rawCoefficient hR A r z).mulVec v = A z (projIcc 0 R hR r) v := by
  rw [rawCoefficient, ← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
  rfl

/-- The parameter derivative of `rawField F` is `rawField` of the derivative of `F`. -/
private theorem rawField_deriv {R : ℝ} (hR : 0 ≤ R) {F : ℂ → Path R} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) (r : ℝ) :
    VolterraAnalyticBounds.parameterDeriv (rawField hR F) r z =
      rawField hR (deriv F) r z := by
  funext i
  exact pathEvaluation_deriv hF (projIcc 0 R hR r) i

/-- Scaling a radius in `[0, R]` by `t ∈ [0, 1]` stays in `[0, R]`. -/
theorem scaled_radius_mem {R r t : ℝ} (hr : r ∈ Icc (0 : ℝ) R)
    (ht : t ∈ Icc (0 : ℝ) 1) : t * r ∈ Icc (0 : ℝ) R :=
  ⟨mul_nonneg ht.1 hr.1, (mul_le_of_le_one_left hr.1 ht.2).trans hr.2⟩

/-- Every path letter is the integral/derivative letter on its radial interval. -/
private theorem rawField_pathLetter {R : ℝ} (hR : 0 ≤ R)
    (A₀ A₁ : ℂ → CoefficientPath R) {F : ℂ → Path R} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) (b : Bool) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) R) :
    rawField hR (pathLetter hR VolterraAnalyticBounds.exponent A₀ A₁ b F) r z =
      VolterraAnalyticBounds.letter (rawCoefficient hR A₀) (rawCoefficient hR A₁) b
        (rawField hR F) r z := by
  change pathLetter hR VolterraAnalyticBounds.exponent A₀ A₁ b F z (projIcc 0 R hR r) = _
  rw [projIcc_of_mem hR hr]
  cases b <;> funext i <;>
    simp only [pathLetter, Bool.false_eq_true, ite_false, ite_true, pathInverse_apply,
      VolterraAnalyticBounds.letter, VolterraAnalyticBounds.radialInverse,
      VolterraAnalyticBounds.matrixAction, rawCoefficient_mulVec, rawField_deriv hR hF,
      rawField, extendPath, coefficientAction_apply]

/-- Letters of `VolterraAnalyticBounds` only see the field on `[0, R] × U`. -/
private theorem letter_congrOn {R : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (A₀ A₁ : VolterraAnalyticBounds.Coeff) (b : Bool)
    {F G : VolterraAnalyticBounds.Field}
    (hFG : ∀ r ∈ Icc (0 : ℝ) R, ∀ z ∈ U, F r z = G r z)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) R) {z : ℂ} (hz : z ∈ U) :
    VolterraAnalyticBounds.letter A₀ A₁ b F r z =
      VolterraAnalyticBounds.letter A₀ A₁ b G r z := by
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) R) :
      VolterraAnalyticBounds.parameterDeriv F s z =
        VolterraAnalyticBounds.parameterDeriv G s z := by
    funext i
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hU.mem_nhds hz] with w hw
    exact congrFun (hFG s hs w hw) i
  cases b <;> funext i <;>
    simp only [VolterraAnalyticBounds.letter, Bool.false_eq_true, ite_false, ite_true,
      VolterraAnalyticBounds.radialInverse] <;>
    refine congrArg _ (intervalIntegral.integral_congr fun t ht ↦ ?_) <;>
    rw [uIcc_of_le zero_le_one] at ht <;>
    simp only [VolterraAnalyticBounds.matrixAction, hFG (t * r) (scaled_radius_mem hr ht) z hz,
      hd (t * r) (scaled_radius_mem hr ht)]

/-- The finite path construction represents precisely the raw Volterra words. -/
private theorem rawField_pathWord {R : ℝ} (hR : 0 ≤ R)
    {A₀ A₁ : ℂ → CoefficientPath R} {F : ℂ → Path R} {U : Set ℂ}
    (hU : IsOpen U) (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hF : DifferentiableOn ℂ F U) (w : List Bool)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) R) {z : ℂ} (hz : z ∈ U) :
    VolterraAnalyticBounds.word (rawCoefficient hR A₀) (rawCoefficient hR A₁) w
        (rawField hR F) r z =
      rawField hR (pathWord hR VolterraAnalyticBounds.exponent A₀ A₁ w F) r z := by
  induction w generalizing r z with
  | nil => rfl
  | cons b w ih =>
      rw [pathWord, rawField_pathLetter hR A₀ A₁
        ((pathWord_holomorphic hR _ hU hA₀ hA₁ hF w).differentiableAt (hU.mem_nhds hz)) b hr]
      exact letter_congrOn hU _ _ b (fun r hr z hz ↦ ih hr hz) hr hz

/-- Every word applied to a holomorphic path family gives an analytic field in the sense of
`VolterraAnalyticBounds`. -/
private theorem raw_word_analytic {R : ℝ} (hR : 0 ≤ R)
    {A₀ A₁ : ℂ → CoefficientPath R} {F : ℂ → Path R} {U : Set ℂ}
    (hU : IsOpen U) (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hF : DifferentiableOn ℂ F U) {center : ℂ} {ρ : ℝ}
    (hDisk : Metric.closedBall center ρ ⊆ U) (w : List Bool) :
    VolterraAnalyticBounds.AnalyticField
      (VolterraAnalyticBounds.word (rawCoefficient hR A₀) (rawCoefficient hR A₁) w
        (rawField hR F)) R center ρ := by
  intro r hr i
  have hp := pathWord_holomorphic hR VolterraAnalyticBounds.exponent hU hA₀ hA₁ hF w
  have he := (pathEvaluation (projIcc 0 R hR r) i).differentiable.comp_differentiableOn hp
  have hraw : DifferentiableOn ℂ
      (fun z ↦ VolterraAnalyticBounds.word (rawCoefficient hR A₀) (rawCoefficient hR A₁) w
        (rawField hR F) r z i) U := by
    exact he.congr fun z hz ↦ congrFun (rawField_pathWord hR hU hA₀ hA₁ hF w hr hz) i
  exact (hraw.analyticOnNhd hU).mono hDisk

/-- The `k`-th layer of the Volterra series: the sum of all words of length `k` applied to `F`. -/
def layer {R : ℝ} (hR : 0 ≤ R) (c : Fin 6 → ℕ)
    (A₀ A₁ : ℂ → CoefficientPath R) (F : ℂ → Path R) (k : ℕ) : ℂ → Path R :=
  ∑ w : Fin k → Bool, pathWord hR c A₀ A₁ (List.ofFn w) F

/-- Each layer is holomorphic on `U`. -/
private theorem layer_holomorphic {R : ℝ} (hR : 0 ≤ R) (c : Fin 6 → ℕ)
    {A₀ A₁ : ℂ → CoefficientPath R} {F : ℂ → Path R} {U : Set ℂ}
    (hU : IsOpen U) (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hF : DifferentiableOn ℂ F U) (k : ℕ) :
    DifferentiableOn ℂ (layer hR c A₀ A₁ F k) U :=
  DifferentiableOn.sum fun _ _ ↦ pathWord_holomorphic hR c hU hA₀ hA₁ hF _

/-- The zeroth layer is `F`. -/
@[simp] private theorem layer_zero {R : ℝ} (hR : 0 ≤ R) (c : Fin 6 → ℕ)
    (A₀ A₁ : ℂ → CoefficientPath R) (F : ℂ → Path R) :
    layer hR c A₀ A₁ F 0 = F := by simp [layer, pathWord]

/-- The next layer is the sum of both letters applied to the current layer. -/
private theorem layer_succ {R : ℝ} (hR : 0 ≤ R) (c : Fin 6 → ℕ)
    {A₀ A₁ : ℂ → CoefficientPath R} {F : ℂ → Path R} {U : Set ℂ}
    (hU : IsOpen U) (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hF : DifferentiableOn ℂ F U) (k : ℕ) {z : ℂ} (hz : z ∈ U) :
    layer hR c A₀ A₁ F (k + 1) z =
      pathLetter hR c A₀ A₁ false (layer hR c A₀ A₁ F k) z +
        pathLetter hR c A₀ A₁ true (layer hR c A₀ A₁ F k) z := by
  have hd : ∀ w : Fin k → Bool, DifferentiableAt ℂ (pathWord hR c A₀ A₁ (List.ofFn w) F) z :=
    fun w ↦ (pathWord_holomorphic hR c hU hA₀ hA₁ hF _).differentiableAt (hU.mem_nhds hz)
  rw [layer, ← (Fin.consEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    add_comm]
  simp only [Pi.add_apply, Finset.sum_apply, Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ,
    Fin.cons_zero, Fin.cons_succ, pathWord, layer, pathLetter, Bool.false_eq_true, ite_false,
    ite_true, deriv_sum fun w _ ↦ hd w, map_sum]

/-- A uniform bound on a path family is a zero-degree radial bound for its field. -/
private theorem rawField_bound {R : ℝ} (hR : 0 ≤ R) (F : ℂ → Path R)
    {center : ℂ} {ρ B : ℝ} (hF : ∀ z ∈ Metric.closedBall center ρ, ‖F z‖ ≤ B) :
    VolterraAnalyticBounds.RadialBound (rawField hR F) R center ρ B 0 := by
  intro r _ z hz i
  have h := (norm_le_pi_norm (F z (projIcc 0 R hR r)) i).trans
    ((F z).norm_coe_le_norm (projIcc 0 R hR r))
  simpa only [rawField, extendPath, pow_zero, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_one] using h.trans (hF z hz)

/-- An operator bound `M` on the coefficients gives the row-sum matrix bound `6 M`. -/
private theorem rawCoefficient_bound {R : ℝ} (hR : 0 ≤ R) (A : ℂ → CoefficientPath R)
    {center : ℂ} {ρ M : ℝ} (hA : ∀ z ∈ Metric.closedBall center ρ, ‖A z‖ ≤ M) :
    VolterraAnalyticBounds.MatrixBound (rawCoefficient hR A) R center ρ (6 * M) := by
  intro r _ z hz i
  calc
    ∑ j, ‖rawCoefficient hR A r z i j‖ ≤ ∑ _j : Fin 6, M := by
      apply Finset.sum_le_sum
      intro j _
      change ‖A z (projIcc 0 R hR r) (Pi.single j 1) i‖ ≤ M
      calc
        _ ≤ ‖A z (projIcc 0 R hR r) (Pi.single j 1)‖ := norm_le_pi_norm _ i
        _ ≤ ‖A z (projIcc 0 R hR r)‖ * ‖(Pi.single j 1 : Vec)‖ :=
          (A z (projIcc 0 R hR r)).le_opNorm (Pi.single j 1 : Vec)
        _ = ‖A z (projIcc 0 R hR r)‖ := by rw [Pi.norm_single, norm_one, mul_one]
        _ ≤ ‖A z‖ := (A z).norm_coe_le_norm _
        _ ≤ M := hA z hz
    _ = 6 * M := by simp

/-- On a closed disk inside the domain of holomorphy, compactness bounds both coefficient fields by
one constant. -/
private theorem exists_matrixBound {R : ℝ} (hR : 0 ≤ R) {A₀ A₁ : ℂ → CoefficientPath R} {U : Set ℂ}
    (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U) {center : ℂ} {σ : ℝ}
    (hDisk : Metric.closedBall center σ ⊆ U) :
    ∃ M, 0 ≤ M ∧ VolterraAnalyticBounds.MatrixBound (rawCoefficient hR A₀) R center σ M ∧
      VolterraAnalyticBounds.MatrixBound (rawCoefficient hR A₁) R center σ M := by
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall center σ).exists_bound_of_continuousOn
    (f := A₀) (hA₀.continuousOn.mono hDisk)
  obtain ⟨K₁, hK₁⟩ := (isCompact_closedBall center σ).exists_bound_of_continuousOn
    (f := A₁) (hA₁.continuousOn.mono hDisk)
  exact ⟨6 * max 0 (max K₀ K₁), by positivity,
    rawCoefficient_bound hR A₀ fun z hz ↦ (hK₀ z hz).trans (le_max_of_le_right (le_max_left _ _)),
    rawCoefficient_bound hR A₁ fun z hz ↦ (hK₁ z hz).trans (le_max_of_le_right (le_max_right _ _))⟩

/-- The Volterra series: the sum of all layers. -/
@[expose] def solutionSeries {R : ℝ} (hR : 0 ≤ R)
    (A₀ A₁ : ℂ → CoefficientPath R) (F : ℂ → Path R) : ℂ → Path R :=
  fun z ↦ ∑' k : ℕ, layer hR VolterraAnalyticBounds.exponent A₀ A₁ F k z

section Summation

variable {R : ℝ} (hR : 0 ≤ R)
  {A₀ A₁ : ℂ → CoefficientPath R} {F : ℂ → Path R} {U : Set ℂ}
  (hU : IsOpen U) (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
  (hF : DifferentiableOn ℂ F U) {center : ℂ} {ρ σ B M : ℝ}
  (hDisk : Metric.closedBall center σ ⊆ U) (hgap : ρ < σ)
  (hB : 0 ≤ B) (hM : 0 ≤ M)
  (hshape : VolterraAnalyticBounds.DerivativeShape (rawCoefficient hR A₁))
  (hbA₀ : VolterraAnalyticBounds.MatrixBound (rawCoefficient hR A₀) R center σ M)
  (hbA₁ : VolterraAnalyticBounds.MatrixBound (rawCoefficient hR A₁) R center σ M)
  (hbF : ∀ z ∈ Metric.closedBall center σ, ‖F z‖ ≤ B)

include hR hU hA₀ hA₁ hF hDisk hgap hB hM hshape hbA₀ hbA₁ hbF

/-- Norm bound for one word on the smaller disk, from the word estimates of
`VolterraAnalyticBounds`. -/
private theorem pathWord_bound (w : List Bool) {z : ℂ} (hz : z ∈ Metric.closedBall center ρ) :
    ‖pathWord hR VolterraAnalyticBounds.exponent A₀ A₁ w F z‖ ≤
      B * VolterraAnalyticBounds.wordMajorant (M * R) (max 1 (σ - ρ)⁻¹) w.length := by
  have hc : 0 ≤ B * VolterraAnalyticBounds.wordMajorant (M * R) (max 1 (σ - ρ)⁻¹) w.length :=
    mul_nonneg hB (VolterraAnalyticBounds.wordMajorant_nonneg (mul_nonneg hM hR)
      (le_trans zero_le_one (le_max_left _ _)) _)
  apply (ContinuousMap.norm_le _ hc).mpr
  intro ξ
  apply (pi_norm_le_iff_of_nonneg hc).mpr
  intro i
  have hb := VolterraAnalyticBounds.norm_word_le hB hM hR hgap hshape hbA₀ hbA₁
    (rawField_bound hR F hbF) (fun v ↦ raw_word_analytic hR hU hA₀ hA₁ hF hDisk v)
    w ξ.property hz i
  rw [rawField_pathWord hR hU hA₀ hA₁ hF w ξ.property
    (hDisk (Metric.closedBall_subset_closedBall hgap.le hz))] at hb
  simpa only [rawField, extendPath, projIcc_val] using hb

/-- Norm bound for a whole layer, summing the `2 ^ k` word bounds. -/
private theorem layer_bound (k : ℕ) {z : ℂ} (hz : z ∈ Metric.closedBall center ρ) :
    ‖layer hR VolterraAnalyticBounds.exponent A₀ A₁ F k z‖ ≤
      B * 2 ^ k * VolterraAnalyticBounds.wordMajorant (M * R) (max 1 (σ - ρ)⁻¹) k := by
  rw [layer, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
    B * VolterraAnalyticBounds.wordMajorant (M * R) (max 1 (σ - ρ)⁻¹) k) fun w _ ↦ ?_).trans_eq ?_)
  · simpa only [List.length_ofFn] using
      pathWord_bound hR hU hA₀ hA₁ hF hDisk hgap hB hM hshape hbA₀ hbA₁ hbF (List.ofFn w) hz
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

/-- The layers are absolutely summable on the smaller closed disk. -/
private theorem solutionSeries_hasSum {z : ℂ} (hz : z ∈ Metric.closedBall center ρ) :
    HasSum (fun k ↦ layer hR VolterraAnalyticBounds.exponent A₀ A₁ F k z)
      (solutionSeries hR A₀ A₁ F z) := by
  apply Summable.hasSum
  exact Summable.of_norm_bounded
    (VolterraAnalyticBounds.summable_wordLayers (mul_nonneg hM hR)
      (le_trans zero_le_one (le_max_left _ _)))
    fun k ↦ layer_bound hR hU hA₀ hA₁ hF hDisk hgap hB hM hshape hbA₀ hbA₁ hbF k hz

/-- The infinite series is a holomorphic map into the space of
continuous radial paths, with no smallness restriction on the coefficients. -/
private theorem solutionSeries_holomorphic :
    DifferentiableOn ℂ (solutionSeries hR A₀ A₁ F) (Metric.ball center ρ) := by
  apply Complex.differentiableOn_tsum_of_summable_norm
    (VolterraAnalyticBounds.summable_wordLayers (B := B) (mul_nonneg hM hR)
      (le_trans zero_le_one (le_max_left 1 (σ - ρ)⁻¹)))
  · intro k
    exact (layer_holomorphic hR _ hU hA₀ hA₁ hF k).mono
      (fun z hz ↦ hDisk (Metric.closedBall_subset_closedBall hgap.le
        (Metric.ball_subset_closedBall hz)))
  · exact Metric.isOpen_ball
  · intro k z hz
    exact layer_bound hR hU hA₀ hA₁ hF hDisk hgap hB hM hshape hbA₀ hbA₁ hbF k
      (Metric.ball_subset_closedBall hz)

/-- Complex differentiation commutes with the convergent Volterra series. -/
private theorem solutionSeries_deriv_hasSum {z : ℂ} (hz : z ∈ Metric.ball center ρ) :
    HasSum (fun k ↦ deriv (layer hR VolterraAnalyticBounds.exponent A₀ A₁ F k) z)
      (deriv (solutionSeries hR A₀ A₁ F) z) := by
  apply Complex.hasSum_deriv_of_summable_norm
    (VolterraAnalyticBounds.summable_wordLayers (B := B) (mul_nonneg hM hR)
      (le_trans zero_le_one (le_max_left 1 (σ - ρ)⁻¹)))
  · intro k
    exact (layer_holomorphic hR _ hU hA₀ hA₁ hF k).mono
      (fun z hz ↦ hDisk (Metric.closedBall_subset_closedBall hgap.le
        (Metric.ball_subset_closedBall hz)))
  · exact Metric.isOpen_ball
  · intro k z hz
    exact layer_bound hR hU hA₀ hA₁ hF hDisk hgap hB hM hshape hbA₀ hbA₁ hbF k
      (Metric.ball_subset_closedBall hz)
  · exact hz

/-- The convergent series solves the integral equation. -/
private theorem solutionSeries_equation {z : ℂ} (hz : z ∈ Metric.ball center ρ) :
    solutionSeries hR A₀ A₁ F z = F z + pathInverse hR VolterraAnalyticBounds.exponent
      (coefficientAction (A₀ z) (solutionSeries hR A₀ A₁ F z) +
        coefficientAction (A₁ z) (deriv (solutionSeries hR A₀ A₁ F) z)) := by
  have hs := solutionSeries_hasSum hR hU hA₀ hA₁ hF hDisk hgap hB hM hshape hbA₀ hbA₁ hbF
    (Metric.ball_subset_closedBall hz)
  have hd := solutionSeries_deriv_hasSum hR hU hA₀ hA₁ hF hDisk hgap hB hM hshape hbA₀ hbA₁ hbF hz
  let L₀ := (pathInverse hR VolterraAnalyticBounds.exponent).comp (coefficientAction (A₀ z))
  let L₁ := (pathInverse hR VolterraAnalyticBounds.exponent).comp (coefficientAction (A₁ z))
  have hsum := (hs.mapL L₀).add (hd.mapL L₁)
  have hshift : HasSum (fun k ↦ layer hR VolterraAnalyticBounds.exponent A₀ A₁ F (k + 1) z)
      (L₀ (solutionSeries hR A₀ A₁ F z) + L₁ (deriv (solutionSeries hR A₀ A₁ F) z)) := by
    convert! hsum using 1
    funext k
    exact layer_succ hR _ hU hA₀ hA₁ hF k
      (hDisk (Metric.closedBall_subset_closedBall hgap.le (Metric.ball_subset_closedBall hz)))
  calc
    _ = layer hR VolterraAnalyticBounds.exponent A₀ A₁ F 0 z +
        ∑' k, layer hR VolterraAnalyticBounds.exponent A₀ A₁ F (k + 1) z :=
      hs.summable.tsum_eq_zero_add
    _ = _ := by rw [layer_zero, hshift.tsum_eq, map_add]; rfl

end Summation

/-- Canonical series with the integrated forcing as its initial layer. -/
@[expose] def integralSolution {R : ℝ} (hR : 0 ≤ R)
    (A₀ A₁ : ℂ → CoefficientPath R) (f : ℂ → Path R) : ℂ → Path R :=
  solutionSeries hR A₀ A₁ (fun z ↦ pathInverse hR VolterraAnalyticBounds.exponent (f z))

/-- The canonical series is holomorphic and solves the integral equation on the smaller disk.
Compactness of the closed disk supplies all coefficient and forcing bounds. -/
private theorem integralSolution_spec {R : ℝ} (hR : 0 ≤ R)
    {A₀ A₁ : ℂ → CoefficientPath R} {f : ℂ → Path R} {U : Set ℂ}
    (hU : IsOpen U) (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hf : DifferentiableOn ℂ f U) {center : ℂ} {ρ σ : ℝ}
    (hDisk : Metric.closedBall center σ ⊆ U) (hgap : ρ < σ)
    (hshape : VolterraAnalyticBounds.DerivativeShape (rawCoefficient hR A₁)) :
    DifferentiableOn ℂ (integralSolution hR A₀ A₁ f) (Metric.ball center ρ) ∧
      ∀ z ∈ Metric.ball center ρ,
        integralSolution hR A₀ A₁ f z = pathInverse hR VolterraAnalyticBounds.exponent
          (f z + (coefficientAction (A₀ z) (integralSolution hR A₀ A₁ f z) +
            coefficientAction (A₁ z) (deriv (integralSolution hR A₀ A₁ f) z))) := by
  obtain ⟨M, hM, hbA₀, hbA₁⟩ := exists_matrixBound hR hA₀ hA₁ hDisk
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall center σ).exists_bound_of_continuousOn
    (hf.continuousOn.mono hDisk)
  let F : ℂ → Path R := fun z ↦ pathInverse hR VolterraAnalyticBounds.exponent (f z)
  have hF : DifferentiableOn ℂ F U :=
    (pathInverse hR VolterraAnalyticBounds.exponent).differentiable.comp_differentiableOn hf
  have hBF : 0 ≤ R * max 0 B₀ := mul_nonneg hR (le_max_left _ _)
  have hbF : ∀ z ∈ Metric.closedBall center σ, ‖F z‖ ≤ R * max 0 B₀ := by
    intro z hz
    exact (norm_pathInverseValue_le hR VolterraAnalyticBounds.exponent (f z)).trans
      (mul_le_mul_of_nonneg_left ((hB₀ z hz).trans (le_max_right _ _)) hR)
  refine ⟨solutionSeries_holomorphic hR hU hA₀ hA₁ hF hDisk hgap hBF hM hshape hbA₀ hbA₁ hbF, ?_⟩
  intro z hz
  have he := solutionSeries_equation hR hU hA₀ hA₁ hF hDisk hgap hBF hM hshape hbA₀ hbA₁ hbF hz
  simp only [map_add] at he ⊢
  exact he

/-- The right side `f + A₀ W + A₁ ∂_z W` of the path equation. -/
@[expose] def rhsPath {R : ℝ} (A₀ A₁ : ℂ → CoefficientPath R) (f W : ℂ → Path R) (z : ℂ) : Path R :=
  f z + (coefficientAction (A₀ z) (W z) + coefficientAction (A₁ z) (deriv W z))

/-- A radial function extending the solved path. Its definition
uses the regular integral even at the axis and beyond the path interval. -/
@[expose] def liftedField {R : ℝ} (hR : 0 ≤ R) (A₀ A₁ : ℂ → CoefficientPath R)
    (f W : ℂ → Path R) : VolterraAnalyticBounds.Field :=
  fun r z i ↦ regularPrimitive (VolterraAnalyticBounds.exponent i)
    (fun s ↦ extendPath hR (rhsPath A₀ A₁ f W z) s i) r

/-- The lifted field vanishes on the axis. -/
theorem liftedField_axis_zero {R : ℝ} (hR : 0 ≤ R)
    (A₀ A₁ : ℂ → CoefficientPath R) (f W : ℂ → Path R) (z : ℂ) :
    liftedField hR A₀ A₁ f W 0 z = 0 := by
  funext i
  exact regularPrimitive_zero _ _

/-- On `[0, R]` the lifted field of a path solution is the path solution itself. -/
theorem liftedField_eq_trace {R : ℝ} (hR : 0 ≤ R)
    (A₀ A₁ : ℂ → CoefficientPath R) (f W : ℂ → Path R) {z : ℂ}
    (hW : W z = pathInverse hR VolterraAnalyticBounds.exponent (rhsPath A₀ A₁ f W z))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) R) :
    liftedField hR A₀ A₁ f W r z = rawField hR W r z := by
  funext i
  change regularPrimitive _ _ r = W z (projIcc 0 R hR r) i
  rw [hW, projIcc_of_mem hR hr]
  rfl

/-- The right side `f + A₀ W + A₁ ∂_z W` of the field equation. -/
@[expose] def equationRHS (A₀ A₁ : VolterraAnalyticBounds.Coeff)
    (f W : VolterraAnalyticBounds.Field) : VolterraAnalyticBounds.Field :=
  fun r z ↦ f r z + (VolterraAnalyticBounds.matrixAction A₀ W r z +
    VolterraAnalyticBounds.matrixAction A₁ (VolterraAnalyticBounds.parameterDeriv W) r z)

section LiftSolution

variable {R : ℝ} (hR : 0 ≤ R)
  (A₀ A₁ : ℂ → CoefficientPath R) (f W : ℂ → Path R) {U : Set ℂ}
  (hU : IsOpen U) (hWholo : DifferentiableOn ℂ W U)
  (hW : ∀ z ∈ U, W z = pathInverse hR VolterraAnalyticBounds.exponent (rhsPath A₀ A₁ f W z))

include hU hWholo hW

/-- On `[0, R] × U` the parameter derivative of the lifted field is the field of `∂_z W`. -/
private theorem liftedField_parameterDeriv {r : ℝ} (hr : r ∈ Icc (0 : ℝ) R)
    {z : ℂ} (hz : z ∈ U) :
    VolterraAnalyticBounds.parameterDeriv (liftedField hR A₀ A₁ f W) r z =
      rawField hR (deriv W) r z := by
  rw [← rawField_deriv hR (hWholo.differentiableAt (hU.mem_nhds hz)) r]
  funext i
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hU.mem_nhds hz] with w hw
  exact congrFun (liftedField_eq_trace hR A₀ A₁ f W (hW w hw) hr) i

omit hU in
/-- Each component of the lifted field is holomorphic in the parameter on `[0, R]`. -/
theorem liftedField_holomorphic {r : ℝ} (hr : r ∈ Icc (0 : ℝ) R) (i : Fin 6) :
    DifferentiableOn ℂ (fun z ↦ liftedField hR A₀ A₁ f W r z i) U := by
  have hh := (pathEvaluation (projIcc 0 R hR r) i).differentiable.comp_differentiableOn hWholo
  exact hh.congr fun z hz ↦ congrFun (liftedField_eq_trace hR A₀ A₁ f W (hW z hz) hr) i

/-- The forcing of the lifted field is the field right side on `[0, R] × U`. -/
theorem liftedField_rhs {r : ℝ} (hr : r ∈ Icc (0 : ℝ) R) {z : ℂ} (hz : z ∈ U) :
    extendPath hR (rhsPath A₀ A₁ f W z) r =
      equationRHS (rawCoefficient hR A₀) (rawCoefficient hR A₁) (rawField hR f)
        (liftedField hR A₀ A₁ f W) r z := by
  simp only [equationRHS, VolterraAnalyticBounds.matrixAction, rawCoefficient_mulVec]
  rw [liftedField_parameterDeriv hR A₀ A₁ f W hU hWholo hW hr hz]
  simp only [
    liftedField_eq_trace hR A₀ A₁ f W (hW z hz) hr]
  rfl

omit hU in
/-- The lifted field is jointly continuous on `[0, R] × U`. -/
theorem liftedField_jointly_continuous :
    ContinuousOn (fun p : ℝ × ℂ ↦ liftedField hR A₀ A₁ f W p.1 p.2)
      (Icc (0 : ℝ) R ×ˢ U) := by
  have hw : ContinuousOn (fun p : ℝ × ℂ ↦ W p.2) (Icc (0 : ℝ) R ×ˢ U) :=
    hWholo.continuousOn.comp continuous_snd.continuousOn (fun p hp ↦ hp.2)
  have hr : Continuous (fun p : ℝ × ℂ ↦ projIcc 0 R hR p.1) :=
    continuous_projIcc.comp continuous_fst
  have he : ContinuousOn (fun p : ℝ × ℂ ↦ rawField hR W p.1 p.2)
      (Icc (0 : ℝ) R ×ˢ U) :=
    continuous_eval.comp_continuousOn (hw.prodMk hr.continuousOn)
  exact he.congr fun p hp ↦ liftedField_eq_trace hR A₀ A₁ f W (hW p.2 hp.2) hp.1

end LiftSolution

/-- A solution of the homogeneous path equation equals each of its own layers. -/
private theorem homogeneous_layer_eq {R : ℝ} (hR : 0 ≤ R)
    {A₀ A₁ : ℂ → CoefficientPath R} {V : ℂ → Path R} {U : Set ℂ}
    (hU : IsOpen U) (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hV : DifferentiableOn ℂ V U)
    (heq : ∀ z ∈ U, V z = pathInverse hR VolterraAnalyticBounds.exponent
      (coefficientAction (A₀ z) (V z) + coefficientAction (A₁ z) (deriv V z)))
    (k : ℕ) {z : ℂ} (hz : z ∈ U) :
    layer hR VolterraAnalyticBounds.exponent A₀ A₁ V k z = V z := by
  induction k generalizing z with
  | zero => rw [layer_zero]
  | succ k ih =>
      have hevent : layer hR VolterraAnalyticBounds.exponent A₀ A₁ V k =ᶠ[𝓝 z] V := by
        filter_upwards [hU.mem_nhds hz] with w hw
        exact ih hw
      rw [layer_succ hR _ hU hA₀ hA₁ hV k hz]
      simp only [pathLetter, Bool.false_eq_true, ite_false, ite_true]
      rw [ih hz, hevent.deriv_eq, ← map_add]
      exact (heq z hz).symm

/-- A holomorphic solution of the homogeneous path equation vanishes: on every small closed disk it
is bounded and equals each of its layers, and the layers tend to zero. -/
private theorem homogeneous_solution_zero {R : ℝ} (hR : 0 ≤ R)
    {A₀ A₁ : ℂ → CoefficientPath R} {V : ℂ → Path R} {U : Set ℂ}
    (hU : IsOpen U) (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hV : DifferentiableOn ℂ V U)
    (hshape : VolterraAnalyticBounds.DerivativeShape (rawCoefficient hR A₁))
    (heq : ∀ z ∈ U, V z = pathInverse hR VolterraAnalyticBounds.exponent
      (coefficientAction (A₀ z) (V z) + coefficientAction (A₁ z) (deriv V z))) :
    ∀ z ∈ U, V z = 0 := by
  intro z hz
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  have hDisk : Metric.closedBall z (δ / 2) ⊆ U := fun w hw ↦
    hδU (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (by linarith)))
  obtain ⟨M, hM, hbA₀, hbA₁⟩ := exists_matrixBound hR hA₀ hA₁ hDisk
  obtain ⟨B, hB⟩ := (isCompact_closedBall z (δ / 2)).exists_bound_of_continuousOn
    (hV.continuousOn.mono hDisk)
  have hs := VolterraAnalyticBounds.summable_wordLayers (B := max 0 B) (mul_nonneg hM hR)
    (le_trans zero_le_one (le_max_left 1 (δ / 2 - δ / 4)⁻¹))
  refine norm_le_zero_iff.mp (ge_of_tendsto' hs.tendsto_atTop_zero fun k ↦ ?_)
  rw [← homogeneous_layer_eq hR hU hA₀ hA₁ hV heq k hz]
  exact layer_bound hR hU hA₀ hA₁ hV hDisk (by linarith) (le_max_left 0 B) hM hshape hbA₀ hbA₁
    (fun w hw ↦ (hB w hw).trans (le_max_right 0 B)) k
    (Metric.mem_closedBall_self (by positivity))

/-- Uniqueness in the holomorphic continuous-path class, with all local
growth bounds derived from compactness. -/
theorem integral_solution_unique {R : ℝ} (hR : 0 ≤ R)
    {A₀ A₁ : ℂ → CoefficientPath R} {f W₀ W₁ : ℂ → Path R} {U : Set ℂ}
    (hU : IsOpen U) (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hW₀ : DifferentiableOn ℂ W₀ U) (hW₁ : DifferentiableOn ℂ W₁ U)
    (hshape : VolterraAnalyticBounds.DerivativeShape (rawCoefficient hR A₁))
    (heq₀ : ∀ z ∈ U, W₀ z = pathInverse hR VolterraAnalyticBounds.exponent (rhsPath A₀ A₁ f W₀ z))
    (heq₁ : ∀ z ∈ U, W₁ z = pathInverse hR VolterraAnalyticBounds.exponent (rhsPath A₀ A₁ f W₁ z)) :
    EqOn W₀ W₁ U := by
  have hd : ∀ z ∈ U, deriv (W₀ - W₁) z = deriv W₀ z - deriv W₁ z := by
    intro z hz
    exact deriv_fun_sub (hW₀.differentiableAt (hU.mem_nhds hz))
      (hW₁.differentiableAt (hU.mem_nhds hz))
  have heq : ∀ z ∈ U, (W₀ - W₁) z = pathInverse hR VolterraAnalyticBounds.exponent
      (coefficientAction (A₀ z) ((W₀ - W₁) z) +
        coefficientAction (A₁ z) (deriv (W₀ - W₁) z)) := by
    intro z hz
    have hs := congrArg₂ (fun u v : Path R ↦ u - v) (heq₀ z hz) (heq₁ z hz)
    rw [← map_sub] at hs
    refine hs.trans ?_
    congr 1
    rw [hd z hz]
    simp only [rhsPath, map_sub, Pi.sub_apply]
    abel
  intro z hz
  have hzero := homogeneous_solution_zero hR hU hA₀ hA₁ (hW₀.sub hW₁) hshape heq z hz
  exact sub_eq_zero.mp hzero

/-- The same canonical series works locally on every disk in an arbitrary
open parameter domain. Consequently its values are holomorphic on that
domain; uniform estimates are taken on smaller compact neighborhoods. -/
theorem integralSolution_spec_open {R : ℝ} (hR : 0 ≤ R)
    {A₀ A₁ : ℂ → CoefficientPath R} {f : ℂ → Path R} {U : Set ℂ}
    (hU : IsOpen U) (hA₀ : DifferentiableOn ℂ A₀ U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (hf : DifferentiableOn ℂ f U)
    (hshape : VolterraAnalyticBounds.DerivativeShape (rawCoefficient hR A₁)) :
    DifferentiableOn ℂ (integralSolution hR A₀ A₁ f) U ∧
      ∀ z ∈ U, integralSolution hR A₀ A₁ f z =
        pathInverse hR VolterraAnalyticBounds.exponent
          (rhsPath A₀ A₁ f (integralSolution hR A₀ A₁ f) z) := by
  have hlocal : ∀ z ∈ U,
      DifferentiableAt ℂ (integralSolution hR A₀ A₁ f) z ∧
        integralSolution hR A₀ A₁ f z = pathInverse hR VolterraAnalyticBounds.exponent
          (rhsPath A₀ A₁ f (integralSolution hR A₀ A₁ f) z) := by
    intro z hz
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
    have hDisk : Metric.closedBall z (δ / 2) ⊆ U := fun w hw ↦
      hδU (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (by linarith)))
    have hgap : δ / 4 < δ / 2 := by linarith
    obtain ⟨hholo, heq⟩ := integralSolution_spec hR hU hA₀ hA₁ hf hDisk hgap hshape
    have hz' : z ∈ Metric.ball z (δ / 4) := Metric.mem_ball_self (by positivity)
    exact ⟨hholo.differentiableAt (Metric.isOpen_ball.mem_nhds hz'), heq z hz'⟩
  exact ⟨fun z hz ↦ (hlocal z hz).1.differentiableWithinAt, fun z hz ↦ (hlocal z hz).2⟩

end NavierStokes.NilpotentVolterra
