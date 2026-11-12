/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Axis.Natural.Bounds.Contraction
import NavierStokes.Profiles.Axis.Coefficients.Evaluation.Algebra
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# From the coefficient fixed point to axis profiles

The contraction of Proposition B.2 runs in the coefficient space of Section B.2. Coefficient
families are evaluated as functions of `(Y, η)` on the strip of radius 20, and each coefficient
operation matches the corresponding operation on functions: products, the regular radial inverse,
parameter and radial derivatives, and the pressure primitive `p = I(g²Φ²)` of (B.14).

The fixed point therefore gives smooth profiles solving the equations of Proposition B.2. The
axis data are inputs in the coefficient space, constructed elsewhere.

## Main definitions

* `ParameterData`, `parameters`: the fixed fields as functions.
* `pressureCoefficient`: the radial primitive of the pressure source.
* `IsScaledSolution`: the scaled equations for smooth profiles.
* `UniformMixedError`: uniform estimates for every mixed derivative.

## Main results

* `pressure_equation`, `pressure_integral`: the pressure solves `∂_Y p = a² Φ²` from the axis.
* `integrated_solution`: the integrated coefficient equations give the scaled equations.
* `uniformMixedError_of_norm`: a norm bound gives the uniform mixed error bound.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition B.2: the pressure `p = I(g²Φ²)` of (B.14), the rescaled equations with
  the remainders `R₁, R₂`, and the evaluation of the fixed point for `|Y| < 20`.
-/

public section

noncomputable section

namespace NavierStokes.NaturalAxisBridge

private local instance (I : AxisCoefficientSpace.Window) (ε : ℝ) :
    NormedAddCommGroup (AxisCoefficientSpace.AxisSpace I ε) := inferInstance
private local instance (I : AxisCoefficientSpace.Window) (ε : ℝ) :
    NormedSpace ℝ (AxisCoefficientSpace.AxisSpace I ε) := inferInstance

open Set Filter
open scoped Topology ContDiff
open AxisCoefficientSpace AxisWeightEstimates

/-- Ordinary radial partial derivative of a function. -/
@[expose] def partialY (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun Y ↦ F (Y, p.2)) p.1

/-- Ordinary parameter partial derivative of a function. -/
@[expose] def partialEta (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun η ↦ F (p.1, η)) p.2

/-- Mixed derivative, with the order used by the paper's jet bounds. -/
@[expose] def mixedDerivative (k m : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv m (fun η ↦ iteratedDeriv k (fun Y ↦ F (Y, η)) p.1) p.2

/-- The singular radial differential expression, evaluated without division by `Y`. -/
@[expose] def radialDifferential (r : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * iteratedDeriv 2 (fun Y ↦ F (Y, p.2)) p.1 + (r : ℝ) * partialY F p

/-- The same expression in terms of the rigorously differentiated sums. -/
def radialEvaluation (I : Window) (ε : ℝ) (r : ℕ) (A : AxisSpace I ε) (p : ℝ × ℝ) : ℝ :=
  p.1 * AxisEvaluation.mixedSeries I ε A 2 0 p +
    (r : ℝ) * AxisEvaluation.mixedSeries I ε A 1 0 p

/-- On the strip, the radial derivative of an evaluated profile is its mixed series of order
`(1, 0)`. -/
theorem partialY_profile (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A : AxisSpace I ε) {p : ℝ × ℝ} (hp : p ∈ AxisEvaluation.strip I 20) :
    partialY (AxisEvaluation.profile I ε A) p = AxisEvaluation.mixedSeries I ε A 1 0 p := by
  simpa only [partialY, AxisEvaluation.mixedSeries_zero] using
    (AxisEvaluation.mixedSeries_hasDerivAt_Y I hε A 0 0 hp.1 hp.2).deriv

/-- On the strip, the parameter derivative of an evaluated profile is its mixed series of order
`(0, 1)`. -/
theorem partialEta_profile (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A : AxisSpace I ε) {p : ℝ × ℝ} (hp : p ∈ AxisEvaluation.strip I 20) :
    partialEta (AxisEvaluation.profile I ε A) p = AxisEvaluation.mixedSeries I ε A 0 1 p := by
  simpa only [partialEta, AxisEvaluation.mixedSeries_zero] using
    (AxisEvaluation.mixedSeries_hasDerivAt_eta I hε A 0 0 hp.1 hp.2).deriv

/-- On the strip, the coefficient-level radial evaluation agrees with the radial differential of the
evaluated profile. -/
private theorem radialEvaluation_eq (I : Window) {ε : ℝ} (hε : 0 < ε)
    (r : ℕ) (A : AxisSpace I ε) {p : ℝ × ℝ} (hp : p ∈ AxisEvaluation.strip I 20) :
    radialEvaluation I ε r A p = radialDifferential r (AxisEvaluation.profile I ε A) p := by
  have h2 := AxisEvaluation.iteratedDeriv_Y I hε A 0 0 2 hp.1 hp.2
  simp only [AxisEvaluation.mixedSeries_zero, Nat.zero_add] at h2
  rw [radialEvaluation, radialDifferential, partialY_profile I hε A hp, h2]

/-- Profile evaluation is additive inside radius 20. -/
private theorem profile_add (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A B : AxisSpace I ε) {p : ℝ × ℝ} (hp : |p.1| < 20) :
    AxisEvaluation.profile I ε (A + B) p =
      AxisEvaluation.profile I ε A p + AxisEvaluation.profile I ε B p := by
  simpa only [AxisEvaluation.mixedSeries_zero] using
    AxisEvaluation.mixedSeries_add I hε A B 0 0 hp

/-- Profile evaluation commutes with scalar multiplication. -/
theorem profile_smul (I : Window) (ε c : ℝ) (A : AxisSpace I ε) (p : ℝ × ℝ) :
    AxisEvaluation.profile I ε (c • A) p = c * AxisEvaluation.profile I ε A p := by
  simpa only [AxisEvaluation.mixedSeries_zero] using
    AxisEvaluation.mixedSeries_smul I ε c A 0 0 p

/-- Profile evaluation commutes with subtraction inside radius 20. -/
private theorem profile_sub (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A B : AxisSpace I ε) {p : ℝ × ℝ} (hp : |p.1| < 20) :
    AxisEvaluation.profile I ε (A - B) p =
      AxisEvaluation.profile I ε A p - AxisEvaluation.profile I ε B p := by
  simpa only [AxisEvaluation.mixedSeries_zero] using
    AxisEvaluation.mixedSeries_sub I hε A B 0 0 hp

/-- Radial evaluation is additive inside radius 20. -/
private theorem radialEvaluation_add (I : Window) {ε : ℝ} (hε : 0 < ε)
    (r : ℕ) (A B : AxisSpace I ε) {p : ℝ × ℝ} (hp : |p.1| < 20) :
    radialEvaluation I ε r (A + B) p =
      radialEvaluation I ε r A p + radialEvaluation I ε r B p := by
  simp only [radialEvaluation, AxisEvaluation.mixedSeries_add I hε A B _ _ hp]
  ring

/-- Radial evaluation commutes with subtraction inside radius 20. -/
private theorem radialEvaluation_sub (I : Window) {ε : ℝ} (hε : 0 < ε)
    (r : ℕ) (A B : AxisSpace I ε) {p : ℝ × ℝ} (hp : |p.1| < 20) :
    radialEvaluation I ε r (A - B) p =
      radialEvaluation I ε r A p - radialEvaluation I ε r B p := by
  simp only [radialEvaluation, AxisEvaluation.mixedSeries_sub I hε A B _ _ hp]
  ring

/-- Radial evaluation commutes with scalar multiplication. -/
private theorem radialEvaluation_smul (I : Window) (ε c : ℝ)
    (r : ℕ) (A : AxisSpace I ε) (p : ℝ × ℝ) :
    radialEvaluation I ε r (c • A) p = c * radialEvaluation I ε r A p := by
  simp only [radialEvaluation, AxisEvaluation.mixedSeries_smul]
  ring

/-- Fixed axis data have radial degree zero; parameter dependence remains unrestricted. -/
@[expose] def RadiallyConstant (I : Window) (ε : ℝ) (A : AxisSpace I ε) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ η : ℝ, η ∈ I.interval → coefficient I (weight ε) A n η = 0

/-- The parameter function represented by the zeroth radial coefficient. -/
@[expose] def inputValue (I : Window) (ε : ℝ) (A : AxisSpace I ε) : ℝ → ℝ :=
  coefficient I (weight ε) A 0

/-- A radially constant family evaluates to its input value. -/
private theorem profile_inputValue (I : Window) (ε : ℝ) (A : AxisSpace I ε)
    (hA : RadiallyConstant I ε A) {p : ℝ × ℝ} (hη : p.2 ∈ I.interval) :
    AxisEvaluation.profile I ε A p = inputValue I ε A p.2 := by
  unfold AxisEvaluation.profile
  rw [tsum_eq_single 0]
  · simp [inputValue]
  · intro n hn
    simp only [hA n hn _ hη, mul_zero]

/-- A radially constant family has zero radial evaluation. -/
private theorem radialEvaluation_constant (I : Window) {ε : ℝ} (hε : 0 < ε)
    (r : ℕ) (A : AxisSpace I ε) (hA : RadiallyConstant I ε A)
    {p : ℝ × ℝ} (hp : p ∈ AxisEvaluation.strip I 20) :
    radialEvaluation I ε r A p = 0 := by
  rw [radialEvaluation_eq I hε r A hp]
  have hfun : (fun Y ↦ AxisEvaluation.profile I ε A (Y, p.2)) =
      fun _ : ℝ ↦ inputValue I ε A p.2 := by
    funext Y
    exact profile_inputValue I ε A hA (p := (Y, p.2)) ⟨hp.2.1.le, hp.2.2.le⟩
  simp only [radialDifferential, partialY, hfun]
  norm_num [iteratedDeriv_succ, iteratedDeriv_zero]

/-- The product with a radially constant family multiplies each radial coefficient by the constant
coefficient. -/
theorem coefficient_product_constant (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A B : AxisSpace I ε) (hA : RadiallyConstant I ε A)
    (n : ℕ) {η : ℝ} (hη : η ∈ I.interval) :
    coefficient I (weight ε) (AxisOperators.product I hε A B) n η =
      coefficient I (weight ε) A 0 η * coefficient I (weight ε) B n η := by
  classical
  rw [AxisOperators.coefficient_product I hε A B n hη]
  apply Finset.sum_eq_single (0, n)
  · intro ij hij hne
    have hi : ij.1 ≠ 0 := by
      intro hi
      have hs := Finset.mem_antidiagonal.mp hij
      apply hne
      apply Prod.ext
      · exact hi
      · simpa only [hi, zero_add] using hs
    simp only [hA ij.1 hi η hη, zero_mul]
  · simp

/-- A fixed parameter multiplier commutes with the radial differential expression. -/
private theorem radialEvaluation_product_constant (I : Window) {ε : ℝ} (hε : 0 < ε)
    (r : ℕ) (A B : AxisSpace I ε) (hA : RadiallyConstant I ε A)
    {p : ℝ × ℝ} (hp : p ∈ AxisEvaluation.strip I 20) :
    radialEvaluation I ε r (AxisOperators.product I hε A B) p =
      AxisEvaluation.profile I ε A p * radialEvaluation I ε r B p := by
  have hη : p.2 ∈ I.interval := ⟨hp.2.1.le, hp.2.2.le⟩
  have hY : |p.1| < 20 := abs_lt.mpr hp.1
  change AxisEvaluationAlgebra.radialValue I ε r (AxisOperators.product I hε A B) p =
    AxisEvaluation.profile I ε A p * AxisEvaluationAlgebra.radialValue I ε r B p
  rw [AxisEvaluationAlgebra.radialValue_series I hε r _ hY,
    AxisEvaluationAlgebra.radialValue_series I hε r _ hY,
    profile_inputValue I ε A hA hη, inputValue, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [coefficient_product_constant I hε A B hA (n + 1) hη]
  ring

/-- Profile evaluation commutes with negation. -/
private theorem profile_neg (I : Window) (ε : ℝ) (A : AxisSpace I ε) (p : ℝ × ℝ) :
    AxisEvaluation.profile I ε (-A) p = -AxisEvaluation.profile I ε A p := by
  simpa only [neg_one_smul, neg_one_mul] using profile_smul I ε (-1) A p

/-- Radial evaluation inverts the regular radial inverse on the strip. -/
private theorem radialEvaluation_regularInverse (I : Window) {ε : ℝ} (hε : 0 < ε)
    (r : ℕ) (hr : 1 ≤ r) (A : AxisSpace I ε)
    {p : ℝ × ℝ} (hp : p ∈ AxisEvaluation.strip I 20) :
    radialEvaluation I ε r (AxisOperators.regularInverse I hε r hr A) p =
      AxisEvaluation.profile I ε A p :=
  AxisEvaluationAlgebra.regularInverse_equation I hε r hr A
    (abs_lt.mpr hp.1) ⟨hp.2.1.le, hp.2.2.le⟩

/-- Radial evaluation of the inverse parameter product gives `∂_η A · B`. -/
private theorem radialEvaluation_param (I : Window) {ε : ℝ} (hε : 0 < ε)
    (r : ℕ) (hr : 1 ≤ r) (A B : AxisSpace I ε)
    {p : ℝ × ℝ} (hp : p ∈ AxisEvaluation.strip I 20) :
    radialEvaluation I ε r (AxisOperators.inverseParamProduct I hε r hr A B) p =
      partialEta (AxisEvaluation.profile I ε A) p * AxisEvaluation.profile I ε B p := by
  rw [partialEta_profile I hε A hp]
  exact AxisEvaluationAlgebra.inverseParamProduct_equation I hε r hr A B
    (abs_lt.mpr hp.1) ⟨hp.2.1.le, hp.2.2.le⟩

/-- Radial evaluation of the inverse dot product gives `A · Y ∂_Y B`. -/
private theorem radialEvaluation_dot (I : Window) {ε : ℝ} (hε : 0 < ε)
    (r : ℕ) (hr : 1 ≤ r) (A B : AxisSpace I ε)
    {p : ℝ × ℝ} (hp : p ∈ AxisEvaluation.strip I 20) :
    radialEvaluation I ε r (AxisOperators.inverseDotProduct I hε r hr A B) p =
      AxisEvaluation.profile I ε A p * (p.1 * partialY (AxisEvaluation.profile I ε B) p) := by
  rw [partialY_profile I hε B hp]
  exact AxisEvaluationAlgebra.inverseDotProduct_equation I hε r hr A B
    (abs_lt.mpr hp.1) ⟨hp.2.1.le, hp.2.2.le⟩

/-- Radial evaluation of the inverse mixed product gives `∂_η A · Y ∂_Y B`. -/
private theorem radialEvaluation_mixed (I : Window) {ε : ℝ} (hε : 0 < ε)
    (r : ℕ) (hr : 1 ≤ r) (A B : AxisSpace I ε)
    {p : ℝ × ℝ} (hp : p ∈ AxisEvaluation.strip I 20) :
    radialEvaluation I ε r (AxisOperators.inverseMixed I hε r hr A B) p =
      partialEta (AxisEvaluation.profile I ε A) p *
        (p.1 * partialY (AxisEvaluation.profile I ε B) p) := by
  rw [partialEta_profile I hε A hp, partialY_profile I hε B hp]
  exact AxisEvaluationAlgebra.inverseMixed_equation I hε r hr A B
    (abs_lt.mpr hp.1) ⟨hp.2.1.le, hp.2.2.le⟩

/-- Fixed parameter functions appearing in the scaled natural equations. -/
structure ParameterData where
  /-- The amplitude exponent `A = 1/2 + h`. -/
  A : ℝ
  /-- The drift coefficient `D = 1/2 - h`. -/
  D : ℝ
  /-- The similarity parameter `h`. -/
  h : ℝ
  /-- The cutoff `χ` of (B.2). -/
  chi : ℝ → ℝ
  /-- The edge factor `d = 1 - η²`. -/
  d : ℝ → ℝ
  /-- The reciprocal `1 / L` of `L = 1 - 2hη²`. -/
  inverseL : ℝ → ℝ
  /-- The axial axis datum `U∗`. -/
  uStar : ℝ → ℝ
  /-- The parameter derivative `U∗'` of the axial datum. -/
  uStarEta : ℝ → ℝ
  /-- The coefficient `W∗` of (B.1). -/
  wStar : ℝ → ℝ
  /-- The transport coefficient `H∗` of (B.1). -/
  hStar : ℝ → ℝ
  /-- The coefficient `ζ∗` of (B.3). -/
  kappa : ℝ → ℝ
  /-- The angular source `Z∗` of (B.1). -/
  zStar : ℝ → ℝ

/-- The fixed fields of the integrated system, interpreted as functions. -/
@[expose] def parameters (I : Window) (ε : ℝ) (χ : AxisSpace I ε)
    (d : AxisContraction.AxisData (AxisSpace I ε)) : ParameterData where
  A := d.A
  D := d.D
  h := d.h
  chi := inputValue I ε χ
  d := inputValue I ε d.d
  inverseL := inputValue I ε d.inverseL
  uStar := inputValue I ε d.uStar
  uStarEta := inputValue I ε d.uStarEta
  wStar := inputValue I ε d.wStar
  hStar := inputValue I ε d.hStar
  kappa := inputValue I ε d.normalizedGradient
  zStar := inputValue I ε d.zStar

/-- Fixed analytic input data are independent of the radial coordinate.
These hypotheses concern only the given inputs, never the unknown profiles. -/
structure CompatibleData (I : Window) (ε : ℝ) (χ : AxisSpace I ε)
    (d : AxisContraction.AxisData (AxisSpace I ε)) : Prop where
  /-- The coefficient `χ` is radially constant on the axis strip. -/
  chi_radial : RadiallyConstant I ε χ
  /-- The constant-one input is radially constant on the axis strip. -/
  one_radial : RadiallyConstant I ε d.one
  /-- The parameter input is radially constant on the axis strip. -/
  eta_radial : RadiallyConstant I ε d.eta
  /-- The coefficient `d` is radially constant on the axis strip. -/
  d_radial : RadiallyConstant I ε d.d
  /-- The inverse scale is radially constant on the axis strip. -/
  inverseL_radial : RadiallyConstant I ε d.inverseL
  /-- The reference axial value is radially constant on the axis strip. -/
  uStar_radial : RadiallyConstant I ε d.uStar
  /-- The parameter derivative of the reference axial value is radially constant. -/
  uStarEta_radial : RadiallyConstant I ε d.uStarEta
  /-- The reference vorticity input is radially constant on the axis strip. -/
  wStar_radial : RadiallyConstant I ε d.wStar
  /-- The reference `h` input is radially constant on the axis strip. -/
  hStar_radial : RadiallyConstant I ε d.hStar
  /-- The normalized reference gradient is radially constant on the axis strip. -/
  gradient_radial : RadiallyConstant I ε d.normalizedGradient
  /-- The reference `z` input is radially constant on the axis strip. -/
  zStar_radial : RadiallyConstant I ε d.zStar
  /-- Evaluation of the constant-one input on the real parameter interval gives one. -/
  one_value : ∀ η ∈ I.interval, inputValue I ε d.one η = 1
  /-- Evaluation of the parameter input on the real interval gives the parameter itself. -/
  eta_value : ∀ η ∈ I.interval, inputValue I ε d.eta η = η

/-- The pressure source in the complete coefficient space. -/
def pressureSource (I : Window) {ε : ℝ} (hε : 0 < ε)
    (a Φ : AxisSpace I ε) : AxisSpace I ε :=
  AxisOperators.product I hε (AxisOperators.product I hε a a)
    (AxisOperators.product I hε Φ Φ)

/-- The pressure coefficient: the radial primitive of the pressure source `a² Φ²`. -/
def pressureCoefficient (I : Window) {ε : ℝ} (hε : 0 < ε)
    (a Φ : AxisSpace I ε) : AxisSpace I ε :=
  AxisOperators.primitive I hε (pressureSource I hε a Φ)

/-- The reconstructed axial profile `U=U*+Λ⁻¹u`. -/
@[expose] def reconstructedU (d : ParameterData) (t : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  d.uStar p.2 + t * u p

/-- The transport coefficient using the regular radial average. -/
@[expose] def reconstructedW (d : ParameterData) (t : ℝ) (B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  d.wStar p.2 - t * ((2 * d.D * p.2) * B p + d.d p.2 * partialEta B p)

/-- The reconstructed transport coefficient `H = H∗ + Λ⁻¹ d u` of (B.14). -/
@[expose] def reconstructedH (d : ParameterData) (t : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  d.hStar p.2 + t * d.d p.2 * u p

/-- The angular remainder `R₁` in the proof of Proposition B.2, using ordinary derivatives of
functions and `κ=ξ₀/Λ`. -/
@[expose] def angularRemainder (d : ParameterData) (t : ℝ)
    (Φ u B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  d.inverseL p.2 *
    ((reconstructedW d t B p + d.h * (1 - 2 * p.2 * reconstructedU d t u p) +
        d.d p.2 * u p * d.kappa p.2) * Φ p +
      reconstructedW d t B p * (p.1 * partialY Φ p) +
      reconstructedH d t u p * partialEta Φ p)

/-- The expanded axial remainder `R₂` in the proof of Proposition B.2, including all pressure
terms and the parameter derivative of the pressure correction. -/
@[expose] def axialRemainder (d : ParameterData) (t : ℝ)
    (u B P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  d.inverseL p.2 *
    (d.A * (1 - 4 * p.2 * d.uStar p.2) * u p -
      2 * d.A * p.2 * t * (u p) ^ 2 +
      reconstructedW d t B p * (p.1 * partialY u p) +
      d.hStar p.2 * partialEta u p + d.d p.2 * d.uStarEta p.2 * u p +
      t * d.d p.2 * u p * partialEta u p -
      4 * d.A * p.2 * P p + d.d p.2 * partialEta P p -
      2 * p.2 * (p.1 * partialY P p))

/-- The target is an equation for smooth profiles, together with the
regular-average and pressure identities that determine its auxiliary fields. -/
structure IsScaledSolution (I : Window) (d : ParameterData) (t : ℝ) (a : ℝ → ℝ)
    (Φ u B P : ℝ × ℝ → ℝ) : Prop where
  /-- The angular profile is smooth on the scaled axis strip. -/
  phi_smooth : ContDiffOn ℝ ∞ Φ (AxisEvaluation.strip I 20)
  /-- The axial profile is smooth on the scaled axis strip. -/
  u_smooth : ContDiffOn ℝ ∞ u (AxisEvaluation.strip I 20)
  /-- The averaged axial profile is smooth on the scaled axis strip. -/
  average_smooth : ContDiffOn ℝ ∞ B (AxisEvaluation.strip I 20)
  /-- The pressure profile is smooth on the scaled axis strip. -/
  pressure_smooth : ContDiffOn ℝ ∞ P (AxisEvaluation.strip I 20)
  /-- The angular profile is normalized to one on the axis. -/
  phi_axis : ∀ η ∈ Ioo I.left I.right, Φ (0, η) = 1
  /-- The axial profile vanishes on the axis. -/
  u_axis : ∀ η ∈ Ioo I.left I.right, u (0, η) = 0
  /-- The averaged axial profile equals the axial profile on the axis. -/
  average_axis : ∀ η ∈ Ioo I.left I.right, B (0, η) = u (0, η)
  /-- The pressure profile vanishes on the axis. -/
  pressure_axis : ∀ η ∈ Ioo I.left I.right, P (0, η) = 0
  /-- The averaged profile satisfies `B + y ∂y B = u` on the strip. -/
  average_equation : ∀ p ∈ AxisEvaluation.strip I 20,
    B p + p.1 * partialY B p = u p
  /-- The radial pressure derivative equals the squared angular velocity. -/
  pressure_equation : ∀ p ∈ AxisEvaluation.strip I 20,
    partialY P p = (a p.2) ^ 2 * (Φ p) ^ 2
  /-- The averaged profile satisfies its integral identity from the axis. -/
  average_integral : ∀ p ∈ AxisEvaluation.strip I 20,
    p.1 * B p = ∫ y in (0 : ℝ)..p.1, u (y, p.2)
  /-- The pressure is the integral of the squared angular velocity from the axis. -/
  pressure_integral : ∀ p ∈ AxisEvaluation.strip I 20,
    P p = ∫ y in (0 : ℝ)..p.1, (a p.2) ^ 2 * (Φ (y, p.2)) ^ 2
  /-- The angular profile satisfies the scaled angular differential equation. -/
  angular_equation : ∀ p ∈ AxisEvaluation.strip I 20,
    2 * radialDifferential 2 Φ p = -d.chi p.2 * Φ p + t * angularRemainder d t Φ u B p
  /-- The axial profile satisfies the scaled axial differential equation. -/
  axial_equation : ∀ p ∈ AxisEvaluation.strip I 20,
    2 * radialDifferential 1 u p = -d.inverseL p.2 * d.zStar p.2 + t * axialRemainder d t u B P p

/-- Differentiating the first integrated remainder gives
the first scaled differential remainder, including the mixed term. -/
private theorem angular_remainder_evaluation (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) (d : AxisContraction.AxisData (AxisSpace I ε))
    (hd : CompatibleData I ε χ d) (t : ℝ) (a : AxisSpace I ε)
    (x : AxisSpace I ε × AxisSpace I ε) {p : ℝ × ℝ}
    (hp : p ∈ AxisEvaluation.strip I 20) :
    radialEvaluation I ε 2
        (AxisContraction.naturalRemainder (AxisContraction.coefficientOperators I hε)
          d (ContinuousLinearMap.id ℝ _) t a x).1 p =
      angularRemainder (parameters I ε χ d) t
        (AxisEvaluation.profile I ε x.1) (AxisEvaluation.profile I ε x.2)
        (AxisEvaluation.profile I ε (AxisOperators.average I hε x.2)) p := by
  have hY : |p.1| < 20 := abs_lt.mpr hp.1
  have hη : p.2 ∈ I.interval := ⟨hp.2.1.le, hp.2.2.le⟩
  have radd := fun A B ↦ radialEvaluation_add I hε 2 A B hY
  have rsub := fun A B ↦ radialEvaluation_sub I hε 2 A B hY
  have rsmul := fun c A ↦ radialEvaluation_smul I ε c 2 A p
  have rj := fun A ↦ radialEvaluation_regularInverse I hε 2 (by norm_num) A hp
  have rp := fun A B ↦ radialEvaluation_param I hε 2 (by norm_num) A B hp
  have rd := fun A B ↦ radialEvaluation_dot I hε 2 (by norm_num) A B hp
  have rm := fun A B ↦ radialEvaluation_mixed I hε 2 (by norm_num) A B hp
  have rfactor := fun A ↦ radialEvaluation_product_constant I hε 2 d.d A hd.d_radial hp
  have rinv := fun A ↦ radialEvaluation_product_constant I hε 2 d.inverseL A hd.inverseL_radial hp
  have pmul := fun A B ↦ AxisEvaluationAlgebra.profile_product I hε A B hY hη
  have padd := fun A B ↦ profile_add I hε A B hY
  have psub := fun A B ↦ profile_sub I hε A B hY
  have psmul := fun c A ↦ profile_smul I ε c A p
  have pbase := fun A hA ↦ profile_inputValue I ε A hA hη
  dsimp only [AxisContraction.naturalRemainder, AxisContraction.coefficientOperators,
    ContinuousLinearMap.id_apply]
  simp only [rinv, radd, rsub, rsmul, rj, rp, rd, rm, rfactor]
  simp only [AxisContraction.angularLinearCoefficient,
    AxisContraction.angularQuadraticCoefficient, AxisContraction.averageCoefficient,
    AxisContraction.angularSlowCoefficient,
    pmul, padd, psub, psmul]
  simp only [pbase d.one hd.one_radial, pbase d.eta hd.eta_radial,
    pbase d.d hd.d_radial, pbase d.inverseL hd.inverseL_radial,
    pbase d.uStar hd.uStar_radial, pbase d.wStar hd.wStar_radial,
    pbase d.hStar hd.hStar_radial, pbase d.normalizedGradient hd.gradient_radial,
    hd.one_value p.2 hη, hd.eta_value p.2 hη]
  simp only [angularRemainder, reconstructedW, reconstructedU, reconstructedH, parameters]
  ring

/-- Differentiating the second integrated remainder gives the complete
axial differential remainder, with the pressure derivatives. -/
private theorem axial_remainder_evaluation (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) (d : AxisContraction.AxisData (AxisSpace I ε))
    (hd : CompatibleData I ε χ d) (t : ℝ) (a : AxisSpace I ε)
    (x : AxisSpace I ε × AxisSpace I ε) {p : ℝ × ℝ}
    (hp : p ∈ AxisEvaluation.strip I 20) :
    radialEvaluation I ε 1
        (AxisContraction.naturalRemainder (AxisContraction.coefficientOperators I hε)
          d (ContinuousLinearMap.id ℝ _) t a x).2 p =
      axialRemainder (parameters I ε χ d) t
        (AxisEvaluation.profile I ε x.2)
        (AxisEvaluation.profile I ε (AxisOperators.average I hε x.2))
        (AxisEvaluation.profile I ε (pressureCoefficient I hε a x.1)) p := by
  have hY : |p.1| < 20 := abs_lt.mpr hp.1
  have hη : p.2 ∈ I.interval := ⟨hp.2.1.le, hp.2.2.le⟩
  have radd := fun A B ↦ radialEvaluation_add I hε 1 A B hY
  have rsub := fun A B ↦ radialEvaluation_sub I hε 1 A B hY
  have rsmul := fun c A ↦ radialEvaluation_smul I ε c 1 A p
  have rj := fun A ↦ radialEvaluation_regularInverse I hε 1 (by norm_num) A hp
  have rp := fun A B ↦ radialEvaluation_param I hε 1 (by norm_num) A B hp
  have rd := fun A B ↦ radialEvaluation_dot I hε 1 (by norm_num) A B hp
  have rm := fun A B ↦ radialEvaluation_mixed I hε 1 (by norm_num) A B hp
  have rfactor := fun A ↦ radialEvaluation_product_constant I hε 1 d.d A hd.d_radial hp
  have rinv := fun A ↦ radialEvaluation_product_constant I hε 1 d.inverseL A hd.inverseL_radial hp
  have pmul := fun A B ↦ AxisEvaluationAlgebra.profile_product I hε A B hY hη
  have padd := fun A B ↦ profile_add I hε A B hY
  have psub := fun A B ↦ profile_sub I hε A B hY
  have psmul := fun c A ↦ profile_smul I ε c A p
  have pneg := fun A ↦ profile_neg I ε A p
  have pbase := fun A hA ↦ profile_inputValue I ε A hA hη
  have pparam := fun A ↦ AxisEvaluationAlgebra.parameterPrimitive_eq_deriv_eta
    I hε A hp.1 hp.2
  have pmy (A : AxisSpace I ε) :
      AxisEvaluation.profile I ε (AxisOperators.mulY I hε A) p =
        p.1 * partialY (AxisEvaluation.profile I ε (AxisOperators.primitive I hε A)) p := by
    rw [AxisEvaluationAlgebra.profile_mulY I hε A hY hη,
      partialY_profile I hε _ hp, AxisEvaluationAlgebra.primitive_Y_value I hε A hY hη]
  dsimp only [AxisContraction.naturalRemainder, AxisContraction.coefficientOperators]
  simp only [rinv, radd, rsub, rsmul, rj, rp, rd, rm, rfactor]
  simp only [AxisContraction.axialLinearCoefficient, AxisContraction.axialQuadraticCoefficient,
    AxisContraction.averageCoefficient,
    pmul, padd, psub, psmul, pneg, pparam, pmy]
  simp only [pbase d.one hd.one_radial, pbase d.eta hd.eta_radial,
    pbase d.d hd.d_radial, pbase d.inverseL hd.inverseL_radial,
    pbase d.uStar hd.uStar_radial, pbase d.uStarEta hd.uStarEta_radial,
    pbase d.wStar hd.wStar_radial, pbase d.hStar hd.hStar_radial,
    hd.one_value p.2 hη, hd.eta_value p.2 hη]
  simp only [axialRemainder, reconstructedW, parameters, pressureCoefficient, pressureSource,
    partialEta]
  ring

/-- Both integrated remainders have exactly zero axis value. -/
private theorem remainder_axis_zero (I : Window) {ε : ℝ} (hε : 0 < ε)
    (d : AxisContraction.AxisData (AxisSpace I ε)) (t : ℝ) (a : AxisSpace I ε)
    (x : AxisSpace I ε × AxisSpace I ε) {η : ℝ} (hη : η ∈ I.interval) :
    AxisEvaluation.profile I ε
        (AxisContraction.naturalRemainder (AxisContraction.coefficientOperators I hε)
          d (ContinuousLinearMap.id ℝ _) t a x).1 (0, η) = 0 ∧
      AxisEvaluation.profile I ε
        (AxisContraction.naturalRemainder (AxisContraction.coefficientOperators I hε)
          d (ContinuousLinearMap.id ℝ _) t a x).2 (0, η) = 0 := by
  have hY : |(0 : ℝ)| < 20 := by norm_num
  have padd := fun A B ↦ profile_add I hε A B (p := (0, η)) hY
  have psub := fun A B ↦ profile_sub I hε A B (p := (0, η)) hY
  have psmul := fun c A ↦ profile_smul I ε c A (0, η)
  have pmul := fun A B ↦ AxisEvaluationAlgebra.profile_product I hε A B hY hη
  have pj := fun r hr A ↦ AxisEvaluationAlgebra.regularInverse_axis_zero I hε r hr A hη
  have pp : ∀ r hr (A B : AxisSpace I ε),
      AxisEvaluation.profile I ε (AxisOperators.inverseParamProduct I hε r hr A B) (0, η) = 0 :=
    fun r hr A B ↦ (AxisEvaluationAlgebra.profile_axis I ε _ η).trans
      (AxisOperators.jet_inverseParamProduct I hε r hr A B 0 0 hη)
  have pd : ∀ r hr (A B : AxisSpace I ε),
      AxisEvaluation.profile I ε (AxisOperators.inverseDotProduct I hε r hr A B) (0, η) = 0 :=
    fun r hr A B ↦ (AxisEvaluationAlgebra.profile_axis I ε _ η).trans
      (AxisOperators.jet_inverseDotProduct I hε r hr A B 0 0 hη)
  have pm : ∀ r hr (A B : AxisSpace I ε),
      AxisEvaluation.profile I ε (AxisOperators.inverseMixed I hε r hr A B) (0, η) = 0 :=
    fun r hr A B ↦ (AxisEvaluationAlgebra.profile_axis I ε _ η).trans
      (AxisOperators.jet_inverseMixed I hε r hr A B 0 0 hη)
  constructor <;>
    dsimp only [AxisContraction.naturalRemainder, AxisContraction.coefficientOperators,
      ContinuousLinearMap.id_apply] <;>
    simp only [padd, psub, psmul, pmul, pj, pp, pd, pm, mul_zero,
      add_zero, sub_zero]

/-- The natural resolvent operator vanishes on the axis `Y = 0`. -/
private theorem naturalOperator_axis_zero (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ A : AxisSpace I ε) {η : ℝ} (hη : η ∈ I.interval) :
    AxisEvaluation.profile I ε (AxisResolvent.naturalOperator I hε χ A) (0, η) = 0 := by
  simp only [AxisResolvent.naturalOperator, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, profile_smul,
    AxisEvaluationAlgebra.regularInverse_axis_zero I hε _ _ _ hη, mul_zero]

/-- For radially constant `χ`, the radial evaluation of the natural operator is `χ/2` times the
profile. -/
private theorem radialEvaluation_naturalOperator (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ A : AxisSpace I ε) (hχ : RadiallyConstant I ε χ)
    {p : ℝ × ℝ} (hp : p ∈ AxisEvaluation.strip I 20) :
    radialEvaluation I ε 2 (AxisResolvent.naturalOperator I hε χ A) p =
      (1 / 2 : ℝ) * inputValue I ε χ p.2 * AxisEvaluation.profile I ε A p := by
  simp only [AxisResolvent.naturalOperator, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, radialEvaluation_smul]
  rw [radialEvaluation_regularInverse I hε 2 (by norm_num) _ hp,
    AxisEvaluationAlgebra.profile_product I hε χ A (abs_lt.mpr hp.1) ⟨hp.2.1.le, hp.2.2.le⟩,
    profile_inputValue I ε χ hχ ⟨hp.2.1.le, hp.2.2.le⟩]
  ring

/-- The pressure coefficient solves `∂_Y p = a² Φ²`, the pressure equation `p = I(g²Φ²)` of (B.14).
-/
theorem pressure_equation (I : Window) {ε : ℝ} (hε : 0 < ε)
    (a Φ : AxisSpace I ε) (ha : RadiallyConstant I ε a)
    {p : ℝ × ℝ} (hp : p ∈ AxisEvaluation.strip I 20) :
    partialY (AxisEvaluation.profile I ε (pressureCoefficient I hε a Φ)) p =
      (inputValue I ε a p.2) ^ 2 * (AxisEvaluation.profile I ε Φ p) ^ 2 := by
  have hY : |p.1| < 20 := abs_lt.mpr hp.1
  have hη : p.2 ∈ I.interval := ⟨hp.2.1.le, hp.2.2.le⟩
  rw [pressureCoefficient, partialY_profile I hε _ hp,
    AxisEvaluationAlgebra.primitive_Y_value I hε _ hY hη]
  simp only [pressureSource, AxisEvaluationAlgebra.profile_product I hε _ _ hY hη,
    profile_inputValue I ε a ha hη]
  ring

/-- The pressure field is the ordinary integral from the axis, rather
than merely a formal coefficient primitive. -/
theorem pressure_integral (I : Window) {ε : ℝ} (hε : 0 < ε)
    (a Φ : AxisSpace I ε) (ha : RadiallyConstant I ε a)
    {p : ℝ × ℝ} (hp : p ∈ AxisEvaluation.strip I 20) :
    AxisEvaluation.profile I ε (pressureCoefficient I hε a Φ) p =
      ∫ y in (0 : ℝ)..p.1,
        (inputValue I ε a p.2) ^ 2 * (AxisEvaluation.profile I ε Φ (y, p.2)) ^ 2 := by
  rw [pressureCoefficient, AxisEvaluationAlgebra.primitive_integral I hε _ hp.1 hp.2]
  apply intervalIntegral.integral_congr
  intro y hy
  have hY : |y| < 20 := abs_lt.mpr (AxisEvaluationAlgebra.radial_segment_mem hp.1 hy)
  have hη : p.2 ∈ I.interval := ⟨hp.2.1.le, hp.2.2.le⟩
  simp only [pressureSource, AxisEvaluationAlgebra.profile_product I hε _ _ hY hη,
    profile_inputValue I ε a ha (p := (y, p.2)) hη]
  ring

/-- The integrated coefficient equations give the scaled equations
for smooth functions on the open real strip. -/
theorem integrated_solution (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) (d : AxisContraction.AxisData (AxisSpace I ε))
    (hd : CompatibleData I ε χ d) (t s : ℝ) (hst : 2 * s = t)
    (a : AxisSpace I ε) (ha : RadiallyConstant I ε a)
    (x : AxisSpace I ε × AxisSpace I ε)
    (hφ : x.1 + AxisResolvent.naturalOperator I hε χ x.1 =
      d.one + s • (AxisContraction.naturalRemainder
        (AxisContraction.coefficientOperators I hε) d (ContinuousLinearMap.id ℝ _) t a x).1)
    (hu : x.2 = -(1 / 2 : ℝ) • AxisOperators.regularInverse I hε 1 (by norm_num)
        (AxisOperators.product I hε d.inverseL d.zStar) +
      s • (AxisContraction.naturalRemainder
        (AxisContraction.coefficientOperators I hε) d (ContinuousLinearMap.id ℝ _) t a x).2) :
    IsScaledSolution I (parameters I ε χ d) t (inputValue I ε a)
      (AxisEvaluation.profile I ε x.1) (AxisEvaluation.profile I ε x.2)
      (AxisEvaluation.profile I ε (AxisOperators.average I hε x.2))
      (AxisEvaluation.profile I ε (pressureCoefficient I hε a x.1)) := by
  refine {
    phi_smooth := AxisEvaluation.profile_smooth I hε x.1
    u_smooth := AxisEvaluation.profile_smooth I hε x.2
    average_smooth := AxisEvaluation.profile_smooth I hε _
    pressure_smooth := AxisEvaluation.profile_smooth I hε _
    phi_axis := ?_
    u_axis := ?_
    average_axis := ?_
    pressure_axis := ?_
    average_equation := ?_
    pressure_equation := fun p hp ↦ pressure_equation I hε a x.1 ha hp
    average_integral := ?_
    pressure_integral := fun p hp ↦ pressure_integral I hε a x.1 ha hp
    angular_equation := ?_
    axial_equation := ?_ }
  · intro η hη
    have hηc : η ∈ I.interval := ⟨hη.1.le, hη.2.le⟩
    have h0 : |(0 : ℝ)| < 20 := by norm_num
    have he := congrArg (fun A ↦ AxisEvaluation.profile I ε A (0, η)) hφ
    simp only [profile_add I hε _ _ (p := (0, η)) h0,
      naturalOperator_axis_zero I hε χ x.1 hηc,
      profile_smul, (remainder_axis_zero I hε d t a x hηc).1,
      profile_inputValue I ε d.one hd.one_radial (p := (0, η)) hηc,
      hd.one_value η hηc] at he
    simpa only [add_zero, mul_zero] using he
  · intro η hη
    have hηc : η ∈ I.interval := ⟨hη.1.le, hη.2.le⟩
    have h0 : |(0 : ℝ)| < 20 := by norm_num
    have he := congrArg (fun A ↦ AxisEvaluation.profile I ε A (0, η)) hu
    simp only [profile_add I hε _ _ (p := (0, η)) h0, profile_smul,
      AxisEvaluationAlgebra.regularInverse_axis_zero I hε 1 (by norm_num) _ hηc,
      (remainder_axis_zero I hε d t a x hηc).2] at he
    simpa only [mul_zero, add_zero] using he
  · intro η hη
    exact AxisEvaluationAlgebra.average_axis I hε x.2 ⟨hη.1.le, hη.2.le⟩
  · intro η hη
    exact AxisEvaluationAlgebra.primitive_axis_zero I hε _ ⟨hη.1.le, hη.2.le⟩
  · intro p hp
    rw [partialY_profile I hε _ hp]
    exact AxisEvaluationAlgebra.average_equation I hε x.2 (abs_lt.mpr hp.1)
      ⟨hp.2.1.le, hp.2.2.le⟩
  · intro p hp
    exact AxisEvaluationAlgebra.average_integral I hε x.2 hp.1 hp.2
  · intro p hp
    have hY : |p.1| < 20 := abs_lt.mpr hp.1
    have he := congrArg (fun A ↦ radialEvaluation I ε 2 A p) hφ
    simp only [radialEvaluation_add I hε 2 _ _ hY,
      radialEvaluation_naturalOperator I hε χ x.1 hd.chi_radial hp,
      radialEvaluation_constant I hε 2 d.one hd.one_radial hp,
      radialEvaluation_smul, angular_remainder_evaluation I hε χ d hd t a x hp,
      radialEvaluation_eq I hε 2 x.1 hp] at he
    change 2 * radialDifferential 2 (AxisEvaluation.profile I ε x.1) p =
      -inputValue I ε χ p.2 * AxisEvaluation.profile I ε x.1 p + _
    calc
      _ = -inputValue I ε χ p.2 * AxisEvaluation.profile I ε x.1 p +
          (2 * s) * angularRemainder (parameters I ε χ d) t
            (AxisEvaluation.profile I ε x.1) (AxisEvaluation.profile I ε x.2)
            (AxisEvaluation.profile I ε (AxisOperators.average I hε x.2)) p := by linarith
      _ = _ := by rw [hst]
  · intro p hp
    have hY : |p.1| < 20 := abs_lt.mpr hp.1
    have hη : p.2 ∈ I.interval := ⟨hp.2.1.le, hp.2.2.le⟩
    have he := congrArg (fun A ↦ radialEvaluation I ε 1 A p) hu
    simp only [radialEvaluation_add I hε 1 _ _ hY,
      radialEvaluation_smul,
      radialEvaluation_regularInverse I hε 1 (by norm_num) _ hp,
      axial_remainder_evaluation I hε χ d hd t a x hp,
      AxisEvaluationAlgebra.profile_product I hε d.inverseL d.zStar hY hη,
      profile_inputValue I ε d.inverseL hd.inverseL_radial hη,
      profile_inputValue I ε d.zStar hd.zStar_radial hη,
      radialEvaluation_eq I hε 1 x.2 hp] at he
    change 2 * radialDifferential 1 (AxisEvaluation.profile I ε x.2) p =
      -inputValue I ε d.inverseL p.2 * inputValue I ε d.zStar p.2 + _
    calc
      _ = -inputValue I ε d.inverseL p.2 * inputValue I ε d.zStar p.2 +
          (2 * s) * axialRemainder (parameters I ε χ d) t
            (AxisEvaluation.profile I ε x.2)
            (AxisEvaluation.profile I ε (AxisOperators.average I hε x.2))
            (AxisEvaluation.profile I ε (pressureCoefficient I hε a x.1)) p := by linarith
      _ = _ := by rw [hst]

/-- The leading pair defined using the proved angular resolvent. -/
@[expose] def referenceCoefficients (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) (d : AxisContraction.AxisData (AxisSpace I ε)) :
    AxisSpace I ε × AxisSpace I ε :=
  AxisContraction.referencePair (AxisContraction.coefficientOperators I hε) d
    (AxisResolvent.naturalResolvent I hε χ)

/-- A fixed finite constant computed from the input norms and the
bounded operators. It is independent of `Λ` and of the amplitude in its norm ball. -/
@[expose] def errorConstant (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) (d : AxisContraction.AxisData (AxisSpace I ε))
    (M : ℝ) (hM : 0 ≤ M) : ℝ :=
  AxisContraction.remainderBound (AxisContraction.coefficientOperators I hε) d
    (AxisResolvent.naturalResolvent I hε χ)
    (‖referenceCoefficients I hε χ d‖ + 1) M (by positivity) hM

/-- The error constant is nonnegative. -/
theorem errorConstant_nonneg (I : Window) {ε : ℝ} (hε : 0 < ε)
    (χ : AxisSpace I ε) (d : AxisContraction.AxisData (AxisSpace I ε))
    (M : ℝ) (hM : 0 ≤ M) : 0 ≤ errorConstant I hε χ d M hM :=
  AxisContraction.remainderBound_nonneg _ _ _ _ _ _ _

/-- Simultaneous estimates for every ordinary mixed derivative, uniform on
each smaller radial interval and on the whole open parameter interval. -/
@[expose] def UniformMixedError (I : Window) (ε K : ℝ)
    (Φ u Φ₀ u₀ : ℝ × ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → R < 20 → ∀ k m : ℕ, ∀ p : ℝ × ℝ,
    |p.1| ≤ R → p.2 ∈ Ioo I.left I.right →
      |mixedDerivative k m Φ p - mixedDerivative k m Φ₀ p| ≤
          AxisEvaluation.jetBound ε R k m * K ∧
        |mixedDerivative k m u p - mixedDerivative k m u₀ p| ≤
          AxisEvaluation.jetBound ε R k m * K

/-- A norm bound on the coefficient pair gives the uniform mixed error bound on the evaluated
profiles. -/
theorem uniformMixedError_of_norm (I : Window) {ε : ℝ} (hε : 0 < ε)
    (x x₀ : AxisSpace I ε × AxisSpace I ε) (K : ℝ) (hK : ‖x - x₀‖ ≤ K) :
    UniformMixedError I ε K
      (AxisEvaluation.profile I ε x.1) (AxisEvaluation.profile I ε x.2)
      (AxisEvaluation.profile I ε x₀.1) (AxisEvaluation.profile I ε x₀.2) := by
  intro R hR hR20 k m p hY hη
  constructor
  · simpa only [mixedDerivative, Real.norm_eq_abs] using
      AxisContraction.evaluated_mixed_error I hε hR hR20 x.1 x₀.1 K
        ((norm_fst_le (x - x₀)).trans hK) k m hY hη
  · simpa only [mixedDerivative, Real.norm_eq_abs] using
      AxisContraction.evaluated_mixed_error I hε hR hR20 x.2 x₀.2 K
        ((norm_snd_le (x - x₀)).trans hK) k m hY hη

end NavierStokes.NaturalAxisBridge

end
