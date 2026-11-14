/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.Harmonics.Fields.Calculus
import NavierStokes.Torus.Coordinates.Angular
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Finite integer-harmonic fields

A wave with a fixed label is a finite sum `∑ₘ aₘ(x) e^{ikm Φ(x)}` over harmonics `m`, as in the
collection of label and harmonic pairs before Proposition 6.6. The coefficients form the group
algebra of `ℤ` over functions of the slow variable, so evaluation is a ring homomorphism and
products of fields are convolutions of coefficients. Angular means are normalized integrals over
one period `2π`. Because the angular frequency `kp` is a nonzero integer, the angular mean of a
field keeps only its zeroth harmonic, and the mean of a product pairs harmonics `m` and `-m`
(Step 2 in the proof of Proposition 6.6). Differentiation along a slow vector field and in the angle
acts harmonic by harmonic and preserves the support and the band limit.

## Main definitions

* `Coefficients`, `evaluate`, `field`: harmonic coefficients and the fields they define.
* `angularMean`: the normalized mean over one period.
* `ConjugateSymmetric`, `BandLimited`: real coefficients and band limits.
* `differentiate`, `angularDifferentiate`: slow and angular differentiation of coefficients.

## Main results

* `field_mul`: fields multiply by convolving their coefficients.
* `angularMean_field`, `angularMean_product`: angular means keep the zeroth harmonic and pair
  harmonics `j` and `-j`.
* `field_real`: conjugate symmetric coefficients give a real field.
* `along_field_slow`, `field_hasDerivAt_angle`: derivatives of fields act on the coefficients.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.4: the label–harmonic sums before Proposition 6.6, and the angular averages in Step 2 of
  its proof.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped BigOperators Topology ContDiff ComplexConjugate Pointwise

namespace NavierStokes.HarmonicFields

/-- Finitely supported harmonic coefficients: the group algebra of `ℤ` over functions `α → ℂ`. -/
abbrev Coefficients (α : Type*) := AddMonoidAlgebra (α → ℂ) ℤ

/-- Coefficient access for the wrapped group algebra. -/
instance {α : Type*} : CoeFun (Coefficients α) (fun _ ↦ ℤ → α → ℂ) :=
  ⟨fun c ↦ c.coeff⟩

/-- The finite set of harmonics carrying a nonzero coefficient. -/
abbrev Coefficients.support {α : Type*} (c : Coefficients α) : Finset ℤ := c.coeff.support

/-- Summation over the nonzero coefficients. -/
abbrev Coefficients.sum {α M : Type*} [AddCommMonoid M] (c : Coefficients α)
    (f : ℤ → (α → ℂ) → M) : M := c.coeff.sum f

/-- The character `e^{ijφ}`. -/
noncomputable def character (j : ℤ) (φ : ℝ) : ℂ :=
  Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I)

/-- The zeroth character is one. -/
@[simp] theorem character_zero (φ : ℝ) : character 0 φ = 1 := by
  simp [character]

/-- Characters multiply by adding phases. -/
private theorem character_phase_add (j : ℤ) (φ ψ : ℝ) :
    character j (φ + ψ) = character j φ * character j ψ := by
  simp only [character, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

/-- An integer multiple of the angle moves into the frequency. -/
private theorem character_int_mul (j kp : ℤ) (θ : ℝ) :
    character j ((kp : ℝ) * θ) = character (j * kp) θ := by
  unfold character
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_mul]
  ring

/-- Characters are continuous. -/
private theorem character_continuous (j : ℤ) : Continuous (character j) :=
  ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp

/-- The characters at a fixed phase as a monoid homomorphism from `ℤ`. -/
noncomputable def characterHom (φ : ℝ) : Multiplicative ℤ →* ℂ where
  toFun j := character (Multiplicative.toAdd j) φ
  map_one' := character_zero φ
  map_mul' i j := by simp only [character, toAdd_mul, Int.cast_add, add_mul, Complex.exp_add]

/-- Evaluation at a point and phase as a ring homomorphism. -/
noncomputable def evaluateHom {α : Type*} (x : α) (φ : ℝ) : Coefficients α →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Pi.evalRingHom (fun _ : α ↦ ℂ) x) (characterHom φ)
    (fun _ _ ↦ Commute.all _ _)

/-- The exponential sum `∑ⱼ cⱼ(x) e^{ijφ}`. -/
noncomputable def evaluate {α : Type*} (c : Coefficients α) (x : α) (φ : ℝ) : ℂ :=
  c.sum (fun j a ↦ a x * character j φ)

/-- Evaluation agrees with the ring homomorphism. -/
theorem evaluate_eq_hom {α : Type*} (c : Coefficients α) (x : α) (φ : ℝ) :
    evaluate c x φ = evaluateHom x φ c := rfl

/-- The zero coefficients evaluate to zero. -/
@[simp] theorem evaluate_zero {α : Type*} (x : α) (φ : ℝ) :
    evaluate (0 : Coefficients α) x φ = 0 := (evaluateHom x φ).map_zero

/-- Evaluation is additive. -/
theorem evaluate_add {α : Type*} (c d : Coefficients α) (x : α) (φ : ℝ) :
    evaluate (c + d) x φ = evaluate c x φ + evaluate d x φ := (evaluateHom x φ).map_add c d

/-- Evaluation of a single harmonic. -/
theorem evaluate_single {α : Type*} (j : ℤ) (a : α → ℂ) (x : α) (φ : ℝ) :
    evaluate (AddMonoidAlgebra.single j a : Coefficients α) x φ = a x * character j φ := by
  simp [evaluate, Coefficients.sum]

/-- Evaluation as a sum over any finite set containing the support. -/
theorem evaluate_over {α : Type*} (c : Coefficients α) (s : Finset ℤ)
    (hs : c.support ⊆ s) (x : α) (φ : ℝ) :
    evaluate c x φ = ∑ j ∈ s, c j x * character j φ := by
  apply Finset.sum_subset hs
  intro j _ hnot
  rw [Finsupp.notMem_support_iff.mp hnot]
  simp

/-- The field `∑ⱼ cⱼ(x) e^{ij(kΦ(x) + kp θ)}` at `p = (x, θ)`. The coefficients depend only on
the slow and auxiliary variable `x`, and harmonic `j` has angular frequency `j kp`. -/
noncomputable def field {α : Type*} (c : Coefficients α) (k : ℝ) (Φ : α → ℝ)
    (kp : ℤ) (p : α × ℝ) : ℂ := evaluate c p.1 (k * Φ p.1 + (kp : ℝ) * p.2)

/-- A field as an explicit sum of phase and angular characters. -/
theorem field_expansion {α : Type*} (c : Coefficients α) (k : ℝ) (Φ : α → ℝ)
    (kp : ℤ) (x : α) (θ : ℝ) :
    field c k Φ kp (x, θ) =
      ∑ j ∈ c.support, c j x * character j (k * Φ x) * character (j * kp) θ := by
  simp only [field, evaluate, Finsupp.sum, character_phase_add, character_int_mul, mul_assoc]

/-- Fields multiply by convolving their coefficients. -/
theorem field_mul {α : Type*} (c d : Coefficients α) (k : ℝ) (Φ : α → ℝ)
    (kp : ℤ) (p : α × ℝ) :
    field (c * d) k Φ kp p = field c k Φ kp p * field d k Φ kp p :=
  (evaluateHom p.1 _).map_mul c d

/-- A field is continuous in the angle. -/
theorem field_angular_continuous {α : Type*} (c : Coefficients α) (k : ℝ)
    (Φ : α → ℝ) (kp : ℤ) (x : α) : Continuous (fun θ ↦ field c k Φ kp (x, θ)) := by
  simp only [field_expansion]
  exact continuous_finsetSum _ (fun j _ ↦ continuous_const.fun_mul (character_continuous _))

export MeanResidual (period period_pos period_ne_zero)

/-- The normalized angular integral `(2π)⁻¹ ∫₀^{2π} f`. -/
noncomputable def angularMean (f : ℝ → ℂ) : ℂ :=
  (period : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..period, f θ

/-- Characters equal one at the period. -/
private theorem character_period (j : ℤ) : character j period = 1 := by
  have he : (j : ℂ) * (period : ℂ) * Complex.I =
      (j : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [period, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [character, he, Complex.exp_int_mul_two_pi_mul_I]

/-- A field is `2π` periodic in the angle. -/
theorem field_angular_periodic {α : Type*} (c : Coefficients α) (k : ℝ)
    (Φ : α → ℝ) (kp : ℤ) (x : α) :
    Function.Periodic (fun θ ↦ field c k Φ kp (x, θ)) period := by
  intro θ
  simp only [field_expansion, character_phase_add, character_period, mul_one]

/-- The angular mean of a finite sum of continuous functions is the sum of the means. -/
private theorem angularMean_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    angularMean (fun θ ↦ ∑ i ∈ s, f i θ) = ∑ i ∈ s, angularMean (f i) := by
  simp only [angularMean]
  rw [intervalIntegral.integral_finsetSum (fun i hi ↦ (hf i hi).intervalIntegrable _ _),
    Finset.mul_sum]

/-- For a nonzero integer angular frequency the angular mean keeps
exactly the zero harmonic, regardless of the slow phase or carrier band. -/
theorem angularMean_field {α : Type*} (c : Coefficients α) (k : ℝ) (Φ : α → ℝ)
    {kp : ℤ} (hkp : kp ≠ 0) (x : α) :
    angularMean (fun θ ↦ field c k Φ kp (x, θ)) = c 0 x := by
  simp only [field_expansion]
  rw [angularMean_sum c.support _ (fun j _ ↦ continuous_const.fun_mul (character_continuous _))]
  have hconst (A : ℂ) (j : ℤ) :
      angularMean (fun θ ↦ A * character j θ) = if j = 0 then A else 0 := by
    have hint : (∫ θ in (0 : ℝ)..period, character j θ) = if j = 0 then (period : ℂ) else 0 := by
      by_cases hj : j = 0
      · simp [hj, period]
      rw [ite_eq_right hj]
      have hc : (j : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hj) Complex.I_ne_zero
      have he : character j = fun θ : ℝ ↦ Complex.exp (((j : ℂ) * Complex.I) * θ) := by
        funext θ
        simp only [character, mul_right_comm]
      rw [he, integral_exp_mul_complex hc]
      have hb : Complex.exp (((j : ℂ) * Complex.I) * (period : ℂ)) = 1 := by
        simpa only [he] using character_period j
      simp [hb]
    rw [angularMean, intervalIntegral.integral_const_mul, hint]
    by_cases hj : j = 0
    · rw [ite_eq_left hj, ite_eq_left hj]
      have hp : (period : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr period_ne_zero
      field_simp
    · simp [hj]
  simp only [hconst, mul_eq_zero, hkp, or_false]
  by_cases h0 : 0 ∈ c.support
  · simp [h0]
  · have hc : c 0 = 0 := Finsupp.notMem_support_iff.mp h0
    simp [h0, hc]

/-- The coefficients of a product are the convolution `∑ⱼ cⱼ d_{m-j}`. -/
theorem convolution_apply {α : Type*} (c d : Coefficients α) (m : ℤ) (x : α) :
    (c * d) m x = ∑ j ∈ c.support, c j x * d (m - j) x := by
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum, Finset.sum_apply, ite_apply, Pi.mul_apply, Pi.zero_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [show ∀ l : ℤ, j + l = m ↔ l = m - j by intro l; omega]
  rw [Finset.sum_ite_eq']
  by_cases hm : m - j ∈ d.support
  · simp [hm]
  · have hd : d (m - j) = 0 := Finsupp.notMem_support_iff.mp hm
    simp [hm, hd]

/-- For `kp ≠ 0` the angular mean of a product pairs harmonics `j` and `-j`, as in Step 2 of
Proposition 6.6. -/
theorem angularMean_product {α : Type*} (c d : Coefficients α) (k : ℝ) (Φ : α → ℝ)
    {kp : ℤ} (hkp : kp ≠ 0) (x : α) :
    angularMean (fun θ ↦ field c k Φ kp (x, θ) * field d k Φ kp (x, θ)) =
      ∑ j ∈ c.support, c j x * d (-j) x := by
  simp_rw [← field_mul]
  rw [angularMean_field (c * d) k Φ hkp x, convolution_apply]
  simp only [zero_sub]

/-- The coefficients `j ↦ conj c_{-j}` of the complex conjugate field. -/
noncomputable def conjugateReverse {α : Type*} (c : Coefficients α) : Coefficients α :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.equivMapDomain (Equiv.neg ℤ)
    (Finsupp.mapRange (fun a : α → ℂ ↦ fun x ↦ conj (a x)) (by ext x; simp) c.coeff)

/-- Coefficients of the conjugate reverse. -/
@[simp] theorem conjugateReverse_apply {α : Type*} (c : Coefficients α) (j : ℤ) (x : α) :
    conjugateReverse c j x = conj (c (-j) x) := rfl

/-- The conjugate reverse evaluates to the complex conjugate. -/
theorem evaluate_conjugateReverse {α : Type*} (c : Coefficients α) (x : α) (φ : ℝ) :
    evaluate (conjugateReverse c) x φ = conj (evaluate c x φ) := by
  unfold evaluate conjugateReverse Coefficients.sum
  rw [Finsupp.sum_equivMapDomain, Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
  have hneg (j : ℤ) : character (-j) φ = conj (character j φ) := by
    rw [character, character, ← Complex.exp_conj]
    congr 1
    simp only [Int.cast_neg, map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I]
    ring
  simp only [Equiv.neg_apply, Finsupp.sum, map_sum, map_mul, hneg]

/-- The coefficients satisfy `c_{-j} = conj cⱼ`, so the field is real. -/
def ConjugateSymmetric {α : Type*} (c : Coefficients α) : Prop :=
  ∀ j x, c (-j) x = conj (c j x)

/-- A field with conjugate symmetric coefficients is real, since the coefficients equal their
conjugate reverse. -/
theorem field_real {α : Type*} {c : Coefficients α} (hc : ConjugateSymmetric c)
    (k : ℝ) (Φ : α → ℝ) (kp : ℤ) (p : α × ℝ) :
    ((field c k Φ kp p).re : ℂ) = field c k Φ kp p := by
  have he : conjugateReverse c = c := by
    ext j x
    simp [hc j x]
  exact Complex.conj_eq_iff_re.mp (by rw [field, ← evaluate_conjugateReverse, he])

/-- Every harmonic in the support satisfies `|j| ≤ N`. -/
def BandLimited {α : Type*} (c : Coefficients α) (N : ℕ) : Prop :=
  ∀ j ∈ c.support, j.natAbs ≤ N

/-- A band limit may be enlarged. -/
theorem BandLimited.mono {α : Type*} {c : Coefficients α} {M N : ℕ}
    (hc : BandLimited c M) (hMN : M ≤ N) : BandLimited c N :=
  fun j hj ↦ (hc j hj).trans hMN

/-- Sums keep a common band limit. -/
theorem BandLimited.add {α : Type*} {c d : Coefficients α} {N : ℕ}
    (hc : BandLimited c N) (hd : BandLimited d N) : BandLimited (c + d) N := by
  intro j hj
  rcases Finset.mem_union.mp (Finsupp.support_add hj) with hj | hj
  · exact hc j hj
  · exact hd j hj

/-- Band limits add under products. -/
theorem BandLimited.mul {α : Type*} {c d : Coefficients α} {M N : ℕ}
    (hc : BandLimited c M) (hd : BandLimited d N) : BandLimited (c * d) (M + N) := by
  have hs : (c * d).support ⊆ c.support + d.support :=
    AddMonoidAlgebra.support_coeff_mul_subset c d
  intro j hj
  obtain ⟨i, hi, l, hl, rfl⟩ := Finset.mem_add.mp (hs hj)
  exact (Int.natAbs_add_le i l).trans (Nat.add_le_add (hc i hi) (hd l hl))

/-- The coefficients of a field with only the zeroth harmonic. -/
noncomputable def constantCoefficient {α : Type*} (a : α → ℂ) : Coefficients α :=
  AddMonoidAlgebra.single 0 a

/-- A constant coefficient has band limit zero. -/
theorem band_constantCoefficient {α : Type*} (a : α → ℂ) :
    BandLimited (constantCoefficient a) 0 := by
  intro j hj
  simp [Finset.mem_singleton.mp (Finsupp.support_single_subset hj)]

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The phase character agrees with the carrier of the harmonic calculus. -/
theorem character_eq_carrier (j : ℤ) (k : ℝ) (Φ : E → ℝ) (x : E) :
    character j (k * Φ x) = HarmonicCalculus.carrier (k * (j : ℝ)) Φ x := by
  apply congrArg Complex.exp
  simp only [HarmonicCalculus.phaseFactor, Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

/-- The coefficient of `V · ∇(a e^{ijkΦ})` with the phase factored out. -/
noncomputable def derivativeCoefficient (V : E → E) (k : ℝ) (Φ : E → ℝ)
    (j : ℤ) (a : E → ℂ) (x : E) : ℂ :=
  HarmonicCalculus.along V a x + HarmonicCalculus.phaseFactor (k * (j : ℝ)) *
    Complex.ofReal (HarmonicCalculus.along V Φ x) * a x

/-- The derivative coefficient of zero is zero. -/
theorem derivativeCoefficient_zero (V : E → E) (k : ℝ) (Φ : E → ℝ) (j : ℤ) :
    derivativeCoefficient V k Φ j (0 : E → ℂ) = 0 := by
  funext x
  simp [derivativeCoefficient, HarmonicCalculus.along]

/-- Differentiation along `V` acting harmonic by harmonic. -/
noncomputable def differentiate (V : E → E) (k : ℝ) (Φ : E → ℝ)
    (c : Coefficients E) : Coefficients E :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset c.support
    (fun j ↦ derivativeCoefficient V k Φ j (c j)) fun j hj ↦ by
      contrapose! hj
      change derivativeCoefficient V k Φ j (c j) = 0
      rw [Finsupp.notMem_support_iff.mp hj, derivativeCoefficient_zero]

/-- Coefficients of the derivative. -/
@[simp] theorem differentiate_apply (V : E → E) (k : ℝ) (Φ : E → ℝ)
    (c : Coefficients E) (j : ℤ) :
    differentiate V k Φ c j = derivativeCoefficient V k Φ j (c j) := rfl

/-- Differentiation does not enlarge the support. -/
private theorem support_differentiate (V : E → E) (k : ℝ) (Φ : E → ℝ) (c : Coefficients E) :
    (differentiate V k Φ c).support ⊆ c.support := by
  unfold Coefficients.support differentiate
  simp only []
  exact Finsupp.support_onFinset_subset

/-- Differentiation keeps the band limit. -/
theorem BandLimited.differentiate (V : E → E) (k : ℝ) (Φ : E → ℝ)
    {c : Coefficients E} {N : ℕ} (hc : BandLimited c N) :
    BandLimited (differentiate V k Φ c) N :=
  fun j hj ↦ hc j (support_differentiate V k Φ c hj)

/-- The derivative of a field along `V` in the slow variable is the field of the differentiated
coefficients. -/
theorem along_field_slow (V : E → E) (k : ℝ) (Φ : E → ℝ) (kp : ℤ)
    (c : Coefficients E) (θ : ℝ) {x : E}
    (hΦ : DifferentiableAt ℝ Φ x) (hc : ∀ j ∈ c.support, DifferentiableAt ℝ (c j) x) :
    HarmonicCalculus.along V (fun y ↦ field c k Φ kp (y, θ)) x =
      field (differentiate V k Φ c) k Φ kp (x, θ) := by
  have heq : (fun y ↦ field c k Φ kp (y, θ)) = fun y ↦ ∑ j ∈ c.support,
      (c j y * HarmonicCalculus.carrier (k * (j : ℝ)) Φ y) * character (j * kp) θ := by
    funext y
    simp only [field_expansion, character_eq_carrier]
  rw [heq]
  change fderiv ℝ (fun y ↦ ∑ j ∈ c.support,
    (c j y * HarmonicCalculus.carrier (k * (j : ℝ)) Φ y) * character (j * kp) θ) x (V x) = _
  rw [fderiv_fun_sum (fun j hj ↦ ((hc j hj).fun_mul
    (HarmonicCalculus.differentiableAt_carrier (k * (j : ℝ)) hΦ)).mul_const _)]
  simp only [_root_.sum_apply]
  rw [field, evaluate_over _ c.support (support_differentiate V k Φ c)]
  simp only [differentiate_apply, character_phase_add, character_int_mul, character_eq_carrier]
  apply Finset.sum_congr rfl
  intro j hj
  have hm : DifferentiableAt ℝ (HarmonicCalculus.mode (k * (j : ℝ)) Φ (c j)) x :=
    (hc j hj).fun_mul (HarmonicCalculus.differentiableAt_carrier (k * (j : ℝ)) hΦ)
  change HarmonicCalculus.along V
    (fun y ↦ HarmonicCalculus.mode (k * (j : ℝ)) Φ (c j) y * character (j * kp) θ) x = _
  rw [HarmonicCalculus.along_mul V hm (differentiableAt_const _),
    HarmonicCalculus.along_mode V (k * (j : ℝ)) hΦ (hc j hj)]
  simp only [HarmonicCalculus.along, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply,
    mul_zero, add_zero, derivativeCoefficient]
  ring

/-- Smooth data give smooth derivative coefficients. -/
theorem derivativeCoefficient_contDiffOn {U : Set E} (hU : IsOpen U)
    {V : E → E} {Φ : E → ℝ} {a : E → ℂ}
    (hV : ContDiffOn ℝ ∞ V U) (hΦ : ContDiffOn ℝ ∞ Φ U) (ha : ContDiffOn ℝ ∞ a U)
    (k : ℝ) (j : ℤ) : ContDiffOn ℝ ∞ (derivativeCoefficient V k Φ j a) U :=
  (HarmonicCalculus.contDiffOn_along hU hV ha).add
    ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (HarmonicCalculus.contDiffOn_along hU hV hΦ))).mul ha)

end Derivatives

/-- Angular differentiation, multiplying the `j`th coefficient by `i j kp`. -/
noncomputable def angularDifferentiate {α : Type*} (kp : ℤ) (c : Coefficients α) :
    Coefficients α :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset c.support
    (fun j x ↦ (((j * kp : ℤ) : ℂ) * Complex.I) * c j x) fun j hj ↦ by
      contrapose! hj
      funext x
      simp [Finsupp.notMem_support_iff.mp hj]

/-- Coefficients of the angular derivative. -/
@[simp] theorem angularDifferentiate_apply {α : Type*} (kp : ℤ) (c : Coefficients α)
    (j : ℤ) (x : α) :
    angularDifferentiate kp c j x = (((j * kp : ℤ) : ℂ) * Complex.I) * c j x := rfl

/-- Angular differentiation does not enlarge the support. -/
private theorem support_angularDifferentiate {α : Type*} (kp : ℤ) (c : Coefficients α) :
    (angularDifferentiate kp c).support ⊆ c.support := by
  unfold Coefficients.support angularDifferentiate
  simp only []
  exact Finsupp.support_onFinset_subset

/-- Angular differentiation keeps the band limit. -/
theorem BandLimited.angularDifferentiate {α : Type*} (kp : ℤ) {c : Coefficients α}
    {N : ℕ} (hc : BandLimited c N) : BandLimited (angularDifferentiate kp c) N :=
  fun j hj ↦ hc j (support_angularDifferentiate kp c hj)

/-- The angular derivative acts diagonally on the same harmonic
values, with multiplier `i*j*kp`. -/
theorem field_hasDerivAt_angle {α : Type*} (c : Coefficients α) (k : ℝ)
    (Φ : α → ℝ) (kp : ℤ) (x : α) (θ : ℝ) :
    HasDerivAt (fun a ↦ field c k Φ kp (x, a))
      (field (angularDifferentiate kp c) k Φ kp (x, θ)) θ := by
  have hchar (j : ℤ) : HasDerivAt (character j) (((j : ℂ) * Complex.I) * character j θ) θ := by
    have hd := (((hasDerivAt_id (θ : ℂ)).const_mul ((j : ℂ) * Complex.I)).comp_ofReal).cexp
    simp only [id_eq, mul_one] at hd
    convert hd using 1
    · funext x
      simp only [character, mul_right_comm]
    · rw [mul_comm]
      simp only [character, mul_right_comm]
  have hd := HasDerivAt.fun_sum (u := c.support) (fun j _ ↦
    (hchar (j * kp)).const_mul (c j x * character j (k * Φ x)))
  convert! hd using 1
  · funext a
    exact field_expansion c k Φ kp x a
  · rw [field, evaluate_over _ c.support (support_angularDifferentiate kp c)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [angularDifferentiate_apply, character_phase_add, character_int_mul]
    ring

end NavierStokes.HarmonicFields
