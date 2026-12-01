/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.CompactifiedField
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2MeshNodes
import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Parity

/-!
# Parities of the gradient tables and operator norms from quadratic forms

The gradient tables `G_{ik}` of a decaying field (the frame matrix of its derivative) have the
angular parities `ε_{ik} = σᵢ σₖ` about `0` and `τᵢ τₖ` about `π/2`, with `σ = (1, -1, -1)` and
`τ = (1, -1, 1)` (`gradientTrig_parityAtθ_zero`, `gradientTrig_parityAtθ_pi_div_two`), so the
angular reflections act on them by these signs (`gradientTrig_reflections`). The operator norm of a
linear map of `ℝ³` is at most the square root of a bound of the quadratic forms of its matrix in a
spherical frame (`norm_le_sqrt_of_quadForm_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open SpectralProfile.CompactifiedTrig Finset
open scoped RealInnerProductSpace BigOperators

/-- The operator norm of a linear map of `ℝ³` from a bound of the quadratic forms of its matrix in
a spherical frame. -/
theorem norm_le_sqrt_of_quadForm_le (T : ℝ^3 →L[ℝ] ℝ^3) (θ φ : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ c : Fin 3 → ℝ, ∑ i, (∑ k, c k * ⟪frame θ φ i, T (frame θ φ k)⟫) ^ 2 ≤
      K * ∑ k, c k ^ 2) :
    ‖T‖ ≤ √K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  set c : Fin 3 → ℝ := fun k ↦ ⟪frame θ φ k, v⟫
  have hv : v = ∑ k, c k • frame θ φ k := by
    conv_lhs => rw [← frameVector_inner_frame θ φ v]
    rw [frameVector, Fintype.linearCombination_apply]
  have hTv (i : Fin 3) : ⟪frame θ φ i, T v⟫ = ∑ k, c k * ⟪frame θ φ i, T (frame θ φ k)⟫ := by
    rw [hv, _root_.map_sum, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [_root_.map_smul, inner_smul_right]
  have hnv : ‖v‖ ^ 2 = ∑ k, c k ^ 2 := by
    rw [← norm_sq_frameVector θ φ c, frameVector_inner_frame]
  have hnT : ‖T v‖ ^ 2 = ∑ i, (∑ k, c k * ⟪frame θ φ i, T (frame θ φ k)⟫) ^ 2 := by
    have h' := norm_sq_frameVector θ φ (fun i ↦ ⟪frame θ φ i, T v⟫)
    rw [frameVector_inner_frame] at h'
    rw [h']
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hTv]
  have hsq : ‖T v‖ ^ 2 ≤ (√K * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK, hnT, hnv]
    exact h c
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

variable {M L : ℕ}

namespace DecayingCoefficients

variable (B : DecayingCoefficients M L)

/-! ### Parities of the gradient tables -/

private theorem gradient_supports :
    (∀ j k l, B.radialTrig.coeff 0 j k l = 0) ∧ (∀ j k l, B.polarTrig.coeff 0 j k l = 0) ∧
    (∀ j k l, B.swirlTrig.coeff 0 j k l = 0) ∧
    (∀ i k l, (divSinβ B.polarTrig).coeff i 0 k l = 0) ∧
    (∀ i k l, (divSinβ B.swirlTrig).coeff i 0 k l = 0) :=
  ⟨B.radialTrig_coeff_cos_β, B.polarTrig_coeff_cos_β, B.swirlTrig_coeff_cos_β,
    coeff_divSinβ_of_coeff_one fun k l ↦ B.polarTrig_coeff_cos_θ 1 k l,
    coeff_divSinβ_of_coeff_one fun k l ↦ B.swirlTrig_coeff_cos_θ 1 k l⟩

/-- The angular parities of the gradient tables about `0`: `ε_{ik} = σᵢ σₖ`, `σ = (1, -1, -1)`. -/
theorem gradientTrig_parityAtθ_zero :
    (B.gradientTrig 0 0).ParityAtθ 0 true ∧ (B.gradientTrig 0 1).ParityAtθ 0 false ∧
    (B.gradientTrig 0 2).ParityAtθ 0 false ∧ (B.gradientTrig 1 0).ParityAtθ 0 false ∧
    (B.gradientTrig 1 1).ParityAtθ 0 true ∧ (B.gradientTrig 1 2).ParityAtθ 0 true ∧
    (B.gradientTrig 2 0).ParityAtθ 0 false ∧ (B.gradientTrig 2 1).ParityAtθ 0 true ∧
    (B.gradientTrig 2 2).ParityAtθ 0 true := by
  obtain ⟨s0, s1, s2, u1, u2⟩ := gradient_supports B
  have h0 := parityAtθ_true_iff.mpr B.radialTrig_isEvenAtθ_zero
  have h1 := parityAtθ_false_iff.mpr B.polarTrig_isOddAtθ_zero
  have h2 := parityAtθ_false_iff.mpr B.swirlTrig_isOddAtθ_zero
  have d0 : (divSinβ B.radialTrig).ParityAtθ 0 true := by trig_parity
  have d1 : (divSinβ B.polarTrig).ParityAtθ 0 false := by trig_parity
  have d2 : (divSinβ B.swirlTrig).ParityAtθ 0 false := by trig_parity
  have a0 : (divSinβ B.radialTrig).dθ.ParityAtθ 0 false := by trig_parity
  have a1 : (divSinβ B.polarTrig).dθ.ParityAtθ 0 true := by trig_parity
  have a2 : (divSinβ B.swirlTrig).dθ.ParityAtθ 0 true := by trig_parity
  have w1 : (divSinθ (divSinβ B.polarTrig)).ParityAtθ 0 true := by trig_parity
  have w2 : (divSinθ (divSinβ B.swirlTrig)).ParityAtθ 0 true := by trig_parity
  simp only [gradientTrig, SpectralProfile.CompactifiedTrig.gradient, swirlDivSinβθ,
    polarDivSinβθ, velocityTrig, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  set D0 := divSinβ B.radialTrig
  set D1 := divSinβ B.polarTrig
  set D2 := divSinβ B.swirlTrig
  set A0 := D0.dθ
  set A1 := D1.dθ
  set A2 := D2.dθ
  set W1 := divSinθ D1
  set W2 := divSinθ D2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> trig_parity

/-- The angular parities of the gradient tables about `π/2`: `ε_{ik} = τᵢ τₖ`,
`τ = (1, -1, 1)`. -/
theorem gradientTrig_parityAtθ_pi_div_two :
    (B.gradientTrig 0 0).ParityAtθ (Real.pi / 2) true ∧
    (B.gradientTrig 0 1).ParityAtθ (Real.pi / 2) false ∧
    (B.gradientTrig 0 2).ParityAtθ (Real.pi / 2) true ∧
    (B.gradientTrig 1 0).ParityAtθ (Real.pi / 2) false ∧
    (B.gradientTrig 1 1).ParityAtθ (Real.pi / 2) true ∧
    (B.gradientTrig 1 2).ParityAtθ (Real.pi / 2) false ∧
    (B.gradientTrig 2 0).ParityAtθ (Real.pi / 2) true ∧
    (B.gradientTrig 2 1).ParityAtθ (Real.pi / 2) false ∧
    (B.gradientTrig 2 2).ParityAtθ (Real.pi / 2) true := by
  obtain ⟨s0, s1, s2, u1, u2⟩ := gradient_supports B
  have h0 := parityAtθ_true_iff.mpr B.radialTrig_isEvenAtθ_pi_div_two
  have h1 := parityAtθ_false_iff.mpr B.polarTrig_isOddAtθ_pi_div_two
  have h2 := parityAtθ_true_iff.mpr B.swirlTrig_isEvenAtθ_pi_div_two
  have d0 : (divSinβ B.radialTrig).ParityAtθ (Real.pi / 2) true := by trig_parity
  have d1 : (divSinβ B.polarTrig).ParityAtθ (Real.pi / 2) false := by trig_parity
  have d2 : (divSinβ B.swirlTrig).ParityAtθ (Real.pi / 2) true := by trig_parity
  have a0 : (divSinβ B.radialTrig).dθ.ParityAtθ (Real.pi / 2) false := by trig_parity
  have a1 : (divSinβ B.polarTrig).dθ.ParityAtθ (Real.pi / 2) true := by trig_parity
  have a2 : (divSinβ B.swirlTrig).dθ.ParityAtθ (Real.pi / 2) false := by trig_parity
  have w1 : (divSinθ (divSinβ B.polarTrig)).ParityAtθ (Real.pi / 2) false := by trig_parity
  have w2 : (divSinθ (divSinβ B.swirlTrig)).ParityAtθ (Real.pi / 2) true := by trig_parity
  simp only [gradientTrig, SpectralProfile.CompactifiedTrig.gradient, swirlDivSinβθ,
    polarDivSinβθ, velocityTrig, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  set D0 := divSinβ B.radialTrig
  set D1 := divSinβ B.polarTrig
  set D2 := divSinβ B.swirlTrig
  set A0 := D0.dθ
  set A1 := D1.dθ
  set A2 := D2.dθ
  set W1 := divSinθ D1
  set W2 := divSinθ D2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> trig_parity

/-! ### The mesh bound -/

private theorem eval_neg_of_parityAtθ {p : TrigPoly2 (2 * M + 5) (2 * L + 1) ℝ} {e : Bool}
    (h : p.ParityAtθ 0 e) (β θ : ℝ) :
    p.eval β (-θ) = (if e then 1 else -1) * p.eval β θ := by
  cases e
  · have := (parityAtθ_false_iff.mp h) β θ
    simp only [mul_zero, zero_sub] at this
    rw [this]
    simp
  · have := (parityAtθ_true_iff.mp h) β θ
    simp only [mul_zero, zero_sub] at this
    rw [this]
    simp

private theorem eval_pi_sub_of_parityAtθ {p : TrigPoly2 (2 * M + 5) (2 * L + 1) ℝ} {e : Bool}
    (h : p.ParityAtθ (Real.pi / 2) e) (β θ : ℝ) :
    p.eval β (Real.pi - θ) = (if e then 1 else -1) * p.eval β θ := by
  have hθ : Real.pi - θ = 2 * (Real.pi / 2) - θ := by ring
  cases e
  · have := (parityAtθ_false_iff.mp h) β θ
    rw [hθ, this]
    simp
  · have := (parityAtθ_true_iff.mp h) β θ
    rw [hθ, this]
    simp

/-- The angular reflections act on the gradient tables by the signs `σᵢ σₖ` and `τᵢ τₖ`. -/
theorem gradientTrig_reflections (β θ : ℝ) (i k : Fin 3) :
    (B.gradientTrig i k).eval β (-θ) =
        ![1, -1, -1] i * ![1, -1, -1] k * (B.gradientTrig i k).eval β θ ∧
      (B.gradientTrig i k).eval β (Real.pi - θ) =
        ![1, -1, 1] i * ![1, -1, 1] k * (B.gradientTrig i k).eval β θ := by
  obtain ⟨z00, z01, z02, z10, z11, z12, z20, z21, z22⟩ := B.gradientTrig_parityAtθ_zero
  obtain ⟨p00, p01, p02, p10, p11, p12, p20, p21, p22⟩ := B.gradientTrig_parityAtθ_pi_div_two
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    first
    | exact ⟨by rw [eval_neg_of_parityAtθ z00]; norm_num,
        by rw [eval_pi_sub_of_parityAtθ p00]; norm_num⟩
    | exact ⟨by rw [eval_neg_of_parityAtθ z01]; norm_num,
        by rw [eval_pi_sub_of_parityAtθ p01]; norm_num⟩
    | exact ⟨by rw [eval_neg_of_parityAtθ z02]; norm_num,
        by rw [eval_pi_sub_of_parityAtθ p02]; norm_num⟩
    | exact ⟨by rw [eval_neg_of_parityAtθ z10]; norm_num,
        by rw [eval_pi_sub_of_parityAtθ p10]; norm_num⟩
    | exact ⟨by rw [eval_neg_of_parityAtθ z11]; norm_num,
        by rw [eval_pi_sub_of_parityAtθ p11]; norm_num⟩
    | exact ⟨by rw [eval_neg_of_parityAtθ z12]; norm_num,
        by rw [eval_pi_sub_of_parityAtθ p12]; norm_num⟩
    | exact ⟨by rw [eval_neg_of_parityAtθ z20]; norm_num,
        by rw [eval_pi_sub_of_parityAtθ p20]; norm_num⟩
    | exact ⟨by rw [eval_neg_of_parityAtθ z21]; norm_num,
        by rw [eval_pi_sub_of_parityAtθ p21]; norm_num⟩
    | exact ⟨by rw [eval_neg_of_parityAtθ z22]; norm_num,
        by rw [eval_pi_sub_of_parityAtθ p22]; norm_num⟩

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
