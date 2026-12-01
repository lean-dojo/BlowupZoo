/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.Cutoffs
import NavierStokes.R3.Sobolev.Weighted.Basic
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# The compact test function in the pressure flux

For `χ_R = φ_R⁸` as in the proof of Lemma 10.5, the identity `φ² r = D(φ⁸)[w]` places the
localized pressure flux in the commutator form (10.18). The test `r` is bounded by
`8 ‖Dφ‖ φ³ |w|`, and its derivative by the weighted dissipation and the unweighted velocity
energy, with constants `8 L` and `40 L² + 8 J` in terms of bounds `L`, `J` on the first two
derivatives of `φ`.

## Main definitions

* `r`: the scalar test of the pressure commutator.
* `cutoffTest`: the test at radius `R`.

## Main results

* `cutoffTest_flux_identity`: `φ_R² r_R = Dχ_R[w]`.
* `cutoffTest_four_bound`: the `L⁴` bound of the test.
* `cutoffTest_derivative_bound`: the `L²` bound of its derivative.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the pairing of (10.18) with `C R⁻¹ φ_R³ |w|`.
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace NavierStokesR3.PressureFluxTest

open ProblemStatement Comparison

/-- The scalar test function for the pressure commutator. -/
noncomputable def r (φ : ℝ^3 → ℝ) (w : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ :=
  8 * φ x ^ 5 * (fderiv ℝ φ x (w x))

/-- The test `r` is smooth. -/
private theorem r_smooth {φ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3}
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (r φ w) :=
  (contDiff_const.mul (hφ.pow 5)).mul
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply hw)

/-- The test `r` inherits compact support from `φ`. -/
private theorem r_hasCompactSupport {φ : ℝ^3 → ℝ} (hs : HasCompactSupport φ)
    (w : ℝ^3 → ℝ^3) : HasCompactSupport (r φ w) :=
  hs.mono fun x hx h0 ↦ hx (by simp [r, h0])

/-- The test belongs to `L⁴`, with the exact endpoint interpolation exponents. -/
private theorem memLp_and_lpNorm_r_four_le {φ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hw : ContDiff ℝ ∞ w)
    (hw2 : MemLp w 2 volume) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x, ‖fderiv ℝ φ x‖ ≤ L) :
    MemLp (r φ w) 4 volume ∧
      comparisonLpNorm 4 (r φ w) ≤ 8 * L * comparisonLpNorm 2 w ^ (1 / 4 : ℝ) *
        comparisonLpNorm 6 (fun x ↦ φ x ^ 4 • w x) ^ (3 / 4 : ℝ) := by
  have hw6 := WeightedSobolev.memLp_cutoff_pow_smul hφ.continuous hs hw.continuous
    (by norm_num : (4 : ℕ) ≠ 0) 6
  obtain ⟨hw4, hbound⟩ := WeightedInterpolation.cutoff_interpolation_four
    hφ.continuous.aestronglyMeasurable hφ0 hw2 hw6
  -- The pointwise bound `|r| ≤ 8 L |φ³ w|`.
  have hpt (x : ℝ^3) : ‖r φ w x‖ ≤ (8 * L) * ‖(φ x ^ 3) • w x‖ := by
    have hφ0 := hφ0 x
    have hφ1 := hφ1 x
    have hp : φ x ^ 5 ≤ φ x ^ 3 := pow_le_pow_of_le_one hφ0 hφ1 (by norm_num)
    have happly : ‖fderiv ℝ φ x (w x)‖ ≤ L * ‖w x‖ :=
      ((fderiv ℝ φ x).le_opNorm (w x)).trans
        (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _))
    calc
      ‖r φ w x‖ = 8 * φ x ^ 5 * ‖fderiv ℝ φ x (w x)‖ := by
        simp [r, norm_mul, Real.norm_eq_abs, abs_of_nonneg hφ0]
      _ ≤ 8 * φ x ^ 5 * (L * ‖w x‖) :=
        mul_le_mul_of_nonneg_left happly (by positivity)
      _ ≤ (8 * L) * (φ x ^ 3 * ‖w x‖) := by
        nlinarith [mul_le_mul_of_nonneg_right hp (mul_nonneg hL0 (norm_nonneg (w x)))]
      _ = (8 * L) * ‖(φ x ^ 3) • w x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hφ0 3)]
  refine ⟨(r_smooth hφ hw).continuous.memLp_of_hasCompactSupport (r_hasCompactSupport hs w),
    ?_⟩
  calc
    comparisonLpNorm 4 (r φ w) ≤ comparisonLpNorm 4 (fun x ↦ (8 * L) • (φ x ^ 3 • w x)) := by
      apply LpNormTools.lpNorm_mono_of_norm_le (hw4.const_smul (8 * L))
      intro x
      change ‖r φ w x‖ ≤ ‖(8 * L) • (φ x ^ 3 • w x)‖
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 8 * L)]
      exact hpt x
    _ = (8 * L) * comparisonLpNorm 4 (fun x ↦ φ x ^ 3 • w x) := by
      change lpNorm ((8 * L) • (fun x ↦ φ x ^ 3 • w x)) 4 volume = _
      rw [MeasureTheory.lpNorm_const_smul (8 * L) (fun x ↦ φ x ^ 3 • w x) volume,
        coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 8 * L)]
    _ ≤ (8 * L) * (comparisonLpNorm 2 w ^ (1 / 4 : ℝ) *
        comparisonLpNorm 6 (fun x ↦ φ x ^ 4 • w x) ^ (3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 8 * L * comparisonLpNorm 2 w ^ (1 / 4 : ℝ) *
        comparisonLpNorm 6 (fun x ↦ φ x ^ 4 • w x) ^ (3 / 4 : ℝ) := by ring

/-- The pointwise derivative bound `‖Dr‖ ≤ 8 L φ⁴ |∇w| + (40 L² + 8 J) |w|`, in terms of bounds
`L`, `J` on `Dφ` and `D²φ`. Only the weighted velocity derivative occurs. -/
private theorem norm_fderiv_r_le_amplitude {φ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3}
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) (x : ℝ^3)
    (hφ0 : 0 ≤ φ x) (hφ1 : φ x ≤ 1) {L J : ℝ} (hL0 : 0 ≤ L)
    (hL : ‖fderiv ℝ φ x‖ ≤ L) (hJ : ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ J) :
    ‖fderiv ℝ (r φ w) x‖ ≤
      (8 * L) * WeightedSobolev.cutoffGradientAmplitude φ w x +
        (40 * L ^ 2 + 8 * J) * ‖w x‖ := by
  have hdφ : DifferentiableAt ℝ φ x := (contDiff_infty.1 hφ 1).differentiable (by simp) x
  have hd5 : DifferentiableAt ℝ (fun y ↦ φ y ^ 5) x := hdφ.pow 5
  have hdw : DifferentiableAt ℝ w x := (contDiff_infty.1 hw 1).differentiable (by simp) x
  have hdDφ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  let q : ℝ^3 → ℝ := fun y ↦ fderiv ℝ φ y (w y)
  have hdq : DifferentiableAt ℝ q x := hdDφ.clm_apply hdw
  have hr : r φ w = fun y ↦ 8 * (φ y ^ 5 * q y) := by
    funext y
    simp only [r, q]
    ring
  have hpow : ‖fderiv ℝ (fun y ↦ φ y ^ 5) x‖ ≤ 5 * φ x ^ 4 * ‖fderiv ℝ φ x‖ := by
    have heq : fderiv ℝ (fun y ↦ φ y ^ 5) x = (5 * φ x ^ 4) • fderiv ℝ φ x := by
      simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub] using
        ((hasDerivAt_pow 5 (φ x)).comp_hasFDerivAt x hdφ.hasFDerivAt).fderiv
    rw [heq]
    exact (ContinuousLinearMap.opNorm_smul_le _ _).trans_eq
      (by rw [Real.norm_of_nonneg (by positivity)])
  have hq : ‖q x‖ ≤ ‖fderiv ℝ φ x‖ * ‖w x‖ := (fderiv ℝ φ x).le_opNorm _
  have hDq : ‖fderiv ℝ q x‖ ≤ ‖fderiv ℝ φ x‖ * ‖fderiv ℝ w x‖ +
      ‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖w x‖ := by
    have hflip : ‖(fderiv ℝ (fderiv ℝ φ) x).flip (w x)‖ ≤
        ‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖w x‖ := by
      simpa only [ContinuousLinearMap.opNorm_flip] using
        (fderiv ℝ (fderiv ℝ φ) x).flip.le_opNorm (w x)
    change ‖fderiv ℝ (fun y ↦ fderiv ℝ φ y (w y)) x‖ ≤ _
    rw [fderiv_clm_apply hdDφ hdw]
    exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) hflip)
  have hprod : ‖fderiv ℝ (fun y ↦ φ y ^ 5 * q y) x‖ ≤
      φ x ^ 5 * ‖fderiv ℝ q x‖ + ‖q x‖ * ‖fderiv ℝ (fun y ↦ φ y ^ 5) x‖ := by
    rw [fderiv_fun_mul hd5 hdq]
    exact (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_smul_le _ _).trans_eq
      (by rw [Real.norm_of_nonneg (pow_nonneg hφ0 5)])) (ContinuousLinearMap.opNorm_smul_le _ _))
  have hp54 : φ x ^ 5 ≤ φ x ^ 4 := pow_le_pow_of_le_one hφ0 hφ1 (by norm_num)
  have hp5 : φ x ^ 5 ≤ 1 := pow_le_one₀ hφ0 hφ1
  have hp4 : φ x ^ 4 ≤ 1 := pow_le_one₀ hφ0 hφ1
  have hgrad := GradientOperator.norm_fderiv_le_sqrt_gradientSq w x
  calc
    ‖fderiv ℝ (r φ w) x‖ ≤ 8 * ‖fderiv ℝ (fun y ↦ φ y ^ 5 * q y) x‖ := by
      rw [hr, fderiv_const_mul (a := fun y ↦ φ y ^ 5 * q y) (hd5.mul hdq) 8]
      simpa using ContinuousLinearMap.opNorm_smul_le (8 : ℝ)
        (fderiv ℝ (fun y ↦ φ y ^ 5 * q y) x)
    _ ≤ 8 * (φ x ^ 5 * (‖fderiv ℝ φ x‖ * ‖fderiv ℝ w x‖ +
        ‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖w x‖) +
        (‖fderiv ℝ φ x‖ * ‖w x‖) * (5 * φ x ^ 4 * ‖fderiv ℝ φ x‖)) := by
      refine (mul_le_mul_of_nonneg_left hprod (by norm_num)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (mul_le_mul_of_nonneg_left hDq (pow_nonneg hφ0 5))
        (mul_le_mul hq hpow (norm_nonneg _) (by positivity))
    _ = 8 * (φ x ^ 5 * ‖fderiv ℝ φ x‖ * ‖fderiv ℝ w x‖ +
        φ x ^ 5 * ‖fderiv ℝ (fderiv ℝ φ) x‖ * ‖w x‖ +
        5 * φ x ^ 4 * ‖fderiv ℝ φ x‖ ^ 2 * ‖w x‖) := by ring
    _ ≤ 8 * (φ x ^ 4 * L * Real.sqrt (gradientSq w x) + 1 * J * ‖w x‖ +
        5 * 1 * L ^ 2 * ‖w x‖) := by
      refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num)
      · exact mul_le_mul (mul_le_mul hp54 hL (norm_nonneg _) (pow_nonneg hφ0 4)) hgrad
          (norm_nonneg _) (mul_nonneg (pow_nonneg hφ0 4) hL0)
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul hp5 hJ (norm_nonneg (fderiv ℝ (fderiv ℝ φ) x)) zero_le_one)
          (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hp4
          (by norm_num)) (pow_le_pow_left₀ (norm_nonneg _) hL 2) (sq_nonneg _) (by norm_num))
          (norm_nonneg _)
    _ = _ := by unfold WeightedSobolev.cutoffGradientAmplitude; ring

/-- The derivative is square integrable and controlled by weighted dissipation. -/
private theorem memLp_and_lpNorm_fderiv_r_two_le {φ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hw : ContDiff ℝ ∞ w)
    (hw2 : MemLp w 2 volume) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    {L J : ℝ} (hL0 : 0 ≤ L) (hJ0 : 0 ≤ J)
    (hL : ∀ x, ‖fderiv ℝ φ x‖ ≤ L)
    (hJ : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ J) :
    MemLp (fderiv ℝ (r φ w)) 2 volume ∧
      comparisonLpNorm 2 (fderiv ℝ (r φ w)) ≤
        (8 * L) * Real.sqrt (∫ x, φ x ^ 8 * gradientSq w x) +
          (40 * L ^ 2 + 8 * J) * comparisonLpNorm 2 w := by
  let G := WeightedSobolev.cutoffGradientAmplitude φ w
  have hw1 := contDiff_infty.1 hw 1
  have hG : MemLp G 2 volume :=
    WeightedSobolev.memLp_cutoffGradientAmplitude hφ.continuous hs hw1 2
  have hG8 : MemLp (fun x ↦ (8 * L) • G x) 2 volume := hG.const_smul (8 * L)
  have hw40 : MemLp (fun x ↦ (40 * L ^ 2 + 8 * J) • ‖w x‖) 2 volume :=
    hw2.norm.const_smul (40 * L ^ 2 + 8 * J)
  have hc : 0 ≤ 40 * L ^ 2 + 8 * J := by positivity
  refine ⟨((r_smooth hφ hw).fderiv_right (m := ∞) (by simp)).continuous
    |>.memLp_of_hasCompactSupport ((r_hasCompactSupport hs w).fderiv ℝ), ?_⟩
  calc
    comparisonLpNorm 2 (fderiv ℝ (r φ w)) ≤
        comparisonLpNorm 2 (fun x ↦ (8 * L) • G x + (40 * L ^ 2 + 8 * J) • ‖w x‖) := by
      apply LpNormTools.lpNorm_mono_of_norm_le (hG8.add hw40)
      intro x
      have hp := norm_fderiv_r_le_amplitude hφ hw x (hφ0 x) (hφ1 x) hL0 (hL x) (hJ x)
      simpa only [Pi.add_apply, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ (8 * L) * G x + (40 * L ^ 2 + 8 * J) * ‖w x‖ by
          have : 0 ≤ G x := WeightedSobolev.cutoffGradientAmplitude_nonneg φ w x
          positivity)] using hp
    _ ≤ comparisonLpNorm 2 (fun x ↦ (8 * L) • G x) +
        comparisonLpNorm 2 (fun x ↦ (40 * L ^ 2 + 8 * J) • ‖w x‖) := by
      change lpNorm ((fun x ↦ (8 * L) • G x) +
        (fun x ↦ (40 * L ^ 2 + 8 * J) • ‖w x‖)) 2 volume ≤ _
      exact MeasureTheory.lpNorm_add_le (p := 2) (μ := volume)
        (f := fun x ↦ (8 * L) • G x)
        (g := fun x ↦ (40 * L ^ 2 + 8 * J) • ‖w x‖) hG8 (by norm_num)
    _ = (8 * L) * Real.sqrt (∫ x, φ x ^ 8 * gradientSq w x) +
        (40 * L ^ 2 + 8 * J) * comparisonLpNorm 2 w := by
      have hGeq := WeightedSobolev.lpNorm_cutoffGradientAmplitude hφ.continuous hs hw1
      change lpNorm G 2 volume = _ at hGeq
      change lpNorm ((8 * L) • G) 2 volume +
        lpNorm ((40 * L ^ 2 + 8 * J) • (fun x ↦ ‖w x‖)) 2 volume = _
      rw [MeasureTheory.lpNorm_const_smul (8 * L) G volume,
        MeasureTheory.lpNorm_const_smul (40 * L ^ 2 + 8 * J) (fun x ↦ ‖w x‖) volume, hGeq]
      simp [MeasureTheory.lpNorm_norm hw2.aestronglyMeasurable,
        Real.norm_eq_abs, abs_of_nonneg hL0, abs_of_nonneg hc]

/-- The test at radius `R` in the fixed cutoff family. -/
def cutoffTest (R : ℝ) (w : ℝ^3 → ℝ^3) : ℝ^3 → ℝ :=
  r (ComparisonCutoffs.cutoff R) w

/-- The identity `φ_R² r_R = Dχ_R[w]`, which places the localized pressure flux in
commutator form. -/
theorem cutoffTest_flux_identity (R : ℝ) (w : ℝ^3 → ℝ^3) (x : ℝ^3) :
    ComparisonCutoffs.multiplier R x * cutoffTest R w x =
      fderiv ℝ (ComparisonCutoffs.weight R) x (w x) := by
  have hφ : DifferentiableAt ℝ (ComparisonCutoffs.cutoff R) x :=
    (contDiff_infty.1 (ComparisonCutoffs.cutoff_smooth R) 1).differentiable (by simp) x
  have hd : fderiv ℝ (fun y ↦ ComparisonCutoffs.cutoff R y ^ 8) x =
      (8 * ComparisonCutoffs.cutoff R x ^ 7) • fderiv ℝ (ComparisonCutoffs.cutoff R) x := by
    simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub] using
      ((hasDerivAt_pow 8 _).comp_hasFDerivAt x hφ.hasFDerivAt).fderiv
  rw [show ComparisonCutoffs.weight R = fun y ↦ ComparisonCutoffs.cutoff R y ^ 8 from rfl, hd]
  simp only [ComparisonCutoffs.multiplier, cutoffTest, r, _root_.smul_apply, smul_eq_mul]
  ring

/-- The cutoff test is smooth. -/
theorem cutoffTest_smooth (R : ℝ) {w : ℝ^3 → ℝ^3} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (cutoffTest R w) := r_smooth (ComparisonCutoffs.cutoff_smooth R) hw

/-- The cutoff test has compact support. -/
theorem cutoffTest_hasCompactSupport {R : ℝ} (hR : 0 < R) (w : ℝ^3 → ℝ^3) :
    HasCompactSupport (cutoffTest R w) :=
  r_hasCompactSupport (ComparisonCutoffs.cutoff_hasCompactSupport hR) w

/-- The `L⁴` bound of the cutoff test by interpolation. -/
theorem cutoffTest_four_bound {R : ℝ} (hR : 0 < R) {w : ℝ^3 → ℝ^3}
    (hw : ContDiff ℝ ∞ w) (hw2 : MemLp w 2 volume) :
    MemLp (cutoffTest R w) 4 volume ∧
      comparisonLpNorm 4 (cutoffTest R w) ≤ (8 * ComparisonCutoffs.derivativeConstant 1 / R) *
        comparisonLpNorm 2 w ^ (1 / 4 : ℝ) *
          comparisonLpNorm 6 (fun x ↦ ComparisonCutoffs.cutoff R x ^ 4 • w x) ^ (3 / 4 : ℝ) := by
  have h := memLp_and_lpNorm_r_four_le (ComparisonCutoffs.cutoff_smooth R)
    (ComparisonCutoffs.cutoff_hasCompactSupport hR) hw hw2
    (ComparisonCutoffs.cutoff_nonneg R) (ComparisonCutoffs.cutoff_le_one R)
    (div_nonneg (ComparisonCutoffs.derivativeConstant_pos 1).le hR.le)
    (ComparisonCutoffs.cutoff_fderiv_le hR)
  simpa only [cutoffTest, mul_div_assoc] using h

/-- A fixed constant for the derivative bound of the pressure test. -/
def cutoffDerivativeConstant : ℝ :=
  max (8 * ComparisonCutoffs.derivativeConstant 1)
    (40 * ComparisonCutoffs.derivativeConstant 1 ^ 2 + 8 * ComparisonCutoffs.derivativeConstant 2)

/-- The cutoff derivative constant is positive. -/
theorem cutoffDerivativeConstant_pos : 0 < cutoffDerivativeConstant :=
  lt_of_lt_of_le (mul_pos (by norm_num) (ComparisonCutoffs.derivativeConstant_pos 1))
    (le_max_left _ _)

/-- The `L²` bound of the derivative of the cutoff test, with coefficients `C/R` and `C/R²`. -/
theorem cutoffTest_derivative_bound {R : ℝ} (hR : 0 < R) {w : ℝ^3 → ℝ^3}
    (hw : ContDiff ℝ ∞ w) (hw2 : MemLp w 2 volume) :
    MemLp (fderiv ℝ (cutoffTest R w)) 2 volume ∧
      comparisonLpNorm 2 (fderiv ℝ (cutoffTest R w)) ≤
        (cutoffDerivativeConstant / R) *
          Real.sqrt (∫ x, ComparisonCutoffs.cutoff R x ^ 8 * gradientSq w x) +
        (cutoffDerivativeConstant / R ^ 2) * comparisonLpNorm 2 w := by
  have h := memLp_and_lpNorm_fderiv_r_two_le (ComparisonCutoffs.cutoff_smooth R)
    (ComparisonCutoffs.cutoff_hasCompactSupport hR) hw hw2
    (ComparisonCutoffs.cutoff_nonneg R) (ComparisonCutoffs.cutoff_le_one R)
    (div_nonneg (ComparisonCutoffs.derivativeConstant_pos 1).le hR.le)
    (div_nonneg (ComparisonCutoffs.derivativeConstant_pos 2).le (sq_nonneg R))
    (ComparisonCutoffs.cutoff_fderiv_le hR) (ComparisonCutoffs.cutoff_second_fderiv_le hR)
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ = ((8 * ComparisonCutoffs.derivativeConstant 1) / R) *
          Real.sqrt (∫ x, ComparisonCutoffs.cutoff R x ^ 8 * gradientSq w x) +
        ((40 * ComparisonCutoffs.derivativeConstant 1 ^ 2 +
          8 * ComparisonCutoffs.derivativeConstant 2) / R ^ 2) * comparisonLpNorm 2 w := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right
        ((div_le_div_iff_of_pos_right hR).2 (le_max_left _ _)) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right
        ((div_le_div_iff_of_pos_right (sq_pos_of_pos hR)).2 (le_max_right _ _))
        (MeasureTheory.lpNorm_nonneg (f := w)))

end NavierStokesR3.PressureFluxTest
