/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Sobolev.LpNormTools
import NavierStokes.R3.Sobolev.GradientOperator
import NavierStokes.R3.Sobolev.Weighted.Interpolation
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import CAS.CEGA

/-!
# Weighted Sobolev estimates for compact cutoffs

The derivative estimate is local: the unweighted velocity only needs to be in
`L²`. No integrability assumption is made on its unweighted derivative.

## Main definitions

* `sobolevConstant`, `weightedSobolevConstant`: the Sobolev constants.

## Main results

* `lpNorm_six_le`: the Sobolev inequality on `ℝ³`.
* `cutoffL6_le`: `‖φ⁴ w(t)‖₆ ≤ C (‖φ⁴ ∇w(t)‖₂ + L ‖w(t)‖₂)`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the Sobolev bound (10.17).
-/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace NavierStokesR3.WeightedSobolev

open ProblemStatement Comparison

/-- The fixed whole-space `H¹ → L⁶` Sobolev constant in dimension three. -/
def sobolevConstant : ℝ :=
  (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure ℝ^3) 2 : ℝ)

/-- The Sobolev constant is nonnegative. -/
theorem sobolevConstant_nonneg : 0 ≤ sobolevConstant := NNReal.coe_nonneg _

/-- Mathlib's homogeneous Sobolev inequality specialized to Euclidean `R³`.
The finite derivative norm is supplied by compact support and `C¹` regularity. -/
private theorem lpNorm_six_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {f : ℝ^3 → E} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    comparisonLpNorm 6 f ≤ sobolevConstant * comparisonLpNorm 2 (fderiv ℝ f) := by
  have hn : Module.finrank ℝ ℝ^3 = 3 := by simp
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure ℝ^3)
    hf hs (p := 2) (p' := 6) (by norm_num) (by omega) (by rw [hn]; norm_num)
  have hd : MemLp (fderiv ℝ f) 2 (volume : Measure ℝ^3) :=
    (hf.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hs.fderiv ℝ)
  have hfin : (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure ℝ^3) 2 : ℝ≥0∞) *
      eLpNorm (fderiv ℝ f) 2 volume ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hd.eLpNorm_ne_top
  simpa [comparisonLpNorm, lpNorm, sobolevConstant, ENNReal.toReal_mul] using
    ENNReal.toReal_mono hfin h

/-- Multiplication by any positive natural power of a compact cutoff preserves
compact support, even if the multiplied function is not compactly supported. -/
private theorem hasCompactSupport_cutoff_pow_smul {E : Type*} [Zero E] [SMulWithZero ℝ E]
    {φ : ℝ^3 → ℝ} (hs : HasCompactSupport φ) (w : ℝ^3 → E)
    {n : ℕ} (hn : n ≠ 0) : HasCompactSupport (fun x ↦ φ x ^ n • w x) := by
  have hp : HasCompactSupport (fun x ↦ φ x ^ n) :=
    hs.comp_left (g := fun r : ℝ ↦ r ^ n) (by simp [hn])
  exact hp.smul_right

/-- All weighted velocity norms in the comparison argument are finite. -/
theorem memLp_cutoff_pow_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ^3 → ℝ} {w : ℝ^3 → E}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (hw : Continuous w)
    {n : ℕ} (hn : n ≠ 0) (p : ℝ≥0∞) :
    MemLp (fun x ↦ φ x ^ n • w x) p (volume : Measure ℝ^3) :=
  ((hφ.pow n).smul hw).memLp_of_hasCompactSupport
    (hasCompactSupport_cutoff_pow_smul hs w hn)

/-- The pointwise magnitude of the weighted coordinate gradient. -/
def cutoffGradientAmplitude (φ : ℝ^3 → ℝ) (w : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ :=
  φ x ^ 4 * Real.sqrt (gradientSq w x)

/-- The cutoff gradient amplitude is nonnegative. -/
theorem cutoffGradientAmplitude_nonneg (φ : ℝ^3 → ℝ) (w : ℝ^3 → ℝ^3) (x : ℝ^3) :
    0 ≤ cutoffGradientAmplitude φ w x := by cas

/-- The cutoff gradient amplitude lies in every `Lᵖ`. -/
theorem memLp_cutoffGradientAmplitude {φ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (hw : ContDiff ℝ 1 w)
    (p : ℝ≥0∞) : MemLp (cutoffGradientAmplitude φ w) p volume := by
  have hp : HasCompactSupport (fun x ↦ φ x ^ 4) :=
    hs.comp_left (g := fun r : ℝ ↦ r ^ 4) (by norm_num)
  exact ((hφ.pow 4).mul (GradientOperator.continuous_gradientSq hw).sqrt)
    |>.memLp_of_hasCompactSupport hp.mul_right

/-- The `L²` norm of the cutoff gradient amplitude is `√(∫ φ⁸ ∑ᵢ ‖∂ᵢw‖²)`. -/
theorem lpNorm_cutoffGradientAmplitude {φ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (hw : ContDiff ℝ 1 w) :
    comparisonLpNorm 2 (cutoffGradientAmplitude φ w) =
      Real.sqrt (∫ x, φ x ^ 8 * gradientSq w x) := by
  rw [LpNormTools.lpNorm_two_eq_sqrt_l2Sq
    (memLp_cutoffGradientAmplitude hφ hs hw 2).aestronglyMeasurable]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [cutoffGradientAmplitude, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (GradientOperator.gradientSq_nonneg w x)]
  ring

/-- The derivative of the cutoff velocity has a finite `L²` bound involving
only weighted dissipation and the velocity's unweighted `L²` norm. -/
private theorem lpNorm_fderiv_cutoff_four_le {φ : ℝ^3 → ℝ} {w : ℝ^3 → ℝ^3}
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) (hw : ContDiff ℝ 1 w)
    (hw2 : MemLp w 2 volume) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x, ‖fderiv ℝ φ x‖ ≤ L) :
    comparisonLpNorm 2 (fderiv ℝ (fun x ↦ φ x ^ 4 • w x)) ≤
      Real.sqrt (∫ x, φ x ^ 8 * gradientSq w x) + (4 * L) * comparisonLpNorm 2 w := by
  let G := cutoffGradientAmplitude φ w
  have hG : MemLp G 2 volume := memLp_cutoffGradientAmplitude hφ.continuous hs hw 2
  have hw4 : MemLp (fun x ↦ (4 * L) • ‖w x‖) 2 volume := hw2.norm.const_smul (4 * L)
  -- The product rule gives a pointwise majorant with no unweighted derivative term.
  have hp (x : ℝ^3) :
      ‖fderiv ℝ (fun y ↦ φ y ^ 4 • w y) x‖ ≤ G x + (4 * L) * ‖w x‖ := by
    have hφx := hφ.differentiable (by simp) x
    have h4 : fderiv ℝ (fun y ↦ φ y ^ 4) x = (4 * φ x ^ 3) • fderiv ℝ φ x := by
      simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub] using
        ((hasDerivAt_pow 4 (φ x)).comp_hasFDerivAt x hφx.hasFDerivAt).fderiv
    have hg := GradientOperator.norm_fderiv_le_sqrt_gradientSq w x
    have hd : φ x ^ 3 * ‖fderiv ℝ φ x‖ ≤ L :=
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hφ0 x) (hφ1 x))).trans (hL x)
    rw [fderiv_fun_smul (c := fun y ↦ φ y ^ 4) (hφx.pow 4) (hw.differentiable (by simp) x),
      h4]
    calc
      _ ≤ ‖φ x ^ 4‖ * ‖fderiv ℝ w x‖ + (‖4 * φ x ^ 3‖ * ‖fderiv ℝ φ x‖) * ‖w x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact add_le_add (ContinuousLinearMap.opNorm_smul_le _ _)
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_smul_le _ _) (norm_nonneg _))
      _ = φ x ^ 4 * ‖fderiv ℝ w x‖ + 4 * (φ x ^ 3 * ‖fderiv ℝ φ x‖) * ‖w x‖ := by
        rw [norm_pow, norm_mul, norm_pow, Real.norm_of_nonneg (hφ0 x),
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        ring
      _ ≤ G x + (4 * L) * ‖w x‖ := by
        simp only [G, cutoffGradientAmplitude]
        gcongr
  calc
    comparisonLpNorm 2 (fderiv ℝ (fun x ↦ φ x ^ 4 • w x)) ≤
        comparisonLpNorm 2 (fun x ↦ G x + (4 * L) • ‖w x‖) := by
      apply LpNormTools.lpNorm_mono_of_norm_le (hG.add hw4)
      intro x
      simpa only [Pi.add_apply, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ G x + (4 * L) * ‖w x‖ by
          have := cutoffGradientAmplitude_nonneg φ w x
          dsimp [G] at *
          positivity)] using hp x
    _ ≤ comparisonLpNorm 2 G +
        comparisonLpNorm 2 (fun x ↦ (4 * L) • ‖w x‖) :=
      MeasureTheory.lpNorm_add_le hG (by norm_num)
    _ = Real.sqrt (∫ x, φ x ^ 8 * gradientSq w x) + (4 * L) * comparisonLpNorm 2 w := by
      have hGeq := lpNorm_cutoffGradientAmplitude hφ.continuous hs hw
      change lpNorm G 2 volume = _ at hGeq
      change lpNorm G 2 volume +
        lpNorm ((4 * L) • (fun x ↦ ‖w x‖)) 2 volume = _
      rw [MeasureTheory.lpNorm_const_smul (4 * L) (fun x ↦ ‖w x‖) volume, hGeq]
      simp [MeasureTheory.lpNorm_norm hw2.aestronglyMeasurable,
        Real.norm_eq_abs, abs_of_nonneg hL0]

/-- A positive, fixed constant for the cutoff Sobolev estimate. -/
def weightedSobolevConstant : ℝ := 4 * sobolevConstant + 1

/-- The weighted Sobolev constant is positive. -/
theorem weightedSobolevConstant_pos : 0 < weightedSobolevConstant := by cas

/-- The weighted Sobolev estimate `‖φ⁴ w(t)‖₆ ≤ C (‖φ⁴ ∇w(t)‖₂ + L ‖w(t)‖₂)`.
All dependence on the cutoff is isolated in the derivative bound `L`; the constant is fixed. -/
theorem cutoffL6_le {φ : ℝ^3 → ℝ} {w : VelocityField} {t : ℝ}
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hw : ContDiff ℝ 1 (fun x ↦ w (t, x)))
    (hw2 : MemLp (fun x ↦ w (t, x)) 2 volume)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x, ‖fderiv ℝ φ x‖ ≤ L) :
    cutoffL6 φ w t ≤ weightedSobolevConstant *
      (dissipationRoot φ w t + L * comparisonLpNorm 2 (fun x ↦ w (t, x))) := by
  have hSob := lpNorm_six_le ((hφ.pow 4).smul hw)
    (hasCompactSupport_cutoff_pow_smul hs (fun x ↦ w (t, x)) (by norm_num : (4 : ℕ) ≠ 0))
  have hDer := lpNorm_fderiv_cutoff_four_le hφ hs hw hw2 hφ0 hφ1 hL0 hL
  have hA := Real.sqrt_nonneg (∫ x, φ x ^ 8 * gradientSq (fun x ↦ w (t, x)) x)
  have hM : 0 ≤ comparisonLpNorm 2 (fun x ↦ w (t, x)) := MeasureTheory.lpNorm_nonneg
  have hS := sobolevConstant_nonneg
  refine hSob.trans ((mul_le_mul_of_nonneg_left hDer hS).trans ?_)
  change _ ≤ _ * (Real.sqrt (∫ x, φ x ^ 8 * gradientSq (fun x ↦ w (t, x)) x) + _)
  unfold weightedSobolevConstant
  nlinarith [mul_nonneg hS hA, mul_nonneg hL0 hM]

end NavierStokesR3.WeightedSobolev
