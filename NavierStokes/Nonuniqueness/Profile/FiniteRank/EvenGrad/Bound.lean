/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenGrad.Pointwise
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.Final
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientMesh

/-!
# The pointwise gradient map norm of the frozen even fields from a table bound

The gradient tables of a decaying field are even or odd in `θ` about `π/2`, so a bound `m` of the
sum of the squared gradient tables of the combined fields on the quadrant holds for
`0 < θ < π` (`sum_sq_gradientTrig_combined_le`). With `m / (4π) ≤ 0.311²` and the enclosure of the
ball Gram matrix of the capture vectors used for the `L²` map norm, this gives the pointwise
gradient map norm `G^U_∇` of the frozen even fields (`gradientNorm_frozenEvenFields_le_of_tables`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenGrad

open MeasureTheory Finset Set NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenMass NavierStokes.Nonuniqueness.FiniteRank.EvenSup
open SobolevSpace SobolevSpace.GraphSpace NavierStokes.Nonuniqueness.Ball
open scoped RealInnerProductSpace

local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-- A bound for the squared gradients of the 19 combined fields on the closed quadrant extends to
the open half-strip by reflection in θ. -/
theorem sum_sq_gradientTrig_combined_le {m : ℝ}
    (hT : ∀ β ∈ Icc 0 (Real.pi / 2), ∀ θ ∈ Icc 0 (Real.pi / 2), ∑ k ∈ range 19, ∑ p : Fin 3,
      ∑ q : Fin 3, ((combinedEvenField k).gradientTrig p q).eval β θ ^ 2 ≤ m)
    {β θ : ℝ} (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) :
    ∑ k ∈ range 19, ∑ p : Fin 3, ∑ q : Fin 3,
      ((combinedEvenField k).gradientTrig p q).eval β θ ^ 2 ≤ m := by
  rcases le_total θ (Real.pi / 2) with hle | hle
  · exact hT β ⟨hβ.1.le, hβ.2.le⟩ θ ⟨hθ.1.le, hle⟩
  · refine le_of_eq_of_le (sum_congr rfl fun k _ ↦ sum_congr rfl fun p _ ↦
      sum_congr rfl fun q _ ↦ ?_) (hT β ⟨hβ.1.le, hβ.2.le⟩ (Real.pi - θ)
        ⟨by linarith [hθ.2], by linarith⟩)
    rw [((combinedEvenField k).gradientTrig_reflections β θ p q).2, mul_pow]
    have hs : ∀ i : Fin 3, (![1, -1, 1] : Fin 3 → ℝ) i ^ 2 = 1 := by
      intro i
      fin_cases i <;> norm_num
    rw [mul_pow, hs, hs, one_mul, one_mul]

/-- **The pointwise gradient map norm `G^U_∇` of the frozen even fields** from a bound `m` of the
sum of the squared gradient tables of the combined fields on the quadrant with
`m / (4π) ≤ 0.311²`, given the enclosure of the ball Gram matrix of the capture vectors used for
the `L²` map norm: the gradient norm of the combination with coefficients
`⟪evenCaptureCoordinates j, g⟫` is bounded almost everywhere by `Frozen.gradientMapNorm * ‖g‖`. -/
theorem gradientNorm_frozenEvenFields_le_of_tables
    (hH : ∀ i j, |evenCaptureGramIntegral i j - (evenGramCenter i j : ℝ) / 2 ^ 60| ≤ 1 / 2 ^ 14)
    {m : ℝ}
    (hT : ∀ β ∈ Icc 0 (Real.pi / 2), ∀ θ ∈ Icc 0 (Real.pi / 2), ∑ k ∈ range 19, ∑ p : Fin 3,
      ∑ q : Fin 3, ((combinedEvenField k).gradientTrig p q).eval β θ ^ 2 ≤ m)
    (hm : m / (4 * Real.pi) ≤ (311 / 1000) ^ 2) (g : M) :
    ∀ᵐ x ∂volume, gradientNorm (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
      (frozenEvenFields j).velocityH1 (frozenEvenFields_scale_pos j)) x ≤
        (Frozen.gradientMapNorm : ℝ) * ‖g‖ := by
  have hγ : (Frozen.gradientMapNorm : ℝ) = 311 / 1000 := by norm_num [Frozen.gradientMapNorm]
  rw [hγ]
  have hm0 : 0 ≤ m := (sum_nonneg fun k _ ↦ sum_nonneg fun p _ ↦ sum_nonneg fun q _ ↦
    sq_nonneg _).trans (hT 0 ⟨le_rfl, by positivity⟩ 0 ⟨le_rfl, by positivity⟩)
  refine ae_gradientNorm_sum_inner_smul_le frozenEvenFields frozenEvenFields_scale_pos
    (fun j k ↦ (evenMapZ j k : ℝ) / 2 ^ 40) (by norm_num) (evenCapture_form_le hH)
    (fun x hx U ↦ ?_) g
  have h := pointwise_grad_frozenEvenFields_le
    (fun β hβ θ hθ ↦ sum_sq_gradientTrig_combined_le hT hβ hθ) hx U
  refine h.trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [Real.sq_sqrt (by positivity)]
  exact hm

end NavierStokes.Nonuniqueness.FiniteRank.EvenGrad
