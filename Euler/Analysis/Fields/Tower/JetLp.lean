/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Jets.Lp.Basic
public import Euler.Analysis.Fields.Tower.SmoothTimeField

/-!
# `L²` bounds for derivative tensors of field towers

For a field tower `A`, the `n`-th derivative tensor of the pointwise representative lies in `L²` of
the lifted cylinder, and its norm is controlled by the level-`n` part of any `Hˢ` realization with
`s ≥ n`. `coverTensor_weighted` turns a bound `C` on the weighted `H⁶` norm with Gevrey weight
`ρⁿ/(n!)²` into `‖∇ⁿ A(t)‖_{L²} ≤ C (‖Φ⁻¹‖ ρ⁻¹)ⁿ (n!)²`, with no loss in the derivative order: it
selects a single summand of the weighted norm.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.AllOrderCorrectionData.FieldTower

open Set MeasureTheory Finset Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CylinderSobolev Euler.SpatialSobolevInverse Euler.StrongSmoothJet
  Euler.SobolevGevreyOperators Euler.H6Pressure Euler.PacketWeights Euler.CylinderCoordinates
  Euler.CylinderJetLp Euler.JetProductBounds
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : FieldTower P T)

/-- Each word derivative of order `n ≤ s` of the `Hˢ` jet agrees a.e. with the corresponding
iterated derivative of the pointwise representative. -/
private theorem pointField_word_ae (s n : ℕ) (hn : n ≤ s) (w : Fin n → Fin 4)
    (t : Icc (0 : ℝ) T) :
    ((toJet P (A.realization s t)).word w : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P]
      iteratedFieldDerivative P w (A.pointField t) := by
  apply jet_word_ae P hn (value P (A.realization s t)) (toJet P (A.realization s t)) w
    (A.pointField t)
  · rw [A.value_eq]
    exact A.pointField_ae t
  · exact A.pointField_smooth t

/-- Every iterated derivative of the pointwise representative is in `L²`. -/
private theorem pointField_word_memLp (n : ℕ) (w : Fin n → Fin 4) (t : Icc (0 : ℝ) T) :
    MemLp (iteratedFieldDerivative P w (A.pointField t)) 2 (liftMeasure P) :=
  (Lp.memLp ((toJet P (A.realization n t)).word w)).ae_eq
    (A.pointField_word_ae n n le_rfl w t)

/-- The `L²` norm of an iterated derivative of the pointwise representative is the norm of the
corresponding word in any `Hˢ` jet with `s ≥ n`. -/
private theorem pointField_word_norm (s n : ℕ) (hn : n ≤ s) (w : Fin n → Fin 4)
    (t : Icc (0 : ℝ) T) :
    (eLpNorm (iteratedFieldDerivative P w (A.pointField t)) 2 (liftMeasure P)).toReal =
      ‖(toJet P (A.realization s t)).word w‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (A.pointField_word_ae s n hn w t)]

/-- The `n`-th derivative tensor of the pointwise representative is in `L²`. -/
theorem coverTensor_memLp (n : ℕ) (t : Icc (0 : ℝ) T) :
    MemLp (tensor P (A.pointField t) n) 2 (liftMeasure P) :=
  tensor_memLp P (A.pointField t) (A.pointField_smooth t) n
    (fun w ↦ A.pointField_word_memLp n w t)

/-- The `L²` norm of the `n`-th derivative tensor is at most `‖Φ⁻¹‖ⁿ` times the level-`n` norm of
the `Hˢ` jet, where `Φ` is the coordinate equivalence. -/
theorem coverTensor_norm_le_level (s n : ℕ) (hn : n ≤ s) (t : Icc (0 : ℝ) T) :
    (eLpNorm (tensor P (A.pointField t) n) 2 (liftMeasure P)).toReal ≤
      ‖coordinateEquiv.symm.toContinuousLinearMap‖ ^ n *
        levelNorm P (toJet P (A.realization s t)) n := by
  have h := tensor_eLpNorm_le P (A.pointField t) (A.pointField_smooth t) n
    (fun w ↦ A.pointField_word_memLp n w t)
  simpa only [A.pointField_word_norm s n hn, levelNorm_eq_words] using h

/-- Gevrey bound for derivative tensors: a bound `C` on the weighted `H⁶` norm at level `n` gives
`‖∇ⁿ A(t)‖_{L²} ≤ C (‖Φ⁻¹‖ ρ⁻¹)ⁿ (n!)²`. -/
theorem coverTensor_weighted (n : ℕ) (ρ C : ℝ) (hρ : 0 < ρ)
    (t : Icc (0 : ℝ) T)
    (hb : weightedNorm P 6 n ρ (A.realization (n + 6) t) ≤ C) :
    (eLpNorm (tensor P (A.pointField t) n) 2 (liftMeasure P)).toReal ≤
      C * (‖coordinateEquiv.symm.toContinuousLinearMap‖*ρ⁻¹)^n * (n.factorial : ℝ)^2 := by
  let J := toJet P (A.realization (n+6) t)
  have hl : levelNorm P J n ≤ blockNorm P J 6 n := by
    have h := single_le_sum (s := range (6+1)) (f := fun r ↦ levelNorm P J (n+r))
      (fun r _ ↦ levelNorm_nonneg J) (show 0 ∈ range (6+1) by norm_num)
    simpa only [blockNorm, Nat.add_zero] using h
  have hw := single_le_sum (s := range (n+1))
    (f := fun j ↦ weight ρ j * blockNorm P J 6 j)
    (fun j _ ↦ mul_nonneg (weight_pos hρ j).le (blockNorm_nonneg J))
    (show n ∈ range (n+1) by simp)
  have hlevel : levelNorm P J n ≤ C / weight ρ n := by
    apply (le_div_iff₀ (weight_pos hρ n)).mpr
    have h := (mul_le_mul_of_nonneg_left hl (weight_pos hρ n).le).trans (hw.trans hb)
    simpa only [mul_comm] using h
  apply (A.coverTensor_norm_le_level (n+6) n (by omega) t).trans
  calc
    _ ≤ ‖coordinateEquiv.symm.toContinuousLinearMap‖^n * (C / weight ρ n) :=
      mul_le_mul_of_nonneg_left hlevel (pow_nonneg (norm_nonneg _) n)
    _ = _ := by rw [weight, div_div_eq_mul_div, mul_pow, inv_pow]; ring

end Euler.AllOrderCorrectionData.FieldTower
