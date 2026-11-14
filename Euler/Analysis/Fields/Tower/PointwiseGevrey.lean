/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Fields.Tower.Representative

/-!
# Pointwise Gevrey bounds for field towers

The pointwise representative of a field tower has every mixed derivative `∂_w` (a word of length `n`
in the three spatial and one angular direction) equal to the Sobolev point evaluation of the
corresponding word of a high realization. Summing over words and using the `H³` embedding constant
`C_S`, a bound `C` on the weighted `Hᵠ` norm with Gevrey weights `ρⁿ/(n!)²` gives the pointwise
estimate `Σ_w |∂_w A(t, x)| ≤ C_S C ρ⁻ⁿ (n!)²`. The estimate selects one summand of the weighted
norm, so there is no alphabet factor `4ⁿ`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.AllOrderCorrectionData.FieldTower

open Set MeasureTheory Finset Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CylinderSobolev Euler.SpatialSobolevInverse Euler.SobolevPointEvaluation
  Euler.SobolevWordLevel Euler.H6Pressure Euler.MetricTransport Euler.SobolevGevreyOperators
  Euler.PacketWeights
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : Euler.AllOrderCorrectionData.FieldTower P T)

/-- The mixed derivative `∂_w A.pointField(t, x)` is the point evaluation of the Sobolev word `w` of
the `Hˢ` realization, restricted to order `q ≥ 3`, whenever `n + q ≤ s`. -/
theorem pointField_wordAtLevel (s q n : ℕ) (hq : 3 ≤ q) (hn : n + q ≤ s)
    (w : Fin n → Fin 4) (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    iteratedFieldDerivative P w (A.pointField t) x =
      pointEvaluation P x (restrictOperator P hq
        (wordAtLevel P q n w hn (A.realization s t))) := by
  symm
  apply pointEvaluation_eq
  · exact smoothField_continuous P _ (iteratedFieldDerivative_smooth P w _ (A.pointField_smooth t))
  · have ha : (value P (A.realization s t) : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P]
        A.pointField t := by rw [A.value_eq]; exact A.pointField_ae t
    exact wordAtLevel_ae P q n w hn (A.realization s t) (A.pointField t) ha (A.pointField_smooth t)

/-- The sum of all `4ⁿ` mixed derivatives of order `n` at a point is at most `C_S` times the
level-`n` block norm of the `Hˢ` jet. -/
theorem pointField_wordSum_le_block (s q n : ℕ) (hq : 3 ≤ q) (hn : n + q ≤ s)
    (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (A.pointField t) x‖) ≤
      sobolevEmbeddingConstant P 3*blockNorm P (toJet P (A.realization s t)) q n := by
  have hS := sobolevEmbeddingConstant_nonneg P 3
  have hw (w : Fin n → Fin 4) :
      ‖iteratedFieldDerivative P w (A.pointField t) x‖ ≤
        sobolevEmbeddingConstant P 3*sobolevSize P (directions := standardDirection) q
          ((toJet P (A.realization s t)).word w) := by
    rw [A.pointField_wordAtLevel s q n hq hn w t x]
    have hb := representative_bound P
      (restrictOperator P hq (wordAtLevel P q n w hn (A.realization s t))) x
    have hr := restrictOperator_bound P hq (wordAtLevel P q n w hn (A.realization s t))
    have hu := norm_le_sumNorm P (wordAtLevel P q n w hn (A.realization s t))
    have he : sumNorm P (wordAtLevel P q n w hn (A.realization s t)) =
        sobolevSize P (directions := standardDirection) q ((toJet P (A.realization s t)).word w) :=
            by
      rw [sumNorm_wordAtLevel, sobolevSize_eq P
        (Euler.H6Pressure.SpatialJet.derivativeJet (toJet P (A.realization s t)) w hn)]
    exact hb.trans (mul_le_mul_of_nonneg_left ((hr.trans hu).trans_eq he) hS)
  calc
    _ ≤ ∑ w : Fin n → Fin 4, sobolevEmbeddingConstant P 3*
        sobolevSize P (directions := standardDirection) q ((toJet P (A.realization s t)).word w) :=
      sum_le_sum fun w _ ↦ hw w
    _ = _ := by rw [← mul_sum, blockNorm_eq_word_sizes (toJet P (A.realization s t)) hn]

/-- Weighted form: `w_ρ(n) Σ_w |∂_w A(t, x)| ≤ C_S ‖A(t)‖_{q, N, ρ}` for every `n ≤ N`, where the
right side is the weighted Sobolev norm. -/
private theorem pointField_wordSum_weighted (s q N n : ℕ) (hq : 3 ≤ q)
    (hns : n + q ≤ s) (hnN : n ≤ N) (ρ : ℝ) (hρ : 0 < ρ)
    (t : Icc (0 : ℝ) T) (x : LiftDomain P) :
    weight ρ n*(∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (A.pointField t) x‖) ≤
      sobolevEmbeddingConstant P 3*weightedNorm P q N ρ (A.realization s t) := by
  have hs := single_le_sum (s := range (N+1))
    (fun j _ ↦ mul_nonneg (weight_pos hρ j).le
      (blockNorm_nonneg (q := q) (n := j) (toJet P (A.realization s t))))
    (show n ∈ range (N+1) by simp; omega)
  have hw := mul_le_mul_of_nonneg_left (A.pointField_wordSum_le_block s q n hq hns t x)
    (weight_pos hρ n).le
  calc
    _ ≤ weight ρ n *
        (sobolevEmbeddingConstant P 3 * blockNorm P (toJet P (A.realization s t)) q n) := hw
    _ = sobolevEmbeddingConstant P 3 *
        (weight ρ n * blockNorm P (toJet P (A.realization s t)) q n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (sobolevEmbeddingConstant_nonneg P 3)

/-- Pointwise Gevrey estimate: if the weighted `Hᵠ` norm is at most `C`, then
`Σ_w |∂_w A(t, x)| ≤ C_S C ρ⁻ⁿ (n!)²`. -/
theorem pointField_wordSum_gevrey (s q N n : ℕ) (hq : 3 ≤ q)
    (hns : n + q ≤ s) (hnN : n ≤ N) (ρ C : ℝ) (hρ : 0 < ρ)
    (t : Icc (0 : ℝ) T) (hC : weightedNorm P q N ρ (A.realization s t) ≤ C)
    (x : LiftDomain P) :
    (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (A.pointField t) x‖) ≤
      (sobolevEmbeddingConstant P 3*C)*(ρ⁻¹)^n*(n.factorial : ℝ)^2 := by
  have hw := (A.pointField_wordSum_weighted s q N n hq hns hnN ρ hρ t x).trans
    (mul_le_mul_of_nonneg_left hC (sobolevEmbeddingConstant_nonneg P 3))
  have hd : (∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative P w (A.pointField t) x‖) ≤
      (sobolevEmbeddingConstant P 3*C)/weight ρ n := by
    apply (le_div_iff₀ (weight_pos hρ n)).mpr
    simpa only [mul_comm] using hw
  exact hd.trans_eq (by rw [weight, div_div_eq_mul_div, inv_pow]; ring)

end Euler.AllOrderCorrectionData.FieldTower
