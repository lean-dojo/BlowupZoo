/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.L2.Gevrey
import Euler.Analysis.Gevrey.Composition.ProductLp

/-!
# Classical label bounds give L² jet bounds

The classical label Sobolev norm also bounds the L² tensor jets, so a parent satisfying the label
bound `HasLabelBound` supplies every outer L² input needed by the volume-preserving composition
estimate.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace EulerLpTranslation.SmoothL2Field

open MeasureTheory Filter Finset EulerSmoothLimit Euler.MeanSmoothRepresentative
  Euler.MeanClassicalWordBounds Euler.ParameterWordGevrey Euler.PacketParentLabelBounds
  Euler.GevreyProductLp
open scoped ContDiff

/-- The L² norm of the `n`-th jet is at most the word sum of translation derivatives. -/
private theorem norm_jetLp_le_wordSum (A : SmoothL2Field ℝ^3) (n : ℕ) :
    ‖A.jetLp n‖ ≤ wordSum basisVector (fun a : ℝ^3 ↦ translation a A.toLp) n 0 := by
  have he : representative A.toLp A.translation_contDiff = A.field :=
    representative_unique A.toLp A.translation_contDiff A.field A.smooth.continuous A.toLp_ae
  have ha (w : Fin n → Fin 3) :
      (ordinaryWord basisVector A.toLp w : ℝ^3 → ℝ^3) =ᵐ[volume]
        wordDerivative basisVector A.field w := by
    simpa only [he] using ordinaryWord_ae basisVector A.toLp A.translation_contDiff w
  have hm (w : Fin n → Fin 3) : MemLp (wordDerivative basisVector A.field w) 2 volume :=
    (Lp.memLp (ordinaryWord basisVector A.toLp w)).ae_eq (ha w)
  let H : (Fin n → Fin 3) → ℝ^3 → ℝ := fun w x ↦ ‖wordDerivative basisVector A.field w x‖
  have hn (w : Fin n → Fin 3) :
      (eLpNorm (H w) 2 volume).toReal = ‖ordinaryWord basisVector A.toLp w‖ := by
    rw [show H w = fun x ↦ ‖wordDerivative basisVector A.field w x‖ from rfl,
      eLpNorm_norm _ (hm w).aestronglyMeasurable]
    rw [← eLpNorm_congr_ae (ha w), Lp.norm_def]
  have hb := (finite_domination volume (univ : Finset (Fin n → Fin 3)) (iteratedFDeriv ℝ n A.field)
    ((A.smooth.continuous_iteratedFDeriv (m := n) (by simp)).aestronglyMeasurable)
    H (fun w _ ↦ (hm w).norm) (fun x ↦ tensor_le_wordSum A.field n x)).2
  rw [norm_jetLp]
  simpa only [hn, wordSum, ordinaryWord, EulerMeanSolenoidal.translation,
    EulerLpTranslation.translation] using hb

/-- The L² norm of the `n`-th jet is at most the classical Sobolev block. -/
private theorem norm_jetLp_le_classicalBlock (A : SmoothL2Field ℝ^3) (q n : ℕ) :
    ‖A.jetLp n‖ ≤ classicalBlockSize basisVector q A.toLp A.translation_contDiff n := by
  apply (norm_jetLp_le_wordSum A n).trans
  refine le_trans ?_ (le_of_eq
    (classicalBlockSize_eq basisVector q A.toLp A.translation_contDiff n).symm)
  unfold wordSum block
  exact sum_le_sum (fun w _ ↦ norm_le_baseSize basisVector q _ 0)

/-- A label bound `K` gives L² jet bounds with amplitude and radius `K`. -/
theorem hasJetBound_of_labelBound (A : SmoothL2Field ℝ^3) (K : ℝ)
    (h : HasLabelBound K A) : A.HasJetBound K K := by
  intro n
  exact (norm_jetLp_le_classicalBlock A 6 n).trans
    ((h n).trans_eq (by rw [pow_succ]; ring))

/-- A label bound gives sup bounds on all derivatives, by Sobolev embedding. -/
theorem sup_bound_of_labelBound (A : SmoothL2Field ℝ^3) (K : ℝ)
    (h : HasLabelBound K A) (n : ℕ) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n A.field x‖ ≤ (embeddingCost * K) * K ^ n * (n.factorial : ℝ) ^ 2 := by
  have hb := field_tensor_gevrey A.toLp A.translation_contDiff A.field A.smooth.continuous A.toLp_ae
    6 (by norm_num) K K (source_block_bound A.toLp A.translation_contDiff K h) n x
  simpa only [Euler.Gevrey.majorant, Nat.add_zero, mul_assoc] using hb

end EulerLpTranslation.SmoothL2Field
