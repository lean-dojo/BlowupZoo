/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Sobolev.Embedding.StrongSmoothJet

import Euler.Analysis.Cylinder.Algebra.Vector
public import Euler.Analysis.Cylinder.Sobolev.Density

/-!
# The embedding Hq ↪ L∞ on the cylinder Sobolev space

For `q ≥ 3` every element of `SobolevSpace period q` has an almost-everywhere bounded
representative, with bound `sobolevEmbeddingConstant q · ‖u‖`. The proof applies the classical H³
embedding to the smooth mollifications, which converge in the Sobolev norm.

## Main definitions

* `sobolevEmbeddingConstant`: a fixed-order embedding constant for the complete finite-array Sobolev
  norm

## Main results

* `mollifier_pointwise_bound`: every smooth mollification obeys the same uniform pointwise Sobolev
  bound
* `value_ae_bound`: every Hq field with `q ≥ 3` has an almost-everywhere bounded L² representative

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSobolevSpace

open MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolev Euler.CylinderMollifier
  Euler.MollifierRepresentative Euler.StrongSmoothJet Euler.VectorCylinder
open scoped Topology ContDiff ENNReal

variable (period : ℝ) [Fact (0 < period)]

/-- A fixed-order embedding constant for the complete finite-array Sobolev norm. -/
@[expose] def sobolevEmbeddingConstant (q : ℕ) : ℝ :=
  (3 * cylinderEmbeddingConstant period) * (Fintype.card (SobolevWord q) : ℝ)

/-- The embedding constant is nonnegative. -/
theorem sobolevEmbeddingConstant_nonneg (q : ℕ) : 0 ≤ sobolevEmbeddingConstant period q :=
  mul_nonneg (mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period))
      (Nat.cast_nonneg _)

/-- Every smooth mollification obeys the same uniform pointwise Sobolev bound. -/
private theorem mollifier_pointwise_bound {q : ℕ} (hq : 3 ≤ q) (n : ℕ) (u : SobolevSpace period q)
    (x : LiftDomain period) :
    ‖smoothMollifier period n (value period u) x‖ ≤ sobolevEmbeddingConstant period q * ‖u‖ := by
  let un := sobolevMollifier period q n u
  let f := smoothMollifier period n (value period u)
  have hf := smoothMollifier_smooth period n (value period u)
  have hrep : (value period un : LiftDomain period → ℝ^3) =ᵐ[liftMeasure period] f :=
    sobolevMollifier_representative period n u
  have hL2 : ∀ j ≤ 3, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period) :=
    fun j hj w ↦ jet_classical_memLp period (by omega) (value period un)
        (toJet period un) w f hrep hf
  have hnorm : liftSobolevNorm period q f = sumNorm period un := by
    rw [sumNorm_eq_jet]
    exact (jet_sobolevNorm_eq period (value period un) (toJet period un) f hrep hf).symm
  calc
    _ ≤ (3 * cylinderEmbeddingConstant period) * liftSobolevNorm period 3 f := by
      simpa only [Nat.cast_ofNat] using vector_cylinder_pointwise_le_H3 period 3 f hf hL2 x
    _ ≤ (3 * cylinderEmbeddingConstant period) * liftSobolevNorm period q f :=
      mul_le_mul_of_nonneg_left (liftSobolevNorm_mono period hq f)
        (mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period))
    _ = (3 * cylinderEmbeddingConstant period) * sumNorm period un := by rw [hnorm]
    _ ≤ (3 * cylinderEmbeddingConstant period) * ((Fintype.card (SobolevWord q) : ℝ) * ‖un‖) :=
      mul_le_mul_of_nonneg_left (sumNorm_le_card_norm period un)
        (mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period))
    _ ≤ (3 * cylinderEmbeddingConstant period) * ((Fintype.card (SobolevWord q) : ℝ) * ‖u‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sobolevMollifier_bound period n u) (Nat.cast_nonneg _))
        (mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period))
    _ = _ := (mul_assoc ..).symm

/-- Every Hq field with `q ≥ 3` has an almost-everywhere bounded L² representative. -/
theorem value_ae_bound {q : ℕ} (hq : 3 ≤ q) (u : SobolevSpace period q) :
    ∀ᵐ x ∂liftMeasure period, ‖value period u x‖ ≤ sobolevEmbeddingConstant period q * ‖u‖ := by
  obtain ⟨ns, _hns, hlim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
        (mollify_tendsto period (value period u))).exists_seq_tendsto_ae'
  have hreps : ∀ᵐ x ∂liftMeasure period, ∀ n : ℕ,
      mollify period (ns n) (value period u) x = smoothMollifier period (ns n) (value period u) x :=
    ae_all_iff.mpr (fun n ↦ mollify_ae_smoothMollifier period (ns n) (value period u))
  filter_upwards [hlim, hreps] with x hx hrep
  apply le_of_tendsto hx.norm
  exact Filter.Eventually.of_forall (fun n ↦ by
    rw [hrep n]
    exact mollifier_pointwise_bound period hq (ns n) u x)

end Euler.CylinderSobolevSpace
