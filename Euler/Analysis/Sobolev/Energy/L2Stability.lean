/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Transport.Metric
public import Euler.Correction.Equation.Operators

/-!
# `L²` bounds for the nonlinear Sobolev transport

The nonlinear transport `b · ∇e` in (3.51) (§3.6) is built from the Sobolev product, while the
metric energy estimate pairs against a separately defined `H¹` transport operator. The two agree,
and the `L²` bounds also hold with the roles of the factors reversed: the product and the transport
are bounded in `L²` by the advecting input once the other input has enough Sobolev derivatives.
These reversed bounds are what an `L²` difference estimate needs.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

section

noncomputable section

namespace Euler.SobolevMetricTransport

open Euler.CylinderSobolevSpace Euler.SobolevTransport

variable (period : ℝ) [Fact (0 < period)]

/-- The derivative-losing nonlinear transport agrees with the `H¹` transport of the metric
pairing bound. -/
theorem transportBilinear_eq_transportOperator {q : ℕ} (hq : 6 ≤ q)
    (κ : ℝ) (m : ℝ^3) (hκ : |κ| ≤ 1) (hm : ‖m‖ ≤ 1)
    (u v : SobolevSpace period (q + 1)) :
    value period
      (transportBilinear period hq (velocityComponents κ m)
        (velocityComponents_norm κ m hκ hm) u v) =
      transportOperator period (by omega : 3 ≤ q) κ m (truncateOperator period q u)
        (restrictOperator period (by omega : 1 ≤ q+1) v) := by
  rw [transportBilinear_value, transportOperator_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

end Euler.SobolevMetricTransport

end

end

section

/-! L² bounds for the lower-order difference terms in nonlinear transport. -/

noncomputable section

namespace Euler.SobolevL2Stability

open MeasureTheory Euler.SpatialSobolevInverse Euler.CylinderSobolev
  Euler.CylinderSobolevSpace Euler.SobolevL2Product Euler.SobolevTransport Euler.CorrectionOperators
  Euler.SobolevCoefficientPressure Euler.VectorCylinder
open scoped Topology ENNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The scalar-vector product is `L²` bounded in its first input when the second input has
three Sobolev derivatives. -/
private theorem scalarProduct_reverse_norm {q : ℕ} (hq : 3 ≤ q) (L : ℝ^3 →L[ℝ] ℝ)
    (u v : SobolevSpace period q) :
    ‖scalarProduct period hq L u (value period v)‖ ≤
      (‖L‖*sobolevEmbeddingConstant period q)*‖v‖*‖value period u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [scalarProduct_ae period hq L u (value period v),
        value_ae_bound period hq v] with x hp hv
  rw [hp,norm_smul]
  calc
    _ ≤ (‖L‖*‖value period u x‖)*(sobolevEmbeddingConstant period q*‖v‖) :=
      mul_le_mul (L.le_opNorm _) hv (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- Nonlinear transport is `L²` bounded in its advecting input by one higher Sobolev norm of
the advected input. -/
theorem transport_reverse_norm {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (q + 1)) :
    ‖value period (transportBilinear period hq L hL u v)‖ ≤
      (4*sobolevEmbeddingConstant period q)*‖v‖*‖value period u‖ := by
  rw [transportBilinear_value]
  have hi (i : Fin 4) : ‖scalarProduct period (by omega : 3 ≤ q) (L i)
      (truncateOperator period q u) (value period (derivativeOperator period q i v))‖ ≤
      sobolevEmbeddingConstant period q*‖v‖*‖value period u‖ := by
    have h := scalarProduct_reverse_norm period (by omega : 3 ≤ q) (L i)
      (truncateOperator period q u) (derivativeOperator period q i v)
    rw [value_truncateOperator] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (hL i)
        (sobolevEmbeddingConstant_nonneg period q))) (derivativeOperator_bound period i v)
      (norm_nonneg _) (sobolevEmbeddingConstant_nonneg period q)
  have h :=
      (norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) ↦ hi i))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, mul_assoc] using h

/-- A coefficient-weighted coordinate product is L² bounded in the vector factor. -/
theorem coordinate_coefficient_norm {q : ℕ} (hq : 6 ≤ q) (C : SmoothCoefficient period)
    (K : CoefficientJet period standardDirection q C) (i : Fin 3)
    (u v : SobolevSpace period (q + 1)) :
    ‖value period (coefficientSobolevOperator period K (coordinateProduct period hq i u v))‖ ≤
      (C.bound*sobolevEmbeddingConstant period q)*‖u‖*‖value period v‖ := by
  rw [coefficientSobolevOperator_value]
  have hp : value period (coordinateProduct period hq i u v) =
      scalarProduct period (by omega : 3 ≤ q) (coordinate 3 i)
        (truncateOperator period q u) (value period (truncateOperator period q v)) :=
    productHq_value period hq (coordinate 3 i) (coordinate_norm_le 3 i) _ _
  rw [hp,value_truncateOperator]
  have hC := C.operator.le_opNorm (scalarProduct period (by omega : 3 ≤ q) (coordinate 3 i)
    (truncateOperator period q u) (value period v))
  have hCn : ‖C.operator‖ ≤ C.bound := Euler.LiftedPressure.coefficientOperator_norm_le
    C.coefficient C.measurable C.bound C.norm_bound
  have hs := scalarProduct_norm period (by omega : 3 ≤ q) (coordinate 3 i)
    (truncateOperator period q u) (value period v)
  have hs' : ‖scalarProduct period (by omega : 3 ≤ q) (coordinate 3 i)
      (truncateOperator period q u)
          (value period v)‖ ≤ sobolevEmbeddingConstant period q * ‖u‖ * ‖value period v‖ := by
    apply hs.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul
        (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (coordinate_norm_le 3 i)
        (sobolevEmbeddingConstant_nonneg period q))) (truncateOperator_bound period u)
      (norm_nonneg _) (sobolevEmbeddingConstant_nonneg period q)
  exact hC.trans ((mul_le_mul hCn hs' (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- A coefficient-weighted coordinate product is also L² bounded in its scalar factor. -/
theorem coordinate_coefficient_reverse_norm {q : ℕ} (hq : 6 ≤ q) (C : SmoothCoefficient period)
    (K : CoefficientJet period standardDirection q C) (i : Fin 3)
    (u v : SobolevSpace period (q + 1)) :
    ‖value period (coefficientSobolevOperator period K (coordinateProduct period hq i u v))‖ ≤
      (C.bound*sobolevEmbeddingConstant period q)*‖v‖*‖value period u‖ := by
  rw [coefficientSobolevOperator_value]
  have hp : value period (coordinateProduct period hq i u v) =
      scalarProduct period (by omega : 3 ≤ q) (coordinate 3 i)
        (truncateOperator period q u) (value period (truncateOperator period q v)) :=
    productHq_value period hq (coordinate 3 i) (coordinate_norm_le 3 i) _ _
  rw [hp]
  have hC := C.operator.le_opNorm (scalarProduct period (by omega : 3 ≤ q) (coordinate 3 i)
    (truncateOperator period q u) (value period (truncateOperator period q v)))
  have hCn : ‖C.operator‖ ≤ C.bound := Euler.LiftedPressure.coefficientOperator_norm_le
    C.coefficient C.measurable C.bound C.norm_bound
  have hs := scalarProduct_reverse_norm period (by omega : 3 ≤ q) (coordinate 3 i)
    (truncateOperator period q u) (truncateOperator period q v)
  simp only [value_truncateOperator] at hs
  have hs' : ‖scalarProduct period (by omega : 3 ≤ q) (coordinate 3 i)
      (truncateOperator period q u) (value period (truncateOperator period q v))‖ ≤
      sobolevEmbeddingConstant period q*‖v‖*‖value period u‖ := by
    apply hs.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul
        (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (coordinate_norm_le 3 i)
        (sobolevEmbeddingConstant_nonneg period q))) (truncateOperator_bound period v)
      (norm_nonneg _) (sobolevEmbeddingConstant_nonneg period q)
  exact hC.trans ((mul_le_mul hCn hs' (norm_nonneg _) (by positivity)).trans_eq (by ring))

end Euler.SobolevL2Stability

end

end
