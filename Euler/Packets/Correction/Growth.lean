/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Correction.Metric.Budget
public import Euler.Packets.Correction.Coefficient.Budget
public import Euler.Correction.Energy.Majorants

/-!
# The growth constant of the correction energy

The Gevrey energy estimate for the correction in Lemma 3.3 has a Gronwall growth coefficient.
It is built from the inverse bound of the data, the first derivative bound of the inverse metric
and the coefficient budget. All constants of that estimate are independent of the cutoff in
derivative order (§3.6), so this coefficient does not depend on the Sobolev order, the truncation
or the frequency.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6: Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCorrectionCoefficients

open Euler.PacketCylinderField Euler.AllOrderCorrectionData Euler.CorrectionEnergyData
  Euler.NonlinearEnergyConstants Euler.GevreyGrowthCoefficient Euler.GevreyMetricEstimate
  Euler.CylinderSobolevSpace

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (D : Euler.TransversePacketProvider.Data U) (P : ℝ) [Fact (0 < P)]
  (Kc : CorrectionCoefficientBudget D P)

/-- The growth coefficient of the correction energy estimate. -/
@[expose] def growthCoefficient (B0 B1 : ℝ) : ℝ :=
  let c := D.inverseBound⁻¹
  let first := inverseMetricFirstBound D
  energyConstant P
    (growthBudgetBase c (inverseMetricTimeBound D) first+
      growthBudgetSlope c first*sobolevEmbeddingConstant P 6*B0)
    (growthBudgetSlope c first*sobolevEmbeddingConstant P 6*metricAmplification c)
    (inverseMetricBound D/c) Kc.B Kc.M B0 B1 Kc.A0 Kc.A2 c

/-- The growth coefficient equals the one used by the energy estimate for every `κ` with
`|κ| ≤ 1`. -/
private theorem growthCoefficient_eq (B0 B1 κ : ℝ) (hκ : |κ| ≤ 1)
    (Z G : FieldTower P D.T) (q : ℕ) :
    growthCoefficient D P Kc B0 B1 =
      energyConstant P ((sourceMetricBudget D P κ hκ Z G q).growth0 P B0)
        ((sourceMetricBudget D P κ hκ Z G q).growth1 P)
        ((sourceMetricBudget D P κ hκ Z G q).multiplier P)
        Kc.B Kc.M B0 B1 Kc.A0 Kc.A2 (sourceMetricBudget D P κ hκ Z G q).c := rfl

/-- The growth coefficient is positive. -/
theorem growthCoefficient_pos (B0 B1 : ℝ) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) :
    0 < growthCoefficient D P Kc B0 B1 := by
  let Z := (Field.zero P D.T).toFieldTower
  let K := sourceMetricBudget D P 0 (by norm_num) Z Z 0
  obtain ⟨h0, h1, hk⟩ := K.constants_nonneg P B0 hB0
  rw [growthCoefficient_eq D P Kc B0 B1 0 (by norm_num) Z Z 0]
  exact energyConstant_pos P _ _ _ _ _ _ _ _ _ _ h0 h1 hk Kc.B_nonneg
    (zero_le_one.trans Kc.M_one_le) hB0 hB1 Kc.A0_nonneg Kc.A2_nonneg K.c_pos

end Euler.PacketCorrectionCoefficients
