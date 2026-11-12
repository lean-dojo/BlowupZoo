/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Static.CylinderField
public import Euler.Correction.Small.Budget
public import Euler.Correction.Small.Residual

/-!
# The exact lifted solution from small static data

For a smooth divergence-free `u` with `‖Dⁿu‖ ≤ C Rⁿ (n!)²`, the static cylinder field of `u` is
scaled by a small amplitude `ε = amplitude P C R`. The small-data correction then produces an exact
lifted Euler solution on `[0, 1]` whose initial velocity is `ε u`. The amplitude comes from the
explicit smallness inequalities of `Euler.SmallCorrection.Scale` and depends only on `P`, `C`, `R`,
not on `u`. Rescaling time by `ε` later turns this into the local base solution of §5.1 with initial
velocity `u`.

## Main definitions

* `mixedRadius`: the mixed word radius `sobolevCoefficientRadius (Fin 4) R = 16R` of the static
  field
* `mixedAmplitude`: the order-six mixed word amplitude `√P · amp(6, R, C)` of the static field
* `scales`: the explicit small amplitude satisfying the smallness inequalities of the small-data
  correction for the mixed amplitude and radius
* `amplitude`: the amplitude `ε ∈ (0, 1]` by which the static datum is scaled
* `inputData`: the correction input: the static field of `u` scaled by `ε`, with its transport
  residual
* `correctionBudget`: the all-order correction budget for the scaled static datum
* `exactPacket`: the exact lifted Euler solution on `[0, 1]` with initial velocity `ε u`

## Main results

* `exactPacket_initial`: at time zero every realization of the exact velocity equals that of `ε`
  times the static field

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.Static

open Set EulerSmoothLimit Euler.ParameterWordGevrey Euler.PacketCylinderField
  Euler.AllOrderDriftCorrection Euler.SmallCorrection EulerLpTranslation

variable (P : ℝ) [Fact (0 < P)]

/-- The mixed word radius `sobolevCoefficientRadius (Fin 4) R = 16R` of the static field. -/
@[expose] def mixedRadius (R : ℝ) : ℝ := sobolevCoefficientRadius (Fin 4) R
/-- The order-six mixed word amplitude `√P · amp(6, R, C)` of the static field. -/
@[expose] def mixedAmplitude (C R : ℝ) : ℝ := Real.sqrt P*sobolevCoefficientAmplitude (Fin 4) 6 R C

/-- The mixed radius is nonnegative. -/
theorem mixedRadius_nonneg (R : ℝ) (hR : 0 ≤ R) : 0 ≤ mixedRadius R :=
  sobolevCoefficientRadius_nonneg (ι := Fin 4) R hR

omit [Fact (0 < P)] in
/-- The mixed amplitude is nonnegative. -/
theorem mixedAmplitude_nonneg (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) : 0 ≤ mixedAmplitude P C R :=
  mul_nonneg (Real.sqrt_nonneg P) (sobolevCoefficientAmplitude_nonneg (ι := Fin 4) 6 R C hR hC)

/-- The explicit small amplitude satisfying the smallness inequalities of the small-data
correction for the mixed amplitude and radius. -/
@[expose] def scales (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    Scale P (mixedAmplitude P C R) (mixedRadius R)
      (residualCost P (mixedAmplitude P C R) (mixedRadius R)) :=
  scale P _ _ _ (mixedAmplitude_nonneg P C R hC hR) (mixedRadius_nonneg R hR)
    (residualCost_pos P _ _ (mixedRadius_nonneg R hR))

/-- The amplitude `ε ∈ (0, 1]` by which the static datum is scaled. -/
@[expose] def amplitude (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) : ℝ := (scales P C R hC hR).value

/-- The amplitude is positive. -/
theorem amplitude_pos (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R) : 0 < amplitude P C R hC hR :=
  (scales P C R hC hR).positive

variable (u : SmoothL2Field ℝ^3) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
  (hu : u.HasJetBound C R) (hdiv : ∀ x, divergence u.field x = 0)

/-- The correction input: the static field of `u` scaled by `ε`, with its transport residual. -/
@[expose] def inputData := input (Euler.StaticCylinder.field P 1 u) (amplitude P C R hC hR)

/-- The all-order correction budget for the scaled static datum. -/
@[expose] def correctionBudget :
    Budget P (by norm_num : (0 : ℝ) < 1) (inputData P u C R hC hR) :=
  budget (Euler.StaticCylinder.field P 1 u)
    (Euler.StaticCylinder.field_wordBound P 1 u 6 C R hC hR hu)
    (mixedAmplitude_nonneg P C R hC hR) (mixedRadius_nonneg R hR) (scales P C R hC hR)
    (Euler.StaticCylinder.field_divergence P 1 u 1 0 hdiv)

/-- The exact lifted Euler solution on `[0, 1]` with initial velocity `ε u`. -/
@[expose] def exactPacket : ExactLiftedPacket P (by norm_num : (0 : ℝ) < 1)
    (inputData P u C R hC hR) (correctionBudget P u C R hC hR hu hdiv) :=
  exactPacketOfResidual P (correctionBudget P u C R hC hR hu hdiv)
    (approximationResidual (Euler.StaticCylinder.field P 1 u) (by norm_num)
      (amplitude P C R hC hR) (Euler.StaticCylinder.field_time P 1 u (by norm_num)))

/-- At time zero every realization of the exact velocity equals that of `ε` times the static
field. -/
theorem exactPacket_initial (q : ℕ) :
    (exactPacket P u C R hC hR hu hdiv).velocity.realization q ⟨0,le_rfl,by norm_num⟩ =
      ((Euler.StaticCylinder.field P 1 u).smul (amplitude P C R hC hR)).toFieldTower.realization q
        ⟨0,le_rfl,by norm_num⟩ :=
  sub_eq_zero.mp ((exactPacket P u C R hC hR hu hdiv).zero_initial_correction q)

end Euler.Static
