/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Transport.Commutator.AsymmetricTransport
public import Euler.Analysis.Sobolev.Pressure.Resolvent

/-!
# Nonlinear operators across the Sobolev scale

The correction in Lemma 3.3 (§3.6) is built in the cylinder Sobolev space `H^s` on `ℝ³ × 𝕋`, but the
same equation is also solved at other orders. The nonlinear pieces do not depend on the order at
which they are formed: restricting from `H^p` to `H^q` commutes with the Sobolev product, the
asymmetric transport, coefficient multiplication, the coercive pressure solve, and the projected
Euler forcing. Each proof reduces to equality of the underlying `L²` values.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6: Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevNonlinearCompatibility

open MeasureTheory InnerProductSpace Euler.CylinderSobolevSpace Euler.CylinderSobolev
  Euler.SpatialSobolevInverse Euler.SobolevL2Product Euler.AsymmetricTransport
  Euler.SobolevCoefficientPressure
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Sobolev products restrict to the same pointwise product at every lower algebra level. -/
theorem restrict_productHq {p q : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q) (hqp : q ≤ p)
    (L : ℝ^3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (u v : SobolevSpace period p) :
    restrictOperator period hqp (productHq period hp L hL u v) =
      productHq period hq L hL (restrictOperator period hqp u) (restrictOperator period hqp v) := by
  apply value_injective period
  rw [value_restrictOperator, productHq_value, productHq_value, value_restrictOperator]
  exact scalarProduct_of_value_eq period (by omega : 3 ≤ p) (by omega : 3 ≤ q) L u
    (restrictOperator period hqp u) rfl (value period v)

/-- Asymmetric transport restricts to the same lower-order nonlinear field. -/
theorem restrict_asymmetricTransport {p q : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q) (hqp : q ≤ p)
    (L : Fin 4 → ℝ^3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u : SobolevSpace period p) (v : SobolevSpace period (p + 1)) :
    restrictOperator period hqp (asymmetricTransport period hp L hL u v) =
      asymmetricTransport period hq L hL (restrictOperator period hqp u)
        (restrictOperator period (Nat.succ_le_succ hqp) v) := by
  simp only [asymmetricTransport_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [restrict_productHq period hp hq hqp (L i) (hL i) u (derivativeOperator period p i v),
    restrictOperator_derivative period hqp i v]

/-- The pointwise coefficient action is independent of the chosen Sobolev order. -/
theorem restrict_coefficient {p q : ℕ} (hqp : q ≤ p) {A : SmoothCoefficient period}
    (KP : CoefficientJet period standardDirection p A)
    (KQ : CoefficientJet period standardDirection q A)
    (u : SobolevSpace period p) :
    restrictOperator period hqp (coefficientSobolevOperator period KP u) =
      coefficientSobolevOperator period KQ (restrictOperator period hqp u) := by
  apply value_injective period
  rw [value_restrictOperator, coefficientSobolevOperator_value, coefficientSobolevOperator_value,
        value_restrictOperator]

/-- The coercive pressure solve agrees at every Sobolev order by its unique L² value. -/
theorem restrict_pressure {p q : ℕ} (hqp : q ≤ p) {A : SmoothCoefficient period}
    (KP : CoefficientJet period standardDirection p A)
    (KQ : CoefficientJet period standardDirection q A)
    (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (u : SobolevSpace period p) :
    restrictOperator period hqp (pressureSobolevOperator period KP κ m c hc hpos u) =
      pressureSobolevOperator period KQ κ m c hc hpos (restrictOperator period hqp u) := by
  apply value_injective period
  rw [value_restrictOperator, pressureSobolevOperator_value, pressureSobolevOperator_value,
        value_restrictOperator]

/-- The projected Euler forcing is consistent across the finite Sobolev scale. -/
theorem restrict_projectedSource {p q : ℕ} (hqp : q ≤ p) {A : SmoothCoefficient period}
    (KP : CoefficientJet period standardDirection p A)
    (KQ : CoefficientJet period standardDirection q A)
    (κ : ℝ) (m : ℝ^3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (u : SobolevSpace period p) :
    restrictOperator period hqp (projectedSourceOperator period KP κ m c hc hpos u) =
      projectedSourceOperator period KQ κ m c hc hpos (restrictOperator period hqp u) := by
  apply value_injective period
  rw [value_restrictOperator, projectedSourceOperator_value, projectedSourceOperator_value,
        value_restrictOperator]

end Euler.SobolevNonlinearCompatibility
