/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Correction.Quadratic.Coefficients

/-!
# Local existence for the projected viscous correction

This is the contraction step of the existence argument in §3.6. The projected
nonlinearity is locally Lipschitz from `H^q` to `H^{q-1}`, and the heat estimate
`‖e^{νtΔ} f‖_{H^q} ≤ C (1 + (νt)^{-1/2}) ‖f‖_{H^{q-1}}` gains the lost derivative. So the
Duhamel map of the projected quadratic equation has a fixed point on a short time interval.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.QuadraticSource

open MeasureTheory Set Euler.CylinderSobolevSpace Euler.SobolevHeat
open scoped Topology

/-- Inclusion of a shorter initial time interval into a prescribed positive interval. -/
@[expose] def timeInclusion {T S : ℝ} (hTS : T ≤ S) : C(Icc (0 : ℝ) T, Icc (0 : ℝ) S) where
  toFun t := ⟨t.val, t.property.1, t.property.2.trans hTS⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

variable (period : ℝ) [Fact (0 < period)]

/-- The heat Duhamel expression for continuous projected quadratic coefficients. -/
@[expose] def quadraticDuhamel {q : ℕ} (ν : ℝ) (hν : 0 < ν) {S T : ℝ} (hT : 0 ≤ T) (hTS : T ≤ S)
    (C : Coefficients (Icc (0 : ℝ) S) (SobolevSpace period (q + 1)) (SobolevSpace period q))
    (u₀ : SobolevSpace period (q + 1)) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (t : Icc (0 : ℝ) T) : SobolevSpace period (q + 1) :=
  heatOperator period (q + 1) (2 * ν * t.val).toNNReal u₀ +
    ∫ τ in (0 : ℝ)..t.val, heatKernel period q ν hν τ
      (C.apply (timeInclusion hTS (projIcc 0 T hT (t.val - τ))) (u (projIcc 0 T hT (t.val - τ))))

end Euler.QuadraticSource
