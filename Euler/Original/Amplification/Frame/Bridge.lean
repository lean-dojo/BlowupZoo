/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Amplification.Frame.RaySystem
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import CAS.ExactTactic
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# From the ray equations to a scalar velocity equation

In §4.3 of the Euler paper the ray `(P, Q, N)` and the scaled velocity `(U, V)` of (4.16)
solve a linear system whose coefficient matrices `R`, `A`, `C` stay within `O(e∗)` of the
ideal ones. The ideal system for `(U, V)` is (4.20), whose first component is
`idealVelocityFirst`. Here the velocity system is rewritten as a forced version of the scalar
flux equation (4.21), and the right-hand sides are shown to be continuous, which is what the
Duhamel estimates of `Euler.PacketPerturbation` need. The relative bound (4.28) itself is
`Euler.PacketMovingFrame.controlled_neighbor_relative_error_within`. SymLean's `cas`
differentiates the flux denominator and checks the resulting identity.

## Main definitions

* `Euler.PacketBridge.idealVelocityFirst`: the first component of the ideal field (4.20).

## Main results

* `Euler.PacketBridge.velocity_scalar_flux`: the velocity system as a forced flux equation.
* `Euler.PacketBridge.continuousOn_velocity_rhs`: continuity of both velocity right-hand sides
  away from `N = 0`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 and 3.2.
-/

public section

noncomputable section

section

open Set

namespace Euler.PacketBridge

open Euler.PacketRay

/-- The first component of the ideal normalized velocity vector field. -/
@[expose] noncomputable def idealVelocityFirst (β t U V : ℝ) : ℝ :=
  -2 * V + 2 * (β * t ^ 2) * (((β * t ^ 2) + β) * V + (-2 * β * t) * U) /
    (1 + (β * t ^ 2) ^ 2)

/-- The exact forced scalar flux equation obtained from the two velocity
components. The forcing is the difference between the given velocity
field and the ideal field (4.20). -/
theorem velocity_scalar_flux
    {β t u₁ v₁ : ℝ} {U V : ℝ → ℝ}
    (hU : HasDerivAt U u₁ t) (hV : HasDerivAt V v₁ t) :
    HasDerivAt V (-U t + (v₁ + U t)) t ∧
    HasDerivAt (fun s ↦ (1 + (β * s ^ 2) ^ 2) * (-U s))
      (2 * (1 - β * (β * t ^ 2)) * V t + (1 + (β * t ^ 2) ^ 2) *
        (-u₁ + idealVelocityFirst β t (U t) (V t))) t := by
  refine ⟨hV.congr_deriv (by ring), ?_⟩
  have hD : HasDerivAt (fun s : ℝ ↦ 1 + (β * s ^ 2) ^ 2) (4 * β ^ 2 * t ^ 3) t := by
    cas
  apply (hD.mul hU.neg).congr_deriv
  cas [idealVelocityFirst]

/-- The ideal first component is continuous along continuous `(U, V)`. -/
theorem continuousOn_idealVelocityFirst
    {β : ℝ} {I : Set ℝ} {U V : ℝ → ℝ}
    (hU : ContinuousOn U I) (hV : ContinuousOn V I) :
    ContinuousOn (fun t ↦ idealVelocityFirst β t (U t) (V t)) I := by
  unfold idealVelocityFirst
  have hden : ∀ t ∈ I, 1 + (β * t ^ 2) ^ 2 ≠ 0 := by intro t _; positivity
  fun_prop

/-- Both velocity right-hand sides are continuous along continuous
coefficients and data, provided the third ray coordinate does not vanish. -/
theorem continuousOn_velocity_rhs
    {ε : ℝ} {I : Set ℝ} {A C : ℝ → Fin 3 → Fin 3 → ℝ} {P Q N U V : ℝ → ℝ}
    (hAc : ∀ i j, ContinuousOn (fun t ↦ A t i j) I)
    (hCc : ∀ i j, ContinuousOn (fun t ↦ C t i j) I)
    (hP : ContinuousOn P I) (hQ : ContinuousOn Q I) (hN : ContinuousOn N I)
    (hU : ContinuousOn U I) (hV : ContinuousOn V I)
    (hNne : ∀ t ∈ I, N t ≠ 0) :
    ContinuousOn (fun t ↦ velocityFirstRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) I ∧
    ContinuousOn (fun t ↦ velocitySecondRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) I := by
  have hW : ContinuousOn (fun t ↦ velocityThird (P t) (Q t) (N t) (U t) (V t)) I := by
    unfold velocityThird
    exact ((hP.mul hU).add (hQ.mul hV)).neg.div hN hNne
  have hD : ContinuousOn (fun t ↦ rayDenominator ε (P t) (Q t) (N t)) I := by
    unfold rayDenominator
    fun_prop
  have hDne : ∀ t ∈ I, rayDenominator ε (P t) (Q t) (N t) ≠ 0 := by
    intro t ht
    have hn : 0 < N t ^ 2 := sq_pos_of_ne_zero (hNne t ht)
    unfold rayDenominator
    positivity
  have hJ : ContinuousOn (fun t ↦ velocityNumerator (A t) (P t) (Q t) (N t)
      (U t) (V t) (velocityThird (P t) (Q t) (N t) (U t) (V t))) I := by
    unfold velocityNumerator
    fun_prop
  constructor
  · exact ((((hCc 0 0).mul hU).add ((hCc 0 1).mul hV)).add
      ((hCc 0 2).mul hW)).neg.add (((hP.const_mul 2).mul hJ).div hD hDne)
  · exact ((((hCc 1 0).mul hU).add ((hCc 1 1).mul hV)).add
      ((hCc 1 2).mul hW)).neg.add (((hQ.const_mul (2 * ε ^ 2)).mul hJ).div hD hDne)

end Euler.PacketBridge

end

end
