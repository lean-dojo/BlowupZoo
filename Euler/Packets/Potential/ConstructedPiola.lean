/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Potential.Periodic

/-!
# The constructed high and corrector pair

Given a high coefficient `A` tangential to the transported normal
`F⁻ᵀ m₀`, its periodic vector potential comes from `Potential/Periodic`,
and the corrector `C` is the slow curl of that potential. The pair
`κ^p (A + κ C)` is then the Piola curl of the pulled back potential, so it
is a divergence-free L² field. Every regularity input for the potential is
derived from the regularity of `A` and the normal.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketConstructedPiola

open Euler.PacketPiola Euler.PacketPeriodicPotential Euler.LiftedGradientSpace Euler.MetricTransport
  Set MeasureTheory InnerProductSpace
open scoped ContDiff

/-- The transported normal `F⁻ᵀ m₀` at the spatial label `y`. -/
@[expose] def normal (F : ℝ^3 → ℝ^3 ≃L[ℝ] ℝ^3) (m₀ : ℝ^3) (y : ℝ^3) : ℝ^3 :=
  (F y).symm.toContinuousLinearMap.adjoint m₀

/-- The transported normal of a nonzero covector is nonzero. -/
theorem normal_ne_zero (F : ℝ^3 → ℝ^3 ≃L[ℝ] ℝ^3) (m₀ : ℝ^3) (hm₀ : m₀ ≠ 0)
    (y : ℝ^3) : normal F m₀ y ≠ 0 := by
  intro hz
  have he := congrArg (fun v : ℝ^3 ↦ ⟪v, F y m₀⟫_ℝ) hz
  change ⟪(F y).symm.toContinuousLinearMap.adjoint m₀, F y m₀⟫_ℝ = ⟪0, F y m₀⟫_ℝ at he
  rw [ContinuousLinearMap.adjoint_inner_left] at he
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      inner_zero_left] at he
  exact hm₀ (inner_self_eq_zero.mp he)

variable (P : ℝ) [Fact (0 < P)]

/-- The corrector `C`: the slow curl of the periodic vector potential of
`A`. -/
@[expose] def corrector (F : ℝ^3 → ℝ^3 ≃L[ℝ] ℝ^3) (m₀ : ℝ^3) (A : LiftDomain P → ℝ^3) :
    LiftDomain P → ℝ^3 := liftedSlowCurl P F (field P (normal F m₀) A)

variable (κ : ℝ) (m₀ : ℝ^3) (Ξ : ℝ^3 → ℝ^3) (A : LiftDomain P → ℝ^3)
  (hΞ : ContDiff ℝ ∞ Ξ) (hAc : HasCompactSupport A)
  (F : ℝ^3 → ℝ^3 ≃L[ℝ] ℝ^3)
  (hN : ContDiff ℝ ∞ (normal F m₀)) (hm₀ : m₀ ≠ 0)
  (hA : ∀ x, ContDiff ℝ ∞ (localFieldLift P A x))
  (hmean : ∀ y, (∫ θ in (0 : ℝ)..P, A (y, (θ : AddCircle P))) = 0)

/-- The weighted pair `κ^p (A + κ C)` built from the periodic potential of
`A`, as a lifted L² field. -/
@[expose] def pairLp (p : ℕ) : LiftL2 P :=
  piolaPairLp P κ m₀ Ξ (field P (normal F m₀) A) hΞ
    (field_compact P (normal F m₀) A hAc)
    (field_smooth P (normal F m₀) A hN (normal_ne_zero F m₀ hm₀) hA hmean) p

/-- The constructed pair is divergence-free. -/
theorem pairLp_mem (p : ℕ) :
    pairLp P κ m₀ Ξ A hΞ hAc F hN hm₀ hA hmean p ∈ divergenceFreeSpace P κ m₀ :=
  piolaPairLp_mem P κ m₀ Ξ (field P (normal F m₀) A) hΞ
    (field_compact P (normal F m₀) A hAc)
    (field_smooth P (normal F m₀) A hN (normal_ne_zero F m₀ hm₀) hA hmean) p

/-- Almost everywhere, the constructed pair is `F⁻¹(κ^p A + κ^{p+1} C)`. -/
theorem pairLp_ae
    (hF : ∀ y, fderiv ℝ Ξ y = (F y).toContinuousLinearMap)
    (hdet : ∀ y, (operatorMatrix (F y).toContinuousLinearMap).det = 1)
    (htan : ∀ x, ⟪normal F m₀ x.1, A x⟫_ℝ = 0) (p : ℕ) :
    (pairLp P κ m₀ Ξ A hΞ hAc F hN hm₀ hA hmean p : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P]
      fun x ↦ (F x.1).symm (κ^p • A x+κ^(p+1) • corrector P F m₀ A x) :=
  piolaPairLp_ae P κ m₀ Ξ A (field P (normal F m₀) A) hΞ
    (field_compact P (normal F m₀) A hAc)
    (field_smooth P (normal F m₀) A hN (normal_ne_zero F m₀ hm₀) hA hmean)
    F hF hdet (normal_ne_zero F m₀ hm₀) htan
    (field_angle_derivative P (normal F m₀) A hN (normal_ne_zero F m₀ hm₀) hA hmean) p

end Euler.PacketConstructedPiola
